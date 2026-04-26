# REQUIREMENTS:
# pip install requests openpyxl
#
# USAGE:
# python zoffice_shopify_sync.py
#
# CONFIG: Saved to config.json in the same directory
# LOGS: Saved to sync_log_YYYYMMDD_HHMMSS.txt after each run
#
# SHOPIFY AUTH:
# New Shopify Dev Dashboard apps do not show a permanent shpat_ token.
# Enter your Store URL, Client ID, and Client Secret. This app requests a
# short-lived Admin API access token automatically before Shopify API calls.

import csv
import difflib
from html.parser import HTMLParser
import json
import logging
import os
import pathlib
import re
import sqlite3
import threading
import time
import tkinter as tk
from tkinter import filedialog, messagebox, simpledialog, ttk
from urllib.parse import quote

import requests

try:
    import openpyxl
except ImportError:
    openpyxl = None

try:
    from PIL import Image, ImageTk
except ImportError:
    Image = None
    ImageTk = None

try:
    import openai as _openai_mod
except ImportError:
    _openai_mod = None


APP_TITLE = "Z Office -> Shopify Sync | Blackshaws Road"
PHARMACY_NAME = "Blackshaws Road Pharmacy"
SCRIPT_DIR = pathlib.Path(__file__).resolve().parent
CONFIG_PATH = SCRIPT_DIR / "config.json"
DB_PATH = SCRIPT_DIR / "shopify_cache.sqlite3"

COLORS = {
    "bg": "#0d1117",
    "panel": "#161b22",
    "accent": "#10183f",
    "success": "#2ea043",
    "warning": "#d29922",
    "error": "#c0392b",
    "text": "#e6edf3",
    "muted": "#8b949e",
    "blue": "#1f6feb",
}

DEFAULT_CONFIG = {
    "store_url": "",
    "client_id": "",
    "client_secret": "",
    "access_token": "",
    "token_expires_at": 0,
    "api_version": "2024-10",
    "location_id": "",
    "export_path": "",
    "ebay_environment": "sandbox",
    "ebay_client_id": "",
    "ebay_client_secret": "",
    "ebay_redirect_uri": "",
    "ebay_access_token": "",
    "ebay_refresh_token": "",
    "ebay_token_expires_at": 0,
    "openai_api_key": "",
    "image_folder": "",
    "ebay_fulfillment_policy_id": "",
    "ebay_payment_policy_id": "",
    "ebay_return_policy_id": "",
}

FIELD_LABELS = {
    "title": "Product title",
    "body_html": "Product description (body HTML)",
    "barcode": "Variant barcode",
    "sku": "Variant SKU",
    "price": "Variant price (RRP)",
    "inventory": "Inventory stock on hand",
    "vendor": "Product vendor",
}

FIELD_ALIASES = {
    "title": ["stock name", "product name", "full name", "description", "name", "product"],
    "body_html": ["long description", "product description", "body html", "details", "web description"],
    "barcode": ["barcode", "apn", "ean", "gtin", "upc", "bar code"],
    "sku": ["sku", "pde", "product code", "item code", "code", "stock code"],
    "price": ["rrp", "retail price", "price", "sell price", "selling price"],
    "inventory": ["soh", "stock on hand", "qty", "qty on hand", "available qty", "current stock", "quantity"],
    "vendor": ["supplier", "vendor", "brand", "manufacturer"],
}

REQUIRED_FIELDS = ["title", "sku", "barcode", "price", "inventory"]


def normalize_header(value):
    text = str(value or "").strip().lower()
    out = []
    last_space = False
    for char in text:
        if char.isalnum():
            out.append(char)
            last_space = False
        elif not last_space:
            out.append(" ")
            last_space = True
    return " ".join("".join(out).split())


def compact_header(value):
    return normalize_header(value).replace(" ", "")


def money(value):
    text = str(value or "").strip().replace("$", "").replace(",", "")
    if not text:
        return ""
    try:
        return f"{float(text):.2f}"
    except ValueError:
        return text


def stock_int(value):
    text = str(value or "").strip().replace(",", "")
    if not text:
        return None
    try:
        return int(float(text))
    except ValueError:
        return None


def row_value(row, mapping, field):
    header = mapping.get(field, "")
    return str(row.get(header, "") or "").strip() if header else ""


def identifier_key(value):
    text = str(value or "").strip().strip("'").strip()
    text = text.replace(" ", "")
    if text.endswith(".0") and text[:-2].isdigit():
        text = text[:-2]
    return text.upper()


def normalize_text_key(value):
    return " ".join(str(value or "").strip().lower().split())


def category_mapping_for_row(local_db, source_row):
    category = ""
    if source_row:
        category = source_row.get("category", "") if isinstance(source_row, dict) else source_row["category"]
    if not category:
        return None
    return local_db.lookup_category(category)


def apply_source_catalog_context(local_db, product, source_row):
    mapped = category_mapping_for_row(local_db, source_row)
    product_type = (product["product_type"] or "").strip()
    if mapped and (mapped["shopify_type"] or "").strip():
        product_type = mapped["shopify_type"].strip()
    elif source_row:
        source_category = (source_row.get("category", "") if isinstance(source_row, dict) else source_row["category"] or "").strip()
        if source_category:
            product_type = source_category
    return {
        "source_category": (source_row.get("category", "") if isinstance(source_row, dict) else source_row["category"]) if source_row else "",
        "shopify_type": product_type,
        "ebay_category_id": (mapped["ebay_category_id"] or "").strip() if mapped else "",
        "ebay_category_name": (mapped["ebay_category_name"] or "").strip() if mapped else "",
    }


def metafield_lookup(rows):
    return {(str(row["namespace"] or "").strip(), str(row["key"] or "").strip()): str(row["value"] or "").strip() for row in rows}


def first_non_empty(*values):
    for value in values:
        if str(value or "").strip():
            return str(value).strip()
    return ""


def build_publish_readiness(local_db, config, product, variants, metafields):
    meta = metafield_lookup(metafields)
    variant = variants[0] if variants else None
    source_rows, _ = local_db.source_catalog_rows(status_filter="ACCEPTED", limit=1000, offset=0)
    source_row = next((row for row in source_rows if row["matched_product_id"] == product["id"]), None)
    source_context = apply_source_catalog_context(local_db, product, source_row) if product else {"source_category": "", "shopify_type": "", "ebay_category_id": "", "ebay_category_name": ""}
    category_id = first_non_empty(meta.get(("ebay", "category_id")), source_context["ebay_category_id"])
    category_name = first_non_empty(meta.get(("ebay", "category_name")), source_context["ebay_category_name"])
    source_category = first_non_empty(meta.get(("source_catalog", "category")), source_context["source_category"])
    issues = []
    warnings = []
    if not variant:
        issues.append("No variant found")
    sku = identifier_key(variant["sku"]) if variant else ""
    if not sku:
        issues.append("Missing SKU")
    price = money(variant["price"]) if variant else ""
    if not price:
        issues.append("Missing price")
    if not category_id:
        issues.append("Missing eBay category mapping")
    for key, label in [("ebay_fulfillment_policy_id", "fulfilment"), ("ebay_payment_policy_id", "payment"), ("ebay_return_policy_id", "return")]:
        if not str(config.get(key, "") or "").strip():
            issues.append(f"Missing eBay {label} policy")
    if not (product["body_html"] or "").strip():
        warnings.append("No product description/body HTML")
    if not product["product_type"] and source_category:
        warnings.append("Shopify product_type still blank despite source category")
    specifics = local_db.get_item_specifics(product["id"]) if product else []
    if not specifics:
        warnings.append("No saved eBay item specifics")
    existing_listing = local_db.ebay_listing_by_sku(sku) if sku else None
    if existing_listing:
        warnings.append(f"Cached eBay listing already exists for SKU {sku} ({existing_listing['status'] or 'unknown status'})")
    return {
        "sku": sku,
        "price": price,
        "quantity": variant["inventory_quantity"] if variant and variant["inventory_quantity"] is not None else 0,
        "title": product["title"] or "",
        "description": product["body_html"] or "",
        "source_category": source_category,
        "shopify_type": product["product_type"] or source_context["shopify_type"],
        "ebay_category_id": category_id,
        "ebay_category_name": category_name,
        "issues": issues,
        "warnings": warnings,
        "specifics": {row["name"]: row["value"] for row in specifics if row["value"]},
        "existing_listing": existing_listing,
    }


def clean_store(value):
    store = str(value or "").strip()
    store = store.removeprefix("https://").removeprefix("http://").strip("/")
    return store


class SimpleHtmlPreview(HTMLParser):
    BLOCK_TAGS = {"p", "div", "section", "article", "br", "li", "ul", "ol", "h1", "h2", "h3", "h4", "tr"}

    def __init__(self):
        super().__init__()
        self.parts = []
        self.in_li = False

    def handle_starttag(self, tag, attrs):
        tag = tag.lower()
        if tag in {"h1", "h2", "h3", "h4"}:
            self._newline()
        elif tag == "li":
            self._newline()
            self.parts.append("- ")
            self.in_li = True
        elif tag == "br":
            self._newline()

    def handle_endtag(self, tag):
        tag = tag.lower()
        if tag in self.BLOCK_TAGS:
            self._newline()
        if tag == "li":
            self.in_li = False

    def handle_data(self, data):
        text = " ".join(str(data).split())
        if text:
            self.parts.append(text + " ")

    def _newline(self):
        if self.parts and not self.parts[-1].endswith("\n"):
            self.parts.append("\n")

    def text(self):
        return "\n".join(line.strip() for line in "".join(self.parts).splitlines() if line.strip())


def render_html_text(html):
    parser = SimpleHtmlPreview()
    try:
        parser.feed(str(html or ""))
        return parser.text()
    except Exception:
        return str(html or "")


def duplicate_key_text(value):
    text = str(value or "").lower()
    text = re.sub(r"[^a-z0-9]+", " ", text)
    stopwords = {"the", "and", "with", "for", "of", "a", "an"}
    words = [word for word in text.split() if word not in stopwords]
    return " ".join(words)


def duplicate_ratio(left, right):
    left = duplicate_key_text(left)
    right = duplicate_key_text(right)
    if not left or not right:
        return 0
    return int(difflib.SequenceMatcher(None, left, right).ratio() * 100)


def title_tokens(value):
    return {token for token in duplicate_key_text(value).split() if len(token) >= 3}


def pack_size_tokens(value):
    text = str(value or "").lower().replace("×", "x")
    return set(re.findall(r"\d+(?:\.\d+)?\s*(?:ml|l|g|kg|mcg|mg|gm|kg|tab|tabs|tablet|tablets|cap|caps|capsule|capsules|pack|pk|x)", text))


def numeric_tokens(value):
    return set(re.findall(r"\d+(?:\.\d+)?", str(value or "").lower()))


def overlap_score(left_tokens, right_tokens):
    if not left_tokens or not right_tokens:
        return 0
    shared = len(left_tokens & right_tokens)
    largest = max(len(left_tokens), len(right_tokens), 1)
    return int((shared / largest) * 100)


def ai_enrich_product(api_key, product_title, vendor="", category="", sku="", target="description", model="gpt-4o-mini"):
    """Call OpenAI to generate pharmacy product copy."""
    if _openai_mod is None:
        raise ImportError("pip install openai to use AI enrichment")
    client = _openai_mod.OpenAI(api_key=api_key)
    prompts = {
        "description": (
            f"You are a pharmacy copywriter for an Australian pharmacy. Write a concise product"
            f" description in HTML for the following product. Use <p> and <ul> tags. Include:"
            f" Overview (1 sentence), How to Use (2-3 dot points), Active Ingredients (if known),"
            f" Warnings (brief). Keep it factual, professional, TGA-compliant. No marketing fluff.\n\n"
            f"Product: {product_title}\nVendor: {vendor}\nCategory: {category}\nSKU: {sku}"
        ),
        "ebay_title": (
            f"Write a single eBay listing title (max 80 characters) for this pharmacy product."
            f" Include brand, product name, key variant or strength if present, and a clear benefit."
            f" No special characters. Output only the title.\n\n"
            f"Product: {product_title}\nVendor: {vendor}\nSKU: {sku}"
        ),
        "specifics": (
            f"Return a JSON object of eBay item specifics for this pharmacy product."
            f" Include keys where known: Brand, Type, Active Ingredient, Dosage Form, Pack Size,"
            f" Unit Type, Target Audience, Country/Region of Manufacture. Return only valid JSON.\n\n"
            f"Product: {product_title}\nVendor: {vendor}\nCategory: {category}\nSKU: {sku}"
        ),
    }
    response = client.chat.completions.create(
        model=model,
        messages=[{"role": "user", "content": prompts.get(target, prompts["description"])}],
        max_tokens=600,
    )
    content = (response.choices[0].message.content or "").strip()
    if target == "specifics":
        try:
            cleaned = content.strip().strip("`")
            if cleaned.lower().startswith("json"):
                cleaned = cleaned[4:].strip()
            return json.loads(cleaned)
        except Exception:
            return {}
    return content


class LocalShopifyDB:
    def __init__(self, path):
        self.path = pathlib.Path(path)
        self.init_db()

    def connect(self):
        conn = sqlite3.connect(self.path)
        conn.row_factory = sqlite3.Row
        return conn

    def init_db(self):
        with self.connect() as conn:
            conn.execute(
                """
                CREATE TABLE IF NOT EXISTS products (
                    id INTEGER PRIMARY KEY,
                    handle TEXT,
                    title TEXT,
                    body_html TEXT,
                    vendor TEXT,
                    product_type TEXT,
                    tags TEXT,
                    status TEXT,
                    raw_json TEXT NOT NULL,
                    dirty INTEGER NOT NULL DEFAULT 0,
                    fetched_at TEXT,
                    local_updated_at TEXT
                )
                """
            )
            conn.execute(
                """
                CREATE TABLE IF NOT EXISTS variants (
                    id INTEGER PRIMARY KEY,
                    product_id INTEGER NOT NULL,
                    title TEXT,
                    sku TEXT,
                    barcode TEXT,
                    price TEXT,
                    compare_at_price TEXT,
                    inventory_policy TEXT,
                    fulfillment_service TEXT,
                    taxable INTEGER,
                    inventory_item_id INTEGER,
                    inventory_quantity INTEGER,
                    cost TEXT,
                    raw_json TEXT NOT NULL,
                    dirty INTEGER NOT NULL DEFAULT 0,
                    FOREIGN KEY(product_id) REFERENCES products(id)
                )
                """
            )
            self.ensure_column(conn, "variants", "cost", "TEXT")
            conn.execute(
                """
                CREATE TABLE IF NOT EXISTS fos_matches (
                    id INTEGER PRIMARY KEY AUTOINCREMENT,
                    product_id INTEGER NOT NULL,
                    variant_id INTEGER,
                    fos_index INTEGER NOT NULL,
                    shopify_title TEXT,
                    shopify_sku TEXT,
                    shopify_barcode TEXT,
                    fos_name TEXT,
                    fos_apn TEXT,
                    fos_pde TEXT,
                    fos_price TEXT,
                    fos_soh TEXT,
                    fos_dept TEXT,
                    score INTEGER,
                    reason TEXT,
                    status TEXT NOT NULL DEFAULT 'REVIEW',
                    created_at TEXT,
                    FOREIGN KEY(product_id) REFERENCES products(id)
                )
                """
            )
            conn.execute("CREATE INDEX IF NOT EXISTS idx_fos_matches_status ON fos_matches(status)")
            conn.execute("CREATE INDEX IF NOT EXISTS idx_fos_matches_variant_id ON fos_matches(variant_id)")
            conn.execute("CREATE INDEX IF NOT EXISTS idx_fos_matches_fos_index ON fos_matches(fos_index)")
            conn.execute(
                """
                CREATE TABLE IF NOT EXISTS ebay_listings (
                    listing_id TEXT PRIMARY KEY,
                    sku TEXT,
                    title TEXT,
                    status TEXT,
                    price TEXT,
                    quantity INTEGER,
                    marketplace_id TEXT,
                    format TEXT,
                    category_id TEXT,
                    listing_url TEXT,
                    offer_id TEXT,
                    inventory_item_group_key TEXT,
                    raw_json TEXT NOT NULL,
                    fetched_at TEXT
                )
                """
            )
            self.ensure_column(conn, "ebay_listings", "offer_id", "TEXT")
            self.ensure_column(conn, "ebay_listings", "inventory_item_group_key", "TEXT")
            conn.execute("CREATE INDEX IF NOT EXISTS idx_ebay_listings_sku ON ebay_listings(sku)")
            conn.execute("CREATE INDEX IF NOT EXISTS idx_ebay_listings_status ON ebay_listings(status)")
            conn.execute(
                """
                CREATE TABLE IF NOT EXISTS product_images (
                    id INTEGER PRIMARY KEY AUTOINCREMENT,
                    product_id INTEGER NOT NULL,
                    file_path TEXT,
                    remote_url TEXT,
                    shopify_image_id INTEGER,
                    ebay_pic_url TEXT,
                    alt_text TEXT,
                    sort_order INTEGER DEFAULT 0,
                    source TEXT DEFAULT 'manual',
                    uploaded_to_shopify INTEGER DEFAULT 0,
                    uploaded_to_ebay INTEGER DEFAULT 0,
                    created_at TEXT,
                    FOREIGN KEY(product_id) REFERENCES products(id)
                )
                """
            )
            conn.execute(
                """
                CREATE TABLE IF NOT EXISTS product_metafields (
                    id INTEGER PRIMARY KEY AUTOINCREMENT,
                    product_id INTEGER NOT NULL,
                    namespace TEXT NOT NULL,
                    key TEXT NOT NULL,
                    value TEXT,
                    type TEXT DEFAULT 'single_line_text_field',
                    shopify_metafield_id INTEGER,
                    dirty INTEGER DEFAULT 0,
                    FOREIGN KEY(product_id) REFERENCES products(id)
                )
                """
            )
            conn.execute(
                "CREATE UNIQUE INDEX IF NOT EXISTS idx_metafields_product_ns_key ON product_metafields(product_id, namespace, key)"
            )
            conn.execute(
                """
                CREATE TABLE IF NOT EXISTS ebay_item_specifics (
                    id INTEGER PRIMARY KEY AUTOINCREMENT,
                    product_id INTEGER NOT NULL,
                    name TEXT NOT NULL,
                    value TEXT,
                    FOREIGN KEY(product_id) REFERENCES products(id)
                )
                """
            )
            conn.execute(
                """
                CREATE TABLE IF NOT EXISTS source_catalog (
                    id INTEGER PRIMARY KEY AUTOINCREMENT,
                    source_name TEXT NOT NULL,
                    import_batch TEXT,
                    barcode TEXT,
                    sku TEXT,
                    title TEXT,
                    price TEXT,
                    cost TEXT,
                    soh INTEGER,
                    vendor TEXT,
                    description TEXT,
                    category TEXT,
                    extra_json TEXT,
                    matched_product_id INTEGER,
                    match_score INTEGER DEFAULT 0,
                    match_status TEXT DEFAULT 'UNMATCHED',
                    created_at TEXT
                )
                """
            )
            conn.execute("CREATE INDEX IF NOT EXISTS idx_source_catalog_barcode ON source_catalog(barcode)")
            conn.execute("CREATE INDEX IF NOT EXISTS idx_source_catalog_sku ON source_catalog(sku)")
            conn.execute("CREATE INDEX IF NOT EXISTS idx_source_catalog_status ON source_catalog(match_status)")
            conn.execute(
                """
                CREATE TABLE IF NOT EXISTS category_map (
                    id INTEGER PRIMARY KEY AUTOINCREMENT,
                    zoffice_dept TEXT UNIQUE,
                    shopify_type TEXT,
                    ebay_category_id TEXT,
                    ebay_category_name TEXT
                )
                """
            )

    def ensure_column(self, conn, table, column, definition):
        columns = [row[1] for row in conn.execute(f"PRAGMA table_info({table})").fetchall()]
        if column not in columns:
            conn.execute(f"ALTER TABLE {table} ADD COLUMN {column} {definition}")

    def replace_from_shopify(self, products):
        now = time.strftime("%Y-%m-%d %H:%M:%S")
        with self.connect() as conn:
            conn.execute("DELETE FROM variants")
            conn.execute("DELETE FROM products")
            for product in products:
                conn.execute(
                    """
                    INSERT OR REPLACE INTO products
                    (id, handle, title, body_html, vendor, product_type, tags, status, raw_json, dirty, fetched_at, local_updated_at)
                    VALUES (?, ?, ?, ?, ?, ?, ?, ?, ?, 0, ?, ?)
                    """,
                    (
                        product.get("id"),
                        product.get("handle", ""),
                        product.get("title", ""),
                        product.get("body_html", ""),
                        product.get("vendor", ""),
                        product.get("product_type", ""),
                        product.get("tags", ""),
                        product.get("status", ""),
                        json.dumps(product, ensure_ascii=False),
                        now,
                        now,
                    ),
                )
                for variant in product.get("variants", []):
                    conn.execute(
                        """
                        INSERT OR REPLACE INTO variants
                        (id, product_id, title, sku, barcode, price, compare_at_price, inventory_policy,
                         fulfillment_service, taxable, inventory_item_id, inventory_quantity, cost, raw_json, dirty)
                        VALUES (?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, 0)
                        """,
                        (
                            variant.get("id"),
                            product.get("id"),
                            variant.get("title", ""),
                            variant.get("sku", ""),
                            variant.get("barcode", ""),
                            variant.get("price", ""),
                            variant.get("compare_at_price", ""),
                            variant.get("inventory_policy", ""),
                            variant.get("fulfillment_service", ""),
                            1 if variant.get("taxable") else 0,
                            variant.get("inventory_item_id"),
                            variant.get("inventory_quantity"),
                            variant.get("cost", ""),
                            json.dumps(variant, ensure_ascii=False),
                        ),
                    )

    def product_rows(self, limit=300, offset=0, search=""):
        where = ""
        params = []
        if search:
            where = "WHERE title LIKE ? OR handle LIKE ? OR vendor LIKE ? OR tags LIKE ?"
            like = f"%{search}%"
            params = [like, like, like, like]
        with self.connect() as conn:
            rows = conn.execute(
                f"""
                SELECT p.*,
                       fv.sku AS first_sku,
                       fv.barcode AS first_barcode,
                       fv.price AS first_price,
                       fv.cost AS first_cost,
                       fv.inventory_quantity AS first_soh,
                       fv.dirty AS first_variant_dirty,
                       (SELECT COUNT(*) FROM variants vv WHERE vv.product_id = p.id) AS variant_count
                FROM products p
                LEFT JOIN variants fv ON fv.id = (
                    SELECT v2.id FROM variants v2 WHERE v2.product_id = p.id ORDER BY v2.id LIMIT 1
                )
                {where}
                ORDER BY p.title COLLATE NOCASE
                LIMIT ? OFFSET ?
                """,
                params + [limit, offset],
            ).fetchall()
            count = conn.execute(f"SELECT COUNT(*) FROM products p {where}", params).fetchone()[0]
        return rows, count

    def all_products_for_matching(self):
        with self.connect() as conn:
            return conn.execute(
                """
                SELECT p.id AS product_id, p.title, p.handle, p.product_type, p.status,
                       v.id AS variant_id, v.sku, v.barcode, v.price, v.inventory_quantity
                FROM products p
                LEFT JOIN variants v ON v.id = (
                    SELECT v2.id FROM variants v2 WHERE v2.product_id = p.id ORDER BY v2.id LIMIT 1
                )
                ORDER BY p.title COLLATE NOCASE
                """
            ).fetchall()

    def replace_fos_matches(self, matches):
        now = time.strftime("%Y-%m-%d %H:%M:%S")
        with self.connect() as conn:
            preserved = conn.execute(
                "SELECT * FROM fos_matches WHERE status IN ('ACCEPTED', 'REJECTED')"
            ).fetchall()
            preserved_by_variant = {row["variant_id"]: row for row in preserved if row["variant_id"]}
            conn.execute("DELETE FROM fos_matches")
            rows_to_insert = []
            for m in matches:
                preserved_row = preserved_by_variant.get(m.get("variant_id"))
                if preserved_row:
                    rows_to_insert.append(
                        (
                            preserved_row["product_id"],
                            preserved_row["variant_id"],
                            preserved_row["fos_index"],
                            preserved_row["shopify_title"],
                            preserved_row["shopify_sku"],
                            preserved_row["shopify_barcode"],
                            preserved_row["fos_name"],
                            preserved_row["fos_apn"],
                            preserved_row["fos_pde"],
                            preserved_row["fos_price"],
                            preserved_row["fos_soh"],
                            preserved_row["fos_dept"],
                            preserved_row["score"],
                            preserved_row["reason"],
                            preserved_row["status"],
                            now,
                        )
                    )
                else:
                    rows_to_insert.append(
                        (
                            m["product_id"],
                            m.get("variant_id"),
                            m["fos_index"],
                            m.get("shopify_title", ""),
                            m.get("shopify_sku", ""),
                            m.get("shopify_barcode", ""),
                            m.get("fos_name", ""),
                            m.get("fos_apn", ""),
                            m.get("fos_pde", ""),
                            m.get("fos_price", ""),
                            m.get("fos_soh", ""),
                            m.get("fos_dept", ""),
                            m.get("score", 0),
                            m.get("reason", ""),
                            m.get("status", "REVIEW"),
                            now,
                        )
                    )
            conn.executemany(
                """
                INSERT INTO fos_matches
                (product_id, variant_id, fos_index, shopify_title, shopify_sku, shopify_barcode,
                 fos_name, fos_apn, fos_pde, fos_price, fos_soh, fos_dept, score, reason, status, created_at)
                VALUES (?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?)
                """,
                rows_to_insert,
            )

    def match_rows(self, status_filter="", limit=500, offset=0):
        where = ""
        params = []
        if status_filter:
            where = "WHERE status = ?"
            params.append(status_filter)
        with self.connect() as conn:
            rows = conn.execute(
                f"SELECT * FROM fos_matches {where} ORDER BY score DESC, shopify_title COLLATE NOCASE LIMIT ? OFFSET ?",
                params + [limit, offset],
            ).fetchall()
            count = conn.execute(f"SELECT COUNT(*) FROM fos_matches {where}", params).fetchone()[0]
        return rows, count

    def set_match_status(self, match_id, status):
        with self.connect() as conn:
            conn.execute("UPDATE fos_matches SET status = ? WHERE id = ?", (status, match_id))

    def update_fos_match(self, match_id, fos_record, score, reason, status="REVIEW"):
        with self.connect() as conn:
            conn.execute(
                """
                UPDATE fos_matches
                SET fos_index=?, fos_name=?, fos_apn=?, fos_pde=?, fos_price=?, fos_soh=?, fos_dept=?, score=?, reason=?, status=?
                WHERE id=?
                """,
                (
                    fos_record.get("index", -1),
                    fos_record.get("name", ""),
                    fos_record.get("apn", ""),
                    fos_record.get("pde", ""),
                    fos_record.get("price", ""),
                    fos_record.get("soh", ""),
                    fos_record.get("dept", ""),
                    int(score),
                    reason,
                    status,
                    match_id,
                ),
            )

    def get_product(self, product_id):
        with self.connect() as conn:
            product = conn.execute("SELECT * FROM products WHERE id = ?", (product_id,)).fetchone()
            variants = conn.execute("SELECT * FROM variants WHERE product_id = ? ORDER BY id", (product_id,)).fetchall()
        return product, variants

    def save_product_edits(self, product_id, fields, body_html):
        now = time.strftime("%Y-%m-%d %H:%M:%S")
        with self.connect() as conn:
            row = conn.execute("SELECT raw_json FROM products WHERE id = ?", (product_id,)).fetchone()
            raw = json.loads(row["raw_json"]) if row else {}
            raw.update(fields)
            raw["body_html"] = body_html
            conn.execute(
                """
                UPDATE products
                SET handle=?, title=?, body_html=?, vendor=?, product_type=?, tags=?, status=?,
                    raw_json=?, dirty=1, local_updated_at=?
                WHERE id=?
                """,
                (
                    fields.get("handle", ""),
                    fields.get("title", ""),
                    body_html,
                    fields.get("vendor", ""),
                    fields.get("product_type", ""),
                    fields.get("tags", ""),
                    fields.get("status", ""),
                    json.dumps(raw, ensure_ascii=False),
                    now,
                    product_id,
                ),
            )

    def save_variant_edits(self, variant_id, fields):
        with self.connect() as conn:
            row = conn.execute("SELECT raw_json FROM variants WHERE id = ?", (variant_id,)).fetchone()
            raw = json.loads(row["raw_json"]) if row else {}
            raw.update(fields)
            conn.execute(
                """
                UPDATE variants
                SET title=?, sku=?, barcode=?, price=?, compare_at_price=?, inventory_policy=?,
                    fulfillment_service=?, taxable=?, inventory_quantity=?, cost=?, raw_json=?, dirty=1
                WHERE id=?
                """,
                (
                    fields.get("title", ""),
                    identifier_key(fields.get("sku", "")),
                    identifier_key(fields.get("barcode", "")),
                    money(fields.get("price", "")),
                    fields.get("compare_at_price", ""),
                    fields.get("inventory_policy", ""),
                    fields.get("fulfillment_service", ""),
                    1 if fields.get("taxable") else 0,
                    stock_int(fields.get("inventory_quantity")),
                    fields.get("cost", ""),
                    json.dumps(raw, ensure_ascii=False),
                    variant_id,
                ),
            )

    def variant_identifier_conflicts(self, variant_id, sku="", barcode=""):
        sku = identifier_key(sku)
        barcode = identifier_key(barcode)
        conflicts = []
        with self.connect() as conn:
            if sku:
                row = conn.execute(
                    "SELECT id, product_id, title, sku FROM variants WHERE id != ? AND UPPER(REPLACE(IFNULL(sku, ''), ' ', '')) = ? LIMIT 1",
                    (variant_id, sku),
                ).fetchone()
                if row:
                    conflicts.append(f"SKU already used by variant {row['id']} ({row['title'] or row['sku']})")
            if barcode:
                row = conn.execute(
                    "SELECT id, product_id, title, barcode FROM variants WHERE id != ? AND UPPER(REPLACE(IFNULL(barcode, ''), ' ', '')) = ? LIMIT 1",
                    (variant_id, barcode),
                ).fetchone()
                if row:
                    conflicts.append(f"Barcode already used by variant {row['id']} ({row['title'] or row['barcode']})")
        return conflicts

    def bulk_update_products(self, product_ids, product_fields=None, first_variant_fields=None):
        product_fields = product_fields or {}
        first_variant_fields = first_variant_fields or {}
        for product_id in product_ids:
            product, variants = self.get_product(product_id)
            if product and product_fields:
                fields = {
                    "title": product["title"],
                    "handle": product["handle"],
                    "vendor": product["vendor"],
                    "product_type": product["product_type"],
                    "tags": product["tags"],
                    "status": product["status"],
                }
                fields.update({k: v for k, v in product_fields.items() if v != ""})
                self.save_product_edits(product_id, fields, product["body_html"] or "")
            if variants and first_variant_fields:
                first = variants[0]
                fields = {
                    "title": first["title"],
                    "sku": first["sku"],
                    "barcode": first["barcode"],
                    "price": first["price"],
                    "compare_at_price": first["compare_at_price"],
                    "inventory_policy": first["inventory_policy"],
                    "fulfillment_service": first["fulfillment_service"],
                    "taxable": bool(first["taxable"]),
                    "inventory_quantity": first["inventory_quantity"],
                    "cost": first["cost"],
                }
                fields.update({k: v for k, v in first_variant_fields.items() if v != ""})
                self.save_variant_edits(first["id"], fields)

    def dirty_products(self, only_product_id=None):
        params = []
        where = "WHERE dirty = 1"
        if only_product_id:
            where += " AND id = ?"
            params.append(only_product_id)
        with self.connect() as conn:
            return conn.execute(f"SELECT * FROM products {where}", params).fetchall()

    def dirty_variants(self, only_product_id=None):
        params = []
        where = "WHERE dirty = 1"
        if only_product_id:
            where += " AND product_id = ?"
            params.append(only_product_id)
        with self.connect() as conn:
            return conn.execute(f"SELECT * FROM variants {where}", params).fetchall()

    def mark_clean(self, product_ids=None, variant_ids=None):
        with self.connect() as conn:
            if product_ids:
                conn.executemany("UPDATE products SET dirty = 0 WHERE id = ?", [(pid,) for pid in product_ids])
            if variant_ids:
                conn.executemany("UPDATE variants SET dirty = 0 WHERE id = ?", [(vid,) for vid in variant_ids])

    def delete_products_local(self, product_ids):
        with self.connect() as conn:
            conn.executemany("DELETE FROM variants WHERE product_id = ?", [(pid,) for pid in product_ids])
            conn.executemany("DELETE FROM products WHERE id = ?", [(pid,) for pid in product_ids])

    def replace_ebay_listings(self, listings):
        now = time.strftime("%Y-%m-%d %H:%M:%S")
        with self.connect() as conn:
            conn.execute("DELETE FROM ebay_listings")
            conn.executemany(
                """
                INSERT OR REPLACE INTO ebay_listings
                (listing_id, sku, title, status, price, quantity, marketplace_id, format, category_id, listing_url, offer_id, inventory_item_group_key, raw_json, fetched_at)
                VALUES (?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?)
                """,
                [
                    (
                        item.get("listing_id", ""),
                        item.get("sku", ""),
                        item.get("title", ""),
                        item.get("status", ""),
                        item.get("price", ""),
                        item.get("quantity"),
                        item.get("marketplace_id", ""),
                        item.get("format", ""),
                        item.get("category_id", ""),
                        item.get("listing_url", ""),
                        item.get("offer_id", ""),
                        item.get("inventory_item_group_key", ""),
                        json.dumps(item.get("raw_json", {}), ensure_ascii=False),
                        now,
                    )
                    for item in listings
                ],
            )

    def ebay_listing_rows(self, limit=300, offset=0):
        with self.connect() as conn:
            rows = conn.execute(
                "SELECT * FROM ebay_listings ORDER BY title COLLATE NOCASE LIMIT ? OFFSET ?",
                (limit, offset),
            ).fetchall()
            count = conn.execute("SELECT COUNT(*) FROM ebay_listings").fetchone()[0]
        return rows, count

    def ebay_listing_by_sku(self, sku):
        sku = identifier_key(sku)
        if not sku:
            return None
        with self.connect() as conn:
            return conn.execute(
                "SELECT * FROM ebay_listings WHERE UPPER(REPLACE(IFNULL(sku,''), ' ', ''))=? ORDER BY fetched_at DESC, listing_id DESC LIMIT 1",
                (sku,),
            ).fetchone()

    def get_images(self, product_id):
        with self.connect() as conn:
            return conn.execute(
                "SELECT * FROM product_images WHERE product_id=? ORDER BY sort_order, id",
                (product_id,),
            ).fetchall()

    def add_image(self, product_id, file_path="", remote_url="", alt_text="", source="manual"):
        now = time.strftime("%Y-%m-%d %H:%M:%S")
        with self.connect() as conn:
            max_order = conn.execute(
                "SELECT COALESCE(MAX(sort_order),0) FROM product_images WHERE product_id=?",
                (product_id,),
            ).fetchone()[0]
            conn.execute(
                "INSERT INTO product_images (product_id,file_path,remote_url,alt_text,source,sort_order,created_at) VALUES (?,?,?,?,?,?,?)",
                (product_id, file_path, remote_url, alt_text, source, max_order + 1, now),
            )

    def delete_image(self, image_id):
        with self.connect() as conn:
            conn.execute("DELETE FROM product_images WHERE id=?", (image_id,))

    def mark_image_shopify_uploaded(self, image_id, shopify_image_id):
        with self.connect() as conn:
            conn.execute(
                "UPDATE product_images SET shopify_image_id=?, uploaded_to_shopify=1 WHERE id=?",
                (shopify_image_id, image_id),
            )

    def mark_image_ebay_uploaded(self, image_id, ebay_pic_url):
        with self.connect() as conn:
            conn.execute(
                "UPDATE product_images SET ebay_pic_url=?, uploaded_to_ebay=1 WHERE id=?",
                (ebay_pic_url, image_id),
            )

    def get_metafields(self, product_id):
        with self.connect() as conn:
            return conn.execute(
                "SELECT * FROM product_metafields WHERE product_id=? ORDER BY namespace, key",
                (product_id,),
            ).fetchall()

    def upsert_metafield(self, product_id, namespace, key, value, mtype="single_line_text_field"):
        with self.connect() as conn:
            conn.execute(
                "INSERT INTO product_metafields(product_id,namespace,key,value,type,dirty) VALUES(?,?,?,?,?,1) "
                "ON CONFLICT(product_id,namespace,key) DO UPDATE SET value=excluded.value, type=excluded.type, dirty=1",
                (product_id, namespace, key, value, mtype),
            )

    def dirty_metafields(self, product_id=None):
        where = "WHERE dirty=1"
        params = []
        if product_id:
            where += " AND product_id=?"
            params.append(product_id)
        with self.connect() as conn:
            return conn.execute(f"SELECT * FROM product_metafields {where}", params).fetchall()

    def mark_metafield_clean(self, mf_id, shopify_id=None):
        with self.connect() as conn:
            conn.execute(
                "UPDATE product_metafields SET dirty=0, shopify_metafield_id=COALESCE(?,shopify_metafield_id) WHERE id=?",
                (shopify_id, mf_id),
            )

    def delete_metafield(self, mf_id):
        with self.connect() as conn:
            conn.execute("DELETE FROM product_metafields WHERE id=?", (mf_id,))

    def get_item_specifics(self, product_id):
        with self.connect() as conn:
            return conn.execute(
                "SELECT * FROM ebay_item_specifics WHERE product_id=? ORDER BY name",
                (product_id,),
            ).fetchall()

    def set_item_specifics(self, product_id, specifics_dict):
        with self.connect() as conn:
            conn.execute("DELETE FROM ebay_item_specifics WHERE product_id=?", (product_id,))
            conn.executemany(
                "INSERT INTO ebay_item_specifics(product_id,name,value) VALUES(?,?,?)",
                [(product_id, k, v) for k, v in specifics_dict.items() if v],
            )

    def import_source_catalog(self, records, source_name, batch_label):
        now = time.strftime("%Y-%m-%d %H:%M:%S")
        with self.connect() as conn:
            conn.execute("DELETE FROM source_catalog WHERE source_name=? AND import_batch=?", (source_name, batch_label))
            conn.executemany(
                "INSERT INTO source_catalog (source_name,import_batch,barcode,sku,title,price,cost,soh,vendor,description,category,extra_json,created_at) VALUES(?,?,?,?,?,?,?,?,?,?,?,?,?)",
                [
                    (
                        source_name, batch_label,
                        identifier_key(r.get("barcode", "")), identifier_key(r.get("sku", "")),
                        r.get("title", ""), r.get("price", ""), r.get("cost", ""),
                        stock_int(r.get("soh", "")), r.get("vendor", ""),
                        r.get("description", ""), r.get("category", ""),
                        json.dumps({k: v for k, v in r.items() if k not in {"barcode", "sku", "title", "price", "cost", "soh", "vendor", "description", "category"}}, ensure_ascii=False),
                        now,
                    )
                    for r in records
                ],
            )

    def source_catalog_rows(self, status_filter="", limit=400, offset=0):
        where = ""
        params = []
        if status_filter:
            where = "WHERE match_status=?"
            params.append(status_filter)
        with self.connect() as conn:
            rows = conn.execute(
                f"SELECT * FROM source_catalog {where} ORDER BY title COLLATE NOCASE LIMIT ? OFFSET ?",
                params + [limit, offset],
            ).fetchall()
            count = conn.execute(f"SELECT COUNT(*) FROM source_catalog {where}", params).fetchone()[0]
        return rows, count

    def set_source_match(self, source_id, product_id, score, status):
        with self.connect() as conn:
            conn.execute(
                "UPDATE source_catalog SET matched_product_id=?,match_score=?,match_status=? WHERE id=?",
                (product_id, score, status, source_id),
            )

    def get_category_map(self):
        with self.connect() as conn:
            return conn.execute("SELECT * FROM category_map ORDER BY zoffice_dept").fetchall()

    def upsert_category_map(self, zoffice_dept, shopify_type, ebay_cat_id, ebay_cat_name):
        with self.connect() as conn:
            conn.execute(
                "INSERT INTO category_map(zoffice_dept,shopify_type,ebay_category_id,ebay_category_name) VALUES(?,?,?,?) "
                "ON CONFLICT(zoffice_dept) DO UPDATE SET shopify_type=excluded.shopify_type, "
                "ebay_category_id=excluded.ebay_category_id, ebay_category_name=excluded.ebay_category_name",
                (zoffice_dept, shopify_type, ebay_cat_id, ebay_cat_name),
            )

    def delete_category_map(self, map_id):
        with self.connect() as conn:
            conn.execute("DELETE FROM category_map WHERE id=?", (map_id,))

    def lookup_category(self, zoffice_dept):
        with self.connect() as conn:
            return conn.execute(
                "SELECT * FROM category_map WHERE LOWER(zoffice_dept)=LOWER(?)",
                (zoffice_dept,),
            ).fetchone()

    def merge_products_local(self, keep_id, remove_id, product_fields, variant_fields, remove_other=True):
        keep_product, keep_variants = self.get_product(keep_id)
        source_product, source_variants = self.get_product(remove_id)
        if not keep_product or not source_product:
            raise ValueError("Both products must exist in the local Shopify DB.")
        merged_product = {
            "title": keep_product["title"],
            "handle": keep_product["handle"],
            "vendor": keep_product["vendor"],
            "product_type": keep_product["product_type"],
            "tags": keep_product["tags"],
            "status": keep_product["status"],
        }
        merged_body = keep_product["body_html"] or ""
        for field in product_fields:
            if field == "body_html":
                merged_body = source_product["body_html"] or ""
            else:
                merged_product[field] = source_product[field] or ""
        self.save_product_edits(keep_id, merged_product, merged_body)
        if keep_variants and source_variants and variant_fields:
            keep_variant = keep_variants[0]
            source_variant = source_variants[0]
            merged_variant = {
                "title": keep_variant["title"],
                "sku": keep_variant["sku"],
                "barcode": keep_variant["barcode"],
                "price": keep_variant["price"],
                "compare_at_price": keep_variant["compare_at_price"],
                "inventory_policy": keep_variant["inventory_policy"],
                "fulfillment_service": keep_variant["fulfillment_service"],
                "taxable": bool(keep_variant["taxable"]),
                "inventory_quantity": keep_variant["inventory_quantity"],
                "cost": keep_variant["cost"],
            }
            for field in variant_fields:
                merged_variant[field] = source_variant[field]
            self.save_variant_edits(keep_variant["id"], merged_variant)
        if remove_other:
            self.delete_products_local([remove_id])

    def duplicate_candidates(self, limit=500):
        rows, count = self.product_rows(limit=100000, offset=0, search="")
        products = []
        for row in rows:
            title = row["title"] or ""
            price = money(row["first_price"] or "")
            products.append(
                {
                    "id": row["id"],
                    "title": title,
                    "handle": row["handle"] or "",
                    "sku": identifier_key(row["first_sku"]),
                    "barcode": identifier_key(row["first_barcode"]),
                    "price": price,
                    "price_value": float(price) if price else None,
                    "status": row["status"] or "",
                    "category": row["product_type"] or "",
                    "norm_title": duplicate_key_text(title),
                    "title_tokens": title_tokens(title),
                    "size_tokens": pack_size_tokens(title),
                    "number_tokens": numeric_tokens(title),
                }
            )
        candidates = {}

        def add(left, right, reason, score, notes=""):
            if left["id"] == right["id"]:
                return
            key = tuple(sorted((left["id"], right["id"])))
            existing = candidates.get(key)
            if existing and existing["score"] >= score:
                return
            candidates[key] = {
                "left_id": left["id"],
                "right_id": right["id"],
                "left_title": left["title"],
                "right_title": right["title"],
                "left_sku": left["sku"],
                "right_sku": right["sku"],
                "left_barcode": left["barcode"],
                "right_barcode": right["barcode"],
                "left_price": left["price"],
                "right_price": right["price"],
                "left_category": left["category"],
                "right_category": right["category"],
                "reason": reason,
                "notes": notes,
                "score": score,
            }

        for field, label, score in [("barcode", "Same barcode", 100), ("sku", "Same SKU", 97), ("norm_title", "Same normalized title", 94)]:
            buckets = {}
            for product in products:
                value = product[field]
                if value:
                    buckets.setdefault(value, []).append(product)
            for bucket in buckets.values():
                if len(bucket) < 2 or len(bucket) > 20:
                    continue
                for i, left in enumerate(bucket):
                    for right in bucket[i + 1 :]:
                        notes = []
                        if left["category"] and right["category"] and left["category"] == right["category"]:
                            notes.append("same category")
                        if left["price_value"] is not None and right["price_value"] is not None and abs(left["price_value"] - right["price_value"]) <= 0.05:
                            notes.append("same price")
                        add(left, right, label, score, ", ".join(notes))

        by_prefix = {}
        for product in products:
            prefix = product["norm_title"][:14]
            if len(prefix) >= 6:
                by_prefix.setdefault(prefix, []).append(product)
        for bucket in by_prefix.values():
            if len(bucket) < 2 or len(bucket) > 60:
                continue
            for i, left in enumerate(bucket):
                for right in bucket[i + 1 :]:
                    base = duplicate_ratio(left["title"], right["title"])
                    token_overlap = overlap_score(left["title_tokens"], right["title_tokens"])
                    size_overlap = overlap_score(left["size_tokens"], right["size_tokens"])
                    number_overlap = overlap_score(left["number_tokens"], right["number_tokens"])
                    score = base + int(token_overlap * 0.25)
                    notes = []
                    if token_overlap:
                        notes.append(f"token overlap {token_overlap}%")
                    if size_overlap:
                        score += 8
                        notes.append("matching size")
                    elif left["size_tokens"] and right["size_tokens"]:
                        score -= 15
                    if number_overlap:
                        notes.append("matching numbers")
                    elif left["number_tokens"] and right["number_tokens"]:
                        score -= 10
                    if left["category"] and right["category"] and left["category"] == right["category"]:
                        score += 4
                        notes.append("same category")
                    if left["price_value"] is not None and right["price_value"] is not None:
                        gap = abs(left["price_value"] - right["price_value"])
                        if gap <= 0.05:
                            score += 6
                            notes.append("same price")
                        elif gap >= 10:
                            score -= 8
                    if left["barcode"] and right["barcode"] and left["barcode"] == right["barcode"]:
                        score += 25
                        notes.append("same barcode")
                    if left["sku"] and right["sku"] and left["sku"] == right["sku"]:
                        score += 18
                        notes.append("same sku")
                    score = max(0, min(100, score))
                    if score >= 84:
                        add(left, right, "Likely duplicate", score, ", ".join(notes[:4]))

        out = sorted(candidates.values(), key=lambda item: (-item["score"], item["left_title"].lower(), item["right_title"].lower()))
        return out[:limit]


class UiLogger:
    def __init__(self):
        self.widget = None
        self.lines = []

    def attach(self, widget):
        self.widget = widget

    def log(self, message, tag="info"):
        line = f"[{time.strftime('%H:%M:%S')}] {message}"
        self.lines.append(line)
        logging.info(line)
        if self.widget:
            self.widget.after(0, self._append, line, tag)

    def _append(self, line, tag):
        self.widget.configure(state="normal")
        self.widget.insert("end", line + "\n", tag)
        self.widget.see("end")
        self.widget.configure(state="disabled")

    def save(self):
        if not self.lines:
            return None
        path = SCRIPT_DIR / f"sync_log_{time.strftime('%Y%m%d_%H%M%S')}.txt"
        path.write_text("\n".join(self.lines), encoding="utf-8")
        return path


class EbayClient:
    def __init__(self, config, logger, token_callback=None):
        self.config = config
        self.logger = logger
        self.token_callback = token_callback

    @property
    def environment(self):
        env = (self.config.get("ebay_environment") or "sandbox").strip().lower()
        return "production" if env == "production" else "sandbox"

    @property
    def api_base(self):
        return "https://api.ebay.com" if self.environment == "production" else "https://api.sandbox.ebay.com"

    @property
    def auth_base(self):
        return "https://auth.ebay.com" if self.environment == "production" else "https://auth.sandbox.ebay.com"

    def has_user_token(self):
        token = self.config.get("ebay_access_token", "")
        expires_at = float(self.config.get("ebay_token_expires_at") or 0)
        return bool(token and time.time() < expires_at - 120)

    def headers(self):
        token = self.config.get("ebay_access_token", "")
        if not token:
            raise PermissionError("Connect eBay sandbox OAuth first in Settings.")
        return {
            "Authorization": f"Bearer {token}",
            "Content-Type": "application/json",
            "Accept": "application/json",
        }

    def authorization_url(self):
        client_id = self.config.get("ebay_client_id", "").strip()
        redirect_uri = self.config.get("ebay_redirect_uri", "").strip()
        if not client_id or not redirect_uri:
            raise PermissionError("Enter eBay Client ID and Redirect URI in Settings first.")
        scope = "https://api.ebay.com/oauth/api_scope/sell.inventory.readonly https://api.ebay.com/oauth/api_scope/sell.inventory"
        return (
            f"{self.auth_base}/oauth2/authorize?client_id={quote(client_id, safe='')}&response_type=code"
            f"&redirect_uri={quote(redirect_uri, safe='')}&scope={quote(scope, safe='')}"
        )

    def exchange_code(self, code):
        client_id = self.config.get("ebay_client_id", "").strip()
        client_secret = self.config.get("ebay_client_secret", "").strip()
        redirect_uri = self.config.get("ebay_redirect_uri", "").strip()
        if not client_id or not client_secret or not redirect_uri:
            raise PermissionError("Enter eBay Client ID, Client Secret, and Redirect URI in Settings first.")
        auth = requests.auth.HTTPBasicAuth(client_id, client_secret)
        response = requests.post(
            f"{self.auth_base}/identity/v1/oauth2/token",
            data={
                "grant_type": "authorization_code",
                "code": code,
                "redirect_uri": redirect_uri,
            },
            auth=auth,
            timeout=20,
        )
        if response.status_code >= 400:
            raise RuntimeError(f"eBay token exchange failed: HTTP {response.status_code}: {response.text[:500]}")
        data = response.json()
        self.config["ebay_access_token"] = data.get("access_token", "")
        self.config["ebay_refresh_token"] = data.get("refresh_token", self.config.get("ebay_refresh_token", ""))
        self.config["ebay_token_expires_at"] = int(time.time() + int(data.get("expires_in") or 7200))
        if self.token_callback:
            self.token_callback(self.config)
        return data

    def get_inventory_items(self, limit=200):
        items = []
        offset = 0
        while True:
            response = requests.get(
                f"{self.api_base}/sell/inventory/v1/inventory_item",
                headers=self.headers(),
                params={"limit": str(limit), "offset": str(offset)},
                timeout=30,
            )
            if response.status_code >= 400:
                raise RuntimeError(f"eBay inventory pull failed: HTTP {response.status_code}: {response.text[:500]}")
            data = response.json()
            batch = data.get("inventoryItems", [])
            items.extend(batch)
            if len(batch) < limit:
                break
            offset += 1
        return items

    def get_offers(self, limit=200):
        offers = []
        offset = 0
        while True:
            response = requests.get(
                f"{self.api_base}/sell/inventory/v1/offer",
                headers=self.headers(),
                params={"limit": str(limit), "offset": str(offset)},
                timeout=30,
            )
            if response.status_code >= 400:
                raise RuntimeError(f"eBay offers pull failed: HTTP {response.status_code}: {response.text[:500]}")
            data = response.json()
            batch = data.get("offers", [])
            offers.extend(batch)
            if len(batch) < limit:
                break
            offset += 1
        return offers

    def pull_listing_snapshot(self):
        inventory_items = self.get_inventory_items()
        offers = self.get_offers()
        return self.normalize_listing_rows(inventory_items, offers)

    def normalize_listing_rows(self, inventory_items, offers=None):
        offers = offers or []
        offers_by_sku = {}
        for offer in offers:
            sku = offer.get("sku", "")
            if sku and sku not in offers_by_sku:
                offers_by_sku[sku] = offer
        out = []
        seen = set()
        for item in inventory_items:
            availability = item.get("availability", {}).get("shipToLocationAvailability", {})
            product = item.get("product", {})
            sku = item.get("sku", "")
            offer = offers_by_sku.get(sku, {})
            listing_id = str(offer.get("listingId") or offer.get("offerId") or sku)
            out.append(
                {
                    "listing_id": listing_id,
                    "sku": sku,
                    "title": product.get("title", ""),
                    "status": offer.get("status", item.get("condition", "")),
                    "price": money((offer.get("pricingSummary", {}) or {}).get("price", {}).get("value", "")),
                    "quantity": availability.get("quantity"),
                    "marketplace_id": offer.get("marketplaceId", "EBAY_AU"),
                    "format": offer.get("format", "INVENTORY_ITEM"),
                    "category_id": offer.get("categoryId", ""),
                    "listing_url": offer.get("listingUrl", ""),
                    "offer_id": offer.get("offerId", ""),
                    "inventory_item_group_key": item.get("inventoryItemGroupKeys", [""])[0] if item.get("inventoryItemGroupKeys") else "",
                    "raw_json": {"inventory_item": item, "offer": offer},
                }
            )
            seen.add(sku)
        for offer in offers:
            sku = offer.get("sku", "")
            if sku in seen:
                continue
            listing_id = str(offer.get("listingId") or offer.get("offerId") or sku or len(out) + 1)
            out.append(
                {
                    "listing_id": listing_id,
                    "sku": sku,
                    "title": offer.get("listingDescription", "")[:120] or f"Offer {offer.get('offerId', '')}",
                    "status": offer.get("status", ""),
                    "price": money((offer.get("pricingSummary", {}) or {}).get("price", {}).get("value", "")),
                    "quantity": offer.get("availableQuantity"),
                    "marketplace_id": offer.get("marketplaceId", "EBAY_AU"),
                    "format": offer.get("format", ""),
                    "category_id": offer.get("categoryId", ""),
                    "listing_url": offer.get("listingUrl", ""),
                    "offer_id": offer.get("offerId", ""),
                    "inventory_item_group_key": offer.get("inventoryItemGroupKey", ""),
                    "raw_json": {"offer": offer},
                }
            )
        return out

    def upload_picture(self, file_path):
        body = f"<PictureName>{xml_escape(pathlib.Path(file_path).stem)}</PictureName>"
        root = self.trading_request("UploadSiteHostedPictures", body, timeout=60)
        url = xml_text(root, "e:SiteHostedPictureDetails/e:FullURL")
        if not url:
            raise RuntimeError("eBay picture upload returned no URL")
        return url

    def revise_listing_full(self, listing_id, title=None, description=None, item_specifics=None, pic_urls=None):
        parts = [f"<ItemID>{xml_escape(str(listing_id))}</ItemID>"]
        if title:
            parts.append(f"<Title>{xml_escape(title[:80])}</Title>")
        if description:
            parts.append(f"<Description><![CDATA[{description}]]></Description>")
        if pic_urls:
            pic_xml = "".join(f"<PictureURL>{xml_escape(u)}</PictureURL>" for u in pic_urls[:12])
            parts.append(f"<PictureDetails>{pic_xml}</PictureDetails>")
        if item_specifics:
            ns_xml = "".join(
                f"<NameValueList><Name>{xml_escape(k)}</Name><Value>{xml_escape(str(v))}</Value></NameValueList>"
                for k, v in item_specifics.items() if v
            )
            parts.append(f"<ItemSpecifics>{ns_xml}</ItemSpecifics>")
        self.trading_request("ReviseFixedPriceItem", "".join(parts), timeout=45)

    def create_inventory_item(self, sku, title, description, condition="NEW", pic_urls=None, item_specifics=None, weight_grams=None, category_id=""):
        payload = {
            "product": {
                "title": title[:80],
                "description": description,
                "aspects": item_specifics or {},
                "imageUrls": pic_urls or [],
            },
            "condition": condition,
            "availability": {"shipToLocationAvailability": {"quantity": 0}},
        }
        if category_id:
            payload["product"]["brand"] = payload["product"].get("brand", "")
            payload["product"]["category"] = str(category_id)
        if weight_grams:
            payload["packageWeightAndSize"] = {"weight": {"value": round(weight_grams / 1000, 3), "unit": "KILOGRAM"}}
        resp = requests.put(
            f"{self.api_base}/sell/inventory/v1/inventory_item/{quote(str(sku), safe='')}",
            headers=self.headers(),
            json=payload,
            timeout=30,
        )
        if resp.status_code not in (200, 204):
            raise RuntimeError(f"eBay create inventory item failed: HTTP {resp.status_code}: {resp.text[:400]}")
        return sku

    def create_offer(self, sku, category_id, price, quantity, marketplace_id="EBAY_AU", fulfillment_policy_id="", payment_policy_id="", return_policy_id="", listing_description=""):
        payload = {
            "sku": sku,
            "marketplaceId": marketplace_id,
            "format": "FIXED_PRICE",
            "availableQuantity": int(quantity or 0),
            "listingDescription": listing_description,
            "categoryId": str(category_id),
            "pricingSummary": {"price": {"value": str(price), "currency": "AUD"}},
            "quantityLimitPerBuyer": 5,
            "merchantLocationKey": "DEFAULT",
        }
        if fulfillment_policy_id or payment_policy_id or return_policy_id:
            payload["listingPolicies"] = {}
        if fulfillment_policy_id:
            payload["listingPolicies"]["fulfillmentPolicyId"] = fulfillment_policy_id
        if payment_policy_id:
            payload["listingPolicies"]["paymentPolicyId"] = payment_policy_id
        if return_policy_id:
            payload["listingPolicies"]["returnPolicyId"] = return_policy_id
        resp = requests.post(f"{self.api_base}/sell/inventory/v1/offer", headers=self.headers(), json=payload, timeout=30)
        if resp.status_code not in (200, 201):
            raise RuntimeError(f"eBay create offer failed: HTTP {resp.status_code}: {resp.text[:400]}")
        return resp.json().get("offerId", "")

    def publish_offer(self, offer_id):
        resp = requests.post(f"{self.api_base}/sell/inventory/v1/offer/{offer_id}/publish", headers=self.headers(), timeout=30)
        if resp.status_code not in (200, 201):
            raise RuntimeError(f"eBay publish offer failed: HTTP {resp.status_code}: {resp.text[:400]}")
        return resp.json().get("listingId", "")

    def get_fulfillment_policies(self, marketplace_id="EBAY_AU"):
        resp = requests.get(
            f"{self.api_base}/sell/account/v1/fulfillment_policy",
            headers=self.headers(),
            params={"marketplace_id": marketplace_id},
            timeout=20,
        )
        if resp.status_code >= 400:
            return []
        return resp.json().get("fulfillmentPolicies", [])


class ShopifyClient:
    def __init__(self, config, logger, token_callback=None, rate_callback=None):
        self.config = config
        self.logger = logger
        self.token_callback = token_callback
        self.rate_callback = rate_callback
        self.api_calls = 0
        self.last_call = 0.0

    @property
    def store(self):
        return clean_store(self.config.get("store_url", ""))

    @property
    def version(self):
        return self.config.get("api_version", "2024-10").strip() or "2024-10"

    @property
    def base_url(self):
        return f"https://{self.store}/admin/api/{self.version}"

    def ensure_token(self, force=False):
        token = self.config.get("access_token", "")
        expires_at = float(self.config.get("token_expires_at") or 0)
        if token and not force and time.time() < expires_at - 300:
            return token

        client_id = self.config.get("client_id", "").strip()
        client_secret = self.config.get("client_secret", "").strip()
        if not self.store or not client_id or not client_secret:
            raise PermissionError("Enter Shopify Store URL, Client ID, and Client Secret in Settings.")

        url = f"https://{self.store}/admin/oauth/access_token"
        payload = {
            "grant_type": "client_credentials",
            "client_id": client_id,
            "client_secret": client_secret,
        }
        self.logger.log("Requesting Shopify Admin API access token from Client ID/Secret...")
        response = requests.post(url, data=payload, timeout=15)
        self._record(response)
        if response.status_code == 401:
            raise PermissionError("Shopify rejected the Client ID/Secret. Check Settings and confirm the app is installed.")
        if response.status_code == 403:
            raise PermissionError("Shopify refused token access. Confirm the app is installed on this store and scopes were released.")
        self._raise(response)
        data = response.json()
        token = data.get("access_token")
        if not token:
            raise PermissionError("Shopify token response did not include access_token.")
        expires_in = int(data.get("expires_in") or 86399)
        self.config["access_token"] = token
        self.config["token_expires_at"] = int(time.time() + expires_in)
        if self.token_callback:
            self.token_callback(self.config)
        self.logger.log(f"Shopify token acquired; expires in about {expires_in // 3600} hours.", "success")
        return token

    def headers(self):
        return {
            "X-Shopify-Access-Token": self.ensure_token(),
            "Content-Type": "application/json",
            "Accept": "application/json",
        }

    def wait_rate(self):
        elapsed = time.time() - self.last_call
        if elapsed < 0.55:
            time.sleep(0.55 - elapsed)

    def _record(self, response=None):
        self.api_calls += 1
        self.last_call = time.time()
        label = f"API calls: {self.api_calls}"
        if response is not None and response.headers.get("X-Shopify-Shop-Api-Call-Limit"):
            label += f" | bucket {response.headers['X-Shopify-Shop-Api-Call-Limit']}"
        if self.rate_callback:
            self.rate_callback(label)

    def request(self, method, path_or_url, **kwargs):
        url = path_or_url if str(path_or_url).startswith("http") else self.base_url + path_or_url
        kwargs.setdefault("timeout", 15)
        kwargs["headers"] = self.headers()
        for attempt in range(2):
            self.wait_rate()
            try:
                response = requests.request(method, url, **kwargs)
            except requests.RequestException as exc:
                if attempt == 0:
                    self.logger.log(f"Network timeout/error, retrying once: {exc}", "warning")
                    time.sleep(1.5)
                    continue
                raise
            self._record(response)
            if response.status_code == 401 and attempt == 0:
                kwargs["headers"]["X-Shopify-Access-Token"] = self.ensure_token(force=True)
                continue
            if response.status_code == 429:
                retry_after = response.headers.get("Retry-After", "2")
                try:
                    wait_for = float(retry_after) + 1
                except ValueError:
                    wait_for = 3
                self.logger.log(f"Shopify rate limit hit; waiting {wait_for:.1f}s", "warning")
                time.sleep(wait_for)
                continue
            return response
        return response

    def _raise(self, response):
        if 200 <= response.status_code < 300:
            return
        raise RuntimeError(f"HTTP {response.status_code}: {response.text[:500]}")

    def next_link(self, header):
        for part in (header or "").split(","):
            if 'rel="next"' in part:
                start = part.find("<")
                end = part.find(">")
                if start >= 0 and end > start:
                    return part[start + 1 : end]
        return None

    def paged_get(self, path, root, progress_label=None):
        out = []
        url = self.base_url + path
        page = 0
        while url:
            page += 1
            response = self.request("GET", url)
            self._raise(response)
            page_items = response.json().get(root, [])
            out.extend(page_items)
            if progress_label:
                self.logger.log(f"{progress_label}: page {page}, fetched {len(out):,} records so far.")
            url = self.next_link(response.headers.get("Link"))
        return out

    def fetch_all_products(self):
        return self.paged_get("/products.json?limit=250", "products", "Fetching Shopify products")

    def fetch_one_product_for_auth_test(self):
        response = self.request("GET", "/products.json?limit=1")
        self._raise(response)
        return response.json().get("products", [])

    def search_variant(self, field, value):
        if not value:
            return None
        variants = self.paged_get(f"/variants.json?limit=250&{field}={quote(identifier_key(value), safe='')}", "variants")
        if len(variants) > 1:
            raise ValueError(f"Multiple Shopify variants matched {field}={value}; manual review required.")
        return variants[0] if variants else None

    def get_product(self, product_id):
        response = self.request("GET", f"/products/{product_id}.json")
        self._raise(response)
        return response.json().get("product", {})

    def update_variant(self, variant_id, payload):
        response = self.request("PUT", f"/variants/{variant_id}.json", json={"variant": payload})
        self._raise(response)
        return response.json().get("variant", {})

    def update_product(self, product_id, payload):
        payload = {"id": product_id, **payload}
        response = self.request("PUT", f"/products/{product_id}.json", json={"product": payload})
        self._raise(response)
        return response.json().get("product", {})

    def update_inventory_item(self, inventory_item_id, payload):
        payload = {"id": inventory_item_id, **payload}
        response = self.request("PUT", f"/inventory_items/{inventory_item_id}.json", json={"inventory_item": payload})
        self._raise(response)
        return response.json().get("inventory_item", {})

    def create_product(self, payload):
        response = self.request("POST", "/products.json", json={"product": payload})
        self._raise(response)
        return response.json().get("product", {})

    def set_inventory(self, location_id, inventory_item_id, available):
        response = self.request(
            "POST",
            "/inventory_levels/set.json",
            json={"location_id": int(location_id), "inventory_item_id": inventory_item_id, "available": available},
        )
        self._raise(response)
        return response.json()

    def upload_product_image(self, product_id, file_path=None, url=None, alt=""):
        payload = {"image": {"alt": alt}}
        if url:
            payload["image"]["src"] = url
        elif file_path:
            import base64
            with open(file_path, "rb") as f:
                payload["image"]["attachment"] = base64.b64encode(f.read()).decode()
            payload["image"]["filename"] = pathlib.Path(file_path).name
        else:
            raise ValueError("Provide file_path or url")
        response = self.request("POST", f"/products/{product_id}/images.json", json=payload, timeout=45)
        self._raise(response)
        return response.json().get("image", {}).get("id")

    def delete_product_image(self, product_id, image_id):
        response = self.request("DELETE", f"/products/{product_id}/images/{image_id}.json")
        self._raise(response)

    def get_metafields(self, product_id):
        response = self.request("GET", f"/products/{product_id}/metafields.json")
        self._raise(response)
        return response.json().get("metafields", [])

    def upsert_metafield(self, product_id, namespace, key, value, mtype="single_line_text_field", existing_id=None):
        payload = {"metafield": {"namespace": namespace, "key": key, "value": str(value), "type": mtype}}
        if existing_id:
            response = self.request("PUT", f"/metafields/{existing_id}.json", json=payload)
        else:
            payload["metafield"]["owner_id"] = product_id
            payload["metafield"]["owner_resource"] = "product"
            response = self.request("POST", f"/products/{product_id}/metafields.json", json=payload)
        self._raise(response)
        return response.json().get("metafield", {}).get("id")

    def get_locations(self):
        response = self.request("GET", "/locations.json")
        self._raise(response)
        return response.json().get("locations", [])


class SettingsDialog(tk.Toplevel):
    def __init__(self, master, config):
        super().__init__(master)
        self.title("Settings")
        self.configure(bg=COLORS["panel"])
        self.resizable(False, False)
        self.result = None
        self.entries = {}
        fields = [
            ("store_url", "Shopify Store URL"),
            ("client_id", "Shopify Client ID"),
            ("client_secret", "Shopify Client Secret"),
            ("api_version", "Shopify API Version"),
            ("location_id", "Location ID"),
            ("export_path", "Z Office Export Path"),
            ("image_folder", "Image Folder"),
            ("openai_api_key", "OpenAI API Key"),
            ("ebay_environment", "eBay Environment (sandbox/production)"),
            ("ebay_client_id", "eBay Client ID"),
            ("ebay_client_secret", "eBay Client Secret"),
            ("ebay_redirect_uri", "eBay Redirect URI / RuName"),
            ("ebay_fulfillment_policy_id", "eBay Fulfil Policy"),
            ("ebay_payment_policy_id", "eBay Payment Policy"),
            ("ebay_return_policy_id", "eBay Return Policy"),
        ]
        note = (
            "Use the Shopify Dev Dashboard Settings page for Client ID and Client Secret. "
            "The app fetches the Admin API token automatically."
        )
        tk.Label(self, text=note, wraplength=560, justify="left", bg=COLORS["panel"], fg=COLORS["muted"]).grid(
            row=0, column=0, columnspan=3, sticky="w", padx=14, pady=(14, 8)
        )
        for row, (key, label) in enumerate(fields, start=1):
            tk.Label(self, text=label, bg=COLORS["panel"], fg=COLORS["text"], font=("Segoe UI", 10)).grid(
                row=row, column=0, sticky="w", padx=14, pady=7
            )
            entry = ttk.Entry(self, width=62, show="*" if key in {"client_secret", "ebay_client_secret", "openai_api_key"} else "")
            entry.insert(0, config.get(key, ""))
            entry.grid(row=row, column=1, sticky="ew", padx=8, pady=7)
            self.entries[key] = entry
            if key == "export_path":
                ttk.Button(self, text="Browse", command=self.browse).grid(row=row, column=2, padx=14, pady=7)
            elif key == "image_folder":
                ttk.Button(self, text="Browse", command=self.browse_image_folder).grid(row=row, column=2, padx=14, pady=7)
        buttons = ttk.Frame(self)
        buttons.grid(row=len(fields) + 1, column=0, columnspan=3, sticky="e", padx=14, pady=14)
        ttk.Button(buttons, text="Cancel", command=self.destroy).pack(side="right", padx=4)
        ttk.Button(buttons, text="Save", command=self.save).pack(side="right", padx=4)
        self.transient(master)
        self.grab_set()
        self.wait_visibility()
        self.focus()

    def browse(self):
        path = filedialog.askopenfilename(
            title="Choose Z Office Export",
            filetypes=[("Z Office exports", "*.csv *.xlsx *.xls"), ("CSV files", "*.csv"), ("Excel files", "*.xlsx *.xls")],
        )
        if path:
            self.entries["export_path"].delete(0, "end")
            self.entries["export_path"].insert(0, path)

    def browse_image_folder(self):
        path = filedialog.askdirectory(title="Choose Image Folder")
        if path:
            self.entries["image_folder"].delete(0, "end")
            self.entries["image_folder"].insert(0, path)

    def save(self):
        self.result = {key: entry.get().strip() for key, entry in self.entries.items()}
        self.destroy()


class MappingDialog(tk.Toplevel):
    def __init__(self, master, headers, mapping):
        super().__init__(master)
        self.title("Column Mapping")
        self.configure(bg=COLORS["panel"])
        self.result = None
        self.vars = {}
        choices = [""] + list(headers)
        tk.Label(
            self,
            text="Map Z Office columns to Shopify fields. Red rows are required.",
            bg=COLORS["panel"],
            fg=COLORS["text"],
        ).grid(row=0, column=0, columnspan=3, sticky="w", padx=14, pady=(14, 10))
        for idx, field in enumerate(FIELD_LABELS, start=1):
            missing = field in REQUIRED_FIELDS and not mapping.get(field)
            tk.Label(
                self,
                text=FIELD_LABELS[field],
                bg=COLORS["panel"],
                fg=COLORS["error"] if missing else COLORS["text"],
            ).grid(row=idx, column=0, sticky="w", padx=14, pady=6)
            var = tk.StringVar(value=mapping.get(field, ""))
            self.vars[field] = var
            ttk.Combobox(self, values=choices, textvariable=var, width=42, state="readonly").grid(
                row=idx, column=1, sticky="ew", padx=8, pady=6
            )
            tk.Label(
                self,
                text=", ".join(FIELD_ALIASES[field][:4]),
                bg=COLORS["panel"],
                fg=COLORS["muted"],
                font=("Segoe UI", 8),
            ).grid(row=idx, column=2, sticky="w", padx=8, pady=6)
        buttons = ttk.Frame(self)
        buttons.grid(row=len(FIELD_LABELS) + 1, column=0, columnspan=3, sticky="e", padx=14, pady=14)
        ttk.Button(buttons, text="Cancel", command=self.destroy).pack(side="right", padx=4)
        ttk.Button(buttons, text="Save Mapping", command=self.save).pack(side="right", padx=4)
        self.transient(master)
        self.grab_set()
        self.wait_visibility()

    def save(self):
        result = {field: var.get().strip() for field, var in self.vars.items()}
        missing = [FIELD_LABELS[field] for field in REQUIRED_FIELDS if not result.get(field)]
        if missing:
            messagebox.showerror("Missing Required Columns", "Please map:\n\n" + "\n".join(missing), parent=self)
            return
        self.result = result
        self.destroy()


class SummaryDialog(tk.Toplevel):
    def __init__(self, master, summary, rows):
        super().__init__(master)
        self.title("Sync Complete")
        self.configure(bg=COLORS["panel"])
        self.rows = rows
        text = (
            f"Sync Complete - {PHARMACY_NAME}\n"
            f"{'=' * 42}\n"
            f"Updated: {summary.get('updated', 0):>8} products\n"
            f"Created: {summary.get('created', 0):>8} products\n"
            f"Skipped: {summary.get('skipped', 0):>8} products\n"
            f"Errors:  {summary.get('errors', 0):>8} products\n\n"
            f"Duration: {summary.get('duration', '0s')}\n"
            f"API calls made: {summary.get('api_calls', 0)}"
        )
        tk.Label(self, text=text, justify="left", bg=COLORS["panel"], fg=COLORS["text"], font=("Consolas", 11)).pack(
            fill="both", expand=True, padx=18, pady=18
        )
        buttons = ttk.Frame(self)
        buttons.pack(fill="x", padx=14, pady=(0, 14))
        ttk.Button(buttons, text="Close", command=self.destroy).pack(side="right", padx=4)
        ttk.Button(buttons, text="Export Report as CSV", command=self.export).pack(side="right", padx=4)
        self.transient(master)
        self.grab_set()

    def export(self):
        path = filedialog.asksaveasfilename(
            title="Export Sync Report",
            defaultextension=".csv",
            initialfile=f"sync_report_{time.strftime('%Y%m%d_%H%M%S')}.csv",
            filetypes=[("CSV files", "*.csv")],
        )
        if not path:
            return
        fields = ["timestamp", "product", "sku", "barcode", "action", "status", "message"]
        with open(path, "w", newline="", encoding="utf-8-sig") as handle:
            writer = csv.DictWriter(handle, fieldnames=fields)
            writer.writeheader()
            for row in self.rows:
                writer.writerow({field: row.get(field, "") for field in fields})
        messagebox.showinfo("Report Exported", f"Saved report to:\n{path}", parent=self)


class MergeProductsDialog(tk.Toplevel):
    PRODUCT_FIELDS = ["title", "handle", "vendor", "product_type", "tags", "status", "body_html"]
    VARIANT_FIELDS = ["sku", "barcode", "price", "compare_at_price", "cost", "inventory_quantity"]

    def __init__(self, master, left_product, left_variants, right_product, right_variants):
        super().__init__(master)
        self.title("Merge Shopify Library Products")
        self.configure(bg=COLORS["panel"])
        self.result = None
        self.keep_side = tk.StringVar(value="left")
        self.remove_other = tk.BooleanVar(value=True)
        self.copy_vars = {}
        self.left_product = left_product
        self.right_product = right_product
        self.left_variant = left_variants[0] if left_variants else None
        self.right_variant = right_variants[0] if right_variants else None

        ttk.Label(self, text="Choose which product to keep, then tick fields to copy from the other product into it.").pack(
            anchor="w", padx=12, pady=(12, 6)
        )
        top = ttk.Frame(self)
        top.pack(fill="x", padx=12, pady=6)
        ttk.Radiobutton(top, text=f"Keep left: {left_product['title']}", variable=self.keep_side, value="left").pack(anchor="w")
        ttk.Radiobutton(top, text=f"Keep right: {right_product['title']}", variable=self.keep_side, value="right").pack(anchor="w")
        ttk.Checkbutton(top, text="Remove the other product from local library after merge", variable=self.remove_other).pack(anchor="w", pady=(6, 0))

        tree_frame = ttk.Frame(self)
        tree_frame.pack(fill="both", expand=True, padx=12, pady=8)
        self.tree = ttk.Treeview(tree_frame, show="headings", columns=("copy", "field", "left", "right"), height=16)
        for col, text, width in [
            ("copy", "Copy?", 60),
            ("field", "Field", 130),
            ("left", "Left Product", 290),
            ("right", "Right Product", 290),
        ]:
            self.tree.heading(col, text=text)
            self.tree.column(col, width=width, anchor="w")
        self.tree.pack(side="left", fill="both", expand=True)
        scroll = ttk.Scrollbar(tree_frame, orient="vertical", command=self.tree.yview)
        scroll.pack(side="right", fill="y")
        self.tree.configure(yscrollcommand=scroll.set)
        self.tree.bind("<Double-1>", self.toggle_selected_field)

        for field in self.PRODUCT_FIELDS:
            self.copy_vars[f"product:{field}"] = tk.BooleanVar(value=False)
            self.tree.insert("", "end", iid=f"product:{field}", values=("No", f"Product: {field}", self.value(left_product, field), self.value(right_product, field)))
        for field in self.VARIANT_FIELDS:
            self.copy_vars[f"variant:{field}"] = tk.BooleanVar(value=False)
            self.tree.insert(
                "",
                "end",
                iid=f"variant:{field}",
                values=("No", f"Variant: {field}", self.value(self.left_variant, field), self.value(self.right_variant, field)),
            )

        buttons = ttk.Frame(self)
        buttons.pack(fill="x", padx=12, pady=(0, 12))
        ttk.Button(buttons, text="Cancel", command=self.destroy).pack(side="right", padx=4)
        ttk.Button(buttons, text="Merge Locally", command=self.merge).pack(side="right", padx=4)
        ttk.Button(buttons, text="Toggle Selected Field", command=self.toggle_selected_field).pack(side="left", padx=4)
        self.transient(master)
        self.grab_set()
        self.geometry("860x560")

    def value(self, row, field):
        if not row:
            return ""
        value = row[field] if field in row.keys() else ""
        text = str(value or "")
        return text[:240] + ("..." if len(text) > 240 else "")

    def toggle_selected_field(self, event=None):
        for iid in self.tree.selection():
            var = self.copy_vars.get(iid)
            if not var:
                continue
            var.set(not var.get())
            values = list(self.tree.item(iid, "values"))
            values[0] = "Yes" if var.get() else "No"
            self.tree.item(iid, values=values)

    def merge(self):
        product_fields = []
        variant_fields = []
        for key, var in self.copy_vars.items():
            if not var.get():
                continue
            scope, field = key.split(":", 1)
            if scope == "product":
                product_fields.append(field)
            else:
                variant_fields.append(field)
        if self.keep_side.get() == "left":
            keep_id = self.left_product["id"]
            remove_id = self.right_product["id"]
        else:
            keep_id = self.right_product["id"]
            remove_id = self.left_product["id"]
        self.result = {
            "keep_id": keep_id,
            "remove_id": remove_id,
            "product_fields": product_fields,
            "variant_fields": variant_fields,
            "remove_other": self.remove_other.get(),
        }
        self.destroy()


class DuplicatesCheckerDialog(tk.Toplevel):
    def __init__(self, master, candidates):
        super().__init__(master)
        self.title("Duplicates Checker")
        self.configure(bg=COLORS["panel"])
        self.result = None
        self.candidates = candidates

        ttk.Label(
            self,
            text="Suspected duplicate Shopify Library records. Double-click a pair, or select one and click Review / Merge.",
        ).pack(anchor="w", padx=12, pady=(12, 6))

        self.tree = ttk.Treeview(
            self,
            show="headings",
            columns=("score", "reason", "notes", "left", "left_sku", "right", "right_sku"),
            height=18,
        )
        for col, text, width in [
            ("score", "Score", 60),
            ("reason", "Reason", 130),
            ("notes", "Signals", 200),
            ("left", "Record A", 250),
            ("left_sku", "A SKU", 90),
            ("right", "Record B", 250),
            ("right_sku", "B SKU", 90),
        ]:
            self.tree.heading(col, text=text)
            self.tree.column(col, width=width, anchor="w")
        self.tree.pack(fill="both", expand=True, padx=12, pady=8)
        self.tree.bind("<Double-1>", lambda event: self.choose())

        for idx, candidate in enumerate(candidates):
            self.tree.insert(
                "",
                "end",
                iid=str(idx),
                values=(
                    candidate["score"],
                    candidate["reason"],
                    candidate.get("notes", ""),
                    candidate["left_title"],
                    candidate["left_sku"],
                    candidate["right_title"],
                    candidate["right_sku"],
                ),
            )

        buttons = ttk.Frame(self)
        buttons.pack(fill="x", padx=12, pady=(0, 12))
        ttk.Button(buttons, text="Close", command=self.destroy).pack(side="right", padx=4)
        ttk.Button(buttons, text="Review / Merge", command=self.choose).pack(side="right", padx=4)
        ttk.Button(buttons, text="Ignore Selected", command=self.ignore_selected).pack(side="left", padx=4)
        self.transient(master)
        self.grab_set()
        self.geometry("1000x560")

    def choose(self):
        selection = self.tree.selection()
        if not selection:
            return
        idx = int(selection[0])
        self.result = self.candidates[idx]
        self.destroy()

    def ignore_selected(self):
        for iid in self.tree.selection():
            self.tree.delete(iid)


class SyncApp(tk.Tk):
    def __init__(self):
        super().__init__()
        self.title(APP_TITLE)
        self.geometry("1100x750")
        self.minsize(960, 620)
        self.configure(bg=COLORS["bg"])
        self.protocol("WM_DELETE_WINDOW", self.close)

        self.config_data = self.load_config()
        self.local_db = LocalShopifyDB(DB_PATH)
        self.rows = []
        self.headers = []
        self.mapping = {}
        self.diff_rows = []
        self.shopify_index = {}
        self.report_rows = []
        self.excluded_rows = set()
        self.browser_sort = {"column": None, "reverse": False}
        self.browser_page = 0
        self.browser_page_size = 500
        self.browser_items = []
        self.editor_page = 0
        self.editor_page_size = 300
        self.current_editor_index = None
        self.loading_editor_record = False
        self.cancel_event = threading.Event()
        self.worker = None
        self.logger = UiLogger()

        self.match_mode = tk.StringVar(value="both")
        self.api_rate = tk.StringVar(value="API calls: 0")
        self.status_text = tk.StringVar(value="Ready")
        self.progress_text = tk.StringVar(value="0 of 0")
        self.sync_vars = {}
        self.bulk_column = tk.StringVar(value="")
        self.bulk_value = tk.StringVar(value="")
        self.browser_summary = tk.StringVar(value="No products loaded")
        self.browser_page_text = tk.StringVar(value="")
        self.editor_page_text = tk.StringVar(value="")
        self.editor_status = tk.StringVar(value="No record selected")
        self.editor_vars = {}
        self.shopify_page = 0
        self.shopify_page_size = 300
        self.shopify_search = tk.StringVar(value="")
        self.shopify_summary = tk.StringVar(value="Local Shopify DB not loaded")
        self.shopify_selected_id = None
        self.shopify_variant_selected_id = None
        self.shopify_product_vars = {}
        self.shopify_variant_vars = {}
        self.shopify_quick_vars = {}
        self.ebay_page = 0
        self.ebay_page_size = 200
        self.ebay_summary = tk.StringVar(value="No eBay listings cached")
        self.ebay_selected_listing_id = None
        self.matcher_status_filter = tk.StringVar(value="")
        self.matcher_summary = tk.StringVar(value="No FOS matches generated")
        self.matcher_page = 0
        self.matcher_page_size = 500
        self.matcher_candidates_text = None
        self.matcher_candidate_lookup = []
        self.images_filter_var = tk.StringVar()
        self._images_rows = []
        self._image_folder = self.config_data.get("image_folder", "")
        self.catalog_status_var = tk.StringVar(value="ALL")
        self.catalog_summary_var = tk.StringVar(value="")
        self._catalog_rows = []
        self._editor_product_id = None
        self.publish_readiness_var = tk.StringVar(value="Load a Shopify product to inspect eBay publish readiness")
        self.publish_readiness_text = None
        self.batch_readiness_summary_var = tk.StringVar(value="Batch readiness not loaded")
        self.batch_readiness_tree = None
        self._batch_readiness_rows = []

        self.styles()
        self.build()
        self.logger.attach(self.log_text)
        if not self.config_data.get("store_url") or not self.config_data.get("client_id") or not self.config_data.get("client_secret"):
            self.after(300, self.open_settings)

    def styles(self):
        style = ttk.Style(self)
        try:
            style.theme_use("clam")
        except tk.TclError:
            pass
        style.configure(".", font=("Segoe UI", 9), background=COLORS["panel"], foreground=COLORS["text"])
        style.configure("TFrame", background=COLORS["panel"])
        style.configure("Toolbar.TFrame", background=COLORS["bg"])
        style.configure("TLabel", background=COLORS["panel"], foreground=COLORS["text"])
        style.configure("TButton", background=COLORS["accent"], foreground=COLORS["text"], padding=(10, 5))
        style.map("TButton", background=[("active", "#17235c")])
        style.configure("TCheckbutton", background=COLORS["panel"], foreground=COLORS["text"])
        style.configure("TRadiobutton", background=COLORS["panel"], foreground=COLORS["text"])
        style.configure("TEntry", fieldbackground="#f0f3f6", foreground="#0d1117", insertcolor="#0d1117")
        style.map("TEntry", fieldbackground=[("readonly", "#d8dee4"), ("disabled", "#d8dee4")], foreground=[("disabled", "#57606a")])
        style.configure("TCombobox", fieldbackground="#f0f3f6", foreground="#0d1117", arrowcolor="#0d1117")
        style.map(
            "TCombobox",
            fieldbackground=[("readonly", "#f0f3f6"), ("disabled", "#d8dee4")],
            foreground=[("readonly", "#0d1117"), ("disabled", "#57606a")],
            selectbackground=[("readonly", "#f0f3f6")],
            selectforeground=[("readonly", "#0d1117")],
        )
        style.configure("Treeview", background=COLORS["bg"], fieldbackground=COLORS["bg"], foreground=COLORS["text"], rowheight=24)
        style.configure("Treeview.Heading", background=COLORS["accent"], foreground=COLORS["text"], font=("Segoe UI", 9, "bold"))
        style.configure("Horizontal.TProgressbar", troughcolor=COLORS["bg"], background=COLORS["success"])

    def build(self):
        toolbar = ttk.Frame(self, style="Toolbar.TFrame")
        toolbar.pack(fill="x", padx=8, pady=8)
        ttk.Button(toolbar, text="Load File", command=self.load_file_dialog).pack(side="left", padx=4)
        ttk.Button(toolbar, text="Settings", command=self.open_settings).pack(side="left", padx=4)
        ttk.Button(toolbar, text="Column Mapping", command=self.open_mapping).pack(side="left", padx=4)
        ttk.Button(toolbar, text="Test Shopify Auth", command=self.test_auth).pack(side="left", padx=4)
        ttk.Button(toolbar, text="Dry-Run Diff", command=self.start_diff).pack(side="left", padx=4)
        ttk.Button(toolbar, text="Confirm & Push to Shopify", command=self.confirm_sync).pack(side="left", padx=4)
        ttk.Button(toolbar, text="Cancel", command=self.cancel_sync).pack(side="left", padx=4)
        ttk.Button(toolbar, text="Help", command=self.help).pack(side="right", padx=4)

        main = ttk.PanedWindow(self, orient="vertical")
        main.pack(fill="both", expand=True, padx=8, pady=(0, 8))
        top = ttk.PanedWindow(main, orient="horizontal")
        main.add(top, weight=2)

        preview = self.panel(top, "Products")
        options = self.panel(top, "Sync Options")
        top.add(preview, weight=3)
        top.add(options, weight=2)
        self.build_product_tabs(preview)
        self.options(options)

        diff = self.panel(main, "Diff Preview")
        main.add(diff, weight=2)
        self.diff_summary = ttk.Label(diff, text="Run Dry-Run Diff before pushing changes")
        self.diff_summary.pack(fill="x", padx=8, pady=(0, 6))
        self.diff_tree = self.tree(diff)
        self.diff_tree["columns"] = ("product", "sku", "field", "zvalue", "shopify", "action")
        for col, width in [("product", 230), ("sku", 110), ("field", 130), ("zvalue", 170), ("shopify", 170), ("action", 150)]:
            self.diff_tree.heading(col, text=col.title())
            self.diff_tree.column(col, width=width, anchor="w")
        for tag, color in [("NO CHANGE", "#102a18"), ("UPDATE", "#3a2a08"), ("CREATE", "#09284f"), ("ERROR", "#3a1010"), ("SKIP", "#272b30")]:
            self.diff_tree.tag_configure(tag, background=color)

        log = self.panel(main, "Log")
        main.add(log, weight=1)
        self.log_text = tk.Text(log, height=8, bg=COLORS["bg"], fg=COLORS["text"], relief="flat", state="disabled", font=("Consolas", 9))
        self.log_text.pack(side="left", fill="both", expand=True, padx=(8, 0), pady=(0, 8))
        scroll = ttk.Scrollbar(log, orient="vertical", command=self.log_text.yview)
        scroll.pack(side="right", fill="y", padx=(0, 8), pady=(0, 8))
        self.log_text.configure(yscrollcommand=scroll.set)
        self.log_text.tag_config("success", foreground=COLORS["success"])
        self.log_text.tag_config("warning", foreground=COLORS["warning"])
        self.log_text.tag_config("error", foreground=COLORS["error"])

        status = ttk.Frame(self)
        status.pack(fill="x", padx=8, pady=(0, 8))
        self.progress = ttk.Progressbar(status, mode="determinate")
        self.progress.pack(side="left", fill="x", expand=True, padx=(0, 8))
        ttk.Label(status, textvariable=self.progress_text, width=12).pack(side="left")
        ttk.Label(status, textvariable=self.api_rate, width=32).pack(side="left", padx=8)
        ttk.Label(status, textvariable=self.status_text).pack(side="left", fill="x", expand=True)

    def build_product_tabs(self, parent):
        self.product_tabs = ttk.Notebook(parent)
        self.product_tabs.pack(fill="both", expand=True, padx=8, pady=(0, 8))

        preview_tab = ttk.Frame(self.product_tabs)
        browser_tab = ttk.Frame(self.product_tabs)
        editor_tab = ttk.Frame(self.product_tabs)
        shopify_tab = ttk.Frame(self.product_tabs)
        self.shopify_tab = shopify_tab
        ebay_tab = ttk.Frame(self.product_tabs)
        matcher_tab = ttk.Frame(self.product_tabs)
        images_tab = ttk.Frame(self.product_tabs)
        catalog_tab = ttk.Frame(self.product_tabs)
        catmap_tab = ttk.Frame(self.product_tabs)
        self.product_tabs.add(preview_tab, text="Import Preview")
        self.product_tabs.add(browser_tab, text="Product Browser")
        self.product_tabs.add(editor_tab, text="Record Editor")
        self.product_tabs.add(shopify_tab, text="Shopify Library")
        self.product_tabs.add(ebay_tab, text="eBay Sandbox")
        self.product_tabs.add(matcher_tab, text="FOS Matcher")
        self.product_tabs.add(images_tab, text="Images")
        self.product_tabs.add(catalog_tab, text="Source Catalog")
        self.product_tabs.add(catmap_tab, text="Category Map")

        self.preview_summary = ttk.Label(preview_tab, text="No export loaded")
        self.preview_summary.pack(fill="x", padx=8, pady=(8, 6))
        self.preview_tree = self.tree(preview_tab)

        browser_toolbar = ttk.Frame(browser_tab)
        browser_toolbar.pack(fill="x", padx=8, pady=8)
        ttk.Label(browser_toolbar, textvariable=self.browser_summary).pack(side="left", padx=(0, 12))
        ttk.Button(browser_toolbar, text="Select All Visible", command=self.browser_select_all).pack(side="left", padx=3)
        ttk.Button(browser_toolbar, text="Exclude Selected", command=self.exclude_selected).pack(side="left", padx=3)
        ttk.Button(browser_toolbar, text="Include Selected", command=self.include_selected).pack(side="left", padx=3)
        ttk.Button(browser_toolbar, text="Edit First Selected", command=self.edit_first_selected).pack(side="left", padx=3)
        ttk.Button(browser_toolbar, text="Prev Page", command=lambda: self.change_browser_page(-1)).pack(side="right", padx=3)
        ttk.Button(browser_toolbar, text="Next Page", command=lambda: self.change_browser_page(1)).pack(side="right", padx=3)
        ttk.Label(browser_toolbar, textvariable=self.browser_page_text).pack(side="right", padx=8)

        bulk_bar = ttk.Frame(browser_tab)
        bulk_bar.pack(fill="x", padx=8, pady=(0, 8))
        ttk.Label(bulk_bar, text="Bulk set").pack(side="left")
        self.bulk_combo = ttk.Combobox(bulk_bar, textvariable=self.bulk_column, width=26, state="readonly")
        self.bulk_combo.pack(side="left", padx=6)
        ttk.Entry(bulk_bar, textvariable=self.bulk_value, width=24).pack(side="left", padx=6)
        ttk.Button(bulk_bar, text="Apply to Selected", command=self.apply_bulk_value).pack(side="left", padx=3)
        ttk.Button(bulk_bar, text="Export Edited CSV", command=self.export_edited_csv).pack(side="right", padx=3)

        self.browser_tree = self.tree(browser_tab)
        self.browser_tree.bind("<<TreeviewSelect>>", self.browser_selection_changed)
        self.browser_tree.bind("<Double-1>", lambda event: self.edit_first_selected())
        self.browser_tree.tag_configure("excluded", background="#2f343a", foreground=COLORS["muted"])

        editor_top = ttk.Frame(editor_tab)
        editor_top.pack(fill="both", expand=True, padx=8, pady=8)
        editor_top.columnconfigure(1, weight=1)
        editor_top.rowconfigure(0, weight=1)

        left = ttk.Frame(editor_top)
        left.grid(row=0, column=0, sticky="ns", padx=(0, 8))
        ttk.Label(left, text="Records").pack(anchor="w")
        editor_pager = ttk.Frame(left)
        editor_pager.pack(fill="x", pady=(2, 6))
        ttk.Button(editor_pager, text="Prev", command=lambda: self.change_editor_page(-1)).pack(side="left", padx=(0, 3))
        ttk.Button(editor_pager, text="Next", command=lambda: self.change_editor_page(1)).pack(side="left", padx=3)
        ttk.Label(editor_pager, textvariable=self.editor_page_text).pack(side="left", padx=6)
        self.editor_list = ttk.Treeview(left, show="headings", columns=("idx", "title", "sku"), height=16)
        for col, text, width in [("idx", "#", 50), ("title", "Product", 210), ("sku", "SKU", 90)]:
            self.editor_list.heading(col, text=text)
            self.editor_list.column(col, width=width, anchor="w")
        self.editor_list.pack(fill="both", expand=True)
        self.editor_list.bind("<<TreeviewSelect>>", self.editor_list_selected)

        right = ttk.Frame(editor_top)
        right.grid(row=0, column=1, sticky="nsew")
        right.columnconfigure(0, weight=1)
        nav = ttk.Frame(right)
        nav.pack(fill="x", pady=(0, 8))
        ttk.Button(nav, text="Previous", command=lambda: self.move_editor(-1)).pack(side="left", padx=3)
        ttk.Button(nav, text="Next", command=lambda: self.move_editor(1)).pack(side="left", padx=3)
        ttk.Button(nav, text="Save Record", command=self.save_editor_record).pack(side="left", padx=3)
        ttk.Button(nav, text="AI: Generate Description", command=self.ai_generate_description).pack(side="left", padx=3)
        ttk.Button(nav, text="AI: eBay Title", command=self.ai_generate_ebay_title).pack(side="left", padx=3)
        ttk.Button(nav, text="Exclude/Include", command=self.toggle_current_excluded).pack(side="left", padx=3)
        ttk.Label(nav, textvariable=self.editor_status).pack(side="left", padx=12)

        self.editor_canvas = tk.Canvas(right, bg=COLORS["panel"], highlightthickness=0)
        self.editor_scroll = ttk.Scrollbar(right, orient="vertical", command=self.editor_canvas.yview)
        self.editor_form = ttk.Frame(self.editor_canvas)
        self.editor_form.bind("<Configure>", lambda event: self.editor_canvas.configure(scrollregion=self.editor_canvas.bbox("all")))
        self.editor_canvas.create_window((0, 0), window=self.editor_form, anchor="nw")
        self.editor_canvas.configure(yscrollcommand=self.editor_scroll.set)
        self.editor_canvas.pack(side="left", fill="both", expand=True)
        self.editor_scroll.pack(side="right", fill="y")

        self.build_shopify_library_tab(shopify_tab)
        self.build_ebay_tab(ebay_tab)
        self.build_fos_matcher_tab(matcher_tab)
        self.build_images_tab(images_tab)
        self.build_source_catalog_tab(catalog_tab)
        self.build_category_map_tab(catmap_tab)

    def panel(self, parent, title):
        frame = ttk.Frame(parent)
        ttk.Label(frame, text=title, font=("Segoe UI", 10, "bold")).pack(fill="x", padx=8, pady=8)
        return frame

    def build_shopify_library_tab(self, parent):
        toolbar = ttk.Frame(parent)
        toolbar.pack(fill="x", padx=8, pady=8)
        ttk.Button(toolbar, text="Pull Live Shopify -> Local DB", command=self.pull_shopify_library).pack(side="left", padx=3)
        ttk.Button(toolbar, text="Refresh Local", command=self.refresh_shopify_library).pack(side="left", padx=3)
        ttk.Button(toolbar, text="Save Local Edits", command=self.save_shopify_local_edits).pack(side="left", padx=3)
        ttk.Button(toolbar, text="Push Selected Dirty", command=self.push_selected_shopify_dirty).pack(side="left", padx=3)
        ttk.Button(toolbar, text="Push All Dirty", command=self.push_all_shopify_dirty).pack(side="left", padx=3)
        ttk.Button(toolbar, text="Edit Metafields...", command=self.shopify_edit_metafields).pack(side="left", padx=3)
        ttk.Button(toolbar, text="Duplicates Checker", command=self.run_duplicates_checker).pack(side="left", padx=3)
        ttk.Label(toolbar, text="Search").pack(side="left", padx=(16, 4))
        search_entry = ttk.Entry(toolbar, textvariable=self.shopify_search, width=28)
        search_entry.pack(side="left", padx=3)
        search_entry.bind("<Return>", lambda event: self.refresh_shopify_library(reset_page=True))
        ttk.Button(toolbar, text="Search", command=lambda: self.refresh_shopify_library(reset_page=True)).pack(side="left", padx=3)
        ttk.Label(toolbar, textvariable=self.shopify_summary).pack(side="right", padx=8)

        quick = ttk.Frame(parent)
        quick.pack(fill="x", padx=8, pady=(0, 8))
        quick_fields = [
            ("status", "Status", 10),
            ("product_type", "Category", 16),
            ("price", "Price", 9),
            ("cost", "Cost", 9),
            ("inventory_quantity", "SOH", 7),
            ("barcode", "Barcode", 15),
        ]
        for key, label, width in quick_fields:
            ttk.Label(quick, text=label).pack(side="left", padx=(8, 2))
            var = tk.StringVar()
            self.shopify_quick_vars[key] = var
            ttk.Entry(quick, textvariable=var, width=width).pack(side="left", padx=(0, 4))
        ttk.Button(quick, text="Apply to Selected Rows", command=self.apply_shopify_quick_edits).pack(side="left", padx=8)

        body = ttk.PanedWindow(parent, orient="horizontal")
        body.pack(fill="both", expand=True, padx=8, pady=(0, 8))

        left = ttk.Frame(body)
        right = ttk.Frame(body)
        body.add(left, weight=2)
        body.add(right, weight=3)

        pager = ttk.Frame(left)
        pager.pack(fill="x", pady=(0, 6))
        ttk.Button(pager, text="Prev", command=lambda: self.change_shopify_page(-1)).pack(side="left", padx=3)
        ttk.Button(pager, text="Next", command=lambda: self.change_shopify_page(1)).pack(side="left", padx=3)
        self.shopify_tree = self.tree(left)
        self.shopify_tree.configure(selectmode="extended")
        self.shopify_tree["columns"] = ("dirty", "title", "category", "sku", "price", "cost", "soh", "barcode", "status", "variants")
        for col, text, width in [
            ("dirty", "*", 35),
            ("title", "Product", 250),
            ("category", "Product Category", 130),
            ("sku", "SKU", 100),
            ("price", "Variant Price", 90),
            ("cost", "Cost Price", 85),
            ("soh", "SOH", 60),
            ("barcode", "Barcode", 125),
            ("status", "Status", 75),
            ("variants", "Vars", 50),
        ]:
            self.shopify_tree.heading(col, text=text)
            self.shopify_tree.column(col, width=width, anchor="w")
        self.shopify_tree.bind("<<TreeviewSelect>>", self.shopify_product_selected)
        self.shopify_tree.bind("<Button-3>", self.show_shopify_context_menu)
        self.shopify_tree.tag_configure("dirty", background="#3a2a08")

        self.shopify_context_menu = tk.Menu(self, tearoff=0)
        self.shopify_context_menu.add_command(label="Set Status...", command=self.bulk_prompt_status)
        self.shopify_context_menu.add_command(label="Set Stock on Hand...", command=self.bulk_prompt_stock)
        self.shopify_context_menu.add_command(label="Set Product Category...", command=self.bulk_prompt_category)
        self.shopify_context_menu.add_separator()
        self.shopify_context_menu.add_command(label="Merge Two Selected...", command=self.merge_selected_shopify_products)
        self.shopify_context_menu.add_command(label="Delete Selected From Local Library", command=self.delete_selected_shopify_local)

        self.shopify_editor = ttk.Notebook(right)
        self.shopify_editor.pack(fill="both", expand=True)
        product_tab = ttk.Frame(self.shopify_editor)
        html_tab = ttk.Frame(self.shopify_editor)
        variants_tab = ttk.Frame(self.shopify_editor)
        raw_tab = ttk.Frame(self.shopify_editor)
        self.shopify_editor.add(product_tab, text="Product Fields")
        self.shopify_editor.add(html_tab, text="Description")
        self.shopify_editor.add(variants_tab, text="Variants")
        self.shopify_editor.add(raw_tab, text="Raw JSON")

        self.build_shopify_product_fields(product_tab)
        self.build_shopify_description_editor(html_tab)
        self.build_shopify_variant_editor(variants_tab)

        self.shopify_raw_text = tk.Text(raw_tab, bg=COLORS["bg"], fg=COLORS["text"], insertbackground=COLORS["text"], wrap="none")
        self.shopify_raw_text.pack(fill="both", expand=True, padx=8, pady=8)

    def build_shopify_product_fields(self, parent):
        fields = [
            ("title", "Title"),
            ("handle", "Handle"),
            ("vendor", "Vendor"),
            ("product_type", "Product Type"),
            ("tags", "Tags"),
            ("status", "Status"),
        ]
        for row_num, (key, label) in enumerate(fields):
            ttk.Label(parent, text=label, width=18).grid(row=row_num, column=0, sticky="w", padx=8, pady=6)
            var = tk.StringVar()
            self.shopify_product_vars[key] = var
            ttk.Entry(parent, textvariable=var, width=70).grid(row=row_num, column=1, sticky="ew", padx=8, pady=6)
        parent.columnconfigure(1, weight=1)

    def build_shopify_description_editor(self, parent):
        split = ttk.PanedWindow(parent, orient="horizontal")
        split.pack(fill="both", expand=True, padx=8, pady=8)
        left = ttk.Frame(split)
        right = ttk.Frame(split)
        split.add(left, weight=1)
        split.add(right, weight=1)
        ttk.Label(left, text="HTML Source").pack(anchor="w")
        self.shopify_body_text = tk.Text(left, bg="#f0f3f6", fg="#0d1117", insertbackground="#0d1117", wrap="word", height=14)
        self.shopify_body_text.pack(fill="both", expand=True)
        ttk.Button(left, text="Refresh Preview", command=self.refresh_shopify_html_preview).pack(anchor="e", pady=6)
        ttk.Label(right, text="Rendered Preview").pack(anchor="w")
        self.shopify_body_preview = tk.Text(right, bg=COLORS["bg"], fg=COLORS["text"], wrap="word", height=14, state="disabled")
        self.shopify_body_preview.pack(fill="both", expand=True)

    def build_shopify_variant_editor(self, parent):
        split = ttk.PanedWindow(parent, orient="horizontal")
        split.pack(fill="both", expand=True, padx=8, pady=8)
        left = ttk.Frame(split)
        right = ttk.Frame(split)
        split.add(left, weight=1)
        split.add(right, weight=1)
        self.shopify_variant_tree = ttk.Treeview(left, show="headings", columns=("dirty", "title", "sku", "price"), height=10)
        for col, text, width in [("dirty", "*", 35), ("title", "Variant", 150), ("sku", "SKU", 90), ("price", "Price", 70)]:
            self.shopify_variant_tree.heading(col, text=text)
            self.shopify_variant_tree.column(col, width=width, anchor="w")
        self.shopify_variant_tree.pack(fill="both", expand=True)
        self.shopify_variant_tree.bind("<<TreeviewSelect>>", self.shopify_variant_selected)
        self.shopify_variant_tree.tag_configure("dirty", background="#3a2a08")

        fields = [
            ("title", "Title"),
            ("sku", "SKU"),
            ("barcode", "Barcode"),
            ("price", "Price"),
            ("compare_at_price", "Compare At Price"),
            ("cost", "Cost Price"),
            ("inventory_quantity", "Stock on Hand"),
            ("inventory_policy", "Inventory Policy"),
            ("fulfillment_service", "Fulfillment Service"),
            ("taxable", "Taxable (true/false)"),
        ]
        for row_num, (key, label) in enumerate(fields):
            ttk.Label(right, text=label, width=20).grid(row=row_num, column=0, sticky="w", padx=8, pady=5)
            var = tk.StringVar()
            self.shopify_variant_vars[key] = var
            ttk.Entry(right, textvariable=var, width=45).grid(row=row_num, column=1, sticky="ew", padx=8, pady=5)
        right.columnconfigure(1, weight=1)

    def build_ebay_tab(self, parent):
        toolbar = ttk.Frame(parent)
        toolbar.pack(fill="x", padx=8, pady=8)
        ttk.Button(toolbar, text="Connect eBay Sandbox", command=self.start_ebay_oauth).pack(side="left", padx=3)
        ttk.Button(toolbar, text="Paste OAuth Code", command=self.finish_ebay_oauth).pack(side="left", padx=3)
        ttk.Button(toolbar, text="Pull My eBay Listings", command=self.pull_ebay_listings).pack(side="left", padx=3)
        ttk.Button(toolbar, text="Copy OAuth URL Again", command=self.start_ebay_oauth).pack(side="left", padx=3)
        ttk.Button(toolbar, text="Refresh Publish Readiness", command=self.refresh_publish_readiness).pack(side="left", padx=12)
        ttk.Button(toolbar, text="Refresh Batch Readiness", command=self.refresh_batch_readiness).pack(side="left", padx=3)
        ttk.Button(toolbar, text="Edit eBay Specifics", command=self.edit_ebay_specifics).pack(side="left", padx=3)
        ttk.Button(toolbar, text="Publish Selected Shopify Product to eBay", command=self.publish_selected_shopify_to_ebay).pack(side="left", padx=3)
        ttk.Button(toolbar, text="Batch Publish Ready Products", command=self.batch_publish_ready_products).pack(side="left", padx=3)
        ttk.Label(toolbar, textvariable=self.ebay_summary).pack(side="right", padx=8)

        split = ttk.PanedWindow(parent, orient="horizontal")
        split.pack(fill="both", expand=True, padx=8, pady=(0, 8))
        left = ttk.Frame(split)
        right = ttk.Frame(split)
        split.add(left, weight=3)
        split.add(right, weight=2)

        self.ebay_tree = self.tree(left)
        self.ebay_tree["columns"] = ("sku", "title", "status", "qty", "marketplace", "price")
        for col, text, width in [
            ("sku", "SKU", 130),
            ("title", "Title", 320),
            ("status", "Status", 120),
            ("qty", "Qty", 60),
            ("marketplace", "Marketplace", 100),
            ("price", "Price", 80),
        ]:
            self.ebay_tree.heading(col, text=text)
            self.ebay_tree.column(col, width=width, anchor="w")
        self.ebay_tree.pack(fill="both", expand=True)
        self.ebay_tree.bind("<<TreeviewSelect>>", self.ebay_listing_selected)

        batch_frame = ttk.LabelFrame(left, text="Batch Publish Readiness")
        batch_frame.pack(fill="both", expand=False, padx=0, pady=(8, 0))
        ttk.Label(batch_frame, textvariable=self.batch_readiness_summary_var).pack(anchor="w", padx=8, pady=(6, 4))
        batch_cols = ("state", "sku", "title", "reason")
        self.batch_readiness_tree = ttk.Treeview(batch_frame, columns=batch_cols, show="headings", height=10)
        for col, text, width in [("state", "State", 90), ("sku", "SKU", 120), ("title", "Title", 280), ("reason", "Missing / Reason", 380)]:
            self.batch_readiness_tree.heading(col, text=text)
            self.batch_readiness_tree.column(col, width=width, anchor="w")
        batch_sb = ttk.Scrollbar(batch_frame, command=self.batch_readiness_tree.yview)
        self.batch_readiness_tree.configure(yscrollcommand=batch_sb.set)
        self.batch_readiness_tree.pack(side="left", fill="both", expand=True, padx=(8, 0), pady=(0, 8))
        batch_sb.pack(side="right", fill="y", padx=(0, 8), pady=(0, 8))
        self.batch_readiness_tree.bind("<<TreeviewSelect>>", self.batch_readiness_selected)
        self.batch_readiness_tree.tag_configure("ready", foreground=COLORS["success"])
        self.batch_readiness_tree.tag_configure("blocked", foreground=COLORS["warning"])
        self.batch_readiness_tree.tag_configure("duplicate", foreground=COLORS["error"])

        readiness = ttk.LabelFrame(right, text="Publish Readiness")
        readiness.pack(fill="x", padx=8, pady=(0, 8))
        ttk.Label(readiness, textvariable=self.publish_readiness_var, wraplength=340, justify="left").pack(anchor="w", padx=8, pady=(8, 4))
        self.publish_readiness_text = tk.Text(readiness, bg=COLORS["bg"], fg=COLORS["text"], insertbackground=COLORS["text"], wrap="word", height=12, state="disabled")
        self.publish_readiness_text.pack(fill="both", expand=True, padx=8, pady=(0, 8))

        ttk.Label(right, text="eBay Listing Details").pack(anchor="w", padx=8, pady=(0, 6))
        self.ebay_raw_text = tk.Text(right, bg=COLORS["bg"], fg=COLORS["text"], insertbackground=COLORS["text"], wrap="word", state="disabled")
        self.ebay_raw_text.pack(fill="both", expand=True, padx=8, pady=(0, 8))

    def build_fos_matcher_tab(self, parent):
        toolbar = ttk.Frame(parent)
        toolbar.pack(fill="x", padx=8, pady=8)
        ttk.Button(toolbar, text="Run FOS Matcher", command=self.run_fos_matcher).pack(side="left", padx=3)
        ttk.Button(toolbar, text="Refresh Results", command=lambda: self.refresh_matcher_results(reset_page=True)).pack(side="left", padx=3)
        ttk.Button(toolbar, text="Accept Selected", command=self.accept_selected_matches).pack(side="left", padx=3)
        ttk.Button(toolbar, text="Reject Selected", command=self.reject_selected_matches).pack(side="left", padx=3)
        ttk.Button(toolbar, text="Accept High Confidence", command=self.accept_high_confidence_matches).pack(side="left", padx=3)
        ttk.Button(toolbar, text="Manual Reassign", command=self.manual_reassign_match).pack(side="left", padx=3)
        ttk.Label(toolbar, text="Filter").pack(side="left", padx=(12, 4))
        self.matcher_filter_combo = ttk.Combobox(
            toolbar,
            textvariable=self.matcher_status_filter,
            values=["", "AUTO-ACCEPT", "REVIEW", "CONFLICT", "NO_MATCH", "ACCEPTED", "REJECTED"],
            width=14,
            state="readonly",
        )
        self.matcher_filter_combo.pack(side="left", padx=3)
        self.matcher_filter_combo.bind("<<ComboboxSelected>>", lambda event: self.refresh_matcher_results(reset_page=True))
        ttk.Label(toolbar, textvariable=self.matcher_summary).pack(side="right", padx=8)

        pager = ttk.Frame(parent)
        pager.pack(fill="x", padx=8, pady=(0, 8))
        ttk.Button(pager, text="Prev", command=lambda: self.change_matcher_page(-1)).pack(side="left", padx=3)
        ttk.Button(pager, text="Next", command=lambda: self.change_matcher_page(1)).pack(side="left", padx=3)

        split = ttk.PanedWindow(parent, orient="horizontal")
        split.pack(fill="both", expand=True, padx=8, pady=(0, 8))

        left_panel = ttk.Frame(split)
        right_panel = ttk.Frame(split)
        split.add(left_panel, weight=3)
        split.add(right_panel, weight=2)

        self.matcher_tree = self.tree(left_panel)
        self.matcher_tree.configure(selectmode="extended")
        self.matcher_tree["columns"] = (
            "status",
            "score",
            "reason",
            "shopify",
            "shopify_sku",
            "shopify_barcode",
            "fos",
            "fos_apn",
            "fos_pde",
            "fos_price",
            "fos_soh",
        )
        for col, text, width in [
            ("status", "Status", 95),
            ("score", "Score", 55),
            ("reason", "Reason", 130),
            ("shopify", "Shopify Product", 260),
            ("shopify_sku", "Shopify SKU", 95),
            ("shopify_barcode", "Shopify Barcode", 120),
            ("fos", "FOS Product", 260),
            ("fos_apn", "FOS APN", 110),
            ("fos_pde", "FOS PDE", 90),
            ("fos_price", "FOS Price", 80),
            ("fos_soh", "FOS SOH", 70),
        ]:
            self.matcher_tree.heading(col, text=text)
            self.matcher_tree.column(col, width=width, anchor="w")
        self.matcher_tree.pack(fill="both", expand=True)
        self.matcher_tree.bind("<<TreeviewSelect>>", self.matcher_selection_changed)
        self.matcher_tree.tag_configure("AUTO-ACCEPT", background="#102a18")
        self.matcher_tree.tag_configure("REVIEW", background="#3a2a08")
        self.matcher_tree.tag_configure("CONFLICT", background="#4a1435")
        self.matcher_tree.tag_configure("NO_MATCH", background="#3a1010")
        self.matcher_tree.tag_configure("ACCEPTED", background="#0b3058")
        self.matcher_tree.tag_configure("REJECTED", background="#272b30")

        ttk.Label(right_panel, text="Top 3 FOS Candidates").pack(anchor="w", padx=8, pady=(0, 6))
        self.matcher_candidates_text = tk.Text(
            right_panel,
            bg=COLORS["bg"],
            fg=COLORS["text"],
            insertbackground=COLORS["text"],
            wrap="word",
            height=18,
            state="disabled",
            cursor="hand2",
        )
        self.matcher_candidates_text.pack(fill="both", expand=True, padx=8, pady=(0, 8))
        self.matcher_candidates_text.bind("<Double-Button-1>", self.assign_candidate_from_panel)

    def fos_record_for_matching(self, idx, row):
        name = row_value(row, self.mapping, "title") or row.get("Stock Name", "") or row.get("Full Name", "")
        price = money(row_value(row, self.mapping, "price") or row.get("Sell Price", ""))
        return {
            "index": idx,
            "name": name,
            "norm_name": duplicate_key_text(name),
            "name_tokens": title_tokens(name),
            "size_tokens": pack_size_tokens(name),
            "number_tokens": numeric_tokens(name),
            "apn": identifier_key(row_value(row, self.mapping, "barcode") or row.get("APN", "")),
            "pde": identifier_key(row_value(row, self.mapping, "sku") or row.get("PDE", "")),
            "price": price,
            "price_value": float(price) if price else None,
            "soh": row_value(row, self.mapping, "inventory") or row.get("SOH", ""),
            "dept": row.get("Dept", "") or row.get("Categories", ""),
        }

    def run_fos_matcher(self):
        if not self.rows:
            messagebox.showwarning("No Z Office Export", "Load the Z Office/FOS export first.", parent=self)
            return
        shopify_rows = self.local_db.all_products_for_matching()
        if not shopify_rows:
            messagebox.showwarning("No Shopify Cache", "Pull Live Shopify into the local DB first.", parent=self)
            return
        self.start_busy("Matching local Shopify products to loaded FOS/Z Office records...")
        self.run_background(self.fos_matcher_worker)

    def fos_matcher_worker(self):
        try:
            matches = self.build_fos_matches()
            self.local_db.replace_fos_matches(matches)
            self.logger.log(f"FOS matcher generated {len(matches):,} Shopify-to-FOS match suggestions.", "success")
            self.after(0, lambda: self.refresh_matcher_results(reset_page=True))
        except Exception as exc:
            msg = str(exc)
            self.logger.log(f"FOS matcher failed: {msg}", "error")
            self.after(0, lambda msg=msg: messagebox.showerror("FOS Matcher Failed", msg, parent=self))
        finally:
            self.after(0, self.stop_busy, "FOS matcher complete")

    def build_fos_matches(self):
        fos_records = [self.fos_record_for_matching(idx, row) for idx, row in enumerate(self.rows)]
        fos_records = [record for record in fos_records if record["name"]]
        by_apn = {}
        by_pde = {}
        token_buckets = {}
        for record in fos_records:
            if record["apn"]:
                by_apn.setdefault(record["apn"], []).append(record)
            if record["pde"]:
                by_pde.setdefault(record["pde"], []).append(record)
            for token in record["name_tokens"]:
                if len(token) >= 4:
                    token_buckets.setdefault(token, []).append(record)

        matches = []
        shopify_rows = self.local_db.all_products_for_matching()
        total = len(shopify_rows)
        seen_fos = {}
        for idx, shopify in enumerate(shopify_rows, start=1):
            if self.cancel_event.is_set():
                break
            shop_title = shopify["title"] or ""
            shop_sku = identifier_key(shopify["sku"])
            shop_barcode = identifier_key(shopify["barcode"])
            shop_title_tokens = title_tokens(shop_title)
            shop_size_tokens = pack_size_tokens(shop_title)
            shop_number_tokens = numeric_tokens(shop_title)
            try:
                shop_price_value = float(money(shopify["price"] or "")) if money(shopify["price"] or "") else None
            except ValueError:
                shop_price_value = None
            best = None
            best_score = -1
            best_reason = "No likely match"
            candidates = {}

            if shop_barcode and len(by_apn.get(shop_barcode, [])) == 1:
                record = by_apn[shop_barcode][0]
                best = record
                best_score = 100
                best_reason = "Exact APN/barcode"
            elif shop_sku and len(by_pde.get(shop_sku, [])) == 1:
                record = by_pde[shop_sku][0]
                best = record
                best_score = 98
                best_reason = "Exact PDE/SKU"
            else:
                if shop_barcode:
                    for record in by_apn.get(shop_barcode, []):
                        candidates[record["index"]] = record
                if shop_sku:
                    for record in by_pde.get(shop_sku, []):
                        candidates[record["index"]] = record
                for token in shop_title_tokens:
                    if len(token) >= 4:
                        for record in token_buckets.get(token, [])[:300]:
                            candidates[record["index"]] = record
                if not candidates and fos_records:
                    candidates = {record["index"]: record for record in fos_records[:500]}

                for record in candidates.values():
                    score = duplicate_ratio(shop_title, record["name"])
                    reasons = []
                    if shop_barcode and record["apn"] and shop_barcode == record["apn"]:
                        score += 80
                        reasons.append("exact APN/barcode")
                    elif shop_barcode and record["apn"]:
                        score -= 20
                    if shop_sku and record["pde"] and shop_sku == record["pde"]:
                        score += 70
                        reasons.append("exact PDE/SKU")
                    elif shop_sku and record["pde"]:
                        score -= 10
                    token_overlap = overlap_score(shop_title_tokens, record["name_tokens"])
                    if token_overlap:
                        score += int(token_overlap * 0.35)
                        reasons.append(f"token overlap {token_overlap}%")
                    size_overlap = overlap_score(shop_size_tokens, record["size_tokens"])
                    if shop_size_tokens or record["size_tokens"]:
                        if size_overlap:
                            score += 12
                            reasons.append("matching size tokens")
                        else:
                            score -= 18
                    number_overlap = overlap_score(shop_number_tokens, record["number_tokens"])
                    if shop_number_tokens and record["number_tokens"] and number_overlap == 0:
                        score -= 12
                    if shop_price_value is not None and record["price_value"] is not None:
                        price_gap = abs(shop_price_value - record["price_value"])
                        if price_gap <= 0.05:
                            score += 8
                            reasons.append("price aligned")
                        elif price_gap >= 10:
                            score -= 10
                    if record["dept"] and record["dept"].lower() in duplicate_key_text(shop_title):
                        score += 4
                    if score > best_score:
                        best = record
                        best_score = score
                        best_reason = ", ".join(reasons[:3]) or "Fuzzy title"

            score = max(0, min(int(best_score if best_score >= 0 else 0), 100))
            if best and best_reason.startswith("Exact APN/barcode"):
                status = "AUTO-ACCEPT"
                reason = best_reason
            elif best and best_reason.startswith("Exact PDE/SKU") and score >= 95:
                status = "AUTO-ACCEPT"
                reason = best_reason
            elif best and score >= 72:
                status = "REVIEW"
                reason = best_reason
            else:
                status = "NO_MATCH"
                reason = best_reason if best else "No likely match"
                best = best or {"index": -1, "name": "", "apn": "", "pde": "", "price": "", "soh": "", "dept": ""}

            if status != "NO_MATCH" and best["index"] in seen_fos and seen_fos[best["index"]] != shopify["product_id"]:
                status = "CONFLICT"
                reason = f"Competes for same FOS row as Shopify product {seen_fos[best['index']]}"
            elif status != "NO_MATCH" and best["index"] >= 0:
                seen_fos[best["index"]] = shopify["product_id"]

            matches.append(
                {
                    "product_id": shopify["product_id"],
                    "variant_id": shopify["variant_id"],
                    "fos_index": best["index"],
                    "shopify_title": shop_title,
                    "shopify_sku": shopify["sku"] or "",
                    "shopify_barcode": shopify["barcode"] or "",
                    "fos_name": best["name"],
                    "fos_apn": best["apn"],
                    "fos_pde": best["pde"],
                    "fos_price": best["price"],
                    "fos_soh": best["soh"],
                    "fos_dept": best["dept"],
                    "score": score,
                    "reason": reason,
                    "status": status,
                }
            )
            if idx % 100 == 0:
                self.after(0, self.status_text.set, f"FOS matching {idx:,} of {total:,}")
        return matches

    def refresh_matcher_results(self, reset_page=False):
        if reset_page:
            self.matcher_page = 0
        self.matcher_tree.delete(*self.matcher_tree.get_children())
        offset = self.matcher_page * self.matcher_page_size
        rows, total = self.local_db.match_rows(self.matcher_status_filter.get(), self.matcher_page_size, offset)
        max_page = max((total - 1) // self.matcher_page_size, 0) if total else 0
        self.matcher_page = max(0, min(self.matcher_page, max_page))
        for row in rows:
            self.matcher_tree.insert(
                "",
                "end",
                iid=str(row["id"]),
                values=(
                    row["status"],
                    row["score"],
                    row["reason"],
                    row["shopify_title"],
                    row["shopify_sku"],
                    row["shopify_barcode"],
                    row["fos_name"],
                    row["fos_apn"],
                    row["fos_pde"],
                    row["fos_price"],
                    row["fos_soh"],
                ),
                tags=(row["status"],),
            )
        if total:
            self.matcher_summary.set(f"{total:,} matches | page {self.matcher_page + 1:,}/{max_page + 1:,}")
        else:
            self.matcher_summary.set("No matches for this filter")
        self.matcher_candidate_lookup = []
        self.set_matcher_candidates_text("Select one matcher row to inspect the top FOS candidates.")

    def change_matcher_page(self, delta):
        self.matcher_page = max(0, self.matcher_page + delta)
        self.refresh_matcher_results()

    def matcher_selection_changed(self, event=None):
        ids = self.selected_match_ids()
        if len(ids) != 1:
            self.matcher_candidate_lookup = []
            self.set_matcher_candidates_text("Select one matcher row to inspect the top FOS candidates.")
            return
        match_id = ids[0]
        with self.local_db.connect() as conn:
            row = conn.execute("SELECT * FROM fos_matches WHERE id = ?", (match_id,)).fetchone()
        if not row:
            self.set_matcher_candidates_text("Could not load the selected matcher row.")
            return
        options = self.matcher_candidate_options(row["shopify_title"] or "")[:3]
        if not options:
            self.set_matcher_candidates_text("No likely FOS candidates found for this Shopify product.")
            return
        lines = [f"Shopify: {row['shopify_title']}", ""]
        for idx, (label, score, record) in enumerate(options, start=1):
            lines.append(f"{idx}. Score {score}")
            lines.append(f"   Name: {record['name']}")
            lines.append(f"   APN: {record['apn'] or '-'}")
            lines.append(f"   PDE: {record['pde'] or '-'}")
            lines.append(f"   Price: {record['price'] or '-'}")
            lines.append(f"   SOH: {record['soh'] or '-'}")
            lines.append(f"   Dept: {record['dept'] or '-'}")
            lines.append("")
        self.set_matcher_candidates_text("\n".join(lines).strip())

    def set_matcher_candidates_text(self, text):
        if not self.matcher_candidates_text:
            return
        self.matcher_candidates_text.configure(state="normal")
        self.matcher_candidates_text.delete("1.0", "end")
        self.matcher_candidates_text.insert("1.0", text)
        self.matcher_candidates_text.configure(state="disabled")

    def assign_candidate_from_panel(self, event=None):
        ids = self.selected_match_ids()
        if len(ids) != 1 or not self.matcher_candidate_lookup:
            return
        index = int(float(self.matcher_candidates_text.index(f"@{event.x},{event.y}").split('.')[0])) if event else 0
        text_line = self.matcher_candidates_text.get(f"{index}.0", f"{index}.end").strip()
        if not text_line or not text_line[0].isdigit() or "." not in text_line:
            return
        candidate_number = int(text_line.split('.', 1)[0]) - 1
        if candidate_number < 0 or candidate_number >= len(self.matcher_candidate_lookup):
            return
        match_id = ids[0]
        label, score, record = self.matcher_candidate_lookup[candidate_number]
        self.local_db.update_fos_match(match_id, record, score, "Manual reassignment from candidate panel", "REVIEW")
        self.refresh_matcher_results()
        self.logger.log(f"Assigned FOS candidate #{candidate_number + 1} from side panel.", "success")

    def matcher_candidate_options(self, shopify_title):
        fos_records = [self.fos_record_for_matching(idx, row) for idx, row in enumerate(self.rows)]
        fos_records = [record for record in fos_records if record["name"]]
        options = []
        shop_title_tokens = title_tokens(shopify_title)
        shop_size_tokens = pack_size_tokens(shopify_title)
        shop_number_tokens = numeric_tokens(shopify_title)
        for record in fos_records:
            score = duplicate_ratio(shopify_title, record["name"])
            token_overlap = overlap_score(shop_title_tokens, record["name_tokens"])
            if token_overlap:
                score += int(token_overlap * 0.35)
            size_overlap = overlap_score(shop_size_tokens, record["size_tokens"])
            if size_overlap:
                score += 12
            elif shop_size_tokens and record["size_tokens"]:
                score -= 18
            number_overlap = overlap_score(shop_number_tokens, record["number_tokens"])
            if shop_number_tokens and record["number_tokens"] and number_overlap == 0:
                score -= 10
            score = max(0, min(100, int(score)))
            if score >= 55:
                label = f"{score:>3} | {record['name']} | APN {record['apn'] or '-'} | PDE {record['pde'] or '-'} | ${record['price'] or '-'}"
                options.append((label, score, record))
        options.sort(key=lambda item: (-item[1], item[2]["name"].lower()))
        return options[:40]

    def manual_reassign_match(self):
        ids = self.selected_match_ids()
        if len(ids) != 1:
            messagebox.showwarning("Select One Match", "Select exactly one matcher row first.", parent=self)
            return
        match_id = ids[0]
        with self.local_db.connect() as conn:
            row = conn.execute("SELECT * FROM fos_matches WHERE id = ?", (match_id,)).fetchone()
        if not row:
            messagebox.showerror("Match Not Found", "Could not load the selected match row.", parent=self)
            return
        options = self.matcher_candidate_options(row["shopify_title"] or "")
        if not options:
            messagebox.showinfo("No Candidates", "No reasonable FOS candidates were found for this Shopify product.", parent=self)
            return
        labels = [label for label, score, record in options]
        prompt = "Enter the candidate number to assign:\n\n" + "\n".join(
            f"{idx+1}. {label}" for idx, label in enumerate(labels[:12])
        )
        choice = simpledialog.askstring(
            "Manual Reassign",
            prompt,
            parent=self,
        )
        if choice is None:
            return
        try:
            selected_index = int(choice) - 1
        except ValueError:
            messagebox.showerror("Invalid Choice", "Enter a valid candidate number.", parent=self)
            return
        if selected_index < 0 or selected_index >= len(options[:12]):
            messagebox.showerror("Invalid Choice", "Choice is out of range.", parent=self)
            return
        label, score, record = options[selected_index]
        self.local_db.update_fos_match(match_id, record, score, "Manual reassignment", "REVIEW")
        self.refresh_matcher_results()
        self.logger.log(f"Manually reassigned FOS match for {row['shopify_title']} -> {record['name']}", "success")

    def selected_match_ids(self):
        return [int(iid) for iid in self.matcher_tree.selection() if str(iid).isdigit()]

    def accept_selected_matches(self):
        self.apply_match_acceptance(self.selected_match_ids())

    def reject_selected_matches(self):
        ids = self.selected_match_ids()
        if not ids:
            messagebox.showwarning("No Selection", "Select one or more matcher rows first.", parent=self)
            return
        for match_id in ids:
            self.local_db.set_match_status(match_id, "REJECTED")
        self.refresh_matcher_results()
        self.logger.log(f"Rejected {len(ids):,} FOS match suggestion(s).", "warning")

    def accept_high_confidence_matches(self):
        rows, total = self.local_db.match_rows("AUTO-ACCEPT", 100000, 0)
        ids = [row["id"] for row in rows]
        self.apply_match_acceptance(ids)

    def apply_match_acceptance(self, match_ids):
        if not match_ids:
            messagebox.showwarning("No Matches", "No match rows selected.", parent=self)
            return
        if not messagebox.askyesno(
            "Accept FOS Matches",
            f"Copy FOS APN/PDE/price/SOH into local Shopify records for {len(match_ids):,} match(es)?",
            parent=self,
        ):
            return
        with self.local_db.connect() as conn:
            rows = conn.execute(
                f"SELECT * FROM fos_matches WHERE id IN ({','.join('?' for _ in match_ids)})",
                match_ids,
            ).fetchall()
        accepted = 0
        rejected_for_conflict = 0
        for row in rows:
            if row["status"] in {"NO_MATCH", "REJECTED", "CONFLICT"} or not row["variant_id"]:
                continue
            product, variants = self.local_db.get_product(row["product_id"])
            variant = next((v for v in variants if v["id"] == row["variant_id"]), variants[0] if variants else None)
            if not variant:
                continue
            new_sku = identifier_key(row["fos_pde"] or variant["sku"])
            new_barcode = identifier_key(row["fos_apn"] or variant["barcode"])
            new_price = money(row["fos_price"] or variant["price"])
            new_soh = row["fos_soh"] if row["fos_soh"] not in (None, "") else variant["inventory_quantity"]
            if row["fos_soh"] not in (None, "") and stock_int(row["fos_soh"]) is None:
                self.local_db.set_match_status(row["id"], "CONFLICT")
                rejected_for_conflict += 1
                continue
            conflicts = self.local_db.variant_identifier_conflicts(variant["id"], new_sku, new_barcode)
            if conflicts:
                self.local_db.set_match_status(row["id"], "CONFLICT")
                self.logger.log(f"Match conflict for {row['shopify_title']}: {'; '.join(conflicts)}", "warning")
                rejected_for_conflict += 1
                continue
            fields = {
                "title": variant["title"],
                "sku": new_sku,
                "barcode": new_barcode,
                "price": new_price or variant["price"],
                "compare_at_price": variant["compare_at_price"],
                "inventory_policy": variant["inventory_policy"],
                "fulfillment_service": variant["fulfillment_service"],
                "taxable": bool(variant["taxable"]),
                "inventory_quantity": new_soh,
                "cost": variant["cost"],
            }
            self.local_db.save_variant_edits(variant["id"], fields)
            self.local_db.set_match_status(row["id"], "ACCEPTED")
            accepted += 1
        self.refresh_matcher_results()
        self.refresh_shopify_library()
        message = f"Accepted {accepted:,} FOS match(es); local Shopify variants marked dirty."
        if rejected_for_conflict:
            message += f" {rejected_for_conflict:,} were moved to CONFLICT for manual review."
        self.logger.log(message, "success" if accepted else "warning")

    def pull_shopify_library(self):
        if not self.validate_config():
            return
        if not messagebox.askyesno(
            "Pull Shopify Catalogue",
            "Replace the local Shopify cache with the current live Shopify product list?\n\nUnsaved local Shopify edits will be overwritten.",
            parent=self,
        ):
            return
        self.start_busy("Pulling live Shopify catalogue into local DB...")
        self.run_background(self.pull_shopify_library_worker)

    def pull_shopify_library_worker(self):
        try:
            client = ShopifyClient(self.config_data, self.logger, self.save_token_config, self.set_api_rate)
            self.logger.log("Starting live Shopify catalogue pull...")
            products = client.fetch_all_products()
            self.after(0, self.status_text.set, f"Writing {len(products):,} Shopify products to local DB...")
            self.local_db.replace_from_shopify(products)
            self.logger.log(f"Local Shopify DB refreshed with {len(products):,} live products.", "success")
            self.after(0, lambda: self.refresh_shopify_library(reset_page=True))
            self.after(0, lambda: messagebox.showinfo("Shopify Cache Updated", f"Cached {len(products):,} Shopify products locally.", parent=self))
        except Exception as exc:
            msg = str(exc)
            self.logger.log(f"Could not refresh local Shopify DB: {msg}", "error")
            self.after(0, lambda msg=msg: messagebox.showerror("Shopify Pull Failed", msg, parent=self))
        finally:
            self.after(0, self.stop_busy, "Shopify catalogue pull finished")

    def refresh_shopify_library(self, reset_page=False):
        if reset_page:
            self.shopify_page = 0
        self.shopify_tree.delete(*self.shopify_tree.get_children())
        offset = self.shopify_page * self.shopify_page_size
        rows, total = self.local_db.product_rows(self.shopify_page_size, offset, self.shopify_search.get().strip())
        max_page = max((total - 1) // self.shopify_page_size, 0) if total else 0
        self.shopify_page = max(0, min(self.shopify_page, max_page))
        if self.shopify_page * self.shopify_page_size != offset:
            rows, total = self.local_db.product_rows(self.shopify_page_size, self.shopify_page * self.shopify_page_size, self.shopify_search.get().strip())
        for row in rows:
            product, variants = self.local_db.get_product(row["id"])
            first_sku = row["first_sku"] or ""
            dirty = "*" if row["dirty"] or any(v["dirty"] for v in variants) else ""
            tags = ("dirty",) if dirty else ()
            self.shopify_tree.insert(
                "",
                "end",
                iid=str(row["id"]),
                values=(
                    dirty,
                    row["title"],
                    row["product_type"],
                    first_sku,
                    row["first_price"] or "",
                    row["first_cost"] or "",
                    "" if row["first_soh"] is None else row["first_soh"],
                    row["first_barcode"] or "",
                    row["status"],
                    row["variant_count"],
                ),
                tags=tags,
            )
        if total:
            start = self.shopify_page * self.shopify_page_size + 1
            end = min(start + len(rows) - 1, total)
            self.shopify_summary.set(f"Local DB: {total:,} products | page {self.shopify_page + 1:,}/{max_page + 1:,} | rows {start:,}-{end:,}")
        else:
            self.shopify_summary.set("Local DB: no products cached")

    def change_shopify_page(self, delta):
        self.shopify_page = max(0, self.shopify_page + delta)
        self.refresh_shopify_library()

    def shopify_product_selected(self, event=None):
        selection = self.shopify_tree.selection()
        if not selection or not str(selection[0]).isdigit():
            return
        self.load_shopify_product(int(selection[0]))
        product, variants = self.local_db.get_product(int(selection[0]))
        first = variants[0] if variants else None
        if product:
            self.shopify_quick_vars["status"].set(product["status"] or "")
            self.shopify_quick_vars["product_type"].set(product["product_type"] or "")
        if first:
            self.shopify_quick_vars["price"].set(first["price"] or "")
            self.shopify_quick_vars["cost"].set(first["cost"] or "")
            self.shopify_quick_vars["inventory_quantity"].set("" if first["inventory_quantity"] is None else str(first["inventory_quantity"]))
            self.shopify_quick_vars["barcode"].set(first["barcode"] or "")

    def load_shopify_product(self, product_id):
        product, variants = self.local_db.get_product(product_id)
        if not product:
            return
        self.shopify_selected_id = product_id
        self.shopify_variant_selected_id = None
        for key, var in self.shopify_product_vars.items():
            var.set(str(product[key] or ""))
        self.shopify_body_text.delete("1.0", "end")
        self.shopify_body_text.insert("1.0", product["body_html"] or "")
        self.refresh_shopify_html_preview()
        self.shopify_variant_tree.delete(*self.shopify_variant_tree.get_children())
        for variant in variants:
            dirty = "*" if variant["dirty"] else ""
            tags = ("dirty",) if dirty else ()
            self.shopify_variant_tree.insert(
                "",
                "end",
                iid=str(variant["id"]),
                values=(dirty, variant["title"], variant["sku"], variant["price"]),
                tags=tags,
            )
        self.shopify_raw_text.delete("1.0", "end")
        try:
            raw = json.loads(product["raw_json"])
            self.shopify_raw_text.insert("1.0", json.dumps(raw, indent=2, ensure_ascii=False))
        except Exception:
            self.shopify_raw_text.insert("1.0", product["raw_json"] or "")
        self.refresh_publish_readiness()

    def refresh_shopify_html_preview(self):
        html = self.shopify_body_text.get("1.0", "end").strip()
        rendered = render_html_text(html)
        self.shopify_body_preview.configure(state="normal")
        self.shopify_body_preview.delete("1.0", "end")
        self.shopify_body_preview.insert("1.0", rendered)
        self.shopify_body_preview.configure(state="disabled")

    def shopify_variant_selected(self, event=None):
        selection = self.shopify_variant_tree.selection()
        if not selection or not str(selection[0]).isdigit() or not self.shopify_selected_id:
            return
        variant_id = int(selection[0])
        product, variants = self.local_db.get_product(self.shopify_selected_id)
        variant = next((v for v in variants if v["id"] == variant_id), None)
        if not variant:
            return
        self.shopify_variant_selected_id = variant_id
        for key, var in self.shopify_variant_vars.items():
            if key == "taxable":
                var.set("true" if variant["taxable"] else "false")
            else:
                var.set(str(variant[key] or ""))

    def selected_shopify_product_ids(self):
        return [int(iid) for iid in self.shopify_tree.selection() if str(iid).isdigit()]

    def apply_shopify_quick_edits(self):
        product_ids = self.selected_shopify_product_ids()
        if not product_ids:
            messagebox.showwarning("No Selection", "Select one or more Shopify Library rows first.", parent=self)
            return
        product_fields = {
            "status": self.shopify_quick_vars["status"].get().strip(),
            "product_type": self.shopify_quick_vars["product_type"].get().strip(),
        }
        variant_fields = {
            "price": self.shopify_quick_vars["price"].get().strip(),
            "cost": self.shopify_quick_vars["cost"].get().strip(),
            "inventory_quantity": self.shopify_quick_vars["inventory_quantity"].get().strip(),
            "barcode": self.shopify_quick_vars["barcode"].get().strip(),
        }
        if not any(product_fields.values()) and not any(variant_fields.values()):
            messagebox.showwarning("No Values", "Enter at least one quick-edit value.", parent=self)
            return
        if not messagebox.askyesno("Apply Quick Edits", f"Apply non-empty quick-edit values to {len(product_ids):,} selected row(s)?", parent=self):
            return
        self.local_db.bulk_update_products(product_ids, product_fields, variant_fields)
        self.refresh_shopify_library()
        self.logger.log(f"Applied local quick edits to {len(product_ids):,} Shopify product row(s).", "success")

    def show_shopify_context_menu(self, event):
        iid = self.shopify_tree.identify_row(event.y)
        if iid and iid not in self.shopify_tree.selection():
            self.shopify_tree.selection_set(iid)
        if self.shopify_tree.selection():
            self.shopify_context_menu.tk_popup(event.x_root, event.y_root)

    def bulk_prompt_status(self):
        value = simpledialog.askstring("Set Status", "Enter status: active, draft, or archived", parent=self)
        if value:
            self.bulk_apply_shopify_context(product_fields={"status": value.strip()})

    def bulk_prompt_stock(self):
        value = simpledialog.askinteger("Set Stock on Hand", "Enter stock on hand quantity:", parent=self)
        if value is not None:
            self.bulk_apply_shopify_context(variant_fields={"inventory_quantity": str(value)})

    def bulk_prompt_category(self):
        value = simpledialog.askstring("Set Product Category", "Enter product category/type:", parent=self)
        if value:
            self.bulk_apply_shopify_context(product_fields={"product_type": value.strip()})

    def bulk_apply_shopify_context(self, product_fields=None, variant_fields=None):
        product_ids = self.selected_shopify_product_ids()
        if not product_ids:
            return
        self.local_db.bulk_update_products(product_ids, product_fields or {}, variant_fields or {})
        self.refresh_shopify_library()
        self.logger.log(f"Applied right-click local edit to {len(product_ids):,} selected Shopify product row(s).", "success")

    def delete_selected_shopify_local(self):
        product_ids = self.selected_shopify_product_ids()
        if not product_ids:
            messagebox.showwarning("No Selection", "Select one or more Shopify Library rows first.", parent=self)
            return
        if not messagebox.askyesno(
            "Delete From Local Library",
            f"Remove {len(product_ids):,} selected product(s) from the local Shopify Library cache?\n\nThis does not delete anything from live Shopify.",
            parent=self,
        ):
            return
        self.local_db.delete_products_local(product_ids)
        if self.shopify_selected_id in product_ids:
            self.shopify_selected_id = None
        self.refresh_shopify_library()
        self.logger.log(f"Deleted {len(product_ids):,} product(s) from local Shopify Library cache only.", "warning")

    def merge_selected_shopify_products(self):
        product_ids = self.selected_shopify_product_ids()
        if len(product_ids) != 2:
            messagebox.showwarning("Select Two Products", "Select exactly two Shopify Library products to merge.", parent=self)
            return
        self.merge_shopify_product_pair(product_ids[0], product_ids[1])

    def merge_shopify_product_pair(self, left_id, right_id):
        left_product, left_variants = self.local_db.get_product(left_id)
        right_product, right_variants = self.local_db.get_product(right_id)
        if not left_product or not right_product:
            messagebox.showerror("Merge Error", "Could not load both selected products from the local database.", parent=self)
            return
        dialog = MergeProductsDialog(self, left_product, left_variants, right_product, right_variants)
        self.wait_window(dialog)
        if not dialog.result:
            return
        self.local_db.merge_products_local(
            dialog.result["keep_id"],
            dialog.result["remove_id"],
            dialog.result["product_fields"],
            dialog.result["variant_fields"],
            dialog.result["remove_other"],
        )
        self.refresh_shopify_library()
        self.load_shopify_product(dialog.result["keep_id"])
        self.logger.log(
            f"Merged local Shopify products. Kept {dialog.result['keep_id']}; copied selected fields from {dialog.result['remove_id']}.",
            "success",
        )

    def run_duplicates_checker(self):
        self.start_busy("Scanning local Shopify Library for suspected duplicates...")
        self.after(50, self.finish_duplicates_checker)

    def finish_duplicates_checker(self):
        try:
            candidates = self.local_db.duplicate_candidates()
        finally:
            self.stop_busy("Duplicates scan complete")
        if not candidates:
            messagebox.showinfo("Duplicates Checker", "No likely duplicates found in the local Shopify Library.", parent=self)
            return
        while candidates:
            dialog = DuplicatesCheckerDialog(self, candidates)
            self.wait_window(dialog)
            if not dialog.result:
                return
            self.merge_shopify_product_pair(dialog.result["left_id"], dialog.result["right_id"])
            candidates = self.local_db.duplicate_candidates()

    def save_shopify_local_edits(self):
        if not self.shopify_selected_id:
            messagebox.showwarning("No Shopify Product", "Select a Shopify product from the local library first.", parent=self)
            return
        fields = {key: var.get().strip() for key, var in self.shopify_product_vars.items()}
        body_html = self.shopify_body_text.get("1.0", "end").strip()
        self.local_db.save_product_edits(self.shopify_selected_id, fields, body_html)
        if self.shopify_variant_selected_id:
            variant_fields = {key: var.get().strip() for key, var in self.shopify_variant_vars.items()}
            variant_fields["taxable"] = variant_fields.get("taxable", "").lower() in {"1", "true", "yes", "y"}
            self.local_db.save_variant_edits(self.shopify_variant_selected_id, variant_fields)
        self.refresh_shopify_library()
        self.load_shopify_product(self.shopify_selected_id)
        self.logger.log("Saved local Shopify edits. Product is marked dirty until pushed.", "success")

    def push_selected_shopify_dirty(self):
        if not self.shopify_selected_id:
            messagebox.showwarning("No Shopify Product", "Select a Shopify product first.", parent=self)
            return
        self.push_shopify_dirty(only_product_id=self.shopify_selected_id)

    def push_all_shopify_dirty(self):
        self.push_shopify_dirty(only_product_id=None)

    def push_shopify_dirty(self, only_product_id=None):
        products = self.local_db.dirty_products(only_product_id)
        variants = self.local_db.dirty_variants(only_product_id)
        if not products and not variants:
            messagebox.showinfo("Nothing to Push", "No dirty local Shopify edits found.", parent=self)
            return
        label = "selected product" if only_product_id else "all dirty products"
        if not messagebox.askyesno("Push Local Edits", f"Push local edits for {label} to live Shopify?", parent=self):
            return
        self.run_background(lambda: self.push_shopify_dirty_worker(only_product_id))

    def push_shopify_dirty_worker(self, only_product_id=None):
        client = ShopifyClient(self.config_data, self.logger, self.save_token_config, self.set_api_rate)
        clean_products = []
        clean_variants = []
        try:
            for product in self.local_db.dirty_products(only_product_id):
                payload = {
                    "title": product["title"],
                    "handle": product["handle"],
                    "body_html": product["body_html"],
                    "vendor": product["vendor"],
                    "product_type": product["product_type"],
                    "tags": product["tags"],
                    "status": product["status"],
                }
                client.update_product(product["id"], payload)
                for mf in self.local_db.dirty_metafields(product_id=product["id"]):
                    try:
                        sid = client.upsert_metafield(
                            product["id"],
                            mf["namespace"],
                            mf["key"],
                            mf["value"],
                            mf["type"],
                            existing_id=mf["shopify_metafield_id"],
                        )
                        self.local_db.mark_metafield_clean(mf["id"], sid)
                    except Exception as exc:
                        self.logger.log(f"Metafield push failed ({mf['namespace']}.{mf['key']}): {exc}", "error")
                clean_products.append(product["id"])
                self.logger.log(f"Pushed Shopify product edits: {product['title']} ({product['id']})", "success")
            for variant in self.local_db.dirty_variants(only_product_id):
                payload = {
                    "title": variant["title"],
                    "sku": variant["sku"],
                    "barcode": variant["barcode"],
                    "price": variant["price"],
                    "compare_at_price": variant["compare_at_price"] or None,
                    "inventory_policy": variant["inventory_policy"],
                    "fulfillment_service": variant["fulfillment_service"],
                    "taxable": bool(variant["taxable"]),
                }
                client.update_variant(variant["id"], payload)
                if variant["inventory_item_id"] and variant["cost"] not in (None, ""):
                    client.update_inventory_item(variant["inventory_item_id"], {"cost": str(variant["cost"])})
                if variant["inventory_item_id"] and variant["inventory_quantity"] is not None and self.config_data.get("location_id"):
                    client.set_inventory(self.config_data["location_id"], variant["inventory_item_id"], int(variant["inventory_quantity"]))
                clean_variants.append(variant["id"])
                self.logger.log(f"Pushed Shopify variant edits: {variant['sku'] or variant['id']}", "success")
            self.local_db.mark_clean(clean_products, clean_variants)
            self.after(0, self.refresh_shopify_library)
            if self.shopify_selected_id:
                self.after(0, self.load_shopify_product, self.shopify_selected_id)
            self.after(0, lambda: messagebox.showinfo("Push Complete", "Local Shopify edits were pushed successfully.", parent=self))
        except Exception as exc:
            msg = str(exc)
            self.logger.log(f"Push local Shopify edits failed: {msg}", "error")
            self.after(0, lambda msg=msg: messagebox.showerror("Push Failed", msg, parent=self))

    def tree(self, parent):
        holder = ttk.Frame(parent)
        holder.pack(fill="both", expand=True, padx=8, pady=(0, 8))
        tree = ttk.Treeview(holder, show="headings")
        y = ttk.Scrollbar(holder, orient="vertical", command=tree.yview)
        x = ttk.Scrollbar(holder, orient="horizontal", command=tree.xview)
        tree.configure(yscrollcommand=y.set, xscrollcommand=x.set)
        tree.grid(row=0, column=0, sticky="nsew")
        y.grid(row=0, column=1, sticky="ns")
        x.grid(row=1, column=0, sticky="ew")
        holder.columnconfigure(0, weight=1)
        holder.rowconfigure(0, weight=1)
        return tree

    def options(self, parent):
        defaults = {
            "title": False,
            "body_html": False,
            "sku": True,
            "barcode": True,
            "price": True,
            "inventory": True,
            "create_new": False,
            "draft": True,
            "active": False,
        }
        labels = {
            "title": "Product title",
            "body_html": "Product description (body HTML)",
            "sku": "Variant SKU",
            "barcode": "Variant barcode",
            "price": "Variant price (RRP)",
            "inventory": "Inventory stock on hand",
            "create_new": "Create new products if not found in Shopify",
            "draft": "Set new products to Draft status (recommended)",
            "active": "Set new products to Active status",
        }
        for key, label in labels.items():
            var = tk.BooleanVar(value=defaults[key])
            self.sync_vars[key] = var
            ttk.Checkbutton(parent, text=label, variable=var, command=self.option_changed).pack(anchor="w", padx=12, pady=3)
        ttk.Separator(parent).pack(fill="x", padx=10, pady=12)
        ttk.Label(parent, text="Match products by:", font=("Segoe UI", 9, "bold")).pack(anchor="w", padx=12, pady=(0, 4))
        ttk.Radiobutton(parent, text="SKU", variable=self.match_mode, value="sku").pack(anchor="w", padx=22, pady=2)
        ttk.Radiobutton(parent, text="Barcode", variable=self.match_mode, value="barcode").pack(anchor="w", padx=22, pady=2)
        ttk.Radiobutton(parent, text="Both (SKU first, fallback to barcode)", variable=self.match_mode, value="both").pack(anchor="w", padx=22, pady=2)

    def option_changed(self):
        if self.sync_vars["active"].get():
            self.sync_vars["draft"].set(False)
        elif not self.sync_vars["draft"].get():
            self.sync_vars["draft"].set(True)

    def load_config(self):
        if not CONFIG_PATH.exists():
            return DEFAULT_CONFIG.copy()
        try:
            data = json.loads(CONFIG_PATH.read_text(encoding="utf-8"))
        except (OSError, json.JSONDecodeError):
            return DEFAULT_CONFIG.copy()
        merged = {**DEFAULT_CONFIG, **data}
        if data.get("access_token") and not data.get("client_id"):
            merged["access_token"] = ""
            merged["token_expires_at"] = 0
        return merged

    def save_config(self):
        CONFIG_PATH.write_text(json.dumps(self.config_data, indent=2), encoding="utf-8")

    def open_settings(self):
        dialog = SettingsDialog(self, self.config_data)
        self.wait_window(dialog)
        if dialog.result:
            existing_secret = self.config_data.get("client_secret", "")
            self.config_data.update(dialog.result)
            if dialog.result.get("client_secret") != existing_secret:
                self.config_data["access_token"] = ""
                self.config_data["token_expires_at"] = 0
            self.save_config()
            self.logger.log("Settings saved.", "success")

    def help(self):
        messagebox.showinfo(
            "Help",
            "Settings now use Shopify Dev Dashboard credentials.\n\n"
            "1. In Shopify Dev Dashboard, open the app Settings.\n"
            "2. Copy Client ID and Client secret into this tool.\n"
            "3. Make sure the app version is released and installed on the store.\n"
            "4. Run Test Shopify Auth before the first dry-run.",
            parent=self,
        )

    def test_auth(self):
        if not self.validate_config():
            return
        self.run_background(self.auth_worker)

    def auth_worker(self):
        try:
            client = ShopifyClient(self.config_data, self.logger, self.save_token_config, self.set_api_rate)
            client.ensure_token(force=True)
            products = client.fetch_one_product_for_auth_test()
            self.logger.log(f"Shopify auth OK. Sample product check returned {len(products)} product(s).", "success")
            self.after(0, lambda: messagebox.showinfo("Shopify Auth OK", "Client ID/Secret worked and Shopify API access is ready.", parent=self))
        except Exception as exc:
            msg = str(exc)
            self.logger.log(f"Shopify auth failed: {msg}", "error")
            self.after(0, lambda msg=msg: messagebox.showerror("Shopify Auth Failed", msg, parent=self))

    def save_token_config(self, config):
        self.config_data.update(config)
        self.save_config()

    def save_ebay_token_config(self, config):
        self.config_data.update(config)
        self.save_config()

    def start_ebay_oauth(self):
        try:
            client = EbayClient(self.config_data, self.logger, self.save_ebay_token_config)
            url = client.authorization_url()
        except Exception as exc:
            messagebox.showerror("eBay OAuth", str(exc), parent=self)
            return
        self.clipboard_clear()
        self.clipboard_append(url)
        message = (
            "The eBay OAuth URL has been copied to your clipboard.\n\n"
            "Open it in your browser, approve access, then use 'Paste OAuth Code' with the returned code."
        )
        messagebox.showinfo(
            "eBay Sandbox OAuth",
            message,
            parent=self,
        )
        self.logger.log("Generated eBay sandbox OAuth URL and copied it to clipboard.", "success")

    def finish_ebay_oauth(self):
        code = simpledialog.askstring("eBay OAuth Code", "Paste the eBay authorization code here:", parent=self)
        if not code:
            return
        self.start_busy("Exchanging eBay sandbox OAuth code...")
        self.run_background(lambda: self.ebay_oauth_worker(code.strip()))

    def ebay_oauth_worker(self, code):
        try:
            client = EbayClient(self.config_data, self.logger, self.save_ebay_token_config)
            client.exchange_code(code)
            self.logger.log("eBay sandbox OAuth connected successfully.", "success")
            self.after(0, lambda: messagebox.showinfo("eBay OAuth", "eBay sandbox OAuth connected successfully.", parent=self))
        except Exception as exc:
            msg = str(exc)
            self.logger.log(f"eBay OAuth failed: {msg}", "error")
            self.after(0, lambda msg=msg: messagebox.showerror("eBay OAuth Failed", msg, parent=self))
        finally:
            self.after(0, self.stop_busy, "eBay OAuth finished")

    def pull_ebay_listings(self):
        missing = []
        for key, label in [("ebay_client_id", "eBay Client ID"), ("ebay_client_secret", "eBay Client Secret"), ("ebay_redirect_uri", "eBay Redirect URI / RuName")]:
            if not self.config_data.get(key):
                missing.append(label)
        if missing:
            message = "Please enter:\n\n" + "\n".join(missing)
            messagebox.showerror("Missing eBay Settings", message, parent=self)
            self.open_settings()
            return
        if not self.config_data.get("ebay_access_token"):
            messagebox.showwarning("eBay OAuth Required", "Connect eBay Sandbox first.", parent=self)
            return
        self.start_busy("Pulling eBay sandbox listings...")
        self.run_background(self.pull_ebay_listings_worker)

    def pull_ebay_listings_worker(self):
        try:
            client = EbayClient(self.config_data, self.logger, self.save_ebay_token_config)
            rows = client.pull_listing_snapshot()
            self.local_db.replace_ebay_listings(rows)
            self.logger.log(f"Pulled {len(rows):,} eBay sandbox inventory item(s).", "success")
            self.after(0, self.refresh_ebay_listings)
        except Exception as exc:
            msg = str(exc)
            self.logger.log(f"eBay listings pull failed: {msg}", "error")
            self.after(0, lambda msg=msg: messagebox.showerror("eBay Pull Failed", msg, parent=self))
        finally:
            self.after(0, self.stop_busy, "eBay listings pull complete")

    def refresh_ebay_listings(self):
        self.ebay_tree.delete(*self.ebay_tree.get_children())
        rows, total = self.local_db.ebay_listing_rows(limit=1000, offset=0)
        for row in rows:
            self.ebay_tree.insert(
                "",
                "end",
                iid=str(row["listing_id"]),
                values=(row["sku"], row["title"], row["status"], row["quantity"], row["marketplace_id"], row["price"]),
            )
        self.ebay_summary.set(f"{total:,} eBay listing(s) cached")
        self.show_ebay_listing_details(None)

    def ebay_listing_selected(self, event=None):
        selection = self.ebay_tree.selection()
        listing_id = str(selection[0]) if selection else None
        self.show_ebay_listing_details(listing_id)

    def show_ebay_listing_details(self, listing_id):
        self.ebay_selected_listing_id = listing_id
        text = "Select an eBay listing to inspect its cached JSON."
        if listing_id:
            with self.local_db.connect() as conn:
                row = conn.execute("SELECT * FROM ebay_listings WHERE listing_id = ?", (listing_id,)).fetchone()
            if row:
                try:
                    payload = json.loads(row["raw_json"])
                    text = json.dumps(payload, indent=2, ensure_ascii=False)
                except Exception:
                    text = row["raw_json"]
        self.ebay_raw_text.configure(state="normal")
        self.ebay_raw_text.delete("1.0", "end")
        self.ebay_raw_text.insert("1.0", text)
        self.ebay_raw_text.configure(state="disabled")

    def load_file_dialog(self):
        initial = self.config_data.get("export_path") or ""
        path = filedialog.askopenfilename(
            title="Load Z Office Export",
            initialdir=os.path.dirname(initial) if initial else None,
            filetypes=[("Z Office exports", "*.csv *.xlsx *.xls"), ("CSV files", "*.csv"), ("Excel files", "*.xlsx *.xls")],
        )
        if path:
            self.load_export(path)

    def load_export(self, path):
        try:
            self.rows, self.headers = self.read_export(path)
        except Exception as exc:
            self.logger.log(f"Could not load export: {exc}", "error")
            messagebox.showerror("File Load Error", str(exc), parent=self)
            return
        self.excluded_rows.clear()
        self.browser_page = 0
        self.editor_page = 0
        self.current_editor_index = None
        self.diff_rows = []
        self.mapping = self.auto_map(self.headers)
        self.config_data["export_path"] = path
        self.save_config()
        self.populate_preview()
        self.preview_summary.configure(text=f"Loaded {len(self.rows):,} products from export")
        missing = [FIELD_LABELS[field] for field in REQUIRED_FIELDS if not self.mapping.get(field)]
        if missing:
            self.logger.log("Missing required column mapping: " + ", ".join(missing), "warning")
            self.open_mapping()
        else:
            self.logger.log(f"Loaded {len(self.rows):,} rows from {path}", "success")

    def read_export(self, path):
        p = pathlib.Path(path)
        if not p.exists():
            raise FileNotFoundError(f"File not found: {path}")
        if p.suffix.lower() == ".csv":
            with open(p, "r", newline="", encoding="utf-8-sig") as handle:
                sample = handle.read(4096)
                handle.seek(0)
                try:
                    dialect = csv.Sniffer().sniff(sample)
                except csv.Error:
                    dialect = csv.excel
                reader = csv.DictReader(handle, dialect=dialect)
                headers = list(reader.fieldnames or [])
                return [dict(row) for row in reader], headers
        if p.suffix.lower() in (".xlsx", ".xls"):
            return self.read_excel(p)
        raise ValueError("Unsupported file type. Choose .csv, .xlsx, or .xls.")

    def read_excel(self, path):
        if openpyxl is None:
            raise RuntimeError("openpyxl is required for Excel files. Run: pip install openpyxl")
        handle = None
        try:
            if path.suffix.lower() == ".xls":
                handle = open(path, "rb")
                workbook = openpyxl.load_workbook(handle, read_only=True, data_only=True)
            else:
                workbook = openpyxl.load_workbook(path, read_only=True, data_only=True)
        except Exception as exc:
            if handle:
                handle.close()
            if path.suffix.lower() == ".xls":
                raise RuntimeError("This .xls file is not readable with openpyxl. Save/export it as .xlsx or CSV.") from exc
            raise
        sheet = workbook.active
        rows_iter = sheet.iter_rows(values_only=True)
        try:
            headers = [str(value or "").strip() for value in next(rows_iter)]
        except StopIteration:
            return [], []
        rows = []
        for values in rows_iter:
            row = {header: values[idx] if idx < len(values) else "" for idx, header in enumerate(headers)}
            if any(str(value or "").strip() for value in row.values()):
                rows.append(row)
        workbook.close()
        if handle:
            handle.close()
        return rows, headers

    def auto_map(self, headers):
        normalized = {normalize_header(header): header for header in headers}
        compact = {compact_header(header): header for header in headers}
        mapping = {}
        for field, aliases in FIELD_ALIASES.items():
            found = ""
            for alias in aliases:
                if normalize_header(alias) in normalized:
                    found = normalized[normalize_header(alias)]
                    break
                if compact_header(alias) in compact:
                    found = compact[compact_header(alias)]
                    break
            mapping[field] = found
        return mapping

    def open_mapping(self):
        if not self.headers:
            messagebox.showwarning("No Export Loaded", "Load a Z Office export first.", parent=self)
            return
        dialog = MappingDialog(self, self.headers, self.mapping)
        self.wait_window(dialog)
        if dialog.result:
            self.mapping = dialog.result
            self.refresh_product_browser()
            self.refresh_editor_list()
            self.logger.log("Column mapping updated.", "success")

    def populate_preview(self):
        self.refresh_preview_rows()
        self.bulk_combo.configure(values=self.headers)
        if self.headers and not self.bulk_column.get():
            self.bulk_column.set(self.headers[0])
        self.build_editor_form()
        self.refresh_product_browser()
        self.refresh_editor_list()
        self.clear_diff_after_edit("Loaded product records")

    def refresh_preview_rows(self):
        self.preview_tree.delete(*self.preview_tree.get_children())
        self.preview_tree["columns"] = self.headers
        for header in self.headers:
            self.preview_tree.heading(header, text=header)
            self.preview_tree.column(header, width=130, anchor="w")
        for row in self.rows[:20]:
            self.preview_tree.insert("", "end", values=[row.get(header, "") for header in self.headers])

    def active_row_items(self):
        return [(idx, row) for idx, row in enumerate(self.rows) if idx not in self.excluded_rows]

    def browser_columns(self):
        return ["Included"] + self.headers

    def refresh_product_browser(self):
        self.browser_tree.delete(*self.browser_tree.get_children())
        columns = self.browser_columns()
        self.browser_tree["columns"] = columns
        for col in columns:
            self.browser_tree.heading(col, text=col, command=lambda c=col: self.sort_browser(c))
            self.browser_tree.column(col, width=95 if col != "Included" else 80, anchor="w")
        items = list(enumerate(self.rows))
        sort_col = self.browser_sort.get("column")
        if sort_col:
            reverse = self.browser_sort.get("reverse", False)
            items.sort(key=lambda item: self.sort_value(item[1].get(sort_col, "") if sort_col != "Included" else item[0] not in self.excluded_rows), reverse=reverse)
        self.browser_items = items
        max_page = max((len(items) - 1) // self.browser_page_size, 0) if items else 0
        self.browser_page = max(0, min(self.browser_page, max_page))
        start = self.browser_page * self.browser_page_size
        end = start + self.browser_page_size
        for idx, row in items[start:end]:
            included = "Yes" if idx not in self.excluded_rows else "No"
            values = [included] + [row.get(header, "") for header in self.headers]
            tags = ("excluded",) if idx in self.excluded_rows else ()
            self.browser_tree.insert("", "end", iid=str(idx), values=values, tags=tags)
        self.update_browser_summary()

    def change_browser_page(self, delta):
        if not self.browser_items:
            return
        max_page = max((len(self.browser_items) - 1) // self.browser_page_size, 0)
        new_page = max(0, min(max_page, self.browser_page + delta))
        if new_page != self.browser_page:
            self.browser_page = new_page
            self.refresh_product_browser()

    def sort_value(self, value):
        text = str(value or "").strip().replace("$", "").replace(",", "").replace("%", "")
        try:
            return (0, float(text))
        except ValueError:
            return (1, str(value or "").lower())

    def sort_browser(self, column):
        if self.browser_sort.get("column") == column:
            self.browser_sort["reverse"] = not self.browser_sort.get("reverse", False)
        else:
            self.browser_sort["column"] = column
            self.browser_sort["reverse"] = False
        self.browser_page = 0
        self.refresh_product_browser()

    def update_browser_summary(self):
        total = len(self.rows)
        excluded = len(self.excluded_rows)
        selected = len(self.browser_tree.selection()) if hasattr(self, "browser_tree") else 0
        visible = len(self.browser_tree.get_children()) if hasattr(self, "browser_tree") else 0
        if total:
            max_page = max((len(self.browser_items) - 1) // self.browser_page_size, 0) + 1
            start = self.browser_page * self.browser_page_size + 1
            end = min(start + visible - 1, total)
            self.browser_page_text.set(f"Page {self.browser_page + 1:,} of {max_page:,} | rows {start:,}-{end:,}")
        else:
            self.browser_page_text.set("")
        self.browser_summary.set(f"{total - excluded:,} included, {excluded:,} excluded, {selected:,} selected")

    def browser_selection_changed(self, event=None):
        self.update_browser_summary()

    def browser_select_all(self):
        self.browser_tree.selection_set(self.browser_tree.get_children())
        self.update_browser_summary()

    def selected_browser_indices(self):
        return [int(iid) for iid in self.browser_tree.selection() if str(iid).isdigit()]

    def exclude_selected(self):
        indices = self.selected_browser_indices()
        if not indices:
            messagebox.showwarning("No Selection", "Select one or more rows in Product Browser first.", parent=self)
            return
        self.excluded_rows.update(indices)
        self.refresh_product_browser()
        self.refresh_editor_list()
        self.clear_diff_after_edit(f"Excluded {len(indices):,} selected record(s)")
        self.logger.log(f"Excluded {len(indices):,} loaded product record(s) from dry-run/sync.", "warning")

    def include_selected(self):
        indices = self.selected_browser_indices()
        if not indices:
            messagebox.showwarning("No Selection", "Select one or more rows in Product Browser first.", parent=self)
            return
        for idx in indices:
            self.excluded_rows.discard(idx)
        self.refresh_product_browser()
        self.refresh_editor_list()
        self.clear_diff_after_edit(f"Included {len(indices):,} selected record(s)")
        self.logger.log(f"Included {len(indices):,} loaded product record(s) for dry-run/sync.", "success")

    def apply_bulk_value(self):
        indices = self.selected_browser_indices()
        column = self.bulk_column.get()
        if not indices:
            messagebox.showwarning("No Selection", "Select one or more rows in Product Browser first.", parent=self)
            return
        if not column:
            messagebox.showwarning("No Column", "Choose a column to update.", parent=self)
            return
        value = self.bulk_value.get()
        if not messagebox.askyesno("Bulk Update", f"Set {column} to '{value}' for {len(indices):,} selected record(s)?", parent=self):
            return
        for idx in indices:
            self.rows[idx][column] = value
        self.refresh_preview_rows()
        self.refresh_product_browser()
        self.refresh_editor_list()
        self.clear_diff_after_edit(f"Bulk updated {len(indices):,} record(s)")
        self.logger.log(f"Bulk updated {column} for {len(indices):,} record(s).", "success")

    def edit_first_selected(self):
        indices = self.selected_browser_indices()
        if not indices:
            messagebox.showwarning("No Selection", "Select a row in Product Browser first.", parent=self)
            return
        self.product_tabs.select(2)
        self.load_editor_record(indices[0])

    def build_editor_form(self):
        for child in self.editor_form.winfo_children():
            child.destroy()
        self.editor_vars = {}
        for row_num, header in enumerate(self.headers):
            ttk.Label(self.editor_form, text=header, width=26).grid(row=row_num, column=0, sticky="nw", padx=(0, 8), pady=4)
            var = tk.StringVar()
            self.editor_vars[header] = var
            entry = ttk.Entry(self.editor_form, textvariable=var, width=70)
            entry.grid(row=row_num, column=1, sticky="ew", pady=4)
        self.editor_form.columnconfigure(1, weight=1)

    def refresh_editor_list(self):
        self.editor_list.delete(*self.editor_list.get_children())
        total = len(self.rows)
        max_page = max((total - 1) // self.editor_page_size, 0) if total else 0
        self.editor_page = max(0, min(self.editor_page, max_page))
        start = self.editor_page * self.editor_page_size
        end = min(start + self.editor_page_size, total)
        for idx in range(start, end):
            row = self.rows[idx]
            title = row_value(row, self.mapping, "title") or row.get("Stock Name", "") or row.get("Full Name", "")
            sku = row_value(row, self.mapping, "sku")
            prefix = "No" if idx in self.excluded_rows else "Yes"
            self.editor_list.insert("", "end", iid=str(idx), values=(idx + 1, f"{prefix} | {title}", sku))
        if total:
            self.editor_page_text.set(f"{self.editor_page + 1:,}/{max_page + 1:,}")
        else:
            self.editor_page_text.set("")

    def change_editor_page(self, delta):
        if not self.rows:
            return
        max_page = max((len(self.rows) - 1) // self.editor_page_size, 0)
        new_page = max(0, min(max_page, self.editor_page + delta))
        if new_page != self.editor_page:
            self.editor_page = new_page
            self.refresh_editor_list()

    def editor_list_selected(self, event=None):
        if self.loading_editor_record:
            return
        selection = self.editor_list.selection()
        if selection and str(selection[0]).isdigit():
            self.load_editor_record(int(selection[0]))

    def load_editor_record(self, idx):
        if idx < 0 or idx >= len(self.rows):
            return
        self.loading_editor_record = True
        try:
            self.current_editor_index = idx
            row = self.rows[idx]
            self._editor_product_id = None
            sku = identifier_key(row_value(row, self.mapping, "sku") or row.get("PDE", ""))
            barcode = identifier_key(row_value(row, self.mapping, "barcode") or row.get("APN", ""))
            for product_row in self.local_db.all_products_for_matching():
                if (sku and identifier_key(product_row["sku"]) == sku) or (barcode and identifier_key(product_row["barcode"]) == barcode):
                    self._editor_product_id = product_row["product_id"]
                    break
            for header, var in self.editor_vars.items():
                var.set(str(row.get(header, "") or ""))
            self.editor_status.set(f"Record {idx + 1:,} of {len(self.rows):,} | {'Excluded' if idx in self.excluded_rows else 'Included'}")
            target_page = idx // self.editor_page_size
            if target_page != self.editor_page:
                self.editor_page = target_page
                self.refresh_editor_list()
            iid = str(idx)
            if iid in self.editor_list.get_children():
                if self.editor_list.selection() != (iid,):
                    self.editor_list.selection_set(iid)
                self.editor_list.see(iid)
        finally:
            self.loading_editor_record = False

    def save_editor_record(self):
        if self.current_editor_index is None:
            messagebox.showwarning("No Record", "Select a record to edit first.", parent=self)
            return
        row = self.rows[self.current_editor_index]
        for header, var in self.editor_vars.items():
            row[header] = var.get()
        self.refresh_preview_rows()
        self.refresh_product_browser()
        self.refresh_editor_list()
        self.load_editor_record(self.current_editor_index)
        self.clear_diff_after_edit("Edited one product record")
        self.logger.log(f"Saved edits for record {self.current_editor_index + 1:,}.", "success")

    def move_editor(self, delta):
        if not self.rows:
            return
        current = self.current_editor_index if self.current_editor_index is not None else 0
        self.load_editor_record(max(0, min(len(self.rows) - 1, current + delta)))

    def toggle_current_excluded(self):
        if self.current_editor_index is None:
            messagebox.showwarning("No Record", "Select a record to edit first.", parent=self)
            return
        if self.current_editor_index in self.excluded_rows:
            self.excluded_rows.remove(self.current_editor_index)
        else:
            self.excluded_rows.add(self.current_editor_index)
        self.refresh_product_browser()
        self.refresh_editor_list()
        self.load_editor_record(self.current_editor_index)
        self.clear_diff_after_edit("Changed record include/exclude state")

    def clear_diff_after_edit(self, reason):
        if not hasattr(self, "diff_tree"):
            return
        self.diff_rows = []
        self.diff_tree.delete(*self.diff_tree.get_children())
        self.diff_summary.configure(text=f"{reason}. Run Dry-Run Diff again before pushing.")

    def export_edited_csv(self):
        if not self.rows:
            messagebox.showwarning("No Products", "Load a Z Office export first.", parent=self)
            return
        path = filedialog.asksaveasfilename(
            title="Export Edited Product Records",
            defaultextension=".csv",
            initialfile=f"edited_zoffice_records_{time.strftime('%Y%m%d_%H%M%S')}.csv",
            filetypes=[("CSV files", "*.csv")],
        )
        if not path:
            return
        fields = ["Included"] + self.headers
        with open(path, "w", newline="", encoding="utf-8-sig") as handle:
            writer = csv.DictWriter(handle, fieldnames=fields)
            writer.writeheader()
            for idx, row in enumerate(self.rows):
                out = {"Included": "Yes" if idx not in self.excluded_rows else "No"}
                out.update({header: row.get(header, "") for header in self.headers})
                writer.writerow(out)
        self.logger.log(f"Exported edited product records to {path}", "success")
        messagebox.showinfo("Export Complete", f"Saved edited records to:\n{path}", parent=self)

    def selected_options(self):
        return {key: var.get() for key, var in self.sync_vars.items()}

    def validate_config(self):
        missing = []
        for key, label in [("store_url", "Shopify Store URL"), ("client_id", "Shopify Client ID"), ("client_secret", "Shopify Client Secret")]:
            if not self.config_data.get(key):
                missing.append(label)
        if missing:
            messagebox.showerror("Missing Settings", "Please enter:\n\n" + "\n".join(missing), parent=self)
            self.open_settings()
            return False
        return True

    def validate_ready(self):
        if not self.rows:
            messagebox.showwarning("No Export Loaded", "Load a Z Office export first.", parent=self)
            return False
        missing_cols = [FIELD_LABELS[field] for field in REQUIRED_FIELDS if not self.mapping.get(field)]
        if missing_cols:
            messagebox.showerror("Missing Required Columns", "Please map:\n\n" + "\n".join(missing_cols), parent=self)
            self.open_mapping()
            return False
        if not self.config_data.get("location_id"):
            messagebox.showerror("Missing Settings", "Please enter Location ID in Settings.", parent=self)
            self.open_settings()
            return False
        return self.validate_config()

    def run_background(self, target):
        if self.worker and self.worker.is_alive():
            messagebox.showwarning("Busy", "A background task is already running.", parent=self)
            return
        self.cancel_event.clear()
        self.worker = threading.Thread(target=target, daemon=True)
        self.worker.start()

    def start_diff(self):
        if not self.validate_ready():
            return
        active_count = len(self.active_row_items())
        if active_count == 0:
            messagebox.showwarning("No Included Records", "All loaded records are excluded. Include at least one record before dry-run.", parent=self)
            return
        self.diff_tree.delete(*self.diff_tree.get_children())
        self.diff_rows = []
        self.set_progress(0, active_count, "Fetching Shopify products for dry-run diff...")
        self.run_background(self.diff_worker)

    def diff_worker(self):
        try:
            client = ShopifyClient(self.config_data, self.logger, self.save_token_config, self.set_api_rate)
            products = client.fetch_all_products()
            self.logger.log(f"Fetched {len(products):,} Shopify products for comparison.", "success")
            index = self.build_index(products)
            options = self.selected_options()
            counts = {"UPDATE": 0, "CREATE": 0, "NO CHANGE": 0, "ERROR": 0, "SKIP": 0}
            all_diffs = []
            active_items = self.active_row_items()
            total = len(active_items)
            for progress_idx, (row_idx, row) in enumerate(active_items, start=1):
                if self.cancel_event.is_set():
                    break
                diffs = self.diff_row(row, index, options)
                for diff in diffs:
                    counts[diff["action"]] += 1
                    all_diffs.append(diff)
                self.after(0, self.add_diff_rows, diffs)
                self.after(0, self.set_progress, progress_idx, total, f"Dry-run diff {progress_idx:,} of {total:,}")
            self.diff_rows = all_diffs
            summary = (
                f"{counts['UPDATE']:,} to update, {counts['CREATE']:,} to create, "
                f"{counts['NO CHANGE']:,} unchanged, {counts['ERROR']:,} errors, {counts['SKIP']:,} skipped"
            )
            self.after(0, self.diff_summary.configure, {"text": summary})
            self.after(0, self.status_text.set, "Dry-run diff complete")
        except Exception as exc:
            msg = str(exc)
            self.logger.log(f"Dry-run failed: {msg}", "error")
            self.after(0, lambda msg=msg: messagebox.showerror("Dry-Run Failed", msg, parent=self))

    def build_index(self, products):
        index = {"sku": {}, "barcode": {}}
        for product in products:
            for variant in product.get("variants", []):
                record = {"product": product, "variant": variant}
                sku = identifier_key(variant.get("sku"))
                barcode = identifier_key(variant.get("barcode"))
                if sku:
                    if sku in index["sku"]:
                        self.logger.log(f"Duplicate SKU in Shopify: {sku}", "warning")
                    index["sku"][sku] = record
                if barcode:
                    if barcode in index["barcode"]:
                        self.logger.log(f"Duplicate barcode in Shopify: {barcode}", "warning")
                    index["barcode"][barcode] = record
        return index

    def match_index(self, row, index):
        sku = identifier_key(row_value(row, self.mapping, "sku"))
        barcode = identifier_key(row_value(row, self.mapping, "barcode"))
        mode = self.match_mode.get()
        if mode in ("sku", "both") and sku and sku in index["sku"]:
            return index["sku"][sku], "sku"
        if mode in ("barcode", "both") and barcode and barcode in index["barcode"]:
            return index["barcode"][barcode], "barcode"
        return None, ""

    def diff_row(self, row, index, options):
        title = row_value(row, self.mapping, "title")
        sku = row_value(row, self.mapping, "sku")
        barcode = row_value(row, self.mapping, "barcode")
        if not sku and not barcode:
            return [self.diff_record(title, sku, barcode, "-", "-", "-", "Missing SKU and barcode", "ERROR")]
        match, matched_by = self.match_index(row, index)
        if not match:
            action = "CREATE" if options.get("create_new") else "SKIP"
            text = "Create product" if action == "CREATE" else "Skipped (create disabled)"
            return [self.diff_record(title, sku, barcode, "-", "-", "Not found", text, action)]
        product = match["product"]
        variant = match["variant"]
        if len(product.get("variants", [])) > 1:
            return [self.diff_record(title or product.get("title", ""), sku, barcode, "-", "-", f"Matched by {matched_by}", "Multiple variants - manual review", "ERROR")]
        diffs = []
        checks = [
            ("title", "Product title", title, product.get("title", "")),
            ("body_html", "Body HTML", row_value(row, self.mapping, "body_html"), product.get("body_html", "")),
            ("sku", "SKU", sku, variant.get("sku", "")),
            ("barcode", "Barcode", barcode, variant.get("barcode", "")),
            ("price", "Price", money(row_value(row, self.mapping, "price")), money(variant.get("price", ""))),
        ]
        for option, label, zvalue, current in checks:
            if options.get(option) and str(zvalue or "").strip() != str(current or "").strip():
                diffs.append(self.diff_record(title or product.get("title", ""), sku, barcode, label, zvalue, current, "Update", "UPDATE"))
        if options.get("inventory"):
            z_stock = stock_int(row_value(row, self.mapping, "inventory"))
            current = variant.get("inventory_quantity", "")
            if z_stock is None:
                diffs.append(self.diff_record(title, sku, barcode, "SOH", "", current, "Invalid stock value", "ERROR"))
            elif str(z_stock) != str(current):
                diffs.append(self.diff_record(title or product.get("title", ""), sku, barcode, "SOH", z_stock, current, "Update", "UPDATE"))
        return diffs or [self.diff_record(title or product.get("title", ""), sku, barcode, "-", "-", "-", "No change", "NO CHANGE")]

    def diff_record(self, product, sku, barcode, field, zvalue, shopify, action_text, action):
        return {"product": product, "sku": sku, "barcode": barcode, "field": field, "zvalue": zvalue, "shopify": shopify, "action_text": action_text, "action": action}

    def add_diff_rows(self, rows):
        for row in rows:
            self.diff_tree.insert("", "end", values=(row["product"], row["sku"], row["field"], row["zvalue"], row["shopify"], row["action_text"]), tags=(row["action"],))

    def confirm_sync(self):
        if not self.validate_ready():
            return
        if not self.diff_rows:
            messagebox.showwarning("Dry-Run Required", "Run Dry-Run Diff and review the results before pushing.", parent=self)
            return
        risky = [row for row in self.diff_rows if row["action"] in ("UPDATE", "CREATE")]
        if not risky:
            messagebox.showinfo("Nothing to Push", "The dry-run found no updates or creates.", parent=self)
            return
        if not messagebox.askyesno("Confirm Shopify Push", f"Push {len(risky):,} CREATE/UPDATE actions to Shopify?", parent=self):
            return
        self.report_rows = []
        self.set_progress(0, len(self.active_row_items()), "Starting Shopify sync...")
        self.run_background(self.sync_worker)

    def sync_worker(self):
        client = ShopifyClient(self.config_data, self.logger, self.save_token_config, self.set_api_rate)
        start = time.time()
        summary = {"updated": 0, "created": 0, "skipped": 0, "errors": 0}
        options = self.selected_options()
        try:
            active_items = self.active_row_items()
            total = len(active_items)
            for progress_idx, (row_idx, row) in enumerate(active_items, start=1):
                if self.cancel_event.is_set():
                    self.logger.log("Sync cancelled by user after current item.", "warning")
                    break
                result = self.sync_row(client, row, options)
                summary[result["bucket"]] += 1
                self.report_rows.append(result["report"])
                self.after(0, self.set_progress, progress_idx, total, f"Sync {progress_idx:,} of {total:,}")
            summary["duration"] = self.format_duration(time.time() - start)
            summary["api_calls"] = client.api_calls
            log_path = self.logger.save()
            if log_path:
                self.logger.log(f"Saved log file: {log_path}", "success")
            self.after(0, self.status_text.set, "Sync complete")
            self.after(0, SummaryDialog, self, summary, self.report_rows)
        except Exception as exc:
            msg = str(exc)
            self.logger.log(f"Sync failed: {msg}", "error")
            self.after(0, lambda msg=msg: messagebox.showerror("Sync Failed", msg, parent=self))

    def sync_row(self, client, row, options):
        title = row_value(row, self.mapping, "title")
        sku = row_value(row, self.mapping, "sku")
        barcode = row_value(row, self.mapping, "barcode")
        report = {"timestamp": time.strftime("%Y-%m-%d %H:%M:%S"), "product": title, "sku": sku, "barcode": barcode, "action": "", "status": "", "message": ""}
        try:
            variant = self.find_variant(client, sku, barcode)
            if not variant:
                if options.get("create_new"):
                    product = self.create_product(client, row, options)
                    variant = (product.get("variants") or [{}])[0]
                    stock = stock_int(row_value(row, self.mapping, "inventory"))
                    if options.get("inventory") and stock is not None and variant.get("inventory_item_id"):
                        client.set_inventory(self.config_data["location_id"], variant["inventory_item_id"], stock)
                    self.logger.log(f"Created product {title} (SKU: {sku})", "success")
                    report.update({"action": "CREATE", "status": "created", "message": "Created product"})
                    return {"bucket": "created", "report": report}
                self.logger.log(f"SKU {sku or '-'} / barcode {barcode or '-'} not found - skipped", "warning")
                report.update({"action": "SKIP", "status": "skipped", "message": "Not found in Shopify"})
                return {"bucket": "skipped", "report": report}

            product = client.get_product(variant.get("product_id")) if variant.get("product_id") else {}
            if product and len(product.get("variants", [])) > 1:
                self.logger.log(
                    f"Product '{product.get('title','')}' has {len(product.get('variants', []))} variants — pushing all variants.",
                    "info",
                )

            changed = False
            payload = {}
            if options.get("sku") and sku and sku != str(variant.get("sku") or ""):
                payload["sku"] = sku
            if options.get("barcode") and barcode and barcode != str(variant.get("barcode") or ""):
                payload["barcode"] = barcode
            if options.get("price"):
                price = money(row_value(row, self.mapping, "price"))
                if price and price != money(variant.get("price", "")):
                    payload["price"] = price
            if payload:
                client.update_variant(variant["id"], payload)
                changed = True
                self.logger.log(f"Updated variant for {title} (SKU: {sku})", "success")

            product_payload = {}
            if product and options.get("title") and title and title != str(product.get("title") or ""):
                product_payload["title"] = title
            body = row_value(row, self.mapping, "body_html")
            if product and options.get("body_html") and body and body != str(product.get("body_html") or ""):
                product_payload["body_html"] = body
            if product_payload:
                client.update_product(product["id"], product_payload)
                changed = True
                self.logger.log(f"Updated product fields for {title} (SKU: {sku})", "success")

            if options.get("inventory"):
                stock = stock_int(row_value(row, self.mapping, "inventory"))
                if stock is None:
                    raise ValueError("Invalid inventory stock value")
                client.set_inventory(self.config_data["location_id"], variant["inventory_item_id"], stock)
                changed = True
                self.logger.log(f"Updated SOH for {title} (SKU: {sku}) -> {stock} units", "success")

            if changed:
                report.update({"action": "UPDATE", "status": "updated", "message": "Updated selected fields"})
                return {"bucket": "updated", "report": report}
            report.update({"action": "NO CHANGE", "status": "skipped", "message": "No selected field changed"})
            return {"bucket": "skipped", "report": report}
        except Exception as exc:
            self.logger.log(f"API error for SKU {sku or '-'} - {exc}", "error")
            report.update({"action": "ERROR", "status": "error", "message": str(exc)})
            return {"bucket": "errors", "report": report}

    def find_variant(self, client, sku, barcode):
        mode = self.match_mode.get()
        if mode in ("sku", "both") and sku:
            found = client.search_variant("sku", sku)
            if found:
                return found
        if mode in ("barcode", "both") and barcode:
            found = client.search_variant("barcode", barcode)
            if found:
                return found
        return None

    def create_product(self, client, row, options):
        payload = {
            "title": row_value(row, self.mapping, "title") or "Untitled Z Office Product",
            "body_html": row_value(row, self.mapping, "body_html"),
            "vendor": row_value(row, self.mapping, "vendor"),
            "status": "active" if options.get("active") else "draft",
            "variants": [{
                "sku": row_value(row, self.mapping, "sku"),
                "barcode": row_value(row, self.mapping, "barcode"),
                "price": money(row_value(row, self.mapping, "price")) or "0.00",
            }],
        }
        return client.create_product(payload)

    def set_api_rate(self, text):
        self.after(0, self.api_rate.set, text)

    def set_progress(self, value, maximum, status=None):
        self.progress.stop()
        self.progress.configure(mode="determinate")
        self.progress.configure(maximum=max(maximum, 1), value=value)
        self.progress_text.set(f"{value:,} of {maximum:,}")
        if status:
            self.status_text.set(status)

    def start_busy(self, status):
        self.progress.configure(mode="indeterminate")
        self.progress.start(12)
        self.progress_text.set("Working")
        self.status_text.set(status)

    def stop_busy(self, status=None):
        self.progress.stop()
        self.progress.configure(mode="determinate", value=0)
        self.progress_text.set("0 of 0")
        if status:
            self.status_text.set(status)

    def cancel_sync(self):
        self.cancel_event.set()
        self.status_text.set("Cancelling after current item...")
        self.logger.log("Cancel requested.", "warning")

    def format_duration(self, seconds):
        seconds = int(seconds)
        minutes, seconds = divmod(seconds, 60)
        return f"{minutes}m {seconds}s" if minutes else f"{seconds}s"

    def close(self):
        if self.worker and self.worker.is_alive():
            if not messagebox.askyesno("Task Running", "A background task is running. Cancel and close?", parent=self):
                return
            self.cancel_event.set()
        self.destroy()


def main():
    logging.basicConfig(filename=SCRIPT_DIR / "zoffice_shopify_sync_debug.log", level=logging.INFO, format="%(message)s")
    app = SyncApp()
    app.mainloop()


if __name__ == "__main__":
    main()

    def _load_file_rows(self, path):
        return self.read_export(path)

    def _run_column_mapping_dialog(self, headers):
        mapping = self.auto_map(headers)
        dialog = MappingDialog(self, headers, mapping)
        self.wait_window(dialog)
        return dialog.result

    def _current_editor_product_id(self):
        return getattr(self, "_editor_product_id", None)

    def _make_shopify_client(self):
        try:
            if not self.validate_config():
                return None
            return ShopifyClient(self.config_data, self.logger, self.save_token_config, self.set_api_rate)
        except Exception as exc:
            self.logger.log(f"Shopify client error: {exc}", "error")
            messagebox.showerror("Shopify Error", str(exc), parent=self)
            return None

    def refresh_publish_readiness(self):
        if not self.shopify_selected_id:
            self.publish_readiness_var.set("Load a Shopify product to inspect eBay publish readiness")
            if self.publish_readiness_text:
                self.publish_readiness_text.configure(state="normal")
                self.publish_readiness_text.delete("1.0", "end")
                self.publish_readiness_text.configure(state="disabled")
            return
        product, variants = self.local_db.get_product(self.shopify_selected_id)
        if not product:
            return
        metafields = self.local_db.get_metafields(self.shopify_selected_id)
        readiness = build_publish_readiness(self.local_db, self.config_data, product, variants, metafields)
        headline = "Ready to publish" if not readiness["issues"] else f"Blocked: {len(readiness['issues'])} issue(s)"
        self.publish_readiness_var.set(headline)
        lines = [
            f"Title: {readiness['title']}",
            f"SKU: {readiness['sku'] or '—'}",
            f"Price: {readiness['price'] or '—'}",
            f"Qty: {readiness['quantity']}",
            f"Source category: {readiness['source_category'] or '—'}",
            f"Shopify type: {readiness['shopify_type'] or '—'}",
            f"eBay category: {(readiness['ebay_category_id'] or '—')} {('— ' + readiness['ebay_category_name']) if readiness['ebay_category_name'] else ''}",
            "",
        ]
        if readiness["issues"]:
            lines.append("Blocking issues:")
            lines.extend([f"- {item}" for item in readiness["issues"]])
            lines.append("")
        if readiness["warnings"]:
            lines.append("Warnings:")
            lines.extend([f"- {item}" for item in readiness["warnings"]])
            lines.append("")
        if readiness["specifics"]:
            lines.append("Item specifics:")
            lines.extend([f"- {k}: {v}" for k, v in readiness["specifics"].items()])
        elif not readiness["issues"]:
            lines.append("No item specifics saved yet.")
        if self.publish_readiness_text:
            self.publish_readiness_text.configure(state="normal")
            self.publish_readiness_text.delete("1.0", "end")
            self.publish_readiness_text.insert("1.0", "\n".join(lines).strip())
            self.publish_readiness_text.configure(state="disabled")

    def refresh_batch_readiness(self):
        if not self.batch_readiness_tree:
            return
        self.batch_readiness_tree.delete(*self.batch_readiness_tree.get_children())
        self._batch_readiness_rows = []
        rows, _ = self.local_db.product_rows(limit=100000, offset=0, search="")
        ready = blocked = duplicate = 0
        for row in rows:
            product, variants = self.local_db.get_product(row["id"])
            if not product:
                continue
            metafields = self.local_db.get_metafields(row["id"])
            readiness = build_publish_readiness(self.local_db, self.config_data, product, variants, metafields)
            if readiness.get("existing_listing"):
                state = "DUPLICATE"
                reason = f"Cached eBay listing exists for SKU {readiness['sku'] or '—'}"
                duplicate += 1
                tag = "duplicate"
            elif readiness["issues"]:
                state = "BLOCKED"
                reason = "; ".join(readiness["issues"])
                blocked += 1
                tag = "blocked"
            else:
                state = "READY"
                reason = "; ".join(readiness["warnings"]) if readiness["warnings"] else "Ready to publish"
                ready += 1
                tag = "ready"
            payload = {
                "product_id": row["id"],
                "state": state,
                "sku": readiness["sku"],
                "title": readiness["title"],
                "reason": reason,
                "readiness": readiness,
            }
            self._batch_readiness_rows.append(payload)
            self.batch_readiness_tree.insert("", "end", iid=str(row["id"]), values=(state, readiness["sku"], readiness["title"], reason), tags=(tag,))
        total = ready + blocked + duplicate
        self.batch_readiness_summary_var.set(f"{total} products scanned | Ready: {ready} | Blocked: {blocked} | Duplicate: {duplicate}")

    def batch_readiness_selected(self, event=None):
        if not self.batch_readiness_tree:
            return
        selection = self.batch_readiness_tree.selection()
        if not selection or not str(selection[0]).isdigit():
            return
        product_id = int(selection[0])
        try:
            shopify_tab_index = self.product_tabs.index(self.shopify_tab)
            self.product_tabs.select(shopify_tab_index)
        except Exception:
            pass
        self.refresh_shopify_library(reset_page=True)
        if hasattr(self, "shopify_tree") and self.shopify_tree.exists(str(product_id)):
            self.shopify_tree.selection_set(str(product_id))
            self.shopify_tree.focus(str(product_id))
            self.shopify_tree.see(str(product_id))
        self.load_shopify_product(product_id)

    def edit_ebay_specifics(self):
        if not self.shopify_selected_id:
            messagebox.showwarning("No Shopify Product", "Select a Shopify product first.", parent=self)
            return
        product, _ = self.local_db.get_product(self.shopify_selected_id)
        if not product:
            return
        win = tk.Toplevel(self)
        win.title(f"eBay Specifics — {product['title']}")
        win.geometry("700x520")
        win.grab_set()
        ttk.Label(win, text="Edit item specifics as Name / Value pairs. One per line, using ':' between name and value.").pack(anchor="w", padx=8, pady=(8, 4))
        txt = tk.Text(win, wrap="word", bg=COLORS["bg"], fg=COLORS["text"], insertbackground=COLORS["text"])
        txt.pack(fill="both", expand=True, padx=8, pady=(0, 8))
        existing = self.local_db.get_item_specifics(self.shopify_selected_id)
        if existing:
            txt.insert("1.0", "\n".join(f"{row['name']}: {row['value']}" for row in existing if row['value']))
        else:
            txt.insert("1.0", "Brand: \nType: \nActive Ingredient: \nDosage Form: \nPack Size: \n")
        btns = ttk.Frame(win)
        btns.pack(fill="x", padx=8, pady=(0, 8))
        def save():
            specifics = {}
            for line in txt.get("1.0", "end").splitlines():
                if ":" not in line:
                    continue
                name, value = line.split(":", 1)
                name = name.strip()
                value = value.strip()
                if name and value:
                    specifics[name] = value
            self.local_db.set_item_specifics(self.shopify_selected_id, specifics)
            self.refresh_publish_readiness()
            self.refresh_batch_readiness()
            self.logger.log(f"Saved {len(specifics)} eBay item specifics for product {self.shopify_selected_id}", "success")
            win.destroy()
        ttk.Button(btns, text="Save", command=save).pack(side="right", padx=3)
        ttk.Button(btns, text="Cancel", command=win.destroy).pack(side="right", padx=3)

    def publish_selected_shopify_to_ebay(self):
        if not self.shopify_selected_id:
            messagebox.showwarning("No Shopify Product", "Select a Shopify product first.", parent=self)
            return
        product, variants = self.local_db.get_product(self.shopify_selected_id)
        if not product:
            return
        metafields = self.local_db.get_metafields(self.shopify_selected_id)
        readiness = build_publish_readiness(self.local_db, self.config_data, product, variants, metafields)
        if readiness["issues"]:
            messagebox.showwarning("Publish Blocked", "Fix the publish-readiness issues first. See the eBay tab for details.", parent=self)
            self.refresh_publish_readiness()
            return
        if readiness.get("existing_listing"):
            row = readiness["existing_listing"]
            messagebox.showwarning("Duplicate SKU", f"Cached eBay listing already exists for SKU {readiness['sku']}\n\nListing: {row['listing_id']}\nStatus: {row['status'] or 'unknown'}", parent=self)
            self.refresh_publish_readiness()
            return
        if not messagebox.askyesno("Publish to eBay", f"Create/publish eBay offer for {readiness['title']} ({readiness['sku']})?", parent=self):
            return
        self.run_background(lambda: self.publish_selected_shopify_to_ebay_worker(self.shopify_selected_id, show_dialog=True))

    def publish_selected_shopify_to_ebay_worker(self, product_id, show_dialog=False):
        try:
            product, variants = self.local_db.get_product(product_id)
            if not product:
                raise RuntimeError("Product no longer found in local DB.")
            metafields = self.local_db.get_metafields(product_id)
            readiness = build_publish_readiness(self.local_db, self.config_data, product, variants, metafields)
            if readiness["issues"]:
                raise RuntimeError("Publish blocked: " + "; ".join(readiness["issues"]))
            if readiness.get("existing_listing"):
                row = readiness["existing_listing"]
                raise RuntimeError(f"Duplicate SKU blocked: cached eBay listing {row['listing_id']} already exists for {readiness['sku']}")
            ebay = EbayClient(self.config_data, self.logger, self.save_ebay_token_config)
            pic_urls = []
            for row in self.local_db.get_images(product_id):
                if row["uploaded_to_ebay"] and row["ebay_pic_url"]:
                    pic_urls.append(row["ebay_pic_url"])
            ebay.create_inventory_item(
                readiness["sku"],
                readiness["title"],
                readiness["description"],
                pic_urls=pic_urls,
                item_specifics=readiness["specifics"],
            )
            offer_id = ebay.create_offer(
                readiness["sku"],
                readiness["ebay_category_id"],
                readiness["price"],
                readiness["quantity"],
                fulfillment_policy_id=self.config_data.get("ebay_fulfillment_policy_id", ""),
                payment_policy_id=self.config_data.get("ebay_payment_policy_id", ""),
                return_policy_id=self.config_data.get("ebay_return_policy_id", ""),
                listing_description=readiness["description"],
            )
            listing_id = ebay.publish_offer(offer_id)
            self.logger.log(f"Published eBay listing {listing_id or offer_id} for SKU {readiness['sku']}", "success")
            self.after(0, self.refresh_publish_readiness)
            self.after(0, self.refresh_batch_readiness)
            self.after(0, self.pull_ebay_listings)
            if show_dialog:
                self.after(0, lambda: messagebox.showinfo("eBay Publish", f"Published to eBay successfully. Listing ID: {listing_id or 'pending'}", parent=self))
            return {"ok": True, "listing_id": listing_id or offer_id, "sku": readiness["sku"]}
        except Exception as exc:
            msg = str(exc)
            self.logger.log(f"eBay publish failed: {msg}", "error")
            self.after(0, self.refresh_publish_readiness)
            self.after(0, self.refresh_batch_readiness)
            if show_dialog:
                self.after(0, lambda msg=msg: messagebox.showerror("eBay Publish Failed", msg, parent=self))
            return {"ok": False, "error": msg}

    def batch_publish_ready_products(self):
        self.refresh_batch_readiness()
        ready_rows = [row for row in self._batch_readiness_rows if row["state"] == "READY"]
        blocked = sum(1 for row in self._batch_readiness_rows if row["state"] == "BLOCKED")
        duplicates = sum(1 for row in self._batch_readiness_rows if row["state"] == "DUPLICATE")
        ready_ids = [row["product_id"] for row in ready_rows]
        if not ready_ids:
            messagebox.showinfo("Batch Publish", f"No ready products found. Blocked: {blocked}. Duplicates skipped: {duplicates}.", parent=self)
            return
        if not messagebox.askyesno("Batch Publish", f"Publish {len(ready_ids)} ready product(s) to eBay?\n\nBlocked: {blocked}\nDuplicates skipped: {duplicates}", parent=self):
            return
        self.run_background(lambda: self.batch_publish_ready_products_worker(ready_ids))

    def batch_publish_ready_products_worker(self, product_ids):
        successes = []
        failures = []
        for product_id in product_ids:
            result = self.publish_selected_shopify_to_ebay_worker(product_id, show_dialog=False)
            if result.get("ok"):
                successes.append(result)
            else:
                failures.append({"product_id": product_id, "error": result.get("error", "Unknown error")})
        summary = f"Published {len(successes)} product(s). Failed: {len(failures)}."
        if failures:
            self.logger.log(summary + " " + "; ".join(f"{f['product_id']}: {f['error']}" for f in failures[:10]), "warning")
        else:
            self.logger.log(summary, "success")
        self.after(0, self.refresh_batch_readiness)
        self.after(0, lambda: messagebox.showinfo("Batch Publish Complete", summary, parent=self))

    def _make_ebay_client(self):
        try:
            return EbayClient(self.config_data, self.logger, self.save_token_config, self.set_api_rate)
        except Exception as exc:
            self.logger.log(f"eBay client error: {exc}", "error")
            messagebox.showerror("eBay Error", str(exc), parent=self)
            return None

    def build_images_tab(self, parent):
        toolbar = ttk.Frame(parent)
        toolbar.pack(fill="x", padx=8, pady=8)
        ttk.Button(toolbar, text="Select Image Folder...", command=self.images_scan_folder).pack(side="left", padx=3)
        ttk.Button(toolbar, text="Refresh", command=self.images_refresh).pack(side="left", padx=3)
        ttk.Label(toolbar, text="Filter product:").pack(side="left", padx=(16, 4))
        filter_e = ttk.Entry(toolbar, textvariable=self.images_filter_var, width=28)
        filter_e.pack(side="left")
        filter_e.bind("<Return>", lambda e: self.images_refresh())
        ttk.Button(toolbar, text="Upload Selected to Shopify", command=self.images_upload_shopify_selected).pack(side="right", padx=3)
        ttk.Button(toolbar, text="Upload Selected to eBay", command=self.images_upload_ebay_selected).pack(side="right", padx=3)
        ttk.Button(toolbar, text="Add Image to Product...", command=self.images_add_manual).pack(side="left", padx=3)
        cols = ("product", "file", "alt", "shopify", "ebay", "source")
        self.images_tree = ttk.Treeview(parent, columns=cols, show="headings", height=18)
        widths = {"product": 200, "file": 220, "alt": 140, "shopify": 90, "ebay": 90, "source": 80}
        labels = {"product": "Product", "file": "File / URL", "alt": "Alt Text", "shopify": "Shopify", "ebay": "eBay", "source": "Source"}
        for col in cols:
            self.images_tree.heading(col, text=labels[col])
            self.images_tree.column(col, width=widths[col], anchor="w")
        sb = ttk.Scrollbar(parent, command=self.images_tree.yview)
        self.images_tree.configure(yscrollcommand=sb.set)
        self.images_tree.pack(side="left", fill="both", expand=True, padx=(8, 0), pady=(0, 8))
        sb.pack(side="right", fill="y", pady=(0, 8), padx=(0, 8))
        self.images_tree.bind("<Delete>", lambda e: self.images_delete_selected())

    def images_scan_folder(self):
        folder = filedialog.askdirectory(title="Select image folder", initialdir=self._image_folder or None)
        if not folder:
            return
        self._image_folder = folder
        self.config_data["image_folder"] = folder
        self.save_config()
        exts = {".jpg", ".jpeg", ".png", ".gif", ".webp"}
        all_products = self.local_db.all_products_for_matching()
        barcode_map = {identifier_key(p["barcode"]): p["product_id"] for p in all_products if p["barcode"]}
        sku_map = {identifier_key(p["sku"]): p["product_id"] for p in all_products if p["sku"]}
        added = 0
        for img_path in pathlib.Path(folder).iterdir():
            if img_path.suffix.lower() not in exts:
                continue
            stem_key = identifier_key(img_path.stem)
            pid = barcode_map.get(stem_key) or sku_map.get(stem_key)
            if pid:
                self.local_db.add_image(pid, file_path=str(img_path), alt_text=img_path.stem, source="folder_scan")
                added += 1
        messagebox.showinfo("Image Scan", f"Matched {added} image(s) to products.", parent=self)
        self.images_refresh()

    def images_refresh(self):
        if not hasattr(self, "images_tree"):
            return
        search = self.images_filter_var.get().strip().lower()
        self.images_tree.delete(*self.images_tree.get_children())
        self._images_rows = []
        with self.local_db.connect() as conn:
            rows = conn.execute(
                "SELECT i.*, p.title AS prod_title FROM product_images i JOIN products p ON p.id = i.product_id ORDER BY p.title COLLATE NOCASE, i.sort_order"
            ).fetchall()
        for row in rows:
            title = row["prod_title"] or ""
            if search and search not in title.lower():
                continue
            disp = row["file_path"] or row["remote_url"] or ""
            shopify_ok = "✓" if row["uploaded_to_shopify"] else "–"
            ebay_ok = "✓" if row["uploaded_to_ebay"] else "–"
            self.images_tree.insert("", "end", iid=str(row["id"]), values=(title, disp, row["alt_text"] or "", shopify_ok, ebay_ok, row["source"] or ""))
            self._images_rows.append(row)

    def images_add_manual(self):
        product_id = self._prompt_product_id_for_image()
        if not product_id:
            return
        mode = messagebox.askquestion("Image Source", "Add from FILE?\n(No = enter URL)", parent=self)
        if mode == "yes":
            path = filedialog.askopenfilename(filetypes=[("Images", "*.jpg *.jpeg *.png *.gif *.webp")])
            if path:
                self.local_db.add_image(product_id, file_path=path, source="manual")
        else:
            url = simpledialog.askstring("Image URL", "Paste image URL:", parent=self)
            if url:
                self.local_db.add_image(product_id, remote_url=url, source="manual")
        self.images_refresh()

    def _prompt_product_id_for_image(self):
        val = simpledialog.askstring("Assign to Product", "Enter product SKU or part of title to find product:", parent=self)
        if not val:
            return None
        rows, _ = self.local_db.product_rows(limit=10, offset=0, search=val)
        if not rows:
            messagebox.showwarning("Not found", f"No product matching '{val}'", parent=self)
            return None
        if len(rows) == 1:
            return rows[0]["id"]
        choices = "\n".join(f"{i + 1}. {r['title']}" for i, r in enumerate(rows[:8]))
        idx = simpledialog.askinteger("Select", f"Multiple matches:\n{choices}\nEnter number:", parent=self)
        if idx and 1 <= idx <= len(rows[:8]):
            return rows[idx - 1]["id"]
        return None

    def images_delete_selected(self):
        sel = self.images_tree.selection()
        if not sel or not messagebox.askyesno("Delete", f"Remove {len(sel)} image record(s)?", parent=self):
            return
        for iid in sel:
            self.local_db.delete_image(int(iid))
        self.images_refresh()

    def images_upload_shopify_selected(self):
        sel = self.images_tree.selection()
        if not sel:
            messagebox.showinfo("Select", "Select image rows to upload.", parent=self)
            return
        shopify = self._make_shopify_client()
        if not shopify:
            return
        def worker():
            uploaded = 0
            errors = 0
            for iid in sel:
                with self.local_db.connect() as conn:
                    row = conn.execute("SELECT * FROM product_images WHERE id=?", (int(iid),)).fetchone()
                if not row:
                    continue
                try:
                    sid = shopify.upload_product_image(row["product_id"], file_path=row["file_path"] or None, url=row["remote_url"] or None, alt=row["alt_text"] or "")
                    self.local_db.mark_image_shopify_uploaded(int(iid), sid)
                    uploaded += 1
                except Exception as exc:
                    self.logger.log(f"Image upload failed for id={iid}: {exc}", "error")
                    errors += 1
            self.after(0, self.images_refresh)
            self.after(0, lambda: messagebox.showinfo("Upload", f"Uploaded {uploaded} image(s). {errors} error(s).", parent=self))
        threading.Thread(target=worker, daemon=True).start()

    def images_upload_ebay_selected(self):
        sel = self.images_tree.selection()
        if not sel:
            messagebox.showinfo("Select", "Select image rows to upload.", parent=self)
            return
        ebay = self._make_ebay_client()
        if not ebay:
            return
        def worker():
            uploaded = 0
            errors = 0
            for iid in sel:
                with self.local_db.connect() as conn:
                    row = conn.execute("SELECT * FROM product_images WHERE id=?", (int(iid),)).fetchone()
                if not row or not row["file_path"]:
                    self.logger.log(f"eBay image upload requires a local file (id={iid})", "warning")
                    continue
                try:
                    pic_url = ebay.upload_picture(row["file_path"])
                    self.local_db.mark_image_ebay_uploaded(int(iid), pic_url)
                    uploaded += 1
                except Exception as exc:
                    self.logger.log(f"eBay image upload failed for id={iid}: {exc}", "error")
                    errors += 1
            self.after(0, self.images_refresh)
            self.after(0, lambda: messagebox.showinfo("Upload", f"Uploaded {uploaded} image(s) to eBay. {errors} error(s).", parent=self))
        threading.Thread(target=worker, daemon=True).start()

    def build_source_catalog_tab(self, parent):
        toolbar = ttk.Frame(parent)
        toolbar.pack(fill="x", padx=8, pady=8)
        ttk.Button(toolbar, text="Import CSV/XLSX...", command=self.catalog_import_file).pack(side="left", padx=3)
        ttk.Button(toolbar, text="Auto-Match All Unmatched", command=self.catalog_auto_match).pack(side="left", padx=3)
        ttk.Button(toolbar, text="Accept Selected Match", command=self.catalog_accept_selected).pack(side="left", padx=3)
        ttk.Button(toolbar, text="Reject Selected", command=self.catalog_reject_selected).pack(side="left", padx=3)
        ttk.Button(toolbar, text="Apply to Product", command=self.catalog_apply_to_product).pack(side="left", padx=3)
        ttk.Label(toolbar, text="Filter:").pack(side="left", padx=(16, 4))
        cb = ttk.Combobox(toolbar, textvariable=self.catalog_status_var, width=12, values=["ALL", "UNMATCHED", "REVIEW", "ACCEPTED", "REJECTED"], state="readonly")
        cb.pack(side="left")
        ttk.Button(toolbar, text="Refresh", command=self.catalog_refresh).pack(side="left", padx=3)
        ttk.Label(toolbar, textvariable=self.catalog_summary_var).pack(side="right", padx=8)
        cols = ("source", "title", "barcode", "sku", "price", "soh", "vendor", "match", "score", "status")
        self.catalog_tree = ttk.Treeview(parent, columns=cols, show="headings", height=18)
        widths = {"source": 80, "title": 240, "barcode": 110, "sku": 90, "price": 70, "soh": 55, "vendor": 100, "match": 200, "score": 55, "status": 80}
        labels = {"source": "Source", "title": "Source Title", "barcode": "Barcode", "sku": "SKU", "price": "Price", "soh": "SOH", "vendor": "Vendor", "match": "Matched Product", "score": "Score", "status": "Status"}
        for col in cols:
            self.catalog_tree.heading(col, text=labels[col])
            self.catalog_tree.column(col, width=widths[col], anchor="w")
        sb = ttk.Scrollbar(parent, command=self.catalog_tree.yview)
        self.catalog_tree.configure(yscrollcommand=sb.set)
        self.catalog_tree.pack(side="left", fill="both", expand=True, padx=(8, 0), pady=(0, 8))
        sb.pack(side="right", fill="y", pady=(0, 8), padx=(0, 8))
        self.catalog_tree.tag_configure("accepted", foreground=COLORS["success"])
        self.catalog_tree.tag_configure("rejected", foreground=COLORS["error"])
        self.catalog_tree.tag_configure("review", foreground=COLORS["warning"])

    def catalog_import_file(self):
        path = filedialog.askopenfilename(filetypes=[("CSV / Excel", "*.csv *.xlsx *.xls"), ("All files", "*.*")])
        if not path:
            return
        source_name = simpledialog.askstring("Source Name", "Enter a label for this data source\n(e.g. Z Office, Sigma, API Healthcare):", initialvalue="Z Office", parent=self)
        if not source_name:
            return
        rows, headers = self._load_file_rows(path)
        if not rows:
            messagebox.showwarning("Import", "No rows found in file.", parent=self)
            return
        mapping = self._run_column_mapping_dialog(headers)
        if mapping is None:
            return
        records = []
        category_header = ""
        if headers:
            preferred = ["department", "dept", "category", "product category", "product type", "z office dept", "zoffice dept"]
            normalized_headers = {header: normalize_header(header) for header in headers}
            for wanted in preferred:
                for header, norm in normalized_headers.items():
                    if norm == wanted:
                        category_header = header
                        break
                if category_header:
                    break
        for row in rows:
            records.append({
                "title": row_value(row, mapping, "title"),
                "barcode": row_value(row, mapping, "barcode"),
                "sku": row_value(row, mapping, "sku"),
                "price": row_value(row, mapping, "price"),
                "cost": row.get(mapping.get("cost", ""), "") if mapping.get("cost") else "",
                "soh": row_value(row, mapping, "inventory"),
                "vendor": row_value(row, mapping, "vendor"),
                "description": row_value(row, mapping, "body_html"),
                "category": str(row.get(category_header, "") or "").strip() if category_header else "",
            })
        batch_label = f"{pathlib.Path(path).name}_{time.strftime('%Y%m%d_%H%M%S')}"
        self.local_db.import_source_catalog(records, source_name, batch_label)
        messagebox.showinfo("Import", f"Imported {len(records)} record(s) from {source_name}.", parent=self)
        self.catalog_refresh()

    def catalog_auto_match(self):
        all_products = self.local_db.all_products_for_matching()
        barcode_map = {identifier_key(p["barcode"]): p for p in all_products if p["barcode"]}
        sku_map = {identifier_key(p["sku"]): p for p in all_products if p["sku"]}
        with self.local_db.connect() as conn:
            unmatched = conn.execute("SELECT * FROM source_catalog WHERE match_status IN ('UNMATCHED')").fetchall()
        updated = 0
        for rec in unmatched:
            pid, score, status = None, 0, "REVIEW"
            if rec["barcode"] and rec["barcode"] in barcode_map:
                pid = barcode_map[rec["barcode"]]["product_id"]
                score = 100
            elif rec["sku"] and rec["sku"] in sku_map:
                pid = sku_map[rec["sku"]]["product_id"]
                score = 97
            else:
                best = max(all_products, key=lambda p: duplicate_ratio(rec["title"], p["title"]), default=None)
                if best:
                    s = duplicate_ratio(rec["title"], best["title"])
                    if s >= 80:
                        pid = best["product_id"]
                        score = s
            if pid:
                self.local_db.set_source_match(rec["id"], pid, score, status)
                updated += 1
        messagebox.showinfo("Auto-Match", f"Matched {updated} record(s). Review them in the table.", parent=self)
        self.catalog_refresh()

    def catalog_accept_selected(self):
        for iid in self.catalog_tree.selection():
            row = self._catalog_row_by_iid(iid)
            if row and row["matched_product_id"]:
                self.local_db.set_source_match(row["id"], row["matched_product_id"], row["match_score"], "ACCEPTED")
        self.catalog_refresh()

    def catalog_reject_selected(self):
        for iid in self.catalog_tree.selection():
            row = self._catalog_row_by_iid(iid)
            if row:
                self.local_db.set_source_match(row["id"], row["matched_product_id"], row["match_score"], "REJECTED")
        self.catalog_refresh()

    def catalog_apply_to_product(self):
        sel = self.catalog_tree.selection()
        if not sel:
            return
        applied = 0
        mapped_count = 0
        for iid in sel:
            row = self._catalog_row_by_iid(iid)
            if not row or row["match_status"] != "ACCEPTED" or not row["matched_product_id"]:
                continue
            product, variants = self.local_db.get_product(row["matched_product_id"])
            if not product:
                continue
            source_context = apply_source_catalog_context(self.local_db, product, row)
            fields = {
                "title": product["title"],
                "handle": product["handle"],
                "vendor": row["vendor"] or product["vendor"],
                "product_type": source_context["shopify_type"],
                "tags": product["tags"],
                "status": product["status"],
            }
            body = row["description"] if row["description"] else (product["body_html"] or "")
            self.local_db.save_product_edits(row["matched_product_id"], fields, body)
            if source_context["ebay_category_id"] or source_context["source_category"]:
                mapped_count += 1
                self.local_db.upsert_metafield(row["matched_product_id"], "source_catalog", "category", source_context["source_category"] or "")
                if source_context["ebay_category_id"]:
                    self.local_db.upsert_metafield(row["matched_product_id"], "ebay", "category_id", source_context["ebay_category_id"])
                if source_context["ebay_category_name"]:
                    self.local_db.upsert_metafield(row["matched_product_id"], "ebay", "category_name", source_context["ebay_category_name"])
            if variants:
                v = variants[0]
                vfields = {
                    "title": v["title"], "sku": v["sku"], "barcode": v["barcode"],
                    "price": row["price"] or v["price"],
                    "compare_at_price": v["compare_at_price"],
                    "inventory_policy": v["inventory_policy"],
                    "fulfillment_service": v["fulfillment_service"],
                    "taxable": bool(v["taxable"]),
                    "inventory_quantity": stock_int(row["soh"]) if row["soh"] not in (None, "") else v["inventory_quantity"],
                    "cost": row["cost"] or v["cost"],
                }
                self.local_db.save_variant_edits(v["id"], vfields)
            applied += 1
        suffix = f" {mapped_count} had category-map metadata applied." if mapped_count else ""
        messagebox.showinfo("Applied", f"Applied data from {applied} source record(s) to matched products.{suffix}", parent=self)
        self.catalog_refresh()
        self.refresh_shopify_library()

    def catalog_refresh(self):
        if not hasattr(self, "catalog_tree"):
            return
        self.catalog_tree.delete(*self.catalog_tree.get_children())
        self._catalog_rows = []
        status_filter = self.catalog_status_var.get()
        sf = "" if status_filter == "ALL" else status_filter
        rows, count = self.local_db.source_catalog_rows(status_filter=sf, limit=500, offset=0)
        all_products = {p["product_id"]: p["title"] for p in self.local_db.all_products_for_matching()}
        for row in rows:
            matched = all_products.get(row["matched_product_id"], "") if row["matched_product_id"] else ""
            tag = {"ACCEPTED": "accepted", "REJECTED": "rejected", "REVIEW": "review"}.get(row["match_status"], "")
            self.catalog_tree.insert("", "end", iid=str(row["id"]), tags=(tag,), values=(row["source_name"], row["title"], row["barcode"], row["sku"], row["price"], row["soh"], row["vendor"], matched, row["match_score"], row["match_status"]))
            self._catalog_rows.append(row)
        self.catalog_summary_var.set(f"{count:,} record(s) | {status_filter}")

    def _catalog_row_by_iid(self, iid):
        for row in self._catalog_rows:
            if str(row["id"]) == str(iid):
                return row
        return None

    def build_category_map_tab(self, parent):
        toolbar = ttk.Frame(parent)
        toolbar.pack(fill="x", padx=8, pady=8)
        ttk.Button(toolbar, text="Add Row", command=self.catmap_add_row).pack(side="left", padx=3)
        ttk.Button(toolbar, text="Edit Selected", command=self.catmap_edit_selected).pack(side="left", padx=3)
        ttk.Button(toolbar, text="Delete Selected", command=self.catmap_delete_selected).pack(side="left", padx=3)
        ttk.Button(toolbar, text="Refresh", command=self.catmap_refresh).pack(side="left", padx=3)
        ttk.Label(toolbar, text="Map Z Office department → Shopify product type → eBay category ID").pack(side="left", padx=16)
        cols = ("dept", "shopify", "ebay_id", "ebay_name")
        self.catmap_tree = ttk.Treeview(parent, columns=cols, show="headings", height=20)
        for col, label, width in [("dept", "Z Office Dept", 200), ("shopify", "Shopify Type", 200), ("ebay_id", "eBay Cat ID", 100), ("ebay_name", "eBay Cat Name", 260)]:
            self.catmap_tree.heading(col, text=label)
            self.catmap_tree.column(col, width=width, anchor="w")
        sb = ttk.Scrollbar(parent, command=self.catmap_tree.yview)
        self.catmap_tree.configure(yscrollcommand=sb.set)
        self.catmap_tree.pack(side="left", fill="both", expand=True, padx=(8, 0), pady=(0, 8))
        sb.pack(side="right", fill="y", pady=(0, 8), padx=(0, 8))
        self.catmap_refresh()

    def catmap_refresh(self):
        if not hasattr(self, "catmap_tree"):
            return
        self.catmap_tree.delete(*self.catmap_tree.get_children())
        for row in self.local_db.get_category_map():
            self.catmap_tree.insert("", "end", iid=str(row["id"]), values=(row["zoffice_dept"], row["shopify_type"], row["ebay_category_id"], row["ebay_category_name"]))

    def catmap_add_row(self):
        self._catmap_edit_dialog()

    def catmap_edit_selected(self):
        sel = self.catmap_tree.selection()
        if not sel:
            return
        self._catmap_edit_dialog(existing=self.catmap_tree.item(sel[0], "values"))

    def _catmap_edit_dialog(self, existing=None):
        win = tk.Toplevel(self)
        win.title("Category Mapping")
        win.grab_set()
        labels = [("Z Office Dept:", 0), ("Shopify Type:", 1), ("eBay Category ID:", 2), ("eBay Category Name:", 3)]
        vars_ = [tk.StringVar(value=existing[i] if existing else "") for i in range(4)]
        for label, i in labels:
            ttk.Label(win, text=label).grid(row=i, column=0, sticky="e", padx=8, pady=4)
            ttk.Entry(win, textvariable=vars_[i], width=36).grid(row=i, column=1, padx=8, pady=4)
        def save():
            if not vars_[0].get().strip():
                messagebox.showwarning("Required", "Z Office Dept is required.", parent=win)
                return
            self.local_db.upsert_category_map(vars_[0].get().strip(), vars_[1].get().strip(), vars_[2].get().strip(), vars_[3].get().strip())
            self.catmap_refresh()
            win.destroy()
        ttk.Button(win, text="Save", command=save).grid(row=4, column=0, columnspan=2, pady=8)

    def catmap_delete_selected(self):
        sel = self.catmap_tree.selection()
        if not sel or not messagebox.askyesno("Delete", f"Delete {len(sel)} row(s)?", parent=self):
            return
        for iid in sel:
            self.local_db.delete_category_map(int(iid))
        self.catmap_refresh()

    def ai_generate_description(self):
        pid = self._current_editor_product_id()
        if not pid:
            messagebox.showinfo("AI Enrich", "Load a product in the Record Editor first.", parent=self)
            return
        api_key = self.config_data.get("openai_api_key", "").strip()
        if not api_key:
            messagebox.showwarning("API Key", "Enter your OpenAI API key in Settings.", parent=self)
            return
        def worker():
            try:
                product, variants = self.local_db.get_product(pid)
                if not product:
                    return
                html = ai_enrich_product(api_key, product["title"], vendor=product["vendor"] or "", category=product["product_type"] or "")
                self.after(0, self._ai_description_result, pid, html)
            except Exception as exc:
                self.after(0, lambda: self.logger.log(f"AI description error: {exc}", "error"))
        threading.Thread(target=worker, daemon=True).start()

    def _ai_description_result(self, product_id, html):
        win = tk.Toplevel(self)
        win.title("AI Generated Description — Review & Accept")
        win.geometry("740x480")
        ttk.Label(win, text="AI-generated HTML. Edit then Accept to save:").pack(padx=8, pady=(8, 4), anchor="w")
        txt = tk.Text(win, wrap="word", height=20, bg=COLORS["panel"], fg=COLORS["text"], insertbackground=COLORS["text"])
        txt.pack(fill="both", expand=True, padx=8)
        txt.insert("1.0", html)
        def accept():
            new_html = txt.get("1.0", "end-1c").strip()
            product, variants = self.local_db.get_product(product_id)
            if not product:
                return
            fields = {k: product[k] for k in ("handle", "title", "vendor", "product_type", "tags", "status")}
            self.local_db.save_product_edits(product_id, fields, new_html)
            self.logger.log("AI description accepted and saved.", "success")
            win.destroy()
            self.refresh_shopify_library()
            if self.shopify_selected_id == product_id:
                self.load_shopify_product(product_id)
        ttk.Button(win, text="Accept & Save", command=accept).pack(pady=8)

    def ai_generate_ebay_title(self):
        pid = self._current_editor_product_id()
        if not pid:
            messagebox.showinfo("AI Enrich", "Load a product in the Record Editor first.", parent=self)
            return
        api_key = self.config_data.get("openai_api_key", "").strip()
        if not api_key:
            messagebox.showwarning("API Key", "Enter your OpenAI API key in Settings.", parent=self)
            return
        def worker():
            try:
                product, variants = self.local_db.get_product(pid)
                if not product:
                    return
                title = ai_enrich_product(api_key, product["title"], vendor=product["vendor"] or "", target="ebay_title")
                self.after(0, self._ai_ebay_title_result, title)
            except Exception as exc:
                self.after(0, lambda: self.logger.log(f"AI title error: {exc}", "error"))
        threading.Thread(target=worker, daemon=True).start()

    def _ai_ebay_title_result(self, title):
        result = simpledialog.askstring("AI eBay Title", f"AI suggested title ({len(title)}/80 chars):\n\nEdit if needed:", initialvalue=title[:80], parent=self)
        if result:
            self.logger.log(f"AI eBay title: {result[:80]}", "info")

    def shopify_edit_metafields(self):
        sel = self.shopify_tree.selection()
        if not sel:
            messagebox.showinfo("Select", "Select a product row first.", parent=self)
            return
        product_id = int(sel[0])
        product, _ = self.local_db.get_product(product_id)
        if not product:
            return
        win = tk.Toplevel(self)
        win.title(f"Metafields — {product['title']}")
        win.geometry("640x420")
        win.grab_set()
        quick = ttk.Frame(win)
        quick.pack(fill="x", padx=8, pady=8)
        ttk.Label(quick, text="Quick Set:").pack(side="left")
        schedule_var = tk.StringVar()
        artg_var = tk.StringVar()
        ingredient_var = tk.StringVar()
        for label, var in [("Schedule", schedule_var), ("ARTG #", artg_var), ("Active Ingredient", ingredient_var)]:
            ttk.Label(quick, text=label).pack(side="left", padx=(8, 2))
            ttk.Entry(quick, textvariable=var, width=16).pack(side="left")
        cols = ("ns", "key", "value", "type")
        tree = ttk.Treeview(win, columns=cols, show="headings", height=12)
        for col, lbl, w in [("ns", "Namespace", 110), ("key", "Key", 130), ("value", "Value", 260), ("type", "Type", 140)]:
            tree.heading(col, text=lbl)
            tree.column(col, width=w)
        sb = ttk.Scrollbar(win, command=tree.yview)
        tree.configure(yscrollcommand=sb.set)
        tree.pack(side="left", fill="both", expand=True, padx=(8, 0), pady=(0, 8))
        sb.pack(side="right", fill="y", pady=(0, 8), padx=(0, 8))
        def refresh_list():
            tree.delete(*tree.get_children())
            for mf in self.local_db.get_metafields(product_id):
                tree.insert("", "end", iid=str(mf["id"]), values=(mf["namespace"], mf["key"], mf["value"], mf["type"]))
        def apply_quick():
            for var, ns, key in [(schedule_var, "pharmacy", "schedule"), (artg_var, "pharmacy", "artg_number"), (ingredient_var, "pharmacy", "active_ingredient")]:
                if var.get().strip():
                    self.local_db.upsert_metafield(product_id, ns, key, var.get().strip())
            refresh_list()
        ttk.Button(quick, text="Apply", command=apply_quick).pack(side="left", padx=8)
        btn_bar = ttk.Frame(win)
        btn_bar.pack(fill="x", padx=8, pady=(0, 8))
        def add_mf():
            ns = simpledialog.askstring("Namespace", "Namespace (e.g. pharmacy, custom):", parent=win)
            key = simpledialog.askstring("Key", "Key:", parent=win)
            val = simpledialog.askstring("Value", "Value:", parent=win)
            if ns and key and val is not None:
                self.local_db.upsert_metafield(product_id, ns, key, val)
                refresh_list()
        def del_mf():
            sel_mf = tree.selection()
            if not sel_mf:
                return
            for mf_id in sel_mf:
                self.local_db.delete_metafield(int(mf_id))
            refresh_list()
        ttk.Button(btn_bar, text="Add", command=add_mf).pack(side="left", padx=3)
        ttk.Button(btn_bar, text="Delete Selected", command=del_mf).pack(side="left", padx=3)
        ttk.Button(btn_bar, text="Done", command=win.destroy).pack(side="right", padx=3)
        refresh_list()

