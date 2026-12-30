from pathlib import Path
from hashlib import sha256
root = Path(__file__).resolve().parent
items = (root / "SHA256SUMS").read_text(encoding="utf-8").splitlines()
for row in items:
    digest, rel = row.split("  ", 1)
    p = (root / rel).resolve()
    if not p.is_relative_to(root) or not p.is_file() or sha256(p.read_bytes()).hexdigest() != digest:
        raise SystemExit(f"Missing or changed file: {rel}")
print("Matches manifest:", len(items), "files")

