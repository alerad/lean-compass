"""Run from the project root after lake build Compass.Ink."""
import json
from pathlib import Path
import re
import subprocess
import tempfile
import sys
from concurrent.futures import ThreadPoolExecutor

assets = Path("docs/assets")
records = json.loads((assets / "provenance.json").read_text())
listed = []
for record in records:
    assert Path(record["source"]).is_file()
    listed.extend(record["artifacts"])
assert sorted(listed) == sorted(p.name for p in assets.glob("*.svg"))

files = sorted(Path("docs").rglob("*.md"))
with tempfile.TemporaryDirectory() as tmp:
    examples = []
    for page in files + [Path("README.md"), Path("Examples/README.md")]:
        source = page.read_text(encoding="utf-8")
        for url in re.findall(r'\]\(([^)]+)\)|src="([^"]+)"', source):
            target = url[0] or url[1]
            if "://" not in target and not (page.parent / target).exists():
                raise ValueError(f"{page}: missing {target}")
        if page == Path("Examples/README.md"):
            continue
        for n, block in enumerate(re.findall(r"```lean\n(.*?)```", source, re.S)):
            path = Path(tmp) / f"{page.stem}{n}.lean"
            path.write_text(block, encoding="utf-8")
            examples.append(path)
    # Two independent Lean processes at a time, retaining each block's imports.
    lean = sys.argv[1:] or ["lake", "env", "lean"]
    def check(path):
        subprocess.run([*lean, str(path)], check=True)
    with ThreadPoolExecutor(max_workers=2) as pool:
        list(pool.map(check, examples))
    print(f"Checked {len(examples)} examples and local links.")
