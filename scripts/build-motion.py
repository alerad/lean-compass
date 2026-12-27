"""Publish the chapter comments, proof excerpts and Lean-calculated traces together."""
import json
from pathlib import Path
import re
import subprocess

here = Path(__file__).resolve().parent
root = here.parent
output = root / "docs/articles/arithmetic-of-motion"
output.mkdir(parents=True, exist_ok=True)
pages = []
for file in ("Compass/Motion.lean", "Compass/MotionComparison.lean"):
    parts = re.split(r"/-!\n## (.+?)\n\n(.*?)\n-/", (root/file).read_text(), flags=re.S)
    for title, body, code in zip(parts[1::3], parts[2::3], parts[3::3]):
        pages.append(dict(title=title, body=body, source=file,
                          proof=code.removesuffix("end Compass.Motion\n").strip()))
subprocess.run(["lake", "build", "Compass.Ink.Clock"], cwd=root, check=True)
scenes = json.loads(subprocess.check_output(
    ["lake", "env", "lean", "--run", "Examples/Motion.lean"], cwd=root))
sprites = {}
for page, variants in zip(pages, scenes, strict=True):
    page["variants"] = variants
    for v in variants:
        assert all(len(t) == len(v["word"])+1 for _, t in v["dials"])
        assert len(v["frames"]) == v.get("beats", len(v["word"]))*v["stride"] + 1
        for frame in v["frames"]:
            frame[1:] = frame[1]  # Lean encodes (a,b,c) as (a,(b,c)).
            assert all(svg.startswith("<svg ") for svg in frame[0])
            frame[0] = [sprites.setdefault(svg, len(sprites)) for svg in frame[0]]
            frame[1] = sprites.setdefault(frame[1], len(sprites))
book = dict(pages=pages, sprites=list(sprites),
            construction=(root/"Compass/Ink/Clock.lean").read_text())
data = json.dumps(book, ensure_ascii=False).replace("<", r"\u003c")
html = (here/"templates/reader.html.in").read_text().replace("/*BOOK*/", data)
(output/"index.html").write_text(html)
