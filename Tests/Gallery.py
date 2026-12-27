"""Optional Chromium check: huge rational view boxes can leave valid SVG blank."""
from pathlib import Path
from playwright.sync_api import sync_playwright

gallery = Path(__file__).resolve().parents[1] / "docs/assets/twins.svg"
with sync_playwright() as p:
    browser = p.chromium.launch()
    page = browser.new_page(viewport={"width": 992, "height": 556})
    page.goto(gallery.as_uri())
    for panel in page.locator("svg > svg > svg").all():
        assert panel.locator("g[data-layer=polygon]").count() == 5
        assert panel.locator("g[data-refs='17']").count() == 1
    dots = page.locator("g[data-refs='9'] path")
    assert dots.count() == 2
    for dot in dots.all():
        box = dot.bounding_box()
        assert box and 7 < box["width"] < 9
        assert dot.evaluate("""el => {
            const b = el.getBoundingClientRect()
            return document.elementsFromPoint(b.x + 4, b.y + 4).includes(el)
        }""")
    # Seek Ink's discrete SVGs directly. The final refusal highlights existing
    # operands and must not append an intersection point.
    for name, counts in [("pentagon-replay", list(range(4, 19))), ("refusal", [2, 3, 4, 4])]:
        page.goto(gallery.with_name(name + ".svg").as_uri())
        assert page.locator("animate").count() == len(counts)
        page.evaluate("document.documentElement.pauseAnimations()")
        for step, expected in enumerate(counts):
            page.evaluate("t => document.documentElement.setCurrentTime(t)", step + 0.5)
            actual = page.evaluate("""() => Array.from(document.querySelectorAll('g[data-occ]'))
                .filter(g => getComputedStyle(g).visibility === 'visible').length""")
            assert actual == expected, (name, step, actual, expected)
    # The bisector retains four partial strokes and a ruled segment, not the tools.
    page.goto(gallery.with_name("bisector.svg").as_uri())
    page.evaluate("document.documentElement.pauseAnimations()")
    for t, strokes, tools in [(1.5, 1, 3), (5.5, 5, 2), (7, 5, 0)]:
        page.evaluate("t => document.documentElement.setCurrentTime(t)", t)
        layers = page.evaluate("""() => Array.from(document.querySelectorAll('g[data-occ]'))
            .filter(g => getComputedStyle(g).visibility === 'visible')
            .map(g => g.dataset.layer)""")
        assert layers.count("strokes") == strokes, (t, layers)
        assert layers.count("instrument") == tools, (t, layers)
    # Dee: two straight strokes, one circle, its centre and three semicircles.
    monas = gallery.parent
    page.goto((monas / "monas.svg").as_uri())
    assert page.locator("g[data-occ]").count() == 7
    assert page.locator("text").count() == 0
    page.goto((monas / "monas-construction.svg").as_uri())
    assert sorted(page.locator("text").all_text_contents()) == sorted("ABCDEIRKFPMNOQ")
    page.goto((monas / "monas-story.svg").as_uri())
    page.evaluate("document.documentElement.pauseAnimations()")
    for t, tools in [(9.5, 3), (15, 3), (24, 0)]:
        page.evaluate("t => document.documentElement.setCurrentTime(t)", t)
        layers = page.evaluate("""() => Array.from(document.querySelectorAll('g[data-occ]'))
            .filter(g => getComputedStyle(g).visibility === 'visible')
            .map(g => g.dataset.layer)""")
        assert layers.count("instrument") == tools, (t, layers)
        if not tools:
            assert len(layers) == 7
    browser.close()
