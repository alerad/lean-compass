"""Exercise the offline reader and independently check each exported stop."""
from pathlib import Path
from playwright.sync_api import sync_playwright

url = (Path(__file__).resolve().parents[1]/"docs/articles/arithmetic-of-motion/index.html").as_uri()
with sync_playwright() as p:
    browser = p.chromium.launch()
    tab = browser.new_page()
    errors = []
    tab.on("pageerror", lambda error: errors.append(error))
    tab.goto(url)
    tab.locator("#geometry summary").click()
    assert "transfer_correct" in tab.locator("#geometry pre").inner_text()
    tab.locator("#geometry summary").click()
    tab.select_option("select", "5")
    tab.wait_for_selector(".theorem")
    assert "theorem finite_test" in tab.locator("pre").first.text_content()
    tab.select_option("select", "0")
    pages = tab.evaluate("pages")
    assert len(pages) == 8
    for i, chapter in enumerate(pages):
        tab.wait_for_function("i => page === i", arg=i)
        assert tab.locator("h1").inner_text() == chapter["title"]
        tab.locator("summary").first.click()
        assert "theorem" in tab.locator("pre").first.inner_text()
        tab.locator("summary").first.click()
        for j, scene in enumerate(chapter["variants"]):
            tab.locator("#choices button").nth(j).click()
            tab.locator("#play").click()
            tab.locator("#step").press("Home")
            first = tab.locator("#plate").inner_html()
            assert tab.locator("#plate > svg").count() == max(1, len(scene["dials"]))
            tab.locator("#nextStep").click()
            assert int(tab.locator("#step").input_value()) == scene["stride"]
            tab.evaluate("range.value=scene.stride/2; render()")
            assert first != tab.locator("#plate").inner_html()
            assert tab.locator("#plate path").count() > 0
            tab.locator("#step").press("End")
            assert tab.locator("#play").inner_text() == "Replay"
            delta = 0
            for k, arrow in enumerate(" "+scene["word"]):
                delta += {" ":0, "→":1, "←":-1}[arrow]
                assert scene["labels"][k] == delta
                for n, trace in scene["dials"]:
                    assert trace[k] == delta % n
            tab.set_viewport_size({"width":360,"height":760})
            assert tab.evaluate("document.body.scrollWidth <= innerWidth")
            tab.set_viewport_size({"width":1280,"height":800})
        tab.locator("#next").click()
    tab.wait_for_function("page === 0")
    assert tab.evaluate("scene.beats") == 18
    def beat(n):
        tab.evaluate("n => {range.value=n*scene.stride;render()}", n)
        return tab.locator("#plate").inner_text().splitlines()
    assert "B" in beat(5) and "M" not in beat(5)
    assert "M" in beat(10) and "P" not in beat(10)
    assert "P" in beat(13)
    for i in range(1, 6):
        beat(13+i)
        assert f"Chord {i} of 5" in tab.locator("#result").inner_text()
        # Two short gold half-arcs per crossing, plus one central angle.
        assert tab.locator('#plate path[stroke="#ae792d" i]').count() == 2*i+1
    beat(17)
    tab.locator("#play").click()
    tab.wait_for_function("document.querySelector('#play').textContent === 'Replay'", timeout=4000)
    assert not errors, errors
    browser.close()
