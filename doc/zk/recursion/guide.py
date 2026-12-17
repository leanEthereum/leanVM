"""Build the two-page wrapper guide with ReportLab and the Lato fonts."""

import argparse
from pathlib import Path

from reportlab.lib.colors import HexColor
from reportlab.lib.utils import simpleSplit
from reportlab.pdfbase import pdfmetrics
from reportlab.pdfbase.ttfonts import TTFont
from reportlab.pdfgen.canvas import Canvas


WIDTH, HEIGHT = 612, 792
INK, BODY, MUTE = "#112F40", "#243F50", "#486372"
TEAL, FOAM, MIST = "#006E65", "#E1F4EF", "#F0F5F7"
GOLD, SAND, HAIR = "#8B4E0C", "#FCF0D8", "#CCDDE0"
WHITE = "#FFFFFF"
HERE = Path(__file__).parent


class Page:
    def __init__(self, path, fonts):
        for weight in ["Regular", "Bold", "Heavy", "Black"]:
            pdfmetrics.registerFont(TTFont(weight, str(fonts / f"Lato-{weight}.ttf")))
        self.c = Canvas(str(path), pagesize=(WIDTH, HEIGHT), invariant=1)
        self.c.setTitle("One layer of recursion | The leanVM privacy experiment")
        self.c.setAuthor("leanVM research")
        self.c.setCreator("leanVM research | ReportLab")
        self.c.setSubject("What the prover keeps private and how the proposed masks work")

    def box(self, x, y, width, height, color, radius=0):
        self.c.setFillColor(HexColor(color))
        self.c.roundRect(x, HEIGHT - y - height, width, height, radius, fill=1, stroke=0)

    def line(self, x, y, xx, yy, color=HAIR, thickness=0.8):
        self.c.setStrokeColor(HexColor(color))
        self.c.setLineWidth(thickness)
        self.c.line(x, HEIGHT - y, xx, HEIGHT - yy)

    def circle(self, x, y, radius, color):
        self.c.setFillColor(HexColor(color))
        self.c.circle(x, HEIGHT - y, radius, fill=1, stroke=0)

    def text(self, x, y, s, size=12, font="Regular", color=BODY, center=False, limit=None):
        w = pdfmetrics.stringWidth(s, font, size)
        if limit is not None and w > limit + 0.01:
            raise ValueError(f"Text too wide at {x}, {y} ({w} > {limit}): {s}")
        if center:
            x -= w / 2
        assert x > 0 and x + w < WIDTH and 0 < y < HEIGHT, s
        self.c.setFont(font, size)
        self.c.setFillColor(HexColor(color))
        self.c.drawString(x, HEIGHT - y, s)

    def para(self, x, y, w, s, size=12, leading=16.5, color=BODY, font="Regular", stop=740):
        for row in simpleSplit(s, font, size, w):
            if y > stop:
                raise ValueError(f"Text too tall at {y}, past {stop}: {row}")
            self.text(x, y, row, size, font, color, limit=w)
            y += leading
        return y

    def header(self, number, label):
        self.box(0, 0, WIDTH, 6, TEAL)
        self.text(44, 40, "leanVM", 15, "Black", INK)
        self.line(110, 29, 110, 41)
        self.text(121, 39, "PRIVACY EXPERIMENT", 9.5, "Heavy", TEAL)
        self.text(570 - pdfmetrics.stringWidth(label, "Bold", 10), 39, label, 10, "Bold", MUTE)
        self.line(44, 749, 568, 749)
        self.text(44, 768, "leanVM   /   Research prototype", 9.8, "Bold", MUTE)
        self.text(536, 768, f"{number}   /   2", 9.8, "Heavy", TEAL)

    def stage(self, x, y, w, title, description):
        self.box(x, y, w, 64, WHITE, 6)
        self.text(x + w / 2, y + 23, title, 12.3, "Heavy", INK, True, w - 6)
        words = simpleSplit(description, "Regular", 10.6, w - 12)
        assert len(words) <= 2
        for k, line in enumerate(words):
            self.text(x + w / 2, y + 40 + 12.7 * k, line, 10.6, "Regular", BODY, True, w - 12)

    def arrow(self, x, y, xx, color):
        self.line(x, y, xx, y, color, 1.45)
        for sign in [-1, 1]:
            self.line(xx - 4, y + sign * 3.4, xx, y, color, 1.45)

    def point(self, y, number, title, body, stop):
        self.circle(59, y - 4, 13.3, TEAL)
        self.text(59, y, str(number), 12, "Black", WHITE, True)
        self.text(86, y, title, 15, "Heavy", INK)
        self.para(86, y + 20, 479, body, 12, 16, stop=stop)


def wrapper(p, timing):
    p.header(1, "THE DESIGN")
    p.text(43, 92, "One layer of recursion", 35, "Black", INK)
    p.para(45, 123, 519, "I have a valid leanVM proof for this program and public input. How can I convince you without handing over that proof?", 15.4, 20.5, INK, stop=150)
    p.box(44, 168, 524, 165, INK, 10)
    p.text(60, 190, "PRIVATE TO THE PROVER", 9.3, "Heavy", "#9DE2D8")
    p.text(432, 190, "PUBLIC", 9.3, "Heavy", "#F7D59F")
    p.line(411, 181, 411, 318, "#56727D", 0.9)
    p.stage(58, 205, 102, "Child proof", "The proof I want to hide")
    p.stage(180, 205, 104, "One guest", "Checks the child every time")
    p.stage(304, 205, 92, "Prover", "Makes an outer proof")
    p.stage(428, 205, 126, "Verifier", "Checks the kept outer proof")
    for start, end in [(163, 177), (287, 301), (399, 425)]:
        p.arrow(start, 237, end, "#A7E9DF" if end < 400 else "#F7D59F")
    p.box(58, 285, 147, 28, "#B2EEE0", 5)
    p.text(131.5, 303, "Fresh random hints", 11.6, "Heavy", INK, True)
    p.line(205, 299, 232, 299, "#B2EEE0", 1.5)
    p.line(232, 299, 232, 273, "#B2EEE0", 1.5)
    for a in [-4, 4]:
        p.line(232 + a, 278, 232, 273, "#B2EEE0", 1.5)
    p.text(262, 294, "Failed attempts", 10.8, "Bold", WHITE)
    p.text(262, 308, "stay private.", 10.8, "Regular", WHITE)
    p.text(491, 294, "Same proof format", 10.8, "Bold", "#F7D59F", True)
    p.text(491, 308, "Same verifier", 10.8, "Regular", WHITE, True)
    p.point(371, 1, "Fix the work in advance.", "A dedicated guest runs the existing child checks in a fixed order using real Keccak. It also checks the child’s bytecode claim internally, so the verifier never sees that claim. The program and table sizes are public.", 430)
    p.point(458, 2, "Mix in real work on random data.", "Private hints choose dummy hash inputs, memory values and the order of some operations. These extra rows obey the ordinary rules. They act as masks by adding randomness to the values the proof reveals.", 517)
    p.point(545, 3, "Keep the first proof that passes the extra tests.", "The prover checks that the verifier’s challenges let the masks vary enough values together. On failure it tries again with fresh hints. Each attempt checks the original child. Retries add no layers.", 605)
    p.box(44, 629, 524, 98, FOAM, 8)
    p.text(60, 652, "What crosses the boundary?", 14.5, "Heavy", TEAL)
    p.para(60, 672, 490, "A separate process checked the outer proof using just the public statement and the proof file. The statement tells it which wrapper to rebuild.", 11.9, 15.4, INK, stop=691)
    p.text(60, 711, timing, 10.9, "Bold", TEAL, limit=491)
    p.c.showPage()

def privacy(p):
    p.header(2, "THE PRIVACY ARGUMENT")
    p.text(43, 90, "Why the masks must work together", 28.6, "Black", INK, limit=527)
    p.para(45, 121, 519, "Suppose a proof reveals two bits. Each bit looks like a fair coin on its own. Can the pair still give away a secret bit?", 14.4, 19.5, INK, stop=147)
    p.box(44, 163, 254, 130, SAND, 8)
    p.box(310, 163, 258, 130, FOAM, 8)
    for x, title, hint, options, bottom, shade in [
        (59, "Copy one random bit", "Flip the second bit if the secret is 1.", ["00   11", "01   10"], "Equal bits reveal that the secret is 0.", GOLD),
        (325, "Draw two independent bits", "Flip the second bit by the same rule.", ["00   01   10   11", "00   01   10   11"], "Both secrets give the same four pairs.", TEAL),
    ]:
        p.text(x, 185, title, 13.5, "Heavy", shade)
        p.text(x, 202, hint, 10.7, "Regular", INK, limit=226)
        for i, row in enumerate(options):
            p.text(x, 225 + 20 * i, f"Secret {i}", 11, "Bold", BODY)
            p.text(x + 85, 225 + 20 * i, row, 13.3, "Black", INK)
        p.text(x, 275, bottom, 10.9, "Bold", shade, limit=227)
    p.text(44, 330, "How the wrapper handles this problem", 18.2, "Heavy", INK)
    p.para(44, 354, 524, "The proof reveals weighted sums, products and selected entries from large tables. A single dummy hash affects many of them. Treating those effects as independent would make the same mistake as copying the bit.", 12.1, 16.2, stop=391)
    p.text(44, 420, "01", 12, "Black", TEAL)
    p.para(74, 420, 493, "At each of many fixed positions, a fresh bit selects one of two public hash inputs. A list of 376 pairs supplies different ways to change the proof’s visible values. A separate check covers the entries the verifier opens.", 12, 16, stop=454)
    p.text(44, 480, "02", 12, "Black", TEAL)
    p.para(74, 480, 493, "For sums, test that the random choices can vary all the required values together. For products, the paper also studies what changes when two choices switch together. Counting random bits alone would miss these effects.", 12, 16, stop=518)
    p.text(44, 540, "03", 12, "Black", TEAL)
    p.para(74, 540, 493, "Compare the entire public view with one a simulator could produce knowing only the statement. Only the outer verifier’s hash is programmable in this model. The guest always runs the concrete hash.", 12, 16, stop=575)
    p.box(44, 600, 524, 133, MIST, 8)
    p.text(60, 622, "What remains to establish", 14, "Heavy", INK)
    p.para(60, 642, 492, "The paper targets a difference below 2⁻¹³⁰ in the probability of any observer’s decision, including failure. It allows up to 2³² classical queries to the ideal permutation in either direction. The statement, child and prior information are fixed independently of it. The prover needs uniform private coins and keeps retries and timing hidden.", 11.2, 14, INK, stop=686)
    p.para(60, 706, 492, "Lean checks the reduction to two comparisons. Proving them for the actual transcript remains open. A fallback allows up to 2⁴⁸⁰ attempts, so the measured average is no worst-case guarantee.", 10.9, 13.6, MUTE, "Bold", stop=724)
    p.c.showPage()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--timing", required=True, help="One line describing the timing sample")
    parser.add_argument("--fonts", type=Path, default=Path("/usr/share/fonts/truetype/lato"))
    args = parser.parse_args()
    path = HERE / "output/pdf/leanvm-wrapper.pdf"
    path.parent.mkdir(parents=True, exist_ok=True)
    page = Page(path, args.fonts)
    wrapper(page, args.timing)
    privacy(page)
    page.c.save()


if __name__ == "__main__":
    main()
