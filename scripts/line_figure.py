"""Render the line example in Theorem 9.1 with the threshold entering each row."""

from pathlib import Path

FIGURE = Path(__file__).resolve().parents[1] / "docs/figures/line.svg"


def render():
    parts = [
        '<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 960 384" role="img" aria-labelledby="title desc">',
        '<title id="title">How query order affects the scan</title>',
        '<desc id="desc">Each row starts in the first column. A distance below the incoming threshold h ends that row.</desc>',
        '<rect width="960" height="384" rx="14" fill="#f8fafc"/>',
        '<g font-family="DejaVu Sans, sans-serif" text-anchor="middle">',
    ]

    def label(x, y, text, color="#15334a", size=17, weight=400, anchor="middle"):
        parts.append(
            f'<text x="{x}" y="{y}" text-anchor="{anchor}" font-size="{size}" '
            f'font-weight="{weight}" fill="{color}">{text}</text>'
        )

    def tile(x, y, w, h, color):
        parts.append(
            f'<rect x="{x}" y="{y}" width="{w}" height="{h}" rx="5" fill="{color}"/>'
        )

    colors = ["#126264", "#f5ad51", "#e5ebf0"]
    ink = ["white", "#38250e", "#576b7a"]
    n = 5
    stride = 2 * n + 1
    for start, title, order in [
        (26, "Increasing minima", range(n)),
        (506, "Maximum first", [n - 1, *range(n - 1)]),
    ]:
        label(start + 5, 39, title, size=22, weight=700, anchor="start")
        for x, t in [
            (36, "Query"),
            (98, "h"),
            *[(162 + j * 59, f"Y{j}") for j in range(n)],
        ]:
            label(start + x, 80, t, size=16, weight=600)
        threshold = tests = 0
        for row, i in enumerate(order):
            y = 94 + 46 * row
            label(start + 36, y + 26, f"X{i}", weight=600)
            label(start + 98, y + 26, threshold)
            values = [abs(stride * i - (stride * j + j + 1)) for j in range(n)]
            done = False
            for j, value in enumerate(values):
                x = start + 162 + 59 * j
                state = 2 if done else int(value < threshold)
                tile(x - 27, y, 54, 41, colors[state])
                label(x, y + 27, value, ink[state], weight=700 if state == 1 else 400)
                tests += not done
                done |= value < threshold
            threshold = max(threshold, min(values))
        label(start + 425, 39, f"{tests} tests", "#126264", 21, 700, "end")
    for x, color, item in zip(
        [215, 355, 590], colors, ["Tested", "Strict hit (stop)", "Skipped"], strict=True
    ):
        tile(x, 342, 22, 22, color)
        label(x + 31, 359, item, size=16, anchor="start")
    return "\n".join([*parts, "</g>", "</svg>", ""])


if __name__ == "__main__":
    FIGURE.write_text(render(), encoding="utf-8")
