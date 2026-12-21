"""Replay the default calls and compare the recorded data except timings."""

import csv
import math
import subprocess
import sys
import tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
sizes = ["--sizes", "1000", "4000", "16000", "64000"]
runs = {
    "square": [],
    "cube": ["--dim", "3", *sizes],
    "shifted": ["--shift", "2", *sizes, "256000"],
    "diagonal": ["--shift", "2", "--axes", "2", *sizes, "256000"],
}


def rows(path):
    with open(path, newline="") as stream:
        return list(csv.DictReader(stream))


def main():
    if not __debug__:
        raise RuntimeError("Run with Python assertions enabled.")
    count = 0
    with tempfile.TemporaryDirectory() as folder:
        for name, args in runs.items():
            path = Path(folder) / (name + ".csv")
            subprocess.run(
                [sys.executable, str(HERE / "reproduce.py"), *args, "--out", str(path)],
                check=True,
                stdout=subprocess.DEVNULL,
            )
            reference, actual = rows(HERE / path.name), rows(path)
            assert reference, name
            for a, b in zip(reference, actual, strict=True):
                for key in ("n", "d", "rep", "pairs", "i", "j"):
                    assert a[key] == b[key], (key, a, b)
                assert math.isclose(float(a["h"]), float(b["h"]), rel_tol=1e-14), (a, b)
            count += len(actual)
            print(f"{name}: {len(actual)} matching trials", flush=True)
    assert count == 189
    print(f"Verified {count} trials. Timing columns excluded.")


if __name__ == "__main__":
    main()
