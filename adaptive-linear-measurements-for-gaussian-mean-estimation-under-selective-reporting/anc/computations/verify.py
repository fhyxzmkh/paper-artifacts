"""Compare the preprint tables and figure with the numerical checks."""
import argparse
import csv
from pathlib import Path
import subprocess
import sys
import tempfile
import P1_budget_band as band

ROOT = Path(__file__).resolve().parent


def run(work, program, *args):
    subprocess.run([sys.executable, "-B", str(ROOT / program), *args], cwd=work, check=True)


def check_rows():
    with (ROOT / "table2.csv").open(encoding="ascii") as f:
        data = [tuple(map(int, row)) for row in list(csv.reader(f))[1:]]
    k = len(band.ROWS)
    assert k == 32 and len(data) == 45
    for rows, values in [(band.ROWS, data[:k]), (band.STRONG, data[k:])]:
        assert [t[:8] for t in values] == rows
        band.check_paper(rows, [(t[6], t[8], t[9]) for t in values], [t[10] for t in values])
    print("Table 2 parameters and Figure 1 coordinates are consistent.", flush=True)


def check_laws(work):
    run(work, "check_law_risks.py")
    with (work / "law_risks.csv").open(encoding="ascii", newline="") as f:
        computed = list(csv.DictReader(f))
    with (ROOT / "table3.csv").open(encoding="ascii") as f:
        printed = [list(map(float, row)) for row in list(csv.reader(f))[1:]]
    assert len(printed) == len(computed) == 8
    for row, d in zip(printed, computed):
        expected = [float(d["rho"]), float(d["h"]), float(d["mean_mse"])*1e6,
                    float(d["weighted_mse"])*1e6, float(d["weighted_over_mean"])]
        assert all(abs(a-b) < 0.00050000001 for a, b in zip(row, expected)), (row, d)
    print("Table 3: 8 rows matched at the printed precision.", flush=True)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable Python assertions.")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--full", action="store_true", help="recompute all 45 interval certificates")
    parser.add_argument("--workers", type=int, default=4)
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as temp:
        work = Path(temp)
        check_rows()
        if args.full:
            run(work, "P1_budget_band.py", str(args.workers), "all")
        for name in ["check_count579.py", "check_readout_12bit.py", "check_input24.py"]:
            run(work, name)
        check_laws(work)
        run(work, "P0_budget_check.py")
        print("PASS")
