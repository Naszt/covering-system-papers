"""Exact cost checks for Sections 3-7. Run with Python 3.10+."""
import contextlib
from fractions import Fraction
from pathlib import Path
from runpy import run_path
import sys

HERE = Path(__file__).resolve().parent


def run(name):
    path = HERE / ("verify_density_six" + ("_" + name if name else "") + ".py")
    with contextlib.redirect_stdout(sys.stderr):
        return run_path(str(path), run_name="__main__")


def main():
    if not __debug__:
        raise RuntimeError("Run without -O so all certificate assertions are enabled.")
    for name in ("", "weighted_arrows", "five_patches", "branch_cost", "levels", "nested",
                 "grid", "mixed", "alternating"):
        run(name)
        print(name or "initial", "OK", flush=True)
    bound = None
    for name in ("thirteen", "eleven_tail", "seventeen", "seven_cost", "descendants",
                 "second_level", "seven_ancestors", "carries", "tail_carries",
                 "child_carries", "child_29", "23_descendant_carries", "four_cuts", "coupled_29"):
        result = run(name)
        assert result["start_cost"] == bound, name
        bound = result["end_cost"]
        assert isinstance(bound, Fraction)
        print(name, "upper bound x 10^15:", -(-bound * 10**15 // 1), flush=True)
    assert bound < Fraction(1030933078776, 10**12)
    print("Final cost:", bound)


if __name__ == "__main__":
    main()
