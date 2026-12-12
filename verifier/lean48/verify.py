"""Replay the minimum-modulus 48 certificate with Lean 4.33.1."""
from pathlib import Path
import argparse
import os
import subprocess
import shutil
import gzip
from concurrent.futures import ThreadPoolExecutor
from threading import BoundedSemaphore
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
def run(args, **kwargs):
    print("+ " + " ".join(map(str, args)), flush=True)
    subprocess.run(args, check=True, **kwargs)

def prove(jobs):
    os.environ["LEAN_PATH"]=str(Path.cwd())
    run(["lean","--version"])
    slots = BoundedSemaphore(jobs)
    def compile_chain(chain):
        with slots:
            for name in chain:
                run(["lean","-o",name+".olean","./"+name+".lean"])
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        compile_chain(["Bridge","Tree48","Tails","Assembly","Replay"])
        cnf = pool.submit(compile_chain, ["Cover48"])
        legacy = pool.submit(compile_chain, ["Witness","Distinct48"])
        compile_chain(["Body","BodyCRT","Factors","Digits","Profile","Index48"])
        gates = pool.submit(compile_chain, ["Lift48","Prefix48","Follow48","Tape48",
                            "Gate48","Raw48","Rules48","RuleSound","Inline48",
                            "InlineSound","CompactEq"])
        compile_chain(["Local48","Peel48","High48","Boxes","BoxProof","Low48","System48"])
        for result in [cnf,legacy,gates]:
            result.result()
    compile_chain(["Concrete"])
    run(["lean","./Theorem48.lean"])

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--jobs", type=int, choices=(1, 2, 3, 4), default=1)
    args = parser.parse_args()
    with TemporaryDirectory() as directory:
        work = Path(directory)
        for source in [*HERE.glob("*.lean"), HERE / "lean-toolchain", HERE / "orders.txt", HERE / "tree.dat"]:
            shutil.copyfile(source, work / source.name)
        for name in ("core.lrat", "full.cnf"):
            with gzip.open(HERE / (name + ".gz"), "rb") as src, (work / name).open("wb") as dest:
                shutil.copyfileobj(src, dest)
        previous = Path.cwd()
        try:
            os.chdir(work)
            prove(args.jobs)
        finally:
            os.chdir(previous)


if __name__ == "__main__":
    main()
