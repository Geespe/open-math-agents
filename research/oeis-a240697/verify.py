"""Run under 'lake env python' in the prepared formal-conjectures checkout."""
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
REQUIRED = {
    "A240697Verified": ["A240697.exact_classification", "A240697.finite_target"],
    "SharpWidth": ["A240697.sharp_width", "A240697.large_exact"],
    "RationalAvoidance": ["RationalAvoidance.blocks"],
}


def main():
    subprocess.run(["lean", "--version"], check=True)
    with tempfile.TemporaryDirectory(prefix="a240697-") as work:
        env = os.environ.copy()
        env["LEAN_PATH"] = work + os.pathsep + env.get("LEAN_PATH", "")
        for name, expected in REQUIRED.items():
            path = Path(work) / (name + ".lean")
            shutil.copyfile(HERE / path.name, path)
            print(f"Checking {path.name}", flush=True)
            args = ["lean", "-DautoImplicit=false", "-DrelaxedAutoImplicit=false",
                    "--root=" + work, "-o", str(path.with_suffix(".olean")), str(path)]
            result = subprocess.run(args, env=env, stdout=subprocess.PIPE,
                                    stderr=subprocess.STDOUT, text=True, encoding="utf-8")
            print(result.stdout, end="", flush=True)
            result.check_returncode()
            audits = dict(re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", result.stdout))
            for decl in expected:
                if decl not in audits:
                    raise ValueError("Missing audit for " + decl)
            for decl, axioms in audits.items():
                if not set(axioms.split(", ")).issubset(ALLOWED):
                    raise ValueError(f"Unexpected axiom in {decl}: {axioms}")


if __name__ == "__main__":
    main()
