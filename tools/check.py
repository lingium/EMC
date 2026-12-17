"""Compare all generated Lean certificates to their sources without writing files."""
from pathlib import Path
from subprocess import run
import sys


GENERATORS = (
    "bernstein",
    "log_bounds",
    "rate",
    "bias",
    "sections",
    "light",
    "domain",
    "heavy",
    "trunc_weighted",
    "trunc_endpoints",
    "trunc_mixed",
)


if __name__ == "__main__":
    for name in GENERATORS:
        script = Path(__file__).with_name(name + ".py")
        run([sys.executable, "-B", "-S", str(script), "--check"], check=True)
        print(f"{name} OK", flush=True)
