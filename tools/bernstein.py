"""Produce Lean proofs of strict polynomial inequalities on [0, 1/m].

The source of each inequality is a real expression, printed unchanged into
the Lean statement. Python supplies only an identity witness. Its coefficients
are recomputed by conversion to the Bernstein basis. No external
packages or network access are needed.
"""
from __future__ import annotations

import argparse
import ast
from fractions import Fraction as Q
from math import comb
from pathlib import Path

OUTPUT = Path(__file__).resolve().parents[1] / "FixT" / "Bernstein.lean"
DEFS = {
    "Clo": "271828/100000*(1-g/2-g^2/24-27/1000*g^3)-1",
    "Chi": "271829/100000*(1-g/2-g^2/24-2/100*g^3)-1",
    "blo": "36787/100000*(1+g/2-5*g^2/24)",
    "bhi": "36788/100000*(1+g/2-182/1000*g^2)",
    "lineLo": "1717/1000-1395/1000*g",
    "lineHi": "1723/1000-1395/1000*g",
}

# The names below are used as theorem names. The integer is the reciprocal
# right endpoint. Each comparison is evaluated on the entire closed interval.
CASES = [
    ("odds_lower", 4, "lineLo", "Clo"),
    ("odds_upper", 4, "Chi", "lineHi"),
    ("odds_sloped", 4, "Chi", "172/100-135/100*g"),
    ("mass_upper", 4, "244/100*bhi", "1"),
    ("scaled_lower", 4, "5/3", "(1+g)*lineLo"),
    ("scaled_upper", 4, "(1+g)*(1+Chi)", "3"),
    ("curvature", 4, "g/6", "4/100+11/100*g^2"),
    ("odds_product", 4, "g*Chi", "28/100*(1+g)"),
    ("odds_floor", 4, "137/100", "Clo"),
    ("scaled_product", 4, "g*(1+g)*Chi", "1"),
    ("mixture", 4, "7/10*(1-blo)+3/10*Chi", "1"),
    ("section_bound", 4, "(1/2+3*g/4)*Chi", "1"),
    ("variance_margin", 3, "19/1000+g*(122/100-185/100*g)^2", "(1-g^2)*(1-g/5)/5"),
    ("middle_margin", 3, "(1-g*(2/3-g/2))*(633/1000-15/100*g)", "2/3-g/2"),
    ("reciprocal_lower", 4, "18/100-2/100-1/6-(1/10+7/576)*g-(7*2/100+18/100)/24*g^2-2/100*18/100*g^3", "0"),
    ("reciprocal_upper", 4, "0", "24/100-27/1000-1/6-((27/1000+24/100)/2+7/576)*g-(7*27/1000+24/100)/24*g^2-27/1000*24/100*g^3"),
    ("rho_remainder", 4, "0", "6/100-g/4+g^2/10"),
]


def polynomial(expr: str) -> list[Q]:
    """Parse only the rational polynomial fragment shared by Lean and Python."""
    def mul(a, b):
        c = [Q(0)] * (len(a) + len(b) - 1)
        for i, u in enumerate(a):
            for j, v in enumerate(b):
                c[i+j] += u*v
        return c

    def go(node):
        if isinstance(node, ast.Constant) and type(node.value) is int:
            return [Q(node.value)]
        if isinstance(node, ast.Name):
            return [Q(0), Q(1)] if node.id == "g" else polynomial(DEFS[node.id])
        if not isinstance(node, ast.BinOp):
            raise ValueError(ast.dump(node))
        a, b = go(node.left), go(node.right)
        if isinstance(node.op, (ast.Add, ast.Sub)):
            c = a + [Q(0)] * max(0, len(b) - len(a))
            for j, v in enumerate(b):
                c[j] += v if isinstance(node.op, ast.Add) else -v
            return c
        if isinstance(node.op, ast.Mult):
            return mul(a, b)
        if len(b) == 1 and isinstance(node.op, ast.Div):
            return [v / b[0] for v in a]
        if len(b) == 1 and isinstance(node.op, ast.Pow) and b[0] == int(b[0]) >= 0:
            c = [Q(1)]
            for _ in range(int(b[0])):
                c = mul(c, a)
            return c
        raise ValueError(ast.dump(node))
    return go(ast.parse(expr.replace("^", "**"), mode="eval").body)


def lean(expr: str) -> str:
    for name in DEFS:
        expr = expr.replace(name, f"({name} g)")
    return expr


def witness(a, m, strict=True):
    d = len(a) - 1
    coeff = [sum(a[j]*comb(i,j)/comb(d,j)/m**j for j in range(i+1)) for i in range(d+1)]
    floor = min(coeff) / 2 if strict else 0
    if min(coeff) < 0 or (strict and floor == 0):
        raise ValueError(f"Needs subdivision or degree elevation: {coeff}")
    terms = [str(floor)] if floor else []
    for i, c in enumerate(coeff):
        if c == floor:
            continue
        factors = [str((c-floor)*comb(d,i)*m**i)]
        for base, exp in (("g", i), (f"(1-{m}*g)", d-i)):
            if exp:
                factors.append(base if exp == 1 else f"{base}^{exp}")
        terms.append("*".join(factors))
    return " +\n      ".join(terms) or "0"


def proof(name: str, m: int, lo: str, hi: str) -> str:
    rhs = witness(polynomial(f"({hi})-({lo})"), m)
    used = [key for key in DEFS if key in hi or key in lo]
    unfold = ("    unfold " + " ".join(used) + "\n") if used else ""
    return f"""theorem {name} (g : ℝ) (hg : 0 ≤ g) (hu : g ≤ 1/{m}) :
    {lean(lo)} < {lean(hi)} := by
  have hw : 0 ≤ 1-{m}*g := by linarith
  apply sub_pos.mp
  rw [show ({lean(hi)}) - ({lean(lo)}) =
      {rhs} by
{unfold}    ring]
  positivity
"""


def generate() -> str:
    head = """module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! Bernstein witnesses for the parameter comparisons in Appendix B.1.
Regenerate with python3 -B tools/bernstein.py. Each displayed identity
and each sign condition is proved in Lean. -/

@[expose] public section
namespace FixT.Bernstein
noncomputable section
"""
    defs = "".join(f"def {n} (g : ℝ) := {f}\n" for n, f in DEFS.items())
    return head + "\n" + defs + "\n" + "\n".join(proof(*case) for case in CASES) + "\nend\nend FixT.Bernstein\n"


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="check checked-in witnesses")
    args = parser.parse_args()
    result = generate()
    if args.check:
        if result != OUTPUT.read_text(encoding="utf-8"):
            raise SystemExit("Generated Lean file differs")
    else:
        OUTPUT.write_text(result, encoding="utf-8")
