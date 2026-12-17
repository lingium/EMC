"""Untrusted fixed-point witnesses for FixT.Enclosure, using integers only."""
from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction as Q

D = 840_000_000_000_000


@dataclass(frozen=True)
class Row:
    p: tuple[int, ...]
    r: int = 0

    @staticmethod
    def interval(lo, hi):
        mid = round(D*(lo+hi)/2)
        r = max(Q(mid)-D*lo, D*hi-mid)
        return Row((mid, 0, 0, 0, 0), -((-r)//1))

    def __neg__(self):
        return Row(tuple(-x for x in self.p), self.r)

    def __add__(self, b):
        return Row(tuple(x+y for x, y in zip(self.p, b.p)), self.r+b.r)

    def __mul__(self, b):
        a = [0]*9
        for i, u in enumerate(self.p):
            for j, v in enumerate(b.p):
                a[i+j] += u*v
        p = tuple(round(Q(x, D)) for x in a[:5])
        r = self.r*b.r + self.r*sum(map(abs, b.p)) + b.r*sum(map(abs, self.p))
        r += sum(abs(x-D*y) for x, y in zip(a, p)) + sum(map(abs, a[5:]))
        return Row(p, (r+D-1)//D)

    def lower(self):
        a, b, c, d, e = self.p
        return Q(min(6*(a-b+c-d+e), 6*a-3*b+3*d-6*e, 6*a-2*c+6*e,
                     6*a+3*b-3*d-6*e, 6*(a+b+c+d+e))-6*self.r, 6*D)

    def lean(self):
        return "⟨"+",".join(map(str, (*self.p, self.r)))+"⟩"


def rational(x):
    if isinstance(x, float):
        raise TypeError("Use a rational or a decimal string")
    return Q(x)


def number(x):
    return f"({x})" if x < 0 else str(x)


@dataclass(eq=False)
class Expr:
    graph: Graph
    idx: int
    row: Row

    @property
    def name(self):
        return f"h{self.idx}"

    def __neg__(self):
        return self.graph.op("-", self, self.graph.const(0), unary=True)

    def __add__(self, b):
        return self.graph.op("+", self, self.graph.const(b))

    __radd__ = __add__

    def __sub__(self, b):
        return self.graph.op("-", self, self.graph.const(b))

    def __rsub__(self, b):
        return self.graph.const(b)-self

    def __mul__(self, b):
        return self.graph.op("*", self, self.graph.const(b))

    __rmul__ = __mul__

    def __truediv__(self, c):
        return self*(1/rational(c))

    def __pow__(self, n):
        if n == 0:
            return self.graph.const(1)
        if n == 1:
            return self
        if n < 0:
            raise ValueError(n)
        y = self**(n//2)
        return y*y*self if n % 2 else y*y


class Graph:
    """Each expression has a Lean proof. Shared expressions reuse the proof."""

    def __init__(self):
        self.nodes = {}
        self.lines = []

    def row(self, key, value, proof):
        if key not in self.nodes:
            e = Expr(self, len(self.nodes), value)
            self.nodes[key] = e
            self.lines.append(f"  have {e.name} := {proof}")
        return self.nodes[key]

    def input(self, name, value):
        return self.row(("input", name), value, name)

    def const(self, c):
        if isinstance(c, Expr):
            if c.graph is not self:
                raise ValueError("Mismatched variables")
            return c
        x = rational(c)
        a = Row.interval(x, x)
        proof = f"Row.Holds.const X ({number(x)}) {number(a.p[0])} {a.r} (by norm_num [scale])"
        return self.row(("constant", x), a, proof)

    def op(self, op, a, b, unary=False):
        if unary:
            return self.row(("neg", a.idx), -a.row, f"{a.name}.negate")
        if op == "+":
            r, proof = a.row+b.row, f"{a.name}.add {b.name}"
        elif op == "-":
            r, proof = a.row+-b.row, f"{a.name}.sub {b.name}"
        else:
            r = a.row*b.row
            proof = f"Row.Holds.mul hx {a.name} {b.name} {r.lean()} (by decide +kernel)"
        return self.row((op, a.idx, b.idx), r, proof)

    def positive(self, expr):
        if expr.row.lower() <= 0:
            raise ValueError(f"Insufficient lower bound {expr.row.lower()}")
        return f"Row.Holds.positive hx {expr.name} (by decide +kernel)"
