"""Degree-four fixed-point models with an integer Chebyshev witness."""
from enclosure import Row, D, Q
from trunc_weighted import Model


def tight(a, b):
    r = a.r*b.r + a.r*sum(map(abs,b.p)) + b.r*sum(map(abs,a.p))
    prod = [0]*9
    for i,u in enumerate(a.p):
        for j,v in enumerate(b.p):
            prod[i+j] += u*v
    tail = [0]*4
    for k in range(8,4,-1):
        v = round(Q(prod[k],16))
        tail[k-5] = v
        prod[k] -= 16*v
        prod[k-2] += 20*v
        prod[k-4] -= 5*v
        r += abs(v)
    p = tuple(round(Q(x,D)) for x in prod[:5])
    r += sum(abs(x-D*y) for x,y in zip(prod,p)) + sum(map(abs,prod[5:]))
    return Row(p,(r+D-1)//D),tail


class TightModel(Model):
    def op(self, op, a, b, unary=False):
        if op != "*":
            return super().op(op, a, b, unary)
        row, tail = tight(a.row, b.row)
        if not any(tail):
            return super().op(op, a, b)
        data = "⟨"+",".join(map(str,tail))+"⟩"
        proof = f"Row.Holds.tight hx {a.name} {b.name} {row.lean()} {data} (by decide +kernel)"
        return self.row((op,a.idx,b.idx),row,proof)
