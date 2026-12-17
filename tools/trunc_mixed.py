"""Untrusted input rows and reciprocal witnesses for the mixed angular bound."""
from argparse import ArgumentParser
from pathlib import Path
from fractions import Fraction as Q
from enclosure import D, Row
from bias import bias_rows
from trunc_weighted import Model


class InvModel(Model):
    def literal(self,raw):
        a=Row.interval(Q(raw),Q(raw))
        return self.row(('literal',raw),a,
            f"Row.Holds.const X ({raw}) {a.p[0]} {a.r} (by norm_num [scale])")

    def inverse(self,x):
        a=x.row
        if a.lower()<=0:
            raise ValueError(a)
        co=[Q(D,a.p[0])]
        for j in range(1,5):
            co.append(-sum(co[j-i]*a.p[i] for i in range(1,j+1))/a.p[0])
        poly=tuple(round(c*D) for c in co)
        prod=[0]*9
        for i,c in enumerate(a.p):
            for j,d in enumerate(poly):
                prod[i+j]+=c*d
        prod[0]-=D*D
        res=sum(map(abs,prod))+a.r*sum(map(abs,poly))
        lower=round(6*D*a.lower())
        row=Row(poly,(6*res+lower-1)//lower)
        return self.row(('inverse',x.idx),row,
                        f'Row.Holds.inverse hx {x.name} {row.lean()} (by decide +kernel)')


class Data:
    def __init__(self):
        self.model=M=InvModel()
        q=M.const
        self.q=q
        g,_,c,C=[M.input('h'+k,v) for k,v in zip(('g','b','c','C'),bias_rows(7))]
        self.g,self.c,self.C=g,c,C
        err=M.input('he',Row.interval(Q('.11'),Q('.13')))
        self.R=q('.5')-g/6+err*g**2
        self.rho=g*self.R
        self.eps=g*self.rho
        self.U=1-q('.9')*self.eps
        self.V=C+(1-C)*self.eps
        self.u=1-g
        self.Q=1+g
        self.ui=M.inverse(self.U)
        self.bi=(1+C)*M.inverse(1-self.eps)
        self.bu=(1+C)*self.ui
        hi=M.inverse(1+q('1.21')*g)
        self.eta=(1-q('1.21')*g)*hi
        self.om=q('2.2')*hi
        self.alpha=q('.4')*self.om
        self.l=(1-q('1.45')*g)*q('.4')
        self.li=M.inverse(self.l)
        self.h=q('.4')*self.om*(1-q('1.1')*self.l)
        self.di=M.inverse(1+g*(1-g)/2-q('.62')*self.U)
        self.ci=M.inverse(1+C*g**2)
        self.n=q('.25')-q('.37')*g
        self.gl=1-g/2+M.literal('30/100')*g**2
        self.gh=1-g/2+g**2/3

    def rad(self,y):
        return self.q('.171')+self.model.literal('18/10')*self.g+self.q('.63')*(1-y)

    def phi(self,y,r,a,n,divide=False,curve=False):
        g,b,C=self.g,self.c,self.C
        q=self.q
        s,k=q('.4'),q('.62')
        u,l,li=self.u,self.l,self.li
        e=1-a
        ba=b*(1-self.eps*e)
        m=(q('1.8')-2*r)*s
        rp=r-self.alpha*k*a
        B=m*self.eta+rp*self.om-u*s*self.bu/2
        e1=(r-m*g*li)*2*self.alpha+g*(self.alpha*li)**2*k*a
        e2=g**2*self.Q**2*e*self.ui*self.di/16+(1-b)*k*a**2
        R2=g*self.V+(self.R**2-u*self.R*self.eps-g*self.eps**2)*e-u*C*self.R
        if divide:
            return (m**2-B*2*s*self.R*self.ui+(B**2-m**2)*ba+
                    e1*g*self.Q**2*self.ui*self.di/16+q('.16')*self.ui**2*R2+
                    self.h*b*(1-g*g)*n/2)
        X=(rp**2+m**2*g-B*2*s*self.rho*e*self.ui+((B**2-m**2)*g+r**2-rp**2)*ba+
           e1*e2+g*q('.16')*e*self.ui**2*R2)
        Y=((B-m)*l+r-rp)*2*b*self.U +1+q('.16')*(q('841/400')*g+u-g*g)-2*self.h*(1-b)
        L=(1-g*g)*(g/4+(1-g*g)*C*a*self.ci)
        v=X+Y*y+2*self.h*b*L*n
        if not curve:
            return v
        Dr=q('.63')
        Dm=q('-.504')
        Db=Dm*self.eta+Dr*self.om
        De=(Dr-Dm*g*li)*2*self.alpha
        Dy=(Db-Dm)*l*2*b*self.U
        D1=(2*rp*Dr+2*m*Dm*g-Db*2*s*self.rho*e*self.ui+
            ((2*B*Db-2*m*Dm)*g+2*r*Dr-2*rp*Dr)*ba+De*e2)
        D2=Dr**2+Dm**2*g+(Db**2-Dm**2)*g*ba
        return v*self.bi,(D1+Dy*y-Y)*self.bi,(D2-Dy)*self.bi

    def curve(self,y,a,n):
        return self.phi(y,self.rad(y),a,n,curve=True)

    def product(self,y,z,t,w):
        R=y+self.rad(y)
        u=R-(1+self.g)
        h=self.q('.37')
        k=self.q('.7')-self.model.literal('96/10')*self.g**2
        T=k*(y-self.model.literal('62/100'))
        P=R**2+y*(R-(1+self.g))**2
        return P+T*z,-2*h*R-u**2-2*h*y*u-T*t-k*z,(1+y)*h**2+2*h*u+k*t-w,-(h**2)

    def diffpoly(self,U,V,shift):
        q=self.q
        a=shift*self.gl-q('.025')*self.gh
        b=self.gl
        d=1-2*a/3+a**2/6
        e=-2*b/3+a*b/3
        f=b**2/6
        u=1+a/3
        v=b/3
        A,B,C,D=U
        p,r,s,t=V
        return (A*u-p*d,B*u+A*v-(r*d+p*e),C*u+B*v-(s*d+r*e+p*f),
                D*u+C*v-(t*d+s*e+r*f), D*v-(t*e+s*f), -(t*f))

    def checks(self,case):
        q,g,m=self.q,self.g,self.model
        scale=q('.405')
        if case=='chord':
            d=self.alpha*q('.62')
            e=d*self.om
            change=g*(self.alpha*self.li)**2*q('.62')
            v=self.c*(1-self.eps*(1-q(0)))
            a2=g**2*self.Q**2*(1-q(0))*self.ui*self.di/16+(1-self.c)*q('.62')*q(0)**2
            cubic=(e**2*g-d**2)*self.c*self.eps+change*(1-self.c)*q('.62')
            out=[]
            for a in (q(0),q('.1')):
                for r in (q('.155'),q('.67')):
                    m=(q('1.8')-2*r)*q('.4')
                    rp=r-self.alpha*q('.62')*q(0)
                    B=m*self.eta+rp*self.om-self.u*q('.4')*self.bu/2
                    e1=(r-m*g*self.li)*2*self.alpha+g*(self.alpha*self.li)**2*q('.62')*q(0)
                    quad=(d**2-e*2*q('.4')*self.rho*self.ui+(e**2*g-d**2)*v+
                          (2*r*d-2*B*e*g)*self.c*self.eps+e1*(1-self.c)*q('.62')-change*a2+
                          g*q('.16')*self.ui**2*(self.R**2-self.u*self.R*self.eps-g*self.eps**2))
                    out.append(quad+(q('.1')+a)*cubic)
            return out
        if case=='low':
            out=[]
            for a in (q(0),q('.1')):
                for y in (q(0),q('.62')):
                    r=q('.43')
                    if a is q(0) and y is q(0):
                        out.append(-self.phi(y,r,a,self.n,divide=True))
                    else:
                        x=(-y)/2
                        out.append((r+y)**2*(1+x/3)**2-self.phi(y,r,a,self.n)*(1-2*x/3+x**2/6)**2)
            return out
        if case=='diff':
            v=self.curve(q('1.025'),q(0),q(0))
            w=self.curve(q('1.025'),q('.1'),q(0))
            a,b,c=(x-y for x,y in zip(v,w))
            return [a,a+scale*b/2,a+scale*b+scale**2*c]
        if case=='base':
            y=q('1.025')
            z=m.literal('45/100')*(m.literal('78/1000')-m.literal('45/100')*g+m.literal('52/10')*g**2+(1+21*g)*(y-1)/4)
            P=self.product(y,z,m.literal('45/100')*(1+21*g)/4,q('1.6')*g*self.n)
            a,b,c,d,e,_=self.diffpoly(P,(*self.curve(y,q(0),q(0)),q(0)),q(0))
            return [a,a+scale*b/4,a+scale*b/2+scale**2*c/6,
                    a+3*scale*b/4+scale**2*c/2+scale**3*d/4,
                    a+scale*b+scale**2*c+scale**3*d+scale**4*e]
        y=q('.95')
        P=self.product(y,q('.125'),q(0),q(0))
        k=3+70*g
        A,B,C=self.curve(y,q(0),self.n)
        U,V,W=self.curve(y,q('.1'),self.n)
        a,b,c,d,e,f=self.diffpoly(P,(U,V+(U-A)*k,W+(V-B)*k,(W-C)*k),q('.075'))
        u=c+q('.33')*d
        return [-d,e+q('.33')*f,e-q('.075')*f,a-q('.0009')*u,q('.06')*u+b,q('.06')*u-b]


def theorem(case):
    d=Data()
    goals=d.checks(case)
    m=d.model
    goal={'chord':'(data s).cert','low':'lowTests (data s)','base':'checkB (data s).coeffB',
          'diff':'checkDiff (data s).gapDiff','high':'checkV (data s).coeffV'}[case]
    steps=m.needed(goals)
    proofs=[]
    for i,e in enumerate(goals):
        if case=='base' and i==0:
            proofs.append(f'Row.Holds.curved_positive hx {e.name} (by decide +kernel)')
        else:
            proofs.append(m.positive(e))
    results=',\n    '.join(proofs)
    return f"""
set_option maxRecDepth 8192 in
set_option maxHeartbeats 32000000 in
theorem certify_{case} {{s : ℕ}} (hs : 7 ≤ s) : {goal} := by
  let X := 14*p s-1
  obtain ⟨hx,hg,_,hc,hC,_⟩ := bias7 (by omega : 4 ≤ s) (g_range hs).2
  obtain ⟨hl,hu⟩ := remainder_bounds hs
  have he : Row.Holds X (remainder s) ⟨100800000000000,0,0,0,0,8400000000000⟩ := by
    apply Row.Holds.range <;> norm_num [scale] <;> linarith
{steps}
  exact ⟨{results}⟩
"""


def produce():
    return """module

public import FixT.TruncMiddle

/-! Witnesses for the two variance ranges in Appendix C.4.
Every product, reciprocal and terminal inequality is checked in Lean.
Generated by tools/trunc_mixed.py. -/

@[expose] public section
namespace FixT.Trunc.Many
open FixT.Enclosure
""" + ''.join(theorem(case) for case in ('low','diff','base','high','chord')) + """
end FixT.Trunc.Many
"""


if __name__=='__main__':
    parser=ArgumentParser(description=__doc__)
    parser.add_argument('--check',action='store_true')
    file=Path(__file__).resolve().parents[1]/'FixT'/'TruncMixedRows.lean'
    if parser.parse_args().check:
        if produce()!=file.read_text(encoding='utf-8'):
            raise SystemExit('Mixed certificate mismatch')
    else:
        file.write_text(produce(),encoding='utf-8')
