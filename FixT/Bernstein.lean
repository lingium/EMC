module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! Bernstein witnesses for the parameter comparisons in Appendix B.1.
Regenerate with python3 -B tools/bernstein.py. Each displayed identity
and each sign condition is proved in Lean. -/

@[expose] public section
namespace FixT.Bernstein
noncomputable section

def Clo (g : ℝ) := 271828/100000*(1-g/2-g^2/24-27/1000*g^3)-1
def Chi (g : ℝ) := 271829/100000*(1-g/2-g^2/24-2/100*g^3)-1
def blo (g : ℝ) := 36787/100000*(1+g/2-5*g^2/24)
def bhi (g : ℝ) := 36788/100000*(1+g/2-182/1000*g^2)
def lineLo (g : ℝ) := 1717/1000-1395/1000*g
def lineHi (g : ℝ) := 1723/1000-1395/1000*g

theorem odds_lower (g : ℝ) (hg : 0 ≤ g) (hu : g ≤ 1/4) :
    (lineLo g) < (Clo g) := by
  have hw : 0 ≤ 1-4*g := by linarith
  apply sub_pos.mp
  rw [show ((Clo g)) - ((lineLo g)) =
      2/3125 +
      2/3125*(1-4*g)^3 +
      2177/50000*g*(1-4*g)^2 +
      122603/600000*g^2*(1-4*g) +
      6620983/75000000*g^3 by
    unfold Clo lineLo
    ring]
  positivity

theorem odds_upper (g : ℝ) (hg : 0 ≤ g) (hu : g ≤ 1/4) :
    (Chi g) < (lineHi g) := by
  have hw : 0 ≤ 1-4*g := by linarith
  apply sub_pos.mp
  rw [show ((lineHi g)) - ((Chi g)) =
      25201/46080000 +
      959179/230400000*(1-4*g)^3 +
      270763/19200000*g*(1-4*g)^2 +
      25201/960000*g^2*(1-4*g) +
      18015547/90000000*g^3 by
    unfold Chi lineHi
    ring]
  positivity

theorem odds_sloped (g : ℝ) (hg : 0 ≤ g) (hu : g ≤ 1/4) :
    (Chi g) < 172/100-135/100*g := by
  have hw : 0 ≤ 1-4*g := by linarith
  apply sub_pos.mp
  rw [show (172/100-135/100*g) - ((Chi g)) =
      171/200000 +
      171/200000*(1-4*g)^3 +
      3881/200000*g*(1-4*g)^2 +
      545909/2400000*g^2*(1-4*g) +
      2656703/3750000*g^3 by
    unfold Chi
    ring]
  positivity

theorem mass_upper (g : ℝ) (hg : 0 ≤ g) (hu : g ≤ 1/4) :
    244/100*(bhi g) < 1 := by
  have hw : 0 ≤ 1-4*g := by linarith
  apply sub_pos.mp
  rw [show (1) - (244/100*(bhi g)) =
      1899547/10000000000 +
      1021828453/10000000000*(1-4*g)^2 +
      460811453/1250000000*g*(1-4*g) +
      1899547/625000000*g^2 by
    unfold bhi
    ring]
  positivity

theorem scaled_lower (g : ℝ) (hg : 0 ≤ g) (hu : g ≤ 1/4) :
    5/3 < (1+g)*(lineLo g) := by
  have hw : 0 ≤ 1-4*g := by linarith
  apply sub_pos.mp
  rw [show ((1+g)*(lineLo g)) - (5/3) =
      419/19200 +
      2737/96000*(1-4*g)^2 +
      6601/12000*g*(1-4*g) +
      419/1200*g^2 by
    unfold lineLo
    ring]
  positivity

theorem scaled_upper (g : ℝ) (hg : 0 ≤ g) (hu : g ≤ 1/4) :
    (1+g)*(1+(Chi g)) < 3 := by
  have hw : 0 ≤ 1-4*g := by linarith
  apply sub_pos.mp
  rw [show (3) - ((1+g)*(1+(Chi g))) =
      7061903/384000000 +
      101114737/384000000*(1-4*g)^4 +
      68495257/24000000*g*(1-4*g)^3 +
      15662027/1500000*g^2*(1-4*g)^2 +
      847064953/60000000*g^3*(1-4*g) +
      7061903/1500000*g^4 by
    unfold Chi
    ring]
  positivity

theorem curvature (g : ℝ) (hg : 0 ≤ g) (hu : g ≤ 1/4) :
    g/6 < 4/100+11/100*g^2 := by
  have hw : 0 ≤ 1-4*g := by linarith
  apply sub_pos.mp
  rw [show (4/100+11/100*g^2) - (g/6) =
      1/384 +
      359/9600*(1-4*g)^2 +
      53/400*g*(1-4*g) +
      1/24*g^2 by
    ring]
  positivity

theorem odds_product (g : ℝ) (hg : 0 ≤ g) (hu : g ≤ 1/4) :
    g*(Chi g) < 28/100*(1+g) := by
  have hw : 0 ≤ 1-4*g := by linarith
  apply sub_pos.mp
  rw [show (28/100*(1+g)) - (g*(Chi g)) =
      7061903/1920000000 +
      530538097/1920000000*(1-4*g)^4 +
      357943297/120000000*g*(1-4*g)^3 +
      212531397/20000000*g^2*(1-4*g)^2 +
      761214901/60000000*g^3*(1-4*g) +
      7061903/7500000*g^4 by
    unfold Chi
    ring]
  positivity

theorem odds_floor (g : ℝ) (hg : 0 ≤ g) (hu : g ≤ 1/4) :
    137/100 < (Clo g) := by
  have hw : 0 ≤ 1-4*g := by linarith
  apply sub_pos.mp
  rw [show ((Clo g)) - (137/100) =
      1292983/9600000000 +
      3342195017/9600000000*(1-4*g)^3 +
      2254883017/800000000*g*(1-4*g)^2 +
      3434756051/600000000*g^2*(1-4*g) +
      1292983/150000000*g^3 by
    unfold Clo
    ring]
  positivity

theorem scaled_product (g : ℝ) (hg : 0 ≤ g) (hu : g ≤ 1/4) :
    g*(1+g)*(Chi g) < 1 := by
  have hw : 0 ≤ 1-4*g := by linarith
  apply sub_pos.mp
  rw [show (1) - (g*(1+g)*(Chi g)) =
      439061903/1536000000 +
      1096938097/1536000000*(1-4*g)^5 +
      38598937/3072000*g*(1-4*g)^4 +
      829560961/9600000*g^2*(1-4*g)^3 +
      115705747/400000*g^3*(1-4*g)^2 +
      28136445923/60000000*g^4*(1-4*g) +
      439061903/1500000*g^5 by
    unfold Chi
    ring]
  positivity

theorem mixture (g : ℝ) (hg : 0 ≤ g) (hu : g ≤ 1/4) :
    7/10*(1-(blo g))+3/10*(Chi g) < 1 := by
  have hw : 0 ≤ 1-4*g := by linarith
  apply sub_pos.mp
  rw [show (1) - (7/10*(1-(blo g))+3/10*(Chi g)) =
      21011/1000000 +
      21011/1000000*(1-4*g)^3 +
      78863/100000*g*(1-4*g)^2 +
      12674023/2400000*g^2*(1-4*g) +
      1479945811/150000000*g^3 by
    unfold Chi blo
    ring]
  positivity

theorem section_bound (g : ℝ) (hg : 0 ≤ g) (hu : g ≤ 1/4) :
    (1/2+3*g/4)*(Chi g) < 1 := by
  have hw : 0 ≤ 1-4*g := by linarith
  apply sub_pos.mp
  rw [show (1) - ((1/2+3*g/4)*(Chi g)) =
      221680933/7680000000 +
      860085467/7680000000*(1-4*g)^4 +
      567695867/480000000*g*(1-4*g)^3 +
      1084156351/240000000*g^2*(1-4*g)^2 +
      652048269/80000000*g^3*(1-4*g) +
      221680933/30000000*g^4 by
    unfold Chi
    ring]
  positivity

theorem variance_margin (g : ℝ) (hg : 0 ≤ g) (hu : g ≤ 1/3) :
    19/1000+g*(122/100-185/100*g)^2 < (1-g^2)*(1-g/5)/5 := by
  have hw : 0 ≤ 1-3*g := by linarith
  apply sub_pos.mp
  rw [show ((1-g^2)*(1-g/5)/5) - (19/1000+g*(122/100-185/100*g)^2) =
      17/30000 +
      5413/30000*(1-3*g)^3 +
      191/2000*g*(1-3*g)^2 +
      153/10000*g^2*(1-3*g) +
      1689/2500*g^3 by
    ring]
  positivity

theorem middle_margin (g : ℝ) (hg : 0 ≤ g) (hu : g ≤ 1/3) :
    (1-g*(2/3-g/2))*(633/1000-15/100*g) < 2/3-g/2 := by
  have hw : 0 ≤ 1-3*g := by linarith
  apply sub_pos.mp
  rw [show (2/3-g/2) - ((1-g*(2/3-g/2))*(633/1000-15/100*g)) =
      17/2400 +
      319/12000*(1-3*g)^3 +
      249/800*g*(1-3*g)^2 +
      2933/4000*g^2*(1-3*g) +
      153/800*g^3 by
    ring]
  positivity

theorem reciprocal_lower (g : ℝ) (hg : 0 ≤ g) (hu : g ≤ 1/4) :
    18/100-2/100-1/6-(1/10+7/576)*g-(7*2/100+18/100)/24*g^2-2/100*18/100*g^3 < 0 := by
  have hw : 0 ≤ 1-4*g := by linarith
  apply sub_pos.mp
  rw [show (0) - (18/100-2/100-1/6-(1/10+7/576)*g-(7*2/100+18/100)/24*g^2-2/100*18/100*g^3) =
      1/300 +
      1/300*(1-4*g)^3 +
      2191/14400*g*(1-4*g)^2 +
      1927/1800*g^2*(1-4*g) +
      11614/5625*g^3 by
    ring]
  positivity

theorem reciprocal_upper (g : ℝ) (hg : 0 ≤ g) (hu : g ≤ 1/4) :
    0 < 24/100-27/1000-1/6-((27/1000+24/100)/2+7/576)*g-(7*27/1000+24/100)/24*g^2-27/1000*24/100*g^3 := by
  have hw : 0 ≤ 1-4*g := by linarith
  apply sub_pos.mp
  rw [show (24/100-27/1000-1/6-((27/1000+24/100)/2+7/576)*g-(7*27/1000+24/100)/24*g^2-27/1000*24/100*g^3) - (0) =
      250609/57600000 +
      2418191/57600000*(1-4*g)^3 +
      5157173/14400000*g*(1-4*g)^2 +
      2995423/3600000*g^2*(1-4*g) +
      250609/900000*g^3 by
    ring]
  positivity

theorem rho_remainder (g : ℝ) (hg : 0 ≤ g) (hu : g ≤ 1/4) :
    0 < 6/100-g/4+g^2/10 := by
  have hw : 0 ≤ 1-4*g := by linarith
  apply sub_pos.mp
  rw [show (6/100-g/4+g^2/10) - (0) =
      3/1600 +
      93/1600*(1-4*g)^2 +
      43/200*g*(1-4*g) +
      3/100*g^2 by
    ring]
  positivity

end
end FixT.Bernstein
