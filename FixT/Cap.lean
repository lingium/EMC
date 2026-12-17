module

public import FixT.BiasRows

/-! The two secant comparisons of Appendix B.2, separated from the
numerical values of the ten coefficients. -/

@[expose] public section
namespace FixT.Cap
noncomputable section

structure Form where
  t : ℝ
  a : ℝ
  b : ℝ
  y : ℝ
  aa : ℝ
  bb : ℝ
  yy : ℝ
  ab : ℝ
  ay : ℝ
  by' : ℝ

def Form.atPoint (P : Form) (a b y : ℝ) :=
  P.t + P.a*a + P.b*b + P.y*y + P.aa*a^2 + P.bb*b^2 + P.yy*y^2 +
    P.ab*a*b + P.ay*a*y + P.by'*b*y

structure Line where
  k : ℝ
  l : ℝ
  q : ℝ

def Line.value (L : Line) (u : ℝ) := L.k + L.l*u + L.q*u^2

structure Safe (L : Line) (s a b c : ℝ) : Prop where
  left : a < L.k
  mid : b < L.k + L.l*s/2
  right : c < L.k + L.l*s + L.q*s*s

theorem Safe.positive {L : Line} {s a b c u : ℝ} (h : Safe L s a b c)
    (ha : 0 < a) (hm : b^2 < a*c)
    (hs : 0 < s) (hu : 0 ≤ u) (hu' : u ≤ s) : 0 < L.value u := by
  have hl := mul_lt_mul_of_pos_right h.left ha
  have hc := mul_lt_mul_of_pos_right h.right ha
  have hb := mul_lt_mul_of_pos_right h.mid ha
  have he : a*(a*(s-u)^2 + 2*b*(s-u)*u + c*u^2) =
      (a*(s-u)+b*u)^2 + (a*c-b^2)*u^2 := by ring
  have hp : 0 < a*(a*(s-u)^2 + 2*b*(s-u)*u + c*u^2) := by
    rw [he]
    rcases hu.eq_or_lt with hu | hu
    · subst u; simp; positivity
    · have := sub_pos.mpr hm
      positivity
  apply pos_of_mul_pos_right (a := a*s^2) _ (by positivity)
  unfold Line.value
  linarith only [hp, mul_le_mul_of_nonneg_right hl.le (sq_nonneg (s-u)),
    mul_le_mul_of_nonneg_right hc.le (sq_nonneg u),
    mul_le_mul_of_nonneg_right hb.le (mul_nonneg (sub_nonneg.mpr hu') hu)]

def z (g : ℝ) := 2/3 - g/2
def cut (g : ℝ) := 1/2 + 3*g/4
def Form.Uy (P : Form) := P.a + P.y
def Form.Uyy (P : Form) := P.aa + P.yy + P.ay
def Form.Uyb (P : Form) (g : ℝ) := P.ab + P.by' + g*(2*P.aa + P.ay)

def Form.topLine (P : Form) (g y : ℝ) : Line :=
  ⟨P.t + P.Uy*y + P.Uyy*y*y, P.b+g*P.a+P.Uyb g*y, P.bb+g*P.ab+g*g*P.aa⟩

def Form.bottomLine (P : Form) (g : ℝ) : Line :=
  let l := cut g
  ⟨P.t+P.a/2+P.aa/4+(P.y+P.ay/2)*l/4+P.yy*l*l/16,
   P.b+P.ab/2-(P.y+P.ay/2)*l+P.by'*l/4-P.yy*l*l/2, P.bb+P.yy*l*l-P.by'*l⟩

structure Checks (P : Form) (g ah yh y₀ : ℝ) : Prop where
  aa : 0 < -2*P.aa
  ab : 0 < P.ab + g*P.aa
  a₀ : 0 < P.a + (ah+yh)*P.aa
  ah' : 0 < P.a + (ah+yh)*P.aa + yh*P.ay
  yy : 0 < -2*P.yy
  yb : 0 < -(P.Uyb g)
  yStart : 0 < P.Uy + P.Uyb g*z g*(1-y₀) + 2*y₀*P.Uyy
  yEnd : 0 < P.Uy + P.Uyb g*z g*(1-yh) + (yh+y₀)*P.Uyy
  top : Safe (P.topLine g y₀) (z g*(1-y₀)) (26/1000) (-24/1000) (26/1000)

variable {P : Form} {g ah yh y₀ a a' b y : ℝ}

theorem Checks.decrease (h : Checks P g ah yh y₀)
    (ha : a ≤ ah) (hb : 0 ≤ b) (hy : 0 ≤ y) (hy' : y ≤ yh)
    (ha' : a' ≤ a) (hm : a' ≤ yh+g*b) : P.atPoint a' b y ≤ P.atPoint a b y := by
  have he : 0 ≤ P.a + (a+a')*P.aa + b*P.ab + y*P.ay := by
    have h₁ : 0 ≤ P.a + (ah+yh)*P.aa + y*P.ay := by
      rcases le_total 0 P.ay with hp | hp
      · linarith only [h.a₀,mul_nonneg hy hp]
      linarith only [h.ah',mul_le_mul_of_nonpos_right hy' hp]
    have h₂ := mul_le_mul_of_nonpos_right (add_le_add ha hm) (show P.aa ≤ 0 by linarith [h.aa])
    linarith only [h₁,h₂,mul_nonneg hb h.ab.le]
  unfold Form.atPoint
  linarith only [mul_nonneg (sub_nonneg.mpr ha') he]

theorem Checks.top_pos (h : Checks P g ah yh y₀)
    (hz : 0 < z g) (hy₀ : y₀ < 1) (hb : 0 ≤ b) (hb' : b ≤ z g*(1-y₀)) :
    0 < P.atPoint (y₀+g*b) b y₀ := by
  have hp := h.top.positive (by norm_num) (by norm_num)
    (mul_pos hz (sub_pos.mpr hy₀)) hb hb'
  unfold Form.topLine Line.value Form.Uy Form.Uyy Form.Uyb at hp
  dsimp only at hp
  unfold Form.atPoint
  linarith only [hp]

theorem Checks.cap (h : Checks P g ah yh y₀)
    (hz : 0 < z g) (hy₀ : y₀ < 1) (ha : a ≤ ah) (hb : 0 ≤ b)
    (hy : 0 ≤ y) (hy' : y ≤ yh) (ha' : y+g*b ≤ a) (hb' : b ≤ z g*(1-y)) (ht : y₀ ≤ y) :
    0 < P.atPoint a b y := by
  have hp := h.top_pos hz hy₀ hb (hb'.trans (mul_le_mul_of_nonneg_left (by linarith) hz.le))
  have hs : 0 ≤ P.Uy + P.Uyb g*b + (y+y₀)*P.Uyy := by
    have h₁ := mul_le_mul_of_nonpos_left hb' (by linarith only [h.yb] : P.Uyb g ≤ 0)
    rcases le_total (P.Uyb g*z g) P.Uyy with he | he
    · linarith only [h₁,h.yStart,mul_nonneg (sub_nonneg.mpr ht) (sub_nonneg.mpr he)]
    · linarith only [h₁,h.yEnd,mul_nonneg (sub_nonneg.mpr hy') (sub_nonneg.mpr he)]
  apply lt_of_lt_of_le _ (h.decrease ha hb hy hy' ha' (by linarith))
  unfold Form.Uy Form.Uyy Form.Uyb at hs
  unfold Form.atPoint at hp ⊢
  linarith only [hp,mul_nonneg (sub_nonneg.mpr ht) hs]

theorem Checks.midpoint (h : Checks P g ah yh y₀)
    {u v : ℝ} (hu : u ≤ y) (hv : y ≤ v)
    (hl : 0 < P.atPoint a b u) (hr : 0 < P.atPoint a b v) :
    0 < P.atPoint a b y := by
  have hneg : P.yy ≤ 0 := by linarith [h.yy]
  rcases le_total 0 (P.y + a*P.ay + b*P.by' + (y+u)*P.yy) with he | he
  · unfold Form.atPoint at hl ⊢
    linarith only [hl,mul_nonneg (sub_nonneg.mpr hu) he]
  · have he' : P.y + a*P.ay + b*P.by' + (v+y)*P.yy ≤ 0 := by
      linarith only [he,mul_le_mul_of_nonpos_right (hu.trans hv) hneg]
    unfold Form.atPoint at hr ⊢
    linarith only [hr,mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hv) he']

theorem Checks.half (h : Checks P g (8/10) (64/100) (3/10))
    (hl : Safe (P.bottomLine g) (1/3) (1/10) (-13/100) (22/100))
    (hg : 0 ≤ g) (hg' : g ≤ 1/4) (ha : a ≤ 8/10) (hb : 0 ≤ b) (hb' : b ≤ 1/3)
    (hy : 0 ≤ y) (hy' : y ≤ 3/10) (hm : cut g*(1/4-b) ≤ y) (ht : 1/2 ≤ a) :
    0 < P.atPoint a b y := by
  have hgb := mul_le_mul hg' hb' hb (by norm_num)
  have hg₀ := mul_nonneg hg hb
  refine lt_of_lt_of_le (h.midpoint hm hy' ?_ ?_) (h.decrease ha hb hy (by linarith) ht (by linarith))
  · have he := hl.positive (by norm_num) (by norm_num) (by norm_num) hb hb'
    unfold Form.bottomLine Line.value at he
    dsimp only at he
    unfold Form.atPoint
    linarith only [he]
  · have hp := h.top_pos (by unfold z; linarith) (by norm_num) hb (by unfold z; linarith)
    exact hp.trans_le (h.decrease (by norm_num) hb (by norm_num) (by norm_num)
      (by linarith) (by linarith))

end
end FixT.Cap
