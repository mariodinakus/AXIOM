import Mathlib

namespace Axiom.Sprint11

-- Finite base table for the written local solubility proof. The final
-- disjunction states that a half-derivative is odd.
def Smooth8 (c : ℕ) (n : Fin 8) : Prop :=
  ∃ x y z w t : Fin 8,
    (x.val^2+y.val^2+z.val^2+w.val^2)%8=n.val ∧
    (x.val+3*y.val+4*z.val)%8=(c*t.val^2)%8 ∧
    (x.val%2 ≠ y.val%2 ∨ z.val%2=1 ∨ w.val%2=1)

theorem smooth8_one (n : Fin 8) (hn : n.val ≠ 0) : Smooth8 1 n := by
  fin_cases n
  · exact (hn rfl).elim
  · exact ⟨1,0,0,0,1,by decide,by decide,by decide⟩
  · exact ⟨1,0,0,1,1,by decide,by decide,by decide⟩
  · exact ⟨5,0,1,1,1,by decide,by decide,by decide⟩
  · exact ⟨1,1,1,1,0,by decide,by decide,by decide⟩
  · exact ⟨1,0,0,2,1,by decide,by decide,by decide⟩
  · exact ⟨5,0,1,2,1,by decide,by decide,by decide⟩
  · exact ⟨2,1,1,1,1,by decide,by decide,by decide⟩

theorem smooth8_two (n : Fin 8) (hn : n.val ≠ 0) : Smooth8 2 n := by
  fin_cases n
  · exact (hn rfl).elim
  · exact ⟨0,0,0,1,0,by decide,by decide,by decide⟩
  · exact ⟨4,0,1,1,0,by decide,by decide,by decide⟩
  · exact ⟨5,1,0,1,0,by decide,by decide,by decide⟩
  · exact ⟨1,1,1,1,0,by decide,by decide,by decide⟩
  · exact ⟨2,0,0,1,1,by decide,by decide,by decide⟩
  · exact ⟨6,0,1,1,1,by decide,by decide,by decide⟩
  · exact ⟨1,1,1,2,0,by decide,by decide,by decide⟩

def localQ (c t y z w : ℤ) : ℤ :=
  (c*t^2-3*y-4*z)^2+y^2+z^2+w^2

-- Algebra behind the bit-lifting argument, separated from modular induction.
theorem localQ_shift_y (c t y z w h : ℤ) :
    localQ c t (y+h) z w - localQ c t y z w =
      2*h*(y-3*(c*t^2-3*y-4*z))+10*h^2 := by
  unfold localQ
  ring

theorem localQ_shift_z (c t y z w h : ℤ) :
    localQ c t y (z+h) w - localQ c t y z w =
      2*h*(z-4*(c*t^2-3*y-4*z))+17*h^2 := by
  unfold localQ
  ring

theorem localQ_shift_w (c t y z w h : ℤ) :
    localQ c t y z (w+h) - localQ c t y z w = 2*h*w+h^2 := by
  unfold localQ
  ring

-- A341092: the recurrence and the necessary middle-pair inequality.
theorem pascal_middle_index (n j b c next : ℝ)
    (hb : 0 < b) (hj : 0 < j+1) (hc : c < 2*b)
    (hnext : next ≤ c) (hrec : (j+1)*next=(n-j)*b) :
    n < 3*j+2 := by
  have h₁ := mul_lt_mul_of_pos_left (hnext.trans_lt hc) hj
  rw [hrec] at h₁
  by_contra! h
  have h₂ := mul_le_mul_of_nonneg_right
    (show 2*(j+1) ≤ n-j by linarith) hb.le
  nlinarith

-- Recipient-specific EFX slack, the algebraic inequality for an existing good.
theorem append_slack_iff (own other new old : ℝ) :
    other+new-old ≤ own ↔ new ≤ (own-other)+old := by
  constructor <;> intro h <;> linarith

-- Four-party minimal-support AME array: pair-projection injectivity.
theorem array_pair_01 {F : Type*} [Field F] :
    Function.Injective (fun p : F × F => (p.1,p.2)) := by
  intro p q h
  exact h

theorem array_pair_02 {F : Type*} [Field F] :
    Function.Injective (fun p : F × F => (p.1,p.1+p.2)) := by
  rintro ⟨x,y⟩ ⟨u,v⟩ h
  have hx := congrArg Prod.fst h
  have hy := congrArg Prod.snd h
  change x = u at hx
  change x+y=u+v at hy
  subst u
  have he : y=v := add_left_cancel hy
  subst v
  rfl

theorem array_pair_03 {F : Type*} [Field F] (a : F) (ha : a ≠ 0) :
    Function.Injective (fun p : F × F => (p.1,p.1+a*p.2)) := by
  rintro ⟨x,y⟩ ⟨u,v⟩ h
  have hx := congrArg Prod.fst h
  have hy := congrArg Prod.snd h
  change x=u at hx
  change x+a*y=u+a*v at hy
  subst u
  have hmul : a*y=a*v := add_left_cancel hy
  have hz : a*(y-v)=0 := by rw [mul_sub,hmul,sub_self]
  have he : y=v := sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left ha)
  subst v
  rfl

theorem array_pair_12 {F : Type*} [Field F] :
    Function.Injective (fun p : F × F => (p.2,p.1+p.2)) := by
  rintro ⟨x,y⟩ ⟨u,v⟩ h
  have hy := congrArg Prod.fst h
  have hx := congrArg Prod.snd h
  change y=v at hy
  change x+y=u+v at hx
  subst v
  have he : x=u := add_right_cancel hx
  subst u
  rfl

theorem array_pair_13 {F : Type*} [Field F] (a : F) :
    Function.Injective (fun p : F × F => (p.2,p.1+a*p.2)) := by
  rintro ⟨x,y⟩ ⟨u,v⟩ h
  have hy := congrArg Prod.fst h
  have hx := congrArg Prod.snd h
  change y=v at hy
  change x+a*y=u+a*v at hx
  subst v
  have he : x=u := add_right_cancel hx
  subst u
  rfl

theorem array_pair_23 {F : Type*} [Field F] (a : F) (ha : a ≠ 1) :
    Function.Injective (fun p : F × F => (p.1+p.2,p.1+a*p.2)) := by
  rintro ⟨x,y⟩ ⟨u,v⟩ h
  have h₁ := congrArg Prod.fst h
  have h₂ := congrArg Prod.snd h
  change x+y=u+v at h₁
  change x+a*y=u+a*v at h₂
  have hz : (a-1)*(y-v)=0 := by
    calc
      (a-1)*(y-v) = (x+a*y-(x+y))-(u+a*v-(u+v)) := by ring
      _ = 0 := by rw [h₁,h₂]; ring
  have he : y=v := sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr ha))
  subst v
  have hx : x=u := add_right_cancel h₁
  subst u
  rfl

-- E06: two-step variable contraction, an inductive building block.
theorem variable_contraction_two (x y z D r s : ℝ)
    (hs : 0 ≤ s)
    (h₁ : y ≤ r*x+(1-r)*D)
    (h₂ : z ≤ s*y+(1-s)*D) :
    z ≤ D+s*r*(x-D) := by
  have h := mul_le_mul_of_nonneg_left h₁ hs
  calc
    z ≤ s*y+(1-s)*D := h₂
    _ ≤ s*(r*x+(1-r)*D)+(1-s)*D := by linarith only [h]
    _ = D+s*r*(x-D) := by ring

-- B04: invariant interval for a coordinate under aggregate competition.
theorem pressure_box (L x a p : ℝ) (hL : 0 ≤ L)
    (hx : L ≤ x) (hx1 : x ≤ 1) (ha : 0 ≤ a) (ha1 : a ≤ 1)
    (hp : 0 ≤ p) (hp1 : p ≤ 1-L) :
    L ≤ x+a*x*(1-x-p) ∧ x+a*x*(1-x-p) ≤ 1 := by
  have hx0 := hL.trans hx
  have ht : 0 ≤ 1-a*x := by nlinarith [mul_le_mul_of_nonneg_left hx1 ha]
  have hax := mul_nonneg ha hx0
  constructor
  · calc
      L ≤ L+(x-L)*(1-a*x)+a*x*(1-L-p) := by
        have h₁ := mul_nonneg (sub_nonneg.mpr hx) ht
        have h₂ := mul_nonneg hax (sub_nonneg.mpr hp1)
        linarith
      _ = x+a*x*(1-x-p) := by ring
  · calc
      x+a*x*(1-x-p) = 1-((1-x)*(1-a*x)+a*x*p) := by ring
      _ ≤ 1 := by
        have h₁ := mul_nonneg (sub_nonneg.mpr hx1) ht
        have h₂ := mul_nonneg hax hp
        linarith

-- M05: the two-state Markov model, including its exact error multiplier.
def twoState (a b x : ℝ) := (1-a)*x+b*(1-x)

theorem twoState_fixed (a b x : ℝ) :
    twoState a b x = x ↔ (a+b)*x=b := by
  unfold twoState
  constructor <;> intro h <;> linarith

theorem twoState_unique (a b x : ℝ) (h : a+b ≠ 0) :
    twoState a b x = x ↔ x=b/(a+b) := by
  rw [twoState_fixed, eq_div_iff h, mul_comm x]

theorem twoState_error (a b x y : ℝ) :
    twoState a b x-twoState a b y=(1-a-b)*(x-y) := by
  unfold twoState
  ring


-- Orthogonal integer change of variables with squared scale 26.
theorem sun_orthogonal_norm (x y z w : ℤ) :
    (x+3*y+4*z)^2+(-3*x+y+4*w)^2+(-4*x+z-3*w)^2+
      (-4*y+3*z+w)^2 = 26*(x^2+y^2+z^2+w^2) := by
  ring

theorem sun_inverse_norm (a b c d : ℤ) :
    (a-3*b-4*c)^2+(3*a+b-4*d)^2+(4*a+c+3*d)^2+
      (4*b-3*c+d)^2 = 26*(a^2+b^2+c^2+d^2) := by
  ring

theorem sun_inverse_linear (a b c d : ℤ) :
    (a-3*b-4*c)+3*(3*a+b-4*d)+4*(4*a+c+3*d)=26*a := by
  ring

-- The near-maximal linear form forces nonnegativity in the three
-- coordinates with nonzero coefficients; the fourth can change sign.
theorem sun_positive_cap (x y z w n a : ℝ)
    (hn : x^2+y^2+z^2+w^2=n)
    (ha : x+3*y+4*z=a) (ha0 : 0 ≤ a)
    (hcap : 25*n ≤ a^2) : 0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z := by
  have hn0 : 0 ≤ n := by nlinarith [sq_nonneg x,sq_nonneg y,sq_nonneg z,sq_nonneg w]
  have helper (s : ℝ) (hs : a < s) (hbound : s^2 ≤ 25*n) : False := by
    have hh : 0 < (s-a)*(s+a) := mul_pos (sub_pos.mpr hs) (by linarith)
    nlinarith only [hh,hbound,hcap]
  refine ⟨?_,?_,?_⟩
  · by_contra! hx
    apply helper (3*y+4*z) (by linarith) 
    nlinarith [sq_nonneg (4*y-3*z),sq_nonneg x,sq_nonneg w]
  · by_contra! hy
    apply helper (x+4*z) (by linarith)
    nlinarith [sq_nonneg (4*x-z),sq_nonneg y,sq_nonneg w]
  · by_contra! hz
    apply helper (x+3*y) (by linarith)
    nlinarith [sq_nonneg (3*x-y),sq_nonneg z,sq_nonneg w]

-- Full finite-horizon variable-contraction inequality, not only two steps.
theorem variable_contraction_product (x r : ℕ → ℝ) (D : ℝ)
    (hr : ∀ t, 0 ≤ r t)
    (hx : ∀ t, x (t+1) ≤ r t*x t+(1-r t)*D) (t : ℕ) :
    x t ≤ D+(x 0-D)*(∏ j ∈ Finset.range t, r j) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Finset.prod_range_succ]
    have h := mul_le_mul_of_nonneg_left ih (hr t)
    calc
      x (t+1) ≤ r t*x t+(1-r t)*D := hx t
      _ ≤ r t*(D+(x 0-D)*(∏ j ∈ Finset.range t, r j))+(1-r t)*D := by linarith only [h]
      _ = _ := by ring

-- Two-step market stability: each two updates contract the maximum.
theorem market_lag_two_step (a b x y z u R : ℝ)
    (hR : 0 ≤ R) (hr : |a|+|b| ≤ R) (hR1 : R ≤ 1)
    (hz : z=a*y-b*x) (hu : u=a*z-b*y) :
    max |z| |u| ≤ R*max |x| |y| := by
  let M := max |x| |y|
  have hM : 0 ≤ M := (abs_nonneg x).trans (le_max_left _ _)
  have bound (p q : ℝ) (hp : |p| ≤ M) (hq : |q| ≤ M) :
      |a*q-b*p| ≤ R*M := by
    calc
      |a*q-b*p| ≤ |a*q|+|b*p| := abs_sub _ _
      _ = |a| * |q|+|b| * |p| := by rw [abs_mul,abs_mul]
      _ ≤ |a| * M+|b| * M := add_le_add
        (mul_le_mul_of_nonneg_left hq (abs_nonneg a))
        (mul_le_mul_of_nonneg_left hp (abs_nonneg b))
      _ = (|a|+|b|)*M := by ring
      _ ≤ R*M := mul_le_mul_of_nonneg_right hr hM
  have hzb : |z| ≤ R*M := by
    rw [hz]
    exact bound x y (le_max_left _ _) (le_max_right _ _)
  have hzM : |z| ≤ M := hzb.trans (by nlinarith [mul_le_mul_of_nonneg_right hR1 hM])
  have hub : |u| ≤ R*M := by
    rw [hu]
    exact bound y z (le_max_right _ _) hzM
  exact max_le hzb hub

end Axiom.Sprint11
