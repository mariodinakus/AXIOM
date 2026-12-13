import Axiom.ModelBounds

namespace Axiom

-- E05. Lagged linear dynamics with time-varying signed coefficients.
theorem lag_pair_bound (x a b : ℕ → ℝ) (ρ B : ℝ)
    (hρ : 0 ≤ ρ) (hr : ρ < 1) (ha : ∀ i, |a i|+|b i| ≤ ρ)
    (he : ∀ i, x (i+2) = a i*x (i+1)-b i*x i)
    (h0 : |x 0| ≤ B) (h1 : |x 1| ≤ B) (k : ℕ) :
    |x (2*k)| ≤ ρ^k*B ∧ |x (2*k+1)| ≤ ρ^k*B := by
  have hb : 0 ≤ B := (abs_nonneg _).trans h0
  have step (i : ℕ) (D : ℝ) (hd : 0 ≤ D) (hx : |x i| ≤ D) (hy : |x (i+1)| ≤ D) :
      |x (i+2)| ≤ ρ*D := by
    rw [he i]
    calc
      _ ≤ |a i*x (i+1)|+|b i*x i| := abs_sub _ _
      _ ≤ |a i| * D+|b i| * D := by
        rw [abs_mul,abs_mul]
        exact add_le_add (mul_le_mul_of_nonneg_left hy (abs_nonneg _))
          (mul_le_mul_of_nonneg_left hx (abs_nonneg _))
      _ ≤ _ := by rw [← add_mul]; exact mul_le_mul_of_nonneg_right (ha i) hd
  induction k with
  | zero => simpa using And.intro h0 h1
  | succ k ih =>
    have hd := mul_nonneg (pow_nonneg hρ k) hb
    have hu := step (2*k) _ hd ih.1 ih.2
    have hv := step (2*k+1) _ hd ih.2
      (hu.trans (mul_le_of_le_one_left hd hr.le))
    rw [pow_succ',mul_assoc,show 2*(k+1)=2*k+2 by omega]
    exact ⟨hu,hv⟩

-- B03. A finite path's neutral harmonic boundary problem. The interior
-- equation also allows an arbitrary positive holding probability.
theorem neutral_path (N : ℕ) (p : ℕ → ℝ) (h0 : p 0 = 0) (hN : p N = 1)
    (hh : ∀ i, i+2 ≤ N → p (i+2)+p i = 2*p (i+1)) (i : ℕ) (hi : i ≤ N) :
    p i = (i:ℝ)/N := by
  have hd (j : ℕ) (hj : j+1 ≤ N) : p (j+1) = p j + p 1 := by
    induction j with
    | zero => simp [h0]
    | succ j ih => linarith [hh j hj,ih (by omega)]
  have he (j : ℕ) (hj : j ≤ N) : p j = (j:ℝ)*p 1 := by
    induction j with
    | zero => simp [h0]
    | succ j ih =>
      rw [hd j hj,ih (by omega), Nat.cast_succ]
      ring
  have hz : (N:ℝ) ≠ 0 := by
    have hn : N ≠ 0 := by intro h; rw [h,h0] at hN; norm_num at hN
    exact_mod_cast hn
  have hu : (N:ℝ)*p 1 = 1 := (he N le_rfl).symm.trans hN
  apply (eq_div_iff hz).mpr
  rw [he i hi]
  linear_combination (i:ℝ)*hu

-- M02. Exact samples from an abstract two-mode signal, with no clinical
-- interpretation assumed. Ordered modes remove the permutation ambiguity.
def TwoMode (a b r s : ℝ) (j : ℕ) : ℝ := a*r^j+b*s^j

theorem two_mode_determinant (a b r s : ℝ) :
    TwoMode a b r s 0 * TwoMode a b r s 2 - (TwoMode a b r s 1)^2 =
      a*b*(r-s)^2 := by
  unfold TwoMode
  ring

set_option maxHeartbeats 1500000 in
theorem two_mode_identifiable (a b r s c d u v : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hrs : r < s) (huv : u < v) (he : ∀ j, j ≤ 3 →
      TwoMode a b r s j = TwoMode c d u v j) :
    a = c ∧ b = d ∧ r = u ∧ s = v := by
  let m := TwoMode a b r s
  let D := m 0*m 2-(m 1)^2
  have hd : D ≠ 0 := by
    unfold D m
    rw [two_mode_determinant]
    exact (mul_pos (mul_pos ha hb) (sq_pos_of_ne_zero (sub_ne_zero.mpr hrs.ne))).ne'
  have recEq (A B x y : ℝ) (h : ∀ j, j ≤ 3 → m j = TwoMode A B x y j) :
      D*(x+y)=m 0*m 3-m 1*m 2 ∧ D*(x*y)=m 1*m 3-(m 2)^2 := by
    unfold D
    rw [h 0 (by decide),h 1 (by decide),h 2 (by decide),h 3 (by decide)]
    unfold TwoMode
    constructor <;> ring
  obtain ⟨h₁,h₂⟩ := recEq a b r s (fun _ _ => rfl)
  obtain ⟨h₃,h₄⟩ := recEq c d u v he
  have hs := mul_left_cancel₀ hd (h₁.trans h₃.symm)
  have hp := mul_left_cancel₀ hd (h₂.trans h₄.symm)
  have hroot : (r-u)*(r-v)=0 := by linear_combination r*hs - hp
  have hr : r=u := by rcases mul_eq_zero.mp hroot with h|h <;> linarith
  have ht : s=v := by linarith
  subst u
  subst v
  have e0 := he 0 (by decide)
  have e1 := he 1 (by decide)
  simp [TwoMode] at e0 e1
  have hw : (a-c)*(r-s)=0 := by linear_combination e1 - s*e0
  have hw' := (mul_eq_zero.mp hw).resolve_right (sub_ne_zero.mpr hrs.ne)
  exact ⟨by linarith,by linarith,rfl,rfl⟩

theorem two_mode_three_samples_fail :
    (∀ j : Fin 3, TwoMode 1 1 1 3 j.val = TwoMode (2/5) (8/5) 0 (5/2) j.val) ∧
    TwoMode 1 1 1 3 3 ≠ TwoMode (2/5) (8/5) 0 (5/2) 3 := by
  constructor
  · intro j
    fin_cases j <;> norm_num [TwoMode]
  · norm_num [TwoMode]

end Axiom
