import Axiom.SunSquares

namespace Axiom.ResearchCases

-- Based on Sun's sign bound and Sotomayor Pimentel (2026), Lemmas 4.1-4.2.
-- https://doi.org/10.5281/zenodo.22718412 (v5.0). Integer arithmetic only.
def SunSigned (n s : ℤ) : Prop :=
  ∃ x y z w : ℤ, x^2+y^2+z^2+w^2=n ∧ x+3*y+4*z=s

theorem sun_abs_bound (a b : ℤ) (ha : 0 ≤ a) (h : b^2 ≤ a^2) : b ≤ a := by
  nlinarith

theorem sun_yz_sign (n s x y z w : ℤ) (hn : x^2+y^2+z^2+w^2=n)
    (hl : x+3*y+4*z=s) (hs : 0 ≤ s) (h : 17*n ≤ s^2) : 0 ≤ y ∧ 0 ≤ z := by
  have hy : x+4*z ≤ s := sun_abs_bound _ _ hs (by
    linarith only [hn,h,sq_nonneg (4*x-z),sq_nonneg y,sq_nonneg w])
  have hz : x+3*y ≤ s := sun_abs_bound _ _ hs (by
    linarith only [hn,h,sq_nonneg (3*x-y),sq_nonneg x,sq_nonneg y,sq_nonneg z,sq_nonneg w])
  omega

theorem sun_to_nat (n t : ℕ) (x y z w : ℤ)
    (hn : x^2+y^2+z^2+w^2=n) (hl : x+3*y+4*z=(t:ℤ)^2)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) : SunRep n := by
  refine ⟨x.toNat,y.toNat,z.toNat, w.natAbs,t,?_,?_⟩
  · apply Int.ofNat_inj.mp
    push_cast
    simpa [Int.toNat_of_nonneg hx,Int.toNat_of_nonneg hy,Int.toNat_of_nonneg hz,
      Int.natCast_natAbs,sq_abs] using hn
  · apply Int.ofNat_inj.mp
    push_cast
    simpa [Int.toNat_of_nonneg hx,Int.toNat_of_nonneg hy,Int.toNat_of_nonneg hz] using hl

theorem sun_sign_25 (n t : ℕ) (h : 25*(n:ℤ) ≤ ((t:ℤ)^2)^2)
    (hr : SunSigned n ((t:ℤ)^2)) : SunRep n := by
  obtain ⟨x,y,z,w,hn,hl⟩ := hr
  have hx : 3*y+4*z ≤ (t:ℤ)^2 := sun_abs_bound _ _ (sq_nonneg _) (by
    linarith only [hn,h,sq_nonneg (4*y-3*z),sq_nonneg x,sq_nonneg w])
  obtain ⟨hy,hz⟩ := sun_yz_sign _ _ _ _ _ _ hn hl (sq_nonneg _) (by linarith)
  exact sun_to_nat n t x y z w hn hl (by omega) hy hz

theorem sun_even_dot (x y z w : ℤ) (he : 2 ∣ x^2+y^2+z^2+w^2) :
    2 ∣ x+y-z+w := by
  have aux (a : ℤ) : a^2%2 = a%2 := by
    rw [pow_two,Int.mul_emod]
    rcases (show a%2=0 ∨ a%2=1 by omega) with ha|ha <;> rw [ha] <;> decide
  have hx := aux x
  have hy := aux y
  have hz := aux z
  have hw := aux w
  omega

theorem sun_even_reflect (n s x y z w : ℤ) (hn : x^2+y^2+z^2+w^2=n)
    (he : 2 ∣ n) (hl : x+3*y+4*z=s) (hs : 0 ≤ s) (hb : 49*n ≤ 2*s^2)
    (hx : x < 0) (hw : w ≤ 0) :
    ∃ a b c d : ℤ, a^2+b^2+c^2+d^2=n ∧ a+3*b+4*c=s ∧ 0 < a := by
  have hsum : 7*(y+z) ≤ 2*s := sun_abs_bound _ _ (by omega) (by
    linarith only [hn,hb,sq_nonneg (y-z),sq_nonneg x,sq_nonneg w])
  obtain ⟨k,hk⟩ := sun_even_dot x y z w (by rw [hn]; exact he)
  refine ⟨x-k,y-k,z+k,w-k,?_,by omega,by omega⟩
  linear_combination hn - 2*k*hk

theorem sun_sign_even (n t : ℕ) (he : 2 ∣ (n:ℤ)) (h : 49*(n:ℤ) ≤ 2*((t:ℤ)^2)^2)
    (hr : SunSigned n ((t:ℤ)^2)) : SunRep n := by
  obtain ⟨x,y,z,w,hn,hl⟩ := hr
  have aux (a b c d : ℤ) (ha : 0 ≤ a) (hm : a^2+b^2+c^2+d^2=n)
      (hs : a+3*b+4*c=(t:ℤ)^2) : SunRep n := by
    obtain ⟨hy,hz⟩ := sun_yz_sign _ _ _ _ _ _ hm hs (sq_nonneg _) (by linarith)
    exact sun_to_nat n t a b c d hm hs ha hy hz
  rcases le_or_gt 0 x with hx|hx
  · exact aux x y z w hx hn hl
  have hn' : x^2+y^2+z^2+(-|w|)^2=n := by simpa [sq_abs] using hn
  obtain ⟨a,b,c,d,hm,hs,ha⟩ := sun_even_reflect _ _ _ _ _ _ hn' he hl
    (sq_nonneg _) h hx (neg_nonpos.mpr (abs_nonneg _))
  exact aux a b c d ha.le hm hs

-- Scaling in the easy direction works even when the smaller norm is odd.
theorem sun_scale_16 (m : ℕ) (h : SunRep m) : SunRep (16*m) := by
  obtain ⟨x,y,z,w,t,hn,hl⟩ := h
  exact ⟨4*x,4*y,4*z,4*w,2*t,by nlinarith,by nlinarith⟩

theorem sun_reduced_16 :
    SunZeroIff ↔ ∀ n : ℕ, (¬ 16 ∣ n) → ¬ SunExceptional n → SunRep n := by
  constructor
  · intro h n _ hn
    by_contra he
    exact hn ((h n).mp he)
  · intro h
    have aux (n : ℕ) (hn : ¬ SunExceptional n) : SunRep n := by
      induction n using Nat.strong_induction_on with
      | ind n ih =>
        by_cases h0 : n = 0
        · subst n
          exact ⟨0,0,0,0,0,by decide,by decide⟩
        by_cases hd : 16 ∣ n
        · obtain ⟨m,rfl⟩ := hd
          apply sun_scale_16
          apply ih m (by omega)
          rintro ⟨k,a,ha,he⟩
          apply hn
          refine ⟨k+1,a,ha,?_⟩
          rw [show 4*(k+1)+3=4*k+3+4 by omega,pow_add,he]
          ring
        · exact h n hd hn
    intro n
    exact ⟨fun hz => by by_contra he; exact hz (aux n he),sun_exceptional_zero n⟩

end Axiom.ResearchCases
