import Mathlib

namespace Axiom.ResearchCases

-- OEIS A084046. Irvine's 27 example extends to every (3q)^3 for q>0.
noncomputable def leastPowerPrime (n : ℕ) : ℕ :=
  sInf {p : ℕ | p.Prime ∧ ∃ x : ℕ, x^n = p+n}

theorem cube_difference_not_prime (a b p : ℕ) (h : b+2 ≤ a)
    (he : a^3=p+b^3) (hp : Nat.Prime p) : False := by
  obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le (show b ≤ a by omega)
  have he' : p=d*(a^2+a*b+b^2) := by
    rw [hd] at he ⊢
    linarith
  have hd' : d ≠ 1 := by omega
  have hbig : 1 < a^2+a*b+b^2 := by nlinarith
  have heq := ((Nat.dvd_prime hp).mp (show d ∣ p from ⟨_,he'⟩)).resolve_left hd'
  have := Nat.mul_lt_mul_of_pos_left hbig (show 0 < d by omega)
  omega

theorem cube_multiple_zero (q : ℕ) (hq : 0 < q) :
    leastPowerPrime ((3*q)^3)=0 := by
  let b := 3*q
  let e := 9*q^3
  have hb : b^3=e*3 := by unfold b e; ring
  have hbe : b+1 ≤ e := by
    have hh := Nat.mul_le_mul_right q (show 1 ≤ q^2 by
      exact Nat.one_le_iff_ne_zero.mpr (by positivity))
    unfold b e
    nlinarith
  have hset : {p : ℕ | p.Prime ∧ ∃ x : ℕ, x^(b^3)=p+b^3} = ∅ := by
    apply Set.eq_empty_of_forall_notMem
    intro p hp
    change p.Prime ∧ ∃ x : ℕ, x^(b^3)=p+b^3 at hp
    obtain ⟨hp,x,hx⟩ := hp
    rw [hb,pow_mul] at hx
    have hx0 : (x^e)^3=p+b^3 := by rw [hb]; exact hx
    have hx' : 2 ≤ x := by
      by_contra! h
      have hh := Nat.pow_le_pow_left (show x ≤ 1 by omega) e
      rw [one_pow] at hh
      have hhh := Nat.pow_le_pow_left hh 3
      rw [one_pow] at hhh
      have := hp.two_le
      omega
    have hlt : e < x^e := (show e < 2^e by apply Nat.lt_two_pow_self).trans_le (Nat.pow_le_pow_left hx' e)
    exact cube_difference_not_prime _ _ p (by omega : b+2 ≤ x^e) hx0 hp
  change sInf {p : ℕ | p.Prime ∧ ∃ x : ℕ, x^(b^3)=p+b^3}=0
  rw [hset,Nat.sInf_empty]

theorem odd_cube_counterexamples (j : ℕ) :
    leastPowerPrime ((6*j+3)^3)=0 ∧ ¬ ∃ m : ℕ, (6*j+3)^3=(2*m)^2 := by
  constructor
  · rw [show 6*j+3=3*(2*j+1) by ring]
    exact cube_multiple_zero _ (by omega)
  · rintro ⟨m,hm⟩
    ring_nf at hm
    omega

theorem a084046_disproof :
    ¬ ∀ k : ℕ, leastPowerPrime k=0 → ∃ m : ℕ, k=(2*m)^2 := by
  intro h
  exact (odd_cube_counterexamples 0).2 (h _ (odd_cube_counterexamples 0).1)

end Axiom.ResearchCases
