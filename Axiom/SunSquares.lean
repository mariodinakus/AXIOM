import Axiom.ResearchCases

namespace Axiom.ResearchCases

-- OEIS A335624. The zero question only needs existence, not multiplicities.
def SunRep (n : ℕ) : Prop :=
  ∃ x y z w t : ℕ, x^2 + y^2 + z^2 + w^2 = n ∧ x+3*y+4*z = t^2

def SunBase (m : ℕ) : Prop := m=1 ∨ m=3 ∨ m=5 ∨ m=43

def SunExceptional (n : ℕ) : Prop :=
  ∃ k m : ℕ, SunBase m ∧ n = 2^(4*k+3)*m

def SunZeroIff : Prop := ∀ n : ℕ, ¬ SunRep n ↔ SunExceptional n

-- A square is 0 or 4 mod 8 for an even input, 1 for an odd input.
set_option maxHeartbeats 1500000 in
theorem eight_four_even (x y z w : ℕ) (h : (x^2+y^2+z^2+w^2)%8=0) :
    2 ∣ x ∧ 2 ∣ y ∧ 2 ∣ z ∧ 2 ∣ w := by
  have sq (u : ℕ) : (u%2=0 ∧ (u^2%8=0 ∨ u^2%8=4)) ∨ (u%2=1 ∧ u^2%8=1) := by
    have hu : u%2=u%8%2 := by omega
    rw [hu,Nat.pow_mod]
    have hm : u%8 < 8 := Nat.mod_lt _ (by decide)
    interval_cases (u%8) <;> decide
  have hx := sq x
  have hy := sq y
  have hz := sq z
  have hw := sq w
  omega

-- When n=8m one halving produces the auxiliary equation 2t².
theorem sun_half (m : ℕ) (h : SunRep (8*m)) :
    ∃ x y z w t : ℕ, x^2+y^2+z^2+w^2=2*m ∧ x+3*y+4*z=2*t^2 := by
  obtain ⟨x,y,z,w,t,hs,hl⟩ := h
  obtain ⟨⟨a,rfl⟩,⟨b,rfl⟩,⟨c,rfl⟩,⟨d,rfl⟩⟩ :=
    eight_four_even x y z w (by rw [hs]; omega)
  have ht : 2 ∣ t := by
    have he : t^2%2=0 := by omega
    rw [Nat.pow_mod] at he
    have hm : t%2<2 := Nat.mod_lt _ (by decide)
    apply Nat.dvd_of_mod_eq_zero
    by_contra hn
    have heq : t%2 = 1 := by omega
    rw [heq] at he
    norm_num at he
  obtain ⟨u,rfl⟩ := ht
  exact ⟨a,b,c,d,u,by nlinarith,by nlinarith⟩

-- Double halving is valid at multiples of 32. The converse scales each
-- coordinate by four and the square root of the linear form by two.
theorem sun_descent (m : ℕ) : SunRep (32*m) ↔ SunRep (2*m) := by
  constructor
  · intro h
    rw [show 32*m=8*(4*m) by ring] at h
    obtain ⟨x,y,z,w,t,hs,hl⟩ := sun_half _ h
    obtain ⟨⟨a,rfl⟩,⟨b,rfl⟩,⟨c,rfl⟩,⟨d,rfl⟩⟩ :=
      eight_four_even x y z w (by rw [hs]; omega)
    exact ⟨a,b,c,d,t,by nlinarith,by omega⟩
  · rintro ⟨x,y,z,w,t,hs,hl⟩
    exact ⟨4*x,4*y,4*z,4*w,2*t,by nlinarith,by nlinarith⟩

-- For the four base cases, halved coordinates are at most 9, and the
-- auxiliary root is at most 6. Check the linear constraint before w.
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sun_base_exclusion (m : ℕ) (hm : SunBase m) : ¬ SunRep (8*m) := by
  intro h
  obtain ⟨x,y,z,w,t,hs,hl⟩ := sun_half m h
  unfold SunBase at hm
  have hmax : x^2+y^2+z^2+w^2 ≤ 86 := by omega
  have hx : x < 10 := by nlinarith
  have hy : y < 10 := by nlinarith
  have hz : z < 10 := by nlinarith
  have hw : w < 10 := by nlinarith
  have ht : t < 7 := by
    have hb : t^2 ≤ 36 := by omega
    nlinarith
  have cert : ∀ a b c : Fin 10, ∀ u : Fin 7,
      a.val+3*b.val+4*c.val=2*u.val^2 → ∀ d : Fin 10,
      let r := a.val^2+b.val^2+c.val^2+d.val^2
      r≠2 ∧ r≠6 ∧ r≠10 ∧ r≠86 := by decide
  have he : x^2+y^2+z^2+w^2≠2 ∧ x^2+y^2+z^2+w^2≠6 ∧
      x^2+y^2+z^2+w^2≠10 ∧ x^2+y^2+z^2+w^2≠86 :=
    cert ⟨x,hx⟩ ⟨y,hy⟩ ⟨z,hz⟩ ⟨t,ht⟩ hl ⟨w,hw⟩
  omega

-- The exceptional-family implication holds for all k, not just a finite prefix.
theorem sun_exceptional_zero (n : ℕ) (h : SunExceptional n) : ¬ SunRep n := by
  obtain ⟨k,m,hm,rfl⟩ := h
  induction k with
  | zero => exact sun_base_exclusion m hm
  | succ k ih =>
    let q := 2^(4*k+2)*m
    have he : 2^(4*k+3)*m = 2*q := by
      unfold q
      rw [show 4*k+3=4*k+2+1 by omega,pow_succ]
      ring
    have he' : 2^(4*(k+1)+3)*m = 32*q := by
      unfold q
      rw [show 4*(k+1)+3=4*k+2+5 by omega,pow_add]
      ring
    rw [he',sun_descent,← he]
    exact ih

-- It remains to produce witnesses outside the four bases and 32ℕ.
theorem sun_reduced_iff :
    SunZeroIff ↔ ∀ n : ℕ, (¬ 32 ∣ n) → ¬ SunExceptional n → SunRep n := by
  constructor
  · intro h n _ hn
    by_contra hn'
    exact hn ((h n).mp hn')
  · intro h
    have aux (n : ℕ) (hn : ¬ SunExceptional n) : SunRep n := by
      induction n using Nat.strong_induction_on with
      | ind n ih =>
        by_cases h0 : n = 0
        · subst n
          exact ⟨0,0,0,0,0,by decide,by decide⟩
        by_cases hd : 32 ∣ n
        · obtain ⟨m,rfl⟩ := hd
          apply (sun_descent m).mpr
          apply ih (2*m) (by omega)
          rintro ⟨k,a,ha,he⟩
          apply hn
          refine ⟨k+1,a,ha,?_⟩
          rw [show 4*(k+1)+3=4*k+3+4 by omega,pow_add]
          calc
            32*m = 16*(2*m) := by ring
            _ = _ := by rw [he]; ring
        · exact h n hd hn
    intro n
    exact ⟨fun hz => by by_contra he; exact hz (aux n he),sun_exceptional_zero n⟩

end Axiom.ResearchCases
