import ThreeSquaresLib.Main
import Axiom.SunFactor
import Axiom.SunRange

namespace Axiom.ResearchCases

-- Two independent inputs. The first is discharged below.
def SunThreeSquares : Prop :=
  ∀ m : ℕ, ¬ SunBad m → ∃ u v w : ℤ, u^2+v^2+w^2=m

def SunSmall : Prop :=
  ∀ n : ℕ, n < 16900000000 → ¬ 16 ∣ n → ¬ SunExceptional n → SunRep n

theorem sun_large (leg : SunThreeSquares) (n : ℕ)
    (hn : 16900000000 ≤ n) (hd : ¬ 16 ∣ n) : SunRep n := by
  obtain ⟨t,hw,ht,hb⟩ := sun_large_choice n hn hd
  obtain ⟨u,v,w,he⟩ := leg _ hb
  rw [Nat.cast_sub ht] at he
  push_cast at he
  apply sun_window_rep n t hw
  exact sun_three_to_class _ u v w _ (by linarith)

theorem sun_classification_conditional (leg : SunThreeSquares) (small : SunSmall) :
    SunZeroIff := by
  apply sun_reduced_16.mpr
  intro n hd he
  rcases lt_or_ge n 16900000000 with hs|hs
  · exact small n hs hd he
  · exact sun_large leg n hs hd

-- Use only the proof module by Juan Pablo Traverso Gianini, pinned in
-- lakefile.toml. No challenge declarations are imported.
theorem sun_legendre : SunThreeSquares := by
  intro m hm
  obtain ⟨x,y,z,he⟩ := (ThreeSquares.sum_three_sq_iff m).mpr hm
  exact ⟨x,y,z,by exact_mod_cast he⟩

theorem sun_all_large (n : ℕ) (hn : 16900000000 ≤ n) (hd : ¬ 16 ∣ n) :
    SunRep n := sun_large sun_legendre n hn hd

theorem sun_zero_iff_small : SunZeroIff ↔ SunSmall := by
  constructor
  · intro h n _ hd he
    exact sun_reduced_16.mp h n hd he
  · exact sun_classification_conditional sun_legendre

end Axiom.ResearchCases
