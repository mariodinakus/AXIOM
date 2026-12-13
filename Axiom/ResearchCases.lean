import Mathlib
namespace Axiom.ResearchCases

-- Erdős #7: distinct odd moduli > 1, all residues canonical.
def OddDistinctCover (m a : Fin k → ℕ) : Prop :=
  (∀ i, 1 < m i ∧ m i % 2 = 1 ∧ a i < m i) ∧
  Function.Injective m ∧ ∀ x : ℕ, ∃ i, x % m i = a i

def ErdosSeven : Prop :=
  ∃ k : ℕ, ∃ m a : Fin k → ℕ, OddDistinctCover m a

-- Reduces global coverage to checking one common period.
theorem cover_from_period {k : ℕ} (m a : Fin k → ℕ) (L : ℕ)
    (hL : 0 < L) (hd : ∀ i, m i ∣ L)
    (hc : ∀ x : ℕ, x < L → ∃ i, x % m i = a i) :
    ∀ x : ℕ, ∃ i, x % m i = a i := by
  intro x
  obtain ⟨i,hi⟩ := hc (x%L) (Nat.mod_lt _ hL)
  refine ⟨i,?_⟩
  rw [Nat.mod_mod_of_dvd _ (hd i)] at hi
  exact hi

-- A341092: no four distinct coefficients in positive-step arithmetic
-- progression in one row. Distinct VALUES, not merely distinct indices.
def PascalAP4 (n : ℕ) : Prop :=
  ∃ a b c d : Fin (n+1), ∃ delta : ℕ, 0 < delta ∧
    n.choose b.val = n.choose a.val + delta ∧
    n.choose c.val = n.choose b.val + delta ∧
    n.choose d.val = n.choose c.val + delta

def PascalNoFour : Prop := ∀ n : ℕ, ¬ PascalAP4 n

-- Published row-19 example of a three-term progression.
theorem pascal_row19_three :
    Nat.choose 19 6 - Nat.choose 19 4 = Nat.choose 19 7 - Nat.choose 19 6 ∧
    Nat.choose 19 4 < Nat.choose 19 6 ∧ Nat.choose 19 6 < Nat.choose 19 7 := by
  decide


-- An exact algebraic test, removing the unbounded step variable.
theorem pascal_four_equal_sums (n : ℕ) (h : PascalAP4 n) :
    ∃ a b c d : Fin (n+1), n.choose a.val < n.choose b.val ∧
      n.choose a.val + n.choose c.val = 2*n.choose b.val ∧
      n.choose b.val + n.choose d.val = 2*n.choose c.val := by
  obtain ⟨a,b,c,d,delta,hd,h₁,h₂,h₃⟩ := h
  exact ⟨a,b,c,d,by omega,by omega,by omega⟩

theorem pascal_four_equal_sums_converse (n : ℕ)
    (h : ∃ a b c d : Fin (n+1), n.choose a.val < n.choose b.val ∧
      n.choose a.val+n.choose c.val=2*n.choose b.val ∧
      n.choose b.val+n.choose d.val=2*n.choose c.val) : PascalAP4 n := by
  obtain ⟨a,b,c,d,hlt,h₁,h₂⟩ := h
  refine ⟨a,b,c,d,n.choose b.val-n.choose a.val,?_,?_,?_,?_⟩ <;> omega

end Axiom.ResearchCases
