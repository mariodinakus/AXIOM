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


-- Counting unordered pairs of odd primes with prescribed sum 2*m.
def goldbachOdd (m : ℕ) : ℕ :=
  (Finset.range (m+1)).filter (fun p =>
    Nat.Prime p ∧ p%2=1 ∧ Nat.Prime (2*m-p) ∧ (2*m-p)%2=1) |>.card

-- Exact check of the published last candidate of OEIS A335226.
-- This proves only membership, not that there are no larger members.
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem goldbach_six : goldbachOdd 6 = 1 ∧ goldbachOdd 12 = 3 := by
  decide

-- A generic quantitative gap certificate: if the first count is not
-- too far below its comparison term and the second is not too far above
-- it, the conjectured inequality follows.
theorem goldbach_gap_certificate (g1 g2 main1 main2 e1 e2 : ℝ)
    (h1 : main1-e1 ≤ g1) (h2 : g2 ≤ main2+e2)
    (hgap : e2+2*e1 ≤ 2*main1-main2) : g2 ≤ 2*g1 := by
  linarith


-- Numerical certificate for the 3465 bound; does not formalize CRT counting.
theorem cover_3465_arithmetic_certificate :
    (1617 : ℕ) + (264+308+168+231+132+84+66+77+42+44+24+28+33+21+12+11+6+7+4+3+1) = 3183 ∧
    (3183 : ℕ) < 3465 := by decide


-- Small wheel certificate: prime candidates > 3 lie in residues 1 or 5 mod 6.
-- This counts candidate offsets, not primes, and does not assert global A289827.
def wheelSixCount (r m : ℕ) : ℕ :=
  ((Finset.range m).filter (fun k => (r+k)%6=1 ∨ (r+k)%6=5)).card

theorem wheel_six_small_intervals :
    ∀ r : Fin 6, wheelSixCount r.val 11 ≤ 4 ∧
      wheelSixCount r.val 12 ≤ 4 ∧ wheelSixCount r.val 13 ≤ 5 ∧
      wheelSixCount r.val 14 ≤ 5 := by decide

theorem wheel_six_periodic (r m : ℕ) :
    wheelSixCount r m = wheelSixCount (r%6) m := by
  unfold wheelSixCount
  congr 1
  ext k
  simp only [Finset.mem_filter]
  have h : (r+k)%6=((r%6)+k)%6 := by omega
  rw [h]

end Axiom.ResearchCases
