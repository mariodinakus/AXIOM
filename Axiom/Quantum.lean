import Mathlib
namespace Axiom

-- Unnormalized tetrahedral Bloch vectors (squared norm 3).
def dot3 (a b : ℝ × ℝ × ℝ) : ℝ :=
  a.1*b.1 + a.2.1*b.2.1 + a.2.2*b.2.2

-- Known qubit SIC geometry: pairwise dot product -1 before normalization.
theorem tetrahedral_geometry :
    let a : ℝ × ℝ × ℝ := (1,1,1)
    let b : ℝ × ℝ × ℝ := (1,-1,-1)
    let c : ℝ × ℝ × ℝ := (-1,1,-1)
    let d : ℝ × ℝ × ℝ := (-1,-1,1)
    dot3 a a = 3 ∧ dot3 b b = 3 ∧ dot3 c c = 3 ∧ dot3 d d = 3 ∧
    dot3 a b = -1 ∧ dot3 a c = -1 ∧ dot3 a d = -1 ∧
    dot3 b c = -1 ∧ dot3 b d = -1 ∧ dot3 c d = -1 := by
  norm_num [dot3]

-- Bell-state reduced density matrix entries, real amplitudes and one subsystem.
-- This is an elementary algebraic precursor, not a multipartite AME proof.
theorem bell_reduced_entries (a : ℝ) (ha : a*a = 1/2) :
    a*a + 0*0 = 1/2 ∧ a*0 + 0*a = 0 ∧ 0*0 + a*a = 1/2 := by
  simpa [ha]


-- For real Schmidt amplitudes, equal reduced diagonal weights follow
-- from normalization and equality of squared amplitudes.
theorem equal_schmidt_weights (a b : ℝ) (hn : a^2+b^2=1)
    (he : a^2=b^2) : a^2=1/2 ∧ b^2=1/2 := by
  constructor <;> linarith

theorem dot3_symmetric (a b : ℝ × ℝ × ℝ) : dot3 a b = dot3 b a := by
  unfold dot3
  ring


-- Algebraic purity bound for a normalized two-level spectrum.
theorem binary_purity_lower (p : ℝ) : 1/2 ≤ p^2+(1-p)^2 := by
  nlinarith [sq_nonneg (p-1/2)]

theorem binary_purity_equality (p : ℝ) :
    p^2+(1-p)^2 = 1/2 ↔ p = 1/2 := by
  constructor
  · intro h
    have hz : (p-1/2)*(p-1/2)=0 := by nlinarith
    rcases mul_eq_zero.mp hz with h | h <;> linarith
  · intro h
    rw [h]
    norm_num


-- An exact algebraic witness for tetrahedral frame centering.
theorem tetrahedral_center :
    (1:ℝ)+1+(-1)+(-1)=0 ∧
    (1:ℝ)+(-1)+1+(-1)=0 ∧
    (1:ℝ)+(-1)+(-1)+1=0 := by norm_num

-- General finite equal-weight purity bound, without a physical-state claim.
theorem purity_three_lower (a b c : ℝ) (h : a+b+c=1) :
    1/3 ≤ a^2+b^2+c^2 := by
  nlinarith [sq_nonneg (a-b),sq_nonneg (a-c),sq_nonneg (b-c),congrArg (fun x : ℝ => x*x) h]


-- Exact rank-one condition for a real symmetric 2x2 trace-one matrix.
theorem rank_one_trace_one (a b c : ℝ) (ht : a+c=1) (hd : a*c=b^2) :
    a^2+2*b^2+c^2=1 := by
  nlinarith [congrArg (fun t : ℝ => t*t) ht]

end Axiom
