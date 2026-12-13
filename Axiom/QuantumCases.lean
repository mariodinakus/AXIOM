import Axiom.Quantum

namespace Axiom

-- Real coordinates of the Hermitian matrix [[a, x+iy], [x-iy, b]].
-- Positivity and rank one are stated via the 2x2 principal minors
-- and positive trace, not via a general-dimensional spectral theorem.
structure HermTwo where
  a : ℝ
  b : ℝ
  x : ℝ
  y : ℝ

def HermTwo.rankOneEffect (E : HermTwo) : Prop :=
  0 ≤ E.a ∧ 0 ≤ E.b ∧ E.a+E.b = 1/2 ∧ E.a*E.b = E.x^2+E.y^2

def traceProduct (E F : HermTwo) : ℝ :=
  E.a*F.a+E.b*F.b+2*(E.x*F.x+E.y*F.y)

def QubitSIC (E : Fin 4 → HermTwo) : Prop :=
  (∀ i, (E i).rankOneEffect) ∧
  (∑ i, (E i).a) = 1 ∧ (∑ i, (E i).b) = 1 ∧
  (∑ i, (E i).x) = 0 ∧ (∑ i, (E i).y) = 0 ∧
  ∀ i j, i ≠ j → traceProduct (E i) (E j) = 1/12

noncomputable def tetraEffects (t : ℝ) : Fin 4 → HermTwo :=
  ![⟨(1+t)/4,(1-t)/4,t/4,t/4⟩,
    ⟨(1-t)/4,(1+t)/4,t/4,-t/4⟩,
    ⟨(1-t)/4,(1+t)/4,-t/4,t/4⟩,
    ⟨(1+t)/4,(1-t)/4,-t/4,-t/4⟩]

set_option maxHeartbeats 1500000 in
theorem tetra_effects_sic (t : ℝ) (ht : 3*t^2=1) : QubitSIC (tetraEffects t) := by
  have ha : 0 ≤ (1+t)/4 := by nlinarith [sq_nonneg (t+1)]
  have hb : 0 ≤ (1-t)/4 := by nlinarith [sq_nonneg (t-1)]
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro i
    fin_cases i <;> simp [tetraEffects,HermTwo.rankOneEffect,ha,hb] <;>
      (repeat' apply And.intro) <;> nlinarith
  · simp [Fin.sum_univ_succ,tetraEffects]
    <;> ring
  · simp [Fin.sum_univ_succ,tetraEffects]
    <;> ring
  · simp [Fin.sum_univ_succ,tetraEffects]
    <;> ring
  · simp [Fin.sum_univ_succ,tetraEffects]
    <;> ring
  · intro i j hij
    fin_cases i <;> fin_cases j <;> first | exact (hij rfl).elim |
      (simp [traceProduct,tetraEffects]; nlinarith)

theorem qubit_sic_exists : ∃ E, QubitSIC E := by
  refine ⟨tetraEffects (Real.sqrt (1/3)),tetra_effects_sic _ ?_⟩
  rw [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 1/3)]
  norm_num

-- A pure state with real amplitudes. For three parties each nontrivial
-- balanced test is a single-site reduction. Include off-diagonal entries.
def marginalOne {d : ℕ} (ψ : Fin d → Fin d → Fin d → ℝ) (i j : Fin d) : ℝ :=
  ∑ b, ∑ c, ψ i b c * ψ j b c

def FlatOne {d : ℕ} (ψ : Fin d → Fin d → Fin d → ℝ) : Prop :=
  ∀ i j, marginalOne ψ i j = if i=j then 1/(d : ℝ) else 0

def AMEThreeReal {d : ℕ} (ψ : Fin d → Fin d → Fin d → ℝ) : Prop :=
  FlatOne ψ ∧ FlatOne (fun a b c => ψ b a c) ∧ FlatOne (fun a b c => ψ c b a)

def diagonalState (d : ℕ) (u : ℝ) (i j k : Fin d) : ℝ :=
  if j=i ∧ k=i then u else 0

theorem diagonal_flat (d : ℕ) (u : ℝ) (hu : u^2=1/(d : ℝ)) :
    FlatOne (diagonalState d u) := by
  intro i j
  unfold marginalOne
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single i]
    · by_cases hij : i=j
      · subst j
        simpa [diagonalState,pow_two] using hu
      · simp [diagonalState,hij]
    · intro c _ hc
      simp [diagonalState,hc]
    · simp
  · intro b _ hb
    simp [diagonalState,hb]
  · simp

theorem ame_three_all_dimensions (d : ℕ) (hd : 0 < d) :
    ∃ ψ : Fin d → Fin d → Fin d → ℝ,
      (∑ i, ∑ j, ∑ k, ψ i j k ^ 2) = 1 ∧ AMEThreeReal ψ := by
  let u := Real.sqrt (1/(d : ℝ))
  have hu : u^2=1/(d : ℝ) := Real.sq_sqrt (by positivity)
  have hf := diagonal_flat d u hu
  have h₂ : (fun a b c => diagonalState d u b a c) = diagonalState d u := by
    funext a b c
    unfold diagonalState
    split_ifs <;> grind
  have h₃ : (fun a b c => diagonalState d u c b a) = diagonalState d u := by
    funext a b c
    unfold diagonalState
    split_ifs <;> grind
  refine ⟨diagonalState d u,?_,hf,by rwa [h₂],by rwa [h₃]⟩
  have h (i : Fin d) : (∑ j, ∑ k, diagonalState d u i j k ^ 2) = 1/(d : ℝ) := by
    simpa [marginalOne,pow_two] using hf i i
  have hn : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  simp [h,hn]

end Axiom
