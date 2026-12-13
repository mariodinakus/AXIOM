import Mathlib
namespace Axiom

-- A finite undirected graph with min-degree at least three should contain
-- a simple cycle whose length is a power of two (at least four).
-- This model uses a symmetric irreflexive adjacency relation on Fin n.
def PowerCycle {n : ℕ} (adj : Fin n → Fin n → Prop) : Prop :=
  ∃ k : ℕ, 2 ≤ k ∧ ∃ f : Fin (2^k) → Fin n,
    Function.Injective f ∧
    ∀ i j : Fin (2^k), j.val = (i.val+1) % (2^k) → adj (f i) (f j)

def ErdosGyarfas : Prop :=
  ∀ n : ℕ, 0 < n → ∀ adj : Fin n → Fin n → Prop,
    (∀ i j, adj i j ↔ adj j i) →
    (∀ i, ¬ adj i i) →
    (∀ i, ∃ a b c, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ adj i a ∧ adj i b ∧ adj i c) →
    PowerCycle adj

-- Known base case: K4 has a 4-cycle.
theorem complete_four_cycle : PowerCycle (fun i j : Fin 4 => i ≠ j) := by
  refine ⟨2, by decide, fun i => i, fun _ _ h => h, ?_⟩
  intro i j h
  intro he
  change i = j at he
  subst j
  fin_cases i <;> norm_num at h


theorem powerCycle_supergraph {n : ℕ} {a b : Fin n → Fin n → Prop}
    (h : ∀ i j, a i j → b i j) (hc : PowerCycle a) : PowerCycle b := by
  obtain ⟨k,hk,f,hf,he⟩ := hc
  exact ⟨k,hk,f,hf,fun i j hij => h _ _ (he i j hij)⟩


-- Any graph containing an injective adjacency-preserving K4 has a power cycle.
theorem powerCycle_embedding {n m : ℕ} {a : Fin n → Fin n → Prop}
    {b : Fin m → Fin m → Prop} (f : Fin n → Fin m) (hf : Function.Injective f)
    (he : ∀ i j, a i j → b (f i) (f j)) (hc : PowerCycle a) : PowerCycle b := by
  obtain ⟨k,hk,g,hg,hh⟩ := hc
  refine ⟨k,hk,fun i => f (g i), ?_, ?_⟩
  · intro i j hij
    exact hg (hf hij)
  · intro i j hij
    exact he _ _ (hh i j hij)

end Axiom
