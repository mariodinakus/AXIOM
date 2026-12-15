import Axiom.Sprint14

namespace Axiom.Sprint15

open Axiom.Sprint13

-- Exact count-level EFX predicates for two identical additive agents:
-- the old goods have unit value, and the new good has value H.
def unitEFX (r s : ℕ) : Prop := r ≤ s+1 ∧ s ≤ r+1

def heavyEFX (H r s : ℕ) : Prop :=
  r ≤ s ∧ (r=0 ∨ H+r ≤ s+1) ∧ (s=0 ∨ s ≤ H+r+1)

theorem balanced_even_prefix (k r s : ℕ) (h : r+s=2*k)
    (he : unitEFX r s) : r=k ∧ s=k := by
  unfold unitEFX at he
  omega

theorem heavy_recipient_empty (H k r s : ℕ)
    (hH : 2*k < H) (h : r+s=2*k) :
    heavyEFX H r s ↔ r=0 := by
  unfold heavyEFX
  constructor
  · intro he
    omega
  · intro hr
    omega

-- lost counts old goods moved away from the heavy recipient;
-- gained counts old goods moved into that recipient.
theorem heavy_recourse_lower_bound (H k r s lost gained : ℕ)
    (hH : 2*k < H) (h : r+s=2*k)
    (he : heavyEFX H r s) (hcount : r+lost=k+gained) :
    k ≤ lost := by
  have hr := (heavy_recipient_empty H k r s hH h).mp he
  omega

theorem heavy_recourse_attained (H k : ℕ) (hH : 2*k < H) :
    unitEFX k k ∧ heavyEFX H 0 (2*k) := by
  constructor
  · unfold unitEFX
    omega
  · exact (heavy_recipient_empty H k 0 (2*k) hH (by omega)).mpr rfl

-- Four-recourse lower bound from a specified prefix with seven goods.
def v7 : Fin 3 → Fin 7 → ℕ :=
  ![![25,30,23,16,21,28,25],![7,13,29,29,9,14,7],![23,19,27,27,30,11,18]]

def v6 (i : Fin 3) (g : Fin 6) : ℕ :=
  v7 i ⟨g.val, by omega⟩

def moves6 (a b c d e f : Fin 3) : ℕ :=
  (if a=1 then 0 else 1)+(if b=2 then 0 else 1)+
  (if c=1 then 0 else 1)+(if d=0 then 0 else 1)+
  (if e=0 then 0 else 1)+(if f=2 then 0 else 1)

theorem recourse_four_prefix :
    efOK (![1,2,1,0,0,2] : Fin 6 → Fin 3) v6 := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem recourse_four_required :
    ∀ a b c d e f g : Fin 3,
      efOK (![a,b,c,d,e,f,g] : Fin 7 → Fin 3) v7 →
      4 ≤ moves6 a b c d e f := by decide

theorem recourse_four_attained :
    efOK (![2,1,1,2,0,0,0] : Fin 7 → Fin 3) v7 ∧
    moves6 2 1 1 2 0 0 = 4 := by decide

-- The residue condition for availability of an integral norm-five
-- axis rotation: some coordinate pair has zero squared sum mod 5.
theorem five_pair_iff :
    ∀ x y z : Fin 5,
      ((x.val^2+y.val^2)%5=0 ∨ (x.val^2+z.val^2)%5=0 ∨
        (y.val^2+z.val^2)%5=0) ↔
      ((x.val^2+y.val^2+z.val^2)%5=0 ∨
        (x.val^2+y.val^2+z.val^2)%5=1 ∨
        (x.val^2+y.val^2+z.val^2)%5=4) := by decide

end Axiom.Sprint15
