module

public import Boltzmann.Molecule.Definition73ConditionalHistoryCoordinates

/-!
# Literal normalization in the original one-fixed-bottom angular formula

Locked source: arXiv:2408.07818v3, Proposition9.1(2),
printed pages75--77. The original edge chart and literal bottom/fixed shape
give four original edges and three stars, not assumed cardinalities.
The associated epsilon factor then cancels exactly the existing unnormalized
surface measure's radius power. No collision/surface law is redefined.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualOneFixedBottomNormalization

open Classical MeasureTheory
open scoped ENNReal

noncomputable section

variable {M : RawIncidence} {d : ℕ}
variable (schedule : M.Definition73AtomLinearization)
  (presentations : M.Definition73AtomBranchPresentationFamily)
  (one : M.atomCount = 1)

local notation "actualAtom" => schedule.atomAt (Fin.cast one.symm (0 : Fin 1))
local notation "P" => presentations (actualAtom)

private theorem starEdges_card
    (hpath : M.LinePathWellFormed)
    (bottom_shape : ∀ edge : M.Edge, M.IsBottomEnd edge ↔
      edge = (P).bottomEdgeAtSlot 0 ∨ edge = (P).bottomEdgeAtSlot 1)
    (fixed_shape : ∀ edge : M.Edge,
      edge ∈ M.fixedEndEdges ↔ edge = (P).bottomEdgeAtSlot 0) :
    M.starEdges.card = 3 := by
  have bottom_mem (slot : Fin 2) : M.IsBottomEnd ((P).bottomEdgeAtSlot slot) := by
    apply (bottom_shape _).mpr
    fin_cases slot
    · exact Or.inl rfl
    · exact Or.inr rfl
  let bottomEquiv : Fin 2 ≃ M.BottomEnd := Equiv.ofBijective
    (fun slot => ⟨(P).bottomEdgeAtSlot slot, bottom_mem slot⟩)
    ⟨by
      intro a b equal
      exact (P).bottomEdgeAtSlot_injective hpath (congrArg Subtype.val equal), by
      intro edge
      rcases (bottom_shape edge.1).mp edge.2 with first | second
      · exact ⟨0, Subtype.ext first.symm⟩
      · exact ⟨1, Subtype.ext second.symm⟩⟩
  have bottoms : Nat.card M.BottomEnd = 2 := by
    rw [← Nat.card_congr bottomEquiv, Nat.card_fin]
  have atoms : Nat.card M.Atom = 1 := by
    rw [← Nat.card_congr schedule.atomAt, Nat.card_fin, one]
  have edges : Fintype.card M.Edge = 4 := by
    rw [← Nat.card_eq_fintype_card,
      ← Nat.card_congr (RawIncidence.definition73EdgeEquivBottomEndSumTopSlots
        hpath presentations), Nat.card_sum, Nat.card_prod, Nat.card_fin, bottoms, atoms]
  have stars : M.starEdges = Finset.univ.erase ((P).bottomEdgeAtSlot 0) := by
    ext edge
    simp only [Finset.mem_erase, Finset.mem_univ, and_true]
    constructor
    · intro star equal
      have fixed := (fixed_shape edge).mpr equal
      exact ((M.not_mem_starEdges_iff_mem_fixedEndEdges edge).mpr fixed) star
    · intro different
      by_contra notStar
      exact different ((fixed_shape edge).mp
        ((M.not_mem_starEdges_iff_mem_fixedEndEdges edge).mp notStar))
  rw [stars, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, edges]

/-- The original three-star, one-atom prefactor, with its actual integer
exponent, is the inverse surface radius power. -/
theorem associatedEpsilonFactor_eq_inv_pow
    (hpath : M.LinePathWellFormed)
    (bottom_shape : ∀ edge : M.Edge, M.IsBottomEnd edge ↔
      edge = (P).bottomEdgeAtSlot 0 ∨ edge = (P).bottomEdgeAtSlot 1)
    (fixed_shape : ∀ edge : M.Edge,
      edge ∈ M.fixedEndEdges ↔ edge = (P).bottomEdgeAtSlot 0)
    (epsilon : ℝ) :
    definition73AssociatedEpsilonFactor d M epsilon = (epsilon ^ (d - 1))⁻¹ := by
  have stars := starEdges_card schedule presentations one hpath bottom_shape fixed_shape
  have atoms : M.atomNumber = 1 := M.atomNumber_eq_atomCount.trans one
  simp only [definition73AssociatedEpsilonFactor, definition73AssociatedEpsilonExponent,
    stars, atoms]
  norm_num only
  simp only [mul_one, zpow_neg, zpow_natCast]

/-- The exact positive-radius surface scalar cancels the original factor.
This identity is valid before multiplying an arbitrary, possibly infinite,
nonnegative integral; no finite-integral cancellation premise is needed. -/
theorem ofReal_associatedEpsilonFactor_mul_surfaceScalar
    (hpath : M.LinePathWellFormed)
    (bottom_shape : ∀ edge : M.Edge, M.IsBottomEnd edge ↔
      edge = (P).bottomEdgeAtSlot 0 ∨ edge = (P).bottomEdgeAtSlot 1)
    (fixed_shape : ∀ edge : M.Edge,
      edge ∈ M.fixedEndEdges ↔ edge = (P).bottomEdgeAtSlot 0)
    {epsilon : ℝ} (he : 0 < epsilon) :
    ENNReal.ofReal (definition73AssociatedEpsilonFactor d M epsilon) *
      ENNReal.ofReal (epsilon ^ (d - 1)) = 1 := by
  rw [associatedEpsilonFactor_eq_inv_pow schedule presentations one
    hpath bottom_shape fixed_shape epsilon,
    ← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ (pow_ne_zero _ he.ne'),
    ENNReal.ofReal_one]

end

end Boltzmann.Molecule.ActualOneFixedBottomNormalization
