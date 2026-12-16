module

public import Boltzmann.Molecule.Definition73ConditionalHistoryCoordinates

/-!
# Original all-free one-atom radius normalization

Locked source: arXiv:2408.07818v3, Proposition9.1(3),
equation (9.6), printed pages75--77. The actual bottom/top-slot partition
gives four original edges; explicit fullness gives four stars. One atom
therefore contributes two inverse radius powers. The single unnormalized
surface factor leaves exactly one inverse power, before any multiplication
by a potentially infinite nonnegative integral. No fixed flag is changed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualFullOneAtomNormalization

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
    (hpath : M.LinePathWellFormed) (hfull : M.IsFull)
    (bottom_shape : ∀ edge : M.Edge, M.IsBottomEnd edge ↔
      edge = (P).bottomEdgeAtSlot 0 ∨ edge = (P).bottomEdgeAtSlot 1) :
    M.starEdges.card = 4 := by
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
  rw [hfull.starEdges_eq_univ, Finset.card_univ, edges]

/-- The actual full four-edge, one-atom factor is two inverse powers,
with the original totalized real convention for every radius and dimension. -/
theorem associatedEpsilonFactor_eq_inv_pow_sq
    (hpath : M.LinePathWellFormed) (hfull : M.IsFull)
    (bottom_shape : ∀ edge : M.Edge, M.IsBottomEnd edge ↔
      edge = (P).bottomEdgeAtSlot 0 ∨ edge = (P).bottomEdgeAtSlot 1)
    (epsilon : ℝ) :
    definition73AssociatedEpsilonFactor d M epsilon = ((epsilon ^ (d - 1))⁻¹) ^ 2 := by
  have stars := starEdges_card schedule presentations one hpath hfull bottom_shape
  have atoms : M.atomNumber = 1 := M.atomNumber_eq_atomCount.trans one
  simp only [definition73AssociatedEpsilonFactor, definition73AssociatedEpsilonExponent,
    stars, atoms]
  norm_num only
  rw [zpow_mul]
  simp only [zpow_neg, zpow_natCast]
  rfl

/-- Exactly one inverse radius power remains after the one genuine surface
scalar, with no cancellation or finiteness assumption about the integral. -/
theorem ofReal_associatedEpsilonFactor_mul_surfaceScalar
    (hpath : M.LinePathWellFormed) (hfull : M.IsFull)
    (bottom_shape : ∀ edge : M.Edge, M.IsBottomEnd edge ↔
      edge = (P).bottomEdgeAtSlot 0 ∨ edge = (P).bottomEdgeAtSlot 1)
    {epsilon : ℝ} (he : 0 < epsilon) :
    ENNReal.ofReal (definition73AssociatedEpsilonFactor d M epsilon) *
      ENNReal.ofReal (epsilon ^ (d - 1)) =
      ENNReal.ofReal ((epsilon ^ (d - 1))⁻¹) := by
  rw [associatedEpsilonFactor_eq_inv_pow_sq schedule presentations one
    hpath hfull bottom_shape epsilon, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [pow_two, mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ he.ne'), mul_one]

end

end Boltzmann.Molecule.ActualFullOneAtomNormalization
