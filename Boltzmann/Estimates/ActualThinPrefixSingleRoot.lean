module

public import Boltzmann.Estimates.ActualSingleRootPrefix
public import Boltzmann.Molecule.Cutting.RefinedLayers

/-!
# The actual zero-index thin boundary and single-root exceptions

Proposition 12.9(8), proof Part 3, printed138--139. At the thin endpoint
`(upper+1, 0)`, the lexicographic domain is exactly the actual closed
physical prefix, independently of every target thin index. The pure index
view is formed on the SAME already-surgered target, with no further deleted
atoms. It does not restore the original ambient-survivor representation.

The original regular/error source bounds construct the successor physical
layer. One C2636 call gives an ORIGINAL-line exception set simultaneously
valid for every target index. No thin-forest, index-quality, target-F,
total-budget or additional domain-correspondence hypothesis is imposed.
The right-hand side is the SAME actual trace length; the multi-layer
original sum-R budget and a global thin assignment remain separate.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.LayerData

noncomputable section

/-- The literal target thin domain below `(upper+1,0)` is its closed
physical prefix. The nonnegative thin index is arbitrary; this is a set
identity on the actual target, not a claim of a valid thin decomposition. -/
theorem actualThinIio_successorZero_eq_closedPrefix
    {M : RawIncidence} (data : LayerData M) (index : M.Atom → ℕ)
    (upper : AtomLayer data.bounds) (belowTop : upper.val < data.bounds.ellHi) :
    let next : AtomLayer data.bounds :=
      ⟨upper.val + 1, Finset.mem_Icc.mpr
        ⟨(AtomLayer.lower_le upper).trans (Nat.le_succ _), Nat.succ_le_of_lt belowTop⟩⟩
    let view : data.Refinement := { deleted := ∅, index := index }
    view.atomsThinIio ⟨next, 0⟩ = data.regularClosedPrefixAtoms upper := by
  classical
  let next : AtomLayer data.bounds :=
    ⟨upper.val + 1, Finset.mem_Icc.mpr
      ⟨(AtomLayer.lower_le upper).trans (Nat.le_succ _), Nat.succ_le_of_lt belowTop⟩⟩
  let view : data.Refinement := { deleted := ∅, index := index }
  change view.atomsThinIio ⟨next, 0⟩ = data.regularClosedPrefixAtoms upper
  rw [view.atomsThinIio_of_index_eq_zero (xi := ⟨next, 0⟩) rfl]
  ext atom
  rw [Finset.mem_inter, view.mem_survivors, data.mem_atomsIio,
    data.mem_regularClosedPrefixAtoms]
  change (atom ∉ (∅ : Finset M.Atom) ∧ (data.atomLayer atom).val < upper.val + 1) ↔
    (data.atomLayer atom).val ≤ upper.val
  constructor
  · intro within
    exact Nat.lt_succ_iff.mp within.2
  · intro within
    exact ⟨Finset.notMem_empty atom, Nat.lt_succ_iff.mpr within⟩

end
end Boltzmann.Molecule.LayerData

namespace Boltzmann.HardSphere

open Boltzmann.Molecule

noncomputable section

/-- Original-source single-root alternatives on the actual thin boundary.
The physical successor is constructed from the original regular/error
bounds and strict below-top range. A SINGLE original-line exception set
works for EVERY thin index on the SAME actual target. No target quality
certificate, forest, index bound or total deletion budget is supplied. -/
theorem actual_prefix_thinSingleRoot_exceptions
    {parameters : MoleculeData.Definition320Parameters}
    (M N : LabeledMolecule) (trace : ODeletionPrefix M.data N.data)
    (upper : AtomLayer M.data.layers.bounds) (below : upper.val < parameters.ell)
    (member : MoleculeData.ExactIsFRepresentative parameters M ∨
      MoleculeData.ExactIsFErrorRepresentative parameters M) :
    ∃ next : AtomLayer N.data.layers.bounds, next.val = upper.val + 1 ∧
      ∃ exceptional : Finset M.data.incidence.Line,
        exceptional.card ≤ 2 * trace.stepCount ∧
        ∀ index : N.data.incidence.Atom → ℕ,
          let view : N.data.layers.Refinement := { deleted := ∅, index := index }
          view.atomsThinIio ⟨next, 0⟩ =
              N.data.layers.regularClosedPrefixAtoms (AtomLayer.cast trace.bounds_eq upper) ∧
            ∀ line : M.data.incidence.Line, M.data.layers.LineCrossesAt line upper →
              line ∉ exceptional →
              N.data.tr129ConnectedWithin N.wellFormed (AtomLayer.cast trace.bounds_eq upper)
                (view.atomsThinIio ⟨next, 0⟩) (trace.lineEquiv line) := by
  classical
  have sourceTop : M.data.layers.bounds.ellHi = parameters.ell :=
    member.elim (fun regular => regular.2.1) (fun error => error.2.1)
  have targetTop : N.data.layers.bounds.ellHi = parameters.ell :=
    (congrArg LayerBounds.ellHi trace.bounds_eq).symm.trans sourceTop
  let targetUpper := AtomLayer.cast trace.bounds_eq upper
  have targetBelow : targetUpper.val < N.data.layers.bounds.ellHi := by
    have lifted : targetUpper.val < parameters.ell := by
      simpa only [targetUpper, AtomLayer.val_cast] using below
    exact lifted.trans_eq targetTop.symm
  let next : AtomLayer N.data.layers.bounds :=
    ⟨targetUpper.val + 1, Finset.mem_Icc.mpr
      ⟨(AtomLayer.lower_le targetUpper).trans (Nat.le_succ _), Nat.succ_le_of_lt targetBelow⟩⟩
  have sourceMember : MoleculeData.ExactIsFRepresentative parameters M ∨
      (MoleculeData.ExactIsFErrorRepresentative parameters M ∧ upper.val < parameters.ell) :=
    member.elim Or.inl (fun error => Or.inr ⟨error, below⟩)
  obtain ⟨exceptional, count, alternatives⟩ :=
    actual_prefix_singleRoot_exceptions M N trace upper sourceMember
  refine ⟨next, ?_, exceptional, count, ?_⟩
  · simp only [next, targetUpper, AtomLayer.val_cast]
  · intro index
    let view : N.data.layers.Refinement := { deleted := ∅, index := index }
    have domain : view.atomsThinIio ⟨next, 0⟩ =
        N.data.layers.regularClosedPrefixAtoms targetUpper :=
      N.data.layers.actualThinIio_successorZero_eq_closedPrefix index targetUpper targetBelow
    refine ⟨domain, ?_⟩
    intro line crossing outside
    rw [domain]
    exact alternatives line crossing outside

end
end Boltzmann.HardSphere
