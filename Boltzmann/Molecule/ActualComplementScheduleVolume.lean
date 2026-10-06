module

public import Boltzmann.Molecule.ActualConsumedResidualSlice
public import Boltzmann.Molecule.Definition814ConsumedMaskScheduleGrouping
public import Boltzmann.Molecule.Definition814ConsumedBranchLocalCompression
public import Boltzmann.Molecule.Definition818ActualComponentProductCoordinates

/-!
# Actual complementary phases and scalars grouped by the original schedule

Locked paper: Definition 7.3, printed pp. 64--67, and Proposition 8.14
and Remark 8.15, printed pp. 72--74. The existing actual consumed mask
and its per-index Bool grouping are unchanged. This file groups its literal
COMPLEMENT phases, together with EVERY original real scalar, into the
dependent scheduled blocks `RemainingPhases d (branchesAtIndex index) × ℝ`.

The map only reindexes and pairs original coordinates. Its native phase
and real product volumes are preserved with scalar one, using the existing
finite-product currying and dependent-pair volume theorems. No generic
measure-factorization theorem is reproved. The forward readers identify
the exact original atom and Bool branch, and each original scalar once.

For C atoms the existing `branchesAtIndex_eq_empty_of_C` retains both
phase coordinates; for O atoms zero, one or two phases may be omitted.
Empty atoms and empty remaining fibers use the same chart. The real scalar
may be a signed clock or a radial residual: this reindexing does not change
one into the other or identify their nonlinear source laws. It supplies
coordinates for later causal integration, not a global source identity.

-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualComplementScheduleVolume

open Classical MeasureTheory
open ActualConsumedResidualSlice ActualMaskedBranchRemainder
open ConsumedMaskScheduleGrouping MaskedOverlapLocalDisintegration
open ActualComponentProductCoordinates

noncomputable section

variable {M : RawIncidence}
variable (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
  (presentations : M.Definition73AtomBranchPresentationFamily) (selection : Finset M.Atom)

local notation "U" => {coordinate : M.Atom × Bool //
  coordinate ∉ actualConsumedMask hpath presentations selection}
local notation "mask" => branchesAtIndex schedule hpath presentations selection

/-- Actual unconsumed scheduled branches and original unconsumed
atom/Bool coordinates are the same finite carrier, with literal labels. -/
def remainingCoordinateEquiv :
    (Σ index : Fin M.atomCount, Remaining (mask index)) ≃ U where
  toFun grouped :=
    ⟨(schedule.atomAt grouped.1, grouped.2.val), fun member => grouped.2.property
      ((mem_branchesAtIndex schedule hpath presentations selection _ _).mpr member)⟩
  invFun coordinate :=
    ⟨schedule.indexOf coordinate.val.1, ⟨coordinate.val.2, fun member => coordinate.property
      (by simpa only [schedule.atomAt_indexOf] using
        (mem_branchesAtIndex schedule hpath presentations selection _ _).mp member)⟩⟩
  left_inv grouped := by
    rcases grouped with ⟨index, branch⟩
    apply Sigma.ext (schedule.indexOf_atomAt index)
    apply (Subtype.heq_iff_coe_eq (by
      intro value
      change value ∉ mask (schedule.indexOf (schedule.atomAt index)) ↔ value ∉ mask index
      rw [schedule.indexOf_atomAt])).mpr
    rfl
  right_inv coordinate := by
    apply Subtype.ext
    exact Prod.ext (schedule.atomAt_indexOf coordinate.val.1) rfl

/-- The coordinate is not replaced by an equal-cardinality surrogate:
the original scheduled atom and the original Bool branch are retained. -/
theorem remainingCoordinateEquiv_originalCoordinate
    (index : Fin M.atomCount) (branch : Remaining (mask index)) :
    (remainingCoordinateEquiv schedule hpath presentations selection ⟨index, branch⟩).val =
      (schedule.atomAt index, branch.val) := rfl

private def phaseMeasurableEquiv (d : ℕ) :
    (U → PhasePoint d) ≃ᵐ
      (∀ index : Fin M.atomCount, RemainingPhases d (mask index)) :=
  (MeasurableEquiv.piCongrLeft (fun _ : U => PhasePoint d)
    (remainingCoordinateEquiv schedule hpath presentations selection)).symm.trans
      (MeasurableEquiv.piCurry
        (fun index (_ : Remaining (mask index)) => PhasePoint d))

private def scalarMeasurableEquiv : (M.Atom → ℝ) ≃ᵐ (Fin M.atomCount → ℝ) :=
  (MeasurableEquiv.piCongrLeft (fun _ : M.Atom => ℝ) schedule.atomAt).symm

/-- Pair the actual remaining-phase block with its original scalar at
each genuine schedule index, without invoking the nonlinear decoder. -/
def scheduleMeasurableEquiv (d : ℕ) :
    ComplementResidual hpath presentations selection d ≃ᵐ
      (∀ index : Fin M.atomCount, RemainingPhases d (mask index) × ℝ) :=
  (MeasurableEquiv.prodCongr
    (phaseMeasurableEquiv schedule hpath presentations selection d)
    (scalarMeasurableEquiv schedule)).trans
      (dependentPiProdMeasurableEquiv
        (fun index : Fin M.atomCount => RemainingPhases d (mask index))
        (fun _ : Fin M.atomCount => ℝ))

/-- Read exactly the original unconsumed phase; the carrier equivalence
above displays its literal atom/Bool label. -/
theorem scheduleMeasurableEquiv_phase (d : ℕ)
    (residual : ComplementResidual hpath presentations selection d)
    (index : Fin M.atomCount) (branch : Remaining (mask index)) :
    (scheduleMeasurableEquiv schedule hpath presentations selection d residual index).1 branch =
      residual.1 (remainingCoordinateEquiv schedule hpath presentations selection ⟨index, branch⟩) :=
  rfl

/-- Every original real coordinate occurs once, even at a step with no
remaining phase coordinates. There is no shift or radius substitution. -/
theorem scheduleMeasurableEquiv_scalar (d : ℕ)
    (residual : ComplementResidual hpath presentations selection d)
    (index : Fin M.atomCount) :
    (scheduleMeasurableEquiv schedule hpath presentations selection d residual index).2 =
      residual.2 (schedule.atomAt index) := rfl

/-- Scalar-one preservation of the native complementary volume as the
dependent product of scheduled remaining-phase/scalar block volumes. -/
theorem measurePreserving_scheduleMeasurableEquiv (d : ℕ) :
    MeasurePreserving (scheduleMeasurableEquiv schedule hpath presentations selection d)
      (volume : Measure (ComplementResidual hpath presentations selection d))
      (Measure.pi fun index : Fin M.atomCount =>
        (volume : Measure (RemainingPhases d (mask index) × ℝ))) := by
  letI : SigmaFinite (volume : Measure (PhasePoint d)) := by infer_instance
  have reindex := volume_measurePreserving_piCongrLeft
    (fun _ : U => PhasePoint d)
    (remainingCoordinateEquiv schedule hpath presentations selection)
  have curry := measurePreserving_finitePiCurry
    (fun index (_ : Remaining (mask index)) => (volume : Measure (PhasePoint d)))
  have phasePreserving : MeasurePreserving
      (phaseMeasurableEquiv schedule hpath presentations selection d) :=
    curry.comp (MeasurePreserving.symm _ reindex)
  have scalarPreserving : MeasurePreserving (scalarMeasurableEquiv schedule) :=
    MeasurePreserving.symm _
      (volume_measurePreserving_piCongrLeft (fun _ : M.Atom => ℝ) schedule.atomAt)
  have pairPreserving := measurePreserving_dependentPiProdMeasurableEquiv
    (fun index : Fin M.atomCount => (volume : Measure (RemainingPhases d (mask index))))
    (fun _ : Fin M.atomCount => (volume : Measure ℝ))
  exact pairPreserving.comp (phasePreserving.prod scalarPreserving)

end

end Boltzmann.Molecule.ActualComplementScheduleVolume
