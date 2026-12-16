module

public import Boltzmann.Molecule.ActualTerminalSourceRecovery
public import Boltzmann.Molecule.Definition818ActualComponentProductCoordinates

/-!
# Actual tree-mask complement in the original causal schedule

For the common original profile limit after the P8.18 cutting induction,
group exactly the original Atom/Bool coordinates outside treeConsumedMask.
No atom union or replacement coloring is substituted for that mask.
Finite-Pi reindexing and currying preserve native volume with scalar one.
Every signed clock and every remaining phase coordinate keeps its label,
including empty masks, empty remaining fibers and empty atom carriers.

This is the tree application of the existing finite-coordinate argument.
It supplies the coordinate chart for the actual tree residual transport,
not a source, nonlinear Jacobian or profile-limit assumption.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualTerminalScheduleCoordinates

open Classical MeasureTheory
open ActualProfileCutTree ActualTreeConsumedMasks ActualTerminalSourceRecovery
open MaskedOverlapLocalDisintegration ActualComponentProductCoordinates

noncomputable section

variable {data : MoleculeData} {wf : data.WellFormed} (tree : CutTree data wf)

/-- Literal original ordered coordinates outside the actual whole tree mask. -/
abbrev RemainingCoordinate
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily) :=
  {coordinate : data.incidence.Atom × Bool //
    coordinate ∉ treeConsumedMask tree presentations}

abbrev TreeResidual
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily) (d : ℕ) :=
  (RemainingCoordinate tree presentations → PhasePoint d) × (data.incidence.Atom → ℝ)

variable (schedule : data.incidence.Definition73AtomLinearization)
  (presentations : data.incidence.Definition73AtomBranchPresentationFamily)

local notation "U" => RemainingCoordinate tree presentations
local notation "mask" => treeBranchesAtIndex tree schedule presentations

/-- Actual scheduled remaining branches retain the same original labels. -/
def remainingCoordinateEquiv :
    (Σ index : Fin data.incidence.atomCount, Remaining (mask index)) ≃ U where
  toFun grouped :=
    ⟨(schedule.atomAt grouped.1, grouped.2.val), fun member => grouped.2.property
      ((mem_treeBranchesAtIndex tree schedule presentations _ _).mpr member)⟩
  invFun coordinate :=
    ⟨schedule.indexOf coordinate.val.1, ⟨coordinate.val.2, fun member => coordinate.property
      (by simpa only [schedule.atomAt_indexOf] using
        (mem_treeBranchesAtIndex tree schedule presentations _ _).mp member)⟩⟩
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

theorem remainingCoordinateEquiv_originalCoordinate
    (index : Fin data.incidence.atomCount) (branch : Remaining (mask index)) :
    (remainingCoordinateEquiv tree schedule presentations ⟨index, branch⟩).val =
      (schedule.atomAt index, branch.val) := rfl

private def phaseMeasurableEquiv (d : ℕ) :
    (U → PhasePoint d) ≃ᵐ
      (∀ index : Fin data.incidence.atomCount, RemainingPhases d (mask index)) :=
  (MeasurableEquiv.piCongrLeft (fun _ : U => PhasePoint d)
    (remainingCoordinateEquiv tree schedule presentations)).symm.trans
      (MeasurableEquiv.piCurry
        (fun index (_ : Remaining (mask index)) => PhasePoint d))

private def scalarMeasurableEquiv :
    (data.incidence.Atom → ℝ) ≃ᵐ (Fin data.incidence.atomCount → ℝ) :=
  (MeasurableEquiv.piCongrLeft (fun _ : data.incidence.Atom => ℝ) schedule.atomAt).symm

/-- Pair each original signed clock with its remaining original vector block. -/
def scheduleMeasurableEquiv (d : ℕ) :
    TreeResidual tree presentations d ≃ᵐ
      (∀ index : Fin data.incidence.atomCount, RemainingPhases d (mask index) × ℝ) :=
  (MeasurableEquiv.prodCongr
    (phaseMeasurableEquiv tree schedule presentations d)
    (scalarMeasurableEquiv schedule)).trans
      (dependentPiProdMeasurableEquiv
        (fun index : Fin data.incidence.atomCount => RemainingPhases d (mask index))
        (fun _ : Fin data.incidence.atomCount => ℝ))

theorem scheduleMeasurableEquiv_phase (d : ℕ)
    (residual : TreeResidual tree presentations d)
    (index : Fin data.incidence.atomCount) (branch : Remaining (mask index)) :
    (scheduleMeasurableEquiv tree schedule presentations d residual index).1 branch =
      residual.1 (remainingCoordinateEquiv tree schedule presentations ⟨index, branch⟩) := rfl

theorem scheduleMeasurableEquiv_scalar (d : ℕ)
    (residual : TreeResidual tree presentations d)
    (index : Fin data.incidence.atomCount) :
    (scheduleMeasurableEquiv tree schedule presentations d residual index).2 =
      residual.2 (schedule.atomAt index) := rfl

/-- Scalar-one native complement-volume transport, not a nonlinear source law. -/
theorem measurePreserving_scheduleMeasurableEquiv (d : ℕ) :
    MeasurePreserving (scheduleMeasurableEquiv tree schedule presentations d)
      (volume : Measure (TreeResidual tree presentations d))
      (Measure.pi fun index : Fin data.incidence.atomCount =>
        (volume : Measure (RemainingPhases d (mask index) × ℝ))) := by
  letI : SigmaFinite (volume : Measure (PhasePoint d)) := by infer_instance
  have reindex := volume_measurePreserving_piCongrLeft
    (fun _ : U => PhasePoint d) (remainingCoordinateEquiv tree schedule presentations)
  have curry := measurePreserving_finitePiCurry
    (fun index (_ : Remaining (mask index)) => (volume : Measure (PhasePoint d)))
  have phasePreserving : MeasurePreserving
      (phaseMeasurableEquiv tree schedule presentations d) :=
    curry.comp (MeasurePreserving.symm _ reindex)
  have scalarPreserving : MeasurePreserving (scalarMeasurableEquiv schedule) :=
    MeasurePreserving.symm _
      (volume_measurePreserving_piCongrLeft (fun _ : data.incidence.Atom => ℝ) schedule.atomAt)
  have pairPreserving := measurePreserving_dependentPiProdMeasurableEquiv
    (fun index : Fin data.incidence.atomCount => (volume : Measure (RemainingPhases d (mask index))))
    (fun _ : Fin data.incidence.atomCount => (volume : Measure ℝ))
  exact pairPreserving.comp (phasePreserving.prod scalarPreserving)

end

end Boltzmann.Molecule.ActualTerminalScheduleCoordinates
