module

public import Boltzmann.Molecule.UnionComplementVectorCoordinates
public import Boltzmann.Molecule.ActualUnionSourcePrefixRecovery
public import Boltzmann.Molecule.Definition818ActualComponentProductCoordinates

/-!
# Original union-complement phases and real scalars in the actual schedule


The literal union of original masks A and B is grouped at the SAME
original schedule. Unconsumed atom/Bool slots are bijective to the remaining
Bool fiber at each index. Every original scalar occurs exactly once; the
chart does not replace a signed clock by a radial residual or assert that
their nonlinear measures agree.

Finite-Pi reindexing/currying and the existing dependent-pair theorem prove
native volume preservation, coefficient one, including empty atom/fiber
carriers. No new causal, Jacobian, source or profile-limit premise is supplied.
This is the actual union instantiation of the existing coordinate argument,
not mask(A union B), a cardinality-only surrogate or a new volume theorem.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.UnionScheduleCoordinates

open Classical MeasureTheory
open UnionComplementVectorCoordinates ActualUnionSourcePrefixRecovery
open ActualMaskedBranchRemainder MaskedOverlapLocalDisintegration
open ActualComponentProductCoordinates

noncomputable section

variable {M : RawIncidence}

/-- Original unconsumed ordered phases and every original real scalar. -/
abbrev UnionResidual (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (first second : Finset M.Atom) (d : ℕ) :=
  (ComplementVectorCoordinate hpath presentations first second → PhasePoint d) × (M.Atom → ℝ)

variable (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
  (presentations : M.Definition73AtomBranchPresentationFamily) (first second : Finset M.Atom)

local notation "U" => ComplementVectorCoordinate hpath presentations first second
local notation "mask" => unionBranchesAtIndex schedule hpath presentations first second

/-- Actual unconsumed scheduled branches and original unconsumed
atom/Bool coordinates are the same finite carrier, with literal labels. -/
def remainingCoordinateEquiv :
    (Σ index : Fin M.atomCount, Remaining (mask index)) ≃ U where
  toFun grouped :=
    ⟨(schedule.atomAt grouped.1, grouped.2.val), fun member => grouped.2.property
      ((mem_unionBranchesAtIndex schedule hpath presentations first second _ _).mpr member)⟩
  invFun coordinate :=
    ⟨schedule.indexOf coordinate.val.1, ⟨coordinate.val.2, fun member => coordinate.property
      (by simpa only [schedule.atomAt_indexOf] using
        (mem_unionBranchesAtIndex schedule hpath presentations first second _ _).mp member)⟩⟩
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
    (remainingCoordinateEquiv schedule hpath presentations first second ⟨index, branch⟩).val =
      (schedule.atomAt index, branch.val) := rfl

private def phaseMeasurableEquiv (d : ℕ) :
    (U → PhasePoint d) ≃ᵐ
      (∀ index : Fin M.atomCount, RemainingPhases d (mask index)) :=
  (MeasurableEquiv.piCongrLeft (fun _ : U => PhasePoint d)
    (remainingCoordinateEquiv schedule hpath presentations first second)).symm.trans
      (MeasurableEquiv.piCurry
        (fun index (_ : Remaining (mask index)) => PhasePoint d))

private def scalarMeasurableEquiv : (M.Atom → ℝ) ≃ᵐ (Fin M.atomCount → ℝ) :=
  (MeasurableEquiv.piCongrLeft (fun _ : M.Atom => ℝ) schedule.atomAt).symm

/-- Pair the actual remaining-phase block with its original scalar at
each genuine schedule index, without invoking the nonlinear decoder. -/
def scheduleMeasurableEquiv (d : ℕ) :
    UnionResidual hpath presentations first second d ≃ᵐ
      (∀ index : Fin M.atomCount, RemainingPhases d (mask index) × ℝ) :=
  (MeasurableEquiv.prodCongr
    (phaseMeasurableEquiv schedule hpath presentations first second d)
    (scalarMeasurableEquiv schedule)).trans
      (dependentPiProdMeasurableEquiv
        (fun index : Fin M.atomCount => RemainingPhases d (mask index))
        (fun _ : Fin M.atomCount => ℝ))

/-- Read exactly the original unconsumed phase; the carrier equivalence
above displays its literal atom/Bool label. -/
theorem scheduleMeasurableEquiv_phase (d : ℕ)
    (residual : UnionResidual hpath presentations first second d)
    (index : Fin M.atomCount) (branch : Remaining (mask index)) :
    (scheduleMeasurableEquiv schedule hpath presentations first second d residual index).1 branch =
      residual.1 (remainingCoordinateEquiv schedule hpath presentations first second ⟨index, branch⟩) :=
  rfl

/-- Every original real coordinate occurs once, even at a step with no
remaining phase coordinates. There is no shift or radius substitution. -/
theorem scheduleMeasurableEquiv_scalar (d : ℕ)
    (residual : UnionResidual hpath presentations first second d)
    (index : Fin M.atomCount) :
    (scheduleMeasurableEquiv schedule hpath presentations first second d residual index).2 =
      residual.2 (schedule.atomAt index) := rfl

/-- Scalar-one preservation of the native complementary volume as the
dependent product of scheduled remaining-phase/scalar block volumes. -/
theorem measurePreserving_scheduleMeasurableEquiv (d : ℕ) :
    MeasurePreserving (scheduleMeasurableEquiv schedule hpath presentations first second d)
      (volume : Measure (UnionResidual hpath presentations first second d))
      (Measure.pi fun index : Fin M.atomCount =>
        (volume : Measure (RemainingPhases d (mask index) × ℝ))) := by
  letI : SigmaFinite (volume : Measure (PhasePoint d)) := by infer_instance
  have reindex := volume_measurePreserving_piCongrLeft
    (fun _ : U => PhasePoint d)
    (remainingCoordinateEquiv schedule hpath presentations first second)
  have curry := measurePreserving_finitePiCurry
    (fun index (_ : Remaining (mask index)) => (volume : Measure (PhasePoint d)))
  have phasePreserving : MeasurePreserving
      (phaseMeasurableEquiv schedule hpath presentations first second d) :=
    curry.comp (MeasurePreserving.symm _ reindex)
  have scalarPreserving : MeasurePreserving (scalarMeasurableEquiv schedule) :=
    MeasurePreserving.symm _
      (volume_measurePreserving_piCongrLeft (fun _ : M.Atom => ℝ) schedule.atomAt)
  have pairPreserving := measurePreserving_dependentPiProdMeasurableEquiv
    (fun index : Fin M.atomCount => (volume : Measure (RemainingPhases d (mask index))))
    (fun _ : Fin M.atomCount => (volume : Measure ℝ))
  exact pairPreserving.comp (phasePreserving.prod scalarPreserving)

end

end Boltzmann.Molecule.UnionScheduleCoordinates
