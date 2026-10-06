module

public import Boltzmann.Molecule.Definition73ScaledProfileFactor

/-!
# Constructed local residual profiles and compact ordered cut limits

Locked source: arXiv:2408.07818v3, Definition 7.3, Remarks 7.4--7.7,
Definition 8.3(1), Definition 8.12(2), Proposition 8.14 and Remark 8.15,
printed pages 64--73. The product profile is constructed on the ORIGINAL
atom-indexed full residual carrier. Its compactness, unit mass and precise
finite-dimensional scaling are proved from the local profiles.

The actual local-profile/printed-flux product is bridged pointwise to the
existing full-real approximation, with the incoming flux once per atom.
Original source L1 is derived before ordered Fubini. The ordered cut limit
retains the SAME original signed Q and the actual outer-dependent fixed
parameters; no limit is passed through an inner integral.

The limit has the inherited FULL-source, positive-dimension/epsilon,
continuous compact-test scope of the existing regular-measure theorem.
It does not add fullness to a general paper statement or identify a
regular measure with unrestricted Delta. Arbitrary fixed-end singular
composition, general O-segment surgery and discontinuous physical/whole-D
tests remain outside this result. See docs/CUT_COMPACT_LIMIT_C544.md.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Classical MeasureTheory Set
noncomputable section

variable {M : RawIncidence} {d : ℕ}

private theorem fullHistoryVolume
    (full : M.IsFull) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) :
    MeasurePreserving
      ((definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv (d := d) full).trans
        (definition73AtomOutputHistoryMeasurableEquiv hpath presentations))
      (definition73RealAssociatedLebesgueVolume d M)
      ((volume : Measure (Definition73BottomEndPhaseConfiguration d M)).prod
        (Measure.pi fun _ : M.Atom => (volume : Measure (Definition73LocalPhaseTimeOutput d)))) := by
  have history : MeasurePreserving
      (definition73AtomOutputHistoryMeasurableEquiv (d := d) hpath presentations)
      ((volume : Measure (Definition73AllEdgePhaseConfiguration d M)).prod
        (volume : Measure (Definition73RealAtomTimes M)))
      ((volume : Measure (Definition73BottomEndPhaseConfiguration d M)).prod
        (Measure.pi fun _ : M.Atom => (volume : Measure (Definition73LocalPhaseTimeOutput d)))) :=
    measurePreserving_definition73AtomOutputHistoryMeasurableEquiv (d := d) hpath presentations
  have original : MeasurePreserving
      (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv (d := d) full)
      (definition73RealAssociatedLebesgueVolume d M)
      ((volume : Measure (Definition73AllEdgePhaseConfiguration d M)).prod
        (volume : Measure (Definition73RealAtomTimes M))) := by
    simpa only [definition73RealAtomTimeLebesgueVolume] using
      measurePreserving_definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv (d := d) full
  exact history.comp original

/-- Actual original-variable L1 for the scaled local profile/flux product
times a compact signed test. It is derived from the existing original
joint L1 theorem via the genuine measure-preserving history chart, not
assumed from a scalar integral identity. -/
theorem integrable_definition73ScaledProfileFluxProduct_fullReal
    (schedule : M.Definition73AtomLinearization) (full : M.IsFull)
    (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    {epsilon : ℝ} (positive : 0 < epsilon)
    (Q : Definition73RealAssociatedVariables d M → ℝ)
    (continuousQ : Continuous Q) (compactQ : HasCompactSupport Q)
    (profiles : M.Atom → Definition73LocalPhaseTimeOutput d → ℝ)
    (nonnegative : ∀ atom point, 0 ≤ profiles atom point)
    (unitMass : ∀ atom, ∫ point, profiles atom point = 1)
    {scale : ℝ} (positiveScale : 0 < scale) :
    Integrable (fun input => Q input *
      (definition73AllEdgeProfileFluxProduct presentations epsilon
        (definition73ScaledLocalResidualProfiles profiles scale)
        (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv full input)).toReal)
      (definition73RealAssociatedLebesgueVolume d M) := by
  let fullChart := definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv (d := d) full
  let historyChart := definition73AtomOutputHistoryMeasurableEquiv (d := d) hpath presentations
  let test := fun history : Definition73BottomEndPhaseConfiguration d M ×
      (M.Atom → Definition73LocalPhaseTimeOutput d) =>
    Q (fullChart.symm (historyChart.symm history))
  have joint := integrable_definition73LiteralResidual_scaledPrintedFlux_joint
    schedule hpath presentations positive test
    (continuous_definition73FullRealHistoryPullback full hpath presentations continuousQ)
    (hasCompactSupport_definition73FullRealHistoryPullback full hpath presentations compactQ)
    (definition73ProductResidualProfile profiles)
    (definition73ProductResidualProfile_nonneg profiles nonnegative)
    (integral_definition73ProductResidualProfile_eq_one profiles unitMass) scale positiveScale
  have pull := (fullHistoryVolume full hpath presentations).integrable_comp_of_integrable joint
  apply pull.congr
  exact Filter.Eventually.of_forall fun input => by
    dsimp only
    rw [definition73ScaledProfileFluxProduct_fullReal_eq full hpath presentations epsilon profiles
      nonnegative positiveScale input]
    simp only [Function.comp_def, MeasurableEquiv.trans_apply, test, fullChart, historyChart,
      MeasurableEquiv.symm_apply_apply]
    ring

end
end Boltzmann.Molecule
