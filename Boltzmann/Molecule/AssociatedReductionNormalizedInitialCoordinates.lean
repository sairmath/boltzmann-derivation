module

public import Boltzmann.Molecule.AssociatedReductionInitialBottomPhases
public import Boltzmann.Molecule.Definition73InputSignIsolation
public import Boltzmann.Molecule.Definition73RegularClockCoordinates

/-!
# Exact normalized initial coordinates of an actual reduction

Locked source: arXiv:2408.07818v3, Definitions 3.3 and 3.6--3.8,
Definition 7.3 and Remark 7.4(1), printed pages 26--28 and 64.
An actual reduction with the original normalized particle count induces
its own line/particle equivalence. For ANY existing normalized labeling,
the original bottom chart reads the actual initial configuration after
the literal permutation labels.symm.trans r.lineParticleEquiv.

This permutation sends an externally labeled coordinate back to its
original line and then to that line's actual physical particle. Choosing
the induced labeling itself cancels the permutation. No equality between
arbitrary external labels and actual owners is assumed or concluded.

The absolute paper-clock bottom is obtained by free transport through
MINUS the actual origin, after the same permutation. The final theorem
expresses the complete original bottom tuple through the inverse EXISTING
bottom-to-normalized chart and the EXISTING bottom clock equivalence.
All original bottom ends, including empty ends, are retained. These are
pointwise coordinate identities, not measure assertions, physical-flow
uniqueness, a prescribed-dynamics/oracle identification, or a change to the
separate printed spatial sign in equation (7.8).
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.AssociatedTopologicalReduction

open Boltzmann.HardSphere
open scoped NNReal

noncomputable section

variable {d : ℕ} {data : MoleculeData} {epsilon : ℝ}
  {gamma : RawTrajectory d data.incidence.lineCount} {tau : ℝ≥0}

/-- The existing normalized local-bottom chart reads the actual initial
configuration through the reduction-induced permutation of physical labels. -/
theorem normalizedLocalBottom_eq_initial_relabel
    (r : AssociatedTopologicalReduction data epsilon gamma tau)
    (labels : NormalizedLineLabeling data.incidence) :
    definition73NormalizedBottomEndConfiguration
        r.moleculeWellFormed.lineEndWellFormed labels r.localClockEdgePhase =
      fun particle ↦ gamma 0 ((labels.symm.trans r.lineParticleEquiv) particle) := by
  funext particle
  obtain ⟨line, rfl⟩ := labels.surjective particle
  rw [definition73NormalizedBottomEndConfiguration_apply]
  simpa only [Equiv.trans_apply, Equiv.symm_apply_apply, lineParticleEquiv_apply] using
    r.localClockEdgePhase_bottomEndOf_eq_initial line

/-- Absolute paper-clock normalization applies the exact negative-origin
free transport to that same relabeled actual initial configuration. -/
theorem normalizedAbsoluteBottom_eq_initial_relabel
    (r : AssociatedTopologicalReduction data epsilon gamma tau)
    (labels : NormalizedLineLabeling data.incidence) :
    definition73NormalizedBottomEndConfiguration
        r.moleculeWellFormed.lineEndWellFormed labels r.absoluteClockEdgePhase =
      fun particle ↦ Kinetic.freeTransport (-r.realClockOrigin)
        (gamma 0 ((labels.symm.trans r.lineParticleEquiv) particle)) := by
  funext particle
  obtain ⟨line, rfl⟩ := labels.surjective particle
  rw [definition73NormalizedBottomEndConfiguration_apply]
  simpa only [Equiv.trans_apply, Equiv.symm_apply_apply, lineParticleEquiv_apply] using
    r.absoluteClockEdgePhase_bottomEndOf_eq_initial line

/-- The actual original bottom tuple is exactly the clocked inverse of
the existing normalized chart, applied to the correctly permuted gamma(0). -/
theorem absoluteBottom_eq_clocked_inverse_normalizedInitial
    (r : AssociatedTopologicalReduction data epsilon gamma tau)
    (labels : NormalizedLineLabeling data.incidence) :
    definition73BottomEndPhaseRestriction r.absoluteClockEdgePhase =
      definition73BottomClockOriginMeasurableEquiv r.realClockOrigin
        ((definition73BottomEndToNormalizedConfigurationMeasurableEquiv
          r.moleculeWellFormed.lineEndWellFormed labels d).symm
            (fun particle ↦ gamma 0 ((labels.symm.trans r.lineParticleEquiv) particle))) := by
  change definition73BottomClockOriginMeasurableEquiv r.realClockOrigin
    (definition73BottomEndPhaseRestriction r.localClockEdgePhase) = _
  apply congrArg (definition73BottomClockOriginMeasurableEquiv
    (d := d) (M := data.incidence) r.realClockOrigin)
  apply (definition73BottomEndToNormalizedConfigurationMeasurableEquiv
    r.moleculeWellFormed.lineEndWellFormed labels d).injective
  rw [MeasurableEquiv.apply_symm_apply]
  exact r.normalizedLocalBottom_eq_initial_relabel labels

end

end Boltzmann.Molecule.AssociatedTopologicalReduction
