module

public import Boltzmann.Molecule.Definition317RelativePrefixEarlyIdentity

/-!
# Actual early clocks of every arbitrary relative candidate on one conull set

The physical-initial strict-domain theorem precedes all actual C-reductions,
closed queries and genuine relative candidates. Full early-layer coverage
constructs the retained atom, and the proved eventwise identity fixes its
candidate time to that SAME original atom's actual physical clock.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Definition317RelativePrefixEarlyClockAE
open Classical Boltzmann.HardSphere MeasureTheory
open Definition317RelativePrefixEarlyCoverage Definition317RelativePrefixEarlyIdentity
open Definition317RelativeActualPrefixEvents
open scoped NNReal
noncomputable section

/-- ONE original physical-input conull set fixes the SAME original atom's
clock in every arbitrary relative candidate, for all layers strictly below
its final clipped layer. Retention and clock identity are both conclusions.
The candidate uses the actual whole reduction's physical labeling. -/
theorem ae_actualReduction_early_candidate_atom_clocks
    {d : ℕ} {ambient : MoleculeData} (wf : ambient.WellFormed) (onlyC : ambient.IsCMolecule)
    (hd : 0 < d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth) :
    ∀ᵐ initial : Configuration d ambient.incidence.lineCount ∂volume,
      ∀ (gamma : RawTrajectory d ambient.incidence.lineCount)
        (whole : AssociatedTopologicalReduction ambient epsilon gamma tau.1),
        gamma 0 = initial → AdmissibleTrajectory epsilon gamma →
          ∀ (query : ℝ≥0), query ≤ associatedTransportTime ambient tau.1 →
            ∀ (candidate : CompletedPrescribedCMoleculeReductionCandidate epsilon
                (historyFreeContinuation (restrictTrajectory gamma query)) tau.1 query)
              (completed : AtomSubmolecule ambient)
              (relative : CompletedPrescribedCandidateSubmoleculeRealization whole.lineParticleEquiv candidate completed)
              (atom : ambient.incidence.Atom),
              (ambient.layers.atomLayer atom).1 - ambient.layers.bounds.ellLo + 1 <
                candidate.data.layers.bounds.ellHi →
                ∃ retained : atom ∈ completed,
                  candidate.reduction.events.eventTime (relative.submoleculeRealization.atomEquiv ⟨atom, retained⟩) =
                    whole.events.eventTime atom := by
  filter_upwards [wf.parentAcyclic.definition73AtomLinearization.ae_definition73PhysicalInitial_actualReduction_regularContact_domain_injective
    wf.linePathWellFormed wf.definition73AtomBranchPresentationFamily hd positive tau] with initial generic
  intro gamma whole initialized admissible query bounded candidate completed relative atom earlier
  have domain := (generic gamma whole initialized).2.1
  have retained := all_early_layers_mem admissible relative whole onlyC bounded domain atom earlier
  have fixed := atomEquivActualCompleted_eq_self_of_early admissible relative whole onlyC bounded domain
    rfl ⟨atom, retained⟩ earlier
  have clock := atomEquivActualCompleted_time admissible relative whole onlyC bounded ⟨atom, retained⟩
  refine ⟨retained, ?_⟩
  rw [fixed] at clock
  exact clock.symm

end
end Boltzmann.Molecule.Definition317RelativePrefixEarlyClockAE
