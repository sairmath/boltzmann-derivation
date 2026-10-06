module

public import Boltzmann.Molecule.Section5ReductionFiniteHistory
public import Boltzmann.HardSphere.Section5CausalReplayGoverning

/-!
# The actual C-reduction collision law without a separate regularity premise

Source: Definition 3.17 and Definition 3.8(1), pp.27--30,
arXiv:2408.07818v3. The genuine reduction supplies finite collisions on
its own original closed horizon. Explicit global admissibility is retained
because the governing carrier uses a global admissible extension.
This identifies the total finite-replay rule on every such query without
an additional regularity, replay-success, or selector-coherence premise.
It is not flow existence or the converse Footnote-6 geometric construction.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.AssociatedTopologicalReduction
open Boltzmann.HardSphere
open scoped NNReal
noncomputable section

/-- The total causal rule is the genuine completed-atom gate, with
finiteness derived from the reduction instead of assumed independently. -/
theorem section5_causalReplayGate_iff_of_admissible
    {data : MoleculeData} {d : ℕ} {epsilon : ℝ} {tau query : ℝ≥0}
    {gamma : RawTrajectory d data.incidence.lineCount}
    (reduction : AssociatedTopologicalReduction data epsilon gamma tau)
    (admissible : AdmissibleTrajectory epsilon gamma)
    (bound : query ≤ associatedTransportTime data tau)
    (onlyC : data.IsCMolecule)
    (pair : DistinctParticlePair data.incidence.lineCount) :
    section5CausalReplayGoverning reduction.lineParticleEquiv query
        (admissibleHistoryOfTrajectory gamma admissible query) pair = true ↔
      MoleculePrescribedGate data reduction.lineParticleEquiv
        (reduction.completedBefore query) pair := by
  exact section5CausalReplayGoverning_actualReduction_iff reduction
    (reduction.section5_regularTrajectoryOn_of_admissible admissible query bound)
    bound onlyC pair

/-- The original NONSTRICT pair collision equivalence at every query of
the same actual C-reduction, including both original horizon endpoints. -/
theorem section5_causalReplayCollision_iff_of_admissible
    {data : MoleculeData} {d : ℕ} {epsilon : ℝ} {tau query : ℝ≥0}
    {gamma : RawTrajectory d data.incidence.lineCount}
    (reduction : AssociatedTopologicalReduction data epsilon gamma tau)
    (admissible : AdmissibleTrajectory epsilon gamma)
    (bound : query ≤ associatedTransportTime data tau)
    (onlyC : data.IsCMolecule)
    (pair : DistinctParticlePair data.incidence.lineCount) :
    ParticlePairCollisionAt epsilon gamma query pair ↔
      ParticlePairPrecollisionalAt epsilon gamma query pair ∧
        section5CausalReplayGoverning reduction.lineParticleEquiv query
          (admissibleHistoryOfTrajectory gamma admissible query) pair = true := by
  rw [reduction.section5_causalReplayGate_iff_of_admissible admissible bound onlyC pair]
  exact reduction.section5_particlePairCollision_iff_completedBeforeGate query bound pair

end
end Boltzmann.Molecule.AssociatedTopologicalReduction

