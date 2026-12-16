module

public import Boltzmann.HardSphere.Section5ActualAEPartialDynamics
public import Boltzmann.HardSphere.Section5CausalReductionCollisionLaw
public import Boltzmann.Molecule.AssociatedReductionCollisionTimeInjectivity

/-!
# The topological event in the body of Definition 5.3(1)

The paper's main definition uses the actual truncated subset trajectory,
its genuine associated topological reduction, and the original particle
labels. The frozen `MoleculeReductionWitness` additionally stores the
ungated Footnote 7 clause. Here these two conditions are named separately;
only the implication from the stronger witness is asserted.

The reduction already enumerates ALL actual collisions. Its original
completed-atom gate detects the actual collision law on the closed window,
without forcing every precollision to collide. This is not yet the (5.2)
partition producer or the converse for arbitrary geometric relative prefixes.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Section5ActualAE
open Classical Boltzmann.Molecule
open scoped NNReal
noncomputable section

/-- The exact topological condition in Definition 5.3(1)'s main sentence,
on a specified trajectory in the molecule's original particle chart. -/
structure TopologicalMoleculeWitness {d N ell : ℕ} {epsilon : ℝ} (tau : ℝ≥0)
    (M : Definition53OneLayerCMolecule N ell)
    (gamma : RawTrajectory d M.data.incidence.lineCount) where
  reduction : AssociatedTopologicalReduction M.data epsilon gamma tau
  particleLines : Definition53ReductionMatchesParticleLines M reduction

/-- Definition 5.3(1)'s body event, without the separate stronger clause. -/
def TopologicalMoleculeEvent {d N ell : ℕ} {epsilon : ℝ} (tau : ℝ≥0)
    (M : Definition53OneLayerCMolecule N ell)
    (gamma : RawTrajectory d M.data.incidence.lineCount) : Prop :=
  Nonempty (TopologicalMoleculeWitness (epsilon := epsilon) tau M gamma)

/-- The body event evaluated on the existing actual subset representative. -/
def actualTopologicalMoleculeEvent {d N ell : ℕ} (hd : 2 ≤ d) {epsilon : ℝ}
    (positive : 0 < epsilon) (Lambda Gamma : ℕ) (tau : ℝ≥0)
    (M : Definition53OneLayerCMolecule N ell)
    (initial : Definition51FullConfiguration d N) : Prop :=
  TopologicalMoleculeEvent (epsilon := epsilon) tau M
    (moleculePartialTrajectory hd positive Lambda Gamma M initial)

/-- The real-valued indicator of the body event on the original input. -/
def actualTopologicalMoleculeIndicator {d N ell : ℕ} (hd : 2 ≤ d) {epsilon : ℝ}
    (positive : 0 < epsilon) (Lambda Gamma : ℕ) (tau : ℝ≥0)
    (M : Definition53OneLayerCMolecule N ell)
    (initial : Definition51FullConfiguration d N) : ℝ :=
  if actualTopologicalMoleculeEvent hd positive Lambda Gamma tau M initial then 1 else 0

/-- Forget the stronger ungated Footnote 7 condition. -/
def MoleculeReductionWitness.toTopological {d N ell : ℕ} {epsilon : ℝ} {tau : ℝ≥0}
    {M : Definition53OneLayerCMolecule N ell}
    {gamma : RawTrajectory d M.data.incidence.lineCount}
    (witness : MoleculeReductionWitness (epsilon := epsilon) tau M gamma) :
    TopologicalMoleculeWitness (epsilon := epsilon) tau M gamma :=
  ⟨witness.reduction, witness.particleLines⟩

/-- The frozen strong actual event is a subevent of the main definition. -/
theorem actualTopologicalMoleculeEvent_of_footnoteEvent
    {d N ell : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    {Lambda Gamma : ℕ} {tau : ℝ≥0} {M : Definition53OneLayerCMolecule N ell}
    {initial : Definition51FullConfiguration d N}
    (event : actualMoleculeEvent hd positive Lambda Gamma tau M initial) :
    actualTopologicalMoleculeEvent hd positive Lambda Gamma tau M initial :=
  event.elim fun witness => ⟨witness.toTopological⟩

namespace TopologicalMoleculeWitness
variable {d N ell : ℕ} {epsilon : ℝ} {tau : ℝ≥0}
  {M : Definition53OneLayerCMolecule N ell}
  {gamma : RawTrajectory d M.data.incidence.lineCount}
  (witness : TopologicalMoleculeWitness (epsilon := epsilon) tau M gamma)

/-- The body event fixes the physical chart without Footnote 7. -/
theorem lineParticleEquiv_eq : witness.reduction.lineParticleEquiv = Identity.equivFin := by
  apply Equiv.ext
  intro line
  change witness.reduction.lineParticle line = Identity.equivFin line
  have owner := witness.particleLines (M.wellFormed.lineEndWellFormed.bottomEndOf line).1
  change witness.reduction.lineParticle line =
    M.edgeParticle (M.wellFormed.lineEndWellFormed.bottomEndOf line).1 at owner
  simpa only [Definition53OneLayerCMolecule.edgeParticle,
    M.wellFormed.lineEndWellFormed.lineOfEdge_bottomEndOf] using owner

/-- Every actual collision in the original closed window has a unique
original C-atom at that time. This is collision completeness, not an
assertion that an arbitrary precollision is an actual collision. -/
theorem collisionAtom_existsUnique {time : ℝ≥0} (bounded : time ≤ tau)
    (collision : CollisionAt epsilon gamma time) :
    ∃! atom : M.data.incidence.CollisionAtom,
      witness.reduction.events.eventTime atom.1 = time := by
  let event : CollisionOccurrenceOn epsilon gamma (associatedTransportTime M.data tau) :=
    ⟨time, ⟨zero_le, (M.associatedTransportTime_eq tau).symm ▸ bounded⟩, collision⟩
  let atom := witness.reduction.events.collisionEquiv.symm event
  have clock : witness.reduction.events.eventTime atom.1 = time := by
    rw [witness.reduction.events.collision_time]
    exact congrArg CollisionOccurrenceOn.time
      (witness.reduction.events.collisionEquiv.apply_symm_apply event)
  refine ⟨atom, clock, ?_⟩
  intro other otherClock
  apply Subtype.ext
  exact witness.reduction.eventTime_injective_of_isCMolecule M.isCMolecule
    (otherClock.trans clock.symm)

/-- The complete body reduction supplies the correct collision law with
its actual strict completed set, keeping the original non-strict contact. -/
theorem collision_iff_completedGate (time : ℝ≥0) (bounded : time ≤ tau)
    (pair : DistinctParticlePair M.data.incidence.lineCount) :
    ParticlePairCollisionAt epsilon gamma time pair ↔
      ParticlePairPrecollisionalAt epsilon gamma time pair ∧
        MoleculePrescribedGate M.data Identity.equivFin
          (witness.reduction.completedBefore time) pair := by
  have result := witness.reduction.section5_particlePairCollision_iff_completedBeforeGate
    time ((M.associatedTransportTime_eq tau).symm ▸ bounded) pair
  rwa [witness.lineParticleEquiv_eq] at result

include witness in
/-- On the same admissible path, the existing causal replay rule has the
body reduction's collision law. Arbitrary geometric-prefix acceptance
is a separate condition and is not identified by this theorem. -/
theorem collision_iff_causalReplay (admissible : AdmissibleTrajectory epsilon gamma)
    (time : ℝ≥0) (bounded : time ≤ tau)
    (pair : DistinctParticlePair M.data.incidence.lineCount) :
    ParticlePairCollisionAt epsilon gamma time pair ↔
      ParticlePairPrecollisionalAt epsilon gamma time pair ∧
        section5CausalReplayGoverning (data := M.data) Identity.equivFin time
          (admissibleHistoryOfTrajectory gamma admissible time) pair = true := by
  have result := Boltzmann.Molecule.AssociatedTopologicalReduction.section5_causalReplayCollision_iff_of_admissible
    witness.reduction
    admissible ((M.associatedTransportTime_eq tau).symm ▸ bounded) M.isCMolecule pair
  rwa [witness.lineParticleEquiv_eq] at result

end TopologicalMoleculeWitness
end
end Boltzmann.HardSphere.Section5ActualAE
