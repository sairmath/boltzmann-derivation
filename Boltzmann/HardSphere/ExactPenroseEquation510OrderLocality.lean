module

public import Boltzmann.HardSphere.ExactPenroseEquation510
public import Boltzmann.HardSphere.PartialDynamicsDisjointOperators

/-!
# Locality of the certified overlap-order indicator in equation (5.10)

The current certified refinement of the `1_prec` event is witnessed by a
complete topological reduction
of the one-layer molecule trajectory.  That trajectory is constructed only
from the restriction of the ambient configuration to the particle set in the
exact ambient realization.  Consequently the event, and hence its proposition
indicator, depends only on those particle coordinates.  This locality result
does not supply the unproved converse from the literal order predicate to the
full certified schedule.

The proof below transports the entire reduction together with its particle-line
and O-atom event-pair laws.  It does not replace the certified schedule by a
weaker list of overlap times.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open Boltzmann.Molecule
open scoped NNReal

noncomputable section

/-- Equal restrictions to the exact ambient particle set give equivalent
certified overlap-order events.  The transported witness retains the complete
associated topological reduction, its particle-line identification, and its
individual O-atom event-pair identification. -/
theorem definition57ExactCertifiedOverlapOrderEvent_iff_of_restrict_eq
    {d N ell : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    (truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau Lambda Gamma rule)
    (M : Definition57OneLayerMolecule ell)
    (ambient : Definition57ExactAmbientRealization N M)
    (first second : Definition51FullConfiguration d N)
    (hrestriction :
      definition51RestrictConfiguration ambient.particleSet first =
        definition51RestrictConfiguration ambient.particleSet second) :
    Definition57ExactCertifiedOverlapOrderEvent
        truncated M ambient first ↔
      Definition57ExactCertifiedOverlapOrderEvent
        truncated M ambient second := by
  classical
  have htrajectory :
      definition57ExactMoleculePartialTrajectory truncated M ambient first =
        definition57ExactMoleculePartialTrajectory truncated M ambient second := by
    funext time
    unfold definition57ExactMoleculePartialTrajectory
    rw [hrestriction]
  let SchedulePackage
      (trajectory : RawTrajectory d M.molecule.data.incidence.lineCount) :=
    PSigma fun reduction : AssociatedTopologicalReduction
        M.molecule.data epsilon trajectory tau ↦
      (∀ edge : M.molecule.data.incidence.Edge,
        (reduction.segmentPieceEquiv
          (M.molecule.data.incidence.maximalOvSegmentOf edge)).1.particle =
            Identity.equivFin
              (M.molecule.data.incidence.lineOfEdge edge)) ∧
      (∀ atom : Definition57LayerOAtom M,
        (reduction.events.overlapEmbedding atom.1).pair =
          definition57ExactOAtomParticlePair M atom)
  have transfer : ∀
      (source target : Definition51FullConfiguration d N),
      definition57ExactMoleculePartialTrajectory truncated M ambient source =
          definition57ExactMoleculePartialTrajectory truncated M ambient target →
        Nonempty (Definition57ExactCertifiedOverlapSchedule
          truncated M ambient source) →
          Nonempty (Definition57ExactCertifiedOverlapSchedule
            truncated M ambient target) := by
    intro source target hsourceTarget
    rintro ⟨schedule⟩
    let sourcePackage : SchedulePackage
        (definition57ExactMoleculePartialTrajectory
          truncated M ambient source) :=
      ⟨schedule.reduction, schedule.particleLines, schedule.event_pair_eq⟩
    let targetPackage : SchedulePackage
        (definition57ExactMoleculePartialTrajectory
          truncated M ambient target) :=
      hsourceTarget ▸ sourcePackage
    exact ⟨{
      reduction := targetPackage.fst
      particleLines := targetPackage.snd.1
      event_pair_eq := targetPackage.snd.2 }⟩
  constructor
  · exact transfer first second htrajectory
  · exact transfer second first htrajectory.symm

/-- The certified `1_prec` proposition indicator depends only on the
particle coordinates selected by the ambient realization. -/
theorem definition57ExactCertifiedOverlapOrderIndicator_dependsOnly_particleSet
    {d N ell : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    (truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau Lambda Gamma rule)
    (M : Definition57OneLayerMolecule ell)
    (ambient : Definition57ExactAmbientRealization N M) :
    Definition51FunctionDependsOnlyOn ambient.particleSet
      (fun z0 : Definition51FullConfiguration d N ↦
        definition57PropositionIndicator
          (Definition57ExactCertifiedOverlapOrderEvent
            truncated M ambient z0)) := by
  classical
  intro first second hrestriction
  unfold definition57PropositionIndicator
  exact if_congr
    (definition57ExactCertifiedOverlapOrderEvent_iff_of_restrict_eq
      truncated M ambient first second hrestriction) rfl rfl

end

end Boltzmann.HardSphere
