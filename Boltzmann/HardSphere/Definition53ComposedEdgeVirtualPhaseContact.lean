module

public import Boltzmann.HardSphere.InteractionIndicators
public import Boltzmann.Molecule.TrajectoryPieceVirtualPhaseContact

/-!
# Exact affine readers for the actual composed edge contact

Locked source: Definition 5.3(3) and Remark 5.4. The trajectory used here is
the composition of the two disjoint partial dynamics, not the partial
dynamics on their union. Its coordinate on either molecule is read through
the actual subset flow and the actual particle-line labeling. At a time in
the selected edge piece, this is free transport of that piece's existing
virtual phase.

The final equivalence retains the original time interval and both exact
piece memberships. The pre-collisional sign remains non-strict. No first
contact, uniqueness, regularity, positive diameter, or identification with
an independently supplied affine trajectory is assumed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule
open scoped NNReal

noncomputable section

variable {d N ell : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}

/-- The canonical molecule edge coordinate reads its exact physical subset
coordinate, without any identification of different partial flows. -/
theorem definition53MoleculePartialTrajectory_edgeParticle_eq_partialFlow
    (truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau Lambda Gamma rule)
    (M : Definition53OneLayerCMolecule N ell)
    (z0 : Definition51FullConfiguration d N) (time : ℝ≥0)
    (edge : M.data.incidence.Edge) :
    definition53MoleculePartialTrajectory truncated M z0 time
        (M.edgeParticle edge) =
      definition51PartialFlowMap truncated.partialDynamics M.particleSet time
        (definition51RestrictConfiguration M.particleSet z0)
        (M.lineLabelEquiv (M.data.incidence.lineOfEdge edge)) := by
  change
    (definition51PartialDynamicsCertificate truncated.partialDynamics M.particleSet
      (definition51RestrictConfiguration M.particleSet z0)).trajectory time
        (M.lineToSubsetIndexEquiv (Identity.equivFin
          (M.data.incidence.lineOfEdge edge))) =
    (definition51PartialDynamicsCertificate truncated.partialDynamics M.particleSet
      (definition51RestrictConfiguration M.particleSet z0)).trajectory time
        ((Fintype.equivFin _) (M.lineLabelEquiv
          (M.data.incidence.lineOfEdge edge)))
  simp only [Definition53OneLayerCMolecule.lineToSubsetIndexEquiv,
    Equiv.trans_apply, Equiv.symm_apply_apply]

/-- The first edge coordinate of the actual two-block composition is the
first molecule's partial trajectory, for every time. -/
theorem definition53ComposedUnionTrajectory_firstEdgeParticle
    (truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau Lambda Gamma rule)
    (molecules : Definition53DisjointMoleculePair N ell)
    (z0 : Definition51FullConfiguration d N) (time : ℝ≥0)
    (edge : molecules.first.data.incidence.Edge) :
    definition53ComposedUnionTrajectory truncated molecules z0 time
        (molecules.firstEdgeParticle edge) =
      definition53MoleculePartialTrajectory truncated molecules.first z0 time
        (molecules.first.edgeParticle edge) := by
  rw [definition53MoleculePartialTrajectory_edgeParticle_eq_partialFlow]
  have hflow := definition51AmbientComposedPartialFlowMap_apply_mem
    truncated.partialDynamics molecules.composedSubsets time z0 (0 : Fin 2)
    (molecules.first.lineLabelEquiv
      (molecules.first.data.incidence.lineOfEdge edge)).1
    (by simpa only [Definition53DisjointMoleculePair.composedSubsets_zero] using
      (molecules.first.lineLabelEquiv
        (molecules.first.data.incidence.lineOfEdge edge)).2)
  change definition51AmbientComposedPartialFlowMap truncated.partialDynamics
      molecules.composedSubsets time z0
      (molecules.first.lineLabelEquiv
        (molecules.first.data.incidence.lineOfEdge edge)).1 =
    definition51PartialFlowMap truncated.partialDynamics molecules.first.particleSet time
      (definition51RestrictConfiguration molecules.first.particleSet z0)
      (molecules.first.lineLabelEquiv
        (molecules.first.data.incidence.lineOfEdge edge)) at hflow
  simpa only [definition53ComposedUnionTrajectory,
    Definition53DisjointMoleculePair.firstEdgeParticle,
    Definition53DisjointMoleculePair.unionLabelEquivFin,
    definition51SubsetConfigurationEquiv, canonicalFiniteLabelConfigurationEquiv,
    finiteLabelConfigurationEquiv, Equiv.symm_apply_apply,
    definition51RestrictConfiguration,
    Definition53DisjointMoleculePair.firstLabelInUnion, Equiv.coe_fn_mk] using hflow

/-- The second edge coordinate of the actual two-block composition is the
second molecule's partial trajectory, for every time. -/
theorem definition53ComposedUnionTrajectory_secondEdgeParticle
    (truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau Lambda Gamma rule)
    (molecules : Definition53DisjointMoleculePair N ell)
    (z0 : Definition51FullConfiguration d N) (time : ℝ≥0)
    (edge : molecules.second.data.incidence.Edge) :
    definition53ComposedUnionTrajectory truncated molecules z0 time
        (molecules.secondEdgeParticle edge) =
      definition53MoleculePartialTrajectory truncated molecules.second z0 time
        (molecules.second.edgeParticle edge) := by
  rw [definition53MoleculePartialTrajectory_edgeParticle_eq_partialFlow]
  have hflow := definition51AmbientComposedPartialFlowMap_apply_mem
    truncated.partialDynamics molecules.composedSubsets time z0 (1 : Fin 2)
    (molecules.second.lineLabelEquiv
      (molecules.second.data.incidence.lineOfEdge edge)).1
    (by simpa only [Definition53DisjointMoleculePair.composedSubsets_one] using
      (molecules.second.lineLabelEquiv
        (molecules.second.data.incidence.lineOfEdge edge)).2)
  change definition51AmbientComposedPartialFlowMap truncated.partialDynamics
      molecules.composedSubsets time z0
      (molecules.second.lineLabelEquiv
        (molecules.second.data.incidence.lineOfEdge edge)).1 =
    definition51PartialFlowMap truncated.partialDynamics molecules.second.particleSet time
      (definition51RestrictConfiguration molecules.second.particleSet z0)
      (molecules.second.lineLabelEquiv
        (molecules.second.data.incidence.lineOfEdge edge)) at hflow
  simpa only [definition53ComposedUnionTrajectory,
    Definition53DisjointMoleculePair.secondEdgeParticle,
    Definition53DisjointMoleculePair.unionLabelEquivFin,
    definition51SubsetConfigurationEquiv, canonicalFiniteLabelConfigurationEquiv,
    finiteLabelConfigurationEquiv, Equiv.symm_apply_apply,
    definition51RestrictConfiguration,
    Definition53DisjointMoleculePair.secondLabelInUnion, Equiv.coe_fn_mk] using hflow

namespace Definition53InteractionContext

variable (context : Definition53InteractionContext
    d N ell epsilon tau Lambda Gamma rule)

/-- On the first edge's genuine piece carrier, its composed phase is free
transport of that exact piece's virtual phase. -/
theorem firstEdgeComposedPhase_eq_freeTransport_virtualPhase
    (edge : context.molecules.first.data.incidence.Edge)
    {time : ℝ≥0} (htime : time ∈ (context.firstEdgePiece edge).times) :
    definition53ComposedUnionTrajectory context.truncated context.molecules
        context.initialConfiguration time
        (context.molecules.firstEdgeParticle edge) =
      Kinetic.freeTransport (time : ℝ)
        (context.firstEdgePiece edge).virtualPhase := by
  rw [definition53ComposedUnionTrajectory_firstEdgeParticle]
  have hpiece := (context.firstEdgePiece edge).eq_freeTransport_virtualPhase htime
  rw [context.firstEdgePiece_particle edge] at hpiece
  exact hpiece

/-- On the second edge's genuine piece carrier, its composed phase is free
transport of that exact piece's virtual phase. -/
theorem secondEdgeComposedPhase_eq_freeTransport_virtualPhase
    (edge : context.molecules.second.data.incidence.Edge)
    {time : ℝ≥0} (htime : time ∈ (context.secondEdgePiece edge).times) :
    definition53ComposedUnionTrajectory context.truncated context.molecules
        context.initialConfiguration time
        (context.molecules.secondEdgeParticle edge) =
      Kinetic.freeTransport (time : ℝ)
        (context.secondEdgePiece edge).virtualPhase := by
  rw [definition53ComposedUnionTrajectory_secondEdgeParticle]
  have hpiece := (context.secondEdgePiece edge).eq_freeTransport_virtualPhase htime
  rw [context.secondEdgePiece_particle edge] at hpiece
  exact hpiece

end Definition53InteractionContext

/-- The actual Definition-5.3 contact is exactly a contact between the two
actual edge-piece affine orbits, retaining all original carrier conditions. -/
theorem definition53EdgePrecollisionAt_iff_freeTransport_virtualPhases
    (context : Definition53InteractionContext
      d N ell epsilon tau Lambda Gamma rule)
    (firstEdge : context.molecules.first.data.incidence.Edge)
    (secondEdge : context.molecules.second.data.incidence.Edge)
    (time : ℝ≥0) :
    Definition53EdgePrecollisionAt context firstEdge secondEdge time ↔
      time ∈ Set.Icc 0 tau ∧
        time ∈ (context.firstEdgePiece firstEdge).times ∧
        time ∈ (context.secondEdgePiece secondEdge).times ∧
        Precollisional epsilon
          (Kinetic.freeTransport (time : ℝ)
            (context.firstEdgePiece firstEdge).virtualPhase)
          (Kinetic.freeTransport (time : ℝ)
            (context.secondEdgePiece secondEdge).virtualPhase) := by
  unfold Definition53EdgePrecollisionAt
  apply and_congr_right
  intro _
  apply and_congr_right
  intro hfirst
  apply and_congr_right
  intro hsecond
  rw [Definition53DisjointMoleculePair.edgeParticlePair,
    particlePairPrecollisionalAt_distinctParticlePair_iff]
  have hne : context.molecules.firstEdgeParticle firstEdge ≠
      context.molecules.secondEdgeParticle secondEdge := by
    apply context.molecules.unionLabelEquivFin.injective.ne
    exact context.molecules.firstLabelInUnion_ne_secondLabelInUnion _ _
  unfold PrecollisionalAt Precollisional
  apply exists_congr
  intro normal
  rw [context.firstEdgeComposedPhase_eq_freeTransport_virtualPhase firstEdge hfirst,
    context.secondEdgeComposedPhase_eq_freeTransport_virtualPhase secondEdge hsecond]
  exact and_iff_right hne

/-- Every actual edge contact supplies the same two affine phases with the
paper's non-strict pre-collisional condition. -/
theorem definition53EdgePrecollisionAt_precollisional_virtualPhases
    (context : Definition53InteractionContext
      d N ell epsilon tau Lambda Gamma rule)
    (firstEdge : context.molecules.first.data.incidence.Edge)
    (secondEdge : context.molecules.second.data.incidence.Edge)
    {time : ℝ≥0}
    (hcontact : Definition53EdgePrecollisionAt context firstEdge secondEdge time) :
    Precollisional epsilon
      (Kinetic.freeTransport (time : ℝ)
        (context.firstEdgePiece firstEdge).virtualPhase)
      (Kinetic.freeTransport (time : ℝ)
        (context.secondEdgePiece secondEdge).virtualPhase) :=
  ((definition53EdgePrecollisionAt_iff_freeTransport_virtualPhases
    context firstEdge secondEdge time).mp hcontact).2.2.2

end

end Boltzmann.HardSphere
