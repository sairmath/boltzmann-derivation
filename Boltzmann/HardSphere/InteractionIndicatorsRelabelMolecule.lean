import Boltzmann.HardSphere.InteractionIndicators
import Boltzmann.HardSphere.PartialDynamicsRelabelCovariance
import Boltzmann.HardSphere.PenroseOperatorBridge
import Boltzmann.HardSphere.AssociatedReductionIsoAssembly
import Boltzmann.Molecule.AssociatedReductionIsoTransport

/-!
# Relabeling a one-layer C-molecule by an ambient permutation

An ambient label permutation acts on a one-layer C-molecule by carrying
its particle set onto the image and composing its line labeling with the
subset-label correspondence; the abstract carrier and every certificate
are unchanged.  The restriction of an ambient configuration to the image
set is the relabeling of the restriction of the pulled-back
configuration, which is the elementary exchange law feeding the
trajectory covariance of relabeled molecules.

Everything here is proved; no boundary is consumed.
-/

namespace Boltzmann.HardSphere

open Boltzmann.Molecule
open scoped NNReal

noncomputable section

variable {d N ell : ℕ}

/-- The relabeled one-layer C-molecule: same carrier, particle set carried
onto the image, line labeling composed with the correspondence. -/
def definition53RelabelOneLayerCMolecule
    (sigma : Equiv.Perm (Definition46ParticleLabel N))
    (M : Definition53OneLayerCMolecule N ell) :
    Definition53OneLayerCMolecule N ell where
  data := M.data
  wellFormed := M.wellFormed
  isCMolecule := M.isCMolecule
  layer_positive := M.layer_positive
  lowestLayer_eq := M.lowestLayer_eq
  highestLayer_eq := M.highestLayer_eq
  particleSet := M.particleSet.image sigma
  lineLabelEquiv := M.lineLabelEquiv.trans
    (definition51SubsetLabelRelabelEquiv sigma M.particleSet)

/-- The relabeled molecule's particle labels are the permuted labels. -/
@[simp]
theorem definition53RelabelOneLayerCMolecule_particleLabel
    (sigma : Equiv.Perm (Definition46ParticleLabel N))
    (M : Definition53OneLayerCMolecule N ell)
    (line : M.data.incidence.Line) :
    (definition53RelabelOneLayerCMolecule sigma M).particleLabel line =
      sigma (M.particleLabel line) :=
  rfl

/-- Restriction to the image subset is the relabeling of the restriction
of the pulled-back ambient configuration. -/
theorem definition51RestrictConfiguration_image
    (sigma : Equiv.Perm (Definition46ParticleLabel N))
    (lambda : Definition51ParticleSubset N)
    (z0 : Definition51FullConfiguration d N) :
    definition51RestrictConfiguration (lambda.image sigma) z0 =
      definition51RelabelPartialConfiguration sigma
        (definition51RestrictConfiguration lambda
          (fun label => z0 (sigma label))) := by
  funext label
  show z0 label.1 =
    z0 (sigma ((definition51SubsetLabelRelabelEquiv sigma
      lambda).symm label).1)
  exact congrArg z0 (sigma.apply_symm_apply label.1).symm

variable {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
  {rule : Definition51ModifiedEvolutionRule d N epsilon}

/-- The molecule partial trajectory read at one line index is the selected
partial trajectory read at the line's subset label. -/
theorem definition53MoleculePartialTrajectory_eq_partialTrajectory
    (truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau Lambda Gamma rule)
    (M : Definition53OneLayerCMolecule N ell)
    (z0 : Definition51FullConfiguration d N) (t : ℝ≥0)
    (index : Fin M.data.incidence.lineCount) :
    definition53MoleculePartialTrajectory truncated M z0 t index =
      definition51PartialTrajectory truncated.partialDynamics
        M.particleSet
        (definition51RestrictConfiguration M.particleSet z0) t
        (M.lineLabelEquiv (Identity.equivFin.symm index)) :=
  rfl

/-- Under relabel covariance, the molecule partial trajectory of the
relabeled molecule is the molecule partial trajectory of the original
molecule at the pulled-back ambient configuration. -/
theorem definition53MoleculePartialTrajectory_relabel
    {truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau Lambda Gamma rule}
    (hcovariant : Definition51PartialDynamicsRelabelCovariance
      truncated.partialDynamics)
    (sigma : Equiv.Perm (Definition46ParticleLabel N))
    (M : Definition53OneLayerCMolecule N ell)
    (z0 : Definition51FullConfiguration d N) :
    definition53MoleculePartialTrajectory truncated
        (definition53RelabelOneLayerCMolecule sigma M) z0 =
      definition53MoleculePartialTrajectory truncated M
        (fun label => z0 (sigma label)) := by
  funext t index
  rw [definition53MoleculePartialTrajectory_eq_partialTrajectory,
    definition53MoleculePartialTrajectory_eq_partialTrajectory]
  show definition51PartialTrajectory truncated.partialDynamics
      (M.particleSet.image sigma)
      (definition51RestrictConfiguration (M.particleSet.image sigma)
        z0) t
      ((definition51SubsetLabelRelabelEquiv sigma M.particleSet)
        (M.lineLabelEquiv (Identity.equivFin.symm index))) =
    definition51PartialTrajectory truncated.partialDynamics M.particleSet
      (definition51RestrictConfiguration M.particleSet
        (fun label => z0 (sigma label))) t
      (M.lineLabelEquiv (Identity.equivFin.symm index))
  rw [definition51RestrictConfiguration_image sigma M.particleSet z0,
    hcovariant sigma M.particleSet
      (definition51RestrictConfiguration M.particleSet
        (fun label => z0 (sigma label))) t]
  show definition51PartialTrajectory truncated.partialDynamics
      M.particleSet
      (definition51RestrictConfiguration M.particleSet
        (fun label => z0 (sigma label))) t
      ((definition51SubsetLabelRelabelEquiv sigma M.particleSet).symm
        ((definition51SubsetLabelRelabelEquiv sigma M.particleSet)
          (M.lineLabelEquiv (Identity.equivFin.symm index)))) = _
  rw [Equiv.symm_apply_apply]

/-- Under relabel covariance, the truncated molecule event of the
relabeled molecule is the truncated molecule event of the original
molecule at the pulled-back ambient configuration: every clause of a
reduction witness reads the molecule only through its carrier data and
its partial trajectory. -/
theorem definition53TruncatedMoleculeEvent_relabel
    {truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau Lambda Gamma rule}
    (hcovariant : Definition51PartialDynamicsRelabelCovariance
      truncated.partialDynamics)
    (sigma : Equiv.Perm (Definition46ParticleLabel N))
    (M : Definition53OneLayerCMolecule N ell)
    (z0 : Definition51FullConfiguration d N) :
    Definition53TruncatedMoleculeEvent truncated
        (definition53RelabelOneLayerCMolecule sigma M) z0 ↔
      Definition53TruncatedMoleculeEvent truncated M
        (fun label => z0 (sigma label)) := by
  have htraj := definition53MoleculePartialTrajectory_relabel
    hcovariant sigma M z0
  constructor
  · rintro ⟨red, plines, noune⟩
    generalize hg : definition53MoleculePartialTrajectory truncated
      (definition53RelabelOneLayerCMolecule sigma M) z0 = gammaVar
      at red noune
    rw [hg] at htraj
    subst htraj
    exact ⟨red, plines, noune⟩
  · rintro ⟨red, plines, noune⟩
    generalize hg : definition53MoleculePartialTrajectory truncated M
      (fun label => z0 (sigma label)) = gammaVar at red noune
    rw [hg] at htraj
    subst htraj
    exact ⟨red, plines, noune⟩

/-- Two one-layer C-molecules with isomorphic carriers, the same particle
set, and matching line labels have conjugate partial trajectories: the
source trajectory is the pullback of the target trajectory through the
carrier isomorphism's configuration map. -/
theorem definition53MoleculePartialTrajectory_isoConjugate
    {truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau Lambda Gamma rule}
    {first second : Definition53OneLayerCMolecule N ell}
    (iso : MoleculeDataIso first.data second.data)
    (hset : second.particleSet = first.particleSet)
    (hlabel : ∀ line : first.data.incidence.Line,
      (second.lineLabelEquiv (iso.incidenceIso.lineEquiv line)).1 =
        (first.lineLabelEquiv line).1)
    (z0 : Definition51FullConfiguration d N) :
    definition53MoleculePartialTrajectory truncated first z0 =
      fun t => definition57MoleculeDataIsoConfigurationEquiv (d := d) iso
        (definition53MoleculePartialTrajectory truncated second z0 t) := by
  obtain ⟨data₂, wf₂, isC₂, lp₂, lo₂, hi₂, pS₂, lLE₂⟩ := second
  dsimp only at iso hset hlabel ⊢
  subst hset
  funext t index
  rw [definition53MoleculePartialTrajectory_eq_partialTrajectory,
    definition57MoleculeDataIsoConfigurationEquiv_apply,
    definition53MoleculePartialTrajectory_eq_partialTrajectory]
  congr 1
  have hline :
      Identity.equivFin.symm
          (iso.incidenceIso.lineEquiv
            (Identity.equivFin.symm index)).val =
        iso.incidenceIso.lineEquiv (Identity.equivFin.symm index) :=
    Identity.equivFin.symm_apply_apply _
  rw [hline]
  exact Subtype.ext
    (hlabel (Identity.equivFin.symm index)).symm

/-- The conjugate molecule trajectories are pointwise conjugate under the
canonical line-index equivalence. -/
theorem definition53MoleculePartialTrajectory_trajectoryConjugate
    {truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau Lambda Gamma rule}
    {first second : Definition53OneLayerCMolecule N ell}
    (iso : MoleculeDataIso first.data second.data)
    (hset : second.particleSet = first.particleSet)
    (hlabel : ∀ line : first.data.incidence.Line,
      (second.lineLabelEquiv (iso.incidenceIso.lineEquiv line)).1 =
        (first.lineLabelEquiv line).1)
    (z0 : Definition51FullConfiguration d N) :
    TrajectoryConjugate
      (definition53MoleculePartialTrajectory truncated first z0)
      (definition53MoleculePartialTrajectory truncated second z0)
      iso.incidenceIso.lineIndexEquiv := by
  intro t index
  have hvalue := congrFun (congrFun
    (definition53MoleculePartialTrajectory_isoConjugate
      (truncated := truncated) iso hset hlabel z0) t) index
  rw [hvalue, definition57MoleculeDataIsoConfigurationEquiv_apply]
  rfl

/-- Matching particle lines transfers to the transported reduction: the
transported segment-piece assignment reads the second molecule's edge
particles through the line-index conjugation. -/
theorem definition53ReductionMatchesParticleLines_isoTransport
    {truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau Lambda Gamma rule}
    {first second : Definition53OneLayerCMolecule N ell}
    (iso : MoleculeDataIso first.data second.data)
    (hset : second.particleSet = first.particleSet)
    (hlabel : ∀ line : first.data.incidence.Line,
      (second.lineLabelEquiv (iso.incidenceIso.lineEquiv line)).1 =
        (first.lineLabelEquiv line).1)
    (z0 : Definition51FullConfiguration d N)
    {reduction : AssociatedTopologicalReduction first.data epsilon
      (definition53MoleculePartialTrajectory truncated first z0) tau}
    (hmatch : Definition53ReductionMatchesParticleLines first reduction) :
    Definition53ReductionMatchesParticleLines second
      (reduction.isoTransport iso
        (definition53MoleculePartialTrajectory_trajectoryConjugate
          iso hset hlabel z0)
        second.wellFormed) := by
  intro edge₂
  have hseg : iso.incidenceIso.cSkeletonEdgeEquiv.symm
      (second.data.incidence.maximalOvSegmentOf edge₂) =
    first.data.incidence.maximalOvSegmentOf
      (iso.incidenceIso.edgeEquiv.symm edge₂) := by
    apply iso.incidenceIso.cSkeletonEdgeEquiv.injective
    rw [Equiv.apply_symm_apply,
      RawIncidenceIso.cSkeletonEdgeEquiv_maximalOvSegmentOf,
      Equiv.apply_symm_apply]
  show ((iso.incidenceIso.cSkeletonEdgeEquiv.symm.trans
      (reduction.segmentPieceEquiv.trans
        ((definition53MoleculePartialTrajectory_trajectoryConjugate
          iso hset hlabel z0).maximalPieceEquiv.trans
          (maximalPieceHorizonCast
            (associatedTransportTime_eq_of_bounds
              iso.bounds_eq tau)))))
      (second.data.incidence.maximalOvSegmentOf edge₂)).1.particle =
    second.edgeParticle edge₂
  simp only [Equiv.trans_apply, maximalPieceHorizonCast_particle,
    TrajectoryConjugate.maximalPieceEquiv_particle]
  rw [hseg, hmatch (iso.incidenceIso.edgeEquiv.symm edge₂)]
  have hline := iso.incidenceIso.lineOfEdge_map
    (iso.incidenceIso.edgeEquiv.symm edge₂)
  rw [Equiv.apply_symm_apply] at hline
  show iso.incidenceIso.lineIndexEquiv
      (Identity.equivFin (first.data.incidence.lineOfEdge
        (iso.incidenceIso.edgeEquiv.symm edge₂))) =
    Identity.equivFin (second.data.incidence.lineOfEdge edge₂)
  rw [hline]
  show Identity.equivFin (iso.incidenceIso.lineEquiv
      (Identity.equivFin.symm (Identity.equivFin
        (first.data.incidence.lineOfEdge
          (iso.incidenceIso.edgeEquiv.symm edge₂))))) = _
  rw [Equiv.symm_apply_apply]

/-- A represented pre-collision transfers to the transported reduction:
the collision atom, the incident segments, the event time, and the
unordered particle pair all correspond along the isomorphism. -/
theorem definition53PrecollisionRepresentedByMolecule_isoTransport
    {truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau Lambda Gamma rule}
    {first second : Definition53OneLayerCMolecule N ell}
    (iso : MoleculeDataIso first.data second.data)
    (hset : second.particleSet = first.particleSet)
    (hlabel : ∀ line : first.data.incidence.Line,
      (second.lineLabelEquiv (iso.incidenceIso.lineEquiv line)).1 =
        (first.lineLabelEquiv line).1)
    (z0 : Definition51FullConfiguration d N)
    {reduction : AssociatedTopologicalReduction first.data epsilon
      (definition53MoleculePartialTrajectory truncated first z0) tau}
    {time : ℝ≥0}
    {pair : DistinctParticlePair first.data.incidence.lineCount}
    (hrep : Definition53PrecollisionRepresentedByMolecule first reduction
      time pair) :
    Definition53PrecollisionRepresentedByMolecule second
      (reduction.isoTransport iso
        (definition53MoleculePartialTrajectory_trajectoryConjugate
          iso hset hlabel z0)
        second.wellFormed) time
      (distinctLabelPairCongr iso.incidenceIso.lineIndexEquiv pair) := by
  obtain ⟨atom, firstSegment, secondSegment, hfirst, hsecond, htime,
    hpair⟩ := hrep
  refine ⟨iso.incidenceIso.collisionAtomEquiv atom,
    iso.incidenceIso.cSkeletonEdgeEquiv firstSegment,
    iso.incidenceIso.cSkeletonEdgeEquiv secondSegment,
    iso.incidenceIso.incidentAtOnSide_map hfirst,
    iso.incidenceIso.incidentAtOnSide_map hsecond, ?_, ?_⟩
  · exact (AssociatedTopologicalReduction.isoTransport_eventTime iso _
      second.wellFormed reduction atom.1).trans htime
  · rw [distinctLabelPairCongr_coe, hpair, Sym2.map_mk,
      AssociatedTopologicalReduction.isoTransport_segmentPieceEquiv_particle,
      AssociatedTopologicalReduction.isoTransport_segmentPieceEquiv_particle]

/-- Assemble a molecule-reduction witness for the isomorphic molecule:
the reduction, the particle-line matching, and the prohibition of
unrepresented pre-collisions all transport along the isomorphism. -/
noncomputable def definition53MoleculeReductionWitness_isoMap
    {truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau Lambda Gamma rule}
    {first second : Definition53OneLayerCMolecule N ell}
    (iso : MoleculeDataIso first.data second.data)
    (hset : second.particleSet = first.particleSet)
    (hlabel : ∀ line : first.data.incidence.Line,
      (second.lineLabelEquiv (iso.incidenceIso.lineEquiv line)).1 =
        (first.lineLabelEquiv line).1)
    (z0 : Definition51FullConfiguration d N)
    (w : Definition53MoleculeReductionWitness truncated first z0) :
    Definition53MoleculeReductionWitness truncated second z0 where
  reduction := w.reduction.isoTransport iso
    (definition53MoleculePartialTrajectory_trajectoryConjugate
      iso hset hlabel z0)
    second.wellFormed
  particleLines := definition53ReductionMatchesParticleLines_isoTransport
    iso hset hlabel z0 w.particleLines
  noUnexpectedPrecollisions := by
    intro time pair' hIcc hpre'
    have hconj := definition53MoleculePartialTrajectory_trajectoryConjugate
      (truncated := truncated) iso hset hlabel z0
    have hpre : ParticlePairPrecollisionalAt epsilon
        (definition53MoleculePartialTrajectory truncated first z0) time
        ((distinctLabelPairCongr
          iso.incidenceIso.lineIndexEquiv).symm pair') := by
      rw [hconj.particlePairPrecollisionalAt_iff epsilon time,
        Equiv.apply_symm_apply]
      exact hpre'
    have hpush := definition53PrecollisionRepresentedByMolecule_isoTransport
      iso hset hlabel z0
      (w.noUnexpectedPrecollisions time _ hIcc hpre)
    rwa [Equiv.apply_symm_apply] at hpush

/-- The truncated molecule event transfers to an isomorphic molecule. -/
theorem definition53TruncatedMoleculeEvent_isoMap
    {truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau Lambda Gamma rule}
    {first second : Definition53OneLayerCMolecule N ell}
    (iso : MoleculeDataIso first.data second.data)
    (hset : second.particleSet = first.particleSet)
    (hlabel : ∀ line : first.data.incidence.Line,
      (second.lineLabelEquiv (iso.incidenceIso.lineEquiv line)).1 =
        (first.lineLabelEquiv line).1)
    (z0 : Definition51FullConfiguration d N)
    (h : Definition53TruncatedMoleculeEvent truncated first z0) :
    Definition53TruncatedMoleculeEvent truncated second z0 :=
  h.elim fun w =>
    ⟨definition53MoleculeReductionWitness_isoMap iso hset hlabel z0 w⟩

/-- The image family of pairwise disjoint particle subsets under a label
permutation. -/
def definition51RelabelDisjointParticleSubsets
    (sigma : Equiv.Perm (Definition46ParticleLabel N)) {k : ℕ}
    (subsets : Definition51DisjointParticleSubsets N k) :
    Definition51DisjointParticleSubsets N k where
  subset j := (subsets.subset j).image sigma
  pairwise_disjoint i j hij :=
    (Finset.disjoint_image sigma.injective).mpr
      (subsets.pairwise_disjoint i j hij)

/-- Under relabel covariance, the composed ambient flow at the image
family, read at a permuted label, is the composed flow of the pulled-back
configuration at the original label: inside a block this is the
covariance of that block's partial flow, and outside every block both
sides freeze the initial datum. -/
theorem definition51AmbientComposedPartialFlowMap_relabel
    {family : Definition51PartialDynamicsRealization d N epsilon rule}
    (hcovariant : Definition51PartialDynamicsRelabelCovariance family)
    (sigma : Equiv.Perm (Definition46ParticleLabel N)) {k : ℕ}
    (subsets : Definition51DisjointParticleSubsets N k) (t : ℝ≥0)
    (z0 : Definition51FullConfiguration d N)
    (label : Definition46ParticleLabel N) :
    definition51AmbientComposedPartialFlowMap family
        (definition51RelabelDisjointParticleSubsets sigma subsets) t z0
        (sigma label) =
      definition51AmbientComposedPartialFlowMap family subsets t
        (fun current => z0 (sigma current)) label := by
  classical
  by_cases hactive : ∃ j : Fin k, label ∈ subsets.subset j
  · obtain ⟨j, hj⟩ := hactive
    have hj' : sigma label ∈
        (definition51RelabelDisjointParticleSubsets sigma
          subsets).subset j :=
      Finset.mem_image_of_mem sigma hj
    rw [definition51AmbientComposedPartialFlowMap_apply_mem family _ t z0
        j (sigma label) hj',
      definition51AmbientComposedPartialFlowMap_apply_mem family subsets
        t _ j label hj]
    show definition51PartialFlowMap family
        ((subsets.subset j).image sigma) t
        (definition51RestrictConfiguration
          ((subsets.subset j).image sigma) z0)
        ⟨sigma label, hj'⟩ = _
    rw [definition51RestrictConfiguration_image sigma (subsets.subset j)
        z0,
      definition51PartialFlowMap_relabel hcovariant sigma
        (subsets.subset j) t]
    show definition51PartialFlowMap family (subsets.subset j) t
        (definition51RestrictConfiguration (subsets.subset j)
          (fun current => z0 (sigma current)))
        ((definition51SubsetLabelRelabelEquiv sigma
          (subsets.subset j)).symm ⟨sigma label, hj'⟩) = _
    rw [show (definition51SubsetLabelRelabelEquiv sigma
        (subsets.subset j)).symm ⟨sigma label, hj'⟩ =
          ⟨label, hj⟩ from Subtype.ext (sigma.symm_apply_apply label)]
  · have hall : ∀ j : Fin k, label ∉ subsets.subset j :=
      fun j hj => hactive ⟨j, hj⟩
    have hall' : ∀ j : Fin k, sigma label ∉
        (definition51RelabelDisjointParticleSubsets sigma
          subsets).subset j := by
      intro j hj
      rcases Finset.mem_image.mp hj with ⟨current, hcurrent, hvalue⟩
      rw [sigma.injective hvalue] at hcurrent
      exact hall j hcurrent
    rw [definition51AmbientComposedPartialFlowMap_apply_not_mem family _
        t z0 (sigma label) hall',
      definition51AmbientComposedPartialFlowMap_apply_not_mem family
        subsets t _ label hall]

end

end Boltzmann.HardSphere
