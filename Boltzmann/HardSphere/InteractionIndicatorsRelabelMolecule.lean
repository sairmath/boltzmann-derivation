module

public import Boltzmann.HardSphere.InteractionIndicators
public import Boltzmann.HardSphere.PartialDynamicsRelabelCovariance
public import Boltzmann.HardSphere.PenroseOperatorBridge
public import Boltzmann.HardSphere.AssociatedReductionIsoAssembly
public import Boltzmann.Molecule.AssociatedReductionIsoTransport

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

@[expose] public section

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

/-- Two disjoint-subset families with the same blocks are equal. -/
theorem Definition51DisjointParticleSubsets.ext_subset {k : ℕ}
    {A B : Definition51DisjointParticleSubsets N k}
    (h : ∀ j, A.subset j = B.subset j) : A = B := by
  cases A
  cases B
  simp only [Definition51DisjointParticleSubsets.mk.injEq]
  exact funext h

/-- Relabel both molecules of a disjoint pair along a label
permutation. -/
def definition53RelabelDisjointMoleculePair
    (sigma : Equiv.Perm (Definition46ParticleLabel N))
    (molecules : Definition53DisjointMoleculePair N ell) :
    Definition53DisjointMoleculePair N ell where
  first := definition53RelabelOneLayerCMolecule sigma molecules.first
  second := definition53RelabelOneLayerCMolecule sigma molecules.second
  particleSets_disjoint := by
    show Disjoint (molecules.first.particleSet.image sigma)
      (molecules.second.particleSet.image sigma)
    exact (Finset.disjoint_image sigma.injective).mpr
      molecules.particleSets_disjoint

/-- The composed two-block family of the relabeled pair is the image
family of the original blocks. -/
theorem definition53RelabelDisjointMoleculePair_composedSubsets
    (sigma : Equiv.Perm (Definition46ParticleLabel N))
    (molecules : Definition53DisjointMoleculePair N ell) :
    (definition53RelabelDisjointMoleculePair sigma
        molecules).composedSubsets =
      definition51RelabelDisjointParticleSubsets sigma
        molecules.composedSubsets := by
  apply Definition51DisjointParticleSubsets.ext_subset
  intro j
  show (if j = 0 then molecules.first.particleSet.image sigma
      else molecules.second.particleSet.image sigma) =
    (if j = 0 then molecules.first.particleSet
      else molecules.second.particleSet).image sigma
  by_cases hj : j = 0
  · simp [hj]
  · simp [hj]

/-- The union subset labels of the pair correspond to the union subset
labels of the relabeled pair along the permutation. -/
def definition53RelabelUnionLabelEquiv
    (sigma : Equiv.Perm (Definition46ParticleLabel N))
    (molecules : Definition53DisjointMoleculePair N ell) :
    Definition51SubsetLabel molecules.unionParticleSet ≃
      Definition51SubsetLabel
        (definition53RelabelDisjointMoleculePair sigma
          molecules).unionParticleSet :=
  (definition51SubsetLabelRelabelEquiv sigma
    molecules.unionParticleSet).trans
    (Equiv.subtypeEquivRight (fun label => by
      show label ∈ (molecules.first.particleSet ∪
          molecules.second.particleSet).image sigma ↔
        label ∈ molecules.first.particleSet.image sigma ∪
          molecules.second.particleSet.image sigma
      rw [Finset.image_union]))

/-- The union-label correspondence acts by the permutation on the
underlying labels. -/
@[simp]
theorem definition53RelabelUnionLabelEquiv_coe
    (sigma : Equiv.Perm (Definition46ParticleLabel N))
    (molecules : Definition53DisjointMoleculePair N ell)
    (label : Definition51SubsetLabel molecules.unionParticleSet) :
    (definition53RelabelUnionLabelEquiv sigma molecules label).1 =
      sigma label.1 :=
  rfl

/-- The union-coordinate conjugation induced by a label permutation. -/
noncomputable def definition53RelabelUnionIndexEquiv
    (sigma : Equiv.Perm (Definition46ParticleLabel N))
    (molecules : Definition53DisjointMoleculePair N ell) :
    Fin (Fintype.card
        (Definition51SubsetLabel molecules.unionParticleSet)) ≃
      Fin (Fintype.card (Definition51SubsetLabel
        (definition53RelabelDisjointMoleculePair sigma
          molecules).unionParticleSet)) :=
  (Fintype.equivFin _).symm.trans
    ((definition53RelabelUnionLabelEquiv sigma molecules).trans
      (Fintype.equivFin _))

/-- Under relabel covariance, the composed union trajectory of the
relabeled pair at an ambient configuration is conjugate to the composed
union trajectory of the original pair at the pulled-back configuration,
under the union-coordinate conjugation. -/
theorem definition53ComposedUnionTrajectory_relabel
    {truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau Lambda Gamma rule}
    (hcovariant : Definition51PartialDynamicsRelabelCovariance
      truncated.partialDynamics)
    (sigma : Equiv.Perm (Definition46ParticleLabel N))
    (molecules : Definition53DisjointMoleculePair N ell)
    (z0 : Definition51FullConfiguration d N) :
    TrajectoryConjugate
      (definition53ComposedUnionTrajectory truncated molecules
        (fun label => z0 (sigma label)))
      (definition53ComposedUnionTrajectory truncated
        (definition53RelabelDisjointMoleculePair sigma molecules) z0)
      (definition53RelabelUnionIndexEquiv sigma molecules) := by
  intro t index
  have hindex : (Fintype.equivFin (Definition51SubsetLabel
      (definition53RelabelDisjointMoleculePair sigma
        molecules).unionParticleSet)).symm
      (definition53RelabelUnionIndexEquiv sigma molecules index) =
      definition53RelabelUnionLabelEquiv sigma molecules
        ((Fintype.equivFin (Definition51SubsetLabel
          molecules.unionParticleSet)).symm index) := by
    show (Fintype.equivFin (Definition51SubsetLabel
        (definition53RelabelDisjointMoleculePair sigma
          molecules).unionParticleSet)).symm
      ((Fintype.equivFin (Definition51SubsetLabel
        (definition53RelabelDisjointMoleculePair sigma
          molecules).unionParticleSet))
        (definition53RelabelUnionLabelEquiv sigma molecules
          ((Fintype.equivFin (Definition51SubsetLabel
            molecules.unionParticleSet)).symm index))) = _
    rw [Equiv.symm_apply_apply]
  show definition51AmbientComposedPartialFlowMap truncated.partialDynamics
      molecules.composedSubsets t (fun label => z0 (sigma label))
      ((Fintype.equivFin (Definition51SubsetLabel
        molecules.unionParticleSet)).symm index).1 =
    definition51AmbientComposedPartialFlowMap truncated.partialDynamics
      (definition53RelabelDisjointMoleculePair sigma
        molecules).composedSubsets t z0
      ((Fintype.equivFin (Definition51SubsetLabel
        (definition53RelabelDisjointMoleculePair sigma
          molecules).unionParticleSet)).symm
        (definition53RelabelUnionIndexEquiv sigma molecules index)).1
  rw [hindex, definition53RelabelUnionLabelEquiv_coe,
    definition53RelabelDisjointMoleculePair_composedSubsets]
  exact (definition51AmbientComposedPartialFlowMap_relabel hcovariant
    sigma molecules.composedSubsets t z0
    ((Fintype.equivFin (Definition51SubsetLabel
      molecules.unionParticleSet)).symm index).1).symm

/-- Transport a molecule-reduction witness across the relabeling: the
relabeled molecule's trajectory is literally the original molecule's
trajectory at the pulled-back configuration, so every witness field
carries over. -/
noncomputable def definition53MoleculeReductionWitness_relabel
    {truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau Lambda Gamma rule}
    (hcovariant : Definition51PartialDynamicsRelabelCovariance
      truncated.partialDynamics)
    (sigma : Equiv.Perm (Definition46ParticleLabel N))
    (M : Definition53OneLayerCMolecule N ell)
    (z0 : Definition51FullConfiguration d N)
    (w : Definition53MoleculeReductionWitness truncated
      (definition53RelabelOneLayerCMolecule sigma M) z0) :
    Definition53MoleculeReductionWitness truncated M
      (fun label => z0 (sigma label)) where
  reduction := w.reduction.trajectoryCast
    (definition53MoleculePartialTrajectory_relabel hcovariant sigma M z0)
  particleLines edge := by
    rw [AssociatedTopologicalReduction.trajectoryCast_segmentPieceEquiv_particle]
    exact w.particleLines edge
  noUnexpectedPrecollisions time pair hIcc hpre := by
    rw [← definition53MoleculePartialTrajectory_relabel hcovariant sigma
      M z0] at hpre
    obtain ⟨atom, firstSegment, secondSegment, hfirst, hsecond, htime,
      hpair⟩ := w.noUnexpectedPrecollisions time pair hIcc hpre
    refine ⟨atom, firstSegment, secondSegment, hfirst, hsecond, ?_, ?_⟩
    · rw [AssociatedTopologicalReduction.trajectoryCast_events_eventTime]
      exact htime
    · rw [AssociatedTopologicalReduction.trajectoryCast_segmentPieceEquiv_particle,
        AssociatedTopologicalReduction.trajectoryCast_segmentPieceEquiv_particle]
      exact hpair

/-- Transport a molecule-reduction witness onto the relabeled molecule:
the inverse direction of the relabel transport. -/
noncomputable def definition53MoleculeReductionWitness_relabelInv
    {truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau Lambda Gamma rule}
    (hcovariant : Definition51PartialDynamicsRelabelCovariance
      truncated.partialDynamics)
    (sigma : Equiv.Perm (Definition46ParticleLabel N))
    (M : Definition53OneLayerCMolecule N ell)
    (z0 : Definition51FullConfiguration d N)
    (w : Definition53MoleculeReductionWitness truncated M
      (fun label => z0 (sigma label))) :
    Definition53MoleculeReductionWitness truncated
      (definition53RelabelOneLayerCMolecule sigma M) z0 where
  reduction := w.reduction.trajectoryCast
    (definition53MoleculePartialTrajectory_relabel hcovariant sigma
      M z0).symm
  particleLines edge := by
    rw [AssociatedTopologicalReduction.trajectoryCast_segmentPieceEquiv_particle]
    exact w.particleLines edge
  noUnexpectedPrecollisions time pair hIcc hpre := by
    rw [definition53MoleculePartialTrajectory_relabel hcovariant sigma
      M z0] at hpre
    obtain ⟨atom, firstSegment, secondSegment, hfirst, hsecond, htime,
      hpair⟩ := w.noUnexpectedPrecollisions time pair hIcc hpre
    refine ⟨atom, firstSegment, secondSegment, hfirst, hsecond, ?_, ?_⟩
    · rw [AssociatedTopologicalReduction.trajectoryCast_events_eventTime]
      exact htime
    · rw [AssociatedTopologicalReduction.trajectoryCast_segmentPieceEquiv_particle,
        AssociatedTopologicalReduction.trajectoryCast_segmentPieceEquiv_particle]
      exact hpair

/-- Transport a fixed interaction context across the relabeling: the
disjointness pulls back along the injective image, both reduction
witnesses transport, and the composed union trajectory of the relabeled
pair is conjugate to that of the original pair at the pulled-back
configuration. -/
noncomputable def definition57FixedInteractionContext_relabel
    {truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau Lambda Gamma rule}
    (hcovariant : Definition51PartialDynamicsRelabelCovariance
      truncated.partialDynamics)
    (sigma : Equiv.Perm (Definition46ParticleLabel N))
    (first second : Definition53OneLayerCMolecule N ell)
    (z0 : Definition51FullConfiguration d N)
    (context : Definition57FixedInteractionContext truncated
      (definition53RelabelOneLayerCMolecule sigma first)
      (definition53RelabelOneLayerCMolecule sigma second) z0) :
    Definition57FixedInteractionContext truncated first second
      (fun label => z0 (sigma label)) :=
  have hdisjoint : Disjoint first.particleSet second.particleSet :=
    (Finset.disjoint_image sigma.injective).mp
      context.particleSets_disjoint
  { particleSets_disjoint := hdisjoint
    firstReduction := definition53MoleculeReductionWitness_relabel
      hcovariant sigma first z0 context.firstReduction
    secondReduction := definition53MoleculeReductionWitness_relabel
      hcovariant sigma second z0 context.secondReduction
    composedAdmissible :=
      ((definition53ComposedUnionTrajectory_relabel hcovariant sigma
        (definition57DisjointMoleculePair first second hdisjoint)
        z0).symm).admissibleTrajectory_map context.composedAdmissible }

/-- The transported context represents each first-molecule edge on the
same time carrier. -/
theorem definition57FixedInteractionContext_relabel_firstEdgePiece_times
    {truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau Lambda Gamma rule}
    (hcovariant : Definition51PartialDynamicsRelabelCovariance
      truncated.partialDynamics)
    (sigma : Equiv.Perm (Definition46ParticleLabel N))
    (first second : Definition53OneLayerCMolecule N ell)
    (z0 : Definition51FullConfiguration d N)
    (context : Definition57FixedInteractionContext truncated
      (definition53RelabelOneLayerCMolecule sigma first)
      (definition53RelabelOneLayerCMolecule sigma second) z0)
    (edge : first.data.incidence.Edge) :
    ((definition57FixedInteractionContext_relabel hcovariant sigma first
        second z0
        context).toDefinition53InteractionContext.firstEdgePiece
      edge).times =
      (context.toDefinition53InteractionContext.firstEdgePiece
        edge).times :=
  AssociatedTopologicalReduction.trajectoryCast_segmentPieceEquiv_times
    _ _ _

/-- The transported context represents each second-molecule edge on the
same time carrier. -/
theorem definition57FixedInteractionContext_relabel_secondEdgePiece_times
    {truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau Lambda Gamma rule}
    (hcovariant : Definition51PartialDynamicsRelabelCovariance
      truncated.partialDynamics)
    (sigma : Equiv.Perm (Definition46ParticleLabel N))
    (first second : Definition53OneLayerCMolecule N ell)
    (z0 : Definition51FullConfiguration d N)
    (context : Definition57FixedInteractionContext truncated
      (definition53RelabelOneLayerCMolecule sigma first)
      (definition53RelabelOneLayerCMolecule sigma second) z0)
    (edge : second.data.incidence.Edge) :
    ((definition57FixedInteractionContext_relabel hcovariant sigma first
        second z0
        context).toDefinition53InteractionContext.secondEdgePiece
      edge).times =
      (context.toDefinition53InteractionContext.secondEdgePiece
        edge).times :=
  AssociatedTopologicalReduction.trajectoryCast_segmentPieceEquiv_times
    _ _ _

/-- The union coordinate of a first-molecule edge is carried by the
union-coordinate conjugation. -/
theorem definition53RelabelUnionIndexEquiv_firstEdgeParticle
    (sigma : Equiv.Perm (Definition46ParticleLabel N))
    (molecules : Definition53DisjointMoleculePair N ell)
    (edge : molecules.first.data.incidence.Edge) :
    definition53RelabelUnionIndexEquiv sigma molecules
        (molecules.firstEdgeParticle edge) =
      (definition53RelabelDisjointMoleculePair sigma
        molecules).firstEdgeParticle edge := by
  show (Fintype.equivFin _)
      ((definition53RelabelUnionLabelEquiv sigma molecules)
        ((Fintype.equivFin _).symm
          ((Fintype.equivFin _) (molecules.firstLabelInUnion
            (molecules.first.lineLabelEquiv
              (molecules.first.data.incidence.lineOfEdge edge)))))) = _
  rw [Equiv.symm_apply_apply]
  exact congrArg (Fintype.equivFin _) (Subtype.ext rfl)

/-- The union coordinate of a second-molecule edge is carried by the
union-coordinate conjugation. -/
theorem definition53RelabelUnionIndexEquiv_secondEdgeParticle
    (sigma : Equiv.Perm (Definition46ParticleLabel N))
    (molecules : Definition53DisjointMoleculePair N ell)
    (edge : molecules.second.data.incidence.Edge) :
    definition53RelabelUnionIndexEquiv sigma molecules
        (molecules.secondEdgeParticle edge) =
      (definition53RelabelDisjointMoleculePair sigma
        molecules).secondEdgeParticle edge := by
  show (Fintype.equivFin _)
      ((definition53RelabelUnionLabelEquiv sigma molecules)
        ((Fintype.equivFin _).symm
          ((Fintype.equivFin _) (molecules.secondLabelInUnion
            (molecules.second.lineLabelEquiv
              (molecules.second.data.incidence.lineOfEdge edge)))))) = _
  rw [Equiv.symm_apply_apply]
  exact congrArg (Fintype.equivFin _) (Subtype.ext rfl)

/-- The unordered particle pair of two edges is carried by the
union-coordinate conjugation. -/
theorem definition53RelabelDisjointMoleculePair_edgeParticlePair
    (sigma : Equiv.Perm (Definition46ParticleLabel N))
    (molecules : Definition53DisjointMoleculePair N ell)
    (firstEdge : molecules.first.data.incidence.Edge)
    (secondEdge : molecules.second.data.incidence.Edge) :
    distinctLabelPairCongr
        (definition53RelabelUnionIndexEquiv sigma molecules)
        (molecules.edgeParticlePair firstEdge secondEdge) =
      (definition53RelabelDisjointMoleculePair sigma
        molecules).edgeParticlePair firstEdge secondEdge := by
  apply Subtype.ext
  rw [distinctLabelPairCongr_coe]
  show Sym2.map _ (Sym2.mk (molecules.firstEdgeParticle firstEdge)
      (molecules.secondEdgeParticle secondEdge)) =
    Sym2.mk ((definition53RelabelDisjointMoleculePair sigma
        molecules).firstEdgeParticle firstEdge)
      ((definition53RelabelDisjointMoleculePair sigma
        molecules).secondEdgeParticle secondEdge)
  rw [Sym2.map_mk,
    definition53RelabelUnionIndexEquiv_firstEdgeParticle,
    definition53RelabelUnionIndexEquiv_secondEdgeParticle]

/-- The edge pre-collision clause holds at the transported context
exactly when it holds at the original context: the window and piece
times agree, and the pre-collision transfers along the union-coordinate
conjugation. -/
theorem definition53EdgePrecollisionAt_relabel_iff
    {truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau Lambda Gamma rule}
    (hcovariant : Definition51PartialDynamicsRelabelCovariance
      truncated.partialDynamics)
    (sigma : Equiv.Perm (Definition46ParticleLabel N))
    (first second : Definition53OneLayerCMolecule N ell)
    (z0 : Definition51FullConfiguration d N)
    (context : Definition57FixedInteractionContext truncated
      (definition53RelabelOneLayerCMolecule sigma first)
      (definition53RelabelOneLayerCMolecule sigma second) z0)
    (firstEdge : first.data.incidence.Edge)
    (secondEdge : second.data.incidence.Edge) (time : ℝ≥0) :
    Definition53EdgePrecollisionAt
        (definition57FixedInteractionContext_relabel hcovariant sigma
          first second z0
          context).toDefinition53InteractionContext
        firstEdge secondEdge time ↔
      Definition53EdgePrecollisionAt
        context.toDefinition53InteractionContext firstEdge secondEdge
        time := by
  have hdisjoint : Disjoint first.particleSet second.particleSet :=
    (Finset.disjoint_image sigma.injective).mp
      context.particleSets_disjoint
  have hprecoll := (definition53ComposedUnionTrajectory_relabel
    hcovariant sigma
    (definition57DisjointMoleculePair first second hdisjoint)
    z0).particlePairPrecollisionalAt_iff epsilon time
    ((definition57DisjointMoleculePair first second
      hdisjoint).edgeParticlePair firstEdge secondEdge)
  rw [definition53RelabelDisjointMoleculePair_edgeParticlePair]
    at hprecoll
  unfold Definition53EdgePrecollisionAt
  rw [definition57FixedInteractionContext_relabel_firstEdgePiece_times,
    definition57FixedInteractionContext_relabel_secondEdgePiece_times]
  exact and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl
    hprecoll))

/-- Definition 5.3(3a) holds at the transported context exactly when it
holds at the original context. -/
theorem definition53NoOverlap_relabel_iff
    {truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau Lambda Gamma rule}
    (hcovariant : Definition51PartialDynamicsRelabelCovariance
      truncated.partialDynamics)
    (sigma : Equiv.Perm (Definition46ParticleLabel N))
    (first second : Definition53OneLayerCMolecule N ell)
    (z0 : Definition51FullConfiguration d N)
    (context : Definition57FixedInteractionContext truncated
      (definition53RelabelOneLayerCMolecule sigma first)
      (definition53RelabelOneLayerCMolecule sigma second) z0)
    (firstEdge : first.data.incidence.Edge)
    (secondEdge : second.data.incidence.Edge) :
    Definition53NoOverlap
        (definition57FixedInteractionContext_relabel hcovariant sigma
          first second z0
          context).toDefinition53InteractionContext
        firstEdge secondEdge ↔
      Definition53NoOverlap context.toDefinition53InteractionContext
        firstEdge secondEdge :=
  forall_congr' fun time => not_congr
    (definition53EdgePrecollisionAt_relabel_iff hcovariant sigma first
      second z0 context firstEdge secondEdge time)

/-- Relabel equivariance of the modified evolution rule: the governing
Boolean reads only the physical content of a history and of an unordered
particle pair, not the subset labeling — whenever two subset carriers
correspond by a label equivalence and the histories agree along the
induced coordinate conjugation, the rule takes the same value.  The
paper treats the governing property as a physical predicate, so this is
implicit there; formally nothing in the rule family implies it, and it
is a genuine named premise on the selected rule. -/
def Definition51RuleRelabelEquivariance {d N : ℕ} {epsilon : ℝ}
    (rule : Definition51ModifiedEvolutionRule d N epsilon) : Prop :=
  ∀ (lambda lambda' : Definition51ParticleSubset N)
    (labelEquiv : Definition51SubsetLabel lambda ≃
      Definition51SubsetLabel lambda')
    (elapsed : ℝ≥0)
    (history : AdmissibleHistory d
      (Fintype.card (Definition51SubsetLabel lambda)) epsilon elapsed)
    (history' : AdmissibleHistory d
      (Fintype.card (Definition51SubsetLabel lambda')) epsilon elapsed),
    (∀ (s : HistoryTime elapsed)
      (index : Fin (Fintype.card (Definition51SubsetLabel lambda))),
      history'.1 s
          ((Fintype.equivFin _)
            (labelEquiv ((Fintype.equivFin _).symm index))) =
        history.1 s index) →
    ∀ pair : DistinctParticlePair
      (Fintype.card (Definition51SubsetLabel lambda)),
      rule lambda' elapsed history'
          (distinctLabelPairCongr
            ((Fintype.equivFin _).symm.trans
              (labelEquiv.trans (Fintype.equivFin _))) pair) =
        rule lambda elapsed history pair

/-- Under rule equivariance, the composed governing value at the
transported context equals the value at the original context. -/
theorem definition53ComposedGoverningValue_relabel
    {truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau Lambda Gamma rule}
    (hequivariant : Definition51RuleRelabelEquivariance rule)
    (hcovariant : Definition51PartialDynamicsRelabelCovariance
      truncated.partialDynamics)
    (sigma : Equiv.Perm (Definition46ParticleLabel N))
    (first second : Definition53OneLayerCMolecule N ell)
    (z0 : Definition51FullConfiguration d N)
    (context : Definition57FixedInteractionContext truncated
      (definition53RelabelOneLayerCMolecule sigma first)
      (definition53RelabelOneLayerCMolecule sigma second) z0)
    (firstEdge : first.data.incidence.Edge)
    (secondEdge : second.data.incidence.Edge) (time : ℝ≥0) :
    definition53ComposedGoverningValue
        (definition57FixedInteractionContext_relabel hcovariant sigma
          first second z0 context).toDefinition53InteractionContext
        firstEdge secondEdge time =
      definition53ComposedGoverningValue
        context.toDefinition53InteractionContext firstEdge secondEdge
        time := by
  have hdisjoint : Disjoint first.particleSet second.particleSet :=
    (Finset.disjoint_image sigma.injective).mp
      context.particleSets_disjoint
  have hconjTraj := definition53ComposedUnionTrajectory_relabel
    hcovariant sigma
    (definition57DisjointMoleculePair first second hdisjoint) z0
  have hrule := hequivariant
    (definition57DisjointMoleculePair first second
      hdisjoint).unionParticleSet
    (definition53RelabelDisjointMoleculePair sigma
      (definition57DisjointMoleculePair first second
        hdisjoint)).unionParticleSet
    (definition53RelabelUnionLabelEquiv sigma
      (definition57DisjointMoleculePair first second hdisjoint))
    time
    ((definition57FixedInteractionContext_relabel hcovariant sigma
      first second z0
      context).toDefinition53InteractionContext.composedHistory time)
    (context.toDefinition53InteractionContext.composedHistory time)
    (fun s index => (hconjTraj s.1 index).symm)
    ((definition57DisjointMoleculePair first second
      hdisjoint).edgeParticlePair firstEdge secondEdge)
  rw [show distinctLabelPairCongr
      ((Fintype.equivFin _).symm.trans
        ((definition53RelabelUnionLabelEquiv sigma
          (definition57DisjointMoleculePair first second
            hdisjoint)).trans (Fintype.equivFin _)))
      ((definition57DisjointMoleculePair first second
        hdisjoint).edgeParticlePair firstEdge secondEdge) =
      (definition53RelabelDisjointMoleculePair sigma
        (definition57DisjointMoleculePair first second
          hdisjoint)).edgeParticlePair firstEdge secondEdge from
    definition53RelabelDisjointMoleculePair_edgeParticlePair sigma
      (definition57DisjointMoleculePair first second hdisjoint)
      firstEdge secondEdge] at hrule
  rw [definition53ComposedGoverningValue_eq_rule,
    definition53ComposedGoverningValue_eq_rule]
  exact (show rule
      context.toDefinition53InteractionContext.molecules.unionParticleSet
      time
      (context.toDefinition53InteractionContext.composedHistory time)
      (context.toDefinition53InteractionContext.molecules.edgeParticlePair
        firstEdge secondEdge) =
    rule
      (definition57FixedInteractionContext_relabel hcovariant sigma
        first second z0
        context).toDefinition53InteractionContext.molecules.unionParticleSet
      time
      ((definition57FixedInteractionContext_relabel hcovariant sigma
        first second z0
        context).toDefinition53InteractionContext.composedHistory time)
      ((definition57FixedInteractionContext_relabel hcovariant sigma
        first second z0
        context).toDefinition53InteractionContext.molecules.edgeParticlePair
        firstEdge secondEdge) from hrule).symm

/-- Definition 5.3(3b) holds at the transported context exactly when it
holds at the original context. -/
theorem definition53TruncatedOverlap_relabel_iff
    {truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau Lambda Gamma rule}
    (hequivariant : Definition51RuleRelabelEquivariance rule)
    (hcovariant : Definition51PartialDynamicsRelabelCovariance
      truncated.partialDynamics)
    (sigma : Equiv.Perm (Definition46ParticleLabel N))
    (first second : Definition53OneLayerCMolecule N ell)
    (z0 : Definition51FullConfiguration d N)
    (context : Definition57FixedInteractionContext truncated
      (definition53RelabelOneLayerCMolecule sigma first)
      (definition53RelabelOneLayerCMolecule sigma second) z0)
    (firstEdge : first.data.incidence.Edge)
    (secondEdge : second.data.incidence.Edge) :
    Definition53TruncatedOverlap
        (definition57FixedInteractionContext_relabel hcovariant sigma
          first second z0
          context).toDefinition53InteractionContext
        firstEdge secondEdge ↔
      Definition53TruncatedOverlap
        context.toDefinition53InteractionContext firstEdge secondEdge :=
  exists_congr fun time => and_congr
    (definition53EdgePrecollisionAt_relabel_iff hcovariant sigma first
      second z0 context firstEdge secondEdge time)
    (by rw [definition53ComposedGoverningValue_relabel hequivariant
      hcovariant sigma first second z0 context firstEdge secondEdge
      time])

/-- Definition 5.3(3) holds at the transported context exactly when it
holds at the original context. -/
theorem definition53EdgeNoninteraction_relabel_iff
    {truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau Lambda Gamma rule}
    (hequivariant : Definition51RuleRelabelEquivariance rule)
    (hcovariant : Definition51PartialDynamicsRelabelCovariance
      truncated.partialDynamics)
    (sigma : Equiv.Perm (Definition46ParticleLabel N))
    (first second : Definition53OneLayerCMolecule N ell)
    (z0 : Definition51FullConfiguration d N)
    (context : Definition57FixedInteractionContext truncated
      (definition53RelabelOneLayerCMolecule sigma first)
      (definition53RelabelOneLayerCMolecule sigma second) z0)
    (firstEdge : first.data.incidence.Edge)
    (secondEdge : second.data.incidence.Edge) :
    Definition53EdgeNoninteraction
        (definition57FixedInteractionContext_relabel hcovariant sigma
          first second z0
          context).toDefinition53InteractionContext
        firstEdge secondEdge ↔
      Definition53EdgeNoninteraction
        context.toDefinition53InteractionContext firstEdge secondEdge :=
  or_congr
    (definition53NoOverlap_relabel_iff hcovariant sigma first second z0
      context firstEdge secondEdge)
    (definition53TruncatedOverlap_relabel_iff hequivariant hcovariant
      sigma first second z0 context firstEdge secondEdge)

/-- Remark 5.4's interaction relation holds at the transported context
exactly when it holds at the original context. -/
theorem definition53EdgeInteraction_relabel_iff
    {truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau Lambda Gamma rule}
    (hequivariant : Definition51RuleRelabelEquivariance rule)
    (hcovariant : Definition51PartialDynamicsRelabelCovariance
      truncated.partialDynamics)
    (sigma : Equiv.Perm (Definition46ParticleLabel N))
    (first second : Definition53OneLayerCMolecule N ell)
    (z0 : Definition51FullConfiguration d N)
    (context : Definition57FixedInteractionContext truncated
      (definition53RelabelOneLayerCMolecule sigma first)
      (definition53RelabelOneLayerCMolecule sigma second) z0)
    (firstEdge : first.data.incidence.Edge)
    (secondEdge : second.data.incidence.Edge) :
    Definition53EdgeInteraction
        (definition57FixedInteractionContext_relabel hcovariant sigma
          first second z0
          context).toDefinition53InteractionContext
        firstEdge secondEdge ↔
      Definition53EdgeInteraction
        context.toDefinition53InteractionContext firstEdge secondEdge :=
  not_congr
    (definition53EdgeNoninteraction_relabel_iff hequivariant hcovariant
      sigma first second z0 context firstEdge secondEdge)

/-- Two disjoint pairs with the same particle sets have the same union
carrier; the subset labels correspond by the identity on values. -/
def definition53SameParticleSetsUnionCastEquiv
    (molecules molecules' : Definition53DisjointMoleculePair N ell)
    (h1 : molecules'.first.particleSet = molecules.first.particleSet)
    (h2 : molecules'.second.particleSet = molecules.second.particleSet) :
    Definition51SubsetLabel molecules.unionParticleSet ≃
      Definition51SubsetLabel molecules'.unionParticleSet :=
  Equiv.subtypeEquivRight (fun label => by
    show label ∈ molecules.first.particleSet ∪
        molecules.second.particleSet ↔
      label ∈ molecules'.first.particleSet ∪
        molecules'.second.particleSet
    rw [h1, h2])

/-- The union-label cast is the identity on the underlying labels. -/
@[simp]
theorem definition53SameParticleSetsUnionCastEquiv_coe
    (molecules molecules' : Definition53DisjointMoleculePair N ell)
    (h1 : molecules'.first.particleSet = molecules.first.particleSet)
    (h2 : molecules'.second.particleSet = molecules.second.particleSet)
    (label : Definition51SubsetLabel molecules.unionParticleSet) :
    (definition53SameParticleSetsUnionCastEquiv molecules molecules'
        h1 h2 label).1 = label.1 :=
  rfl

/-- Two disjoint pairs with the same particle sets have the same
two-block family. -/
theorem definition53ComposedSubsets_congr
    (molecules molecules' : Definition53DisjointMoleculePair N ell)
    (h1 : molecules'.first.particleSet = molecules.first.particleSet)
    (h2 : molecules'.second.particleSet = molecules.second.particleSet) :
    molecules'.composedSubsets = molecules.composedSubsets := by
  apply Definition51DisjointParticleSubsets.ext_subset
  intro j
  show (if j = 0 then molecules'.first.particleSet
      else molecules'.second.particleSet) =
    molecules.composedSubsets.subset j
  rw [h1, h2]
  rfl

/-- The union-coordinate conjugation of two disjoint pairs with the same
particle sets. -/
noncomputable def definition53SameParticleSetsUnionIndexEquiv
    (molecules molecules' : Definition53DisjointMoleculePair N ell)
    (h1 : molecules'.first.particleSet = molecules.first.particleSet)
    (h2 : molecules'.second.particleSet = molecules.second.particleSet) :
    Fin (Fintype.card
        (Definition51SubsetLabel molecules.unionParticleSet)) ≃
      Fin (Fintype.card
        (Definition51SubsetLabel molecules'.unionParticleSet)) :=
  (Fintype.equivFin _).symm.trans
    ((definition53SameParticleSetsUnionCastEquiv molecules molecules'
      h1 h2).trans (Fintype.equivFin _))

/-- The composed union trajectories of two disjoint pairs with the same
particle sets are conjugate under the union-coordinate cast: the
composed flow reads the pair only through its particle sets. -/
theorem definition53ComposedUnionTrajectory_congr
    {truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau Lambda Gamma rule}
    (molecules molecules' : Definition53DisjointMoleculePair N ell)
    (h1 : molecules'.first.particleSet = molecules.first.particleSet)
    (h2 : molecules'.second.particleSet = molecules.second.particleSet)
    (z0 : Definition51FullConfiguration d N) :
    TrajectoryConjugate
      (definition53ComposedUnionTrajectory truncated molecules z0)
      (definition53ComposedUnionTrajectory truncated molecules' z0)
      (definition53SameParticleSetsUnionIndexEquiv molecules molecules'
        h1 h2) := by
  intro t index
  have hindex : (Fintype.equivFin (Definition51SubsetLabel
      molecules'.unionParticleSet)).symm
      (definition53SameParticleSetsUnionIndexEquiv molecules molecules'
        h1 h2 index) =
      definition53SameParticleSetsUnionCastEquiv molecules molecules'
        h1 h2
        ((Fintype.equivFin (Definition51SubsetLabel
          molecules.unionParticleSet)).symm index) := by
    show (Fintype.equivFin (Definition51SubsetLabel
        molecules'.unionParticleSet)).symm
      ((Fintype.equivFin (Definition51SubsetLabel
        molecules'.unionParticleSet))
        (definition53SameParticleSetsUnionCastEquiv molecules molecules'
          h1 h2
          ((Fintype.equivFin (Definition51SubsetLabel
            molecules.unionParticleSet)).symm index))) = _
    rw [Equiv.symm_apply_apply]
  show definition51AmbientComposedPartialFlowMap truncated.partialDynamics
      molecules.composedSubsets t z0
      ((Fintype.equivFin (Definition51SubsetLabel
        molecules.unionParticleSet)).symm index).1 =
    definition51AmbientComposedPartialFlowMap truncated.partialDynamics
      molecules'.composedSubsets t z0
      ((Fintype.equivFin (Definition51SubsetLabel
        molecules'.unionParticleSet)).symm
        (definition53SameParticleSetsUnionIndexEquiv molecules
          molecules' h1 h2 index)).1
  rw [hindex, definition53SameParticleSetsUnionCastEquiv_coe,
    definition53ComposedSubsets_congr molecules molecules' h1 h2]

/-- Transport a fixed interaction context along a pair of molecule-data
isomorphisms with matching particle sets and labels: both reduction
witnesses transport, and the composed union trajectory is conjugate
under the identity-on-labels union cast. -/
noncomputable def definition57FixedInteractionContext_isoMap
    {truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau Lambda Gamma rule}
    {first second first' second' : Definition53OneLayerCMolecule N ell}
    (iso₁ : MoleculeDataIso first.data first'.data)
    (hset₁ : first'.particleSet = first.particleSet)
    (hlabel₁ : ∀ line : first.data.incidence.Line,
      (first'.lineLabelEquiv (iso₁.incidenceIso.lineEquiv line)).1 =
        (first.lineLabelEquiv line).1)
    (iso₂ : MoleculeDataIso second.data second'.data)
    (hset₂ : second'.particleSet = second.particleSet)
    (hlabel₂ : ∀ line : second.data.incidence.Line,
      (second'.lineLabelEquiv (iso₂.incidenceIso.lineEquiv line)).1 =
        (second.lineLabelEquiv line).1)
    (z0 : Definition51FullConfiguration d N)
    (context : Definition57FixedInteractionContext truncated first
      second z0) :
    Definition57FixedInteractionContext truncated first' second' z0 :=
  have hdisjoint : Disjoint first'.particleSet second'.particleSet := by
    rw [hset₁, hset₂]
    exact context.particleSets_disjoint
  { particleSets_disjoint := hdisjoint
    firstReduction := definition53MoleculeReductionWitness_isoMap iso₁
      hset₁ hlabel₁ z0 context.firstReduction
    secondReduction := definition53MoleculeReductionWitness_isoMap iso₂
      hset₂ hlabel₂ z0 context.secondReduction
    composedAdmissible :=
      (definition53ComposedUnionTrajectory_congr
        (definition57DisjointMoleculePair first second
          context.particleSets_disjoint)
        (definition57DisjointMoleculePair first' second' hdisjoint)
        hset₁ hset₂ z0).admissibleTrajectory_map
        context.composedAdmissible }

/-- Transport a fixed interaction context onto the relabeled molecules:
the inverse direction of the relabel transport. -/
noncomputable def definition57FixedInteractionContext_relabelInv
    {truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau Lambda Gamma rule}
    (hcovariant : Definition51PartialDynamicsRelabelCovariance
      truncated.partialDynamics)
    (sigma : Equiv.Perm (Definition46ParticleLabel N))
    (first second : Definition53OneLayerCMolecule N ell)
    (z0 : Definition51FullConfiguration d N)
    (context : Definition57FixedInteractionContext truncated first
      second (fun label => z0 (sigma label))) :
    Definition57FixedInteractionContext truncated
      (definition53RelabelOneLayerCMolecule sigma first)
      (definition53RelabelOneLayerCMolecule sigma second) z0 :=
  have hdisjoint : Disjoint
      (definition53RelabelOneLayerCMolecule sigma first).particleSet
      (definition53RelabelOneLayerCMolecule sigma
        second).particleSet := by
    show Disjoint (first.particleSet.image sigma)
      (second.particleSet.image sigma)
    exact (Finset.disjoint_image sigma.injective).mpr
      context.particleSets_disjoint
  { particleSets_disjoint := hdisjoint
    firstReduction := definition53MoleculeReductionWitness_relabelInv
      hcovariant sigma first z0 context.firstReduction
    secondReduction := definition53MoleculeReductionWitness_relabelInv
      hcovariant sigma second z0 context.secondReduction
    composedAdmissible :=
      (definition53ComposedUnionTrajectory_relabel hcovariant sigma
        (definition57DisjointMoleculePair first second
          context.particleSets_disjoint)
        z0).admissibleTrajectory_map context.composedAdmissible }

/-- The inverse-transported context represents each first-molecule edge
on the same time carrier. -/
theorem definition57FixedInteractionContext_relabelInv_firstEdgePiece_times
    {truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau Lambda Gamma rule}
    (hcovariant : Definition51PartialDynamicsRelabelCovariance
      truncated.partialDynamics)
    (sigma : Equiv.Perm (Definition46ParticleLabel N))
    (first second : Definition53OneLayerCMolecule N ell)
    (z0 : Definition51FullConfiguration d N)
    (context : Definition57FixedInteractionContext truncated first
      second (fun label => z0 (sigma label)))
    (edge : first.data.incidence.Edge) :
    ((definition57FixedInteractionContext_relabelInv hcovariant sigma
        first second z0
        context).toDefinition53InteractionContext.firstEdgePiece
      edge).times =
      (context.toDefinition53InteractionContext.firstEdgePiece
        edge).times :=
  AssociatedTopologicalReduction.trajectoryCast_segmentPieceEquiv_times
    _ _ _

/-- The inverse-transported context represents each second-molecule edge
on the same time carrier. -/
theorem definition57FixedInteractionContext_relabelInv_secondEdgePiece_times
    {truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau Lambda Gamma rule}
    (hcovariant : Definition51PartialDynamicsRelabelCovariance
      truncated.partialDynamics)
    (sigma : Equiv.Perm (Definition46ParticleLabel N))
    (first second : Definition53OneLayerCMolecule N ell)
    (z0 : Definition51FullConfiguration d N)
    (context : Definition57FixedInteractionContext truncated first
      second (fun label => z0 (sigma label)))
    (edge : second.data.incidence.Edge) :
    ((definition57FixedInteractionContext_relabelInv hcovariant sigma
        first second z0
        context).toDefinition53InteractionContext.secondEdgePiece
      edge).times =
      (context.toDefinition53InteractionContext.secondEdgePiece
        edge).times :=
  AssociatedTopologicalReduction.trajectoryCast_segmentPieceEquiv_times
    _ _ _

/-- The edge pre-collision clause holds at the inverse-transported
context exactly when it holds at the original context. -/
theorem definition53EdgePrecollisionAt_relabelInv_iff
    {truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau Lambda Gamma rule}
    (hcovariant : Definition51PartialDynamicsRelabelCovariance
      truncated.partialDynamics)
    (sigma : Equiv.Perm (Definition46ParticleLabel N))
    (first second : Definition53OneLayerCMolecule N ell)
    (z0 : Definition51FullConfiguration d N)
    (context : Definition57FixedInteractionContext truncated first
      second (fun label => z0 (sigma label)))
    (firstEdge : first.data.incidence.Edge)
    (secondEdge : second.data.incidence.Edge) (time : ℝ≥0) :
    Definition53EdgePrecollisionAt
        (definition57FixedInteractionContext_relabelInv hcovariant sigma
          first second z0
          context).toDefinition53InteractionContext
        firstEdge secondEdge time ↔
      Definition53EdgePrecollisionAt
        context.toDefinition53InteractionContext firstEdge secondEdge
        time := by
  have hprecoll := (definition53ComposedUnionTrajectory_relabel
    hcovariant sigma
    (definition57DisjointMoleculePair first second
      context.particleSets_disjoint)
    z0).particlePairPrecollisionalAt_iff epsilon time
    ((definition57DisjointMoleculePair first second
      context.particleSets_disjoint).edgeParticlePair firstEdge
      secondEdge)
  rw [definition53RelabelDisjointMoleculePair_edgeParticlePair sigma
    (definition57DisjointMoleculePair first second
      context.particleSets_disjoint) firstEdge secondEdge] at hprecoll
  unfold Definition53EdgePrecollisionAt
  rw [definition57FixedInteractionContext_relabelInv_firstEdgePiece_times
      hcovariant sigma first second z0 context firstEdge,
    definition57FixedInteractionContext_relabelInv_secondEdgePiece_times
      hcovariant sigma first second z0 context secondEdge]
  exact and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl
    hprecoll.symm))

/-- Definition 5.3(3a) holds at the inverse-transported context exactly
when it holds at the original context. -/
theorem definition53NoOverlap_relabelInv_iff
    {truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau Lambda Gamma rule}
    (hcovariant : Definition51PartialDynamicsRelabelCovariance
      truncated.partialDynamics)
    (sigma : Equiv.Perm (Definition46ParticleLabel N))
    (first second : Definition53OneLayerCMolecule N ell)
    (z0 : Definition51FullConfiguration d N)
    (context : Definition57FixedInteractionContext truncated first
      second (fun label => z0 (sigma label)))
    (firstEdge : first.data.incidence.Edge)
    (secondEdge : second.data.incidence.Edge) :
    Definition53NoOverlap
        (definition57FixedInteractionContext_relabelInv hcovariant sigma
          first second z0
          context).toDefinition53InteractionContext
        firstEdge secondEdge ↔
      Definition53NoOverlap context.toDefinition53InteractionContext
        firstEdge secondEdge :=
  forall_congr' fun time => not_congr
    (definition53EdgePrecollisionAt_relabelInv_iff hcovariant sigma
      first second z0 context firstEdge secondEdge time)

/-- Under rule equivariance, the composed governing value at the
inverse-transported context equals the value at the original context. -/
theorem definition53ComposedGoverningValue_relabelInv
    {truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau Lambda Gamma rule}
    (hequivariant : Definition51RuleRelabelEquivariance rule)
    (hcovariant : Definition51PartialDynamicsRelabelCovariance
      truncated.partialDynamics)
    (sigma : Equiv.Perm (Definition46ParticleLabel N))
    (first second : Definition53OneLayerCMolecule N ell)
    (z0 : Definition51FullConfiguration d N)
    (context : Definition57FixedInteractionContext truncated first
      second (fun label => z0 (sigma label)))
    (firstEdge : first.data.incidence.Edge)
    (secondEdge : second.data.incidence.Edge) (time : ℝ≥0) :
    definition53ComposedGoverningValue
        (definition57FixedInteractionContext_relabelInv hcovariant sigma
          first second z0
          context).toDefinition53InteractionContext
        firstEdge secondEdge time =
      definition53ComposedGoverningValue
        context.toDefinition53InteractionContext firstEdge secondEdge
        time := by
  have hconjTraj := definition53ComposedUnionTrajectory_relabel
    hcovariant sigma
    (definition57DisjointMoleculePair first second
      context.particleSets_disjoint) z0
  have hrule := hequivariant
    (definition57DisjointMoleculePair first second
      context.particleSets_disjoint).unionParticleSet
    (definition53RelabelDisjointMoleculePair sigma
      (definition57DisjointMoleculePair first second
        context.particleSets_disjoint)).unionParticleSet
    (definition53RelabelUnionLabelEquiv sigma
      (definition57DisjointMoleculePair first second
        context.particleSets_disjoint))
    time
    (context.toDefinition53InteractionContext.composedHistory time)
    ((definition57FixedInteractionContext_relabelInv hcovariant sigma
      first second z0
      context).toDefinition53InteractionContext.composedHistory time)
    (fun s index => (hconjTraj s.1 index).symm)
    ((definition57DisjointMoleculePair first second
      context.particleSets_disjoint).edgeParticlePair firstEdge
      secondEdge)
  rw [show distinctLabelPairCongr
      ((Fintype.equivFin _).symm.trans
        ((definition53RelabelUnionLabelEquiv sigma
          (definition57DisjointMoleculePair first second
            context.particleSets_disjoint)).trans
          (Fintype.equivFin _)))
      ((definition57DisjointMoleculePair first second
        context.particleSets_disjoint).edgeParticlePair firstEdge
        secondEdge) =
      (definition53RelabelDisjointMoleculePair sigma
        (definition57DisjointMoleculePair first second
          context.particleSets_disjoint)).edgeParticlePair firstEdge
        secondEdge from
    definition53RelabelDisjointMoleculePair_edgeParticlePair sigma
      (definition57DisjointMoleculePair first second
        context.particleSets_disjoint) firstEdge secondEdge] at hrule
  rw [definition53ComposedGoverningValue_eq_rule,
    definition53ComposedGoverningValue_eq_rule]
  exact (show rule
      (definition57FixedInteractionContext_relabelInv hcovariant sigma
        first second z0
        context).toDefinition53InteractionContext.molecules.unionParticleSet
      time
      ((definition57FixedInteractionContext_relabelInv hcovariant sigma
        first second z0
        context).toDefinition53InteractionContext.composedHistory time)
      ((definition57FixedInteractionContext_relabelInv hcovariant sigma
        first second z0
        context).toDefinition53InteractionContext.molecules.edgeParticlePair
        firstEdge secondEdge) =
    rule
      context.toDefinition53InteractionContext.molecules.unionParticleSet
      time
      (context.toDefinition53InteractionContext.composedHistory time)
      (context.toDefinition53InteractionContext.molecules.edgeParticlePair
        firstEdge secondEdge) from hrule)

/-- Definition 5.3(3b) holds at the inverse-transported context exactly
when it holds at the original context. -/
theorem definition53TruncatedOverlap_relabelInv_iff
    {truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau Lambda Gamma rule}
    (hequivariant : Definition51RuleRelabelEquivariance rule)
    (hcovariant : Definition51PartialDynamicsRelabelCovariance
      truncated.partialDynamics)
    (sigma : Equiv.Perm (Definition46ParticleLabel N))
    (first second : Definition53OneLayerCMolecule N ell)
    (z0 : Definition51FullConfiguration d N)
    (context : Definition57FixedInteractionContext truncated first
      second (fun label => z0 (sigma label)))
    (firstEdge : first.data.incidence.Edge)
    (secondEdge : second.data.incidence.Edge) :
    Definition53TruncatedOverlap
        (definition57FixedInteractionContext_relabelInv hcovariant sigma
          first second z0
          context).toDefinition53InteractionContext
        firstEdge secondEdge ↔
      Definition53TruncatedOverlap
        context.toDefinition53InteractionContext firstEdge secondEdge :=
  exists_congr fun time => and_congr
    (definition53EdgePrecollisionAt_relabelInv_iff hcovariant sigma
      first second z0 context firstEdge secondEdge time)
    (by rw [definition53ComposedGoverningValue_relabelInv hequivariant
      hcovariant sigma first second z0 context firstEdge secondEdge
      time])

/-- Definition 5.3(3) holds at the inverse-transported context exactly
when it holds at the original context. -/
theorem definition53EdgeNoninteraction_relabelInv_iff
    {truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau Lambda Gamma rule}
    (hequivariant : Definition51RuleRelabelEquivariance rule)
    (hcovariant : Definition51PartialDynamicsRelabelCovariance
      truncated.partialDynamics)
    (sigma : Equiv.Perm (Definition46ParticleLabel N))
    (first second : Definition53OneLayerCMolecule N ell)
    (z0 : Definition51FullConfiguration d N)
    (context : Definition57FixedInteractionContext truncated first
      second (fun label => z0 (sigma label)))
    (firstEdge : first.data.incidence.Edge)
    (secondEdge : second.data.incidence.Edge) :
    Definition53EdgeNoninteraction
        (definition57FixedInteractionContext_relabelInv hcovariant sigma
          first second z0
          context).toDefinition53InteractionContext
        firstEdge secondEdge ↔
      Definition53EdgeNoninteraction
        context.toDefinition53InteractionContext firstEdge secondEdge :=
  or_congr
    (definition53NoOverlap_relabelInv_iff hcovariant sigma first second
      z0 context firstEdge secondEdge)
    (definition53TruncatedOverlap_relabelInv_iff hequivariant hcovariant
      sigma first second z0 context firstEdge secondEdge)

/-- Remark 5.4's interaction relation holds at the inverse-transported
context exactly when it holds at the original context. -/
theorem definition53EdgeInteraction_relabelInv_iff
    {truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau Lambda Gamma rule}
    (hequivariant : Definition51RuleRelabelEquivariance rule)
    (hcovariant : Definition51PartialDynamicsRelabelCovariance
      truncated.partialDynamics)
    (sigma : Equiv.Perm (Definition46ParticleLabel N))
    (first second : Definition53OneLayerCMolecule N ell)
    (z0 : Definition51FullConfiguration d N)
    (context : Definition57FixedInteractionContext truncated first
      second (fun label => z0 (sigma label)))
    (firstEdge : first.data.incidence.Edge)
    (secondEdge : second.data.incidence.Edge) :
    Definition53EdgeInteraction
        (definition57FixedInteractionContext_relabelInv hcovariant sigma
          first second z0
          context).toDefinition53InteractionContext
        firstEdge secondEdge ↔
      Definition53EdgeInteraction
        context.toDefinition53InteractionContext firstEdge secondEdge :=
  not_congr
    (definition53EdgeNoninteraction_relabelInv_iff hequivariant
      hcovariant sigma first second z0 context firstEdge secondEdge)

/-- The union coordinate of a first-molecule edge is carried by the
identity-on-labels union cast onto the isomorphic image edge. -/
theorem definition53SameParticleSetsUnionIndexEquiv_firstEdgeParticle
    (molecules molecules' : Definition53DisjointMoleculePair N ell)
    (h1 : molecules'.first.particleSet = molecules.first.particleSet)
    (h2 : molecules'.second.particleSet = molecules.second.particleSet)
    (iso₁ : MoleculeDataIso molecules.first.data molecules'.first.data)
    (hlabel₁ : ∀ line : molecules.first.data.incidence.Line,
      (molecules'.first.lineLabelEquiv
        (iso₁.incidenceIso.lineEquiv line)).1 =
        (molecules.first.lineLabelEquiv line).1)
    (edge : molecules.first.data.incidence.Edge) :
    definition53SameParticleSetsUnionIndexEquiv molecules molecules'
        h1 h2 (molecules.firstEdgeParticle edge) =
      molecules'.firstEdgeParticle (iso₁.incidenceIso.edgeEquiv edge) := by
  show (Fintype.equivFin _)
      ((definition53SameParticleSetsUnionCastEquiv molecules molecules'
        h1 h2)
        ((Fintype.equivFin _).symm
          ((Fintype.equivFin _) (molecules.firstLabelInUnion
            (molecules.first.lineLabelEquiv
              (molecules.first.data.incidence.lineOfEdge edge)))))) = _
  rw [Equiv.symm_apply_apply]
  refine congrArg (Fintype.equivFin _) (Subtype.ext ?_)
  show (molecules.first.lineLabelEquiv
      (molecules.first.data.incidence.lineOfEdge edge)).1 =
    (molecules'.first.lineLabelEquiv
      (molecules'.first.data.incidence.lineOfEdge
        (iso₁.incidenceIso.edgeEquiv edge))).1
  rw [iso₁.incidenceIso.lineOfEdge_map edge,
    hlabel₁ (molecules.first.data.incidence.lineOfEdge edge)]

/-- The union coordinate of a second-molecule edge is carried by the
identity-on-labels union cast onto the isomorphic image edge. -/
theorem definition53SameParticleSetsUnionIndexEquiv_secondEdgeParticle
    (molecules molecules' : Definition53DisjointMoleculePair N ell)
    (h1 : molecules'.first.particleSet = molecules.first.particleSet)
    (h2 : molecules'.second.particleSet = molecules.second.particleSet)
    (iso₂ : MoleculeDataIso molecules.second.data
      molecules'.second.data)
    (hlabel₂ : ∀ line : molecules.second.data.incidence.Line,
      (molecules'.second.lineLabelEquiv
        (iso₂.incidenceIso.lineEquiv line)).1 =
        (molecules.second.lineLabelEquiv line).1)
    (edge : molecules.second.data.incidence.Edge) :
    definition53SameParticleSetsUnionIndexEquiv molecules molecules'
        h1 h2 (molecules.secondEdgeParticle edge) =
      molecules'.secondEdgeParticle
        (iso₂.incidenceIso.edgeEquiv edge) := by
  show (Fintype.equivFin _)
      ((definition53SameParticleSetsUnionCastEquiv molecules molecules'
        h1 h2)
        ((Fintype.equivFin _).symm
          ((Fintype.equivFin _) (molecules.secondLabelInUnion
            (molecules.second.lineLabelEquiv
              (molecules.second.data.incidence.lineOfEdge edge)))))) = _
  rw [Equiv.symm_apply_apply]
  refine congrArg (Fintype.equivFin _) (Subtype.ext ?_)
  show (molecules.second.lineLabelEquiv
      (molecules.second.data.incidence.lineOfEdge edge)).1 =
    (molecules'.second.lineLabelEquiv
      (molecules'.second.data.incidence.lineOfEdge
        (iso₂.incidenceIso.edgeEquiv edge))).1
  rw [iso₂.incidenceIso.lineOfEdge_map edge,
    hlabel₂ (molecules.second.data.incidence.lineOfEdge edge)]

/-- The unordered particle pair of two edges is carried by the
identity-on-labels union cast onto the isomorphic image edges. -/
theorem definition53SameParticleSetsUnionIndexEquiv_edgeParticlePair
    (molecules molecules' : Definition53DisjointMoleculePair N ell)
    (h1 : molecules'.first.particleSet = molecules.first.particleSet)
    (h2 : molecules'.second.particleSet = molecules.second.particleSet)
    (iso₁ : MoleculeDataIso molecules.first.data molecules'.first.data)
    (hlabel₁ : ∀ line : molecules.first.data.incidence.Line,
      (molecules'.first.lineLabelEquiv
        (iso₁.incidenceIso.lineEquiv line)).1 =
        (molecules.first.lineLabelEquiv line).1)
    (iso₂ : MoleculeDataIso molecules.second.data
      molecules'.second.data)
    (hlabel₂ : ∀ line : molecules.second.data.incidence.Line,
      (molecules'.second.lineLabelEquiv
        (iso₂.incidenceIso.lineEquiv line)).1 =
        (molecules.second.lineLabelEquiv line).1)
    (firstEdge : molecules.first.data.incidence.Edge)
    (secondEdge : molecules.second.data.incidence.Edge) :
    distinctLabelPairCongr
        (definition53SameParticleSetsUnionIndexEquiv molecules
          molecules' h1 h2)
        (molecules.edgeParticlePair firstEdge secondEdge) =
      molecules'.edgeParticlePair
        (iso₁.incidenceIso.edgeEquiv firstEdge)
        (iso₂.incidenceIso.edgeEquiv secondEdge) := by
  apply Subtype.ext
  rw [distinctLabelPairCongr_coe]
  show Sym2.map _ (Sym2.mk (molecules.firstEdgeParticle firstEdge)
      (molecules.secondEdgeParticle secondEdge)) =
    Sym2.mk (molecules'.firstEdgeParticle
        (iso₁.incidenceIso.edgeEquiv firstEdge))
      (molecules'.secondEdgeParticle
        (iso₂.incidenceIso.edgeEquiv secondEdge))
  rw [Sym2.map_mk,
    definition53SameParticleSetsUnionIndexEquiv_firstEdgeParticle
      molecules molecules' h1 h2 iso₁ hlabel₁ firstEdge,
    definition53SameParticleSetsUnionIndexEquiv_secondEdgeParticle
      molecules molecules' h1 h2 iso₂ hlabel₂ secondEdge]

section IsoMapInteraction

variable {truncated : Definition53TruncatedPartialDynamicsRealization
    d N epsilon tau Lambda Gamma rule}
  {first second first' second' : Definition53OneLayerCMolecule N ell}
  (iso₁ : MoleculeDataIso first.data first'.data)
  (hset₁ : first'.particleSet = first.particleSet)
  (hlabel₁ : ∀ line : first.data.incidence.Line,
    (first'.lineLabelEquiv (iso₁.incidenceIso.lineEquiv line)).1 =
      (first.lineLabelEquiv line).1)
  (iso₂ : MoleculeDataIso second.data second'.data)
  (hset₂ : second'.particleSet = second.particleSet)
  (hlabel₂ : ∀ line : second.data.incidence.Line,
    (second'.lineLabelEquiv (iso₂.incidenceIso.lineEquiv line)).1 =
      (second.lineLabelEquiv line).1)
  (z0 : Definition51FullConfiguration d N)
  (context : Definition57FixedInteractionContext truncated first
    second z0)

/-- The isomorphism-transported context represents each image edge of
the first molecule on the same time carrier. -/
theorem definition57FixedInteractionContext_isoMap_firstEdgePiece_times
    (edge : first.data.incidence.Edge) :
    ((definition57FixedInteractionContext_isoMap iso₁ hset₁ hlabel₁ iso₂
        hset₂ hlabel₂ z0
        context).toDefinition53InteractionContext.firstEdgePiece
      (iso₁.incidenceIso.edgeEquiv edge)).times =
      (context.toDefinition53InteractionContext.firstEdgePiece
        edge).times := by
  show (((definition53MoleculeReductionWitness_isoMap iso₁ hset₁ hlabel₁
      z0 context.firstReduction).reduction.segmentPieceEquiv
      (first'.data.incidence.maximalOvSegmentOf
        (iso₁.incidenceIso.edgeEquiv edge))).1).times =
    ((context.firstReduction.reduction.segmentPieceEquiv
      (first.data.incidence.maximalOvSegmentOf edge)).1).times
  rw [show first'.data.incidence.maximalOvSegmentOf
      (iso₁.incidenceIso.edgeEquiv edge) =
      iso₁.incidenceIso.cSkeletonEdgeEquiv
        (first.data.incidence.maximalOvSegmentOf edge) from
    (RawIncidenceIso.cSkeletonEdgeEquiv_maximalOvSegmentOf
      iso₁.incidenceIso edge).symm]
  exact AssociatedTopologicalReduction.isoTransport_segmentPieceEquiv_times
    iso₁ _ first'.wellFormed context.firstReduction.reduction
    (first.data.incidence.maximalOvSegmentOf edge)

/-- The isomorphism-transported context represents each image edge of
the second molecule on the same time carrier. -/
theorem definition57FixedInteractionContext_isoMap_secondEdgePiece_times
    (edge : second.data.incidence.Edge) :
    ((definition57FixedInteractionContext_isoMap iso₁ hset₁ hlabel₁ iso₂
        hset₂ hlabel₂ z0
        context).toDefinition53InteractionContext.secondEdgePiece
      (iso₂.incidenceIso.edgeEquiv edge)).times =
      (context.toDefinition53InteractionContext.secondEdgePiece
        edge).times := by
  show (((definition53MoleculeReductionWitness_isoMap iso₂ hset₂ hlabel₂
      z0 context.secondReduction).reduction.segmentPieceEquiv
      (second'.data.incidence.maximalOvSegmentOf
        (iso₂.incidenceIso.edgeEquiv edge))).1).times =
    ((context.secondReduction.reduction.segmentPieceEquiv
      (second.data.incidence.maximalOvSegmentOf edge)).1).times
  rw [show second'.data.incidence.maximalOvSegmentOf
      (iso₂.incidenceIso.edgeEquiv edge) =
      iso₂.incidenceIso.cSkeletonEdgeEquiv
        (second.data.incidence.maximalOvSegmentOf edge) from
    (RawIncidenceIso.cSkeletonEdgeEquiv_maximalOvSegmentOf
      iso₂.incidenceIso edge).symm]
  exact AssociatedTopologicalReduction.isoTransport_segmentPieceEquiv_times
    iso₂ _ second'.wellFormed context.secondReduction.reduction
    (second.data.incidence.maximalOvSegmentOf edge)

/-- The edge pre-collision clause holds at the isomorphism-transported
context on the image edges exactly when it holds at the original
context. -/
theorem definition53EdgePrecollisionAt_isoMap_iff
    (firstEdge : first.data.incidence.Edge)
    (secondEdge : second.data.incidence.Edge) (time : ℝ≥0) :
    Definition53EdgePrecollisionAt
        (definition57FixedInteractionContext_isoMap iso₁ hset₁ hlabel₁
          iso₂ hset₂ hlabel₂ z0
          context).toDefinition53InteractionContext
        (iso₁.incidenceIso.edgeEquiv firstEdge)
        (iso₂.incidenceIso.edgeEquiv secondEdge) time ↔
      Definition53EdgePrecollisionAt
        context.toDefinition53InteractionContext firstEdge secondEdge
        time := by
  have hdisjoint' : Disjoint first'.particleSet second'.particleSet := by
    rw [hset₁, hset₂]
    exact context.particleSets_disjoint
  have hprecoll := (definition53ComposedUnionTrajectory_congr
    (truncated := truncated)
    (definition57DisjointMoleculePair first second
      context.particleSets_disjoint)
    (definition57DisjointMoleculePair first' second' hdisjoint')
    hset₁ hset₂ z0).particlePairPrecollisionalAt_iff epsilon time
    ((definition57DisjointMoleculePair first second
      context.particleSets_disjoint).edgeParticlePair firstEdge
      secondEdge)
  rw [definition53SameParticleSetsUnionIndexEquiv_edgeParticlePair
    (definition57DisjointMoleculePair first second
      context.particleSets_disjoint)
    (definition57DisjointMoleculePair first' second' hdisjoint')
    hset₁ hset₂ iso₁ hlabel₁ iso₂ hlabel₂ firstEdge secondEdge]
    at hprecoll
  unfold Definition53EdgePrecollisionAt
  rw [definition57FixedInteractionContext_isoMap_firstEdgePiece_times
      iso₁ hset₁ hlabel₁ iso₂ hset₂ hlabel₂ z0 context firstEdge,
    definition57FixedInteractionContext_isoMap_secondEdgePiece_times
      iso₁ hset₁ hlabel₁ iso₂ hset₂ hlabel₂ z0 context secondEdge]
  exact and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl
    hprecoll.symm))

/-- Definition 5.3(3a) holds at the isomorphism-transported context on
the image edges exactly when it holds at the original context. -/
theorem definition53NoOverlap_isoMap_iff
    (firstEdge : first.data.incidence.Edge)
    (secondEdge : second.data.incidence.Edge) :
    Definition53NoOverlap
        (definition57FixedInteractionContext_isoMap iso₁ hset₁ hlabel₁
          iso₂ hset₂ hlabel₂ z0
          context).toDefinition53InteractionContext
        (iso₁.incidenceIso.edgeEquiv firstEdge)
        (iso₂.incidenceIso.edgeEquiv secondEdge) ↔
      Definition53NoOverlap context.toDefinition53InteractionContext
        firstEdge secondEdge :=
  forall_congr' fun time => not_congr
    (definition53EdgePrecollisionAt_isoMap_iff iso₁ hset₁ hlabel₁ iso₂
      hset₂ hlabel₂ z0 context firstEdge secondEdge time)

/-- Under rule equivariance, the composed governing value at the
isomorphism-transported context on the image edges equals the value at
the original context. -/
theorem definition53ComposedGoverningValue_isoMap
    (hequivariant : Definition51RuleRelabelEquivariance rule)
    (firstEdge : first.data.incidence.Edge)
    (secondEdge : second.data.incidence.Edge) (time : ℝ≥0) :
    definition53ComposedGoverningValue
        (definition57FixedInteractionContext_isoMap iso₁ hset₁ hlabel₁
          iso₂ hset₂ hlabel₂ z0
          context).toDefinition53InteractionContext
        (iso₁.incidenceIso.edgeEquiv firstEdge)
        (iso₂.incidenceIso.edgeEquiv secondEdge) time =
      definition53ComposedGoverningValue
        context.toDefinition53InteractionContext firstEdge secondEdge
        time := by
  have hdisjoint' : Disjoint first'.particleSet second'.particleSet := by
    rw [hset₁, hset₂]
    exact context.particleSets_disjoint
  have hconjTraj := definition53ComposedUnionTrajectory_congr
    (truncated := truncated)
    (definition57DisjointMoleculePair first second
      context.particleSets_disjoint)
    (definition57DisjointMoleculePair first' second' hdisjoint')
    hset₁ hset₂ z0
  have hrule := hequivariant
    (definition57DisjointMoleculePair first second
      context.particleSets_disjoint).unionParticleSet
    (definition57DisjointMoleculePair first' second'
      hdisjoint').unionParticleSet
    (definition53SameParticleSetsUnionCastEquiv
      (definition57DisjointMoleculePair first second
        context.particleSets_disjoint)
      (definition57DisjointMoleculePair first' second' hdisjoint')
      hset₁ hset₂)
    time
    (context.toDefinition53InteractionContext.composedHistory time)
    ((definition57FixedInteractionContext_isoMap iso₁ hset₁ hlabel₁ iso₂
      hset₂ hlabel₂ z0
      context).toDefinition53InteractionContext.composedHistory time)
    (fun s index => (hconjTraj s.1 index).symm)
    ((definition57DisjointMoleculePair first second
      context.particleSets_disjoint).edgeParticlePair firstEdge
      secondEdge)
  rw [show distinctLabelPairCongr
      ((Fintype.equivFin _).symm.trans
        ((definition53SameParticleSetsUnionCastEquiv
          (definition57DisjointMoleculePair first second
            context.particleSets_disjoint)
          (definition57DisjointMoleculePair first' second' hdisjoint')
          hset₁ hset₂).trans (Fintype.equivFin _)))
      ((definition57DisjointMoleculePair first second
        context.particleSets_disjoint).edgeParticlePair firstEdge
        secondEdge) =
      (definition57DisjointMoleculePair first' second'
        hdisjoint').edgeParticlePair
        (iso₁.incidenceIso.edgeEquiv firstEdge)
        (iso₂.incidenceIso.edgeEquiv secondEdge) from
    definition53SameParticleSetsUnionIndexEquiv_edgeParticlePair
      (definition57DisjointMoleculePair first second
        context.particleSets_disjoint)
      (definition57DisjointMoleculePair first' second' hdisjoint')
      hset₁ hset₂ iso₁ hlabel₁ iso₂ hlabel₂ firstEdge secondEdge]
    at hrule
  rw [definition53ComposedGoverningValue_eq_rule,
    definition53ComposedGoverningValue_eq_rule]
  exact (show rule
      (definition57FixedInteractionContext_isoMap iso₁ hset₁ hlabel₁
        iso₂ hset₂ hlabel₂ z0
        context).toDefinition53InteractionContext.molecules.unionParticleSet
      time
      ((definition57FixedInteractionContext_isoMap iso₁ hset₁ hlabel₁
        iso₂ hset₂ hlabel₂ z0
        context).toDefinition53InteractionContext.composedHistory time)
      ((definition57FixedInteractionContext_isoMap iso₁ hset₁ hlabel₁
        iso₂ hset₂ hlabel₂ z0
        context).toDefinition53InteractionContext.molecules.edgeParticlePair
        (iso₁.incidenceIso.edgeEquiv firstEdge)
        (iso₂.incidenceIso.edgeEquiv secondEdge)) =
    rule
      context.toDefinition53InteractionContext.molecules.unionParticleSet
      time
      (context.toDefinition53InteractionContext.composedHistory time)
      (context.toDefinition53InteractionContext.molecules.edgeParticlePair
        firstEdge secondEdge) from hrule)

/-- Definition 5.3(3b) holds at the isomorphism-transported context on
the image edges exactly when it holds at the original context. -/
theorem definition53TruncatedOverlap_isoMap_iff
    (hequivariant : Definition51RuleRelabelEquivariance rule)
    (firstEdge : first.data.incidence.Edge)
    (secondEdge : second.data.incidence.Edge) :
    Definition53TruncatedOverlap
        (definition57FixedInteractionContext_isoMap iso₁ hset₁ hlabel₁
          iso₂ hset₂ hlabel₂ z0
          context).toDefinition53InteractionContext
        (iso₁.incidenceIso.edgeEquiv firstEdge)
        (iso₂.incidenceIso.edgeEquiv secondEdge) ↔
      Definition53TruncatedOverlap
        context.toDefinition53InteractionContext firstEdge secondEdge :=
  exists_congr fun time => and_congr
    (definition53EdgePrecollisionAt_isoMap_iff iso₁ hset₁ hlabel₁ iso₂
      hset₂ hlabel₂ z0 context firstEdge secondEdge time)
    (by rw [definition53ComposedGoverningValue_isoMap iso₁ hset₁ hlabel₁
      iso₂ hset₂ hlabel₂ z0 context hequivariant firstEdge secondEdge
      time])

/-- Definition 5.3(3) holds at the isomorphism-transported context on
the image edges exactly when it holds at the original context. -/
theorem definition53EdgeNoninteraction_isoMap_iff
    (hequivariant : Definition51RuleRelabelEquivariance rule)
    (firstEdge : first.data.incidence.Edge)
    (secondEdge : second.data.incidence.Edge) :
    Definition53EdgeNoninteraction
        (definition57FixedInteractionContext_isoMap iso₁ hset₁ hlabel₁
          iso₂ hset₂ hlabel₂ z0
          context).toDefinition53InteractionContext
        (iso₁.incidenceIso.edgeEquiv firstEdge)
        (iso₂.incidenceIso.edgeEquiv secondEdge) ↔
      Definition53EdgeNoninteraction
        context.toDefinition53InteractionContext firstEdge secondEdge :=
  or_congr
    (definition53NoOverlap_isoMap_iff iso₁ hset₁ hlabel₁ iso₂ hset₂
      hlabel₂ z0 context firstEdge secondEdge)
    (definition53TruncatedOverlap_isoMap_iff iso₁ hset₁ hlabel₁ iso₂
      hset₂ hlabel₂ z0 context hequivariant firstEdge secondEdge)

/-- Remark 5.4's interaction relation holds at the
isomorphism-transported context on the image edges exactly when it
holds at the original context. -/
theorem definition53EdgeInteraction_isoMap_iff
    (hequivariant : Definition51RuleRelabelEquivariance rule)
    (firstEdge : first.data.incidence.Edge)
    (secondEdge : second.data.incidence.Edge) :
    Definition53EdgeInteraction
        (definition57FixedInteractionContext_isoMap iso₁ hset₁ hlabel₁
          iso₂ hset₂ hlabel₂ z0
          context).toDefinition53InteractionContext
        (iso₁.incidenceIso.edgeEquiv firstEdge)
        (iso₂.incidenceIso.edgeEquiv secondEdge) ↔
      Definition53EdgeInteraction
        context.toDefinition53InteractionContext firstEdge secondEdge :=
  not_congr
    (definition53EdgeNoninteraction_isoMap_iff iso₁ hset₁ hlabel₁ iso₂
      hset₂ hlabel₂ z0 context hequivariant firstEdge secondEdge)

end IsoMapInteraction

end

end Boltzmann.HardSphere
