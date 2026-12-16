module

public import Boltzmann.HardSphere.ExactPenroseEquation510PermutedCoherence
public import Boltzmann.HardSphere.InteractionIndicatorsRelabelMolecule

/-!
# Transport of the whole-molecule trajectory along a relabeling

The certified overlap-order event of the permuted coherence boundary
reads the whole-molecule partial trajectory through the ambient
realization.  This module proves the composite conjugacy: under relabel
covariance, the source molecule's trajectory at the pulled-back
configuration is conjugate to the target molecule's trajectory at the
ambient configuration, under the canonical line-index conjugation of the
relabeling.  Both label-side inputs — that the induced ambient
permutation carries the source particle set onto the target particle set
and intertwines the line labels — are theorems of the induced
permutation, so the conjugacy needs no docking data.

Everything here is proved from relabel covariance alone; no boundary is
consumed.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open Boltzmann.Molecule
open scoped NNReal

noncomputable section

variable {d N ell : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
  {rule : Definition51ModifiedEvolutionRule d N epsilon}

/-- Under relabel covariance, the partial trajectory of a subset at the
pulled-back configuration agrees with the partial trajectory of the
image subset at the ambient configuration, read at any label carried by
the permutation. -/
theorem definition51PartialTrajectory_relabel_subset
    {family : Definition51PartialDynamicsRealization d N epsilon rule}
    (hcovariant : Definition51PartialDynamicsRelabelCovariance family)
    (sigma : Equiv.Perm (Definition46ParticleLabel N))
    (lambda P : Definition51ParticleSubset N)
    (hP : lambda.image sigma = P)
    (z0 : Definition51FullConfiguration d N) (t : ℝ≥0)
    (sourceLabel : Definition51SubsetLabel lambda)
    (targetLabel : Definition51SubsetLabel P)
    (hvalue : targetLabel.1 = sigma sourceLabel.1) :
    definition51PartialTrajectory family lambda
        (definition51RestrictConfiguration lambda
          (fun label => z0 (sigma label))) t sourceLabel =
      definition51PartialTrajectory family P
        (definition51RestrictConfiguration P z0) t targetLabel := by
  subst hP
  have hlabel : targetLabel =
      definition51SubsetLabelRelabelEquiv sigma lambda sourceLabel :=
    Subtype.ext hvalue
  rw [hlabel, definition51RestrictConfiguration_image sigma lambda z0,
    hcovariant sigma lambda
      (definition51RestrictConfiguration lambda
        (fun label => z0 (sigma label))) t]
  show definition51PartialTrajectory family lambda
      (definition51RestrictConfiguration lambda
        (fun label => z0 (sigma label))) t sourceLabel =
    definition51PartialTrajectory family lambda
      (definition51RestrictConfiguration lambda
        (fun label => z0 (sigma label))) t
      ((definition51SubsetLabelRelabelEquiv sigma lambda).symm
        ((definition51SubsetLabelRelabelEquiv sigma lambda)
          sourceLabel))
  rw [Equiv.symm_apply_apply]

/-- The whole-molecule trajectory read at one line index is the selected
partial trajectory of the ambient particle set at the corresponding
subset label. -/
theorem definition57ExactMoleculePartialTrajectory_eq_partialTrajectory
    {truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau Lambda Gamma rule}
    (M : Definition57OneLayerMolecule ell)
    (ambient : Definition57ExactAmbientRealization N M)
    (z0 : Definition51FullConfiguration d N) (t : ℝ≥0)
    (index : Fin M.molecule.data.incidence.lineCount) :
    definition57ExactMoleculePartialTrajectory truncated M ambient z0 t
        index =
      definition51PartialTrajectory truncated.partialDynamics
        ambient.particleSet
        (definition51RestrictConfiguration ambient.particleSet z0) t
        (ambient.lineLabelEquiv (Identity.equivFin.symm index)) :=
  rfl

/-- Under relabel covariance, the source molecule's trajectory at the
pulled-back configuration is conjugate to the target molecule's
trajectory under the canonical line-index conjugation: both label-side
inputs are theorems of the induced ambient permutation. -/
theorem definition57ExactMoleculePartialTrajectory_relabelConjugate
    {truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau Lambda Gamma rule}
    (hcovariant : Definition51PartialDynamicsRelabelCovariance
      truncated.partialDynamics)
    {source target : Definition57OneLayerMolecule ell}
    (relabeling : Definition57OrderPreservingNonrootRelabeling
      source.molecule target.molecule)
    (sourceAmbient : Definition57ExactAmbientRealization N source)
    (targetAmbient : Definition57ExactAmbientRealization N target)
    (z0 : Definition51FullConfiguration d N) :
    TrajectoryConjugate
      (definition57ExactMoleculePartialTrajectory truncated source
        sourceAmbient
        (fun label => z0
          (definition57ExactEquation510InducedAmbientPermutation
            relabeling sourceAmbient targetAmbient label)))
      (definition57ExactMoleculePartialTrajectory truncated target
        targetAmbient z0)
      relabeling.dataIso.incidenceIso.lineIndexEquiv := by
  intro t index
  have hindex : Identity.equivFin.symm
      (relabeling.dataIso.incidenceIso.lineIndexEquiv index) =
      relabeling.dataIso.incidenceIso.lineEquiv
        (Identity.equivFin.symm index) := by
    show Identity.equivFin.symm (Identity.equivFin
      (relabeling.dataIso.incidenceIso.lineEquiv
        (Identity.equivFin.symm index))) = _
    rw [Equiv.symm_apply_apply]
  rw [definition57ExactMoleculePartialTrajectory_eq_partialTrajectory,
    definition57ExactMoleculePartialTrajectory_eq_partialTrajectory,
    hindex]
  exact definition51PartialTrajectory_relabel_subset hcovariant
    (definition57ExactEquation510InducedAmbientPermutation relabeling
      sourceAmbient targetAmbient)
    sourceAmbient.particleSet targetAmbient.particleSet
    (definition57ExactEquation510InducedAmbientPermutation_image_particleSet
      relabeling sourceAmbient targetAmbient)
    z0 t
    (sourceAmbient.lineLabelEquiv (Identity.equivFin.symm index))
    (targetAmbient.lineLabelEquiv
      (relabeling.dataIso.incidenceIso.lineEquiv
        (Identity.equivFin.symm index)))
    (definition57ExactEquation510InducedAmbientPermutation_lineLabel
      relabeling sourceAmbient targetAmbient
      (Identity.equivFin.symm index)).symm

/-- The particle-line matching of a certified overlap schedule transfers
to the transported reduction: the transported segment-piece assignment
follows the target molecule's line ownership. -/
theorem definition57ExactCertifiedOverlapSchedule_particleLines_isoTransport
    {truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau Lambda Gamma rule}
    {source target : Definition57OneLayerMolecule ell}
    (iso : MoleculeDataIso source.molecule.data target.molecule.data)
    (sourceAmbient : Definition57ExactAmbientRealization N source)
    (targetAmbient : Definition57ExactAmbientRealization N target)
    (w z0 : Definition51FullConfiguration d N)
    (hconj : TrajectoryConjugate
      (definition57ExactMoleculePartialTrajectory truncated source
        sourceAmbient w)
      (definition57ExactMoleculePartialTrajectory truncated target
        targetAmbient z0)
      iso.incidenceIso.lineIndexEquiv)
    (schedule : Definition57ExactCertifiedOverlapSchedule truncated
      source sourceAmbient w)
    (edge : target.molecule.data.incidence.Edge) :
    ((schedule.reduction.isoTransport iso
        hconj
        target.molecule.wellFormed).segmentPieceEquiv
      (target.molecule.data.incidence.maximalOvSegmentOf
        edge)).1.particle =
      Identity.equivFin
        (target.molecule.data.incidence.lineOfEdge edge) := by
  have hseg : iso.incidenceIso.cSkeletonEdgeEquiv.symm
      (target.molecule.data.incidence.maximalOvSegmentOf edge) =
    source.molecule.data.incidence.maximalOvSegmentOf
      (iso.incidenceIso.edgeEquiv.symm edge) := by
    apply iso.incidenceIso.cSkeletonEdgeEquiv.injective
    rw [Equiv.apply_symm_apply,
      RawIncidenceIso.cSkeletonEdgeEquiv_maximalOvSegmentOf,
      Equiv.apply_symm_apply]
  show ((iso.incidenceIso.cSkeletonEdgeEquiv.symm.trans
      (schedule.reduction.segmentPieceEquiv.trans
        (hconj.maximalPieceEquiv.trans
          (maximalPieceHorizonCast
            (associatedTransportTime_eq_of_bounds
              iso.bounds_eq tau)))))
      (target.molecule.data.incidence.maximalOvSegmentOf
        edge)).1.particle =
    Identity.equivFin (target.molecule.data.incidence.lineOfEdge edge)
  simp only [Equiv.trans_apply, maximalPieceHorizonCast_particle,
    TrajectoryConjugate.maximalPieceEquiv_particle]
  rw [hseg, schedule.particleLines
    (iso.incidenceIso.edgeEquiv.symm edge)]
  have hline := iso.incidenceIso.lineOfEdge_map
    (iso.incidenceIso.edgeEquiv.symm edge)
  rw [Equiv.apply_symm_apply] at hline
  show iso.incidenceIso.lineIndexEquiv
      (Identity.equivFin (source.molecule.data.incidence.lineOfEdge
        (iso.incidenceIso.edgeEquiv.symm edge))) =
    Identity.equivFin (target.molecule.data.incidence.lineOfEdge edge)
  rw [hline]
  show Identity.equivFin (iso.incidenceIso.lineEquiv
      (Identity.equivFin.symm (Identity.equivFin
        (source.molecule.data.incidence.lineOfEdge
          (iso.incidenceIso.edgeEquiv.symm edge))))) = _
  rw [Equiv.symm_apply_apply]

/-- Two-element finsets with a distinct presentation present the same
unordered pair. -/
theorem sym2_mk_eq_of_pair_eq {α : Type*} [DecidableEq α] {a b c d : α}
    (hne : a ≠ b) (h : ({a, b} : Finset α) = {c, d}) :
    Sym2.mk a b = Sym2.mk c d := by
  have ha : a ∈ ({c, d} : Finset α) := by
    rw [← h]
    simp
  have hb : b ∈ ({c, d} : Finset α) := by
    rw [← h]
    simp
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
  rcases ha with ha | ha <;> rcases hb with hb | hb
  · exact absurd (ha.trans hb.symm) hne
  · rw [ha, hb]
  · rw [ha, hb]
    exact Sym2.eq_swap
  · exact absurd (ha.trans hb.symm) hne

/-- A raw-incidence isomorphism carries the bottom ports of an atom onto
the bottom ports of the corresponding atom. -/
theorem RawIncidenceIso.bottomPortsAt_map
    {M M' : RawIncidence} (iso : RawIncidenceIso M M') (atom : M.Atom) :
    M'.bottomPortsAt (iso.atomEquiv atom) =
      Finset.image iso.portEquiv (M.bottomPortsAt atom) := by
  unfold RawIncidence.bottomPortsAt
  ext port'
  simp only [Finset.mem_image]
  constructor
  · intro hmem
    refine ⟨iso.portEquiv.symm port', ?_,
      iso.portEquiv.apply_symm_apply port'⟩
    have hport := (M'.mem_portsAtAtomOnSide (iso.atomEquiv atom) .bottom
      port').mp hmem
    rw [M.mem_portsAtAtomOnSide]
    constructor
    · have h := iso.portAtom_map (iso.portEquiv.symm port')
      rw [Equiv.apply_symm_apply, hport.1] at h
      exact (iso.atomEquiv.injective h).symm
    · have h := iso.portSide_map (iso.portEquiv.symm port')
      rw [Equiv.apply_symm_apply] at h
      exact h.symm.trans hport.2
  · rintro ⟨port, hmem, rfl⟩
    have hport := (M.mem_portsAtAtomOnSide atom .bottom port).mp hmem
    rw [M'.mem_portsAtAtomOnSide]
    exact ⟨by rw [iso.portAtom_map, hport.1],
      (iso.portSide_map port).trans hport.2⟩

/-- The unordered line pair of an O-atom is natural in the relabeling:
the target pair is the image of the source pair under the line
renaming.  The correspondence of the two layer O-atoms is supplied as an
equation between their underlying atoms. -/
theorem definition57ExactOAtomLinePair_map
    {source target : Definition57OneLayerMolecule ell}
    (iso : MoleculeDataIso source.molecule.data target.molecule.data)
    (atom : Definition57LayerOAtom source)
    (atom' : Definition57LayerOAtom target)
    (hatom : atom'.1.1 =
      iso.incidenceIso.atomEquiv atom.1.1) :
    definition57ExactOAtomLinePair target atom' =
      Sym2.map iso.incidenceIso.lineEquiv
        (definition57ExactOAtomLinePair source atom) := by
  have hpair : Sym2.mk
      (target.molecule.data.incidence.bottomPortPair
        target.molecule.wellFormed.atomsHaveTwoBottomPorts
        atom'.1.1).first
      (target.molecule.data.incidence.bottomPortPair
        target.molecule.wellFormed.atomsHaveTwoBottomPorts
        atom'.1.1).second =
      Sym2.mk
        (iso.incidenceIso.portEquiv
          (source.molecule.data.incidence.bottomPortPair
            source.molecule.wellFormed.atomsHaveTwoBottomPorts
              atom.1.1).first)
        (iso.incidenceIso.portEquiv
          (source.molecule.data.incidence.bottomPortPair
            source.molecule.wellFormed.atomsHaveTwoBottomPorts
              atom.1.1).second) := by
    apply sym2_mk_eq_of_pair_eq
      (target.molecule.data.incidence.bottomPortPair
        target.molecule.wellFormed.atomsHaveTwoBottomPorts
        atom'.1.1).first_ne_second
    rw [← (target.molecule.data.incidence.bottomPortPair
      target.molecule.wellFormed.atomsHaveTwoBottomPorts
      atom'.1.1).exact_ports,
      show atom'.1.1 =
        iso.incidenceIso.atomEquiv atom.1.1 from hatom,
      RawIncidenceIso.bottomPortsAt_map
        iso.incidenceIso atom.1.1,
      (source.molecule.data.incidence.bottomPortPair
        source.molecule.wellFormed.atomsHaveTwoBottomPorts
          atom.1.1).exact_ports]
    simp [Finset.image_insert]
  show Sym2.mk
      (target.molecule.data.incidence.lineOfEdge
        (target.molecule.data.incidence.portEdge
          (target.molecule.data.incidence.bottomPortPair
            target.molecule.wellFormed.atomsHaveTwoBottomPorts
              atom'.1.1).first))
      (target.molecule.data.incidence.lineOfEdge
        (target.molecule.data.incidence.portEdge
          (target.molecule.data.incidence.bottomPortPair
            target.molecule.wellFormed.atomsHaveTwoBottomPorts
              atom'.1.1).second)) = _
  have hmk := congrArg (Sym2.map (fun port =>
    target.molecule.data.incidence.lineOfEdge
      (target.molecule.data.incidence.portEdge port))) hpair
  rw [Sym2.map_mk, Sym2.map_mk] at hmk
  rw [hmk]
  show Sym2.mk
      (target.molecule.data.incidence.lineOfEdge
        (target.molecule.data.incidence.portEdge
          (iso.incidenceIso.portEquiv
            (source.molecule.data.incidence.bottomPortPair
              source.molecule.wellFormed.atomsHaveTwoBottomPorts
              atom.1.1).first)))
      (target.molecule.data.incidence.lineOfEdge
        (target.molecule.data.incidence.portEdge
          (iso.incidenceIso.portEquiv
            (source.molecule.data.incidence.bottomPortPair
              source.molecule.wellFormed.atomsHaveTwoBottomPorts
              atom.1.1).second))) = _
  rw [iso.incidenceIso.portEdge_map,
    iso.incidenceIso.portEdge_map,
    iso.incidenceIso.lineOfEdge_map,
    iso.incidenceIso.lineOfEdge_map]
  exact (Sym2.map_mk ..).symm

/-- The transported overlap embedding reads the source event through the
atom correspondence and maps its unordered pair by the index
conjugation. -/
theorem AssociatedAtomEventCorrespondence.isoTransport_overlapEmbedding_pair
    {d n n' : ℕ} {sourceData targetData : MoleculeData} {epsilon : ℝ}
    {gamma : RawTrajectory d n} {gamma' : RawTrajectory d n'}
    {e : Fin n ≃ Fin n'} {tau : ℝ≥0}
    (iso : MoleculeDataIso sourceData targetData)
    (h : TrajectoryConjugate gamma gamma' e)
    (events : AssociatedAtomEventCorrespondence sourceData epsilon gamma
      tau)
    (atom : targetData.incidence.OverlapAtom) :
    ((events.isoTransport iso h).overlapEmbedding atom).1.2 =
      Sym2.map e
        ((events.overlapEmbedding
          (iso.incidenceIso.overlapAtomEquiv.symm atom)).1.2) :=
  rfl

/-- Pull a layer O-atom of the target back to a layer O-atom of the
source: kind and layer transfer along the isomorphism. -/
def definition57LayerOAtomPullback
    {source target : Definition57OneLayerMolecule ell}
    (iso : MoleculeDataIso source.molecule.data target.molecule.data)
    (atom' : Definition57LayerOAtom target) :
    Definition57LayerOAtom source :=
  ⟨⟨iso.incidenceIso.atomEquiv.symm atom'.1.1, by
    have h := iso.incidenceIso.atomKind_map
      (iso.incidenceIso.atomEquiv.symm atom'.1.1)
    rw [Equiv.apply_symm_apply] at h
    rw [← h]
    exact atom'.1.2⟩, by
    apply Subtype.ext
    have h := iso.atomLayer_map
      (iso.incidenceIso.atomEquiv.symm atom'.1.1)
    rw [Equiv.apply_symm_apply] at h
    rw [← h, atom'.2]
    exact (congrArg (fun bounds => (LayerBounds.top bounds).1)
      iso.bounds_eq).symm⟩

/-- The pullback's underlying atom is the inverse image. -/
@[simp]
theorem definition57LayerOAtomPullback_val
    {source target : Definition57OneLayerMolecule ell}
    (iso : MoleculeDataIso source.molecule.data target.molecule.data)
    (atom' : Definition57LayerOAtom target) :
    (definition57LayerOAtomPullback iso atom').1.1 =
      iso.incidenceIso.atomEquiv.symm atom'.1.1 :=
  rfl

/-- The unordered particle pair of a target O-atom is the
index-conjugated pair of its pullback. -/
theorem definition57ExactOAtomParticlePair_map
    {source target : Definition57OneLayerMolecule ell}
    (iso : MoleculeDataIso source.molecule.data target.molecule.data)
    (atom' : Definition57LayerOAtom target) :
    definition57ExactOAtomParticlePair target atom' =
      Sym2.map iso.incidenceIso.lineIndexEquiv
        (definition57ExactOAtomParticlePair source
          (definition57LayerOAtomPullback iso atom')) := by
  unfold definition57ExactOAtomParticlePair
  rw [definition57ExactOAtomLinePair_map iso
    (definition57LayerOAtomPullback iso atom') atom'
    (Equiv.apply_symm_apply
      iso.incidenceIso.atomEquiv atom'.1.1).symm,
    Sym2.map_map, Sym2.map_map]
  refine congrArg (fun f => Sym2.map f
    (definition57ExactOAtomLinePair source
      (definition57LayerOAtomPullback iso atom'))) ?_
  funext line
  show Identity.equivFin
      (iso.incidenceIso.lineEquiv line) =
    iso.incidenceIso.lineIndexEquiv
      (Identity.equivFin line)
  show _ = Identity.equivFin (iso.incidenceIso.lineEquiv
    (Identity.equivFin.symm (Identity.equivFin line)))
  rw [Equiv.symm_apply_apply]

/-- The O-atom event-pair law transfers to the transported reduction:
the transported overlap embedding displays the target O-atom's particle
pair. -/
theorem definition57ExactCertifiedOverlapSchedule_eventPair_isoTransport
    {truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau Lambda Gamma rule}
    {source target : Definition57OneLayerMolecule ell}
    (iso : MoleculeDataIso source.molecule.data target.molecule.data)
    (sourceAmbient : Definition57ExactAmbientRealization N source)
    (targetAmbient : Definition57ExactAmbientRealization N target)
    (w z0 : Definition51FullConfiguration d N)
    (hconj : TrajectoryConjugate
      (definition57ExactMoleculePartialTrajectory truncated source
        sourceAmbient w)
      (definition57ExactMoleculePartialTrajectory truncated target
        targetAmbient z0)
      iso.incidenceIso.lineIndexEquiv)
    (schedule : Definition57ExactCertifiedOverlapSchedule truncated
      source sourceAmbient w)
    (atom' : Definition57LayerOAtom target) :
    ((schedule.reduction.isoTransport iso
        hconj
        target.molecule.wellFormed).events.overlapEmbedding
      atom'.1).pair =
      definition57ExactOAtomParticlePair target atom' := by
  have hatomEq :
      iso.incidenceIso.overlapAtomEquiv.symm atom'.1 =
      (definition57LayerOAtomPullback iso atom').1 :=
    Subtype.ext rfl
  show ((schedule.reduction.events.isoTransport iso
      hconj).overlapEmbedding atom'.1).1.2 = _
  rw [AssociatedAtomEventCorrespondence.isoTransport_overlapEmbedding_pair,
    hatomEq,
    show ((schedule.reduction.events.overlapEmbedding
        (definition57LayerOAtomPullback iso atom').1).1.2 :
        Sym2 _) =
      definition57ExactOAtomParticlePair source
        (definition57LayerOAtomPullback iso atom') from
      schedule.event_pair_eq
        (definition57LayerOAtomPullback iso atom')]
  exact (definition57ExactOAtomParticlePair_map iso atom').symm


/-- Transport a certified overlap schedule along the relabeling: all
three clauses ride the isomorphism transport of the reduction over the
whole-molecule trajectory conjugacy. -/
noncomputable def definition57ExactCertifiedOverlapSchedule_relabelMap
    {truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau Lambda Gamma rule}
    (hcovariant : Definition51PartialDynamicsRelabelCovariance
      truncated.partialDynamics)
    {source target : Definition57OneLayerMolecule ell}
    (relabeling : Definition57OrderPreservingNonrootRelabeling
      source.molecule target.molecule)
    (sourceAmbient : Definition57ExactAmbientRealization N source)
    (targetAmbient : Definition57ExactAmbientRealization N target)
    (z0 : Definition51FullConfiguration d N)
    (schedule : Definition57ExactCertifiedOverlapSchedule truncated
      source sourceAmbient
      (fun label => z0
        (definition57ExactEquation510InducedAmbientPermutation relabeling
          sourceAmbient targetAmbient label))) :
    Definition57ExactCertifiedOverlapSchedule truncated target
      targetAmbient z0 where
  reduction := schedule.reduction.isoTransport relabeling.dataIso
    (definition57ExactMoleculePartialTrajectory_relabelConjugate
      hcovariant relabeling sourceAmbient targetAmbient z0)
    target.molecule.wellFormed
  particleLines :=
    definition57ExactCertifiedOverlapSchedule_particleLines_isoTransport
      relabeling.dataIso sourceAmbient targetAmbient
      (fun label => z0
        (definition57ExactEquation510InducedAmbientPermutation relabeling
          sourceAmbient targetAmbient label)) z0
      (definition57ExactMoleculePartialTrajectory_relabelConjugate
        hcovariant relabeling sourceAmbient targetAmbient z0) schedule
  event_pair_eq :=
    definition57ExactCertifiedOverlapSchedule_eventPair_isoTransport
      relabeling.dataIso sourceAmbient targetAmbient
      (fun label => z0
        (definition57ExactEquation510InducedAmbientPermutation relabeling
          sourceAmbient targetAmbient label)) z0
      (definition57ExactMoleculePartialTrajectory_relabelConjugate
        hcovariant relabeling sourceAmbient targetAmbient z0) schedule

/-- The certified overlap-order event at the pulled-back configuration
transports to the target event. -/
theorem definition57ExactCertifiedOverlapOrderEvent_relabelMap
    {truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau Lambda Gamma rule}
    (hcovariant : Definition51PartialDynamicsRelabelCovariance
      truncated.partialDynamics)
    {source target : Definition57OneLayerMolecule ell}
    (relabeling : Definition57OrderPreservingNonrootRelabeling
      source.molecule target.molecule)
    (sourceAmbient : Definition57ExactAmbientRealization N source)
    (targetAmbient : Definition57ExactAmbientRealization N target)
    (z0 : Definition51FullConfiguration d N)
    (h : Definition57ExactCertifiedOverlapOrderEvent truncated source
      sourceAmbient
      (definition51RelabelFullConfiguration
        (definition57ExactEquation510InducedAmbientPermutation relabeling
          sourceAmbient targetAmbient) z0)) :
    Definition57ExactCertifiedOverlapOrderEvent truncated target
      targetAmbient z0 :=
  h.elim fun schedule =>
    ⟨definition57ExactCertifiedOverlapSchedule_relabelMap hcovariant
      relabeling sourceAmbient targetAmbient z0 schedule⟩

/-- Transport a certified overlap schedule back along the relabeling:
the inverse isomorphism and the inverse trajectory conjugacy carry the
target schedule to the source molecule at the pulled-back
configuration. -/
noncomputable def definition57ExactCertifiedOverlapSchedule_relabelMapInv
    {truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau Lambda Gamma rule}
    (hcovariant : Definition51PartialDynamicsRelabelCovariance
      truncated.partialDynamics)
    {source target : Definition57OneLayerMolecule ell}
    (relabeling : Definition57OrderPreservingNonrootRelabeling
      source.molecule target.molecule)
    (sourceAmbient : Definition57ExactAmbientRealization N source)
    (targetAmbient : Definition57ExactAmbientRealization N target)
    (z0 : Definition51FullConfiguration d N)
    (schedule : Definition57ExactCertifiedOverlapSchedule truncated
      target targetAmbient z0) :
    Definition57ExactCertifiedOverlapSchedule truncated source
      sourceAmbient
      (fun label => z0
        (definition57ExactEquation510InducedAmbientPermutation relabeling
          sourceAmbient targetAmbient label)) where
  reduction := schedule.reduction.isoTransport relabeling.dataIso.symm
    (definition57ExactMoleculePartialTrajectory_relabelConjugate
      hcovariant relabeling sourceAmbient targetAmbient z0).symm
    source.molecule.wellFormed
  particleLines :=
    definition57ExactCertifiedOverlapSchedule_particleLines_isoTransport
      relabeling.dataIso.symm targetAmbient sourceAmbient z0
      (fun label => z0
        (definition57ExactEquation510InducedAmbientPermutation relabeling
          sourceAmbient targetAmbient label))
      (definition57ExactMoleculePartialTrajectory_relabelConjugate
        hcovariant relabeling sourceAmbient targetAmbient z0).symm
      schedule
  event_pair_eq :=
    definition57ExactCertifiedOverlapSchedule_eventPair_isoTransport
      relabeling.dataIso.symm targetAmbient sourceAmbient z0
      (fun label => z0
        (definition57ExactEquation510InducedAmbientPermutation relabeling
          sourceAmbient targetAmbient label))
      (definition57ExactMoleculePartialTrajectory_relabelConjugate
        hcovariant relabeling sourceAmbient targetAmbient z0).symm
      schedule

/-- The certified overlap-order events correspond across the relabeling:
the joint content of the permuted boundary's order clause, derived from
relabel covariance alone. -/
theorem definition57ExactCertifiedOverlapOrderEvent_relabel_iff
    {truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau Lambda Gamma rule}
    (hcovariant : Definition51PartialDynamicsRelabelCovariance
      truncated.partialDynamics)
    {source target : Definition57OneLayerMolecule ell}
    (relabeling : Definition57OrderPreservingNonrootRelabeling
      source.molecule target.molecule)
    (sourceAmbient : Definition57ExactAmbientRealization N source)
    (targetAmbient : Definition57ExactAmbientRealization N target)
    (z0 : Definition51FullConfiguration d N) :
    Definition57ExactCertifiedOverlapOrderEvent truncated target
        targetAmbient z0 ↔
      Definition57ExactCertifiedOverlapOrderEvent truncated source
        sourceAmbient
        (definition51RelabelFullConfiguration
          (definition57ExactEquation510InducedAmbientPermutation
            relabeling sourceAmbient targetAmbient) z0) :=
  ⟨fun h => h.elim fun schedule =>
    ⟨definition57ExactCertifiedOverlapSchedule_relabelMapInv hcovariant
      relabeling sourceAmbient targetAmbient z0 schedule⟩,
  fun h => definition57ExactCertifiedOverlapOrderEvent_relabelMap
    hcovariant relabeling sourceAmbient targetAmbient z0 h⟩

end

end Boltzmann.HardSphere
