module

public import Boltzmann.HardSphere.ExactPenrosePhysicalEquation525ProvedExtensionalForestCoherence
public import Boltzmann.HardSphere.ExactPenrosePhysicalEquation525SourceCoherenceNaturality
public import Boltzmann.HardSphere.ExactPenroseEquation510CanonicalReconstructionEdgeNaturality

/-!
# Proved extensional bijection in physical equation (5.25)

The two exact particle-line edges below each final O-atom reconstruct its
literal scheduled possible overlap after complete reverse deletion.  Global
all-O-deletion confluence makes that edge reconstruction natural across a
physical isomorphism of two created targets.  The induced physical base
isomorphism therefore carries the first selected Penrose forest to the
second, closing the exact extensional reconstruction and bijection boundary.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open Boltzmann.Molecule

noncomputable section

/-- The two exact lower-branch edges of one O-atom, as an unordered pair. -/
def definition510OAtomBottomEdgePair (M : RawIncidence)
    (hbottom : M.AtomsHaveTwoBottomPorts) (atom : M.OAtom) :
    Sym2 M.Edge :=
  let pair := M.bottomPortPair hbottom atom.1
  Sym2.mk (M.portEdge pair.first) (M.portEdge pair.second)

/-- The lower-branch edge pair is independent of the chosen exhaustive
bottom-port presentation. -/
theorem definition510OAtomBottomEdgePair_eq_pair (M : RawIncidence)
    (hbottom : M.AtomsHaveTwoBottomPorts) (atom : M.OAtom)
    (pair : M.BottomPortPair atom.1) :
    definition510OAtomBottomEdgePair M hbottom atom =
      Sym2.mk (M.portEdge pair.first) (M.portEdge pair.second) := by
  let selected := M.bottomPortPair hbottom atom.1
  change Sym2.map M.portEdge (Sym2.mk selected.first selected.second) =
    Sym2.map M.portEdge (Sym2.mk pair.first pair.second)
  rw [selected.sym2_eq pair]

namespace OCreation

/-- For a retained O-atom, applying the deletion edge map to its final
lower-branch pair recovers the prior lower-branch pair exactly. -/
theorem map_oAtomBottomEdgePair_retainedOAtom
    {source target : MoleculeData}
    (creation : OCreation source target)
    (atom : source.incidence.OAtom) :
    Sym2.map creation.edgeMap
        (definition510OAtomBottomEdgePair target.incidence
          creation.target_wellFormed.atomsHaveTwoBottomPorts
          (creation.optionToOAtom (some atom))) =
      definition510OAtomBottomEdgePair source.incidence
        creation.source_wellFormed.atomsHaveTwoBottomPorts atom := by
  let targetAtom : target.incidence.OAtom :=
    creation.optionToOAtom (some atom)
  let targetPair := target.incidence.bottomPortPair
    creation.target_wellFormed.atomsHaveTwoBottomPorts targetAtom.1
  have htargetAtom_ne : targetAtom.1 ≠ creation.site.atom := by
    exact (creation.atomEquiv.symm atom.1).2
  let firstRetained : RetainedODeletionPort creation.site :=
    ⟨targetPair.first, by
      intro h
      apply htargetAtom_ne
      exact ((target.incidence.mem_bottomPortsAt targetAtom.1
        targetPair.first).mp targetPair.first_mem).1.symm.trans h⟩
  let secondRetained : RetainedODeletionPort creation.site :=
    ⟨targetPair.second, by
      intro h
      apply htargetAtom_ne
      exact ((target.incidence.mem_bottomPortsAt targetAtom.1
        targetPair.second).mp targetPair.second_mem).1.symm.trans h⟩
  have hfirstBottom : creation.portEquiv firstRetained ∈
      source.incidence.bottomPortsAt atom.1 := by
    rw [source.incidence.mem_bottomPortsAt]
    constructor
    · have hmap := creation.portAtom_map firstRetained
      change source.incidence.portAtom (creation.portEquiv firstRetained) =
        creation.atomEquiv
          ⟨target.incidence.portAtom targetPair.first, firstRetained.2⟩ at hmap
      calc
        source.incidence.portAtom (creation.portEquiv firstRetained) =
            creation.atomEquiv
              ⟨target.incidence.portAtom targetPair.first,
                firstRetained.2⟩ := hmap
        _ = creation.atomEquiv
              ⟨targetAtom.1, htargetAtom_ne⟩ := by
            apply congrArg creation.atomEquiv
            apply Subtype.ext
            exact ((target.incidence.mem_bottomPortsAt targetAtom.1
              targetPair.first).mp targetPair.first_mem).1
        _ = atom.1 := by
            change creation.atomEquiv (creation.atomEquiv.symm atom.1) = atom.1
            rw [Equiv.apply_symm_apply]
    · exact (creation.portSide_map firstRetained).trans
        ((target.incidence.mem_bottomPortsAt targetAtom.1
          targetPair.first).mp targetPair.first_mem).2
  have hsecondBottom : creation.portEquiv secondRetained ∈
      source.incidence.bottomPortsAt atom.1 := by
    rw [source.incidence.mem_bottomPortsAt]
    constructor
    · have hmap := creation.portAtom_map secondRetained
      change source.incidence.portAtom (creation.portEquiv secondRetained) =
        creation.atomEquiv
          ⟨target.incidence.portAtom targetPair.second, secondRetained.2⟩ at hmap
      calc
        source.incidence.portAtom (creation.portEquiv secondRetained) =
            creation.atomEquiv
              ⟨target.incidence.portAtom targetPair.second,
                secondRetained.2⟩ := hmap
        _ = creation.atomEquiv
              ⟨targetAtom.1, htargetAtom_ne⟩ := by
            apply congrArg creation.atomEquiv
            apply Subtype.ext
            exact ((target.incidence.mem_bottomPortsAt targetAtom.1
              targetPair.second).mp targetPair.second_mem).1
        _ = atom.1 := by
            change creation.atomEquiv (creation.atomEquiv.symm atom.1) = atom.1
            rw [Equiv.apply_symm_apply]
    · exact (creation.portSide_map secondRetained).trans
        ((target.incidence.mem_bottomPortsAt targetAtom.1
          targetPair.second).mp targetPair.second_mem).2
  have hmapped_ne : creation.portEquiv firstRetained ≠
      creation.portEquiv secondRetained := by
    intro h
    apply targetPair.first_ne_second
    have := creation.portEquiv.injective h
    exact congrArg Subtype.val this
  let sourcePair : source.incidence.BottomPortPair atom.1 :=
    ⟨creation.portEquiv firstRetained,
      creation.portEquiv secondRetained,
      hmapped_ne,
      by
        symm
        apply Finset.eq_of_subset_of_card_le
        · intro port hport
          simp only [Finset.mem_insert, Finset.mem_singleton] at hport
          rcases hport with rfl | rfl
          · exact hfirstBottom
          · exact hsecondBottom
        · rw [creation.source_wellFormed.atomsHaveTwoBottomPorts atom.1]
          simp [hmapped_ne]⟩
  rw [definition510OAtomBottomEdgePair_eq_pair target.incidence
      creation.target_wellFormed.atomsHaveTwoBottomPorts targetAtom targetPair,
    definition510OAtomBottomEdgePair_eq_pair source.incidence
      creation.source_wellFormed.atomsHaveTwoBottomPorts atom sourcePair]
  simp only [Sym2.map_mk]
  apply congrArg₂ Sym2.mk
  · exact (creation.portEdge_map firstRetained).symm
  · exact (creation.portEdge_map secondRetained).symm

/-- For the newly inserted O-atom, applying the deletion edge map to its
final lower-branch pair gives precisely the two selected source edges. -/
theorem map_oAtomBottomEdgePair_insertedOAtom
    {source target : MoleculeData}
    (creation : OCreation source target) :
    Sym2.map creation.edgeMap
        (definition510OAtomBottomEdgePair target.incidence
          creation.target_wellFormed.atomsHaveTwoBottomPorts
          creation.insertedOAtom) =
      Sym2.mk creation.firstReplacement creation.secondReplacement := by
  let pair := target.incidence.bottomPortPair
    creation.target_wellFormed.atomsHaveTwoBottomPorts
      creation.insertedOAtom.1
  rw [definition510OAtomBottomEdgePair_eq_pair target.incidence
    creation.target_wellFormed.atomsHaveTwoBottomPorts
    creation.insertedOAtom pair]
  have hfirstIncidence : target.incidence.EdgeAtAtomOnSide
      creation.site.atom .bottom (target.incidence.portEdge pair.first) := by
    rw [target.incidence.edgeAtAtomOnSide_iff]
    exact ⟨pair.first,
      ((target.incidence.mem_bottomPortsAt creation.site.atom pair.first).mp
        pair.first_mem).1,
      ((target.incidence.mem_bottomPortsAt creation.site.atom pair.first).mp
        pair.first_mem).2,
      rfl⟩
  have hsecondIncidence : target.incidence.EdgeAtAtomOnSide
      creation.site.atom .bottom (target.incidence.portEdge pair.second) := by
    rw [target.incidence.edgeAtAtomOnSide_iff]
    exact ⟨pair.second,
      ((target.incidence.mem_bottomPortsAt creation.site.atom pair.second).mp
        pair.second_mem).1,
      ((target.incidence.mem_bottomPortsAt creation.site.atom pair.second).mp
        pair.second_mem).2,
      rfl⟩
  have hfirst := (creation.site.bottom_edges
    (target.incidence.portEdge pair.first)).mp hfirstIncidence
  have hsecond := (creation.site.bottom_edges
    (target.incidence.portEdge pair.second)).mp hsecondIncidence
  rcases hfirst with hfirst | hfirst <;>
      rcases hsecond with hsecond | hsecond
  · exfalso
    apply pair.lineOfPortEdge_ne
      creation.target_wellFormed.linePathWellFormed
    rw [hfirst, hsecond]
  · rw [hfirst, hsecond, Sym2.map_mk,
      creation.edgeMap_first_lower, creation.edgeMap_second_lower]
  · rw [hfirst, hsecond, Sym2.map_mk,
      creation.edgeMap_second_lower, creation.edgeMap_first_lower]
    exact Sym2.eq_swap
  · exfalso
    apply pair.lineOfPortEdge_ne
      creation.target_wellFormed.linePathWellFormed
    rw [hfirst, hsecond]

end OCreation

namespace Definition510TaggedCreationChain

variable {N ell : ℕ} {base : Definition55FullOneLayerCMolecule N ell}

/-- The exact lower-branch ancestry square missing from the existing
deleted-cluster endpoint certificate: the two final branch edges of every
O-atom map, through the complete reverse-creation edge map, to the literal
unordered edge pair of its scheduled possible overlap. -/
private theorem oAtomEquivFin_bottomEdgePair_map
    {target : LabeledMolecule}
    {chain : LabeledOCreationChain
      (definition510BaseLabeledMolecule base) target}
    {orderedOverlaps : List (Definition510PossibleOverlap base)}
    (tagged : Definition510TaggedCreationChain base chain orderedOverlaps)
    (hnodup : orderedOverlaps.Nodup)
    (atom : target.data.incidence.OAtom) :
    Sym2.map chain.edgeToStart
        (definition510OAtomBottomEdgePair target.data.incidence
          target.wellFormed.atomsHaveTwoBottomPorts atom) =
      Sym2.mk
        ((tagged.creationIndexEquivOrderedOverlaps hnodup
          (tagged.oAtomEquivFin atom)).1).firstEdge
        ((tagged.creationIndexEquivOrderedOverlaps hnodup
          (tagged.oAtomEquivFin atom)).1).secondEdge := by
  induction tagged with
  | nil =>
      exact False.elim ((Definition510CreationTrace.baseOAtomIsEmpty
        (base := base)).false atom)
  | @snoc current final prior priorOverlaps priorTagged overlap created
      firstAncestry secondAncestry ih =>
      have priorNodup : priorOverlaps.Nodup := hnodup.of_append_left
      cases hoption : created.creation.oAtomEquivOption atom with
      | none =>
          have hatom : atom = created.creation.insertedOAtom := by
            apply created.creation.oAtomEquivOption.injective
            exact hoption.trans
              created.creation.oAtomEquivOption_insertedOAtom.symm
          subst atom
          rw [oAtomEquivFin_snoc_insertedOAtom,
            creationIndexEquivOrderedOverlaps_final]
          let pair := definition510OAtomBottomEdgePair final.data.incidence
            final.wellFormed.atomsHaveTwoBottomPorts
            created.creation.insertedOAtom
          calc
            Sym2.map (prior.snoc created).edgeToStart pair =
                Sym2.map prior.edgeToStart
                  (Sym2.map created.creation.edgeMap pair) := by
              rw [Sym2.map_map]
              rfl
            _ = Sym2.map prior.edgeToStart
                (Sym2.mk created.creation.firstReplacement
                  created.creation.secondReplacement) := by
              exact congrArg (Sym2.map prior.edgeToStart)
                (OCreation.map_oAtomBottomEdgePair_insertedOAtom
                  created.creation)
            _ = Sym2.mk overlap.firstEdge overlap.secondEdge := by
              simp only [Sym2.map_mk]
              rw [firstAncestry, secondAncestry]
              rfl
      | some sourceAtom =>
          have hatom : atom =
              created.creation.optionToOAtom (some sourceAtom) := by
            apply created.creation.oAtomEquivOption.injective
            exact hoption.trans
              (created.creation.oAtomEquivOption.apply_symm_apply
                (some sourceAtom)).symm
          subst atom
          rw [oAtomEquivFin_snoc_retainedOAtom,
            creationIndexEquivOrderedOverlaps_prior]
          let pair := definition510OAtomBottomEdgePair final.data.incidence
            final.wellFormed.atomsHaveTwoBottomPorts
            (created.creation.optionToOAtom (some sourceAtom))
          calc
            Sym2.map (prior.snoc created).edgeToStart pair =
                Sym2.map prior.edgeToStart
                  (Sym2.map created.creation.edgeMap pair) := by
              rw [Sym2.map_map]
              rfl
            _ = Sym2.map prior.edgeToStart
                (definition510OAtomBottomEdgePair current.data.incidence
                  current.wellFormed.atomsHaveTwoBottomPorts sourceAtom) := by
              exact congrArg (Sym2.map prior.edgeToStart)
                (OCreation.map_oAtomBottomEdgePair_retainedOAtom
                  created.creation sourceAtom)
            _ = _ := ih priorNodup sourceAtom

end Definition510TaggedCreationChain

namespace Definition510CreationTrace

variable {N ell : ℕ} {base : Definition55FullOneLayerCMolecule N ell}
  {G : Finset (Definition510PossibleOverlap base)}
  {schedule : Definition510OverlapSchedule base G}
  {target : LabeledMolecule}

/-- Trace-specialized exact lower-branch ancestry. -/
theorem canonicalTargetOAtomEquivSet_bottomEdgePair_map
    (trace : Definition510CreationTrace base G schedule target)
    (atom : target.data.incidence.OAtom) :
    Sym2.map trace.edgeToBase
        (definition510OAtomBottomEdgePair target.data.incidence
          target.wellFormed.atomsHaveTwoBottomPorts atom) =
      Sym2.mk
        (trace.canonicalTargetOAtomEquivSet atom).1.firstEdge
        (trace.canonicalTargetOAtomEquivSet atom).1.secondEdge := by
  exact trace.tagged.oAtomEquivFin_bottomEdgePair_map schedule.nodup atom

end Definition510CreationTrace

namespace RawIncidenceIso

/-- Exact incidence isomorphisms transport the literal unordered pair of
lower O-atom branch edges. -/
theorem oAtomBottomEdgePair_map
    {source target : RawIncidence}
    (iso : RawIncidenceIso source target)
    (hbottom : source.AtomsHaveTwoBottomPorts)
    (atom : source.OAtom) :
    Sym2.map iso.edgeEquiv
        (definition510OAtomBottomEdgePair source hbottom atom) =
      definition510OAtomBottomEdgePair target
        (iso.atomsHaveTwoBottomPorts hbottom) (iso.oAtomEquiv atom) := by
  let sourcePair := source.bottomPortPair hbottom atom.1
  have hfirstBottom : iso.portEquiv sourcePair.first ∈
      target.bottomPortsAt (iso.oAtomEquiv atom).1 := by
    rw [target.mem_bottomPortsAt]
    exact ⟨(iso.portAtom_map sourcePair.first).trans
        (congrArg iso.atomEquiv
          ((source.mem_bottomPortsAt atom.1 sourcePair.first).mp
            sourcePair.first_mem).1),
      (iso.portSide_map sourcePair.first).trans
        ((source.mem_bottomPortsAt atom.1 sourcePair.first).mp
          sourcePair.first_mem).2⟩
  have hsecondBottom : iso.portEquiv sourcePair.second ∈
      target.bottomPortsAt (iso.oAtomEquiv atom).1 := by
    rw [target.mem_bottomPortsAt]
    exact ⟨(iso.portAtom_map sourcePair.second).trans
        (congrArg iso.atomEquiv
          ((source.mem_bottomPortsAt atom.1 sourcePair.second).mp
            sourcePair.second_mem).1),
      (iso.portSide_map sourcePair.second).trans
        ((source.mem_bottomPortsAt atom.1 sourcePair.second).mp
          sourcePair.second_mem).2⟩
  have hmapped_ne : iso.portEquiv sourcePair.first ≠
      iso.portEquiv sourcePair.second :=
    fun h ↦ sourcePair.first_ne_second (iso.portEquiv.injective h)
  let targetPair : target.BottomPortPair (iso.oAtomEquiv atom).1 :=
    ⟨iso.portEquiv sourcePair.first,
      iso.portEquiv sourcePair.second,
      hmapped_ne,
      by
        symm
        apply Finset.eq_of_subset_of_card_le
        · intro port hport
          simp only [Finset.mem_insert, Finset.mem_singleton] at hport
          rcases hport with rfl | rfl
          · exact hfirstBottom
          · exact hsecondBottom
        · rw [iso.atomsHaveTwoBottomPorts hbottom (iso.oAtomEquiv atom).1]
          simp [hmapped_ne]⟩
  rw [definition510OAtomBottomEdgePair_eq_pair source hbottom atom sourcePair,
    definition510OAtomBottomEdgePair_eq_pair target
      (iso.atomsHaveTwoBottomPorts hbottom) (iso.oAtomEquiv atom) targetPair]
  simp only [Sym2.map_mk]
  apply congrArg₂ Sym2.mk
  · exact (iso.portEdge_map sourcePair.first).symm
  · exact (iso.portEdge_map sourcePair.second).symm

end RawIncidenceIso

/-- The canonical terminal-edge equivalence is natural on every raw source
edge with respect to both complete deletion edge maps. -/
private theorem allODeletion_terminalEdgeEquivOfSourceIso_edgeMap
    {firstSource secondSource firstTarget secondTarget : MoleculeData}
    (sourceIso : MoleculeDataIso firstSource secondSource)
    (first : AllODeletion firstSource firstTarget)
    (second : AllODeletion secondSource secondTarget)
    (edge : firstSource.incidence.Edge) :
    AllODeletion.terminalEdgeEquivOfSourceIso sourceIso first second
        (definition57AllODeletionEdgeMap first edge) =
      definition57AllODeletionEdgeMap second
        (sourceIso.incidenceIso.edgeEquiv edge) := by
  let sourceSegment := firstSource.incidence.maximalOvSegmentOf edge
  have hfirstMem : definition57AllODeletionEdgeMap first edge ∈
      (first.cSkeletonEdgeEquiv sourceSegment).1 :=
    definition57AllODeletion_mem_cSkeletonEdgeEquiv first sourceSegment
      (firstSource.incidence.mem_maximalOvSegmentOf edge)
  have hfirstSegment :
      first.target_isCMolecule.cSkeletonEdgeEquivEdge.symm
          (definition57AllODeletionEdgeMap first edge) =
        first.cSkeletonEdgeEquiv sourceSegment := by
    rw [first.target_isCMolecule.cSkeletonEdgeEquivEdge_symm_apply]
    exact (firstTarget.incidence.eq_maximalOvSegmentOf_of_mem
      (first.cSkeletonEdgeEquiv sourceSegment) hfirstMem).symm
  let secondSourceSegment :=
    sourceIso.incidenceIso.cSkeletonEdgeEquiv sourceSegment
  let secondTargetSegment :=
    second.cSkeletonEdgeEquiv secondSourceSegment
  have hsourceMem : sourceIso.incidenceIso.edgeEquiv edge ∈
      secondSourceSegment.1 := by
    exact (sourceIso.incidenceIso.mem_cSkeletonEdgeEquiv_iff
      sourceSegment edge).mpr
      (firstSource.incidence.mem_maximalOvSegmentOf edge)
  have hsecondMem :
      definition57AllODeletionEdgeMap second
          (sourceIso.incidenceIso.edgeEquiv edge) ∈
        secondTargetSegment.1 :=
    definition57AllODeletion_mem_cSkeletonEdgeEquiv second
      secondSourceSegment hsourceMem
  change second.target_isCMolecule.cSkeletonEdgeEquivEdge
      (second.cSkeletonEdgeEquiv
        (sourceIso.incidenceIso.cSkeletonEdgeEquiv
          (first.cSkeletonEdgeEquiv.symm
            (first.target_isCMolecule.cSkeletonEdgeEquivEdge.symm
              (definition57AllODeletionEdgeMap first edge))))) = _
  rw [hfirstSegment, first.cSkeletonEdgeEquiv.symm_apply_apply]
  apply (second.target_isCMolecule.sameMaximalOvSegment_iff_eq _ _).mp
  exact secondTarget.incidence.sameMaximalOvSegment_of_mem_maximalOvSegment
    secondTargetSegment
    (second.target_isCMolecule.cSkeletonEdgeRepresentative_mem
      secondTargetSegment)
    hsecondMem

/-- A line-coherent normal-form witness therefore makes the complete
deletion edge map commute with its source and terminal isomorphisms. -/
theorem AllODeletionIsoNormalFormWitness.edgeMap_natural
    {firstSource secondSource firstTarget secondTarget : MoleculeData}
    (sourceIso : MoleculeDataIso firstSource secondSource)
    (first : AllODeletion firstSource firstTarget)
    (second : AllODeletion secondSource secondTarget)
    (normalForm : AllODeletionIsoNormalFormWitness sourceIso first second)
    (edge : firstSource.incidence.Edge) :
    normalForm.targetIso.incidenceIso.edgeEquiv
        (definition57AllODeletionEdgeMap first edge) =
      definition57AllODeletionEdgeMap second
        (sourceIso.incidenceIso.edgeEquiv edge) := by
  rw [Boltzmann.HardSphere.AllODeletionIsoNormalFormWitness.targetIso_edgeEquiv_eq_terminalEdgeEquivOfSourceIso
      sourceIso first second normalForm,
    allODeletion_terminalEdgeEquivOfSourceIso_edgeMap]

/-- The complete reverse deletion edge map of a creation chain is
definitionally its cumulative final-to-start edge map. -/
theorem LabeledOCreationChain.allODeletionEdgeMap_eq_edgeToStart
    {start target : LabeledMolecule}
    (chain : LabeledOCreationChain start target)
    (start_isCMolecule : start.data.IsCMolecule) :
    definition57AllODeletionEdgeMap
        (chain.toAllODeletion start_isCMolecule) =
      chain.edgeToStart := by
  funext edge
  induction chain with
  | nil => rfl
  | snoc prior created ih =>
      change definition57AllODeletionEdgeMap
          (prior.toAllODeletion start_isCMolecule)
          (created.creation.edgeMap edge) =
        prior.edgeToStart (created.creation.edgeMap edge)
      exact ih (created.creation.edgeMap edge)

private theorem Definition510CreationTrace.allODeletionEdgeMap_eq_edgeToBase
    {N ell : ℕ} {base : Definition55FullOneLayerCMolecule N ell}
    {G : Finset (Definition510PossibleOverlap base)}
    {schedule : Definition510OverlapSchedule base G}
    {target : LabeledMolecule}
    (trace : Definition510CreationTrace base G schedule target) :
    definition57AllODeletionEdgeMap trace.allODeletion = trace.edgeToBase :=
  trace.chain.allODeletionEdgeMap_eq_edgeToStart
    base.1.isCMolecule

/-- The terminal physical base isomorphism selected by the proved global
all-O-deletion normal form. -/
private def definition510Equation525NormalFormBaseIso
    {N₁ ell₁ N₂ ell₂ : ℕ}
    {firstBase : Definition55FullOneLayerCMolecule N₁ ell₁}
    {secondBase : Definition55FullOneLayerCMolecule N₂ ell₂}
    {G₁ : Finset (Definition510PossibleOverlap firstBase)}
    {G₂ : Finset (Definition510PossibleOverlap secondBase)}
    {schedule₁ : Definition510OverlapSchedule firstBase G₁}
    {schedule₂ : Definition510OverlapSchedule secondBase G₂}
    {firstTarget secondTarget : LabeledMolecule}
    (firstTrace : Definition510CreationTrace firstBase G₁ schedule₁
      firstTarget)
    (secondTrace : Definition510CreationTrace secondBase G₂ schedule₂
      secondTarget)
    (targetIso : PhysicalLabeledMoleculeIso firstTarget secondTarget)
    (normalForm : AllODeletionIsoNormalFormWitness targetIso.dataIso
      firstTrace.allODeletion secondTrace.allODeletion) :
    PhysicalLabeledMoleculeIso
      (definition510BaseLabeledMolecule firstBase)
      (definition510BaseLabeledMolecule secondBase) :=
  normalForm.terminalPhysicalIso
    (fun line ↦ firstTrace.label_allODeletion_lineEquiv line)
    (fun line ↦ secondTrace.label_allODeletion_lineEquiv line)

/-- The normal-form base isomorphism commutes with both traces' cumulative
edge ancestry maps. -/
private theorem definition510Equation525NormalFormBaseIso_edgeToBase_map
    {N₁ ell₁ N₂ ell₂ : ℕ}
    {firstBase : Definition55FullOneLayerCMolecule N₁ ell₁}
    {secondBase : Definition55FullOneLayerCMolecule N₂ ell₂}
    {G₁ : Finset (Definition510PossibleOverlap firstBase)}
    {G₂ : Finset (Definition510PossibleOverlap secondBase)}
    {schedule₁ : Definition510OverlapSchedule firstBase G₁}
    {schedule₂ : Definition510OverlapSchedule secondBase G₂}
    {firstTarget secondTarget : LabeledMolecule}
    (firstTrace : Definition510CreationTrace firstBase G₁ schedule₁
      firstTarget)
    (secondTrace : Definition510CreationTrace secondBase G₂ schedule₂
      secondTarget)
    (targetIso : PhysicalLabeledMoleculeIso firstTarget secondTarget)
    (normalForm : AllODeletionIsoNormalFormWitness targetIso.dataIso
      firstTrace.allODeletion secondTrace.allODeletion)
    (edge : firstTarget.data.incidence.Edge) :
    (definition510Equation525NormalFormBaseIso firstTrace secondTrace
        targetIso normalForm).dataIso.incidenceIso.edgeEquiv
          (firstTrace.edgeToBase edge) =
      secondTrace.edgeToBase
        (targetIso.dataIso.incidenceIso.edgeEquiv edge) := by
  change normalForm.targetIso.incidenceIso.edgeEquiv
      (firstTrace.edgeToBase edge) =
    secondTrace.edgeToBase
      (targetIso.dataIso.incidenceIso.edgeEquiv edge)
  rw [← firstTrace.allODeletionEdgeMap_eq_edgeToBase,
    ← secondTrace.allODeletionEdgeMap_eq_edgeToBase]
  exact Boltzmann.HardSphere.AllODeletionIsoNormalFormWitness.edgeMap_natural
    targetIso.dataIso firstTrace.allODeletion secondTrace.allODeletion
      normalForm edge

/-- The normal-form base isomorphism transports the exact unordered base
edge pair reconstructed from every final O-atom. -/
private theorem definition510Equation525NormalFormBaseIso_canonicalOAtomEdgePair
    {N₁ ell₁ N₂ ell₂ : ℕ}
    {firstBase : Definition55FullOneLayerCMolecule N₁ ell₁}
    {secondBase : Definition55FullOneLayerCMolecule N₂ ell₂}
    {G₁ : Finset (Definition510PossibleOverlap firstBase)}
    {G₂ : Finset (Definition510PossibleOverlap secondBase)}
    {schedule₁ : Definition510OverlapSchedule firstBase G₁}
    {schedule₂ : Definition510OverlapSchedule secondBase G₂}
    {firstTarget secondTarget : LabeledMolecule}
    (firstTrace : Definition510CreationTrace firstBase G₁ schedule₁
      firstTarget)
    (secondTrace : Definition510CreationTrace secondBase G₂ schedule₂
      secondTarget)
    (targetIso : PhysicalLabeledMoleculeIso firstTarget secondTarget)
    (normalForm : AllODeletionIsoNormalFormWitness targetIso.dataIso
      firstTrace.allODeletion secondTrace.allODeletion)
    (atom : firstTarget.data.incidence.OAtom) :
    Sym2.map
        (definition510Equation525NormalFormBaseIso firstTrace secondTrace
          targetIso normalForm).dataIso.incidenceIso.edgeEquiv
        (Sym2.mk
          (firstTrace.canonicalTargetOAtomEquivSet atom).1.firstEdge
          (firstTrace.canonicalTargetOAtomEquivSet atom).1.secondEdge) =
      Sym2.mk
        (secondTrace.canonicalTargetOAtomEquivSet
          (targetIso.dataIso.incidenceIso.oAtomEquiv atom)).1.firstEdge
        (secondTrace.canonicalTargetOAtomEquivSet
          (targetIso.dataIso.incidenceIso.oAtomEquiv atom)).1.secondEdge := by
  change Sym2.map normalForm.targetIso.incidenceIso.edgeEquiv
      (Sym2.mk
        (firstTrace.canonicalTargetOAtomEquivSet atom).1.firstEdge
        (firstTrace.canonicalTargetOAtomEquivSet atom).1.secondEdge) =
    Sym2.mk
      (secondTrace.canonicalTargetOAtomEquivSet
        (targetIso.dataIso.incidenceIso.oAtomEquiv atom)).1.firstEdge
      (secondTrace.canonicalTargetOAtomEquivSet
        (targetIso.dataIso.incidenceIso.oAtomEquiv atom)).1.secondEdge
  let firstPair := definition510OAtomBottomEdgePair
    firstTarget.data.incidence
    firstTarget.wellFormed.atomsHaveTwoBottomPorts atom
  let secondAtom := targetIso.dataIso.incidenceIso.oAtomEquiv atom
  let secondPair := definition510OAtomBottomEdgePair
    secondTarget.data.incidence
    secondTarget.wellFormed.atomsHaveTwoBottomPorts secondAtom
  let baseIso := definition510Equation525NormalFormBaseIso
    firstTrace secondTrace targetIso normalForm
  have hfirst :=
    firstTrace.canonicalTargetOAtomEquivSet_bottomEdgePair_map atom
  have hsecond :=
    secondTrace.canonicalTargetOAtomEquivSet_bottomEdgePair_map secondAtom
  have hedge : ∀ edge,
      baseIso.dataIso.incidenceIso.edgeEquiv
          (firstTrace.edgeToBase edge) =
        secondTrace.edgeToBase
          (targetIso.dataIso.incidenceIso.edgeEquiv edge) :=
    definition510Equation525NormalFormBaseIso_edgeToBase_map
      firstTrace secondTrace targetIso normalForm
  have hpair : Sym2.map targetIso.dataIso.incidenceIso.edgeEquiv
      firstPair = secondPair := by
    simpa [firstPair, secondAtom, secondPair] using
      RawIncidenceIso.oAtomBottomEdgePair_map
        targetIso.dataIso.incidenceIso
        firstTarget.wellFormed.atomsHaveTwoBottomPorts atom
  rw [← hfirst, ← hsecond]
  calc
    Sym2.map baseIso.dataIso.incidenceIso.edgeEquiv
        (Sym2.map firstTrace.edgeToBase firstPair) =
      Sym2.map
        (fun edge ↦ baseIso.dataIso.incidenceIso.edgeEquiv
          (firstTrace.edgeToBase edge)) firstPair := by
        rw [Sym2.map_map]
        rfl
    _ = Sym2.map
        (fun edge ↦ secondTrace.edgeToBase
          (targetIso.dataIso.incidenceIso.edgeEquiv edge)) firstPair := by
        apply Sym2.map_congr
        intro edge _
        exact hedge edge
    _ = Sym2.map secondTrace.edgeToBase
        (Sym2.map targetIso.dataIso.incidenceIso.edgeEquiv firstPair) := by
      rw [Sym2.map_map]
      rfl
    _ = Sym2.map secondTrace.edgeToBase secondPair := by rw [hpair]

/-- The unordered edge-pair square determines the actual oriented possible
overlap, because physical-label orientation makes the unordered edge-pair
encoding injective. -/
private theorem definition510Equation525NormalFormBaseIso_canonicalOAtomOverlap
    {N ell : ℕ}
    {firstBase : Definition55FullOneLayerCMolecule N ell}
    {secondBase : Definition55FullOneLayerCMolecule N ell}
    {G₁ : Finset (Definition510PossibleOverlap firstBase)}
    {G₂ : Finset (Definition510PossibleOverlap secondBase)}
    {schedule₁ : Definition510OverlapSchedule firstBase G₁}
    {schedule₂ : Definition510OverlapSchedule secondBase G₂}
    {firstTarget secondTarget : LabeledMolecule}
    (firstTrace : Definition510CreationTrace firstBase G₁ schedule₁
      firstTarget)
    (secondTrace : Definition510CreationTrace secondBase G₂ schedule₂
      secondTarget)
    (targetIso : PhysicalLabeledMoleculeIso firstTarget secondTarget)
    (normalForm : AllODeletionIsoNormalFormWitness targetIso.dataIso
      firstTrace.allODeletion secondTrace.allODeletion)
    (atom : firstTarget.data.incidence.OAtom) :
    definition510PossibleOverlapEquivOfPhysicalBaseIso
        (definition510Equation525NormalFormBaseIso firstTrace secondTrace
          targetIso normalForm)
        (firstTrace.canonicalTargetOAtomEquivSet atom).1 =
      (secondTrace.canonicalTargetOAtomEquivSet
        (targetIso.dataIso.incidenceIso.oAtomEquiv atom)).1 := by
  apply definition510PossibleOverlap_edgePair_injective secondBase
  have hpair :=
    definition510Equation525NormalFormBaseIso_canonicalOAtomEdgePair
      firstTrace secondTrace targetIso normalForm atom
  change Sym2.map normalForm.targetIso.incidenceIso.edgeEquiv
      (Sym2.mk
        (firstTrace.canonicalTargetOAtomEquivSet atom).1.firstEdge
        (firstTrace.canonicalTargetOAtomEquivSet atom).1.secondEdge) =
    Sym2.mk
      (secondTrace.canonicalTargetOAtomEquivSet
        (targetIso.dataIso.incidenceIso.oAtomEquiv atom)).1.firstEdge
      (secondTrace.canonicalTargetOAtomEquivSet
        (targetIso.dataIso.incidenceIso.oAtomEquiv atom)).1.secondEdge at hpair
  change Sym2.mk
      (normalForm.targetIso.incidenceIso.edgeEquiv
        (firstTrace.canonicalTargetOAtomEquivSet atom).1.firstEdge)
      (normalForm.targetIso.incidenceIso.edgeEquiv
        (firstTrace.canonicalTargetOAtomEquivSet atom).1.secondEdge) =
    Sym2.mk
      (secondTrace.canonicalTargetOAtomEquivSet
        (targetIso.dataIso.incidenceIso.oAtomEquiv atom)).1.firstEdge
      (secondTrace.canonicalTargetOAtomEquivSet
        (targetIso.dataIso.incidenceIso.oAtomEquiv atom)).1.secondEdge
  simpa only [Sym2.map_mk] using hpair

/-- For any two concrete traces, the proved all-O normal form supplies the
exact final-O-atom selected-overlap square. -/
private theorem definition510Equation525NormalFormBaseIso_selectedOverlapCompatible
    {N ell s : ℕ} {parameters : Definition57Parameters}
    {s_le_N : s ≤ N}
    {first second : Definition510Equation525PhysicalSourceRepresentative
      N ell s parameters s_le_N}
    (targetIso : PhysicalLabeledMoleculeIso first.2.2.1 second.2.2.1)
    (firstWitness : Definition510Equation525PhysicalCreationWitness
      first.1 s_le_N first.2.1 first.2.2.1)
    (secondWitness : Definition510Equation525PhysicalCreationWitness
      second.1 s_le_N second.2.1 second.2.2.1)
    (normalForm : AllODeletionIsoNormalFormWitness targetIso.dataIso
      firstWitness.2.allODeletion secondWitness.2.allODeletion) :
    Definition510Equation525PhysicalSelectedOverlapBaseCompatible
      (definition510Equation525NormalFormBaseIso firstWitness.2
        secondWitness.2 targetIso normalForm)
      targetIso firstWitness secondWitness := by
  apply
    (definition510Equation525PhysicalSelectedOverlapBaseCompatible_iff_finalOAtomOverlapNaturality).2
  intro atom
  exact definition510Equation525NormalFormBaseIso_canonicalOAtomOverlap
    firstWitness.2 secondWitness.2 targetIso normalForm atom

/-! ## Unconditional closure of the extensional equation-(5.25) boundary -/

/-- Proved global all-O-deletion confluence, together with exact final
O-atom lower-branch ancestry, reconstructs a physical base isomorphism that
carries the first selected Penrose forest to the second. -/
theorem definition510Equation525PhysicalExtensionalReconstructionCriterion_proved
    {N ell s : ℕ} {parameters : Definition57Parameters}
    {s_le_N : s ≤ N} :
    Definition510Equation525PhysicalExtensionalReconstructionCriterion
      N ell s parameters s_le_N := by
  intro first second targetsEquivalent
  rcases targetsEquivalent with ⟨targetIso⟩
  rcases first.2.2.2 with ⟨firstSchedule, ⟨firstTrace⟩⟩
  rcases second.2.2.2 with ⟨secondSchedule, ⟨secondTrace⟩⟩
  let firstWitness : Definition510Equation525PhysicalCreationWitness
      first.1 s_le_N first.2.1 first.2.2.1 :=
    ⟨firstSchedule, firstTrace⟩
  let secondWitness : Definition510Equation525PhysicalCreationWitness
      second.1 s_le_N second.2.1 second.2.2.1 :=
    ⟨secondSchedule, secondTrace⟩
  rcases allODeletionIsoNormalFormCriterion_proved targetIso.dataIso
      firstTrace.allODeletion secondTrace.allODeletion with
    ⟨normalForm⟩
  let baseIso := definition510Equation525NormalFormBaseIso
    firstTrace secondTrace targetIso normalForm
  refine ⟨baseIso, ?_⟩
  apply
    definition510Equation525Physical_canonicalForestCompatible_of_selectedOverlapBaseCompatible
  exact
    definition510Equation525NormalFormBaseIso_selectedOverlapCompatible
      targetIso firstWitness secondWitness normalForm

/-- The exact residual selected-forest coherence criterion is therefore
inhabited.  Its explicit base-equivalence premise is redundant: the proved
reconstruction theorem selects the required base isomorphism directly from
the target isomorphism and the two certified traces. -/
theorem definition510Equation525PhysicalExtensionalForestCoherenceCriterion_proved
    {N ell s : ℕ} {parameters : Definition57Parameters}
    {s_le_N : s ≤ N} :
    Definition510Equation525PhysicalExtensionalForestCoherenceCriterion
      N ell s parameters s_le_N := by
  intro first second targetsEquivalent _basesEquivalent
  exact
    definition510Equation525PhysicalExtensionalReconstructionCriterion_proved
      first second targetsEquivalent

/-- Equivalently, the extensional source-to-created forgetful map in the
last line of equation (5.25) is injective. -/
theorem definition510Equation525PhysicalForgetExtensionalSourceClass_injective
    {N ell s : ℕ} {parameters : Definition57Parameters}
    {s_le_N : s ≤ N} :
    Function.Injective
      (definition510Equation525PhysicalForgetExtensionalSourceClass
        (N := N) (ell := ell) (s := s)
        (parameters := parameters) (s_le_N := s_le_N)) :=
  (definition510Equation525PhysicalExtensionalReconstructionCriterion_iff_injective).mp
    definition510Equation525PhysicalExtensionalReconstructionCriterion_proved

/-- Consequently the paper-facing equation-(5.25) source quotient and the
physical created-target quotient are unconditionally equivalent. -/
theorem definition510Equation525PhysicalExtensionalBijectionBoundary_proved
    {N ell s : ℕ} {parameters : Definition57Parameters}
    {s_le_N : s ≤ N} :
    Definition510Equation525PhysicalExtensionalBijectionBoundary
      N ell s parameters s_le_N :=
  .ofReconstruction
    definition510Equation525PhysicalExtensionalReconstructionCriterion_proved

end

end Boltzmann.HardSphere
