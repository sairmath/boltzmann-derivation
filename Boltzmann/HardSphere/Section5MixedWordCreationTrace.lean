module

public import Boltzmann.HardSphere.Section5MixedWordOriginalPairs
public import Boltzmann.HardSphere.Section5CreationChainEdgePairReadback
public import Boltzmann.HardSphere.Section5CreationChainBaseTransport

/-!
# Original creation trace of the actual mixed chronological word

The actual reverse surgery chain has exactly the selected original pairs,
without repetition. Transport its proved terminal physical isomorphism to
the original base and apply the existing original trace constructor. The
result retains the same mixed target up to physical isomorphism.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.HardSphere.Section5ChronologicalMixedWord
open Classical Boltzmann.Molecule
open scoped NNReal
noncomputable section

variable {d N ell : ℕ} (base : Definition55FullOneLayerCMolecule N ell)
  (G : Finset (Definition510PossibleOverlap base))
  {epsilon : ℝ} {tau : ℝ≥0} {gamma : RawTrajectory d base.1.data.incidence.lineCount}
  (reduction : AssociatedTopologicalReduction base.1.data epsilon gamma tau)
  (schedule : base.1.data.incidence.Definition73AtomLinearization)
  (times : (Fin base.1.data.incidence.atomCount ⊕ G) → ℝ≥0)
  (injective : Function.Injective times)
local notation "Word" => originalEventWord base G times injective schedule
local notation "Kinds" => originalWordKinds base G times injective schedule
local notation "Deleted" => deletion Word Kinds ell
local notation "State" => originalWordAssociatedState base G reduction schedule times injective

/-- The actual mixed word has an ORIGINAL creation trace from its original
base, on exactly the selected overlap set. No trace, pair ancestry or
creation-existence hypothesis is supplied. -/
theorem exists_originalWord_creationTrace
    (iso : MoleculeDataIso (Deleted).target base.1.data)
    (physical : ∀ line, Identity.equivFin (iso.incidenceIso.lineEquiv line) =
      originalWordTerminalParticles base G schedule times injective line)
    (clocks : ∀ atom, reduction.absoluteClockAtomTimes (iso.incidenceIso.atomEquiv atom) =
      ((Deleted).deletion.definition73RealAssociatedStateTransport State).2 atom)
    (originalCells : ∀ overlap : G,
      times (Sum.inr overlap) ∈ definition73EdgeTimeCell
        (fun atom => (reduction.events.eventTime atom : ℝ)) overlap.1.firstEdge ∧
      times (Sum.inr overlap) ∈ definition73EdgeTimeCell
        (fun atom => (reduction.events.eventTime atom : ℝ)) overlap.1.secondEdge) :
    ∃ (target : LabeledMolecule)
      (targetIso : PhysicalLabeledMoleculeIso (molecule Word Kinds ell (originalPhysicalLabels base)) target)
      (originalSchedule : Definition510OverlapSchedule base G)
      (trace : Definition510CreationTrace base G originalSchedule target),
      ∀ overlap : G, trace.canonicalTargetOAtomEquivSet
        (targetIso.dataIso.incidenceIso.oAtomEquiv
          (originalWordOverlapAtom base G schedule times injective overlap)) = overlap := by
  let terminalLabels := (terminal Word Kinds ell (originalPhysicalLabels base)).labels
  let chain := Boltzmann.HardSphere.AllODeletion.reverseLabeledCreationChain (Deleted).deletion terminalLabels
  let read := Sym2.map iso.incidenceIso.edgeEquiv
  have edges : chain.edgeToStart = definition57AllODeletionEdgeMap (Deleted).deletion := by
    have result := chain.allODeletionEdgeMap_eq_edgeToStart (Deleted).deletion.target_isCMolecule
    rw [Boltzmann.HardSphere.AllODeletion.reverseLabeledCreationChain_toAllODeletion] at result
    exact result.symm
  have finalRead (overlap : G) :
      read (chain.finalOAtomPair (originalWordOverlapAtom base G schedule times injective overlap)) =
        Sym2.mk overlap.1.firstEdge overlap.1.secondEdge := by
    change Sym2.map iso.incidenceIso.edgeEquiv (Sym2.map chain.edgeToStart _) = _
    rw [edges, Sym2.map_map]
    exact originalWordOverlapAtom_pair_read base G schedule times injective reduction iso physical clocks
      overlap (originalCells overlap)
  have distinct : Function.Injective (read ∘ chain.finalOAtomPair) := by
    intro first second same
    obtain ⟨firstOverlap, rfl⟩ := (originalWordOverlapAtom_bijective base G schedule times injective).2 first
    obtain ⟨secondOverlap, rfl⟩ := (originalWordOverlapAtom_bijective base G schedule times injective).2 second
    change read (chain.finalOAtomPair _) = read (chain.finalOAtomPair _) at same
    rw [finalRead, finalRead] at same
    have equal : firstOverlap = secondOverlap :=
      Subtype.ext (definition510PossibleOverlap_edgePair_injective base same)
    exact congrArg (originalWordOverlapAtom base G schedule times injective) equal
  have nodup := chain.mapped_originalEdgePairs_nodup (Deleted).deletion.target_isCMolecule read distinct
  have exactPairs (pair : Sym2 base.1.data.incidence.Edge) :
      pair ∈ chain.originalEdgePairs.map read ↔
        ∃ overlap ∈ G, Sym2.mk overlap.firstEdge overlap.secondEdge = pair := by
    constructor
    · intro member
      obtain ⟨oldPair, oldMember, readEq⟩ := List.mem_map.mp member
      obtain ⟨atom, atomEq⟩ := (chain.mem_originalEdgePairs_iff_finalOAtom
        (Deleted).deletion.target_isCMolecule oldPair).mp oldMember
      obtain ⟨overlap, rfl⟩ := (originalWordOverlapAtom_bijective base G schedule times injective).2 atom
      exact ⟨overlap.1, overlap.2, (finalRead overlap).symm.trans ((congrArg read atomEq).trans readEq)⟩
    · rintro ⟨overlap, member, equal⟩
      let atom := originalWordOverlapAtom base G schedule times injective ⟨overlap, member⟩
      apply List.mem_map.mpr
      refine ⟨chain.finalOAtomPair atom,
        (chain.mem_originalEdgePairs_iff_finalOAtom (Deleted).deletion.target_isCMolecule _).mpr ⟨atom, rfl⟩, ?_⟩
      exact (finalRead ⟨overlap, member⟩).trans equal
  let baseIso := terminalPhysicalIsoOfDataIso base Word Kinds iso physical
  obtain ⟨target, targetIso, transported, edgeSquare, pairSquare⟩ := chain.exists_transportBaseIso baseIso
  have newNodup : transported.originalEdgePairs.Nodup := by
    rw [pairSquare]
    exact nodup
  have newExact (pair : Sym2 base.1.data.incidence.Edge) :
      pair ∈ transported.originalEdgePairs ↔
        ∃ overlap ∈ G, Sym2.mk overlap.firstEdge overlap.secondEdge = pair := by
    rw [pairSquare]
    exact exactPairs pair
  obtain ⟨originalSchedule, trace, sameMap⟩ :=
    exists_originalCreationTrace_of_edgePairs base G transported newNodup newExact
  let originalIso : PhysicalLabeledMoleculeIso
      (molecule Word Kinds ell (originalPhysicalLabels base))
      (Boltzmann.HardSphere.AllODeletion.pullbackLabeledSource (Deleted).deletion terminalLabels) := {
    dataIso := MoleculeDataIso.refl _
    label_map := fun line => by
      change (molecule Word Kinds ell (originalPhysicalLabels base)).labels
        ((Deleted).deletion.lineEquiv.symm ((Deleted).deletion.lineEquiv line)) = _
      rw [Equiv.symm_apply_apply] }
  let finalIso := originalIso.trans targetIso
  refine ⟨target, finalIso, originalSchedule, trace, ?_⟩
  intro overlap
  apply Subtype.ext
  apply definition510PossibleOverlap_edgePair_injective base
  dsimp only
  erw [← trace.canonicalTargetOAtomEquivSet_bottomEdgePair_map]
  have natural := Boltzmann.HardSphere.RawIncidenceIso.oAtomBottomEdgePair_map
    finalIso.dataIso.incidenceIso (wellFormed Word Kinds ell).atomsHaveTwoBottomPorts
    (originalWordOverlapAtom base G schedule times injective overlap)
  erw [← natural, Sym2.map_map]
  have maps : trace.edgeToBase ∘ finalIso.dataIso.incidenceIso.edgeEquiv =
      iso.incidenceIso.edgeEquiv ∘ definition57AllODeletionEdgeMap (Deleted).deletion := by
    funext edge
    change trace.chain.edgeToStart (targetIso.dataIso.incidenceIso.edgeEquiv edge) = _
    rw [sameMap, edgeSquare, edges]
    rfl
  rw [maps]
  exact originalWordOverlapAtom_pair_read base G schedule times injective reduction iso physical clocks
    overlap (originalCells overlap)

end
end Boltzmann.HardSphere.Section5ChronologicalMixedWord
