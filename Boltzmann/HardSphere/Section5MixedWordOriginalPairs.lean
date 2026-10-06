module

public import Boltzmann.HardSphere.Section5MixedWordDeletedEdgeCells
public import Boltzmann.HardSphere.Section5OriginalContactEdgeCells
public import Boltzmann.HardSphere.ExactPenrosePhysicalEquation525ProvedExtensionalBijection

/-!
# Mixed-word O atoms recover the original selected edge pairs

Every selected overlap gives its literal chronological O atom. The same
actual deletion and terminal isomorphism recover both of its original
incoming edges, using their actual contact time cells and particle names.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.HardSphere.Section5ChronologicalMixedWord
open Classical Boltzmann.Molecule
open scoped NNReal
noncomputable section

variable {N ell : ℕ} (base : Definition55FullOneLayerCMolecule N ell)
  (G : Finset (Definition510PossibleOverlap base))
  (schedule : base.1.data.incidence.Definition73AtomLinearization)
  (times : (Fin base.1.data.incidence.atomCount ⊕ G) → ℝ≥0)
  (injective : Function.Injective times)
local notation "Word" => originalEventWord base G times injective schedule
local notation "Events" => originalWordEventEquiv base G times injective schedule
local notation "Kinds" => originalWordKinds base G times injective schedule
local notation "Deleted" => deletion Word Kinds ell

/-- The literal chronological O atom belonging to one selected original overlap. -/
def originalWordOverlapAtom (overlap : G) : (raw Word Kinds).OAtom :=
  ⟨physicalCollisionWordAtomEquivIdentity Word ((Events).symm (Sum.inr overlap)), by
    change Sum.elim (fun _ => AtomKind.C) (fun _ => AtomKind.O)
      (Events ((physicalCollisionWordAtomEquivIdentity Word).symm
        (physicalCollisionWordAtomEquivIdentity Word ((Events).symm (Sum.inr overlap))))) = .O
    simp only [Equiv.symm_apply_apply, Equiv.apply_symm_apply, Sum.elim_inr]⟩

/-- The constructed O atoms are exactly the selected original overlaps. -/
theorem originalWordOverlapAtom_bijective :
    Function.Bijective (originalWordOverlapAtom base G schedule times injective) := by
  constructor
  · intro first second same
    have value := congrArg Subtype.val same
    have position := (physicalCollisionWordAtomEquivIdentity Word).injective value
    have decoded := congrArg Events position
    simpa only [Equiv.apply_symm_apply, Sum.inr.injEq] using decoded
  · intro atom
    let position := (physicalCollisionWordAtomEquivIdentity Word).symm atom.1
    have kind := atom.2
    change Sum.elim (fun _ => AtomKind.C) (fun _ => AtomKind.O) (Events position) = .O at kind
    cases decoded : Events position with
    | inl original => simp only [decoded, Sum.elim_inl] at kind; cases kind
    | inr overlap =>
        refine ⟨overlap, Subtype.ext ?_⟩
        change physicalCollisionWordAtomEquivIdentity Word ((Events).symm (Sum.inr overlap)) = atom.1
        rw [← decoded, Equiv.symm_apply_apply]
        exact (physicalCollisionWordAtomEquivIdentity Word).apply_symm_apply atom.1

variable {d : ℕ} {epsilon : ℝ} {tau : ℝ≥0}
  {gamma : RawTrajectory d base.1.data.incidence.lineCount}
  (reduction : AssociatedTopologicalReduction base.1.data epsilon gamma tau)
local notation "State" => originalWordAssociatedState base G reduction schedule times injective

/-- Both original incoming edges of each selected O event are recovered
through the actual deletion; unordered-pair orientation is unchanged. -/
theorem originalWordOverlapAtom_pair_read
    (iso : MoleculeDataIso (Deleted).target base.1.data)
    (physical : ∀ line, Identity.equivFin (iso.incidenceIso.lineEquiv line) =
      originalWordTerminalParticles base G schedule times injective line)
    (clocks : ∀ atom, reduction.absoluteClockAtomTimes (iso.incidenceIso.atomEquiv atom) =
      ((Deleted).deletion.definition73RealAssociatedStateTransport State).2 atom)
    (overlap : G)
    (originalCells :
      times (Sum.inr overlap) ∈ definition73EdgeTimeCell
        (fun atom => (reduction.events.eventTime atom : ℝ)) overlap.1.firstEdge ∧
      times (Sum.inr overlap) ∈ definition73EdgeTimeCell
        (fun atom => (reduction.events.eventTime atom : ℝ)) overlap.1.secondEdge) :
    Sym2.map (iso.incidenceIso.edgeEquiv ∘ definition57AllODeletionEdgeMap (Deleted).deletion)
      (definition510OAtomBottomEdgePair (raw Word Kinds)
        (wellFormed Word Kinds ell).atomsHaveTwoBottomPorts
        (originalWordOverlapAtom base G schedule times injective overlap)) =
      Sym2.mk overlap.1.firstEdge overlap.1.secondEdge := by
  let event := (Events).symm (Sum.inr overlap)
  let atom := physicalCollisionWordAtomEquivIdentity Word event
  let incoming (slot : Bool) := (raw Word Kinds).portEdge
    (physicalCollisionWordPortEquivIdentity Word (event, slot, .bottom))
  let original (slot : Bool) := if slot then overlap.1.secondEdge else overlap.1.firstEdge
  have edgeRead (slot : Bool) :
      iso.incidenceIso.edgeEquiv (definition57AllODeletionEdgeMap (Deleted).deletion (incoming slot)) =
        original slot := by
    apply originalWord_deletedEdge_eq base G reduction schedule times injective iso physical clocks
      (incoming slot) (original slot) (times (Sum.inr overlap))
    · change (physicalCollisionWordLineEquivIdentity Word).symm
        ((physicalCollisionWordRawIncidence Word).lineOfEdge
          ((physicalCollisionWordRawIncidence Word).portEdge
            (physicalCollisionWordPortEquivIdentity Word (event, slot, .bottom)))) = _
      rw [physicalCollisionWordRawIncidence_port_owner, Equiv.symm_apply_apply]
      cases slot <;>
        simp only [physicalCollisionWordParticipant, originalEventWord_get, event,
          Equiv.apply_symm_apply, originalEventPair, original, Bool.false_eq_true, ite_false, ite_true]
    · apply incomingEdge_mem_timeCell (wellFormed Word Kinds ell).linePathWellFormed
        (fun current => (times (Events ((physicalCollisionWordAtomEquivIdentity Word).symm current)) : ℝ))
        (fun parent child related => NNReal.coe_lt_coe.mpr
          (originalWordEventEquiv_time_strictMono base G times injective schedule
            (physicalCollisionWordRawIncidence_eventIndex_lt_of_parent Word parent child related)))
        (atom := atom)
      · apply (raw Word Kinds).edgeAtAtomOnSide_iff atom .bottom (incoming slot) |>.mpr
        refine ⟨physicalCollisionWordPortEquivIdentity Word (event, slot, .bottom), ?_, ?_, rfl⟩
        · exact physicalCollisionWordRawIncidence_portAtom_naming Word (event, slot, .bottom)
        · exact physicalCollisionWordRawIncidence_portSide_naming Word (event, slot, .bottom)
      · simp only [atom, event, Equiv.symm_apply_apply, Equiv.apply_symm_apply]
    · cases slot
      · exact originalCells.1
      · exact originalCells.2
  let presented := presentation Word Kinds event
  let pair : (raw Word Kinds).BottomPortPair atom :=
    ⟨presented.bottomFirst, presented.bottomSecond, presented.bottomFirst_ne_second,
      presented.bottomPortsAt_eq_pair⟩
  rw [definition510OAtomBottomEdgePair_eq_pair (raw Word Kinds)
    (wellFormed Word Kinds ell).atomsHaveTwoBottomPorts
    (originalWordOverlapAtom base G schedule times injective overlap) pair]
  change Sym2.mk
    (iso.incidenceIso.edgeEquiv (definition57AllODeletionEdgeMap (Deleted).deletion (incoming false)))
    (iso.incidenceIso.edgeEquiv (definition57AllODeletionEdgeMap (Deleted).deletion (incoming true))) = _
  rw [edgeRead false, edgeRead true]
  rfl

end
end Boltzmann.HardSphere.Section5ChronologicalMixedWord
