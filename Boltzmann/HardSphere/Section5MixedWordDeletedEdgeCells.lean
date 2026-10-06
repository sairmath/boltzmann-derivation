module

public import Boltzmann.HardSphere.Section5MixedWordTerminalComparison
public import Boltzmann.Molecule.Definition73ODeletionTimeCells
public import Boltzmann.HardSphere.ExactPenroseEquation510ClusterEdgeOnLine

/-!
# Exact original edge recovery after deleting the mixed word

The existing one-step inclusion of edge time cells is iterated along the
actual deletion. Its same particle and clock readers then identify an
original base edge by the established uniqueness of a cell on each line.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.HardSphere.Section5ChronologicalMixedWord
open Classical Boltzmann.Molecule
open scoped NNReal
noncomputable section

/-- Incoming edges contain their actual event, with the established
incoming endpoint convention and strict parent order. -/
theorem incomingEdge_mem_timeCell {M : RawIncidence}
    (path : M.LinePathWellFormed) (times : Definition73RealAtomTimes M)
    (ordered : ∀ parent child, M.Parent parent child → times child < times parent)
    {atom : M.Atom} {edge : M.Edge} (incoming : M.EdgeAtAtomOnSide atom .bottom edge)
    (query : ℝ≥0) (clock : times atom = (query : ℝ)) :
    query ∈ definition73EdgeTimeCell times edge := by
  constructor
  · intro child incident
    rw [← clock]
    exact ordered atom child ⟨edge,
      path.edgeForm_eq_bond_of_bottom_top_incidence incoming incident, incoming, incident⟩
  · intro other incident
    rw [path.eq_atom_of_edgeAtAtomOnSide incident incoming, clock]

/-- The old one-step edge-cell inclusion along the SAME complete deletion. -/
theorem allODeletion_edgeTimeCell_subset {source target : MoleculeData} {d : ℕ}
    (deleted : AllODeletion source target)
    (state : Definition73AllEdgeRealAssociatedVariables d source.incidence)
    (ordered : ∀ parent child, source.incidence.Parent parent child → state.2 child < state.2 parent)
    (edge : source.incidence.Edge) :
    definition73EdgeTimeCell state.2 edge ⊆
      definition73EdgeTimeCell (deleted.definition73RealAssociatedStateTransport state).2
        (definition57AllODeletionEdgeMap deleted edge) := by
  induction deleted with
  | done _ _ _ => exact Set.Subset.refl _
  | step first rest ih =>
      exact Set.Subset.trans (first.definition73EdgeTimeCell_subset_edgeMap state.2 ordered edge)
        (ih (first.definition73RealAssociatedStateTransport state)
          (first.strictParentOrder_atomEquiv_symm state.2 ordered) (first.edgeMap edge))

private theorem iso_edgeTimeCell {source target : RawIncidence}
    (iso : RawIncidenceIso source target) (times : Definition73RealAtomTimes target)
    (edge : source.Edge) (query : ℝ≥0)
    (cell : query ∈ definition73EdgeTimeCell (fun atom => times (iso.atomEquiv atom)) edge) :
    query ∈ definition73EdgeTimeCell times (iso.edgeEquiv edge) := by
  constructor
  · intro atom incident
    obtain ⟨original, rfl⟩ := iso.atomEquiv.surjective atom
    exact cell.1 original ((iso.edgeAtAtomOnSide_iff original .top edge).mp incident)
  · intro atom incident
    obtain ⟨original, rfl⟩ := iso.atomEquiv.surjective atom
    exact cell.2 original ((iso.edgeAtAtomOnSide_iff original .bottom edge).mp incident)

variable {d N ell : ℕ} (base : Definition55FullOneLayerCMolecule N ell)
  (G : Finset (Definition510PossibleOverlap base))
  {epsilon : ℝ} {tau : ℝ≥0} {gamma : RawTrajectory d base.1.data.incidence.lineCount}
  (reduction : AssociatedTopologicalReduction base.1.data epsilon gamma tau)
  (schedule : base.1.data.incidence.Definition73AtomLinearization)
  (times : (Fin base.1.data.incidence.atomCount ⊕ G) → ℝ≥0)
  (injective : Function.Injective times)
local notation "Word" => originalEventWord base G times injective schedule
local notation "Events" => originalWordEventEquiv base G times injective schedule
local notation "Kinds" => originalWordKinds base G times injective schedule
local notation "Deleted" => deletion Word Kinds ell
local notation "State" => originalWordAssociatedState base G reduction schedule times injective

/-- A mixed-word edge is recovered as its original base edge from its
actual particle and local time cell through the same terminal data iso. -/
theorem originalWord_deletedEdge_eq
    (iso : MoleculeDataIso (Deleted).target base.1.data)
    (physical : ∀ line, Identity.equivFin (iso.incidenceIso.lineEquiv line) =
      originalWordTerminalParticles base G schedule times injective line)
    (clocks : ∀ atom, reduction.absoluteClockAtomTimes (iso.incidenceIso.atomEquiv atom) =
      ((Deleted).deletion.definition73RealAssociatedStateTransport State).2 atom)
    (edge : (raw Word Kinds).Edge) (original : base.1.data.incidence.Edge)
    (query : ℝ≥0)
    (owner : (physicalCollisionWordLineEquivIdentity Word).symm ((raw Word Kinds).lineOfEdge edge) =
      Identity.equivFin (base.1.data.incidence.lineOfEdge original))
    (cell : query ∈ definition73EdgeTimeCell
      (fun atom => (times (Events ((physicalCollisionWordAtomEquivIdentity Word).symm atom)) : ℝ)) edge)
    (originalCell : query ∈ definition73EdgeTimeCell
      (fun atom => (reduction.events.eventTime atom : ℝ)) original) :
    iso.incidenceIso.edgeEquiv (definition57AllODeletionEdgeMap (Deleted).deletion edge) = original := by
  let shifted := (definition73AllEdgeClockOriginMeasurableEquiv reduction.realClockOrigin).symm State
  have localClocks : shifted.2 = fun atom =>
      (times (Events ((physicalCollisionWordAtomEquivIdentity Word).symm atom)) : ℝ) := by
    funext atom
    exact add_sub_cancel_right _ _
  have ordered : ∀ parent child, (raw Word Kinds).Parent parent child →
      shifted.2 child < shifted.2 parent := by
    rw [localClocks]
    intro parent child related
    exact NNReal.coe_lt_coe.mpr
      (originalWordEventEquiv_time_strictMono base G times injective schedule
        (physicalCollisionWordRawIncidence_eventIndex_lt_of_parent Word parent child related))
  have targetClocks : ((Deleted).deletion.definition73RealAssociatedStateTransport shifted).2 =
      fun atom => (reduction.events.eventTime (iso.incidenceIso.atomEquiv atom) : ℝ) := by
    dsimp only [shifted]
    erw [AllODeletion.definition73RealAssociatedStateTransport_clockOrigin_symm]
    funext atom
    change ((Deleted).deletion.definition73RealAssociatedStateTransport State).2 atom -
      reduction.realClockOrigin = _
    rw [← clocks atom]
    exact add_sub_cancel_right _ _
  have movedCell := allODeletion_edgeTimeCell_subset (Deleted).deletion shifted ordered edge
    (show query ∈ definition73EdgeTimeCell shifted.2 edge from localClocks.symm ▸ cell)
  rw [targetClocks] at movedCell
  have baseCell := iso_edgeTimeCell iso.incidenceIso
    (fun atom => (reduction.events.eventTime atom : ℝ)) _ query movedCell
  have baseOwner : base.1.data.incidence.lineOfEdge
      (iso.incidenceIso.edgeEquiv (definition57AllODeletionEdgeMap (Deleted).deletion edge)) =
        base.1.data.incidence.lineOfEdge original := by
    apply (Identity.equivFin : base.1.data.incidence.Line ≃ _).injective
    rw [iso.incidenceIso.lineOfEdge_map, physical, definition57AllODeletion_lineOfEdge_map]
    change (physicalCollisionWordLineEquivIdentity Word).symm
      ((Deleted).deletion.lineEquiv.symm ((Deleted).deletion.lineEquiv ((raw Word Kinds).lineOfEdge edge))) = _
    rw [Equiv.symm_apply_apply]
    exact owner
  obtain ⟨selected, _, unique⟩ := base.1.wellFormed.linePathWellFormed.existsUnique_edge_mem_definition73EdgeTimeCell
    (fun atom => (reduction.events.eventTime atom : ℝ))
    (fun _ _ related => NNReal.coe_lt_coe.mpr (reduction.parent_time_order related))
    (base.1.data.incidence.lineOfEdge original) query
  exact (unique _ ⟨baseOwner, baseCell⟩).trans (unique original ⟨rfl, originalCell⟩).symm

end
end Boltzmann.HardSphere.Section5ChronologicalMixedWord
