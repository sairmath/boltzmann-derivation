module

public import Boltzmann.Molecule.ActualNativePolarPrefix

/-!
# The actual next native prefix step has fresh source coordinates

The order is the existing actual terminal enumeration filtered to the
selected carrier. Its strict terminal ranks are derived from that original
enumeration, not assumed of a new list. At every actual successor position,
the next terminal is absent from the earlier prefix and all earlier ranks
are smaller. Actual ownership and the original-atom equivalence transport
this freshness to the spectator coordinate and the original signed clock.

These are the finite source/clock marginal inputs for the native prefix
consumer. There is no source identity, new order, nonempty carrier premise,
or omission of unselected and empty components from the original molecule.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualPrefixFreshness

open Classical
open ActualProfileCutTree ActualCutTreeFinalComponentOrder
open ActualTerminalExecutionOrder ActualOrderedComplementZero
open ActualTerminalAtomPartition ActualTerminalPartnerSourceChart
open ActualTerminalClassStarSource ActualOrderedNativeElimination

noncomputable section

attribute [local instance] Classical.propDecidable

private theorem selectedExecutionOrder_pairwise_rank
    {data : MoleculeData} {wf : data.WellFormed}
    (tree : CutTree data wf) (active : Finset (TerminalComponent tree)) :
    (selectedExecutionOrder tree active).Pairwise
      (fun i j => terminalEquivFin tree i.val < terminalEquivFin tree j.val) := by
  have original : (terminalExecutionOrder tree).Pairwise
      (fun first second => terminalEquivFin tree first < terminalEquivFin tree second) := by
    unfold terminalExecutionOrder
    apply List.pairwise_ofFn.mpr
    intro i j before
    simpa only [Equiv.apply_symm_apply] using before
  have filtered := original.filter (fun terminal => decide (terminal ∈ active))
  have readback : (selectedExecutionOrder tree active).map
      (fun i : ↥active => i.val) =
      (terminalExecutionOrder tree).filter (fun terminal => decide (terminal ∈ active)) := by
    unfold selectedExecutionOrder
    rw [List.map_map]
    exact List.attach_map_subtype_val _
  have mapped : ((selectedExecutionOrder tree active).map (fun i : ↥active => i.val)).Pairwise
      (fun first second => terminalEquivFin tree first < terminalEquivFin tree second) := by
    rw [readback]
    exact filtered
  exact (List.pairwise_map (f := fun i : ↥active => i.val)
    (R := fun first second => terminalEquivFin tree first < terminalEquivFin tree second)).mp mapped

/-- Every actual successor is fresh, and all nodes of the actual previous
prefix have strictly smaller terminal rank. No caller order law is needed. -/
theorem actualPrefix_next_fresh_and_earlier
    {data : MoleculeData} {wf : data.WellFormed}
    (tree : CutTree data wf) (active : Finset (TerminalComponent tree))
    (m : ℕ) (hasNext : m < (selectedExecutionOrder tree active).length) :
    let order := selectedExecutionOrder tree active
    let next := order[m]'hasNext
    next ∉ (order.take m).toFinset ∧
      ∀ i ∈ order.take m, terminalEquivFin tree i.val < terminalEquivFin tree next.val := by
  intro order next
  have nextMember : next ∈ order.drop m := by
    rw [List.drop_eq_getElem_cons hasNext]
    exact List.mem_cons_self
  have earlier : ∀ i ∈ order.take m,
      terminalEquivFin tree i.val < terminalEquivFin tree next.val := by
    intro i member
    exact (selectedExecutionOrder_pairwise_rank tree active).rel_of_mem_take_of_mem_drop
      member nextMember
  refine ⟨?_, earlier⟩
  intro member
  exact (lt_irrefl _) (earlier next (List.mem_toFinset.mp member))

/-- The actual next retained spectator and original atom lie outside the
images already extracted by the prefix. These are the two literal finite
Pi marginals needed by the next native step, not new alignment premises. -/
theorem actualPrefix_next_coordinate_atom_fresh
    {data : MoleculeData} {wf : data.WellFormed}
    (tree : CutTree data wf) (active : Finset (TerminalComponent tree))
    (incoming outgoing : ↥active → RootCoordinate tree)
    (different : ∀ i, incoming i ≠ outgoing i)
    (ownIncoming : ∀ i, rootCoordinateOwner tree (incoming i) = i.val)
    (ownOutgoing : ∀ i, rootCoordinateOwner tree (outgoing i) = i.val)
    (atom : (i : ↥active) → (terminalData tree i.val).incidence.Atom)
    (m : ℕ) (hasNext : m < (selectedExecutionOrder tree active).length) :
    let order := selectedExecutionOrder tree active
    let next := order[m]'hasNext
    let selected : ↥active → {r : RootCoordinate tree // r ∉ Set.range outgoing} :=
      fun i => ⟨incoming i, incoming_not_selected tree active incoming outgoing different
        ownIncoming ownOutgoing i⟩
    let originalAtom := fun i : ↥active => terminalAtomSigmaEquiv tree ⟨i.val, atom i⟩
    selected next ∉ (order.take m).toFinset.image selected ∧
      originalAtom next ∉ (order.take m).toFinset.image originalAtom := by
  intro order next selected originalAtom
  have fresh : next ∉ (order.take m).toFinset :=
    (actualPrefix_next_fresh_and_earlier tree active m hasNext).1
  constructor
  · intro member
    obtain ⟨i, previous, equal⟩ := Finset.mem_image.mp member
    have ownerEqual : i.val = next.val :=
      (ownIncoming i).symm.trans
        ((congrArg (rootCoordinateOwner tree) (congrArg Subtype.val equal)).trans
          (ownIncoming next))
    have same : i = next := Subtype.ext ownerEqual
    exact fresh (same ▸ previous)
  · intro member
    obtain ⟨i, previous, equal⟩ := Finset.mem_image.mp member
    have ownerEqual : i.val = next.val :=
      congrArg Sigma.fst ((terminalAtomSigmaEquiv tree).injective equal)
    have same : i = next := Subtype.ext ownerEqual
    exact fresh (same ▸ previous)

end

end Boltzmann.Molecule.ActualPrefixFreshness
