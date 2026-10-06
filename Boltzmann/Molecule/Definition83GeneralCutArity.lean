module

public import Boltzmann.Molecule.Definition83GeneralCutRaw

/-!
# Derived global edge fibers and arities of the raw general cut

The new edge fibers are computed on the literal original port carrier.
Untouched edges have exactly their original fibers; each affected target
edge has precisely its independently constructed local fiber, embedded in
the original ports. This uses the proved maximal-segment source partition,
not an output cover, bijection, arity, or well-formedness premise.

The raw cut consequently has one bottom and one top port at each bond,
one port at each nonempty end, and no ports at each empty end. These are
edge-incidence certificates only. No connected line fibers, acyclicity,
layers, complete output molecule, or singular-operator equality is claimed.
In particular, the new incidence is not the nonfixed-edge phase-label map.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence.OvSegment.GeneralCutArity

open AffectedSegmentPorts OriginalCutIncidence OriginalCutArity GeneralCutRaw
open OriginalPortBridge Definition812OrderedCut

noncomputable section

variable {M : RawIncidence}
variable (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
variable (selection : Finset M.Atom)

/-- Forget only the original-segment membership proof, preserving the
literal original port identity. -/
def originalBondPortValueEmbedding (segment : M.OvSegment) :
    OriginalBondPort segment ↪ M.Port :=
  ⟨Subtype.val, Subtype.val_injective⟩

/-- The previously constructed local fiber for an affected original class. -/
def affectedClassEdgePorts (edgeClass : AffectedOriginalClass hpath selection)
    (edge : AffectedClassCutEdge hpath hacyclic selection edgeClass) :
    Finset (OriginalBondPort (canonicalOriginalSegment hpath edgeClass.val)) :=
  originalBondCutEdgePorts hpath hacyclic
    (canonicalOriginalSegment hpath edgeClass.val)
    (canonicalOriginalSegment_isMaximal hpath edgeClass.val)
    (affectedClass_atoms_nonempty hpath selection edgeClass)
    selection (affectedClass_selected_nonempty hpath selection edgeClass) edge

theorem mem_affectedClassEdgePorts_iff
    (edgeClass : AffectedOriginalClass hpath selection)
    (edge : AffectedClassCutEdge hpath hacyclic selection edgeClass)
    (port : OriginalBondPort (canonicalOriginalSegment hpath edgeClass.val)) :
    port ∈ affectedClassEdgePorts hpath hacyclic selection edgeClass edge ↔
      affectedClassPortEdge hpath hacyclic selection edgeClass port = edge :=
  mem_originalBondCutEdgePorts_iff hpath hacyclic
    (canonicalOriginalSegment hpath edgeClass.val)
    (canonicalOriginalSegment_isMaximal hpath edgeClass.val)
    (affectedClass_atoms_nonempty hpath selection edgeClass)
    selection (affectedClass_selected_nonempty hpath selection edgeClass) edge port

/-- Exact affected global fiber on the SAME original port carrier. The
class and the local incidence are recovered from the proved source partition. -/
theorem generalCutRaw_affected_fiber
    (edgeClass : AffectedOriginalClass hpath selection)
    (edge : AffectedClassCutEdge hpath hacyclic selection edgeClass)
    (port : M.Port) :
    (generalCutRaw hpath hacyclic selection).portEdge port =
        generalCutEdgeNaming hpath hacyclic selection (Sum.inr ⟨edgeClass, edge⟩) ↔
      ∃ localPort : OriginalBondPort (canonicalOriginalSegment hpath edgeClass.val),
        localPort.val = port ∧
          affectedClassPortEdge hpath hacyclic selection edgeClass localPort = edge := by
  constructor
  · intro incident
    obtain ⟨entry, rfl⟩ := (affectedSegmentPortEquiv hpath selection).symm.surjective port
    rcases entry with untouched | ⟨otherClass, localPort⟩
    · change (generalCutRaw hpath hacyclic selection).portEdge untouched.val = _ at incident
      rw [generalCutRaw_portEdge_untouched hpath hacyclic selection
        untouched.val untouched.property] at incident
      have impossible := (generalCutEdgeNaming hpath hacyclic selection).injective incident
      cases impossible
    · change (generalCutRaw hpath hacyclic selection).portEdge localPort.val = _ at incident
      rw [generalCutRaw_portEdge_affected hpath hacyclic selection
        ⟨otherClass, localPort⟩] at incident
      have tagged := Sum.inr.inj
        ((generalCutEdgeNaming hpath hacyclic selection).injective incident)
      have classes : otherClass = edgeClass := congrArg Sigma.fst tagged
      subst otherClass
      exact ⟨localPort, rfl, eq_of_heq (Sigma.mk.inj tagged).2⟩
  · rintro ⟨localPort, rfl, localIncident⟩
    rw [generalCutRaw_portEdge_affected hpath hacyclic selection ⟨edgeClass, localPort⟩]
    rw [localIncident]

/-- The complete global finite fiber is the actual local fiber embedded in
literal original ports, with no other class contributing a port. -/
theorem generalCutRaw_affected_ports
    (edgeClass : AffectedOriginalClass hpath selection)
    (edge : AffectedClassCutEdge hpath hacyclic selection edgeClass) :
    (generalCutRaw hpath hacyclic selection).portsOfEdge
        (generalCutEdgeNaming hpath hacyclic selection (Sum.inr ⟨edgeClass, edge⟩)) =
      (affectedClassEdgePorts hpath hacyclic selection edgeClass edge).map
        (originalBondPortValueEmbedding (canonicalOriginalSegment hpath edgeClass.val)) := by
  classical
  ext port
  rw [RawIncidence.mem_portsOfEdge, generalCutRaw_affected_fiber]
  constructor
  · rintro ⟨localPort, same, incident⟩
    exact Finset.mem_map.mpr ⟨localPort,
      (mem_affectedClassEdgePorts_iff hpath hacyclic selection edgeClass edge localPort).mpr
        incident, same⟩
  · intro member
    obtain ⟨localPort, localMember, same⟩ := Finset.mem_map.mp member
    exact ⟨localPort, same,
      (mem_affectedClassEdgePorts_iff hpath hacyclic selection edgeClass edge localPort).mp
        localMember⟩

/-- Untouched edges retain their entire original finite port fiber. -/
theorem generalCutRaw_untouched_ports (edge : UntouchedOriginalEdge hpath selection) :
    (generalCutRaw hpath hacyclic selection).portsOfEdge
        (generalCutEdgeNaming hpath hacyclic selection (Sum.inl edge)) =
      M.portsOfEdge edge.val := by
  ext port
  change (port ∈ (generalCutRaw hpath hacyclic selection).portsOfEdge
    (generalCutEdgeNaming hpath hacyclic selection (Sum.inl edge))) ↔
      (port ∈ M.portsOfEdge edge.val)
  exact ((generalCutRaw hpath hacyclic selection).mem_portsOfEdge _ _).trans
    ((generalCutRaw_untouched_fiber hpath hacyclic selection edge port).trans
      (M.mem_portsOfEdge _ _).symm)

/-- Original bottom/top side labels are preserved, so untouched side fibers
also agree literally, not merely in cardinality. -/
theorem generalCutRaw_untouched_portsOnSide
    (edge : UntouchedOriginalEdge hpath selection) (side : Side) :
    (generalCutRaw hpath hacyclic selection).portsOfEdgeOnSide
        (generalCutEdgeNaming hpath hacyclic selection (Sum.inl edge)) side =
      M.portsOfEdgeOnSide edge.val side := by
  unfold RawIncidence.portsOfEdgeOnSide
  rw [generalCutRaw_untouched_ports]
  rfl

/-- A replaced edge cannot be an empty end; this follows from the local
construction and is not an output classification assumption. -/
theorem generalCutRaw_affected_not_empty
    (edgeClass : AffectedOriginalClass hpath selection)
    (edge : AffectedClassCutEdge hpath hacyclic selection edgeClass) :
    (generalCutRaw hpath hacyclic selection).edgeForm
        (generalCutEdgeNaming hpath hacyclic selection (Sum.inr ⟨edgeClass, edge⟩)) ≠
      .emptyEnd := by
  rw [generalCutRaw_edgeForm_named]
  exact EdgeFormData.edgeForm_ne_emptyEnd _ _ edge

/-- The one-port nonempty-end count is transported from the proved local
fiber through an injective literal-port embedding. -/
theorem generalCutRaw_affected_nonemptyEnd_card
    (edgeClass : AffectedOriginalClass hpath selection)
    (edge : AffectedClassCutEdge hpath hacyclic selection edgeClass) (status : EndStatus)
    (form : (generalCutRaw hpath hacyclic selection).edgeForm
      (generalCutEdgeNaming hpath hacyclic selection (Sum.inr ⟨edgeClass, edge⟩)) =
        .nonemptyEnd status) :
    ((generalCutRaw hpath hacyclic selection).portsOfEdge
      (generalCutEdgeNaming hpath hacyclic selection (Sum.inr ⟨edgeClass, edge⟩))).card = 1 := by
  rw [generalCutRaw_affected_ports]
  change ((affectedClassEdgePorts hpath hacyclic selection edgeClass edge).map
    (originalBondPortValueEmbedding (canonicalOriginalSegment hpath edgeClass.val))).card = 1
  rw [Finset.card_map]
  rw [generalCutRaw_edgeForm_named] at form
  exact originalBondCutEdgePorts_card_of_nonemptyEnd hpath hacyclic
    (canonicalOriginalSegment hpath edgeClass.val)
    (canonicalOriginalSegment_isMaximal hpath edgeClass.val)
    (affectedClass_atoms_nonempty hpath selection edgeClass)
    selection (affectedClass_selected_nonempty hpath selection edgeClass) edge status form

/-- The complete two-port fiber of a newly created bond has one ORIGINAL
bottom port and one ORIGINAL top port, by exact ordered-port transport. -/
theorem generalCutRaw_affected_bond_ports
    (edgeClass : AffectedOriginalClass hpath selection)
    (edge : AffectedClassCutEdge hpath hacyclic selection edgeClass)
    (form : (generalCutRaw hpath hacyclic selection).edgeForm
      (generalCutEdgeNaming hpath hacyclic selection (Sum.inr ⟨edgeClass, edge⟩)) = .bond) :
    ∃ parent child : M.Port,
      (generalCutRaw hpath hacyclic selection).portsOfEdge
          (generalCutEdgeNaming hpath hacyclic selection (Sum.inr ⟨edgeClass, edge⟩)) =
        {parent, child} ∧ M.portSide parent = .bottom ∧ M.portSide child = .top := by
  classical
  rw [generalCutRaw_edgeForm_named] at form
  obtain ⟨parent, child, fiber, _, parentSide, childSide, _⟩ :=
    EdgeFormData.bond_ports_ordered _ _ edge form
  let coordinates := orderedOriginalBondPortEquiv hpath
    (canonicalOriginalSegment hpath edgeClass.val)
  refine ⟨(coordinates parent).val, (coordinates child).val, ?_, ?_, ?_⟩
  · rw [generalCutRaw_affected_ports]
    change ((EdgeFormData.edgePorts _ _ edge).map coordinates.toEmbedding).map
      (originalBondPortValueEmbedding (canonicalOriginalSegment hpath edgeClass.val)) = _
    rw [fiber]
    simp only [Finset.map_insert, Finset.map_singleton]
    rfl
  · exact (orderedOriginalBondPortEquiv_side hpath
      (canonicalOriginalSegment hpath edgeClass.val) parent).trans parentSide
  · exact (orderedOriginalBondPortEquiv_side hpath
      (canonicalOriginalSegment hpath edgeClass.val) child).trans childSide

private theorem side_card_of_two_ports {N : RawIncidence} (edge : N.Edge)
    (parent child : N.Port) (fiber : N.portsOfEdge edge = {parent, child})
    (parentSide : N.portSide parent = .bottom) (childSide : N.portSide child = .top)
    (side : Side) : (N.portsOfEdgeOnSide edge side).card = 1 := by
  classical
  cases side <;>
    simp [RawIncidence.portsOfEdgeOnSide, fiber, Finset.filter_insert,
      Finset.filter_singleton, parentSide, childSide]

/-- Both oriented side counts of a replaced bond are derived from its
actual two original source ports. -/
theorem generalCutRaw_affected_bond_side_card
    (edgeClass : AffectedOriginalClass hpath selection)
    (edge : AffectedClassCutEdge hpath hacyclic selection edgeClass)
    (form : (generalCutRaw hpath hacyclic selection).edgeForm
      (generalCutEdgeNaming hpath hacyclic selection (Sum.inr ⟨edgeClass, edge⟩)) = .bond)
    (side : Side) :
    ((generalCutRaw hpath hacyclic selection).portsOfEdgeOnSide
      (generalCutEdgeNaming hpath hacyclic selection (Sum.inr ⟨edgeClass, edge⟩)) side).card = 1 := by
  obtain ⟨parent, child, fiber, parentSide, childSide⟩ :=
    generalCutRaw_affected_bond_ports hpath hacyclic selection edgeClass edge form
  exact side_card_of_two_ports (N := generalCutRaw hpath hacyclic selection)
    _ parent child fiber parentSide childSide side

/-- The raw global cut has exactly one bottom and one top incidence at
every bond; no bond-orientation certificate for the output was assumed. -/
theorem generalCutRaw_bondOrientation :
    (generalCutRaw hpath hacyclic selection).BondOrientationWellFormed := by
  constructor
  · intro edge form
    obtain ⟨original | ⟨edgeClass, localEdge⟩, rfl⟩ :=
      (generalCutEdgeNaming hpath hacyclic selection).surjective edge
    · rw [generalCutRaw_untouched_portsOnSide]
      exact hpath.bondOrientation.bottomPort_card original.val
        ((generalCutRaw_untouched_edgeForm hpath hacyclic selection original).symm.trans form)
    · exact generalCutRaw_affected_bond_side_card
        hpath hacyclic selection edgeClass localEdge form .bottom
  · intro edge form
    obtain ⟨original | ⟨edgeClass, localEdge⟩, rfl⟩ :=
      (generalCutEdgeNaming hpath hacyclic selection).surjective edge
    · rw [generalCutRaw_untouched_portsOnSide]
      exact hpath.bondOrientation.topPort_card original.val
        ((generalCutRaw_untouched_edgeForm hpath hacyclic selection original).symm.trans form)
    · exact generalCutRaw_affected_bond_side_card
        hpath hacyclic selection edgeClass localEdge form .top

/-- All nonempty ends, including original inherited ends and newly created
free or fixed ends, have one actual original port. -/
theorem generalCutRaw_nonemptyEndArity :
    (generalCutRaw hpath hacyclic selection).NonemptyEndsHaveOnePort := by
  intro edge status form
  obtain ⟨original | ⟨edgeClass, localEdge⟩, rfl⟩ :=
    (generalCutEdgeNaming hpath hacyclic selection).surjective edge
  · rw [generalCutRaw_untouched_ports]
    exact hpath.nonemptyEndArity original.val status
      ((generalCutRaw_untouched_edgeForm hpath hacyclic selection original).symm.trans form)
  · exact generalCutRaw_affected_nonemptyEnd_card
      hpath hacyclic selection edgeClass localEdge status form

/-- Empty ends are necessarily untouched originals and retain zero ports. -/
theorem generalCutRaw_emptyEndArity :
    (generalCutRaw hpath hacyclic selection).EmptyEndsHaveNoPorts := by
  intro edge form
  obtain ⟨original | ⟨edgeClass, localEdge⟩, rfl⟩ :=
    (generalCutEdgeNaming hpath hacyclic selection).surjective edge
  · rw [generalCutRaw_untouched_ports]
    exact hpath.emptyEndArity original.val
      ((generalCutRaw_untouched_edgeForm hpath hacyclic selection original).symm.trans form)
  · exact False.elim
      (generalCutRaw_affected_not_empty hpath hacyclic selection edgeClass localEdge form)

end
end Boltzmann.Molecule.RawIncidence.OvSegment.GeneralCutArity
