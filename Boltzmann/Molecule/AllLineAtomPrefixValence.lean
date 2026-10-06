module

public import Boltzmann.Molecule.AllLineAtomPrefixRawIncidence

/-!
# Actual port fibers and valence of the all-line raw atom prefix

Locked source: arXiv:2408.07818v3, Definition 3.1(1b),(5a),
Definitions 3.2--3.6 and Definition 8.1(3), printed pages 25--27 and 67--68.
The actual finite port decoder identifies each retained edge fiber with
the selected original ports on that edge, and each retained atom-side
fiber with the COMPLETE original atom-side fiber. These are explicit
equivalences on original port identities, not cardinality substitutes.

An internal bond keeps both original ports. A crossing bond has a retained
and an omitted port and therefore exactly one retained port. An inherited
nonempty end keeps its unique port and its original free/fixed status.
The synthetic empty edge on a nonintersecting original line has no port.
Both original kinds keep exactly two top and two bottom ports.

All five actual raw arity clauses follow from original well-formedness.
Descendant closure is unnecessary for valence; it is a separate path
obligation. No target path, full molecule well-formedness, layer, lifespan,
initial-link endpoint, omitted fixed-end preservation or history-oracle
identification is assumed or concluded here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MoleculeData

open Classical

noncomputable section

attribute [local instance 2000] Fintype.ofFinite

/-- The actual encoded port fiber of a retained edge is exactly the
filtered original edge-port fiber, through the same literal port decoder. -/
def allLineAtomPrefixRawEdgePortFiberEquiv (data : MoleculeData)
    (selected : AtomSubmolecule data) (edge : RetainedSubmoleculeEdge data selected) :
    {port : (data.allLineAtomPrefixRawIncidence selected).Port //
      port ∈ (data.allLineAtomPrefixRawIncidence selected).portsOfEdge
        (data.allLineAtomPrefixEdgeEquivIdentity selected (.inl edge))} ≃
      {port : data.incidence.Port // port ∈
        (data.incidence.portsOfEdge edge.1).filter
          (fun port ↦ data.incidence.portAtom port ∈ selected)} := by
  let decoded :
      {port : (data.allLineAtomPrefixRawIncidence selected).Port //
        port ∈ (data.allLineAtomPrefixRawIncidence selected).portsOfEdge
          (data.allLineAtomPrefixEdgeEquivIdentity selected (.inl edge))} ≃
        {port : RetainedSubmoleculePort data selected // port.edge = edge} := by
    refine Equiv.subtypeEquiv (data.allLineAtomPrefixPortEquivIdentity selected).symm ?_
    intro port
    rw [RawIncidence.mem_portsOfEdge]
    change data.allLineAtomPrefixEdgeEquivIdentity selected
        (.inl ((data.allLineAtomPrefixPortEquivIdentity selected).symm port).edge) =
      data.allLineAtomPrefixEdgeEquivIdentity selected (.inl edge) ↔ _
    constructor
    · intro equal
      exact Sum.inl.inj ((data.allLineAtomPrefixEdgeEquivIdentity selected).injective equal)
    · intro equal
      exact congrArg (data.allLineAtomPrefixEdgeEquivIdentity selected)
        (congrArg Sum.inl equal)
  refine decoded.trans
    { toFun := fun port ↦ ⟨port.1.1, Finset.mem_filter.mpr
        ⟨(data.incidence.mem_portsOfEdge edge.1 port.1.1).mpr
          (congrArg Subtype.val port.2), port.1.2⟩⟩
      invFun := fun port ↦ ⟨⟨port.1, (Finset.mem_filter.mp port.2).2⟩,
        Subtype.ext ((data.incidence.mem_portsOfEdge edge.1 port.1).mp
          (Finset.mem_filter.mp port.2).1)⟩
      left_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl)
      right_inv := fun _ ↦ Subtype.ext rfl }

/-- Every original side port at a retained atom is retained. The actual
atom-side raw fiber is therefore equivalent to the complete original fiber. -/
def allLineAtomPrefixRawAtomSidePortFiberEquiv (data : MoleculeData)
    (selected : AtomSubmolecule data) (atom : RetainedSubmoleculeAtom data selected)
    (side : Side) :
    {port : (data.allLineAtomPrefixRawIncidence selected).Port //
      port ∈ (data.allLineAtomPrefixRawIncidence selected).portsAtAtomOnSide
        (data.allLineAtomPrefixAtomEquivIdentity selected atom) side} ≃
      {port : data.incidence.Port //
        port ∈ data.incidence.portsAtAtomOnSide atom.1 side} := by
  let decoded :
      {port : (data.allLineAtomPrefixRawIncidence selected).Port //
        port ∈ (data.allLineAtomPrefixRawIncidence selected).portsAtAtomOnSide
          (data.allLineAtomPrefixAtomEquivIdentity selected atom) side} ≃
        {port : RetainedSubmoleculePort data selected //
          port.atom = atom ∧ data.incidence.portSide port.1 = side} := by
    refine Equiv.subtypeEquiv (data.allLineAtomPrefixPortEquivIdentity selected).symm ?_
    intro port
    rw [RawIncidence.mem_portsAtAtomOnSide]
    change (data.allLineAtomPrefixAtomEquivIdentity selected
        ((data.allLineAtomPrefixPortEquivIdentity selected).symm port).atom =
          data.allLineAtomPrefixAtomEquivIdentity selected atom ∧
        data.incidence.portSide ((data.allLineAtomPrefixPortEquivIdentity selected).symm port).1 =
          side) ↔ _
    constructor
    · rintro ⟨atAtom, atSide⟩
      exact ⟨(data.allLineAtomPrefixAtomEquivIdentity selected).injective atAtom, atSide⟩
    · rintro ⟨atAtom, atSide⟩
      exact ⟨congrArg (data.allLineAtomPrefixAtomEquivIdentity selected) atAtom, atSide⟩
  refine decoded.trans
    { toFun := fun port ↦ ⟨port.1.1,
        (data.incidence.mem_portsAtAtomOnSide atom.1 side port.1.1).mpr
          ⟨congrArg Subtype.val port.2.1, port.2.2⟩⟩
      invFun := fun port ↦ by
        have original := (data.incidence.mem_portsAtAtomOnSide atom.1 side port.1).mp port.2
        have retained : data.incidence.portAtom port.1 ∈ selected := by
          rw [original.1]
          exact atom.2
        exact ⟨⟨port.1, retained⟩, Subtype.ext original.1, original.2⟩
      left_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl)
      right_inv := fun _ ↦ Subtype.ext rfl }

private theorem retainedPorts_card_of_inducedForm (data : MoleculeData)
    (h : data.WellFormed) (selected : AtomSubmolecule data)
    (edge : data.incidence.Edge) (form : EdgeForm)
    (specified : AtomSubmoleculeInducedEdgeForm data selected edge form) :
    ((data.incidence.portsOfEdge edge).filter
      (fun port ↦ data.incidence.portAtom port ∈ selected)).card =
      (fun tag : EdgeForm ↦ match tag with
      | .bond => 2
      | .nonemptyEnd _ => 1
      | .emptyEnd => 0) form := by
  cases specified with
  | internalBond internal =>
      rw [Finset.filter_eq_self.mpr internal.2]
      exact h.bondsHaveTwoPorts edge internal.1
  | crossingBond crossing =>
      let kept := (data.incidence.portsOfEdge edge).filter
        (fun port ↦ data.incidence.portAtom port ∈ selected)
      change kept.card = 1
      obtain ⟨retained, retainedEdge, retainedAtom⟩ := crossing.2.1
      obtain ⟨omitted, omittedEdge, omittedAtom⟩ := crossing.2.2
      have positive : 0 < kept.card :=
        Finset.card_pos.mpr ⟨retained, Finset.mem_filter.mpr ⟨retainedEdge, retainedAtom⟩⟩
      have strict : kept ⊂ data.incidence.portsOfEdge edge := by
        apply Finset.ssubset_iff_subset_ne.mpr
        refine ⟨Finset.filter_subset _ _, ?_⟩
        intro equal
        have member : omitted ∈ kept := by rw [equal]; exact omittedEdge
        exact omittedAtom (Finset.mem_filter.mp member).2
      have smaller := Finset.card_lt_card strict
      have original := h.bondsHaveTwoPorts edge crossing.1
      omega
  | inheritedEnd notBond meets =>
      cases original : data.incidence.edgeForm edge with
      | bond => exact False.elim (notBond original)
      | nonemptyEnd status =>
          change ((data.incidence.portsOfEdge edge).filter
            (fun port ↦ data.incidence.portAtom port ∈ selected)).card = 1
          obtain ⟨port, edgeEq, retained⟩ := meets
          have positive : 0 < ((data.incidence.portsOfEdge edge).filter
              (fun port ↦ data.incidence.portAtom port ∈ selected)).card :=
            Finset.card_pos.mpr ⟨port, Finset.mem_filter.mpr
              ⟨(data.incidence.mem_portsOfEdge edge port).mpr edgeEq, retained⟩⟩
          have upper := Finset.card_le_card
            (Finset.filter_subset (fun port ↦ data.incidence.portAtom port ∈ selected)
              (data.incidence.portsOfEdge edge))
          have originalCard := h.nonemptyEndsHaveOnePort edge status original
          omega
      | emptyEnd =>
          rw [data.incidence.portsOfEdge_eq_empty_of_emptyEnd h.emptyEndsHaveNoPorts original]
          simp

/-- Each actual named edge has the exact arity of its derived induced form.
Synthetic empty edges have no ports, since every port names an inl edge. -/
theorem allLineAtomPrefixRawIncidence_portsOfEdge_card_naming (data : MoleculeData)
    (h : data.WellFormed) (selected : AtomSubmolecule data)
    (edge : data.AllLineAtomPrefixEdge selected) :
    ((data.allLineAtomPrefixRawIncidence selected).portsOfEdge
      (data.allLineAtomPrefixEdgeEquivIdentity selected edge)).card =
      match data.allLineAtomPrefixEdgeForm selected edge with
      | .bond => 2
      | .nonemptyEnd _ => 1
      | .emptyEnd => 0 := by
  cases edge with
  | inl retained =>
      calc
        _ = ((data.incidence.portsOfEdge retained.1).filter
            (fun port ↦ data.incidence.portAtom port ∈ selected)).card := by
          simpa only [Fintype.card_coe] using
            Fintype.card_congr (data.allLineAtomPrefixRawEdgePortFiberEquiv selected retained)
        _ = _ := retainedPorts_card_of_inducedForm data h selected retained.1 _
          (data.allLineAtomPrefixEdgeForm_retained selected retained)
  | inr empty =>
      change ((data.allLineAtomPrefixRawIncidence selected).portsOfEdge
        (data.allLineAtomPrefixEdgeEquivIdentity selected (.inr empty))).card = 0
      apply Finset.card_eq_zero.mpr
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro targetPort member
      obtain ⟨port, rfl⟩ := (data.allLineAtomPrefixPortEquivIdentity selected).surjective targetPort
      rw [RawIncidence.mem_portsOfEdge,
        allLineAtomPrefixRawIncidence_portEdge_naming] at member
      cases (data.allLineAtomPrefixEdgeEquivIdentity selected).injective member

/-- All five original raw arity clauses hold for the actual all-line atom
prefix, without any target well-formedness or descendant-closure premise. -/
theorem allLineAtomPrefixRawIncidence_arityWellFormed (data : MoleculeData)
    (h : data.WellFormed) (selected : AtomSubmolecule data) :
    (data.allLineAtomPrefixRawIncidence selected).ArityWellFormed := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro targetEdge bond
    obtain ⟨edge, rfl⟩ := (data.allLineAtomPrefixEdgeEquivIdentity selected).surjective targetEdge
    rw [allLineAtomPrefixRawIncidence_edgeForm_naming] at bond
    simpa only [bond] using data.allLineAtomPrefixRawIncidence_portsOfEdge_card_naming h selected edge
  · intro targetEdge status nonempty
    obtain ⟨edge, rfl⟩ := (data.allLineAtomPrefixEdgeEquivIdentity selected).surjective targetEdge
    rw [allLineAtomPrefixRawIncidence_edgeForm_naming] at nonempty
    simpa only [nonempty] using
      data.allLineAtomPrefixRawIncidence_portsOfEdge_card_naming h selected edge
  · intro targetEdge empty
    obtain ⟨edge, rfl⟩ := (data.allLineAtomPrefixEdgeEquivIdentity selected).surjective targetEdge
    rw [allLineAtomPrefixRawIncidence_edgeForm_naming] at empty
    simpa only [empty] using data.allLineAtomPrefixRawIncidence_portsOfEdge_card_naming h selected edge
  · intro targetAtom
    obtain ⟨atom, rfl⟩ := (data.allLineAtomPrefixAtomEquivIdentity selected).surjective targetAtom
    calc
      _ = (data.incidence.portsAtAtomOnSide atom.1 .top).card := by
        simpa only [RawIncidence.topPortsAt, Fintype.card_coe] using
          Fintype.card_congr (data.allLineAtomPrefixRawAtomSidePortFiberEquiv selected atom .top)
      _ = 2 := h.atomsHaveTwoTopPorts atom.1
  · intro targetAtom
    obtain ⟨atom, rfl⟩ := (data.allLineAtomPrefixAtomEquivIdentity selected).surjective targetAtom
    calc
      _ = (data.incidence.portsAtAtomOnSide atom.1 .bottom).card := by
        simpa only [RawIncidence.bottomPortsAt, Fintype.card_coe] using
          Fintype.card_congr (data.allLineAtomPrefixRawAtomSidePortFiberEquiv selected atom .bottom)
      _ = 2 := h.atomsHaveTwoBottomPorts atom.1

end

end Boltzmann.Molecule.MoleculeData
