module

public import Boltzmann.Molecule.Cutting.SegmentLinear

/-!
# Counting the bonds of a maximal ov-segment

This module isolates the path-counting kernel needed later in the derivation
of equation (12.1), printed page 128.  It counts actual bond identities on the
committed bottom-to-top `OvSegment` carrier, relates its ordered atom list to
the extensional atom carrier `segmentAtoms`, and proves that every nonempty
maximal ov-segment has one fewer bond than atoms.

The result here is only that local counting kernel.  It does not prove
equation (12.1) or Proposition 12.2(3), whose global counting arguments require
additional input.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule
namespace RawIncidence

variable {M : RawIncidence}

/-- The orientation-selected port is the only port of a bond on that side. -/
theorem BondOrientationWellFormed.eq_portOnSide
    (orientation : M.BondOrientationWellFormed) (bond : M.BondEdge)
    (side : Side) {port : M.Port}
    (hedge : M.portEdge port = bond.1) (hside : M.portSide port = side) :
    port = orientation.portOnSide bond side := by
  have hcard : (M.portsOfEdgeOnSide bond.1 side).card = 1 := by
    cases side with
    | bottom => exact orientation.bottomPort_card bond.1 bond.2
    | top => exact orientation.topPort_card bond.1 bond.2
  exact (Finset.card_eq_one_iff_existsUnique.mp hcard).unique
    ((M.mem_portsOfEdgeOnSide bond.1 side port).mpr ⟨hedge, hside⟩)
    (orientation.portOnSide_mem bond side)

namespace OvSegment

/-- The actual bond identities carried by the oriented segment. -/
noncomputable def bondsInSegment (segment : M.OvSegment) : Finset M.BondEdge := by
  classical
  exact Finset.univ.filter fun bond => bond.1 ∈ segment.edges

@[simp] theorem mem_bondsInSegment (segment : M.OvSegment) (bond : M.BondEdge) :
    bond ∈ segment.bondsInSegment ↔ bond.1 ∈ segment.edges := by
  classical
  simp [bondsInSegment]

private theorem card_bondsInSegment_eq_filter (segment : M.OvSegment) :
    segment.bondsInSegment.card =
      (segment.edges.toFinset.filter fun edge => M.edgeForm edge = .bond).card := by
  classical
  refine Finset.card_bij (fun bond _ => bond.1) ?_ ?_ ?_
  · intro bond hbond
    rw [Finset.mem_filter]
    exact ⟨by simpa using (segment.mem_bondsInSegment bond).mp hbond, bond.2⟩
  · intro first _ second _ hEq
    exact Subtype.ext hEq
  · intro edge hedge
    rw [Finset.mem_filter] at hedge
    exact ⟨⟨edge, hedge.2⟩, by simpa using hedge.1, rfl⟩

private theorem card_bondsInSegment_eq_filter_length (segment : M.OvSegment) :
    segment.bondsInSegment.card =
      (segment.edges.filter fun edge => M.edgeForm edge = .bond).length := by
  classical
  rw [card_bondsInSegment_eq_filter]
  rw [← List.toFinset_card_of_nodup (segment.nodup.filter _)]
  congr 1
  ext edge
  simp

private theorem edgeForm_eq_bond_of_bottom_top_incidence
    (hpath : M.LinePathWellFormed) {edge : M.Edge} {bottom top : M.Atom}
    (hbottom : M.EdgeAtAtomOnSide bottom .bottom edge)
    (htop : M.EdgeAtAtomOnSide top .top edge) : M.edgeForm edge = .bond := by
  classical
  rcases (M.edgeAtAtomOnSide_iff bottom .bottom edge).mp hbottom with
    ⟨bottomPort, _, hbottomSide, hbottomEdge⟩
  rcases (M.edgeAtAtomOnSide_iff top .top edge).mp htop with
    ⟨topPort, _, htopSide, htopEdge⟩
  have hbottomMem : bottomPort ∈ M.portsOfEdge edge :=
    (M.mem_portsOfEdge edge bottomPort).mpr hbottomEdge
  have htopMem : topPort ∈ M.portsOfEdge edge :=
    (M.mem_portsOfEdge edge topPort).mpr htopEdge
  cases hform : M.edgeForm edge with
  | bond => rfl
  | nonemptyEnd status =>
      have hcard := hpath.nonemptyEndArity edge status hform
      have hEq := (Finset.card_eq_one_iff_existsUnique.mp hcard).unique
        hbottomMem htopMem
      subst topPort
      simp [hbottomSide] at htopSide
  | emptyEnd =>
      have hempty := M.portsOfEdge_eq_empty_of_emptyEnd hpath.emptyEndArity hform
      rw [hempty] at hbottomMem
      simp at hbottomMem

private theorem atomsAtEdgeSide_eq_singleton_of_bond
    (hpath : M.LinePathWellFormed) (bond : M.BondEdge) (side : Side) :
    M.atomsAtEdgeSide bond.1 side =
      {M.portAtom (hpath.bondOrientation.portOnSide bond side)} := by
  classical
  ext atom
  rw [M.mem_atomsAtEdgeSide]
  simp only [Finset.mem_singleton]
  constructor
  · intro hincidence
    exact hpath.eq_atom_of_edgeAtAtomOnSide hincidence
      ((M.edgeAtAtomOnSide_iff _ _ _).mpr
        ⟨hpath.bondOrientation.portOnSide bond side, rfl,
          hpath.bondOrientation.portSide_portOnSide bond side,
          hpath.bondOrientation.portEdge_portOnSide bond side⟩)
  · intro hEq
    subst atom
    exact (M.edgeAtAtomOnSide_iff _ _ _).mpr
      ⟨hpath.bondOrientation.portOnSide bond side, rfl,
        hpath.bondOrientation.portSide_portOnSide bond side,
        hpath.bondOrientation.portEdge_portOnSide bond side⟩

private theorem atomsAtEdgeSide_eq_empty_of_emptyEnd
    (hpath : M.LinePathWellFormed) {edge : M.Edge}
    (hform : M.edgeForm edge = .emptyEnd) (side : Side) :
    M.atomsAtEdgeSide edge side = ∅ := by
  classical
  ext atom
  rw [M.mem_atomsAtEdgeSide]
  simp only [Finset.notMem_empty, iff_false]
  exact hpath.not_edgeAtAtomOnSide_of_emptyEnd hform atom side

private theorem atomsAtEdgeSide_eq_singleton_of_incidence
    (hpath : M.LinePathWellFormed) {edge : M.Edge} {side : Side}
    {atom : M.Atom} (hincidence : M.EdgeAtAtomOnSide atom side edge) :
    M.atomsAtEdgeSide edge side = {atom} := by
  classical
  ext other
  rw [M.mem_atomsAtEdgeSide]
  simp only [Finset.mem_singleton]
  constructor
  · intro hother
    exact hpath.eq_atom_of_edgeAtAtomOnSide hother hincidence
  · intro hEq
    exact hEq ▸ hincidence

/-- A witnessed top-side atom is the unique lowest atom of the segment. -/
theorem lowestAtoms_eq_singleton_of_top_incidence
    (hpath : M.LinePathWellFormed) (segment : M.OvSegment) {atom : M.Atom}
    (hincidence : M.EdgeAtAtomOnSide atom .top segment.firstEdge) :
    segment.lowestAtoms = {atom} := by
  rw [lowestAtoms]
  exact atomsAtEdgeSide_eq_singleton_of_incidence hpath hincidence

/-- A witnessed bottom-side atom is the unique highest atom of the segment. -/
theorem highestAtoms_eq_singleton_of_bottom_incidence
    (hpath : M.LinePathWellFormed) (segment : M.OvSegment) {atom : M.Atom}
    (hincidence : M.EdgeAtAtomOnSide atom .bottom segment.lastEdge) :
    segment.highestAtoms = {atom} := by
  rw [highestAtoms]
  exact atomsAtEdgeSide_eq_singleton_of_incidence hpath hincidence

private theorem atomsAtEdgeSide_top_eq_empty_of_not_bond_of_bottom_incidence
    (hpath : M.LinePathWellFormed) {edge : M.Edge} {atom : M.Atom}
    (hnotBond : M.edgeForm edge ≠ .bond)
    (hbottom : M.EdgeAtAtomOnSide atom .bottom edge) :
    M.atomsAtEdgeSide edge .top = ∅ := by
  classical
  ext top
  rw [M.mem_atomsAtEdgeSide]
  simp only [Finset.notMem_empty, iff_false]
  intro htop
  exact hnotBond (edgeForm_eq_bond_of_bottom_top_incidence hpath hbottom htop)

private theorem atomsAtEdgeSide_eq_ite_of_ports_eq_singleton
    {edge : M.Edge} {port : M.Port} (hports : M.portsOfEdge edge = {port})
    (side : Side) :
    M.atomsAtEdgeSide edge side =
      if M.portSide port = side then {M.portAtom port} else ∅ := by
  classical
  split_ifs with hside
  · ext atom
    rw [M.mem_atomsAtEdgeSide]
    simp only [Finset.mem_singleton]
    constructor
    · intro hincidence
      rcases (M.edgeAtAtomOnSide_iff atom side edge).mp hincidence with
        ⟨other, hatom, _, hedge⟩
      have hmem : other ∈ M.portsOfEdge edge :=
        (M.mem_portsOfEdge edge other).mpr hedge
      rw [hports, Finset.mem_singleton] at hmem
      subst other
      exact hatom.symm
    · intro hatom
      subst atom
      have hp : M.portEdge port = edge := by
        have : port ∈ M.portsOfEdge edge := by simp [hports]
        exact (M.mem_portsOfEdge edge port).mp this
      exact (M.edgeAtAtomOnSide_iff _ _ _).mpr
        ⟨port, rfl, hside, hp⟩
  · ext atom
    rw [M.mem_atomsAtEdgeSide]
    simp only [Finset.notMem_empty, iff_false]
    intro hincidence
    rcases (M.edgeAtAtomOnSide_iff atom side edge).mp hincidence with
      ⟨other, _, hotherSide, hotherEdge⟩
    have hmem : other ∈ M.portsOfEdge edge :=
      (M.mem_portsOfEdge edge other).mpr hotherEdge
    rw [hports, Finset.mem_singleton] at hmem
    subst other
    exact hside hotherSide

private theorem atomsLowToHigh_singleton (hpath : M.LinePathWellFormed)
    (edge : M.Edge) :
    let segment := OvSegment.singleton M edge
    segment.atomsLowToHigh = [] ∨
      segment.bondsInSegment.card + 1 = segment.atomsLowToHigh.length := by
  classical
  intro segment
  have hfirst : segment.firstEdge = edge := rfl
  have hlast : segment.lastEdge = edge := rfl
  have hinterior : segment.interiorAtoms = [] := rfl
  cases hform : M.edgeForm edge with
  | bond =>
      have hlow := atomsAtEdgeSide_eq_singleton_of_bond hpath
        (⟨edge, hform⟩ : M.BondEdge) .top
      have hhigh := atomsAtEdgeSide_eq_singleton_of_bond hpath
        (⟨edge, hform⟩ : M.BondEdge) .bottom
      right
      rw [card_bondsInSegment_eq_filter_length]
      rw [show segment.edges = [edge] by rfl]
      rw [show segment.atomsLowToHigh =
        segment.lowestAtoms.toList ++ segment.interiorAtoms ++
          segment.highestAtoms.toList by rfl]
      rw [hinterior]
      simp only [List.append_nil, List.length_append, Finset.length_toList]
      rw [show segment.lowestAtoms = M.atomsAtEdgeSide edge .top by
          simp only [lowestAtoms, hfirst],
        show segment.highestAtoms = M.atomsAtEdgeSide edge .bottom by
          simp only [highestAtoms, hlast], hlow, hhigh]
      simp [hform]
  | nonemptyEnd status =>
      have hcard := hpath.nonemptyEndArity edge status hform
      rcases Finset.card_eq_one.mp hcard with ⟨port, hports⟩
      have htop := atomsAtEdgeSide_eq_ite_of_ports_eq_singleton
        (M := M) hports .top
      have hbottom := atomsAtEdgeSide_eq_ite_of_ports_eq_singleton
        (M := M) hports .bottom
      right
      rw [card_bondsInSegment_eq_filter_length]
      rw [show segment.edges = [edge] by rfl]
      cases hside : M.portSide port <;>
        rw [show segment.atomsLowToHigh =
          segment.lowestAtoms.toList ++ segment.interiorAtoms ++
            segment.highestAtoms.toList by rfl, hinterior]
      all_goals
        simp only [List.append_nil, List.length_append, Finset.length_toList]
        rw [show segment.lowestAtoms = M.atomsAtEdgeSide edge .top by
            simp only [lowestAtoms, hfirst],
          show segment.highestAtoms = M.atomsAtEdgeSide edge .bottom by
            simp only [highestAtoms, hlast], htop, hbottom]
        simp [hform, hside]
  | emptyEnd =>
      have htop := atomsAtEdgeSide_eq_empty_of_emptyEnd hpath hform .top
      have hbottom := atomsAtEdgeSide_eq_empty_of_emptyEnd hpath hform .bottom
      left
      rw [show segment.atomsLowToHigh =
        segment.lowestAtoms.toList ++ segment.interiorAtoms ++
          segment.highestAtoms.toList by rfl, hinterior]
      rw [show segment.lowestAtoms = M.atomsAtEdgeSide edge .top by
          simp only [lowestAtoms, hfirst],
        show segment.highestAtoms = M.atomsAtEdgeSide edge .bottom by
          simp only [highestAtoms, hlast], htop, hbottom]
      simp

private theorem atomsLowToHigh_empty_or_card_bonds_add_one
    (hpath : M.LinePathWellFormed) (segment : M.OvSegment) :
    segment.atomsLowToHigh = [] ∨
      segment.bondsInSegment.card + 1 = segment.atomsLowToHigh.length := by
  classical
  rcases hedges : segment.edges with _ | ⟨first, tail⟩
  · exact False.elim (segment.nonempty hedges)
  · cases tail with
    | nil =>
        cases segment with
        | mk edges nonempty nodup chain =>
            simp only at hedges
            subst edges
            exact atomsLowToHigh_singleton hpath first
    | cons second rest =>
        have hchain : M.OSerialNext first second ∧
            (second :: rest).IsChain M.OSerialNext := by
          simpa only [List.isChain_cons_cons, hedges] using segment.chain
        let tailSegment : M.OvSegment :=
          { edges := second :: rest
            nonempty := by simp
            nodup := by
              have := segment.nodup
              rw [hedges] at this
              exact this.tail
            chain := hchain.2 }
        have htail := atomsLowToHigh_empty_or_card_bonds_add_one hpath tailSegment
        have htailFirst : tailSegment.firstEdge = second := rfl
        have htailLow : tailSegment.lowestAtoms = {M.oSerialAtom hchain.1} := by
          rw [lowestAtoms, htailFirst]
          exact atomsAtEdgeSide_eq_singleton_of_incidence hpath
            (M.serialAt_oSerialAtom hchain.1).2.1
        have htailNonempty : tailSegment.atomsLowToHigh ≠ [] := by
          rw [show tailSegment.atomsLowToHigh =
            tailSegment.lowestAtoms.toList ++ tailSegment.interiorAtoms ++
              tailSegment.highestAtoms.toList by rfl, htailLow]
          simp
        rcases htail with htailEmpty | htailCount
        · exact False.elim (htailNonempty htailEmpty)
        · have hlast : segment.lastEdge = tailSegment.lastEdge := by
            simp only [lastEdge, hedges, tailSegment, List.getLast_cons_cons]
          have hinterior : segment.interiorAtoms =
              M.oSerialAtom hchain.1 :: tailSegment.interiorAtoms := by
            simp only [interiorAtoms, hedges, tailSegment]
            congr 1
          have hhigh : segment.highestAtoms = tailSegment.highestAtoms := by
            simp only [highestAtoms, hlast]
          have horder : segment.atomsLowToHigh =
              segment.lowestAtoms.toList ++ tailSegment.atomsLowToHigh := by
            rw [show segment.atomsLowToHigh =
                segment.lowestAtoms.toList ++ segment.interiorAtoms ++
                  segment.highestAtoms.toList by rfl,
              show tailSegment.atomsLowToHigh =
                tailSegment.lowestAtoms.toList ++ tailSegment.interiorAtoms ++
                  tailSegment.highestAtoms.toList by rfl,
              hinterior, hhigh, htailLow]
            simp
          by_cases hbond : M.edgeForm first = .bond
          · have hfirst : segment.firstEdge = first := by
              simp only [firstEdge, hedges, List.head_cons]
            have hlow : segment.lowestAtoms =
                {M.portAtom (hpath.bondOrientation.portOnSide
                  (⟨first, hbond⟩ : M.BondEdge) .top)} := by
              rw [lowestAtoms, hfirst]
              exact atomsAtEdgeSide_eq_singleton_of_bond hpath
                (⟨first, hbond⟩ : M.BondEdge) .top
            right
            rw [card_bondsInSegment_eq_filter_length] at htailCount
            rw [card_bondsInSegment_eq_filter_length]
            rw [hedges]
            change (List.filter (fun edge => decide (M.edgeForm edge = .bond))
              (first :: second :: rest)).length + 1 = _
            rw [horder, hlow]
            simp only [Finset.toList_singleton, List.singleton_append,
              List.length_cons]
            simpa [hbond, tailSegment, Nat.add_assoc, Nat.add_comm,
              Nat.add_left_comm] using htailCount
          · have hfirst : segment.firstEdge = first := by
              simp only [firstEdge, hedges, List.head_cons]
            have hlow : segment.lowestAtoms = ∅ := by
              rw [lowestAtoms, hfirst]
              exact atomsAtEdgeSide_top_eq_empty_of_not_bond_of_bottom_incidence
                hpath hbond (M.serialAt_oSerialAtom hchain.1).1
            right
            rw [card_bondsInSegment_eq_filter_length] at htailCount
            rw [card_bondsInSegment_eq_filter_length]
            rw [hedges]
            change (List.filter (fun edge => decide (M.edgeForm edge = .bond))
              (first :: second :: rest)).length + 1 = _
            rw [horder, hlow]
            simpa [hbond, tailSegment] using htailCount
termination_by segment.edges.length
decreasing_by simp [hedges]

private theorem atomsLowToHigh_singleton_isChain
    (hpath : M.LinePathWellFormed) (edge : M.Edge) :
    (OvSegment.singleton M edge).atomsLowToHigh.IsChain M.Precedes := by
  classical
  let segment := OvSegment.singleton M edge
  have hfirst : segment.firstEdge = edge := rfl
  have hlast : segment.lastEdge = edge := rfl
  have hinterior : segment.interiorAtoms = [] := rfl
  cases hform : M.edgeForm edge with
  | bond =>
      let bond : M.BondEdge := ⟨edge, hform⟩
      have hlow := atomsAtEdgeSide_eq_singleton_of_bond hpath bond .top
      have hhigh := atomsAtEdgeSide_eq_singleton_of_bond hpath bond .bottom
      have hprec : M.Precedes (hpath.bondOrientation.childAtom bond)
          (hpath.bondOrientation.parentAtom bond) :=
        M.precedes_of_parent
          ⟨bond.1, hpath.bondOrientation.parentVia_endpoints bond⟩
      rw [show segment.atomsLowToHigh =
        segment.lowestAtoms.toList ++ segment.interiorAtoms ++
          segment.highestAtoms.toList by rfl, hinterior]
      rw [show segment.lowestAtoms = M.atomsAtEdgeSide edge .top by
          simp only [lowestAtoms, hfirst],
        show segment.highestAtoms = M.atomsAtEdgeSide edge .bottom by
          simp only [highestAtoms, hlast], hlow, hhigh]
      simp only [Finset.toList_singleton, List.append_nil, List.singleton_append]
      exact List.isChain_cons_cons.mpr ⟨hprec, by
        exact List.isChain_singleton _⟩
  | nonemptyEnd status =>
      have hcard := hpath.nonemptyEndArity edge status hform
      rcases Finset.card_eq_one.mp hcard with ⟨port, hports⟩
      have htop := atomsAtEdgeSide_eq_ite_of_ports_eq_singleton
        (M := M) hports .top
      have hbottom := atomsAtEdgeSide_eq_ite_of_ports_eq_singleton
        (M := M) hports .bottom
      rw [show segment.atomsLowToHigh =
        segment.lowestAtoms.toList ++ segment.interiorAtoms ++
          segment.highestAtoms.toList by rfl, hinterior]
      rw [show segment.lowestAtoms = M.atomsAtEdgeSide edge .top by
          simp only [lowestAtoms, hfirst],
        show segment.highestAtoms = M.atomsAtEdgeSide edge .bottom by
          simp only [highestAtoms, hlast], htop, hbottom]
      cases hside : M.portSide port <;> simp
  | emptyEnd =>
      have htop := atomsAtEdgeSide_eq_empty_of_emptyEnd hpath hform .top
      have hbottom := atomsAtEdgeSide_eq_empty_of_emptyEnd hpath hform .bottom
      rw [show segment.atomsLowToHigh =
        segment.lowestAtoms.toList ++ segment.interiorAtoms ++
          segment.highestAtoms.toList by rfl, hinterior]
      rw [show segment.lowestAtoms = M.atomsAtEdgeSide edge .top by
          simp only [lowestAtoms, hfirst],
        show segment.highestAtoms = M.atomsAtEdgeSide edge .bottom by
          simp only [highestAtoms, hlast], htop, hbottom]
      simp

private theorem atomsLowToHigh_isChain (hpath : M.LinePathWellFormed)
    (segment : M.OvSegment) :
    segment.atomsLowToHigh.IsChain M.Precedes := by
  classical
  rcases hedges : segment.edges with _ | ⟨first, tail⟩
  · exact False.elim (segment.nonempty hedges)
  · cases tail with
    | nil =>
        cases segment with
        | mk edges nonempty nodup chain =>
            simp only at hedges
            subst edges
            exact atomsLowToHigh_singleton_isChain hpath first
    | cons second rest =>
        have hchain : M.OSerialNext first second ∧
            (second :: rest).IsChain M.OSerialNext := by
          simpa only [List.isChain_cons_cons, hedges] using segment.chain
        let tailSegment : M.OvSegment :=
          { edges := second :: rest
            nonempty := by simp
            nodup := by
              have := segment.nodup
              rw [hedges] at this
              exact this.tail
            chain := hchain.2 }
        have htailChain := atomsLowToHigh_isChain hpath tailSegment
        have htailFirst : tailSegment.firstEdge = second := rfl
        have htailLow : tailSegment.lowestAtoms = {M.oSerialAtom hchain.1} := by
          rw [lowestAtoms, htailFirst]
          exact atomsAtEdgeSide_eq_singleton_of_incidence hpath
            (M.serialAt_oSerialAtom hchain.1).2.1
        have htailOrder : tailSegment.atomsLowToHigh =
            M.oSerialAtom hchain.1 ::
              (tailSegment.interiorAtoms ++ tailSegment.highestAtoms.toList) := by
          rw [show tailSegment.atomsLowToHigh =
            tailSegment.lowestAtoms.toList ++ tailSegment.interiorAtoms ++
              tailSegment.highestAtoms.toList by rfl, htailLow]
          simp
        have hlast : segment.lastEdge = tailSegment.lastEdge := by
          simp only [lastEdge, hedges, tailSegment, List.getLast_cons_cons]
        have hinterior : segment.interiorAtoms =
            M.oSerialAtom hchain.1 :: tailSegment.interiorAtoms := by
          simp only [interiorAtoms, hedges, tailSegment]
          congr 1
        have hhigh : segment.highestAtoms = tailSegment.highestAtoms := by
          simp only [highestAtoms, hlast]
        have horder : segment.atomsLowToHigh =
            segment.lowestAtoms.toList ++ tailSegment.atomsLowToHigh := by
          rw [show segment.atomsLowToHigh =
              segment.lowestAtoms.toList ++ segment.interiorAtoms ++
                segment.highestAtoms.toList by rfl,
            hinterior, hhigh, htailOrder]
          simp
        by_cases hbond : M.edgeForm first = .bond
        · let bond : M.BondEdge := ⟨first, hbond⟩
          have hfirst : segment.firstEdge = first := by
            simp only [firstEdge, hedges, List.head_cons]
          have hlow : segment.lowestAtoms =
              {hpath.bondOrientation.childAtom bond} := by
            rw [lowestAtoms, hfirst]
            exact atomsAtEdgeSide_eq_singleton_of_bond hpath bond .top
          have hparent : M.portAtom
              (hpath.bondOrientation.portOnSide bond .bottom) =
                M.oSerialAtom hchain.1 := by
            exact hpath.eq_atom_of_edgeAtAtomOnSide
              ((M.edgeAtAtomOnSide_iff _ _ _).mpr
                ⟨hpath.bondOrientation.portOnSide bond .bottom, rfl,
                  hpath.bondOrientation.portSide_portOnSide bond .bottom,
                  hpath.bondOrientation.portEdge_portOnSide bond .bottom⟩)
              (M.serialAt_oSerialAtom hchain.1).1
          have hprec : M.Precedes (hpath.bondOrientation.childAtom bond)
              (M.oSerialAtom hchain.1) := by
            rw [← hparent]
            exact M.precedes_of_parent
              ⟨bond.1, hpath.bondOrientation.parentVia_endpoints bond⟩
          rw [horder, hlow, htailOrder]
          simp only [Finset.toList_singleton, List.singleton_append]
          rw [htailOrder] at htailChain
          exact List.isChain_cons_cons.mpr ⟨hprec, htailChain⟩
        · have hfirst : segment.firstEdge = first := by
            simp only [firstEdge, hedges, List.head_cons]
          have hlow : segment.lowestAtoms = ∅ := by
            rw [lowestAtoms, hfirst]
            exact atomsAtEdgeSide_top_eq_empty_of_not_bond_of_bottom_incidence
              hpath hbond (M.serialAt_oSerialAtom hchain.1).1
          rw [horder, hlow]
          simpa using htailChain
termination_by segment.edges.length
decreasing_by simp [hedges]

/-- The bottom-to-top atom order is repetition-free.  Line-path structure
orders adjacent entries by actual parent bonds, and parent acyclicity excludes
a repeated atom. -/
theorem atomsLowToHigh_nodup (hpath : M.LinePathWellFormed)
    (hacyclic : M.ParentAcyclic) (segment : M.OvSegment) :
    segment.atomsLowToHigh.Nodup := by
  letI : Trans M.Precedes M.Precedes M.Precedes := ⟨Precedes.trans M⟩
  letI : Std.Irrefl M.Precedes := ⟨hacyclic.precedes_irrefl⟩
  exact (atomsLowToHigh_isChain hpath segment).pairwise.nodup

/-- The low-to-high atom order has exactly the segment's finite atom carrier. -/
@[simp] theorem atomsLowToHigh_toFinset (segment : M.OvSegment) :
    segment.atomsLowToHigh.toFinset = segment.atomsFinset := by
  classical
  simp [atomsLowToHigh, atomsFinset]

private theorem mem_atomsFinset_iff_exists_port_edge_mem
    (hpath : M.LinePathWellFormed) (segment : M.OvSegment) (atom : M.Atom) :
    atom ∈ segment.atomsFinset ↔
      ∃ port : M.Port,
        M.portAtom port = atom ∧ M.portEdge port ∈ segment.edges := by
  classical
  rcases hedges : segment.edges with _ | ⟨first, tail⟩
  · exact False.elim (segment.nonempty hedges)
  · cases tail with
    | nil =>
        have hfirst : segment.firstEdge = first := by
          simp only [firstEdge, hedges, List.head_cons]
        have hlast : segment.lastEdge = first := by
          simp only [lastEdge, hedges]
          change first = first
          rfl
        have hinterior : segment.interiorAtoms = [] := by
          simp only [interiorAtoms, hedges]
          change ([] : List M.Atom) = []
          rfl
        have hatoms : segment.atomsFinset =
            M.atomsAtEdgeSide first .top ∪
              M.atomsAtEdgeSide first .bottom := by
          rw [show segment.atomsFinset =
              segment.lowestAtoms ∪ segment.interiorAtoms.toFinset ∪
                segment.highestAtoms by rfl,
            lowestAtoms, highestAtoms, hfirst, hlast, hinterior]
          simp
        rw [hatoms, Finset.mem_union]
        constructor
        · intro hmem
          rcases hmem with htop | hbottom
          · rcases (M.edgeAtAtomOnSide_iff atom .top first).mp
                ((M.mem_atomsAtEdgeSide first .top atom).mp htop) with
              ⟨port, hportAtom, _, hportEdge⟩
            exact ⟨port, hportAtom, by simp [hportEdge]⟩
          · rcases (M.edgeAtAtomOnSide_iff atom .bottom first).mp
                ((M.mem_atomsAtEdgeSide first .bottom atom).mp hbottom) with
              ⟨port, hportAtom, _, hportEdge⟩
            exact ⟨port, hportAtom, by simp [hportEdge]⟩
        · rintro ⟨port, hportAtom, hportEdge⟩
          have hedge : M.portEdge port = first := by
            simpa only [hedges, List.mem_singleton] using hportEdge
          cases hside : M.portSide port with
          | bottom =>
              exact Or.inr ((M.mem_atomsAtEdgeSide first .bottom atom).mpr
                ((M.edgeAtAtomOnSide_iff atom .bottom first).mpr
                  ⟨port, hportAtom, hside, hedge⟩))
          | top =>
              exact Or.inl ((M.mem_atomsAtEdgeSide first .top atom).mpr
                ((M.edgeAtAtomOnSide_iff atom .top first).mpr
                  ⟨port, hportAtom, hside, hedge⟩))
    | cons second rest =>
        have hchain : M.OSerialNext first second ∧
            (second :: rest).IsChain M.OSerialNext := by
          simpa only [List.isChain_cons_cons, hedges] using segment.chain
        let tailSegment : M.OvSegment :=
          { edges := second :: rest
            nonempty := by simp
            nodup := by
              have := segment.nodup
              rw [hedges] at this
              exact this.tail
            chain := hchain.2 }
        have ih := mem_atomsFinset_iff_exists_port_edge_mem hpath tailSegment atom
        have htailFirst : tailSegment.firstEdge = second := rfl
        have htailLow : tailSegment.lowestAtoms = {M.oSerialAtom hchain.1} := by
          rw [lowestAtoms, htailFirst]
          exact atomsAtEdgeSide_eq_singleton_of_incidence hpath
            (M.serialAt_oSerialAtom hchain.1).2.1
        have hlast : segment.lastEdge = tailSegment.lastEdge := by
          simp only [lastEdge, hedges, tailSegment, List.getLast_cons_cons]
        have hinterior : segment.interiorAtoms =
            M.oSerialAtom hchain.1 :: tailSegment.interiorAtoms := by
          simp only [interiorAtoms, hedges, tailSegment]
          congr 1
        have hhigh : segment.highestAtoms = tailSegment.highestAtoms := by
          simp only [highestAtoms, hlast]
        have hatoms : segment.atomsFinset =
            segment.lowestAtoms ∪ tailSegment.atomsFinset := by
          rw [show segment.atomsFinset =
              segment.lowestAtoms ∪ segment.interiorAtoms.toFinset ∪
                segment.highestAtoms by rfl,
            show tailSegment.atomsFinset =
              tailSegment.lowestAtoms ∪ tailSegment.interiorAtoms.toFinset ∪
                tailSegment.highestAtoms by rfl,
            hinterior, hhigh, htailLow]
          ext candidate
          simp [Finset.union_assoc]
        rw [hatoms, Finset.mem_union]
        constructor
        · intro hmem
          rcases hmem with hlow | htail
          · have hfirst : segment.firstEdge = first := by
              simp only [firstEdge, hedges, List.head_cons]
            rw [lowestAtoms, hfirst, M.mem_atomsAtEdgeSide] at hlow
            rcases (M.edgeAtAtomOnSide_iff atom .top first).mp hlow with
              ⟨port, hportAtom, _, hportEdge⟩
            exact ⟨port, hportAtom, by simp [hportEdge]⟩
          · rcases ih.mp htail with ⟨port, hportAtom, hportEdge⟩
            exact ⟨port, hportAtom, List.mem_cons_of_mem first hportEdge⟩
        · rintro ⟨port, hportAtom, hportEdge⟩
          rw [List.mem_cons] at hportEdge
          rcases hportEdge with hfirstEdge | htailEdge
          · cases hside : M.portSide port with
            | top =>
                apply Or.inl
                have hfirst : segment.firstEdge = first := by
                  simp only [firstEdge, hedges, List.head_cons]
                rw [lowestAtoms, hfirst, M.mem_atomsAtEdgeSide]
                exact (M.edgeAtAtomOnSide_iff atom .top first).mpr
                  ⟨port, hportAtom, hside, hfirstEdge⟩
            | bottom =>
                apply Or.inr
                apply ih.mpr
                let serialAtom := M.oSerialAtom hchain.1
                have hatom : M.portAtom port = serialAtom := by
                  exact hpath.eq_atom_of_edgeAtAtomOnSide
                    ((M.edgeAtAtomOnSide_iff _ _ _).mpr
                      ⟨port, rfl, hside, hfirstEdge⟩)
                    (M.serialAt_oSerialAtom hchain.1).1
                rcases (M.edgeAtAtomOnSide_iff serialAtom .top second).mp
                    (M.serialAt_oSerialAtom hchain.1).2.1 with
                  ⟨nextPort, hnextAtom, _, hnextEdge⟩
                exact ⟨nextPort, hnextAtom.trans (hatom.symm.trans hportAtom),
                  by simp [tailSegment, hnextEdge]⟩
          · exact Or.inr (ih.mpr ⟨port, hportAtom, htailEdge⟩)
termination_by segment.edges.length
decreasing_by simp [hedges]

/-- On a maximal oriented representative, the ordered atom carrier is the
actual incidence-defined atom carrier of its maximal edge class. -/
theorem atomsFinset_eq_segmentAtoms (hpath : M.LinePathWellFormed)
    (segment : M.OvSegment) (hmax : segment.IsMaximal) :
    segment.atomsFinset = M.segmentAtoms segment.firstEdge := by
  classical
  ext atom
  rw [mem_atomsFinset_iff_exists_port_edge_mem hpath,
    M.mem_segmentAtoms]
  constructor
  · rintro ⟨port, hportAtom, hportEdge⟩
    exact ⟨port, hportAtom,
      segment.sameMaximalOvSegment_firstEdge_of_mem hportEdge⟩
  · rintro ⟨port, hportAtom, hsame⟩
    refine ⟨port, hportAtom, ?_⟩
    have hmem : M.portEdge port ∈
        M.maximalOvSegmentEdges segment.firstEdge :=
      (M.mem_maximalOvSegmentEdges _ _).mpr hsame
    rw [← hmax.edges_toFinset_eq_maximalOvSegmentEdges hpath] at hmem
    simpa using hmem

/-- A nonempty maximal ov-segment is a path: its number of actual bond
identities plus one equals its number of actual incident atoms. -/
theorem card_bondsInSegment_add_one
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (segment : M.OvSegment) (hmax : segment.IsMaximal)
    (hnonempty : (M.segmentAtoms segment.firstEdge).Nonempty) :
    segment.bondsInSegment.card + 1 =
      (M.segmentAtoms segment.firstEdge).card := by
  classical
  have hcarrier := atomsFinset_eq_segmentAtoms hpath segment hmax
  have horderNonempty : segment.atomsLowToHigh ≠ [] := by
    intro hempty
    have hemptyFinset : segment.atomsFinset = ∅ := by
      rw [← segment.atomsLowToHigh_toFinset, hempty]
      simp
    rw [hcarrier] at hemptyFinset
    rcases hnonempty with ⟨atom, hatom⟩
    rw [hemptyFinset] at hatom
    simp at hatom
  have hcount := atomsLowToHigh_empty_or_card_bonds_add_one hpath segment
  rcases hcount with hempty | hcount
  · exact False.elim (horderNonempty hempty)
  · calc
      segment.bondsInSegment.card + 1 = segment.atomsLowToHigh.length := hcount
      _ = segment.atomsLowToHigh.toFinset.card :=
        (List.toFinset_card_of_nodup
          (atomsLowToHigh_nodup hpath hacyclic segment)).symm
      _ = segment.atomsFinset.card := by rw [segment.atomsLowToHigh_toFinset]
      _ = (M.segmentAtoms segment.firstEdge).card := congrArg Finset.card hcarrier

end OvSegment

end RawIncidence
end Boltzmann.Molecule
