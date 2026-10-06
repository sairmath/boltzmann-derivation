module

public import Boltzmann.Molecule.Cutting.ToyCutLineCarrier
public import Boltzmann.Molecule.LinePathFromTraversalAlternatives
public import Boltzmann.Molecule.LineTraversalBoundaryEnds
public import Boltzmann.Molecule.LineTraversalIncidenceCoverage
public import Boltzmann.Molecule.LineTraversalTransport

/-!
# Complete paths on the actual serial-component carrier

Local oriented edge arities, total and unique serial pairing, and the
original acyclic parent relation suffice to build complete paths. No
ownership-fiber path or endpoint uniqueness is assumed. The result uses
the actual edge quotient of `ToyCutLineCarrier`, retaining empty edges.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

noncomputable section

variable (M : RawIncidence) (orientation : M.BondOrientationWellFormed)
  (oneArity : M.NonemptyEndsHaveOnePort) (emptyArity : M.EmptyEndsHaveNoPorts)
  (acyclic : M.ParentAcyclic)

include oneArity emptyArity in
private theorem end_port_card (edge : M.Edge) (notBond : M.edgeForm edge ≠ .bond) :
    (M.portsOfEdge edge).card ≤ 1 := by
  cases form : M.edgeForm edge with
  | bond => exact False.elim (notBond form)
  | nonemptyEnd status => exact (oneArity edge status form).le
  | emptyEnd => rw [emptyArity edge form]; omega

include orientation oneArity emptyArity in
private theorem side_port_card (edge : M.Edge) (side : Side) :
    (M.portsOfEdgeOnSide edge side).card ≤ 1 := by
  by_cases bond : M.edgeForm edge = .bond
  · cases side with
    | bottom => exact (orientation.bottomPort_card edge bond).le
    | top => exact (orientation.topPort_card edge bond).le
  · exact (Finset.card_le_card (Finset.filter_subset _ _)).trans
      (end_port_card M oneArity emptyArity edge bond)

include orientation oneArity emptyArity in
private theorem same_side_port {edge : M.Edge} {side : Side} {p q : M.Port}
    (pe : M.portEdge p = edge) (ps : M.portSide p = side)
    (qe : M.portEdge q = edge) (qs : M.portSide q = side) : p = q :=
  Finset.card_le_one.mp (side_port_card M orientation oneArity emptyArity edge side)
    p ((M.mem_portsOfEdgeOnSide edge side p).mpr ⟨pe, ps⟩)
    q ((M.mem_portsOfEdgeOnSide edge side q).mpr ⟨qe, qs⟩)

include oneArity emptyArity in
private theorem opposite_nonbond_false {edge : M.Edge} {a b : M.Atom}
    (notBond : M.edgeForm edge ≠ .bond)
    (bottom : M.EdgeAtAtomOnSide a .bottom edge)
    (top : M.EdgeAtAtomOnSide b .top edge) : False := by
  obtain ⟨p, _, ps, pe⟩ := (M.edgeAtAtomOnSide_iff _ _ _).mp bottom
  obtain ⟨q, _, qs, qe⟩ := (M.edgeAtAtomOnSide_iff _ _ _).mp top
  have same := Finset.card_le_one.mp (end_port_card M oneArity emptyArity edge notBond)
    p ((M.mem_portsOfEdge edge p).mpr pe) q ((M.mem_portsOfEdge edge q).mpr qe)
  have sides := ps.symm.trans ((congrArg M.portSide same).trans qs)
  cases sides

include emptyArity in
private theorem boundary_bottom {edge : M.Edge} {a : M.Atom}
    (notBond : M.edgeForm edge ≠ .bond) (inc : M.EdgeAtAtomOnSide a .bottom edge) :
    M.IsBottomEnd edge ∧ M.edgeForm edge ≠ .emptyEnd := by
  have notEmpty := M.edgeForm_ne_emptyEnd_of_edgeAtAtomOnSide emptyArity inc
  refine ⟨?_, notEmpty⟩
  rw [M.isBottomEnd_iff]
  refine ⟨?_, Or.inr ?_⟩
  · cases form : M.edgeForm edge with
    | bond => exact False.elim (notBond form)
    | emptyEnd => exact False.elim (notEmpty form)
    | nonemptyEnd status => cases status <;> simp [form]
  · obtain ⟨p, _, ps, pe⟩ := (M.edgeAtAtomOnSide_iff _ _ _).mp inc
    exact ⟨p, (M.mem_portsOfEdge edge p).mpr pe, ps⟩

include emptyArity in
private theorem boundary_top {edge : M.Edge} {a : M.Atom}
    (notBond : M.edgeForm edge ≠ .bond) (inc : M.EdgeAtAtomOnSide a .top edge) :
    M.IsTopEnd edge ∧ M.edgeForm edge ≠ .emptyEnd := by
  have notEmpty := M.edgeForm_ne_emptyEnd_of_edgeAtAtomOnSide emptyArity inc
  refine ⟨?_, notEmpty⟩
  rw [M.isTopEnd_iff]
  refine ⟨?_, Or.inr ?_⟩
  · cases form : M.edgeForm edge with
    | bond => exact False.elim (notBond form)
    | emptyEnd => exact False.elim (notEmpty form)
    | nonemptyEnd status => cases status <;> simp [form]
  · obtain ⟨p, _, ps, pe⟩ := (M.edgeAtAtomOnSide_iff _ _ _).mp inc
    exact ⟨p, (M.mem_portsOfEdge edge p).mpr pe, ps⟩

include orientation oneArity emptyArity in
private theorem walk_port_atom_mem {incoming top : M.Edge} {start : M.Atom}
    (walk : M.LineTraversal incoming start top) (topNotBond : M.edgeForm top ≠ .bond) :
    ∀ p : M.Port, M.portEdge p ∈ walk.edges →
      (M.portSide p = .bottom ∨ M.portEdge p ≠ incoming) → M.portAtom p ∈ walk.atoms := by
  induction walk with
  | @finish incoming top atom serial =>
      intro p member guard
      simp only [LineTraversal.edges, List.mem_cons, List.not_mem_nil, or_false] at member
      obtain ⟨pb, pba, pbs, pbe⟩ := (M.edgeAtAtomOnSide_iff _ _ _).mp serial.1
      obtain ⟨pt, pta, pts, pte⟩ := (M.edgeAtAtomOnSide_iff _ _ _).mp serial.2.1
      by_cases eq : M.portEdge p = incoming
      · have side : M.portSide p = .bottom := guard.resolve_right (not_not.mpr eq)
        have same := same_side_port M orientation oneArity emptyArity eq side pbe pbs
        simp only [LineTraversal.atoms, List.mem_singleton]
        exact (congrArg M.portAtom same).trans pba
      · have eqtop : M.portEdge p = top := member.resolve_left eq
        have same := Finset.card_le_one.mp (end_port_card M oneArity emptyArity top topNotBond)
          p ((M.mem_portsOfEdge top p).mpr eqtop) pt ((M.mem_portsOfEdge top pt).mpr pte)
        simp only [LineTraversal.atoms, List.mem_singleton]
        exact (congrArg M.portAtom same).trans pta
  | @step incoming bond top child parent serial via rest ih =>
      intro p member guard
      simp only [LineTraversal.edges, List.mem_cons] at member
      simp only [LineTraversal.atoms, List.mem_cons]
      by_cases eq : M.portEdge p = incoming
      · obtain ⟨pb, pba, pbs, pbe⟩ := (M.edgeAtAtomOnSide_iff _ _ _).mp serial.1
        have side : M.portSide p = .bottom := guard.resolve_right (not_not.mpr eq)
        have same := same_side_port M orientation oneArity emptyArity eq side pbe pbs
        exact Or.inl ((congrArg M.portAtom same).trans pba)
      · have tail := member.resolve_left eq
        by_cases side : M.portSide p = .bottom
        · exact Or.inr (ih topNotBond p tail (Or.inl side))
        · have sideTop : M.portSide p = .top := by cases h : M.portSide p <;> simp_all
          by_cases eqbond : M.portEdge p = bond
          · obtain ⟨pt, pta, pts, pte⟩ := (M.edgeAtAtomOnSide_iff _ _ _).mp via.2.2
            have same := same_side_port M orientation oneArity emptyArity eqbond sideTop pte pts
            exact Or.inl ((congrArg M.portAtom same).trans pta)
          · exact Or.inr (ih topNotBond p tail (Or.inr eqbond))

include acyclic in
private theorem child_not_in_tail {bond top : M.Edge} {child parent : M.Atom}
    (via : M.ParentVia bond parent child) (rest : M.LineTraversal bond parent top) :
    child ∉ rest.atoms := by
  intro member
  have ancestor := rest.isAncestor_start_of_mem_atoms member
  rcases (M.isAncestor_iff_eq_or_precedes _ _).mp ancestor with eq | before
  · exact acyclic.parent_ne ⟨bond, via⟩ eq
  · exact acyclic.precedes_asymm (M.precedes_of_parent ⟨bond, via⟩) before

include orientation oneArity emptyArity acyclic in
private theorem walk_nodup {incoming top : M.Edge} {start : M.Atom}
    (walk : M.LineTraversal incoming start top) (topNotBond : M.edgeForm top ≠ .bond) :
    walk.edges.Nodup ∧ walk.atoms.Nodup := by
  induction walk with
  | @finish incoming top atom serial =>
      have ne : incoming ≠ top := by
        intro eq
        exact opposite_nonbond_false M oneArity emptyArity topNotBond (eq ▸ serial.1) serial.2.1
      simp [ne]
  | @step incoming bond top child parent serial via rest ih =>
      have tail := ih topNotBond
      have childNot := child_not_in_tail M acyclic via rest
      have edgeNot : incoming ∉ rest.edges := by
        intro member
        obtain ⟨p, pa, ps, pe⟩ := (M.edgeAtAtomOnSide_iff _ _ _).mp serial.1
        have atomMember := walk_port_atom_mem M orientation oneArity emptyArity rest topNotBond
          p (pe.symm ▸ member) (Or.inl ps)
        exact childNot (pa ▸ atomMember)
      exact ⟨List.nodup_cons.mpr ⟨edgeNot, tail.1⟩, List.nodup_cons.mpr ⟨childNot, tail.2⟩⟩

variable
  (bottomSerial : ∀ a e, M.EdgeAtAtomOnSide a .bottom e → ∃ f, M.SerialAt a e f)
  (topSerial : ∀ a e, M.EdgeAtAtomOnSide a .top e → ∃ f, M.SerialAt a f e)

include orientation acyclic bottomSerial in
private theorem walk_to_top : ∀ (a : M.Atom) (incoming : M.Edge),
    M.EdgeAtAtomOnSide a .bottom incoming →
      ∃ (top : M.Edge) (_walk : M.LineTraversal incoming a top), M.edgeForm top ≠ .bond := by
  intro a
  induction a using acyclic.wellFounded_parent.induction with
  | h a ih =>
      intro incoming inc
      obtain ⟨next, serial⟩ := bottomSerial a incoming inc
      by_cases bond : M.edgeForm next = .bond
      · let parent := orientation.parentAtom ⟨next, bond⟩
        have via : M.ParentVia next parent a :=
          ⟨bond, (orientation.parentVia_endpoints ⟨next, bond⟩).2.1, serial.2.1⟩
        obtain ⟨top, rest, notBond⟩ := ih parent ⟨next, via⟩ next via.2.1
        exact ⟨top, .step serial via rest, notBond⟩
      · exact ⟨next, .finish serial, bond⟩

include orientation acyclic topSerial in
private theorem extend_to_bottom : ∀ (a : M.Atom) {incoming top : M.Edge}
    (walk : M.LineTraversal incoming a top),
    ∃ (lower : M.Edge) (start : M.Atom) (full : M.LineTraversal lower start top),
      M.edgeForm lower ≠ .bond ∧ walk.edges ⊆ full.edges := by
  intro a
  induction a using acyclic.wellFounded_child.induction with
  | h a ih =>
      intro incoming top walk
      by_cases bond : M.edgeForm incoming = .bond
      · let child := orientation.childAtom ⟨incoming, bond⟩
        have via : M.ParentVia incoming a child :=
          ⟨bond, walk.edgeAtAtomOnSide_incoming,
            (orientation.parentVia_endpoints ⟨incoming, bond⟩).2.2⟩
        obtain ⟨lower, serial⟩ := topSerial child incoming via.2.2
        let longer : M.LineTraversal lower child top := .step serial via walk
        obtain ⟨first, start, full, notBond, subset⟩ := ih child ⟨incoming, via⟩ longer
        refine ⟨first, start, full, notBond, ?_⟩
        intro e he
        exact subset (List.mem_cons_of_mem _ he)
      · exact ⟨incoming, a, walk, bond, List.Subset.refl _⟩

include orientation acyclic bottomSerial topSerial in
private theorem full_walk_through_serial {a : M.Atom} {incoming next : M.Edge}
    (serial : M.SerialAt a incoming next) :
    ∃ (lower top : M.Edge) (start : M.Atom) (walk : M.LineTraversal lower start top),
      M.edgeForm lower ≠ .bond ∧ M.edgeForm top ≠ .bond ∧
      incoming ∈ walk.edges ∧ next ∈ walk.edges := by
  have initial : ∃ (top : M.Edge) (walk : M.LineTraversal incoming a top),
      M.edgeForm top ≠ .bond ∧ next ∈ walk.edges := by
    by_cases bond : M.edgeForm next = .bond
    · let parent := orientation.parentAtom ⟨next, bond⟩
      have via : M.ParentVia next parent a :=
        ⟨bond, (orientation.parentVia_endpoints ⟨next, bond⟩).2.1, serial.2.1⟩
      obtain ⟨top, rest, notBond⟩ := walk_to_top M orientation acyclic bottomSerial parent next via.2.1
      exact ⟨top, .step serial via rest, notBond, by simp⟩
    · exact ⟨next, .finish serial, bond, by simp⟩
  obtain ⟨top, initial, notBond, nextMem⟩ := initial
  obtain ⟨lower, start, full, lowerNotBond, subset⟩ :=
    extend_to_bottom M orientation acyclic topSerial a initial
  exact ⟨lower, top, start, full, lowerNotBond, notBond,
    subset initial.incoming_mem_edges, subset nextMem⟩

variable
  (serialUnique : ∀ a e f e' f', M.SerialAt a e f → M.SerialAt a e' f' →
    M.lineOfEdge e = M.lineOfEdge e' → e = e' ∧ f = f')

include orientation oneArity emptyArity in
private theorem walk_atom_mem_of_incidence {lower top edge : M.Edge} {start atom : M.Atom}
    (walk : M.LineTraversal lower start top)
    (lowerNotBond : M.edgeForm lower ≠ .bond) (topNotBond : M.edgeForm top ≠ .bond)
    (side : Side) (inc : M.EdgeAtAtomOnSide atom side edge) (member : edge ∈ walk.edges) :
    atom ∈ walk.atoms := by
  obtain ⟨p, pa, ps, pe⟩ := (M.edgeAtAtomOnSide_iff _ _ _).mp inc
  have guard : M.portSide p = .bottom ∨ M.portEdge p ≠ lower := by
    by_cases bottom : M.portSide p = .bottom
    · exact Or.inl bottom
    · right
      intro eq
      have topSide : M.portSide p = .top := by cases h : M.portSide p <;> simp_all
      have topInc : M.EdgeAtAtomOnSide atom .top lower :=
        (M.edgeAtAtomOnSide_iff _ _ _).mpr ⟨p, pa, topSide, eq⟩
      exact opposite_nonbond_false M oneArity emptyArity lowerNotBond
        walk.edgeAtAtomOnSide_incoming topInc
  have h := walk_port_atom_mem M orientation oneArity emptyArity walk topNotBond
    p (pe.symm ▸ member) guard
  exact pa ▸ h

include orientation oneArity emptyArity serialUnique in
private theorem walk_closed_serial {lower top : M.Edge} {start atom : M.Atom}
    (walk : M.LineTraversal lower start top)
    (lowerNotBond : M.edgeForm lower ≠ .bond) (topNotBond : M.edgeForm top ≠ .bond)
    {first second : M.Edge} (serial : M.SerialAt atom first second) :
    first ∈ walk.edges ↔ second ∈ walk.edges := by
  have fromAtom (atomMem : atom ∈ walk.atoms)
      (owner : M.lineOfEdge first = M.lineOfEdge lower) :
      first ∈ walk.edges ∧ second ∈ walk.edges := by
    obtain ⟨bottom, upper, transition⟩ := walk.exists_transition_of_mem_atoms atomMem
    have recorded := walk.serialAt_of_mem_transitions transition
    have members := walk.edges_mem_of_mem_transitions transition
    have bottomOwner := walk.lineOfEdge_eq_of_mem_edges rfl members.1
    obtain ⟨eqBottom, eqUpper⟩ := serialUnique atom first second bottom upper serial recorded
      (owner.trans bottomOwner.symm)
    exact ⟨eqBottom ▸ members.1, eqUpper ▸ members.2⟩
  constructor
  · intro member
    exact (fromAtom
      (walk_atom_mem_of_incidence M orientation oneArity emptyArity walk lowerNotBond topNotBond
        .bottom serial.1 member)
      (walk.lineOfEdge_eq_of_mem_edges rfl member)).2
  · intro member
    exact (fromAtom
      (walk_atom_mem_of_incidence M orientation oneArity emptyArity walk lowerNotBond topNotBond
        .top serial.2.1 member)
      (serial.2.2.trans (walk.lineOfEdge_eq_of_mem_edges rfl member))).1

include orientation oneArity emptyArity serialUnique in
private theorem walk_membership_generated {lower top : M.Edge} {start : M.Atom}
    (walk : M.LineTraversal lower start top)
    (lowerNotBond : M.edgeForm lower ≠ .bond) (topNotBond : M.edgeForm top ≠ .bond)
    {first second : M.Edge}
    (related : Relation.EqvGen (fun e f => ∃ atom, M.SerialAt atom e f) first second) :
    first ∈ walk.edges ↔ second ∈ walk.edges := by
  induction related with
  | rel _ _ step =>
      exact walk_closed_serial M orientation oneArity emptyArity serialUnique
        walk lowerNotBond topNotBond step.choose_spec
  | refl _ => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ihFirst ihSecond => exact ihFirst.trans ihSecond

include orientation oneArity acyclic bottomSerial topSerial in
private theorem full_walk_through_nonempty_edge (edge : M.Edge)
    (nonempty : M.edgeForm edge ≠ .emptyEnd) :
    ∃ (lower top : M.Edge) (start : M.Atom) (walk : M.LineTraversal lower start top),
      M.edgeForm lower ≠ .bond ∧ M.edgeForm top ≠ .bond ∧ edge ∈ walk.edges := by
  have portExists : ∃ p : M.Port, M.portEdge p = edge := by
    cases form : M.edgeForm edge with
    | emptyEnd => exact False.elim (nonempty form)
    | bond => exact ⟨orientation.portOnSide ⟨edge, form⟩ .bottom,
        orientation.portEdge_portOnSide ⟨edge, form⟩ .bottom⟩
    | nonemptyEnd status =>
        obtain ⟨p, member⟩ := Finset.card_pos.mp (by rw [oneArity edge status form]; omega)
        exact ⟨p, (M.mem_portsOfEdge edge p).mp member⟩
  obtain ⟨p, pe⟩ := portExists
  cases side : M.portSide p with
  | bottom =>
      have inc := (M.edgeAtAtomOnSide_iff (M.portAtom p) .bottom edge).mpr ⟨p, rfl, side, pe⟩
      obtain ⟨next, serial⟩ := bottomSerial _ _ inc
      obtain ⟨lower, top, start, walk, hl, ht, he, _⟩ :=
        full_walk_through_serial M orientation acyclic bottomSerial topSerial serial
      exact ⟨lower, top, start, walk, hl, ht, he⟩
  | top =>
      have inc := (M.edgeAtAtomOnSide_iff (M.portAtom p) .top edge).mpr ⟨p, rfl, side, pe⟩
      obtain ⟨before, serial⟩ := topSerial _ _ inc
      obtain ⟨lower, top, start, walk, hl, ht, _, he⟩ :=
        full_walk_through_serial M orientation acyclic bottomSerial topSerial serial
      exact ⟨lower, top, start, walk, hl, ht, he⟩

include orientation oneArity emptyArity acyclic bottomSerial topSerial serialUnique in
/-- The actual serial-component ownership has complete original oriented
paths. The hypotheses are only local incidence laws and parent acyclicity;
no global line-path or desired coverage certificate occurs in the input. -/
theorem toyCutReline_linePathWellFormed : M.toyCutReline.LinePathWellFormed := by
  classical
  apply M.toyCutReline.linePathWellFormed_of_traversalAlternatives
    ⟨orientation.bottomPort_card, orientation.topPort_card⟩ oneArity emptyArity
  intro line
  obtain ⟨edge, edgeClass⟩ := M.toyCutLineOwner_surjective (M.toyCutLineEquivIdentity.symm line)
  have owner : M.toyCutReline.lineOfEdge edge = line := by
    change M.toyCutLineEquivIdentity (M.toyCutLineOwner edge) = line
    rw [edgeClass, Equiv.apply_symm_apply]
  by_cases empty : M.edgeForm edge = .emptyEnd
  · left
    refine ⟨edge, empty, ?_⟩
    rw [← owner]
    exact M.toyCutReline_edgesOfLine_empty emptyArity empty
  · right
    obtain ⟨lower, top, start, walk, lowerNotBond, topNotBond, edgeMem⟩ :=
      full_walk_through_nonempty_edge M orientation oneArity acyclic
        bottomSerial topSerial edge empty
    let mapped : M.toyCutReline.LineTraversal lower start top :=
      walk.mapOfLocalRelations (N := M.toyCutReline) (fun a => a) (fun e => e)
        (fun _ _ _ member => (M.toyCutReline_serialAt _ _ _).mpr
          (walk.serialAt_of_mem_transitions member))
        (fun _ _ _ _ _ _ via => via)
    have mappedEdges : mapped.edges = walk.edges := by
      simp only [mapped, LineTraversal.mapOfLocalRelations_edges]
      exact List.map_id _
    have mappedAtoms : mapped.atoms = walk.atoms := by
      simp only [mapped, LineTraversal.mapOfLocalRelations_atoms]
      exact List.map_id _
    have lowerOwner : M.toyCutReline.lineOfEdge lower = line := by
      have eq := mapped.lineOfEdge_eq_of_mem_edges rfl (mappedEdges.symm ▸ edgeMem)
      exact eq.symm.trans owner
    have lowerFacts := boundary_bottom M emptyArity lowerNotBond walk.edgeAtAtomOnSide_incoming
    have upperFacts := boundary_top M emptyArity topNotBond walk.edgeAtAtomOnSide_top_lastAtom
    have nodup := walk_nodup M orientation oneArity emptyArity acyclic walk topNotBond
    refine ⟨lower, top, start, mapped, lowerFacts.1, upperFacts.1, lowerFacts.2,
      upperFacts.2, mappedEdges.symm ▸ nodup.1, mappedAtoms.symm ▸ nodup.2, ?_⟩
    ext other
    rw [List.mem_toFinset, mappedEdges, M.toyCutReline.mem_edgesOfLine]
    constructor
    · intro member
      exact mapped.lineOfEdge_eq_of_mem_edges lowerOwner (mappedEdges.symm ▸ member)
    · intro otherOwner
      have sameClass : M.toyCutLineOwner other = M.toyCutLineOwner lower :=
        M.toyCutLineEquivIdentity.injective (otherOwner.trans lowerOwner.symm)
      have related := (M.toyCutLineOwner_eq_iff other lower).mp sameClass
      exact (walk_membership_generated M orientation oneArity emptyArity serialUnique
        walk lowerNotBond topNotBond related).mpr walk.incoming_mem_edges

end

end Boltzmann.Molecule.RawIncidence
