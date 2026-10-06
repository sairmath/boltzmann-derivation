module

public import Boltzmann.Molecule.LinePath
public import Boltzmann.Molecule.Classification

/-!
# Definition 8.1(2): the degree of an atom

Locked source: arXiv:2408.07818v3, Definition 8.1(2), printed page 68:

> "Degree. Define the degree of `n` (abbreviated deg) to be the number of
> edges at `n` that are not fixed ends (counting only bonds and free ends).
> Note that any atom has deg at most 4, and every atom has deg 4 if and only
> `M` is full."

The definition counts EDGES, not ports, and that is what is formalized here.
Under the paper's own Definition 3.1(5a)/(5b) the two counts agree, because
an atom carries four ports and no bond can join an atom to itself: the
faithfulness bridge `card_edgesAtAtom` is proved below from the arity and
acyclicity certificates rather than assumed.

Degree is the load-bearing notion for Definition 8.11's elementary types and
for every algorithm of Sections 11--13, so it is isolated here with no
dependence on layers, labels or initial links.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

namespace RawIncidence

variable {M : RawIncidence}

/-- The edges incident to an atom, as a finite set of edge identities.  A bond
counts once even though it carries two ports. -/
noncomputable def edgesAtAtom (M : RawIncidence) (a : M.Atom) : Finset M.Edge := by
  classical
  exact (M.portsAtAtom a).image M.portEdge

@[simp] theorem mem_edgesAtAtom (M : RawIncidence) (a : M.Atom) (e : M.Edge) :
    e ∈ M.edgesAtAtom a ↔ ∃ p : M.Port, M.portAtom p = a ∧ M.portEdge p = e := by
  classical
  unfold edgesAtAtom
  rw [Finset.mem_image]
  constructor
  · rintro ⟨p, hp, hEq⟩
    exact ⟨p, (M.mem_portsAtAtom a p).mp hp, hEq⟩
  · rintro ⟨p, hatom, hEq⟩
    exact ⟨p, (M.mem_portsAtAtom a p).mpr hatom, hEq⟩

/-- An edge incident to an atom on a specified side is incident to it. -/
theorem mem_edgesAtAtom_of_edgeAtAtomOnSide (M : RawIncidence) {a : M.Atom}
    {side : Side} {e : M.Edge} (h : M.EdgeAtAtomOnSide a side e) :
    e ∈ M.edgesAtAtom a := by
  rcases (M.edgeAtAtomOnSide_iff a side e).mp h with ⟨p, hatom, _, hEq⟩
  exact (M.mem_edgesAtAtom a e).mpr ⟨p, hatom, hEq⟩

/-- A fixed end at an atom, in the sense of Definition 8.1(2). -/
def IsFixedEndAt (M : RawIncidence) (a : M.Atom) (e : M.Edge) : Prop :=
  e ∈ M.edgesAtAtom a ∧ M.edgeForm e = .nonemptyEnd .fixed

/-- The edges at an atom that are not fixed ends: bonds and free ends. -/
noncomputable def nonFixedEdgesAtAtom (M : RawIncidence) (a : M.Atom) :
    Finset M.Edge := by
  classical
  exact (M.edgesAtAtom a).filter fun e => M.edgeForm e ≠ .nonemptyEnd .fixed

@[simp] theorem mem_nonFixedEdgesAtAtom (M : RawIncidence) (a : M.Atom)
    (e : M.Edge) :
    e ∈ M.nonFixedEdgesAtAtom a ↔
      e ∈ M.edgesAtAtom a ∧ M.edgeForm e ≠ .nonemptyEnd .fixed := by
  classical
  simp [nonFixedEdgesAtAtom]

/-- The fixed ends at an atom. -/
noncomputable def fixedEdgesAtAtom (M : RawIncidence) (a : M.Atom) :
    Finset M.Edge := by
  classical
  exact (M.edgesAtAtom a).filter fun e => M.edgeForm e = .nonemptyEnd .fixed

@[simp] theorem mem_fixedEdgesAtAtom (M : RawIncidence) (a : M.Atom)
    (e : M.Edge) :
    e ∈ M.fixedEdgesAtAtom a ↔ M.IsFixedEndAt a e := by
  classical
  simp [fixedEdgesAtAtom, IsFixedEndAt]

/-- **Definition 8.1(2).**  The degree of an atom is the number of edges at it
that are not fixed ends. -/
noncomputable def degree (M : RawIncidence) (a : M.Atom) : ℕ :=
  (M.nonFixedEdgesAtAtom a).card

/-- The non-fixed and fixed edges at an atom partition its incident edges. -/
theorem degree_add_card_fixedEdgesAtAtom (M : RawIncidence) (a : M.Atom) :
    M.degree a + (M.fixedEdgesAtAtom a).card = (M.edgesAtAtom a).card := by
  classical
  unfold degree nonFixedEdgesAtAtom fixedEdgesAtAtom
  rw [Nat.add_comm]
  exact Finset.card_filter_add_card_filter_not (s := M.edgesAtAtom a)
    fun e => M.edgeForm e = .nonemptyEnd .fixed

/-! ## Four edges at every atom -/

/-- Two distinct ports of one atom carry distinct edges: a bond joining an
atom to itself would make that atom its own parent, which Definition 3.1(5b)
forbids. -/
theorem portEdge_injOn_portsAtAtom (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic) (a : M.Atom) :
    Set.InjOn M.portEdge (M.portsAtAtom a) := by
  classical
  intro first hfirst second hsecond hEq
  by_contra hne
  have hfirstAtom : M.portAtom first = a := (M.mem_portsAtAtom a first).mp hfirst
  have hsecondAtom : M.portAtom second = a := (M.mem_portsAtAtom a second).mp hsecond
  have hmemFirst : first ∈ M.portsOfEdge (M.portEdge first) := by
    simp [portsOfEdge]
  have hmemSecond : second ∈ M.portsOfEdge (M.portEdge first) := by
    simp [portsOfEdge, hEq]
  have hle : 2 ≤ (M.portsOfEdge (M.portEdge first)).card := by
    have hsub : ({first, second} : Finset M.Port) ⊆
        M.portsOfEdge (M.portEdge first) := by
      intro p hp
      rcases Finset.mem_insert.mp hp with rfl | hp
      · exact hmemFirst
      · rw [Finset.mem_singleton] at hp
        subst hp
        exact hmemSecond
    calc (2 : ℕ) = ({first, second} : Finset M.Port).card := (Finset.card_pair hne).symm
      _ ≤ _ := Finset.card_le_card hsub
  -- the shared edge must be a bond
  have hform : M.edgeForm (M.portEdge first) = .bond := by
    cases hcase : M.edgeForm (M.portEdge first) with
    | bond => rfl
    | nonemptyEnd status =>
        exfalso
        have hone := hpath.nonemptyEndArity (M.portEdge first) status hcase
        omega
    | emptyEnd =>
        exfalso
        have hzero := hpath.emptyEndArity (M.portEdge first) hcase
        omega
  -- the two ports lie on opposite sides, so the atom is its own parent
  have hsides : M.portSide first ≠ M.portSide second := by
    intro hside
    apply hne
    have hcard := hpath.bondOrientation.bottomPort_card (M.portEdge first) hform
    have hcardTop := hpath.bondOrientation.topPort_card (M.portEdge first) hform
    have hmemSide : ∀ p : M.Port, M.portEdge p = M.portEdge first →
        M.portSide p = M.portSide first →
        p ∈ M.portsOfEdgeOnSide (M.portEdge first) (M.portSide first) := by
      intro p hedge hside'
      rw [M.mem_portsOfEdgeOnSide]
      exact ⟨hedge, hside'⟩
    have hfirstMem := hmemSide first rfl rfl
    have hsecondMem := hmemSide second hEq.symm hside.symm
    cases hcase : M.portSide first with
    | bottom =>
        rw [hcase] at hfirstMem hsecondMem
        have := Finset.card_eq_one_iff_existsUnique.mp hcard
        obtain ⟨u, _, huniq⟩ := this
        exact (huniq first hfirstMem).trans (huniq second hsecondMem).symm
    | top =>
        rw [hcase] at hfirstMem hsecondMem
        have := Finset.card_eq_one_iff_existsUnique.mp hcardTop
        obtain ⟨u, _, huniq⟩ := this
        exact (huniq first hfirstMem).trans (huniq second hsecondMem).symm
  have hbottomTop : ∃ pb pt : M.Port,
      M.portAtom pb = a ∧ M.portSide pb = .bottom ∧ M.portEdge pb = M.portEdge first ∧
      M.portAtom pt = a ∧ M.portSide pt = .top ∧ M.portEdge pt = M.portEdge first := by
    cases hcase : M.portSide first with
    | bottom =>
        have hsecondTop : M.portSide second = .top := by
          cases hcase2 : M.portSide second with
          | bottom => exact absurd (hcase.trans hcase2.symm) hsides
          | top => rfl
        exact ⟨first, second, hfirstAtom, hcase, rfl, hsecondAtom, hsecondTop, hEq.symm⟩
    | top =>
        have hsecondBottom : M.portSide second = .bottom := by
          cases hcase2 : M.portSide second with
          | bottom => rfl
          | top => exact absurd (hcase.trans hcase2.symm) hsides
        exact ⟨second, first, hsecondAtom, hsecondBottom, hEq.symm, hfirstAtom, hcase, rfl⟩
  obtain ⟨pb, pt, hbAtom, hbSide, hbEdge, htAtom, htSide, htEdge⟩ := hbottomTop
  have hvia : M.ParentVia (M.portEdge first) a a := by
    refine ⟨hform, ?_, ?_⟩
    · rw [M.edgeAtAtomOnSide_iff]
      exact ⟨pb, hbAtom, hbSide, hbEdge⟩
    · rw [M.edgeAtAtomOnSide_iff]
      exact ⟨pt, htAtom, htSide, htEdge⟩
  exact hacyclic.parent_ne ⟨M.portEdge first, hvia⟩ rfl

/-- **Four edges at every atom.**  Definition 3.1(5a) gives four ports and
Definition 3.1(5b) makes their edges distinct. -/
theorem card_edgesAtAtom (M : RawIncidence) (hpath : M.LinePathWellFormed)
    (hacyclic : M.ParentAcyclic) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) (a : M.Atom) :
    (M.edgesAtAtom a).card = 4 := by
  classical
  unfold edgesAtAtom
  rw [Finset.card_image_of_injOn (M.portEdge_injOn_portsAtAtom hpath hacyclic a)]
  rw [← M.topPortsAt_union_bottomPortsAt a,
    Finset.card_union_of_disjoint (M.disjoint_topPortsAt_bottomPortsAt a),
    htop a, hbottom a]

/-- Definition 8.1(2): every atom has degree at most four. -/
theorem degree_le_four (M : RawIncidence) (hpath : M.LinePathWellFormed)
    (hacyclic : M.ParentAcyclic) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) (a : M.Atom) :
    M.degree a ≤ 4 := by
  have hsplit := M.degree_add_card_fixedEdgesAtAtom a
  have hcard := M.card_edgesAtAtom hpath hacyclic htop hbottom a
  omega

/-- An atom has degree four exactly when it carries no fixed end. -/
theorem degree_eq_four_iff_fixedEdgesAtAtom_eq_empty (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (htop : M.AtomsHaveTwoTopPorts) (hbottom : M.AtomsHaveTwoBottomPorts)
    (a : M.Atom) :
    M.degree a = 4 ↔ M.fixedEdgesAtAtom a = ∅ := by
  classical
  have hsplit := M.degree_add_card_fixedEdgesAtAtom a
  have hcard := M.card_edgesAtAtom hpath hacyclic htop hbottom a
  constructor
  · intro hdeg
    rw [← Finset.card_eq_zero]
    omega
  · intro hempty
    rw [hempty] at hsplit
    simp only [Finset.card_empty, Nat.add_zero] at hsplit
    omega

/-- Definition 8.1(2), second sentence: every atom has degree four exactly
when the molecule is full (Definition 3.2). -/
theorem forall_degree_eq_four_iff_isFull (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (htop : M.AtomsHaveTwoTopPorts) (hbottom : M.AtomsHaveTwoBottomPorts) :
    (∀ a : M.Atom, M.degree a = 4) ↔ M.IsFull := by
  classical
  constructor
  · intro hdeg
    unfold RawIncidence.IsFull
    rw [Finset.eq_empty_iff_forall_notMem]
    intro e hmem
    have hform : M.edgeForm e = .nonemptyEnd .fixed := (M.mem_fixedEndEdges e).mp hmem
    -- a fixed end has exactly one port, whose atom then has a fixed edge
    have hone := hpath.nonemptyEndArity e .fixed hform
    obtain ⟨p, hp⟩ := Finset.card_pos.mp (by omega : 0 < (M.portsOfEdge e).card)
    have hpEdge : M.portEdge p = e := (M.mem_portsOfEdge e p).mp hp
    have hfixedMem : e ∈ M.fixedEdgesAtAtom (M.portAtom p) := by
      rw [M.mem_fixedEdgesAtAtom]
      exact ⟨(M.mem_edgesAtAtom _ e).mpr ⟨p, rfl, hpEdge⟩, hform⟩
    have hempty := (M.degree_eq_four_iff_fixedEdgesAtAtom_eq_empty hpath hacyclic
      htop hbottom (M.portAtom p)).mp (hdeg (M.portAtom p))
    rw [hempty] at hfixedMem
    exact Finset.notMem_empty e hfixedMem
  · intro hfull a
    rw [M.degree_eq_four_iff_fixedEdgesAtAtom_eq_empty hpath hacyclic htop hbottom]
    rw [Finset.eq_empty_iff_forall_notMem]
    intro e hmem
    have hfixed := (M.mem_fixedEdgesAtAtom a e).mp hmem
    have : e ∈ M.fixedEndEdges := (M.mem_fixedEndEdges e).mpr hfixed.2
    rw [hfull] at this
    exact Finset.notMem_empty e this

end RawIncidence

end Boltzmann.Molecule
