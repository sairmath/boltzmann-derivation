module

public import Boltzmann.Molecule.Isomorphism
public import Boltzmann.Molecule.OvSegment

/-!
# Certified one-step O-atom surgery

This file formalizes paper Definition 3.10 and Figure 6 as a partial,
carrier-explicit relation between finite molecule data.  Deletion removes one
specified O-atom, identifies the two edges on each of its two serial strands,
and retains all other atom, edge, port, particle-line, layer, and initial-link
identities through explicit equivalences.  The relation records the complete
resulting `RawIncidence` and `MoleculeData`; it does not choose canonical `Fin`
reindexings that the paper never specifies.

The boundary cases follow the printed operation exactly.  A bond/bond splice
is a bond.  A bond/free-end splice is a free end at the external atom on the
bond side.  When both external atoms on a strand are absent, its two free
nonempty ends splice to an empty end.  There is deliberately no constructor
for a fixed end at the deleted atom, as Definition 3.10 does not permit that
boundary case.

Creation is defined only as the reverse certified deletion relation.  This
makes every stated creation/deletion inverse law exact while avoiding an
invented choice of how to split an edge, name fresh carriers, or orient two
new strands.  `MoleculeDataIso` is used for the separate notion of a result up
to carrier renaming; no quotient of molecule data is introduced here.
-/

@[expose] public section

namespace Boltzmann.Molecule

/-! ## Local source data -/

/-- The source-determined edge form after splicing one serial pair through a
deleted O-atom.

The first form belongs to the bottom-side edge at the atom and the second to
the top-side edge.  The relation is symmetric, but retaining the order makes
creation's two possible orientations of an end splice explicit.
-/
inductive OSpliceEdgeForms : EdgeForm → EdgeForm → EdgeForm → Prop where
  | bondBond : OSpliceEdgeForms .bond .bond .bond
  | bondFree :
      OSpliceEdgeForms .bond (.nonemptyEnd .free) (.nonemptyEnd .free)
  | freeBond :
      OSpliceEdgeForms (.nonemptyEnd .free) .bond (.nonemptyEnd .free)
  | freeFree :
      OSpliceEdgeForms (.nonemptyEnd .free) (.nonemptyEnd .free) .emptyEnd

namespace OSpliceEdgeForms

theorem symm {first second result : EdgeForm}
    (h : OSpliceEdgeForms first second result) :
    OSpliceEdgeForms second first result := by
  cases h with
  | bondBond => exact .bondBond
  | bondFree => exact .freeBond
  | freeBond => exact .bondFree
  | freeFree => exact .freeFree

@[simp] theorem bond_bond_iff (result : EdgeForm) :
    OSpliceEdgeForms .bond .bond result ↔ result = .bond := by
  constructor
  · intro h
    cases h
    rfl
  · rintro rfl
    exact .bondBond

@[simp] theorem bond_free_iff (result : EdgeForm) :
    OSpliceEdgeForms .bond (.nonemptyEnd .free) result ↔
      result = .nonemptyEnd .free := by
  constructor
  · intro h
    cases h
    rfl
  · rintro rfl
    exact .bondFree

@[simp] theorem free_bond_iff (result : EdgeForm) :
    OSpliceEdgeForms (.nonemptyEnd .free) .bond result ↔
      result = .nonemptyEnd .free := by
  constructor
  · intro h
    cases h
    rfl
  · rintro rfl
    exact .freeBond

@[simp] theorem free_free_iff (result : EdgeForm) :
    OSpliceEdgeForms (.nonemptyEnd .free) (.nonemptyEnd .free) result ↔
      result = .emptyEnd := by
  constructor
  · intro h
    cases h
    rfl
  · rintro rfl
    exact .freeFree

theorem first_ne_emptyEnd {first second result : EdgeForm}
    (h : OSpliceEdgeForms first second result) : first ≠ .emptyEnd := by
  cases h <;> simp

theorem second_ne_emptyEnd {first second result : EdgeForm}
    (h : OSpliceEdgeForms first second result) : second ≠ .emptyEnd := by
  exact h.symm.first_ne_emptyEnd

/-- Definition 3.10 does not define deletion at a fixed end on the first side
of a serial pair. -/
theorem not_fixed_first (second result : EdgeForm) :
    ¬ OSpliceEdgeForms (.nonemptyEnd .fixed) second result := by
  intro h
  cases h

/-- Definition 3.10 does not define deletion at a fixed end on the second side
of a serial pair. -/
theorem not_fixed_second (first result : EdgeForm) :
    ¬ OSpliceEdgeForms first (.nonemptyEnd .fixed) result := by
  intro h
  cases h

/-- Exhaustive source-exact classification of the four splice cases printed
in Definition 3.10. -/
theorem exact_cases {first second result : EdgeForm}
    (h : OSpliceEdgeForms first second result) :
    (first = .bond ∧ second = .bond ∧ result = .bond) ∨
      (first = .bond ∧ second = .nonemptyEnd .free ∧
        result = .nonemptyEnd .free) ∨
      (first = .nonemptyEnd .free ∧ second = .bond ∧
        result = .nonemptyEnd .free) ∨
      (first = .nonemptyEnd .free ∧ second = .nonemptyEnd .free ∧
        result = .emptyEnd) := by
  cases h with
  | bondBond => exact Or.inl ⟨rfl, rfl, rfl⟩
  | bondFree => exact Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)
  | freeBond => exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))
  | freeFree => exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))

theorem result_eq_bond_iff {first second result : EdgeForm}
    (h : OSpliceEdgeForms first second result) :
    result = .bond ↔ first = .bond ∧ second = .bond := by
  cases h <;> simp

theorem result_eq_free_iff {first second result : EdgeForm}
    (h : OSpliceEdgeForms first second result) :
    result = .nonemptyEnd .free ↔
      (first = .bond ∧ second = .nonemptyEnd .free) ∨
      (first = .nonemptyEnd .free ∧ second = .bond) := by
  cases h <;> simp

theorem result_eq_emptyEnd_iff {first second result : EdgeForm}
    (h : OSpliceEdgeForms first second result) :
    result = .emptyEnd ↔
      first = .nonemptyEnd .free ∧ second = .nonemptyEnd .free := by
  cases h <;> simp

end OSpliceEdgeForms

/-- One oriented particle-line strand through the atom being deleted. -/
structure OStrandAt (M : RawIncidence) (atom : M.Atom) where
  lower : M.Edge
  upper : M.Edge
  serial : M.SerialAt atom lower upper

namespace OStrandAt

/-- The two edge identities removed from this strand. -/
def edges {M : RawIncidence} {atom : M.Atom}
    (strand : OStrandAt M atom) : Finset M.Edge :=
  {strand.lower, strand.upper}

@[simp] theorem lower_mem_edges {M : RawIncidence} {atom : M.Atom}
    (strand : OStrandAt M atom) : strand.lower ∈ strand.edges := by
  simp [edges]

@[simp] theorem upper_mem_edges {M : RawIncidence} {atom : M.Atom}
    (strand : OStrandAt M atom) : strand.upper ∈ strand.edges := by
  simp [edges]

/-- Both halves of one strand have the same particle-line owner. -/
theorem lineOfEdge_upper_eq_lower {M : RawIncidence} {atom : M.Atom}
    (strand : OStrandAt M atom) :
    M.lineOfEdge strand.upper = M.lineOfEdge strand.lower :=
  strand.serial.2.2.symm

/-- Passing through this strand is one O-serial step when the atom is O. -/
theorem oSerialNext {M : RawIncidence} {atom : M.Atom}
    (strand : OStrandAt M atom) (hO : M.atomKind atom = .O) :
    M.OSerialNext strand.lower strand.upper :=
  ⟨atom, hO, strand.serial⟩

end OStrandAt

/-- Exact local prerequisites for deleting one O-atom.

The two side-fiber laws say that these are all four incident edges, not merely
four selected witnesses.  Cardinality four excludes self-loops or repeated
edge identities at the deletion site, matching Definition 3.10's four
displayed edges.  Distinct line owners express the two particle strands.
-/
structure ODeletionSite (M : RawIncidence) where
  atom : M.Atom
  isO : M.atomKind atom = .O
  first : OStrandAt M atom
  second : OStrandAt M atom
  bottom_edges : ∀ edge : M.Edge,
    M.EdgeAtAtomOnSide atom .bottom edge ↔
      edge = first.lower ∨ edge = second.lower
  top_edges : ∀ edge : M.Edge,
    M.EdgeAtAtomOnSide atom .top edge ↔
      edge = first.upper ∨ edge = second.upper
  four_edges :
    ({first.lower, first.upper, second.lower, second.upper} :
      Finset M.Edge).card = 4
  distinct_lines :
    M.lineOfEdge first.lower ≠ M.lineOfEdge second.lower

namespace ODeletionSite

/-- Exactly the four edge identities removed by the one-step deletion. -/
def removedEdges {M : RawIncidence} (site : ODeletionSite M) : Finset M.Edge :=
  {site.first.lower, site.first.upper,
    site.second.lower, site.second.upper}

@[simp] theorem card_removedEdges {M : RawIncidence}
    (site : ODeletionSite M) : site.removedEdges.card = 4 :=
  site.four_edges

@[simp] theorem mem_removedEdges_iff {M : RawIncidence}
    (site : ODeletionSite M) (edge : M.Edge) :
    edge ∈ site.removedEdges ↔
      edge = site.first.lower ∨ edge = site.first.upper ∨
        edge = site.second.lower ∨ edge = site.second.upper := by
  simp [removedEdges]

@[simp] theorem first_lower_mem {M : RawIncidence}
    (site : ODeletionSite M) : site.first.lower ∈ site.removedEdges := by
  simp

@[simp] theorem first_upper_mem {M : RawIncidence}
    (site : ODeletionSite M) : site.first.upper ∈ site.removedEdges := by
  simp

@[simp] theorem second_lower_mem {M : RawIncidence}
    (site : ODeletionSite M) : site.second.lower ∈ site.removedEdges := by
  simp

@[simp] theorem second_upper_mem {M : RawIncidence}
    (site : ODeletionSite M) : site.second.upper ∈ site.removedEdges := by
  simp

theorem first_lower_ne_first_upper {M : RawIncidence}
    (site : ODeletionSite M) : site.first.lower ≠ site.first.upper := by
  intro h
  have hcard := site.card_removedEdges
  simp [removedEdges, h] at hcard
  have hle :
      ({site.first.upper, site.second.lower, site.second.upper} :
        Finset M.Edge).card ≤ 3 :=
    Finset.card_le_three
  omega

theorem second_lower_ne_second_upper {M : RawIncidence}
    (site : ODeletionSite M) : site.second.lower ≠ site.second.upper := by
  intro h
  have hcard := site.card_removedEdges
  simp [removedEdges, h] at hcard
  have hle :
      ({site.first.lower, site.first.upper, site.second.upper} :
        Finset M.Edge).card ≤ 3 :=
    Finset.card_le_three
  omega

theorem first_lower_ne_second_lower {M : RawIncidence}
    (site : ODeletionSite M) : site.first.lower ≠ site.second.lower := by
  intro h
  exact site.distinct_lines (congrArg M.lineOfEdge h)

theorem first_lower_ne_second_upper {M : RawIncidence}
    (site : ODeletionSite M) : site.first.lower ≠ site.second.upper := by
  intro h
  apply site.distinct_lines
  calc
    M.lineOfEdge site.first.lower = M.lineOfEdge site.second.upper :=
      congrArg M.lineOfEdge h
    _ = M.lineOfEdge site.second.lower :=
      site.second.lineOfEdge_upper_eq_lower

theorem first_upper_ne_second_lower {M : RawIncidence}
    (site : ODeletionSite M) : site.first.upper ≠ site.second.lower := by
  intro h
  apply site.distinct_lines
  calc
    M.lineOfEdge site.first.lower = M.lineOfEdge site.first.upper :=
      site.first.serial.2.2
    _ = M.lineOfEdge site.second.lower := congrArg M.lineOfEdge h

theorem first_upper_ne_second_upper {M : RawIncidence}
    (site : ODeletionSite M) : site.first.upper ≠ site.second.upper := by
  intro h
  apply site.distinct_lines
  calc
    M.lineOfEdge site.first.lower = M.lineOfEdge site.first.upper :=
      site.first.serial.2.2
    _ = M.lineOfEdge site.second.upper := congrArg M.lineOfEdge h
    _ = M.lineOfEdge site.second.lower :=
      site.second.lineOfEdge_upper_eq_lower

theorem firstEdges_disjoint_secondEdges {M : RawIncidence}
    (site : ODeletionSite M) :
    Disjoint site.first.edges site.second.edges := by
  rw [Finset.disjoint_left]
  intro edge hFirst hSecond
  simp only [OStrandAt.edges, Finset.mem_insert,
    Finset.mem_singleton] at hFirst hSecond
  rcases hFirst with rfl | rfl
  · rcases hSecond with h | h
    · exact site.first_lower_ne_second_lower h
    · exact site.first_lower_ne_second_upper h
  · rcases hSecond with h | h
    · exact site.first_upper_ne_second_lower h
    · exact site.first_upper_ne_second_upper h

/-- Every edge incident to the deleted atom is one of the four removed
identities. -/
theorem edgeAtAtom_mem_removedEdges {M : RawIncidence}
    (site : ODeletionSite M) {edge : M.Edge} {side : Side}
    (h : M.EdgeAtAtomOnSide site.atom side edge) :
    edge ∈ site.removedEdges := by
  cases side with
  | bottom =>
      rcases (site.bottom_edges edge).mp h with rfl | rfl <;> simp
  | top =>
      rcases (site.top_edges edge).mp h with rfl | rfl <;> simp

end ODeletionSite

/-! ## Full certified deletion -/

/-- An atom identity retained by deletion. -/
abbrev RetainedODeletionAtom {M : RawIncidence} (site : ODeletionSite M) :=
  {atom : M.Atom // atom ≠ site.atom}

/-- An edge identity not among the four removed identities. -/
abbrev RetainedODeletionEdge {M : RawIncidence} (site : ODeletionSite M) :=
  {edge : M.Edge // edge ∉ site.removedEdges}

/-- A port not based at the deleted atom.  Remote ports of removed bonds are
retained and rerouted to the replacement edge. -/
abbrev RetainedODeletionPort {M : RawIncidence} (site : ODeletionSite M) :=
  {port : M.Port // M.portAtom port ≠ site.atom}

/-- A target edge other than the two newly spliced edge identities. -/
abbrev OldTargetEdge (M : RawIncidence) (firstNew secondNew : M.Edge) :=
  {edge : M.Edge // edge ≠ firstNew ∧ edge ≠ secondNew}

/-- Complete evidence that `target` is obtained from `source` by one
Definition 3.10 deletion.

This is a partial certified operation: existence is asserted only when every
field below can be supplied.  The two well-formedness fields make the domain
and codomain explicit, while the intervening laws specify the surgery rather
than treating target well-formedness as an unstructured black box.
-/
structure ODeletion (source target : MoleculeData) where
  sourceWellFormed : source.WellFormed
  targetWellFormed : target.WellFormed
  site : ODeletionSite source.incidence
  firstReplacement : target.incidence.Edge
  secondReplacement : target.incidence.Edge
  replacements_ne : firstReplacement ≠ secondReplacement
  edgeMap : source.incidence.Edge → target.incidence.Edge
  edgeMap_first_lower : edgeMap site.first.lower = firstReplacement
  edgeMap_first_upper : edgeMap site.first.upper = firstReplacement
  edgeMap_second_lower : edgeMap site.second.lower = secondReplacement
  edgeMap_second_upper : edgeMap site.second.upper = secondReplacement
  edgeMap_surjective : Function.Surjective edgeMap
  edgeMap_eq_iff : ∀ first second,
    edgeMap first = edgeMap second ↔
      first = second ∨
        (first ∈ site.first.edges ∧ second ∈ site.first.edges) ∨
        (first ∈ site.second.edges ∧ second ∈ site.second.edges)
  atomEquiv : RetainedODeletionAtom site ≃ target.incidence.Atom
  survivingEdgeEquiv :
    RetainedODeletionEdge site ≃
      OldTargetEdge target.incidence firstReplacement secondReplacement
  survivingEdgeEquiv_coe : ∀ edge,
    (survivingEdgeEquiv edge).1 = edgeMap edge.1
  portEquiv : RetainedODeletionPort site ≃ target.incidence.Port
  lineEquiv : source.incidence.Line ≃ target.incidence.Line
  linkEquiv : source.incidence.Link ≃ target.incidence.Link
  atomKind_map : ∀ atom,
    target.incidence.atomKind (atomEquiv atom) =
      source.incidence.atomKind atom.1
  survivingEdgeForm_map : ∀ edge : RetainedODeletionEdge site,
    target.incidence.edgeForm (edgeMap edge.1) =
      source.incidence.edgeForm edge.1
  firstReplacementForm :
    OSpliceEdgeForms
      (source.incidence.edgeForm site.first.lower)
      (source.incidence.edgeForm site.first.upper)
      (target.incidence.edgeForm firstReplacement)
  secondReplacementForm :
    OSpliceEdgeForms
      (source.incidence.edgeForm site.second.lower)
      (source.incidence.edgeForm site.second.upper)
      (target.incidence.edgeForm secondReplacement)
  portAtom_map : ∀ port,
    target.incidence.portAtom (portEquiv port) =
      atomEquiv ⟨source.incidence.portAtom port.1, port.2⟩
  portSide_map : ∀ port,
    target.incidence.portSide (portEquiv port) =
      source.incidence.portSide port.1
  portEdge_map : ∀ port,
    target.incidence.portEdge (portEquiv port) =
      edgeMap (source.incidence.portEdge port.1)
  lineOfEdge_map : ∀ edge,
    target.incidence.lineOfEdge (edgeMap edge) =
      lineEquiv (source.incidence.lineOfEdge edge)
  bounds_eq : source.layers.bounds = target.layers.bounds
  atomLayer_map : ∀ atom,
    target.layers.atomLayer (atomEquiv atom) =
      AtomLayer.cast bounds_eq (source.layers.atomLayer atom.1)
  startLayer_map : ∀ line,
    target.layers.startLayer (lineEquiv line) =
      AtomLayer.cast bounds_eq (source.layers.startLayer line)
  finishLayer_map : ∀ line,
    target.layers.finishLayer (lineEquiv line) =
      FinishLayer.cast bounds_eq (source.layers.finishLayer line)
  bottomEndEquiv :
    source.incidence.BottomEnd ≃ target.incidence.BottomEnd
  bottomEndEquiv_edge : ∀ endEdge,
    (bottomEndEquiv endEdge).1 = edgeMap endEdge.1
  topEndEquiv : source.incidence.TopEnd ≃ target.incidence.TopEnd
  topEndEquiv_edge : ∀ endEdge,
    (topEndEquiv endEdge).1 = edgeMap endEdge.1
  linkEnds_map : ∀ link,
    target.links.linkEnds (linkEquiv link) =
      Sym2.map bottomEndEquiv (source.links.linkEnds link)
  sameMaximalOvSegment_iff : ∀ first second,
    target.incidence.SameMaximalOvSegment (edgeMap first) (edgeMap second) ↔
      source.incidence.SameMaximalOvSegment first second

namespace ODeletion

/-- The operation's explicit source precondition. -/
theorem source_wellFormed {source target : MoleculeData}
    (deletion : ODeletion source target) : source.WellFormed :=
  deletion.sourceWellFormed

/-- The target well-formedness evidence recorded in the certified operation.

This is a projection from `ODeletion`, not a derivation from its lower-level
carrier maps alone.  Thus the operation remains partial exactly when no such
target certificate can be supplied.
-/
theorem target_wellFormed {source target : MoleculeData}
    (deletion : ODeletion source target) : target.WellFormed :=
  deletion.targetWellFormed

/-- The first serial pair is exactly one maximal ov-segment before deletion. -/
theorem first_sameMaximalOvSegment {source target : MoleculeData}
    (deletion : ODeletion source target) :
    source.incidence.SameMaximalOvSegment deletion.site.first.lower
      deletion.site.first.upper :=
  source.incidence.sameMaximalOvSegment_of_oSerialNext
    (deletion.site.first.oSerialNext deletion.site.isO)

/-- The second serial pair is exactly one maximal ov-segment before deletion. -/
theorem second_sameMaximalOvSegment {source target : MoleculeData}
    (deletion : ODeletion source target) :
    source.incidence.SameMaximalOvSegment deletion.site.second.lower
      deletion.site.second.upper :=
  source.incidence.sameMaximalOvSegment_of_oSerialNext
    (deletion.site.second.oSerialNext deletion.site.isO)

/-- The two source edges on the first strand become one target identity. -/
theorem first_edges_identified {source target : MoleculeData}
    (deletion : ODeletion source target) :
    deletion.edgeMap deletion.site.first.lower =
      deletion.edgeMap deletion.site.first.upper := by
  rw [deletion.edgeMap_first_lower, deletion.edgeMap_first_upper]

/-- The two source edges on the second strand become one target identity. -/
theorem second_edges_identified {source target : MoleculeData}
    (deletion : ODeletion source target) :
    deletion.edgeMap deletion.site.second.lower =
      deletion.edgeMap deletion.site.second.upper := by
  rw [deletion.edgeMap_second_lower, deletion.edgeMap_second_upper]

/-- No edge identity outside the four-edge deletion site is identified with
another source edge. -/
theorem edgeMap_eq_of_retained_left {source target : MoleculeData}
    (deletion : ODeletion source target) {first second : source.incidence.Edge}
    (hFirst : first ∉ deletion.site.removedEdges)
    (hEq : deletion.edgeMap first = deletion.edgeMap second) :
    first = second := by
  rcases (deletion.edgeMap_eq_iff first second).mp hEq with
    h | hFirstStrand | hSecondStrand
  · exact h
  · exact False.elim (hFirst (by
      have hMember := hFirstStrand.1
      simp only [OStrandAt.edges, Finset.mem_insert,
        Finset.mem_singleton] at hMember
      rcases hMember with h | h <;>
        simp [ODeletionSite.removedEdges, h]))
  · exact False.elim (hFirst (by
      have hMember := hSecondStrand.1
      simp only [OStrandAt.edges, Finset.mem_insert,
        Finset.mem_singleton] at hMember
      rcases hMember with h | h <;>
        simp [ODeletionSite.removedEdges, h]))

/-- Surviving edge identities and all of their edge forms, including empty,
free, and fixed ends, are preserved exactly. -/
theorem surviving_edgeForm {source target : MoleculeData}
    (deletion : ODeletion source target)
    (edge : RetainedODeletionEdge deletion.site) :
    target.incidence.edgeForm
        (deletion.survivingEdgeEquiv edge).1 =
      source.incidence.edgeForm edge.1 := by
  rw [deletion.survivingEdgeEquiv_coe]
  exact deletion.survivingEdgeForm_map edge

/-- The first replacement is exactly a bond, a free nonempty end, or an empty
end. -/
theorem firstReplacement_form_cases {source target : MoleculeData}
    (deletion : ODeletion source target) :
    target.incidence.edgeForm deletion.firstReplacement = .bond ∨
      target.incidence.edgeForm deletion.firstReplacement =
        .nonemptyEnd .free ∨
      target.incidence.edgeForm deletion.firstReplacement = .emptyEnd := by
  rcases deletion.firstReplacementForm.exact_cases with h | h | h | h
  · exact Or.inl h.2.2
  · exact Or.inr (Or.inl h.2.2)
  · exact Or.inr (Or.inl h.2.2)
  · exact Or.inr (Or.inr h.2.2)

/-- The second replacement is exactly a bond, a free nonempty end, or an
empty end. -/
theorem secondReplacement_form_cases {source target : MoleculeData}
    (deletion : ODeletion source target) :
    target.incidence.edgeForm deletion.secondReplacement = .bond ∨
      target.incidence.edgeForm deletion.secondReplacement =
        .nonemptyEnd .free ∨
      target.incidence.edgeForm deletion.secondReplacement = .emptyEnd := by
  rcases deletion.secondReplacementForm.exact_cases with h | h | h | h
  · exact Or.inl h.2.2
  · exact Or.inr (Or.inl h.2.2)
  · exact Or.inr (Or.inl h.2.2)
  · exact Or.inr (Or.inr h.2.2)

/-- Exact empty-end criterion for the first replacement. -/
theorem firstReplacement_isEmptyEnd_iff {source target : MoleculeData}
    (deletion : ODeletion source target) :
    target.incidence.edgeForm deletion.firstReplacement = .emptyEnd ↔
      source.incidence.edgeForm deletion.site.first.lower =
          .nonemptyEnd .free ∧
        source.incidence.edgeForm deletion.site.first.upper =
          .nonemptyEnd .free :=
  deletion.firstReplacementForm.result_eq_emptyEnd_iff

/-- Exact empty-end criterion for the second replacement. -/
theorem secondReplacement_isEmptyEnd_iff {source target : MoleculeData}
    (deletion : ODeletion source target) :
    target.incidence.edgeForm deletion.secondReplacement = .emptyEnd ↔
      source.incidence.edgeForm deletion.site.second.lower =
          .nonemptyEnd .free ∧
        source.incidence.edgeForm deletion.site.second.upper =
          .nonemptyEnd .free :=
  deletion.secondReplacementForm.result_eq_emptyEnd_iff

/-- Exact criterion for the first replacement to be a bond. -/
theorem firstReplacement_isBond_iff {source target : MoleculeData}
    (deletion : ODeletion source target) :
    target.incidence.edgeForm deletion.firstReplacement = .bond ↔
      source.incidence.edgeForm deletion.site.first.lower = .bond ∧
      source.incidence.edgeForm deletion.site.first.upper = .bond :=
  deletion.firstReplacementForm.result_eq_bond_iff

/-- Exact criterion for the second replacement to be a bond. -/
theorem secondReplacement_isBond_iff {source target : MoleculeData}
    (deletion : ODeletion source target) :
    target.incidence.edgeForm deletion.secondReplacement = .bond ↔
      source.incidence.edgeForm deletion.site.second.lower = .bond ∧
      source.incidence.edgeForm deletion.site.second.upper = .bond :=
  deletion.secondReplacementForm.result_eq_bond_iff

/-- Exact free-end criterion for the first replacement. -/
theorem firstReplacement_isFree_iff {source target : MoleculeData}
    (deletion : ODeletion source target) :
    target.incidence.edgeForm deletion.firstReplacement =
        .nonemptyEnd .free ↔
      (source.incidence.edgeForm deletion.site.first.lower = .bond ∧
        source.incidence.edgeForm deletion.site.first.upper =
          .nonemptyEnd .free) ∨
      (source.incidence.edgeForm deletion.site.first.lower =
          .nonemptyEnd .free ∧
        source.incidence.edgeForm deletion.site.first.upper = .bond) :=
  deletion.firstReplacementForm.result_eq_free_iff

/-- Exact free-end criterion for the second replacement. -/
theorem secondReplacement_isFree_iff {source target : MoleculeData}
    (deletion : ODeletion source target) :
    target.incidence.edgeForm deletion.secondReplacement =
        .nonemptyEnd .free ↔
      (source.incidence.edgeForm deletion.site.second.lower = .bond ∧
        source.incidence.edgeForm deletion.site.second.upper =
          .nonemptyEnd .free) ∨
      (source.incidence.edgeForm deletion.site.second.lower =
          .nonemptyEnd .free ∧
        source.incidence.edgeForm deletion.site.second.upper = .bond) :=
  deletion.secondReplacementForm.result_eq_free_iff

/-- A source-exact deletion certificate excludes a fixed end on every selected
edge. -/
theorem first_lower_ne_fixed {source target : MoleculeData}
    (deletion : ODeletion source target) :
    source.incidence.edgeForm deletion.site.first.lower ≠
      .nonemptyEnd .fixed := by
  intro h
  have hForm := deletion.firstReplacementForm
  rw [h] at hForm
  exact OSpliceEdgeForms.not_fixed_first _ _ hForm

theorem first_upper_ne_fixed {source target : MoleculeData}
    (deletion : ODeletion source target) :
    source.incidence.edgeForm deletion.site.first.upper ≠
      .nonemptyEnd .fixed := by
  intro h
  have hForm := deletion.firstReplacementForm
  rw [h] at hForm
  exact OSpliceEdgeForms.not_fixed_second _ _ hForm

theorem second_lower_ne_fixed {source target : MoleculeData}
    (deletion : ODeletion source target) :
    source.incidence.edgeForm deletion.site.second.lower ≠
      .nonemptyEnd .fixed := by
  intro h
  have hForm := deletion.secondReplacementForm
  rw [h] at hForm
  exact OSpliceEdgeForms.not_fixed_first _ _ hForm

theorem second_upper_ne_fixed {source target : MoleculeData}
    (deletion : ODeletion source target) :
    source.incidence.edgeForm deletion.site.second.upper ≠
      .nonemptyEnd .fixed := by
  intro h
  have hForm := deletion.secondReplacementForm
  rw [h] at hForm
  exact OSpliceEdgeForms.not_fixed_second _ _ hForm

/-- The first replacement keeps the source strand's particle-line owner. -/
theorem firstReplacement_line {source target : MoleculeData}
    (deletion : ODeletion source target) :
    target.incidence.lineOfEdge deletion.firstReplacement =
      deletion.lineEquiv
        (source.incidence.lineOfEdge deletion.site.first.lower) := by
  rw [← deletion.edgeMap_first_lower]
  exact deletion.lineOfEdge_map _

/-- The second replacement keeps the source strand's particle-line owner. -/
theorem secondReplacement_line {source target : MoleculeData}
    (deletion : ODeletion source target) :
    target.incidence.lineOfEdge deletion.secondReplacement =
      deletion.lineEquiv
        (source.incidence.lineOfEdge deletion.site.second.lower) := by
  rw [← deletion.edgeMap_second_lower]
  exact deletion.lineOfEdge_map _

/-- The two replacement edges remain on distinct particle lines. -/
theorem replacement_lines_ne {source target : MoleculeData}
    (deletion : ODeletion source target) :
    target.incidence.lineOfEdge deletion.firstReplacement ≠
      target.incidence.lineOfEdge deletion.secondReplacement := by
  rw [deletion.firstReplacement_line, deletion.secondReplacement_line]
  exact fun h => deletion.site.distinct_lines (deletion.lineEquiv.injective h)

/-- Exact preservation and reflection of maximal ov-segment membership.  This
is Definition 3.10's statement that ov-segments are not broken. -/
theorem sameMaximalOvSegment_map_iff {source target : MoleculeData}
    (deletion : ODeletion source target)
    (first second : source.incidence.Edge) :
    target.incidence.SameMaximalOvSegment
        (deletion.edgeMap first) (deletion.edgeMap second) ↔
      source.incidence.SameMaximalOvSegment first second :=
  deletion.sameMaximalOvSegment_iff first second

end ODeletion

/-! ## Reverse creation and certified partial results -/

/-- Creating one O-atom in `source` to obtain `target` is, by definition, a
certified deletion from `target` back to `source`.

This is deliberately a reverse relation rather than a total constructor.  It
does not invent fresh carrier names, an atom layer, or admissibility evidence
for the expanded molecule.
-/
abbrev OCreation (source target : MoleculeData) : Type :=
  ODeletion target source

/-- View a deletion certificate as the exactly reversed creation
certificate. -/
def deletionToCreation {source target : MoleculeData}
    (deletion : ODeletion source target) : OCreation target source :=
  deletion

/-- View a creation certificate as the exactly reversed deletion
certificate. -/
def creationToDeletion {source target : MoleculeData}
    (creation : OCreation source target) : ODeletion target source :=
  creation

@[simp] theorem creationToDeletion_deletionToCreation
    {source target : MoleculeData} (deletion : ODeletion source target) :
    creationToDeletion (deletionToCreation deletion) = deletion :=
  rfl

@[simp] theorem deletionToCreation_creationToDeletion
    {source target : MoleculeData} (creation : OCreation source target) :
    deletionToCreation (creationToDeletion creation) = creation :=
  rfl

/-- The certificate types for creation and reverse deletion are literally
equivalent. -/
def creationDeletionEquiv (source target : MoleculeData) :
    OCreation source target ≃ ODeletion target source :=
  Equiv.refl _

namespace OCreation

/-- The well-formedness evidence for the molecule on which creation starts.
This is the target certificate of the reverse deletion. -/
theorem source_wellFormed {source target : MoleculeData}
    (creation : OCreation source target) : source.WellFormed :=
  creation.targetWellFormed

/-- The well-formedness evidence for the expanded molecule, recorded as the
source certificate of the reverse deletion. -/
theorem target_wellFormed {source target : MoleculeData}
    (creation : OCreation source target) : target.WellFormed :=
  creation.sourceWellFormed

/-- The two source edges selected for creation are the two replacement edges
of its reverse deletion. -/
theorem selected_edges_ne {source target : MoleculeData}
    (creation : OCreation source target) :
    creation.firstReplacement ≠ creation.secondReplacement :=
  creation.replacements_ne

/-- The new atom in the expanded molecule is certified to be an O-atom. -/
theorem insertedAtom_isO {source target : MoleculeData}
    (creation : OCreation source target) :
    target.incidence.atomKind creation.site.atom = .O :=
  creation.site.isO

/-- The first selected source edge has exactly the form determined by the two
halves introduced around the new O-atom. -/
theorem firstSelected_form {source target : MoleculeData}
    (creation : OCreation source target) :
    OSpliceEdgeForms
      (target.incidence.edgeForm creation.site.first.lower)
      (target.incidence.edgeForm creation.site.first.upper)
      (source.incidence.edgeForm creation.firstReplacement) :=
  creation.firstReplacementForm

/-- The second selected source edge has exactly the form determined by the
two halves introduced around the new O-atom. -/
theorem secondSelected_form {source target : MoleculeData}
    (creation : OCreation source target) :
    OSpliceEdgeForms
      (target.incidence.edgeForm creation.site.second.lower)
      (target.incidence.edgeForm creation.site.second.upper)
      (source.incidence.edgeForm creation.secondReplacement) :=
  creation.secondReplacementForm

end OCreation

/-- Proposition-valued domain relation for one certified deletion. -/
abbrev CanDeleteOAtom (source target : MoleculeData) : Prop :=
  Nonempty (ODeletion source target)

/-- Proposition-valued domain relation for one certified creation. -/
abbrev CanCreateOAtom (source target : MoleculeData) : Prop :=
  Nonempty (OCreation source target)

/-- Creation holds exactly when the reverse deletion holds. -/
theorem canCreateOAtom_iff_canDeleteOAtom_reverse
    (source target : MoleculeData) :
    CanCreateOAtom source target ↔ CanDeleteOAtom target source :=
  Iff.rfl

/-- Deletion holds exactly when the reverse creation holds. -/
theorem canDeleteOAtom_iff_canCreateOAtom_reverse
    (source target : MoleculeData) :
    CanDeleteOAtom source target ↔ CanCreateOAtom target source :=
  Iff.rfl

/-- The dependent output of a partial certified deletion. -/
structure ODeletionResult (source : MoleculeData) where
  target : MoleculeData
  certificate : ODeletion source target

namespace ODeletionResult

theorem target_wellFormed {source : MoleculeData}
    (result : ODeletionResult source) : result.target.WellFormed :=
  result.certificate.targetWellFormed

end ODeletionResult

/-- The dependent output of a partial certified creation. -/
structure OCreationResult (source : MoleculeData) where
  target : MoleculeData
  certificate : OCreation source target

namespace OCreationResult

theorem target_wellFormed {source : MoleculeData}
    (result : OCreationResult source) : result.target.WellFormed :=
  result.certificate.sourceWellFormed

end OCreationResult

/-- A deletion result compared with a requested target only up to exact
carrier renaming.  The deletion itself is still witnessed on a concrete
representative. -/
structure ODeletionUpToIso (source target : MoleculeData) where
  representative : MoleculeData
  deletion : ODeletion source representative
  targetIso : MoleculeDataIso representative target

namespace ODeletionUpToIso

/-- Target well-formedness is transported from the representative's recorded
certificate along the exact molecule-data isomorphism. -/
theorem target_wellFormed {source target : MoleculeData}
    (result : ODeletionUpToIso source target) : target.WellFormed :=
  result.targetIso.wellFormed result.deletion.targetWellFormed

end ODeletionUpToIso

/-- A creation result compared with a requested expanded molecule only up to
exact carrier renaming. -/
structure OCreationUpToIso (source target : MoleculeData) where
  representative : MoleculeData
  creation : OCreation source representative
  targetIso : MoleculeDataIso representative target

namespace OCreationUpToIso

/-- Target well-formedness is transported from the representative's recorded
certificate along the exact molecule-data isomorphism. -/
theorem target_wellFormed {source target : MoleculeData}
    (result : OCreationUpToIso source target) : target.WellFormed :=
  result.targetIso.wellFormed result.creation.sourceWellFormed

end OCreationUpToIso

/-- Every concrete certified deletion is, trivially, a result up to carrier
renaming via the identity isomorphism. -/
def ODeletionResult.toUpToIso {source : MoleculeData}
    (result : ODeletionResult source) :
    ODeletionUpToIso source result.target where
  representative := result.target
  deletion := result.certificate
  targetIso := MoleculeDataIso.refl result.target

/-- Every concrete certified creation is, trivially, a result up to carrier
renaming via the identity isomorphism. -/
def OCreationResult.toUpToIso {source : MoleculeData}
    (result : OCreationResult source) :
    OCreationUpToIso source result.target where
  representative := result.target
  creation := result.certificate
  targetIso := MoleculeDataIso.refl result.target

end Boltzmann.Molecule
