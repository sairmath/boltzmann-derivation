module

public import Boltzmann.Molecule.ParticleLine
public import Mathlib.Logic.Relation
public import Mathlib.Order.WellFoundedSet

/-!
# Oriented bonds and the parent order

This file implements the orientation and atom-ordering clauses of paper
Definitions 3.1(1c), 3.1(5b), and 3.5. A parent-to-child step is witnessed by
one bond that is bottom at the parent and top at the child. The transitive
closure, rather than the numerical layer, carries the strict atom order: the
paper permits a parent and child to occupy the same layer.

The raw incidence type does not force a bond to have one port on each side.
`BondOrientationWellFormed` is therefore an explicit certificate, separate
from the two-port arity certificate in `Incidence.lean`.
-/

@[expose] public section

namespace Boltzmann.Molecule

namespace RawIncidence

/-- The ports of an edge on one local side. -/
def portsOfEdgeOnSide (M : RawIncidence) (edge : M.Edge) (side : Side) :
    Finset M.Port :=
  (M.portsOfEdge edge).filter fun port => M.portSide port = side

@[simp] theorem mem_portsOfEdgeOnSide (M : RawIncidence) (edge : M.Edge)
    (side : Side) (port : M.Port) :
    port ∈ M.portsOfEdgeOnSide edge side ↔
      M.portEdge port = edge ∧ M.portSide port = side := by
  simp [portsOfEdgeOnSide]

/-- Every bond has one bottom port and one top port.

Together with `BondsHaveTwoPorts`, this is exactly the oriented endpoint
condition used when deriving parents and children. It is kept separate so
that neither fact is silently inferred from the other.
-/
structure BondOrientationWellFormed (M : RawIncidence) : Prop where
  bottomPort_card : ∀ edge : M.Edge, M.edgeForm edge = .bond →
    (M.portsOfEdgeOnSide edge .bottom).card = 1
  topPort_card : ∀ edge : M.Edge, M.edgeForm edge = .bond →
    (M.portsOfEdgeOnSide edge .top).card = 1

/-- Bottom and top side fibers of an edge are disjoint. -/
theorem disjoint_portsOfEdgeOnSide_bottom_top (M : RawIncidence)
    (edge : M.Edge) :
    Disjoint (M.portsOfEdgeOnSide edge .bottom)
      (M.portsOfEdgeOnSide edge .top) := by
  refine Finset.disjoint_left.mpr ?_
  intro port hbottom htop
  rw [M.mem_portsOfEdgeOnSide] at hbottom htop
  simp [hbottom.2] at htop

/-- Every edge port is either its bottom-side or its top-side port. -/
theorem portsOfEdgeOnSide_union (M : RawIncidence) (edge : M.Edge) :
    M.portsOfEdgeOnSide edge .bottom ∪
        M.portsOfEdgeOnSide edge .top =
      M.portsOfEdge edge := by
  ext port
  cases hside : M.portSide port <;> simp [hside]

/-- The orientation certificate already implies the paper's two-port bond
arity: the unique bottom and top fibers are disjoint and exhaust the ports. -/
theorem BondOrientationWellFormed.bondsHaveTwoPorts {M : RawIncidence}
    (h : M.BondOrientationWellFormed) : M.BondsHaveTwoPorts := by
  intro edge hedge
  rw [← M.portsOfEdgeOnSide_union edge]
  rw [Finset.card_union_of_disjoint
    (M.disjoint_portsOfEdgeOnSide_bottom_top edge)]
  rw [h.bottomPort_card edge hedge, h.topPort_card edge hedge]

/-- A bond edge together with the proof of its edge form. Distinct parallel
bonds remain distinct values of this subtype. -/
abbrev BondEdge (M : RawIncidence) := {edge : M.Edge // M.edgeForm edge = .bond}

/-- The unique side port of a certified bond. -/
def BondOrientationWellFormed.portOnSide {M : RawIncidence}
    (h : M.BondOrientationWellFormed) (bond : M.BondEdge) (side : Side) :
    M.Port :=
  (M.portsOfEdgeOnSide bond.1 side).choose (fun _ => True) (by
    have hcard : (M.portsOfEdgeOnSide bond.1 side).card = 1 := by
      cases side with
      | bottom => exact h.bottomPort_card bond.1 bond.2
      | top => exact h.topPort_card bond.1 bond.2
    simpa using (Finset.card_eq_one_iff_existsUnique.mp hcard))

@[simp] theorem BondOrientationWellFormed.portOnSide_mem
    {M : RawIncidence} (h : M.BondOrientationWellFormed)
    (bond : M.BondEdge) (side : Side) :
    h.portOnSide bond side ∈ M.portsOfEdgeOnSide bond.1 side := by
  exact ((M.portsOfEdgeOnSide bond.1 side).choose_spec (fun _ => True) (by
    have hcard : (M.portsOfEdgeOnSide bond.1 side).card = 1 := by
      cases side with
      | bottom => exact h.bottomPort_card bond.1 bond.2
      | top => exact h.topPort_card bond.1 bond.2
    simpa using (Finset.card_eq_one_iff_existsUnique.mp hcard))).1

@[simp] theorem BondOrientationWellFormed.portEdge_portOnSide
    {M : RawIncidence} (h : M.BondOrientationWellFormed)
    (bond : M.BondEdge) (side : Side) :
    M.portEdge (h.portOnSide bond side) = bond.1 := by
  exact (M.mem_portsOfEdgeOnSide bond.1 side
    (h.portOnSide bond side)).mp (h.portOnSide_mem bond side) |>.1

@[simp] theorem BondOrientationWellFormed.portSide_portOnSide
    {M : RawIncidence} (h : M.BondOrientationWellFormed)
    (bond : M.BondEdge) (side : Side) :
    M.portSide (h.portOnSide bond side) = side := by
  exact (M.mem_portsOfEdgeOnSide bond.1 side
    (h.portOnSide bond side)).mp (h.portOnSide_mem bond side) |>.2

/-- The parent atom derived from the unique bottom port of a bond. -/
def BondOrientationWellFormed.parentAtom {M : RawIncidence}
    (h : M.BondOrientationWellFormed) (bond : M.BondEdge) : M.Atom :=
  M.portAtom (h.portOnSide bond .bottom)

/-- The child atom derived from the unique top port of a bond. -/
def BondOrientationWellFormed.childAtom {M : RawIncidence}
    (h : M.BondOrientationWellFormed) (bond : M.BondEdge) : M.Atom :=
  M.portAtom (h.portOnSide bond .top)

/-- A particular bond witnesses that `parent` is the parent of `child`. -/
def ParentVia (M : RawIncidence) (edge : M.Edge)
    (parent child : M.Atom) : Prop :=
  M.edgeForm edge = .bond ∧
    M.EdgeAtAtomOnSide parent .bottom edge ∧
    M.EdgeAtAtomOnSide child .top edge

/-- Source-facing spelling of an oriented parent-to-child bond. -/
abbrev IsOrientedBond (M : RawIncidence) := M.ParentVia

/-- Paper Definition 3.1(1c): a bond is bottom at the parent and top at the
child. The edge witness is retained by `ParentVia`. -/
def Parent (M : RawIncidence) (parent child : M.Atom) : Prop :=
  ∃ edge : M.Edge, M.ParentVia edge parent child

/-- The converse spelling of the parent relation. -/
def Child (M : RawIncidence) (child parent : M.Atom) : Prop :=
  M.Parent parent child

theorem parentVia_iff (M : RawIncidence) (edge : M.Edge)
    (parent child : M.Atom) :
    M.ParentVia edge parent child ↔
      M.edgeForm edge = .bond ∧
        M.EdgeAtAtomOnSide parent .bottom edge ∧
        M.EdgeAtAtomOnSide child .top edge := by
  rfl

theorem parent_iff_exists_bond (M : RawIncidence) (parent child : M.Atom) :
    M.Parent parent child ↔
      ∃ edge : M.Edge,
        M.edgeForm edge = .bond ∧
          M.EdgeAtAtomOnSide parent .bottom edge ∧
          M.EdgeAtAtomOnSide child .top edge := by
  rfl

theorem child_iff_parent (M : RawIncidence) (child parent : M.Atom) :
    M.Child child parent ↔ M.Parent parent child := by
  rfl

/-- The endpoints selected from a certified bond witness its orientation. -/
theorem BondOrientationWellFormed.parentVia_endpoints
    {M : RawIncidence} (h : M.BondOrientationWellFormed)
    (bond : M.BondEdge) :
    M.ParentVia bond.1 (h.parentAtom bond) (h.childAtom bond) := by
  refine ⟨bond.2, ?_, ?_⟩
  · rw [M.edgeAtAtomOnSide_iff]
    exact ⟨h.portOnSide bond .bottom, rfl,
      h.portSide_portOnSide bond .bottom,
      h.portEdge_portOnSide bond .bottom⟩
  · rw [M.edgeAtAtomOnSide_iff]
    exact ⟨h.portOnSide bond .top, rfl,
      h.portSide_portOnSide bond .top,
      h.portEdge_portOnSide bond .top⟩

/-- The bottom endpoint atom of an oriented bond is forced by the orientation
certificate. -/
theorem BondOrientationWellFormed.eq_parentAtom_of_parentVia
    {M : RawIncidence} (h : M.BondOrientationWellFormed)
    {edge : M.Edge} {parent child : M.Atom}
    (hvia : M.ParentVia edge parent child) :
    parent = h.parentAtom ⟨edge, hvia.1⟩ := by
  rcases (M.edgeAtAtomOnSide_iff parent .bottom edge).mp hvia.2.1 with
    ⟨port, hAtom, hSide, hEdge⟩
  have hcard := h.bottomPort_card edge hvia.1
  have hunique := Finset.card_eq_one_iff_existsUnique.mp hcard
  have hmem : port ∈ M.portsOfEdgeOnSide edge .bottom := by
    rw [M.mem_portsOfEdgeOnSide]
    exact ⟨hEdge, hSide⟩
  have hport : port = h.portOnSide (⟨edge, hvia.1⟩ : M.BondEdge) .bottom :=
    hunique.unique hmem (h.portOnSide_mem ⟨edge, hvia.1⟩ .bottom)
  calc
    parent = M.portAtom port := hAtom.symm
    _ = M.portAtom (h.portOnSide (⟨edge, hvia.1⟩ : M.BondEdge) .bottom) :=
      congrArg M.portAtom hport
    _ = h.parentAtom ⟨edge, hvia.1⟩ := rfl

/-- The top endpoint atom of an oriented bond is forced by the orientation
certificate. -/
theorem BondOrientationWellFormed.eq_childAtom_of_parentVia
    {M : RawIncidence} (h : M.BondOrientationWellFormed)
    {edge : M.Edge} {parent child : M.Atom}
    (hvia : M.ParentVia edge parent child) :
    child = h.childAtom ⟨edge, hvia.1⟩ := by
  rcases (M.edgeAtAtomOnSide_iff child .top edge).mp hvia.2.2 with
    ⟨port, hAtom, hSide, hEdge⟩
  have hcard := h.topPort_card edge hvia.1
  have hunique := Finset.card_eq_one_iff_existsUnique.mp hcard
  have hmem : port ∈ M.portsOfEdgeOnSide edge .top := by
    rw [M.mem_portsOfEdgeOnSide]
    exact ⟨hEdge, hSide⟩
  have hport : port = h.portOnSide (⟨edge, hvia.1⟩ : M.BondEdge) .top :=
    hunique.unique hmem (h.portOnSide_mem ⟨edge, hvia.1⟩ .top)
  calc
    child = M.portAtom port := hAtom.symm
    _ = M.portAtom (h.portOnSide (⟨edge, hvia.1⟩ : M.BondEdge) .top) :=
      congrArg M.portAtom hport
    _ = h.childAtom ⟨edge, hvia.1⟩ := rfl

/-- Parenthood is equivalently witnessed by a bond identity together with
its two uniquely derived endpoint atoms. Parallel bonds remain distinct
witnesses of the existential. -/
theorem BondOrientationWellFormed.parent_iff_exists_bondEdge
    {M : RawIncidence} (h : M.BondOrientationWellFormed)
    (parent child : M.Atom) :
    M.Parent parent child ↔
      ∃ bond : M.BondEdge,
        parent = h.parentAtom bond ∧ child = h.childAtom bond := by
  constructor
  · rintro ⟨edge, hvia⟩
    exact ⟨⟨edge, hvia.1⟩,
      h.eq_parentAtom_of_parentVia hvia,
      h.eq_childAtom_of_parentVia hvia⟩
  · rintro ⟨bond, hparent, hchild⟩
    subst parent
    subst child
    exact ⟨bond.1, h.parentVia_endpoints bond⟩

/-- A bond participating in `ParentVia` belongs to a particle line through
both endpoint incidences. -/
theorem exists_ports_of_parentVia (M : RawIncidence) {edge : M.Edge}
    {parent child : M.Atom} (h : M.ParentVia edge parent child) :
    ∃ bottomPort topPort : M.Port,
      M.portAtom bottomPort = parent ∧
        M.portSide bottomPort = .bottom ∧
        M.portEdge bottomPort = edge ∧
        M.portAtom topPort = child ∧
        M.portSide topPort = .top ∧
        M.portEdge topPort = edge := by
  rcases (M.edgeAtAtomOnSide_iff parent .bottom edge).mp h.2.1 with
    ⟨bottomPort, hbAtom, hbSide, hbEdge⟩
  rcases (M.edgeAtAtomOnSide_iff child .top edge).mp h.2.2 with
    ⟨topPort, htAtom, htSide, htEdge⟩
  exact ⟨bottomPort, topPort, hbAtom, hbSide, hbEdge,
    htAtom, htSide, htEdge⟩

/-- A parent bond is owned by a line incident to both endpoint atoms. -/
theorem exists_line_of_parentVia (M : RawIncidence) {edge : M.Edge}
    {parent child : M.Atom} (h : M.ParentVia edge parent child) :
    ∃ line : M.Line,
      (∃ port : M.Port,
        M.portAtom port = parent ∧
          M.lineOfEdge (M.portEdge port) = line) ∧
      (∃ port : M.Port,
        M.portAtom port = child ∧
          M.lineOfEdge (M.portEdge port) = line) := by
  rcases M.exists_ports_of_parentVia h with
    ⟨bottomPort, topPort, hbAtom, _, hbEdge, htAtom, _, htEdge⟩
  refine ⟨M.lineOfEdge edge, ?_, ?_⟩
  · exact ⟨bottomPort, hbAtom, by rw [hbEdge]⟩
  · exact ⟨topPort, htAtom, by rw [htEdge]⟩

/-- An atom is incident to an edge owned by a specified particle line. -/
def AtomOnLine (M : RawIncidence) (atom : M.Atom) (line : M.Line) : Prop :=
  ∃ port : M.Port,
    M.portAtom port = atom ∧
      M.lineOfEdge (M.portEdge port) = line

theorem atomOnLine_iff (M : RawIncidence) (atom : M.Atom) (line : M.Line) :
    M.AtomOnLine atom line ↔
      ∃ port : M.Port,
        M.portAtom port = atom ∧
          M.lineOfEdge (M.portEdge port) = line := by
  rfl

theorem parentVia_atomsOnLine (M : RawIncidence) {edge : M.Edge}
    {parent child : M.Atom} (h : M.ParentVia edge parent child) :
    M.AtomOnLine parent (M.lineOfEdge edge) ∧
      M.AtomOnLine child (M.lineOfEdge edge) := by
  rcases M.exists_ports_of_parentVia h with
    ⟨bottomPort, topPort, hbAtom, _, hbEdge, htAtom, _, htEdge⟩
  constructor
  · exact ⟨bottomPort, hbAtom, by rw [hbEdge]⟩
  · exact ⟨topPort, htAtom, by rw [htEdge]⟩

/-- Reflexive descendant membership from Definition 3.5(1). The arguments
are ordered `(descendant, ancestor)`. -/
def IsDescendant (M : RawIncidence) (descendant ancestor : M.Atom) : Prop :=
  Relation.ReflTransGen M.Parent ancestor descendant

/-- Reflexive ancestor membership from Definition 3.5(1). The arguments are
ordered `(ancestor, descendant)`. -/
def IsAncestor (M : RawIncidence) (ancestor descendant : M.Atom) : Prop :=
  Relation.ReflTransGen M.Parent ancestor descendant

/-- Definition 3.5(2): `lower` strictly precedes `upper` exactly when it is a
proper descendant of `upper`. -/
def Precedes (M : RawIncidence) (lower upper : M.Atom) : Prop :=
  Relation.TransGen M.Parent upper lower

/-- Short source-facing name for the strict order in Definition 3.5(2). -/
abbrev Prec (M : RawIncidence) := M.Precedes

/-- Definition 3.1(5b), expressed without choosing a numerical topological
order. Reversing all arrows has the same directed cycles, so this also rules
out return by iteratively taking children. -/
def ParentAcyclic (M : RawIncidence) : Prop :=
  ∀ atom : M.Atom, ¬ Relation.TransGen M.Parent atom atom

theorem transGen_child_iff_parent (M : RawIncidence)
    (child ancestor : M.Atom) :
    Relation.TransGen M.Child child ancestor ↔
      Relation.TransGen M.Parent ancestor child := by
  exact Relation.transGen_swap

theorem precedes_iff_transGen_child (M : RawIncidence)
    (lower upper : M.Atom) :
    M.Precedes lower upper ↔ Relation.TransGen M.Child lower upper := by
  exact (M.transGen_child_iff_parent lower upper).symm

theorem isDescendant_iff_isAncestor (M : RawIncidence)
    (descendant ancestor : M.Atom) :
    M.IsDescendant descendant ancestor ↔
      M.IsAncestor ancestor descendant := by
  rfl

theorem isDescendant_iff_eq_or_precedes (M : RawIncidence)
    (descendant ancestor : M.Atom) :
    M.IsDescendant descendant ancestor ↔
      descendant = ancestor ∨ M.Precedes descendant ancestor := by
  exact Relation.reflTransGen_iff_eq_or_transGen

theorem isAncestor_iff_eq_or_precedes (M : RawIncidence)
    (ancestor descendant : M.Atom) :
    M.IsAncestor ancestor descendant ↔
      descendant = ancestor ∨ M.Precedes descendant ancestor := by
  exact Relation.reflTransGen_iff_eq_or_transGen

@[refl] theorem isDescendant_refl (M : RawIncidence) (atom : M.Atom) :
    M.IsDescendant atom atom :=
  Relation.ReflTransGen.refl

@[refl] theorem isAncestor_refl (M : RawIncidence) (atom : M.Atom) :
    M.IsAncestor atom atom :=
  Relation.ReflTransGen.refl

theorem isDescendant_of_parent (M : RawIncidence) {parent child : M.Atom}
    (h : M.Parent parent child) : M.IsDescendant child parent :=
  Relation.ReflTransGen.single h

theorem isAncestor_of_parent (M : RawIncidence) {parent child : M.Atom}
    (h : M.Parent parent child) : M.IsAncestor parent child :=
  Relation.ReflTransGen.single h

theorem precedes_of_parent (M : RawIncidence) {parent child : M.Atom}
    (h : M.Parent parent child) : M.Precedes child parent :=
  Relation.TransGen.single h

theorem IsDescendant.trans (M : RawIncidence) {a b c : M.Atom}
    (hab : M.IsDescendant a b) (hbc : M.IsDescendant b c) :
    M.IsDescendant a c :=
  Relation.ReflTransGen.trans hbc hab

theorem IsAncestor.trans (M : RawIncidence) {a b c : M.Atom}
    (hab : M.IsAncestor a b) (hbc : M.IsAncestor b c) :
    M.IsAncestor a c :=
  Relation.ReflTransGen.trans hab hbc

theorem Precedes.trans (M : RawIncidence) {a b c : M.Atom}
    (hab : M.Precedes a b) (hbc : M.Precedes b c) : M.Precedes a c :=
  Relation.TransGen.trans hbc hab

theorem ParentAcyclic.precedes_irrefl {M : RawIncidence}
    (h : M.ParentAcyclic) (atom : M.Atom) : ¬ M.Precedes atom atom :=
  h atom

theorem ParentAcyclic.parent_ne {M : RawIncidence}
    (hAcyclic : M.ParentAcyclic) {parent child : M.Atom}
    (hParent : M.Parent parent child) : parent ≠ child := by
  intro hEq
  subst child
  exact hAcyclic.precedes_irrefl parent (M.precedes_of_parent hParent)

theorem ParentAcyclic.precedes_asymm {M : RawIncidence}
    (hAcyclic : M.ParentAcyclic) {a b : M.Atom}
    (hab : M.Precedes a b) : ¬ M.Precedes b a := by
  intro hba
  exact hAcyclic.precedes_irrefl a (Relation.TransGen.trans hba hab)

private theorem wellFounded_transGen_of_finite_acyclic
    {α : Type*} [Finite α] {relation : α → α → Prop}
    (h : ∀ atom, ¬ Relation.TransGen relation atom atom) :
    WellFounded (Relation.TransGen relation) := by
  letI : Std.Irrefl (Relation.TransGen relation) := ⟨h⟩
  haveI : IsStrictOrder α (Relation.TransGen relation) := {}
  rw [← Set.wellFoundedOn_univ]
  exact Set.finite_univ.wellFoundedOn

private theorem wellFounded_of_finite_acyclic
    {α : Type*} [Finite α] {relation : α → α → Prop}
    (h : ∀ atom, ¬ Relation.TransGen relation atom atom) :
    WellFounded relation := by
  exact (wellFounded_transGen_of_finite_acyclic h).mono
    (fun _ _ step => Relation.TransGen.single step)

theorem ParentAcyclic.child_transGen_irrefl {M : RawIncidence}
    (h : M.ParentAcyclic) (atom : M.Atom) :
    ¬ Relation.TransGen M.Child atom atom := by
  rw [M.transGen_child_iff_parent]
  exact h atom

/-- On the finite atom carrier, the paper's no-return condition supports
well-founded induction in the parent relation. -/
theorem ParentAcyclic.wellFounded_parent {M : RawIncidence}
    (h : M.ParentAcyclic) : WellFounded M.Parent :=
  wellFounded_of_finite_acyclic h

/-- On the finite atom carrier, the converse child relation is also
well-founded. -/
theorem ParentAcyclic.wellFounded_child {M : RawIncidence}
    (h : M.ParentAcyclic) : WellFounded M.Child :=
  wellFounded_of_finite_acyclic h.child_transGen_irrefl

/-- The strict descendant-first order from Definition 3.5 is well-founded. -/
theorem ParentAcyclic.wellFounded_precedes {M : RawIncidence}
    (h : M.ParentAcyclic) : WellFounded M.Precedes := by
  exact (wellFounded_transGen_of_finite_acyclic
    h.child_transGen_irrefl).mono fun lower upper hlower =>
      (M.precedes_iff_transGen_child lower upper).mp hlower

/-- Descendant-first induction, in the orientation used by later molecule
cutting arguments. -/
theorem ParentAcyclic.precedes_induction {M : RawIncidence}
    (h : M.ParentAcyclic) {motive : M.Atom → Prop} (atom : M.Atom)
    (step : ∀ current : M.Atom,
      (∀ lower : M.Atom, M.Precedes lower current → motive lower) →
        motive current) : motive atom :=
  h.wellFounded_precedes.induction atom step

/-- The reflexive descendant set `S_n` from Definition 3.5(1). -/
noncomputable def descendantsOf (M : RawIncidence) (atom : M.Atom) :
    Finset M.Atom := by
  classical
  exact M.atomFinset.filter fun candidate => M.IsDescendant candidate atom

/-- The reflexive ancestor set `Z_n` from Definition 3.5(1). -/
noncomputable def ancestorsOf (M : RawIncidence) (atom : M.Atom) :
    Finset M.Atom := by
  classical
  exact M.atomFinset.filter fun candidate => M.IsAncestor candidate atom

@[simp] theorem mem_descendantsOf (M : RawIncidence) (atom candidate : M.Atom) :
    candidate ∈ M.descendantsOf atom ↔ M.IsDescendant candidate atom := by
  classical
  simp [descendantsOf]

@[simp] theorem mem_ancestorsOf (M : RawIncidence) (atom candidate : M.Atom) :
    candidate ∈ M.ancestorsOf atom ↔ M.IsAncestor candidate atom := by
  classical
  simp [ancestorsOf]

@[simp] theorem self_mem_descendantsOf (M : RawIncidence) (atom : M.Atom) :
    atom ∈ M.descendantsOf atom := by
  rw [M.mem_descendantsOf]

@[simp] theorem self_mem_ancestorsOf (M : RawIncidence) (atom : M.Atom) :
    atom ∈ M.ancestorsOf atom := by
  rw [M.mem_ancestorsOf]

/-- A minimal member of a finite atom set in the paper's strict order. -/
def IsLowestIn (M : RawIncidence) (atoms : Finset M.Atom)
    (atom : M.Atom) : Prop :=
  atom ∈ atoms ∧ ∀ candidate ∈ atoms, ¬ M.Precedes candidate atom

/-- A maximal member of a finite atom set in the paper's strict order. -/
def IsHighestIn (M : RawIncidence) (atoms : Finset M.Atom)
    (atom : M.Atom) : Prop :=
  atom ∈ atoms ∧ ∀ candidate ∈ atoms, ¬ M.Precedes atom candidate

end RawIncidence

end Boltzmann.Molecule
