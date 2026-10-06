module

public import Boltzmann.Molecule.OvSegment
public import Boltzmann.Molecule.Recollision
public import Boltzmann.Molecule.Cutting.Degree
public import Mathlib.Data.ENat.Basic

/-!
# Definition 8.4: ov-adjacency, ov-connectedness and ov-distance

Locked source: arXiv:2408.07818v3, Definition 8.4, printed page 69:

> "(1) Ov-adjacency. We define two atoms `n1` and `n2` to be ov-adjacent, if
> they are connected by an ov-segment; if `n1` is an ancestor (resp.
> descendant) of `n2` along this ov-segment, we say it is an ov-parent (resp.
> ov-child) of `n2`.
> (2) Ov-connectedness. For a subset `A ⊆ M`, we say it is ov-connected if for
> any two atoms `n, n' ∈ A` there exist atoms `nj ∈ M` (`0 ≤ j ≤ q`) such that
> `(n0, nq) = (n, n')` and `nj` is ov-adjacent with `nj+1`. The maximal
> ov-connected subsets of `A` are called ov-components of `A`.
> (3) Ov-distance. Finally, define the ov-distance of two subsets `B, B' ⊆ M`
> to be the minimal `q` such that there exist atoms `nj ∈ A` (`0 ≤ j ≤ q`)
> such that `(n0, nq) ∈ B × B'` and `nj` is ov-adjacent with `nj+1`."

Recall Definition 3.1(4): an ov-segment is a path between two atoms all of
whose INTERMEDIATE atoms are O-atoms, contained in a single particle line.
Ov-parenthood is therefore exactly a descent from a bottom edge of the
ancestor to a top edge of the descendant through finitely many serial
passages at O-atoms, which is the committed relation
`RawIncidence.OSerialNext`.  The zero-step case is an ordinary bond, so
`Parent` implies `OvParent`, proved below.

PRINTED-TEXT NOTE, recorded and not corrected.  Clause (2) allows the
intermediate atoms `nj` to range over the ambient `M`, while clause (3)
writes `nj ∈ A` for subsets `B, B'` of `M` with no `A` in scope.  Both are
formalized here with the intermediate atoms ranging over the ambient
molecule, which is the reading clause (2) prints and the only one under
which clause (3) type-checks.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

namespace RawIncidence

variable {M : RawIncidence}

/-! ## Ov-parenthood and ov-adjacency -/

/-- Definition 8.4(1): `parent` is an ov-parent of `child` when a bottom edge
at `parent` is reached from a top edge at `child` by serial passages through
O-atoms.  The reflexive case is an ordinary bond. -/
def OvParent (M : RawIncidence) (parent child : M.Atom) : Prop :=
  ∃ upper lower : M.Edge,
    M.EdgeAtAtomOnSide parent .bottom upper ∧
      M.EdgeAtAtomOnSide child .top lower ∧
      Relation.ReflTransGen M.OSerialNext lower upper

/-- Definition 8.4(1): `child` is an ov-child of `parent` exactly when
`parent` is an ov-parent of `child`. -/
def OvChild (M : RawIncidence) (child parent : M.Atom) : Prop :=
  M.OvParent parent child

/-- Definition 8.4(1): two atoms are ov-adjacent when one is an ov-parent of
the other. -/
def OvAdjacent (M : RawIncidence) (first second : M.Atom) : Prop :=
  M.OvParent first second ∨ M.OvParent second first

theorem ovAdjacent_symm {first second : M.Atom}
    (h : M.OvAdjacent first second) : M.OvAdjacent second first :=
  h.symm

theorem ovAdjacent_of_ovParent {parent child : M.Atom}
    (h : M.OvParent parent child) : M.OvAdjacent parent child :=
  Or.inl h

theorem ovAdjacent_of_ovChild {child parent : M.Atom}
    (h : M.OvChild child parent) : M.OvAdjacent child parent :=
  Or.inr h

/-- An ordinary bond is the zero-passage case of ov-parenthood. -/
theorem ovParent_of_parentVia {edge : M.Edge} {parent child : M.Atom}
    (h : M.ParentVia edge parent child) : M.OvParent parent child :=
  ⟨edge, edge, h.2.1, h.2.2, Relation.ReflTransGen.refl⟩

/-- Definition 3.1(1c) parenthood implies ov-parenthood. -/
theorem ovParent_of_parent {parent child : M.Atom}
    (h : M.Parent parent child) : M.OvParent parent child := by
  obtain ⟨edge, hvia⟩ := h
  exact M.ovParent_of_parentVia hvia

theorem ovAdjacent_of_bondAdjacent {first second : M.Atom}
    (h : M.BondAdjacent first second) : M.OvAdjacent first second := by
  rcases h with hparent | hparent
  · exact Or.inl (M.ovParent_of_parent hparent)
  · exact Or.inr (M.ovParent_of_parent hparent)

/-- Ov-adjacent atoms lie on a common particle line: the traversed edges all
belong to one maximal ov-segment, hence to one line. -/
theorem lineOfEdge_eq_of_ovParent {parent child : M.Atom}
    (h : M.OvParent parent child) :
    ∃ upper lower : M.Edge,
      M.EdgeAtAtomOnSide parent .bottom upper ∧
        M.EdgeAtAtomOnSide child .top lower ∧
        M.lineOfEdge lower = M.lineOfEdge upper := by
  obtain ⟨upper, lower, hupper, hlower, hchain⟩ := h
  refine ⟨upper, lower, hupper, hlower, ?_⟩
  clear hupper hlower
  induction hchain with
  | refl => rfl
  | tail _ hstep ih => exact ih.trans (M.lineOfEdge_eq_of_oSerialNext hstep)

/-- The edges witnessing ov-parenthood lie in one maximal ov-segment. -/
theorem sameMaximalOvSegment_of_ovParent {parent child : M.Atom}
    (h : M.OvParent parent child) :
    ∃ upper lower : M.Edge,
      M.EdgeAtAtomOnSide parent .bottom upper ∧
        M.EdgeAtAtomOnSide child .top lower ∧
        M.SameMaximalOvSegment lower upper := by
  obtain ⟨upper, lower, hupper, hlower, hchain⟩ := h
  refine ⟨upper, lower, hupper, hlower, ?_⟩
  clear hupper hlower
  induction hchain with
  | refl => exact M.sameMaximalOvSegment_refl _
  | tail _ hstep ih => exact ih.trans (M.sameMaximalOvSegment_of_oSerialNext hstep)

/-! ## Ov-connectedness and ov-components -/

/-- Ambient ov-connectivity: finitely many ov-adjacency steps through atoms of
the whole molecule, as printed in Definition 8.4(2). -/
def OvConnected (M : RawIncidence) (first second : M.Atom) : Prop :=
  Relation.ReflTransGen M.OvAdjacent first second

theorem ovConnected_refl (atom : M.Atom) : M.OvConnected atom atom :=
  Relation.ReflTransGen.refl

theorem ovConnected_symm {first second : M.Atom}
    (h : M.OvConnected first second) : M.OvConnected second first := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih =>
      exact Relation.ReflTransGen.trans
        (Relation.ReflTransGen.single (M.ovAdjacent_symm hstep)) ih

theorem ovConnected_trans {first second third : M.Atom}
    (hfirst : M.OvConnected first second) (hsecond : M.OvConnected second third) :
    M.OvConnected first third :=
  Relation.ReflTransGen.trans hfirst hsecond

theorem ovConnected_of_ovAdjacent {first second : M.Atom}
    (h : M.OvAdjacent first second) : M.OvConnected first second :=
  Relation.ReflTransGen.single h

/-- Definition 8.4(2): a subset is ov-connected when any two of its atoms are
joined by ov-adjacency steps through the ambient molecule. -/
def IsOvConnected (M : RawIncidence) (A : Finset M.Atom) : Prop :=
  ∀ first ∈ A, ∀ second ∈ A, M.OvConnected first second

theorem isOvConnected_empty : M.IsOvConnected (∅ : Finset M.Atom) := by
  intro first hfirst
  exact absurd hfirst (Finset.notMem_empty first)

theorem isOvConnected_singleton (atom : M.Atom) :
    M.IsOvConnected ({atom} : Finset M.Atom) := by
  intro first hfirst second hsecond
  rw [Finset.mem_singleton] at hfirst hsecond
  subst hfirst
  subst hsecond
  exact M.ovConnected_refl _

/-- The ov-component of `A` containing a given atom: the atoms of `A`
ov-connected to it. -/
noncomputable def ovComponentOf (M : RawIncidence) (A : Finset M.Atom)
    (anchor : M.Atom) : Finset M.Atom := by
  classical
  exact A.filter fun atom => M.OvConnected anchor atom

@[simp] theorem mem_ovComponentOf (M : RawIncidence) (A : Finset M.Atom)
    (anchor atom : M.Atom) :
    atom ∈ M.ovComponentOf A anchor ↔ atom ∈ A ∧ M.OvConnected anchor atom := by
  classical
  simp [ovComponentOf]

theorem ovComponentOf_subset (M : RawIncidence) (A : Finset M.Atom)
    (anchor : M.Atom) : M.ovComponentOf A anchor ⊆ A := by
  intro atom hatom
  exact ((M.mem_ovComponentOf A anchor atom).mp hatom).1

/-- Every ov-component is ov-connected. -/
theorem isOvConnected_ovComponentOf (M : RawIncidence) (A : Finset M.Atom)
    (anchor : M.Atom) : M.IsOvConnected (M.ovComponentOf A anchor) := by
  intro first hfirst second hsecond
  have hfirst' := ((M.mem_ovComponentOf A anchor first).mp hfirst).2
  have hsecond' := ((M.mem_ovComponentOf A anchor second).mp hsecond).2
  exact M.ovConnected_trans (M.ovConnected_symm hfirst') hsecond'

/-- An ov-component is maximal: any atom of `A` ov-connected to a member
already belongs to it. -/
theorem mem_ovComponentOf_of_ovConnected (M : RawIncidence) (A : Finset M.Atom)
    {anchor member atom : M.Atom} (hmember : member ∈ M.ovComponentOf A anchor)
    (hatom : atom ∈ A) (hconnected : M.OvConnected member atom) :
    atom ∈ M.ovComponentOf A anchor := by
  have hanchor := ((M.mem_ovComponentOf A anchor member).mp hmember).2
  exact (M.mem_ovComponentOf A anchor atom).mpr
    ⟨hatom, M.ovConnected_trans hanchor hconnected⟩

/-- The ov-components of `A` as a finite family. -/
noncomputable def ovComponents (M : RawIncidence) (A : Finset M.Atom) :
    Finset (Finset M.Atom) := by
  classical
  exact A.image (M.ovComponentOf A)

@[simp] theorem mem_ovComponents (M : RawIncidence) (A : Finset M.Atom)
    (component : Finset M.Atom) :
    component ∈ M.ovComponents A ↔
      ∃ anchor ∈ A, M.ovComponentOf A anchor = component := by
  classical
  simp [ovComponents]

/-- The ov-components cover `A`. -/
theorem exists_mem_ovComponents (M : RawIncidence) (A : Finset M.Atom)
    {atom : M.Atom} (hatom : atom ∈ A) :
    ∃ component ∈ M.ovComponents A, atom ∈ component :=
  ⟨M.ovComponentOf A atom, (M.mem_ovComponents A _).mpr ⟨atom, hatom, rfl⟩,
    (M.mem_ovComponentOf A atom atom).mpr ⟨hatom, M.ovConnected_refl atom⟩⟩

/-! ## Ov-distance -/

/-- The number of ov-adjacency steps realized by a chain, as a predicate on
natural numbers. -/
def OvReachableIn (M : RawIncidence) : ℕ → M.Atom → M.Atom → Prop
  | 0, first, second => first = second
  | (q + 1), first, second =>
      ∃ middle : M.Atom, M.OvAdjacent first middle ∧ M.OvReachableIn q middle second

theorem ovConnected_of_ovReachableIn {q : ℕ} {first second : M.Atom}
    (h : M.OvReachableIn q first second) : M.OvConnected first second := by
  induction q generalizing first with
  | zero =>
      change first = second at h
      subst h
      exact M.ovConnected_refl first
  | succ q ih =>
      obtain ⟨middle, hstep, hrest⟩ := h
      exact M.ovConnected_trans (M.ovConnected_of_ovAdjacent hstep) (ih hrest)

/-- The step counts realizing a chain from `B` to `B'`. -/
def ovChainLengths (M : RawIncidence) (B B' : Finset M.Atom) : Set ℕ∞ :=
  {n : ℕ∞ | ∃ q : ℕ, (q : ℕ∞) = n ∧
    ∃ first ∈ B, ∃ second ∈ B', M.OvReachableIn q first second}

/-- Definition 8.4(3): the ov-distance between two subsets is the least number
of ov-adjacency steps joining them, and is `⊤` when no chain exists. -/
noncomputable def ovDistance (M : RawIncidence) (B B' : Finset M.Atom) : ℕ∞ :=
  sInf (M.ovChainLengths B B')

/-- Definition 8.4(3): intersecting subsets are at ov-distance zero. -/
theorem ovDistance_eq_zero_of_mem (M : RawIncidence) {B B' : Finset M.Atom}
    {atom : M.Atom} (hB : atom ∈ B) (hB' : atom ∈ B') :
    M.ovDistance B B' = 0 := by
  refine le_antisymm ?_ (by exact zero_le)
  have hmem : (0 : ℕ∞) ∈ M.ovChainLengths B B' :=
    ⟨0, by simp, atom, hB, atom, hB', rfl⟩
  exact sInf_le hmem

/-- A realized chain bounds the ov-distance. -/
theorem ovDistance_le_of_ovReachableIn (M : RawIncidence) {B B' : Finset M.Atom}
    {q : ℕ} {first second : M.Atom} (hfirst : first ∈ B) (hsecond : second ∈ B')
    (h : M.OvReachableIn q first second) : M.ovDistance B B' ≤ (q : ℕ∞) :=
  sInf_le ⟨q, rfl, first, hfirst, second, hsecond, h⟩

/-- A finite ov-distance produces ov-connected representatives. -/
theorem exists_ovConnected_of_ovDistance_ne_top (M : RawIncidence)
    {B B' : Finset M.Atom} (h : M.ovDistance B B' ≠ ⊤) :
    ∃ first ∈ B, ∃ second ∈ B', M.OvConnected first second := by
  by_contra hcontra
  apply h
  have hempty : M.ovChainLengths B B' = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    rintro n ⟨q, _, first, hfirst, second, hsecond, hchain⟩
    exact hcontra ⟨first, hfirst, second, hsecond,
      M.ovConnected_of_ovReachableIn hchain⟩
  unfold ovDistance
  rw [hempty]
  exact sInf_empty

end RawIncidence

end Boltzmann.Molecule
