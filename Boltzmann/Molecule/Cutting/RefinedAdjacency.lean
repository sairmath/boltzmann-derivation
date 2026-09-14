import Boltzmann.Molecule.Cutting.PLAscentBase
import Boltzmann.Molecule.Cutting.Prop1215Counting
import Boltzmann.Molecule.LineCollisionGraph
import Boltzmann.Molecule.LineTraversalAtomOrder
import Boltzmann.Molecule.Clusters

/-!
# The bond adjacency of the refined molecule

Locked source: arXiv:2408.07818v3.

## WHAT THIS RELATION IS NOT

`RefinedBondAdjacent` is NOT the adjacency of the refined molecule `M~_l'`.
It is a COARSENING of it.  Definition 8.1(1) joins `n_1` to `n_3` and `n_2`
to `n_4`, that is across the SERIAL pairs at the deleted O-atom;
`DeletedBondChain.bridge` records no seriality, so at an O-atom lying on two
particle lines it also joins atoms the print never joins -- a compiled probe
exhibits two atoms sharing no particle line that this relation makes
adjacent.  The relation is therefore a SUPERSET of the printed one.

Two consequences, and they pull in opposite directions.  The results proved
below are WEAKER than their printed counterparts, not false: "a particle line
meets at most one component" over a coarser adjacency is a weaker statement,
and it is what `RefinedRemark105` asserts.  Every chain the proofs below
actually build comes from a real `LineTraversal`, whose `step` carries
`M.SerialAt` at each interior atom, so those chains ARE serial; the coarseness
is in the type, not in the arguments.

But component COUNTS move the wrong way: a coarser adjacency gives larger
components and smaller counts, which is the direction that would silently
weaken a counting lemma.  So, until `bridge` records seriality, NO DOWNSTREAM
MODULE MAY COUNT `RefinedBondComponent`, and none does.

## The limitation this module closes

This development models deleting and cutting by shrinking an atom set inside
the ambient molecule `M`.  Definition 8.1(1), printed page 67, verbatim:

> "Delete an O-atom.  Let `o` be an O-atom with 4 edges `e_i` (`1 <= i <= 4`)
> connected to other atoms `n_i`, where `e_1` and `e_3` are serial and same for
> `e_2` and `e_4`.  By deleting the O-atom `o`, we remove `o` and the 4 edges
> `e_j` from `M`, and add two bonds `e'_1` between `n_1` and `n_3`, and `e'_2`
> between `n_2` and `n_4`, with the same top/bottom assignment as `(e_1, e_3)`
> and `(e_2, e_4)`.  Here if some `n_i` is absent, say `e_3` is a free end at
> `o`, then the bond `(e_1, e_3)` should be replaced by a free end at `n_1`,
> etc."

`RawIncidence.BondAdjacent` of `Boltzmann.Molecule.Recollision` never adds
those replacement bonds: it is the adjacency of `M`, and
`LayerData.Refinement` of `Boltzmann.Molecule.Cutting.RefinedLayers` only marks
a set `deleted` of atoms inside `M`.  Definition 12.8(1), printed page 137,
refines a layer exactly by deleting O-atoms this way:

> "Recall all the clusters (i.e. C-molecules) in `M_l'`.  We repeatedly delete
> O-atoms in `M_l'`, as long as each deletion disconnects two cyclic clusters
> `Q_j` (i.e. these two clusters belong to different components after
> deletion), until no more O-atoms can be deleted."

So after refining, two survivors of one particle line separated only by
deleted O-atoms are joined in the print and not joined by `BondAdjacent`.
That this really is a gap and not an artefact is settled, not guessed, by two
compiled probes kept outside the repository: one derives from
`LinePathWellFormed` alone that `BondAdjacent` can never bridge a deleted atom
along a line's own edges, and one exhibits a three-atom molecule carrying a
refinement satisfying every `Refinement.WellFormed` field on which
`b1213Remark105 Rf.survivors` is false.

`Boltzmann/Molecule/Cutting/PostCutAdjacency.lean` solved the analogous
problem for CUTTING: it defined the adjacency that survives a cut, proved it
refines the ambient one, and proved the two agree where the paper needs them
to.  This module does the same for REFINING, in the opposite direction: the
refined molecule has MORE adjacency than the ambient one, not less, so the
inclusions below all run the other way.

## What is defined

* `DeletedBondChain M D a b`: a chain of bonds of `M` from `a` to `b` all of
  whose INTERIOR atoms lie in `D`.  This is the ITERATED form of the printed
  single deletion: one `bridge` constructor is one application of Definition
  8.1(1)'s replacement bond `e'_1` or `e'_2`, and Definition 12.8(1) deletes
  "until no more O-atoms can be deleted", so the chain may be long.
* `RefinedBondAdjacent M R`: `DeletedBondChain M R.deleted` between two atoms
  that both survive Definition 12.8(1).
* `RefinedSameComponentWithin`, `refinedComponentOfAtomIn`,
  `RefinedBondComponent`, `refinedComponentOfClass`: the induced connectivity,
  components and component quotient, mirroring `SameBondComponentWithin`,
  `componentOfAtomIn`, `BondComponent` and `componentOfClass`.
* `RefinedRemark105` and `RefinedRemark105Pos`: Remark 10.5(i) read over the
  refined adjacency, in the two spellings `b1213Remark105` (a quotient
  statement) and `c1215Remark105` (a connectivity statement) already used in
  this repository; `refinedRemark105_iff_pos` is the bridge.

### Where this definition is coarser than the print

Definition 8.1(1) joins `n_1` to `n_3` and `n_2` to `n_4`, that is, it joins
only the two atoms sitting at the two ends of a SERIAL pair of edges at `o`.
`DeletedBondChain` does not record the serial pairing: it allows any two bonds
meeting at a deleted atom to be composed.  It therefore CONTAINS every printed
replacement bond and possibly more, so `RefinedRemark105` proved below is a
weaker statement than the printed Remark 10.5(i) would be over the exact
refined molecule.  The chains actually produced by the theorems of this file
run along one particle line, where the two bonds meeting at the bridged atom
are the serial pair at it (that is what `LineTraversal.step` carries), so the
extra coarseness is not exploited; but it is not recorded in the type, and it
is disclosed here rather than claimed away.

## What is proved

* Structure: `refinedBondAdjacent_of_bondAdjacent` (ambient adjacency between
  two survivors is refined adjacency, with empty interior),
  `refinedBondAdjacent_symm`, `mem_of_refinedBondAdjacent` (the relation lives
  on `R.survivors`), and
  `componentOfAtomIn_subset_refinedComponentOfAtomIn` (the induced components
  CONTAIN the ambient ones restricted to survivors).
* `refinedSameComponentWithin_of_lineParentChain`: THE UNCONDITIONAL CORE.
  Along a chain of parent bonds of `M`, deleted atoms never separate: a
  maximal run of deleted atoms between two atoms of the carrier set is exactly
  one `DeletedBondChain`, hence one refined adjacency.  Only
  `A subset R.survivors` and the surviving atoms of the chain being in `A` are
  used.
* `refinedRemark105Pos_of_survivorLineConvex` and
  `refinedRemark105_of_survivorLineConvex`: Remark 10.5(i) over the refined
  adjacency for any `A subset R.survivors` satisfying `RaSurvivorLineConvex`,
  that is, such that every SURVIVING atom between two atoms of `A` on one
  particle line is in `A`.  The hypothesis constrains only surviving
  between-atoms, so it is NOT the printed convexity of the first sentence of
  Remark 10.5, and it is NOT the hypothesis `r105LineConvex Rf.survivors`
  refuted by the probe.
* `refinedRemark105_survivors`: **the prize.**  Remark 10.5(i) over the refined
  adjacency for `R.survivors` itself, from `LinePathWellFormed` alone.  Over
  the ambient adjacency this exact statement is FALSE, by the probe.
* `refinedRemark105_of_atomLayerConvex` and its corollaries
  (`refinedRemark105_survivingLayer`,
  `refinedRemark105_atomsThinIio_of_index_zero`,
  `refinedRemark105_survivors_inter_atomsIcc`): Remark 10.5(i) over the refined adjacency for every set cut out of
  `R.survivors` by an order-convex condition on the ORIGINAL layer, from
  `LinePathWellFormed` and `data.ParentLayersMonotone` alone.  No convexity
  certificate is used: `ParentLayersMonotone` is a statement about all atoms of
  `M`, deleted ones included, so it chains across deletions.

## What is NOT proved, and exactly why

Remark 10.5(i) over the refined adjacency for a general THIN layer interval
`M~_[z:x]` is NOT proved here.  The step that fails is the index half of
`Refinement.WellFormed.thinLayer_le_of_parent` of `RefinedLayers.lean`.  That
lemma reads the index through the field

  `parent_index_le : forall a in survivors, forall b in survivors,
     M.Parent a b -> atomLayer a = atomLayer b -> index b <= index a`

whose bond `M.Parent a b` is an AMBIENT bond.  A chain along a particle line
that passes through a deleted atom has no ambient bond joining the survivors on
its two sides, so `parent_index_le` does not chain across a deletion, and the
thin layer of a surviving atom between two atoms of a thin interval is not
pinned down.  The original layer half of the same lemma is unaffected, because
`data.ParentLayersMonotone` holds for every atom of `M`; that is why the
`atomLayer`-convex family above goes through unconditionally.

The missing input is named `RefinedParentIndexLe` below.  It is exactly
`parent_index_le` with the ambient `M.Parent` replaced by the refined
parenthood `DeletedParentChain`, which is what Lemma 12.7(ii), printed page
136, verbatim

> "(ii) if `k < k'` then no atom in `M_(k)` can be parent of any atom in
> `M_(k')`"

asserts in the print: Definition 12.8(2) applies Lemma 12.7 to a component `Q`
of `M~_l'`, that is, to the molecule AFTER the deletions of Definition 12.8(1),
whose bonds already include the replacement bonds of Definition 8.1(1).
`refinedParentIndexLe_parent_index_le` records that the named input implies the
existing ambient field, so it is a strengthening of `Refinement.WellFormed`, not an
alternative to it.  Nothing in this file assumes it: it appears only as an
explicit hypothesis of `refinedRemark105_of_thinLayerConvex` and its thin
interval corollaries, which are therefore CONDITIONAL results and are labelled
as such.

## Relationship to the assumed fields of `b1213Hypotheses`

`Boltzmann/Molecule/Cutting/Prop1213Bounds.lean` carries seven `remark105...`
fields -- `remark105AtomsAt`, `remark105Survivors`, `remark105AboveU`,
`remark105AboveD`, `remark105Closed`, `remark105HalfOpen`, `remark105Middle`.
Every one of them is about `M.b1213Remark105`, which is Remark 10.5(i) over the
AMBIENT `BondAdjacent`.  The theorems of this file are about
`M.RefinedRemark105`, which is Remark 10.5(i) over `RefinedBondAdjacent`.
These are different predicates.  The implication runs the wrong way for
discharging anything: `refinedRemark105_of_b1213Remark105` derives the refined
statement FROM the ambient one, never the other way round, so

  **nothing in this file discharges any of those seven fields as they stand.**

Indeed `remark105Survivors` cannot be discharged at all: the probe exhibits a
molecule, a layer data and a `Refinement.WellFormed` refinement on which
`b1213Remark105 Rf.survivors` is false.  What would have to change for
`refinedRemark105_survivors` to discharge it is that the consumers of those
fields be restated over the refined adjacency: the component quotient
`M.BondComponent A` used by `b1213Remark105`, by `componentOfClass` and by the
counting lemmas of `PLAscentBase.lean` and `Prop1213Bounds.lean` would have to
become `M.RefinedBondComponent R A`, and every count of components of a thin
layer would then count refined components.  That is a change to
`Prop1213Bounds.lean` and to everything upstream of it, and it is NOT made
here: this file creates no new declaration in any existing module and edits
none.  Whether the downstream bounds survive that restatement -- refined
components are coarser, so component COUNTS can only drop, but the forest
hypotheses of `Refinement.WellFormed` are stated for the ambient adjacency and
would have to be re-examined -- is not settled by anything proved here, and is
not claimed.

## Conventions of this repository

Naming the relation "refined", and reading the output of Definition 12.8 as a
marked subset of the ambient `M`, are conventions of this development,
following `RefinedLayers.lean`; the printed text speaks of a molecule `M~_l'`
in its own right and not of a relation on the atoms of `M`.
-/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1000000

namespace Boltzmann.Molecule

namespace RawIncidence

variable {M : RawIncidence}

/-! ## Definition 8.1(1) iterated: chains of bonds through deleted atoms -/

/-- **Definition 8.1(1), printed page 67, iterated.**  A chain of bonds of `M`
from `a` to `b` all of whose INTERIOR atoms lie in `D`.

`direct` is a bond of `M` itself, a chain with no interior atom at all.
`bridge h hm rest` is one application of the printed clause: a bond joins `a`
to a deleted atom `m`, and the chain continues from `m`.  Reading the two
constructors together, `DeletedBondChain M D a b` says that `a` and `b` are
joined by bonds `a - m_1 - ... - m_k - b` of `M` with every `m_i` in `D`.

One `bridge` step is the printed replacement bond: deleting the O-atom `o`
"remove[s] `o` and the 4 edges `e_j` from `M`, and add[s] two bonds `e'_1`
between `n_1` and `n_3`, and `e'_2` between `n_2` and `n_4`".  The chain is the
ITERATED form of that single deletion, which is what Definition 12.8(1),
printed page 137, needs: it deletes O-atoms "until no more O-atoms can be
deleted", so several deleted atoms can sit in a row and the replacement bonds
compose.

As recorded in this file's header, the printed clause joins only the two ends
of a SERIAL pair of edges at `o`, and this relation does not record that
pairing; it is therefore at least as coarse as the printed refined
adjacency. -/
inductive DeletedBondChain (M : RawIncidence) (D : Finset M.Atom) :
    M.Atom → M.Atom → Prop where
  /-- A bond of `M`: a chain with no interior atom. -/
  | direct {a b : M.Atom} (h : M.BondAdjacent a b) : DeletedBondChain M D a b
  /-- One printed replacement bond: step across the deleted atom `m`. -/
  | bridge {a m b : M.Atom} (h : M.BondAdjacent a m) (hm : m ∈ D)
      (rest : DeletedBondChain M D m b) : DeletedBondChain M D a b

/-- A chain through deleted atoms may be extended at its far end across a
deleted atom.  This is the same `bridge` step taken from the other side. -/
theorem DeletedBondChain.snoc {D : Finset M.Atom} {a b c : M.Atom}
    (h : DeletedBondChain M D a b) :
    b ∈ D → M.BondAdjacent b c → DeletedBondChain M D a c := by
  induction h with
  | direct hab => exact fun hb hbc => .bridge hab hb (.direct hbc)
  | bridge hx hmx _ ih => exact fun hb hbc => .bridge hx hmx (ih hb hbc)

/-- Chains through deleted atoms are symmetric: the printed replacement bond
is a bond, and bonds carry no direction in `BondAdjacent`. -/
theorem DeletedBondChain.symm {D : Finset M.Atom} {a b : M.Atom}
    (h : DeletedBondChain M D a b) : DeletedBondChain M D b a := by
  induction h with
  | direct hab => exact .direct (M.bondAdjacent_symm hab)
  | bridge hx hmx _ ih => exact ih.snoc hmx (M.bondAdjacent_symm hx)

/-- Two chains through deleted atoms compose when the atom they meet at is
itself deleted.  This is the composition of repeated deletions. -/
theorem DeletedBondChain.trans_of_mem {D : Finset M.Atom} {a b c : M.Atom}
    (h2 : DeletedBondChain M D b c) :
    DeletedBondChain M D a b → b ∈ D → DeletedBondChain M D a c := by
  induction h2 with
  | direct hbc => exact fun h1 hb => h1.snoc hb hbc
  | bridge hbm hm _ ih => exact fun h1 hb => ih (h1.snoc hb hbm) hm

/-! ## The adjacency of the refined molecule -/

/-- **The bond adjacency of the molecule produced by Definition 12.8(1).**
Two atoms are refined adjacent when both survive the deletions and they are
joined by a chain of bonds of `M` all of whose interior atoms are deleted.

The two membership conjuncts are Definition 12.8's "the atoms and edges of
`M~_l'` are the same as `M_l'` except some O-atoms being deleted", printed page
137 -- that sentence is in the definition's PREAMBLE, not in clause (1):
the relation is a relation on the atoms of the refined molecule.  The
chain is Definition 8.1(1)'s replacement bonds, iterated; see
`DeletedBondChain`. -/
def RefinedBondAdjacent (M : RawIncidence) {data : LayerData M}
    (R : data.Refinement) (a b : M.Atom) : Prop :=
  a ∈ R.survivors ∧ b ∈ R.survivors ∧ DeletedBondChain M R.deleted a b

/-- Refined adjacency is symmetric, because `DeletedBondChain` is. -/
theorem refinedBondAdjacent_symm (M : RawIncidence) {data : LayerData M}
    {R : data.Refinement} {a b : M.Atom} (h : M.RefinedBondAdjacent R a b) :
    M.RefinedBondAdjacent R b a :=
  ⟨h.2.1, h.1, h.2.2.symm⟩

/-- Refined adjacent atoms both survive Definition 12.8(1): the relation really
lives on `R.survivors`. -/
theorem mem_of_refinedBondAdjacent (M : RawIncidence) {data : LayerData M}
    {R : data.Refinement} {a b : M.Atom} (h : M.RefinedBondAdjacent R a b) :
    a ∈ R.survivors ∧ b ∈ R.survivors :=
  ⟨h.1, h.2.1⟩

/-- **A bond of `M` between two survivors is a bond of the refined molecule**:
the chain with empty interior.  This is the inclusion that runs OPPOSITE to
`PostCutAdjacency.bondAdjacent_of_postCutBondAdjacent`: a cut destroys bonds,
so post-cut adjacency implies ambient adjacency, whereas refining ADDS the
replacement bonds of Definition 8.1(1), so ambient adjacency implies refined
adjacency.  The converse fails, which is the whole point of this module. -/
theorem refinedBondAdjacent_of_bondAdjacent (M : RawIncidence)
    {data : LayerData M} {R : data.Refinement} {a b : M.Atom}
    (ha : a ∈ R.survivors) (hb : b ∈ R.survivors) (h : M.BondAdjacent a b) :
    M.RefinedBondAdjacent R a b :=
  ⟨ha, hb, .direct h⟩

/-- **The printed replacement bond itself.**  Two survivors joined through a
single deleted atom are refined adjacent.  This is exactly the bond `e'_1` of
Definition 8.1(1), printed page 67, and it is the adjacency the ambient
`BondAdjacent` is missing. -/
theorem refinedBondAdjacent_bridge (M : RawIncidence) {data : LayerData M}
    {R : data.Refinement} {a m b : M.Atom} (ha : a ∈ R.survivors)
    (hb : b ∈ R.survivors) (hm : m ∈ R.deleted) (ham : M.BondAdjacent a m)
    (hmb : M.BondAdjacent m b) : M.RefinedBondAdjacent R a b :=
  ⟨ha, hb, .bridge ham hm (.direct hmb)⟩

/-! ## The components of the refined molecule -/

/-- Connectivity inside a carrier set `A` through the bonds of the refined
molecule.  This is `SameBondComponentWithin` of
`Boltzmann.Molecule.Recollision` with the ambient adjacency replaced by the
refined one; the subtype carrier enforces the path restriction to `A` at every
intermediate atom exactly as there. -/
def RefinedSameComponentWithin (M : RawIncidence) {data : LayerData M}
    (R : data.Refinement) (A : Finset M.Atom) (a b : M.AtomIn A) : Prop :=
  Relation.EqvGen (fun x y : M.AtomIn A => M.RefinedBondAdjacent R x.1 y.1) a b

/-- One refined bond inside the carrier set already joins its endpoints. -/
theorem refinedSameComponentWithin_rel (M : RawIncidence) {data : LayerData M}
    {R : data.Refinement} {A : Finset M.Atom} (x y : M.AtomIn A)
    (h : M.RefinedBondAdjacent R x.1 y.1) :
    M.RefinedSameComponentWithin R A x y :=
  Relation.EqvGen.rel x y h

/-- Refined connectivity is reflexive. -/
theorem refinedSameComponentWithin_refl (M : RawIncidence)
    {data : LayerData M} {R : data.Refinement} {A : Finset M.Atom}
    (x : M.AtomIn A) : M.RefinedSameComponentWithin R A x x :=
  Relation.EqvGen.refl x

/-- Refined connectivity is symmetric. -/
theorem refinedSameComponentWithin_symm (M : RawIncidence)
    {data : LayerData M} {R : data.Refinement} {A : Finset M.Atom}
    {x y : M.AtomIn A} (h : M.RefinedSameComponentWithin R A x y) :
    M.RefinedSameComponentWithin R A y x :=
  Relation.EqvGen.symm x y h

/-- Refined connectivity is transitive. -/
theorem refinedSameComponentWithin_trans (M : RawIncidence)
    {data : LayerData M} {R : data.Refinement} {A : Finset M.Atom}
    {x y z : M.AtomIn A} (hxy : M.RefinedSameComponentWithin R A x y)
    (hyz : M.RefinedSameComponentWithin R A y z) :
    M.RefinedSameComponentWithin R A x z :=
  Relation.EqvGen.trans x y z hxy hyz

/-- **Every ambient bond path inside a set of survivors is a refined bond
path.**  Each of its steps joins two atoms of `A`, which survive, so
`refinedBondAdjacent_of_bondAdjacent` applies to it. -/
theorem refinedSameComponentWithin_of_sameBondComponentWithin (M : RawIncidence)
    {data : LayerData M} {R : data.Refinement} {A : Finset M.Atom}
    (hA : A ⊆ R.survivors) {x y : M.AtomIn A}
    (h : M.SameBondComponentWithin A x y) :
    M.RefinedSameComponentWithin R A x y := by
  induction h with
  | rel u v huv =>
      exact M.refinedSameComponentWithin_rel u v
        (M.refinedBondAdjacent_of_bondAdjacent (hA u.2) (hA v.2) huv)
  | refl u => exact M.refinedSameComponentWithin_refl u
  | symm _ _ _ ih => exact M.refinedSameComponentWithin_symm ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact M.refinedSameComponentWithin_trans ih₁ ih₂

/-- The component relation of the refined molecule on a selected atom set.
This is `bondComponentSetoid` of `Boltzmann.Molecule.Recollision` with the
ambient adjacency replaced by the refined one. -/
def refinedBondComponentSetoid (M : RawIncidence) {data : LayerData M}
    (R : data.Refinement) (A : Finset M.Atom) : Setoid (M.AtomIn A) :=
  Relation.EqvGen.setoid (fun x y : M.AtomIn A => M.RefinedBondAdjacent R x.1 y.1)

/-- The type of connected components of the refined bond graph induced by
`A`. -/
abbrev RefinedBondComponent (M : RawIncidence) {data : LayerData M}
    (R : data.Refinement) (A : Finset M.Atom) :=
  Quotient (M.refinedBondComponentSetoid R A)

/-- The refined component containing a selected atom. -/
def atomRefinedBondComponent (M : RawIncidence) {data : LayerData M}
    (R : data.Refinement) (A : Finset M.Atom) (a : M.AtomIn A) :
    M.RefinedBondComponent R A :=
  Quotient.mk (M.refinedBondComponentSetoid R A) a

/-- Two refined component constructors agree exactly when their atoms lie in
the same refined component. -/
theorem refinedBondComponentMk_eq_iff (M : RawIncidence) {data : LayerData M}
    (R : data.Refinement) (A : Finset M.Atom) (a b : M.AtomIn A) :
    M.atomRefinedBondComponent R A a = M.atomRefinedBondComponent R A b ↔
      M.RefinedSameComponentWithin R A a b :=
  Quotient.eq

/-- The atoms of one connected component of the refined bond graph induced by
`A`.  This is `componentOfClass` of
`Boltzmann.Molecule.Cutting.RefinedLayers` over the refined adjacency. -/
noncomputable def refinedComponentOfClass (M : RawIncidence)
    {data : LayerData M} (R : data.Refinement) (A : Finset M.Atom)
    (component : M.RefinedBondComponent R A) : Finset M.Atom := by
  classical
  exact A.filter fun b =>
    ∃ hb : b ∈ A, M.atomRefinedBondComponent R A ⟨b, hb⟩ = component

/-- Membership in the atom set of one refined component. -/
theorem mem_refinedComponentOfClass (M : RawIncidence) {data : LayerData M}
    (R : data.Refinement) (A : Finset M.Atom)
    (component : M.RefinedBondComponent R A) (b : M.Atom) :
    b ∈ M.refinedComponentOfClass R A component ↔
      ∃ hb : b ∈ A, M.atomRefinedBondComponent R A ⟨b, hb⟩ = component := by
  classical
  simp [refinedComponentOfClass]

/-- One refined component is part of the selected atom set. -/
theorem refinedComponentOfClass_subset (M : RawIncidence) {data : LayerData M}
    (R : data.Refinement) (A : Finset M.Atom)
    (component : M.RefinedBondComponent R A) :
    M.refinedComponentOfClass R A component ⊆ A := by
  classical
  exact Finset.filter_subset _ _

/-- The refined component of `A` containing a selected atom. -/
noncomputable def refinedComponentOfAtomIn (M : RawIncidence)
    {data : LayerData M} (R : data.Refinement) (A : Finset M.Atom)
    (a : M.AtomIn A) : Finset M.Atom :=
  M.refinedComponentOfClass R A (M.atomRefinedBondComponent R A a)

/-- Membership in the refined component of a selected atom. -/
theorem mem_refinedComponentOfAtomIn (M : RawIncidence) {data : LayerData M}
    (R : data.Refinement) (A : Finset M.Atom) (a : M.AtomIn A) (b : M.Atom) :
    b ∈ M.refinedComponentOfAtomIn R A a ↔
      ∃ hb : b ∈ A, M.RefinedSameComponentWithin R A ⟨b, hb⟩ a := by
  unfold refinedComponentOfAtomIn
  rw [M.mem_refinedComponentOfClass]
  constructor
  · rintro ⟨hb, hEq⟩
    exact ⟨hb, (M.refinedBondComponentMk_eq_iff R A ⟨b, hb⟩ a).mp hEq⟩
  · rintro ⟨hb, hsame⟩
    exact ⟨hb, (M.refinedBondComponentMk_eq_iff R A ⟨b, hb⟩ a).mpr hsame⟩

/-- The refined component of a selected atom is part of the selected atom
set. -/
theorem refinedComponentOfAtomIn_subset (M : RawIncidence)
    {data : LayerData M} (R : data.Refinement) (A : Finset M.Atom)
    (a : M.AtomIn A) : M.refinedComponentOfAtomIn R A a ⊆ A :=
  M.refinedComponentOfClass_subset R A _

/-- An atom belongs to its own refined component. -/
theorem mem_refinedComponentOfAtomIn_self (M : RawIncidence)
    {data : LayerData M} (R : data.Refinement) (A : Finset M.Atom)
    (a : M.AtomIn A) : a.1 ∈ M.refinedComponentOfAtomIn R A a := by
  rw [M.mem_refinedComponentOfAtomIn]
  exact ⟨a.2, M.refinedSameComponentWithin_refl a⟩

/-- **The gap, stated.**  Inside a set of survivors, refining can only glue
components together, never break one apart: the ambient component
`componentOfAtomIn` used throughout `RefinedLayers.lean`, `PLAscentBase.lean`
and `Prop1213Bounds.lean` is CONTAINED in the refined component.  Nothing
forces equality, and the probe shows equality can fail.

The containment runs the OPPOSITE way to
`PostCutAdjacency.postCutComponentOfAtomIn_subset_componentOfAtomIn`, and for
the opposite reason.  A cut removes bonds -- Definition 8.3(2), printed page
68, breaks every maximal ov-segment meeting both sides -- so the components of
the cut molecule are contained in the ambient ones.  Refining a layer removes
ATOMS and, by Definition 8.1(1), printed page 67, adds replacement bonds in
their place, so the components of the refined molecule contain the ambient
ones. -/
theorem componentOfAtomIn_subset_refinedComponentOfAtomIn (M : RawIncidence)
    {data : LayerData M} (R : data.Refinement) {A : Finset M.Atom}
    (hA : A ⊆ R.survivors) (a : M.AtomIn A) :
    M.componentOfAtomIn A a ⊆ M.refinedComponentOfAtomIn R A a := by
  intro b hb
  obtain ⟨hbA, hsame⟩ := (M.mem_componentOfAtomIn A a b).mp hb
  exact (M.mem_refinedComponentOfAtomIn R A a b).mpr
    ⟨hbA, M.refinedSameComponentWithin_of_sameBondComponentWithin hA hsame⟩

/-! ## Remark 10.5(i) over the refined adjacency -/

/-- **Remark 10.5(i)**, printed page 98, verbatim:

> "This implies that (i) any particle line `p` can intersect at most one
> component of `A`."

read over the bonds of the refined molecule.  This is `b1213Remark105` of
`Boltzmann.Molecule.Cutting.PLAscentBase` with the ambient component quotient
`M.BondComponent A` replaced by `M.RefinedBondComponent R A`.  It is a
DIFFERENT, and strictly weaker, predicate: for a set of survivors
`refinedRemark105_of_b1213Remark105` derives it from `b1213Remark105 A`, while
the converse fails -- the probe exhibits a refinement on which
`b1213Remark105 Rf.survivors` is false and, by `refinedRemark105_survivors`,
`RefinedRemark105 Rf Rf.survivors` is true. -/
def RefinedRemark105 (M : RawIncidence) {data : LayerData M}
    (R : data.Refinement) (A : Finset M.Atom) : Prop :=
  ∀ (p : M.Line) (c d : M.RefinedBondComponent R A),
    M.LineIntersectsAtomSet (M.refinedComponentOfClass R A c) p →
      M.LineIntersectsAtomSet (M.refinedComponentOfClass R A d) p → c = d

/-- The positive spelling of Remark 10.5(i) over the refined adjacency: any two
atoms of `A` on one particle line are joined inside `A` by bonds of the refined
molecule.  This is `c1215Remark105` of
`Boltzmann.Molecule.Cutting.Prop1215Counting` over the refined adjacency. -/
def RefinedRemark105Pos (M : RawIncidence) {data : LayerData M}
    (R : data.Refinement) (A : Finset M.Atom) : Prop :=
  ∀ (line : M.Line) (a b : M.AtomIn A),
    M.AtomOnLine a.1 line → M.AtomOnLine b.1 line →
      M.RefinedSameComponentWithin R A a b

/-- The two spellings of Remark 10.5(i) over the refined adjacency are
equivalent, exactly as `r105b1213_iff_c1215` bridges the two ambient
spellings. -/
theorem refinedRemark105_iff_pos (M : RawIncidence) {data : LayerData M}
    (R : data.Refinement) (A : Finset M.Atom) :
    M.RefinedRemark105 R A ↔ M.RefinedRemark105Pos R A := by
  constructor
  · intro h line a b ha hb
    have hmemA : a.1 ∈ M.refinedComponentOfClass R A
        (M.atomRefinedBondComponent R A a) :=
      (M.mem_refinedComponentOfClass R A _ a.1).mpr ⟨a.2, rfl⟩
    have hmemB : b.1 ∈ M.refinedComponentOfClass R A
        (M.atomRefinedBondComponent R A b) :=
      (M.mem_refinedComponentOfClass R A _ b.1).mpr ⟨b.2, rfl⟩
    exact (M.refinedBondComponentMk_eq_iff R A a b).mp
      (h line _ _ ⟨a.1, hmemA, ha⟩ ⟨b.1, hmemB, hb⟩)
  · rintro h line c d ⟨x, hxc, hxline⟩ ⟨y, hyd, hyline⟩
    rcases (M.mem_refinedComponentOfClass R A c x).mp hxc with ⟨hxA, hxclass⟩
    rcases (M.mem_refinedComponentOfClass R A d y).mp hyd with ⟨hyA, hyclass⟩
    rw [← hxclass, ← hyclass]
    exact (M.refinedBondComponentMk_eq_iff R A ⟨x, hxA⟩ ⟨y, hyA⟩).mpr
      (h line ⟨x, hxA⟩ ⟨y, hyA⟩ hxline hyline)

/-- **The ambient statement implies the refined one.**  For a carrier set of
survivors, refined components are unions of ambient components, so a particle
line meeting at most one ambient component of `A` meets at most one refined
component of `A`.

The converse fails.  `b1213Remark105 Rf.survivors` is false for the refinement
exhibited by the probe, while `refinedRemark105_survivors` proves
`RefinedRemark105 Rf Rf.survivors` outright.  So `RefinedRemark105` is strictly
weaker than `b1213Remark105`, and a restatement of the downstream counting over
refined components would be a weakening of what those counts currently assume;
see this file's header for what that would and would not buy. -/
theorem refinedRemark105_of_b1213Remark105 (M : RawIncidence)
    {data : LayerData M} (R : data.Refinement) {A : Finset M.Atom}
    (hA : A ⊆ R.survivors) (h : M.b1213Remark105 A) : M.RefinedRemark105 R A := by
  refine (M.refinedRemark105_iff_pos R A).mpr ?_
  intro line a b ha hb
  have hmemA : a.1 ∈ M.componentOfClass A (M.atomBondComponent A a) :=
    (M.mem_componentOfClass A _ a.1).mpr ⟨a.2, rfl⟩
  have hmemB : b.1 ∈ M.componentOfClass A (M.atomBondComponent A b) :=
    (M.mem_componentOfClass A _ b.1).mpr ⟨b.2, rfl⟩
  have hclass : M.atomBondComponent A a = M.atomBondComponent A b :=
    h line _ _ ⟨a.1, hmemA, ha⟩ ⟨b.1, hmemB, hb⟩
  exact M.refinedSameComponentWithin_of_sameBondComponentWithin hA
    ((M.bondComponentSetoid_rel_iff A a b).mp (Quotient.exact hclass))

/-! ## Betweenness along a particle line

Everything in this section is traversal bookkeeping, taken from
`Boltzmann.Molecule.LinePath`, `Boltzmann.Molecule.EdgeOrder`,
`Boltzmann.Molecule.Clusters` and `Boltzmann.Molecule.LineCollisionGraph`
directly.  It is a re-derivation, under the `ra` prefix, of the same
bookkeeping that `Boltzmann/Molecule/Cutting/Remark105.lean` carries under the
`r105` prefix; that module is deliberately NOT imported here, so that nothing
below depends on the ambient-adjacency statements it draws from the printed
Remark 10.5. -/

/-- `e` is the bottom-side edge of a serial pair at the atom `n`.

On the particle line owning `e`, this says `n` is the atom sitting immediately
above `e`.  An atom lies on two particle lines, so it has exactly two such
edges; `M.serialAt_edges_eq_of_same_atom_line` of `Clusters.lean` says the edge
is unique once the line is fixed. -/
def RaBottomEdge (M : RawIncidence) (n : M.Atom) (e : M.Edge) : Prop :=
  ∃ upper : M.Edge, M.SerialAt n e upper

/-- **The printed betweenness of Remark 10.5, printed page 98**: "any atom `m`
in the same particle line between `n` and `n'`".

Read through the repository's bottom-to-top edge order of `EdgeOrder.lean`: the
bottom edges of `n`, `m`, `n'` on `line` are strictly increasing for
`M.EdgePrecedes`.  The owner of the lowest edge is named; the other two are on
`line` as well, by `M.lineOfEdge_eq_of_edgePrecedes`. -/
def RaBetween (M : RawIncidence) (line : M.Line) (n m n' : M.Atom) : Prop :=
  ∃ edgeN edgeM edgeN' : M.Edge,
    M.lineOfEdge edgeN = line ∧
      M.RaBottomEdge n edgeN ∧ M.RaBottomEdge m edgeM ∧
        M.RaBottomEdge n' edgeN' ∧
          M.EdgePrecedes edgeN edgeM ∧ M.EdgePrecedes edgeM edgeN'

/-- `m` is weakly between `n` and `n'`: one of the two endpoints, or strictly
between them.  This is the property enjoyed by the atoms of the chain of bonds
running along the line from `n` to `n'`. -/
def RaWeaklyBetween (M : RawIncidence) (line : M.Line) (n m n' : M.Atom) :
    Prop :=
  m = n ∨ m = n' ∨ M.RaBetween line n m n'

/-- An atom with a bottom edge on a line lies on that line. -/
theorem atomOnLine_of_raBottomEdge {n : M.Atom} {e : M.Edge} {line : M.Line}
    (h : M.RaBottomEdge n e) (hline : M.lineOfEdge e = line) :
    M.AtomOnLine n line := by
  rcases h with ⟨upper, hserial⟩
  rcases (M.edgeAtAtomOnSide_iff n .bottom e).mp hserial.1 with
    ⟨port, hatom, _, hedge⟩
  exact ⟨port, hatom, by rw [hedge]; exact hline⟩

/-- **The printed betweenness is not vacuous.**  Three atoms that are serially
consecutive along one particle line -- exactly the shape produced by two
`LineTraversal.step` constructors followed by a `finish` -- realize
`RaBetween`. -/
theorem raBetween_of_serial_chain {first second third fourth : M.Edge}
    {a b c : M.Atom} (ha : M.SerialAt a first second)
    (hb : M.SerialAt b second third) (hc : M.SerialAt c third fourth) :
    M.RaBetween (M.lineOfEdge first) a b c :=
  ⟨first, second, third, rfl, ⟨second, ha⟩, ⟨third, hb⟩, ⟨fourth, hc⟩,
    Relation.TransGen.single ⟨a, ha⟩, Relation.TransGen.single ⟨b, hb⟩⟩

/-- The bottom edge of an atom on a fixed particle line is unique. -/
theorem raBottomEdge_unique (hpath : M.LinePathWellFormed) {n : M.Atom}
    {first second : M.Edge} {line : M.Line}
    (hfirst : M.RaBottomEdge n first) (hsecond : M.RaBottomEdge n second)
    (hfirstLine : M.lineOfEdge first = line)
    (hsecondLine : M.lineOfEdge second = line) :
    first = second := by
  rcases hfirst with ⟨upperFirst, hserialFirst⟩
  rcases hsecond with ⟨upperSecond, hserialSecond⟩
  exact (M.serialAt_edges_eq_of_same_atom_line hpath hfirstLine hsecondLine
    hserialFirst hserialSecond).1

namespace LineTraversal

/-- The incoming edge of a traversal is a bottom edge of its starting atom. -/
theorem raBottomEdge_incoming {inc topE : M.Edge} {st : M.Atom}
    (walk : M.LineTraversal inc st topE) : M.RaBottomEdge st inc := by
  cases walk with
  | finish serial => exact ⟨_, serial⟩
  | step serial _ _ => exact ⟨_, serial⟩

/-- **Every atom of a traversal sits at or above its starting atom.**  Stated
through bottom edges: the bottom edge of any listed atom is the traversal's
incoming edge (exactly when the atom is the starting atom) or strictly later
in the bottom-to-top order. -/
theorem ra_start_or_edgePrecedes (hpath : M.LinePathWellFormed)
    {line : M.Line} :
    ∀ {inc topE : M.Edge} {st : M.Atom} (walk : M.LineTraversal inc st topE),
      M.lineOfEdge inc = line → ∀ {y : M.Atom}, y ∈ walk.atoms →
        ∀ {edgeY : M.Edge}, M.RaBottomEdge y edgeY →
          M.lineOfEdge edgeY = line →
            (y = st ∧ edgeY = inc) ∨ M.EdgePrecedes inc edgeY := by
  intro inc topE st walk
  induction walk with
  | @finish inc topE st serial =>
      intro hinc y hy edgeY hedgeY hedgeYLine
      simp only [atoms, List.mem_singleton] at hy
      subst hy
      exact Or.inl ⟨rfl, raBottomEdge_unique hpath hedgeY ⟨topE, serial⟩
        hedgeYLine hinc⟩
  | @step inc bond topE child parent serial parentVia rest ih =>
      intro hinc y hy edgeY hedgeY hedgeYLine
      have hbond : M.lineOfEdge bond = line := serial.2.2 ▸ hinc
      have hstep : M.EdgePrecedes inc bond :=
        Relation.TransGen.single ⟨child, serial⟩
      simp only [atoms, List.mem_cons] at hy
      rcases hy with rfl | hy
      · exact Or.inl ⟨rfl, raBottomEdge_unique hpath hedgeY ⟨bond, serial⟩
          hedgeYLine hinc⟩
      · rcases ih hbond hy hedgeY hedgeYLine with ⟨_, hEq⟩ | hlater
        · exact Or.inr (hEq ▸ hstep)
        · exact Or.inr (hstep.trans hlater)

/-- **Two listed atoms can be reached from one of them.**  Given two atoms of a
traversal, one of them starts a sub-traversal that still lists the other.  The
sub-traversal's incoming edge still belongs to the same particle line. -/
theorem raSplit {line : M.Line} :
    ∀ {inc topE : M.Edge} {st : M.Atom} (walk : M.LineTraversal inc st topE),
      M.lineOfEdge inc = line → ∀ {a b : M.Atom}, a ∈ walk.atoms →
        b ∈ walk.atoms →
          (∃ (incA : M.Edge) (sub : M.LineTraversal incA a topE),
              M.lineOfEdge incA = line ∧ b ∈ sub.atoms) ∨
            (∃ (incB : M.Edge) (sub : M.LineTraversal incB b topE),
              M.lineOfEdge incB = line ∧ a ∈ sub.atoms) := by
  intro inc topE st walk
  induction walk with
  | @finish inc topE st serial =>
      intro hinc a b ha hb
      simp only [atoms, List.mem_singleton] at ha
      subst ha
      exact Or.inl ⟨inc, LineTraversal.finish serial, hinc, hb⟩
  | @step inc bond topE child parent serial parentVia rest ih =>
      intro hinc a b ha hb
      have hbond : M.lineOfEdge bond = line := serial.2.2 ▸ hinc
      simp only [atoms, List.mem_cons] at ha hb
      rcases ha with rfl | ha
      · exact Or.inl ⟨inc, LineTraversal.step serial parentVia rest, hinc,
          by simpa only [atoms, List.mem_cons] using hb⟩
      · rcases hb with rfl | hb
        · exact Or.inr ⟨inc, LineTraversal.step serial parentVia rest, hinc,
            by simpa only [atoms, List.mem_cons] using Or.inr ha⟩
        · exact ih hbond ha hb

/-- **The chain of atoms between two atoms of one particle line.**  Cutting a
traversal off at a listed atom `b` leaves a traversal with the same start,
still listing `b`, every atom of which is the start, or `b`, or lies strictly
between the two in the bottom-to-top order. -/
theorem raTruncate :
    ∀ {inc topE : M.Edge} {st : M.Atom} (walk : M.LineTraversal inc st topE)
      {b : M.Atom}, b ∈ walk.atoms →
        ∃ (topB : M.Edge) (sub : M.LineTraversal inc st topB) (edgeB : M.Edge),
          b ∈ sub.atoms ∧ M.RaBottomEdge b edgeB ∧
            ((b = st ∧ edgeB = inc) ∨ M.EdgePrecedes inc edgeB) ∧
              ∀ x ∈ sub.atoms, x = st ∨ x = b ∨
                ∃ edgeX : M.Edge, M.RaBottomEdge x edgeX ∧
                  M.EdgePrecedes inc edgeX ∧ M.EdgePrecedes edgeX edgeB := by
  intro inc topE st walk
  induction walk with
  | @finish inc topE st serial =>
      intro b hb
      simp only [atoms, List.mem_singleton] at hb
      subst hb
      refine ⟨topE, LineTraversal.finish serial, inc, by simp [atoms],
        ⟨topE, serial⟩, Or.inl ⟨rfl, rfl⟩, ?_⟩
      intro x hx
      simp only [atoms, List.mem_singleton] at hx
      exact Or.inl hx
  | @step inc bond topE child parent serial parentVia rest ih =>
      intro b hb
      have hstep : M.EdgePrecedes inc bond :=
        Relation.TransGen.single ⟨child, serial⟩
      simp only [atoms, List.mem_cons] at hb
      rcases hb with rfl | hb
      · refine ⟨bond, LineTraversal.finish serial, inc, by simp [atoms],
          ⟨bond, serial⟩, Or.inl ⟨rfl, rfl⟩, ?_⟩
        intro x hx
        simp only [atoms, List.mem_singleton] at hx
        exact Or.inl hx
      · rcases ih hb with ⟨topB, restSub, edgeB, hbSub, hbEdge, hbCase, hall⟩
        refine ⟨topB, LineTraversal.step serial parentVia restSub, edgeB,
          by simpa only [atoms, List.mem_cons] using Or.inr hbSub, hbEdge,
          ?_, ?_⟩
        · rcases hbCase with ⟨_, hEq⟩ | hlater
          · exact Or.inr (hEq ▸ hstep)
          · exact Or.inr (hstep.trans hlater)
        · intro x hx
          simp only [atoms, List.mem_cons] at hx
          rcases hx with rfl | hx
          · exact Or.inl rfl
          · rcases hall x hx with rfl | hxb | ⟨edgeX, hxEdge, hlow, hhigh⟩
            · rcases hbCase with ⟨hbEq, _⟩ | hlater
              · exact Or.inr (Or.inl hbEq.symm)
              · exact Or.inr (Or.inr ⟨bond, restSub.raBottomEdge_incoming,
                  hstep, hlater⟩)
            · exact Or.inr (Or.inl hxb)
            · exact Or.inr (Or.inr ⟨edgeX, hxEdge, hstep.trans hlow, hhigh⟩)

/-- **Consecutive atoms of a traversal are joined by genuine parent bonds.**
Every listed atom is reached from the starting atom by a chain of `M.Parent`
steps all of whose endpoints satisfy any property that holds on the whole
traversal.  The bond-ness of each edge is supplied by the `ParentVia` witness
that the `step` constructor carries. -/
theorem raParentChain {P : M.Atom → Prop} :
    ∀ {inc topE : M.Edge} {st : M.Atom} (walk : M.LineTraversal inc st topE),
      (∀ x ∈ walk.atoms, P x) → ∀ {b : M.Atom}, b ∈ walk.atoms →
        Relation.ReflTransGen
          (fun parent child => M.Parent parent child ∧ P parent ∧ P child)
          b st := by
  intro inc topE st walk
  induction walk with
  | @finish inc topE st serial =>
      intro _ b hb
      simp only [atoms, List.mem_singleton] at hb
      subst hb
      exact Relation.ReflTransGen.refl
  | @step inc bond topE child parent serial parentVia rest ih =>
      intro hall b hb
      have hrest : ∀ x ∈ rest.atoms, P x := fun x hx =>
        hall x (by simpa only [atoms, List.mem_cons] using Or.inr hx)
      simp only [atoms, List.mem_cons] at hb
      rcases hb with rfl | hb
      · exact Relation.ReflTransGen.refl
      · refine (ih hrest hb).tail ⟨⟨bond, parentVia⟩,
          hrest parent rest.current_mem_atoms, ?_⟩
        exact hall child
          (LineTraversal.step serial parentVia rest).current_mem_atoms

end LineTraversal

/-- **A particle line carrying an atom is presented by a traversal that reaches
every atom on it.**  Packaging of
`LinePathWellFormed.exists_traversal_of_bottom_not_emptyEnd` with
`atomsOnLine_subset_traversal_atoms`. -/
theorem ra_exists_lineTraversal (hpath : M.LinePathWellFormed)
    {line : M.Line} {a : M.Atom} (ha : M.AtomOnLine a line) :
    ∃ (inc topE : M.Edge) (st : M.Atom) (walk : M.LineTraversal inc st topE),
      M.lineOfEdge inc = line ∧
        ∀ x : M.Atom, M.AtomOnLine x line → x ∈ walk.atoms := by
  classical
  by_cases hempty : M.edgeForm (hpath.lineEnds.bottomEndOf line).1 = .emptyEnd
  · refine absurd ((M.mem_atomsOnLine line a).mpr ha) ?_
    rw [M.atomsOnLine_eq_empty_of_bottom_emptyEnd hpath line hempty]
    exact Finset.notMem_empty a
  · obtain ⟨_, st, walk, _, _, hfinset⟩ :=
      hpath.exists_traversal_of_bottom_not_emptyEnd line hempty
    refine ⟨_, _, st, walk, hpath.lineEnds.lineOfEdge_bottomEndOf line, ?_⟩
    intro x hx
    exact List.mem_toFinset.mp
      (M.atomsOnLine_subset_traversal_atoms hpath line walk hfinset
        ((M.mem_atomsOnLine line x).mpr hx))

/-- **Every atom on a particle line has a bottom edge on that line.**  The
serial pair at the atom is produced by the path certificate. -/
theorem ra_exists_bottomEdge (hpath : M.LinePathWellFormed) {a : M.Atom}
    {line : M.Line} (ha : M.AtomOnLine a line) :
    ∃ e : M.Edge, M.RaBottomEdge a e ∧ M.lineOfEdge e = line := by
  rcases ha with ⟨port, hportAtom, hportLine⟩
  have hincidence : M.EdgeAtAtomOnSide a (M.portSide port) (M.portEdge port) :=
    (M.edgeAtAtomOnSide_iff _ _ _).mpr ⟨port, hportAtom, rfl, rfl⟩
  rcases hpath.exists_serialAt_of_incidence hincidence with
    ⟨lower, upper, hserial, hchoice⟩
  refine ⟨lower, ⟨upper, hserial⟩, ?_⟩
  rcases hchoice with hEq | hEq
  · rw [← hEq]; exact hportLine
  · rw [hserial.2.2, ← hEq]; exact hportLine

/-- **Two atoms of one particle line are comparable.**  Either they coincide
together with their bottom edges, or one bottom edge strictly precedes the
other in the bottom-to-top order.  No edge-arity hypothesis is used: the
comparison is read off the certified traversal of the line. -/
theorem ra_comparison (hpath : M.LinePathWellFormed) {line : M.Line}
    {a b : M.Atom} {edgeA edgeB : M.Edge}
    (hA : M.RaBottomEdge a edgeA) (hB : M.RaBottomEdge b edgeB)
    (hAline : M.lineOfEdge edgeA = line) (hBline : M.lineOfEdge edgeB = line) :
    (a = b ∧ edgeA = edgeB) ∨
      M.EdgePrecedes edgeA edgeB ∨ M.EdgePrecedes edgeB edgeA := by
  obtain ⟨inc, topE, st, walk, hinc, hcover⟩ :=
    ra_exists_lineTraversal hpath (atomOnLine_of_raBottomEdge hA hAline)
  have ha : a ∈ walk.atoms :=
    hcover a (atomOnLine_of_raBottomEdge hA hAline)
  have hb : b ∈ walk.atoms :=
    hcover b (atomOnLine_of_raBottomEdge hB hBline)
  rcases LineTraversal.raSplit walk hinc ha hb with
    ⟨incA, sub, hincA, hbSub⟩ | ⟨incB, sub, hincB, haSub⟩
  · have hincAeq : incA = edgeA :=
      raBottomEdge_unique hpath sub.raBottomEdge_incoming hA hincA hAline
    rcases LineTraversal.ra_start_or_edgePrecedes hpath sub hincA hbSub hB
      hBline with ⟨hba, hEq⟩ | hlater
    · exact Or.inl ⟨hba.symm, (hEq.trans hincAeq).symm⟩
    · exact Or.inr (Or.inl (hincAeq ▸ hlater))
  · have hincBeq : incB = edgeB :=
      raBottomEdge_unique hpath sub.raBottomEdge_incoming hB hincB hBline
    rcases LineTraversal.ra_start_or_edgePrecedes hpath sub hincB haSub hA
      hAline with ⟨hab, hEq⟩ | hlater
    · exact Or.inl ⟨hab, hEq.trans hincBeq⟩
    · exact Or.inr (Or.inr (hincBeq ▸ hlater))

/-- **The chain of bonds of `M` between two atoms of one particle line.**

Printed page 98: "any atom `m` in the same particle line between `n` and
`n'`".  Given two atoms of one particle line whose bottom edges are ordered,
the higher one is joined to the lower one by a chain of genuine `M.Parent`
bonds, every atom of which is weakly between the two.  Nothing here knows about
deletions: the chain runs through the atoms of the AMBIENT molecule, deleted
ones included.  Splitting that chain at its deleted atoms is the business of
the next section. -/
theorem raParentChain_of_edgePrecedes (hpath : M.LinePathWellFormed)
    {line : M.Line} {low high : M.Atom} {edgeLow edgeHigh : M.Edge}
    (hlow : M.RaBottomEdge low edgeLow)
    (hhigh : M.RaBottomEdge high edgeHigh)
    (hlowLine : M.lineOfEdge edgeLow = line)
    (hlt : M.EdgePrecedes edgeLow edgeHigh) :
    Relation.ReflTransGen
      (fun parent child => M.Parent parent child ∧
        M.RaWeaklyBetween line low parent high ∧
          M.RaWeaklyBetween line low child high)
      high low := by
  have hhighLine : M.lineOfEdge edgeHigh = line :=
    (M.lineOfEdge_eq_of_edgePrecedes hlt).symm.trans hlowLine
  have hLowOn : M.AtomOnLine low line :=
    atomOnLine_of_raBottomEdge hlow hlowLine
  have hHighOn : M.AtomOnLine high line :=
    atomOnLine_of_raBottomEdge hhigh hhighLine
  obtain ⟨inc, topE, st, walk, hinc, hcover⟩ :=
    ra_exists_lineTraversal hpath hLowOn
  rcases LineTraversal.raSplit walk hinc (hcover low hLowOn)
    (hcover high hHighOn) with
    ⟨incA, sub, hincA, hhighSub⟩ | ⟨incB, sub, hincB, hlowSub⟩
  · have hincAeq : incA = edgeLow :=
      raBottomEdge_unique hpath sub.raBottomEdge_incoming hlow hincA hlowLine
    obtain ⟨topB, sub2, edgeB, hhigh2, hBE, hcase, hall⟩ :=
      LineTraversal.raTruncate sub hhighSub
    have hBline : M.lineOfEdge edgeB = line := by
      rcases hcase with ⟨_, hEq⟩ | hlater
      · rw [hEq]; exact hincA
      · exact (M.lineOfEdge_eq_of_edgePrecedes hlater).symm.trans hincA
    have hBeq : edgeB = edgeHigh :=
      raBottomEdge_unique hpath hBE hhigh hBline hhighLine
    refine LineTraversal.raParentChain sub2 ?_ hhigh2
    intro x hx
    rcases hall x hx with rfl | rfl | ⟨edgeX, hxEdge, hxLow, hxHigh⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr ⟨edgeLow, edgeX, edgeHigh, hlowLine, hlow, hxEdge,
        hhigh, hincAeq ▸ hxLow, hBeq ▸ hxHigh⟩)
  · have hincBeq : incB = edgeHigh :=
      raBottomEdge_unique hpath sub.raBottomEdge_incoming hhigh hincB hhighLine
    rcases LineTraversal.ra_start_or_edgePrecedes hpath sub hincB hlowSub
      hlow hlowLine with ⟨_, hEq⟩ | hlater
    · exact absurd (by rw [hEq, hincBeq] at hlt; exact hlt)
        (hpath.edgePrecedes_irrefl edgeHigh)
    · exact absurd hlt (hpath.edgePrecedes_asymm (hincBeq ▸ hlater))

/-! ## Deleted atoms never separate a particle line

This is the section that repairs the gap.  A chain of bonds of `M` running
along a particle line passes through deleted atoms; over the ambient
`BondAdjacent` those atoms cut the chain, and a probe shows that no ambient
bond repairs the cut.  Over `RefinedBondAdjacent` each maximal run of deleted
atoms is one `DeletedBondChain`, that is, one iterated replacement bond of
Definition 8.1(1), so the chain survives. -/

/-- **THE UNCONDITIONAL CORE.**  Along a chain of parent bonds of `M`, deleted
atoms never separate.

The hypotheses are only: the carrier `A` consists of survivors, and every
SURVIVING atom of the chain lies in `A`.  Nothing is assumed about the deleted
atoms of the chain -- they may be arbitrarily many and consecutive, which is
what Definition 12.8(1)'s "until no more O-atoms can be deleted", printed page
137, allows.

The proof carries along the chain the invariant that the atom reached is
either in `A` and already refined-connected to `high` inside `A`, or is
deleted and is the far end of a `DeletedBondChain` starting at an atom of `A`
that is refined-connected to `high`.  A deleted atom extends the chain by
`DeletedBondChain.snoc`; a surviving atom closes it off into one
`RefinedBondAdjacent` step. -/
theorem refinedSameComponentWithin_of_lineParentChain (M : RawIncidence)
    {data : LayerData M} (R : data.Refinement) {A : Finset M.Atom}
    (hA : A ⊆ R.survivors) {Q : M.Atom → Prop}
    (hQA : ∀ x : M.Atom, Q x → x ∈ R.survivors → x ∈ A) {high low : M.Atom}
    (h : Relation.ReflTransGen
      (fun parent child => M.Parent parent child ∧ Q parent ∧ Q child)
      high low) (hhigh : high ∈ A) (hlow : low ∈ A) :
    M.RefinedSameComponentWithin R A ⟨high, hhigh⟩ ⟨low, hlow⟩ := by
  have key : ∀ y : M.Atom,
      Relation.ReflTransGen
        (fun parent child => M.Parent parent child ∧ Q parent ∧ Q child)
        high y →
      (∃ hy : y ∈ A,
          M.RefinedSameComponentWithin R A ⟨high, hhigh⟩ ⟨y, hy⟩) ∨
        (y ∈ R.deleted ∧ ∃ (u : M.Atom) (hu : u ∈ A),
          M.RefinedSameComponentWithin R A ⟨high, hhigh⟩ ⟨u, hu⟩ ∧
            DeletedBondChain M R.deleted u y) := by
    intro y hy
    induction hy with
    | refl => exact Or.inl ⟨hhigh, M.refinedSameComponentWithin_refl _⟩
    | @tail b c _ hstep ih =>
        have hbond : M.BondAdjacent b c := Or.inl hstep.1
        by_cases hcdel : c ∈ R.deleted
        · rcases ih with ⟨hbA, hsame⟩ | ⟨hbdel, u, huA, husame, hchain⟩
          · exact Or.inr ⟨hcdel, b, hbA, hsame, .direct hbond⟩
          · exact Or.inr ⟨hcdel, u, huA, husame, hchain.snoc hbdel hbond⟩
        · have hcS : c ∈ R.survivors := (R.mem_survivors c).mpr hcdel
          have hcA : c ∈ A := hQA c hstep.2.2 hcS
          rcases ih with ⟨hbA, hsame⟩ | ⟨hbdel, u, huA, husame, hchain⟩
          · refine Or.inl ⟨hcA, M.refinedSameComponentWithin_trans hsame ?_⟩
            exact M.refinedSameComponentWithin_rel ⟨b, hbA⟩ ⟨c, hcA⟩
              (M.refinedBondAdjacent_of_bondAdjacent (hA hbA) hcS hbond)
          · refine Or.inl ⟨hcA, M.refinedSameComponentWithin_trans husame ?_⟩
            exact M.refinedSameComponentWithin_rel ⟨u, huA⟩ ⟨c, hcA⟩
              ⟨hA huA, hcS, hchain.snoc hbdel hbond⟩
  rcases key low h with ⟨_, hsame⟩ | ⟨hdel, _⟩
  · exact hsame
  · exact absurd hdel ((R.mem_survivors low).mp (hA hlow))

/-- **The hypothesis of Remark 10.5's first sentence, restricted to surviving
atoms.**  Printed page 98, first sentence, verbatim:

> "for any atoms `n`, `n'` in `A` that belong to the same particle line, and
> any atom `m` in the same particle line between `n` and `n'`, we must have
> `m` in `A`."

Read in the ambient `M`, a particle line still runs through the atoms deleted
by Definition 12.8(1), and those atoms are in no set of survivors at all, so
the printed sentence read literally in `M` is false for every `A` inside
`R.survivors` whose line meets a deleted atom -- that is what the probe
exhibits.  This predicate asks the printed sentence only of the atoms that
SURVIVE the deletions, which is what the printed sentence says in the print,
where `M~` is a molecule whose particle lines have already had the deleted
O-atoms removed.

For `A = R.survivors` it is vacuously true. -/
def RaSurvivorLineConvex (M : RawIncidence) {data : LayerData M}
    (R : data.Refinement) (A : Finset M.Atom) : Prop :=
  ∀ (line : M.Line) (n m n' : M.Atom), n ∈ A → n' ∈ A →
    M.RaBetween line n m n' → m ∈ R.survivors → m ∈ A

/-- **Remark 10.5(i) over the refined adjacency**, printed page 98:

> "any particle line `p` can intersect at most one component of `A`."

for any set `A` of survivors whose SURVIVING between-atoms on a particle line
belong to `A`.  The deleted between-atoms are handled by the refined
adjacency, not by a hypothesis: that is
`refinedSameComponentWithin_of_lineParentChain`.

Certificates used: `M.LinePathWellFormed`, which supplies both the traversal of
each particle line and the `edgeForm = .bond` witness at every step of it, and
`RaSurvivorLineConvex`.  No layer data, and no convexity statement about
deleted atoms. -/
theorem refinedRemark105Pos_of_survivorLineConvex (M : RawIncidence)
    (hpath : M.LinePathWellFormed) {data : LayerData M} (R : data.Refinement)
    {A : Finset M.Atom} (hA : A ⊆ R.survivors)
    (hconv : M.RaSurvivorLineConvex R A) : M.RefinedRemark105Pos R A := by
  intro line a b ha hb
  obtain ⟨edgeA, hAedge, hAline⟩ := ra_exists_bottomEdge hpath ha
  obtain ⟨edgeB, hBedge, hBline⟩ := ra_exists_bottomEdge hpath hb
  rcases ra_comparison hpath hAedge hBedge hAline hBline with
    ⟨hab, _⟩ | hlt | hgt
  · have hEq : a = b := Subtype.ext hab
    rw [hEq]
    exact M.refinedSameComponentWithin_refl b
  · have hQA : ∀ x : M.Atom, M.RaWeaklyBetween line a.1 x b.1 →
        x ∈ R.survivors → x ∈ A := by
      rintro x (rfl | rfl | hx) hxs
      · exact a.2
      · exact b.2
      · exact hconv line a.1 x b.1 a.2 b.2 hx hxs
    exact M.refinedSameComponentWithin_symm
      (M.refinedSameComponentWithin_of_lineParentChain R hA hQA
        (raParentChain_of_edgePrecedes hpath hAedge hBedge hAline hlt) b.2 a.2)
  · have hQA : ∀ x : M.Atom, M.RaWeaklyBetween line b.1 x a.1 →
        x ∈ R.survivors → x ∈ A := by
      rintro x (rfl | rfl | hx) hxs
      · exact b.2
      · exact a.2
      · exact hconv line b.1 x a.1 b.2 a.2 hx hxs
    exact M.refinedSameComponentWithin_of_lineParentChain R hA hQA
      (raParentChain_of_edgePrecedes hpath hBedge hAedge hBline hgt) a.2 b.2

/-- The same, in the component quotient spelling that `b1213Remark105` uses. -/
theorem refinedRemark105_of_survivorLineConvex (M : RawIncidence)
    (hpath : M.LinePathWellFormed) {data : LayerData M} (R : data.Refinement)
    {A : Finset M.Atom} (hA : A ⊆ R.survivors)
    (hconv : M.RaSurvivorLineConvex R A) : M.RefinedRemark105 R A :=
  (M.refinedRemark105_iff_pos R A).mpr
    (M.refinedRemark105Pos_of_survivorLineConvex hpath R hA hconv)

/-! ## The prize: Remark 10.5(i) for the surviving atom set, unconditionally -/

/-- **THE PRIZE, positive form.**  Any two surviving atoms on one particle line
lie in one component of the REFINED bond graph induced by `R.survivors`.

The only certificate is `M.LinePathWellFormed`.  No layer data, no
`Refinement.WellFormed`, no convexity hypothesis and no hypothesis about the
deleted atoms: `RaSurvivorLineConvex R R.survivors` holds because a surviving
atom is by definition a member of `R.survivors`.

Over the AMBIENT adjacency this statement is FALSE: a compiled probe exhibits a
three-atom molecule, a layer data and a refinement satisfying every field of
`Refinement.WellFormed` on which `M.b1213Remark105 Rf.survivors` fails, the
failure being exactly one deleted O-atom sitting on a particle line between two
survivors. -/
theorem refinedRemark105Pos_survivors (M : RawIncidence)
    (hpath : M.LinePathWellFormed) {data : LayerData M}
    (R : data.Refinement) : M.RefinedRemark105Pos R R.survivors :=
  M.refinedRemark105Pos_of_survivorLineConvex hpath R (Finset.Subset.refl _)
    (fun _ _ _ _ _ _ _ hm => hm)

/-- **THE PRIZE.**  Remark 10.5(i), printed page 98, for the surviving atom set
of Definition 12.8(1), read over the bonds of the refined molecule:

> "any particle line `p` can intersect at most one component of `A`."

Proved outright from `M.LinePathWellFormed`.  See
`refinedRemark105Pos_survivors` for what this does and does not buy: it is the
statement `remark105Survivors` of `b1213Hypotheses` asks for, with
`M.BondComponent R.survivors` replaced by `M.RefinedBondComponent R
R.survivors`, and with that replacement it is a theorem rather than an
assumption.  It does NOT discharge `remark105Survivors`, which is over the
ambient components and is refuted by the probe. -/
theorem refinedRemark105_survivors (M : RawIncidence)
    (hpath : M.LinePathWellFormed) {data : LayerData M}
    (R : data.Refinement) : M.RefinedRemark105 R R.survivors :=
  (M.refinedRemark105_iff_pos R R.survivors).mpr
    (M.refinedRemark105Pos_survivors hpath R)

/-! ## Unconditional Remark 10.5(i) for the original-layer intervals

Definition 3.1(5c), carried here by `LayerData.ParentLayersMonotone`, is a
statement about EVERY atom of `M`, deleted ones included.  It therefore chains
straight across the deletions of Definition 12.8(1), and every set cut out of
`R.survivors` by an order-convex condition on the ORIGINAL layer gets Remark
10.5(i) over the refined adjacency with no further input. -/

/-- The original layer never decreases going up a chain of parent bonds.  No
survivorship is required anywhere: `ParentLayersMonotone` is Definition
3.1(5c), a statement about all atoms of `M`. -/
theorem ra_atomLayer_le_of_chain {data : LayerData M}
    (hmono : data.ParentLayersMonotone) {Q : M.Atom → Prop} {high low : M.Atom}
    (h : Relation.ReflTransGen
      (fun parent child => M.Parent parent child ∧ Q parent ∧ Q child)
      high low) :
    (data.atomLayer low).1 ≤ (data.atomLayer high).1 := by
  induction h with
  | refl => exact Nat.le_refl _
  | tail _ hstep ih => exact Nat.le_trans (hmono hstep.1) ih

/-- **The original layer is monotone along every particle line**, across
deletions and all.  This is the half of
`Refinement.WellFormed.thinLayer_le_of_parent` that survives a deleted atom. -/
theorem ra_atomLayer_le_of_between (M : RawIncidence)
    (hpath : M.LinePathWellFormed) {data : LayerData M}
    (hmono : data.ParentLayersMonotone) {line : M.Line} {n m n' : M.Atom}
    (hbetween : M.RaBetween line n m n') :
    (data.atomLayer n).1 ≤ (data.atomLayer m).1 ∧
      (data.atomLayer m).1 ≤ (data.atomLayer n').1 := by
  obtain ⟨edgeN, edgeM, edgeN', hlineN, hBEn, hBEm, hBEn', hnm, hmn'⟩ :=
    hbetween
  have hlineM : M.lineOfEdge edgeM = line :=
    (M.lineOfEdge_eq_of_edgePrecedes hnm).symm.trans hlineN
  exact ⟨ra_atomLayer_le_of_chain hmono
      (raParentChain_of_edgePrecedes hpath hBEn hBEm hlineN hnm),
    ra_atomLayer_le_of_chain hmono
      (raParentChain_of_edgePrecedes hpath hBEm hBEn' hlineM hmn')⟩

/-- **Remark 10.5(i) over the refined adjacency for every original-layer
interval of surviving atoms, unconditionally.**  The atom set is described by
an order-convex condition `P` on the original layer index of Definition 3.1;
`Remark 10.5`, printed page 98, is stated exactly for "a layer interval
`M_[l1:l2]` (Definition 10.3)".

Certificates: `M.LinePathWellFormed` and `data.ParentLayersMonotone`.  No
`Refinement.WellFormed`, and no convexity certificate. -/
theorem refinedRemark105_of_atomLayerConvex (M : RawIncidence)
    (hpath : M.LinePathWellFormed) {data : LayerData M}
    (hmono : data.ParentLayersMonotone) (R : data.Refinement)
    (A : Finset M.Atom) (P : ℕ → Prop)
    (hmem : ∀ a : M.Atom, a ∈ A ↔ a ∉ R.deleted ∧ P (data.atomLayer a).1)
    (hP : ∀ i j k : ℕ, P i → P k → i ≤ j → j ≤ k → P j) :
    M.RefinedRemark105 R A := by
  have hA : A ⊆ R.survivors := fun a ha =>
    (R.mem_survivors a).mpr ((hmem a).mp ha).1
  refine M.refinedRemark105_of_survivorLineConvex hpath R hA ?_
  intro line n m n' hn hn' hbetween hms
  rw [hmem] at hn hn' ⊢
  refine ⟨(R.mem_survivors m).mp hms, ?_⟩
  obtain ⟨hlow, hhigh⟩ := M.ra_atomLayer_le_of_between hpath hmono hbetween
  exact hP _ _ _ hn.2 hn'.2 hlow hhigh

/-- **Remark 10.5(i) over the refined adjacency for the surviving part of one
original layer `M~_l'`, unconditionally.**  This is the set Definition 12.8
calls `M~_l'`, printed page 137: "the atoms and edges of `M~_l'` are the same
as `M_l'` except some O-atoms being deleted". -/
theorem refinedRemark105_survivingLayer (M : RawIncidence)
    (hpath : M.LinePathWellFormed) {data : LayerData M}
    (hmono : data.ParentLayersMonotone) (R : data.Refinement)
    (layer : AtomLayer data.bounds) :
    M.RefinedRemark105 R (R.survivingLayer layer) := by
  refine M.refinedRemark105_of_atomLayerConvex hpath hmono R _
    (fun i => i = layer.1) ?_ ?_
  · intro a
    rw [R.mem_survivingLayer]
    exact and_congr_right fun _ =>
      ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩
  · intro i j k hi hk hij hjk
    omega

/-- **Remark 10.5(i) over the refined adjacency for `M~_<(l'+1,0)`,
unconditionally.**  A thin layer interval whose endpoint has index `0` cuts the
survivors at an ORIGINAL layer boundary -- that is
`Refinement.atomsThinIio_of_index_eq_zero` of `RefinedLayers.lean` -- so the
`atomLayer`-convex argument applies to it.

This is the set named in the proof of Proposition 12.9(8), printed page 138:
"note that by our conventions, `M_[1:l']` is just `M~_<(l'+1,0)` after the
refinement". -/
theorem refinedRemark105_atomsThinIio_of_index_zero (M : RawIncidence)
    (hpath : M.LinePathWellFormed) {data : LayerData M}
    (hmono : data.ParentLayersMonotone) (R : data.Refinement)
    {xi : ThinLayer data.bounds} (hxi : xi.index = 0) :
    M.RefinedRemark105 R (R.atomsThinIio xi) := by
  refine M.refinedRemark105_of_atomLayerConvex hpath hmono R _
    (fun i => i < xi.layer.1) ?_
    (fun _ _ _ _ hk _ hjk => Nat.lt_of_le_of_lt hjk hk)
  intro a
  rw [R.mem_atomsThinIio]
  refine and_congr_right fun _ => ?_
  simp only [ThinLayer.Lt]
  constructor
  · intro hlt
    rcases hlt with hlt | ⟨_, hlt⟩
    · exact hlt
    · rw [hxi] at hlt
      exact absurd hlt (Nat.not_lt_zero _)
  · exact fun hlt => Or.inl hlt

/-- **Remark 10.5(i) over the refined adjacency for the closed original layer
interval `M_[lo:hi]` of Definition 10.3, restricted to survivors,
unconditionally.**  Printed page 98: "Let `A` be a layer interval `M_[l1:l2]`
(Definition 10.3)". -/
theorem refinedRemark105_survivors_inter_atomsIcc (M : RawIncidence)
    (hpath : M.LinePathWellFormed) {data : LayerData M}
    (hmono : data.ParentLayersMonotone) (R : data.Refinement) (lo hi : ℕ) :
    M.RefinedRemark105 R (R.survivors ∩ data.atomsIcc lo hi) := by
  refine M.refinedRemark105_of_atomLayerConvex hpath hmono R _
    (fun i => lo ≤ i ∧ i ≤ hi) ?_ ?_
  · intro a
    rw [Finset.mem_inter, R.mem_survivors, data.mem_atomsIcc]
  · intro i j k hi' hk hij hjk
    omega

/-! ## The thin-layer intervals, and the one input they still need

Everything above is unconditional.  The thin-layer intervals `M~_[z:x]` of
Definition 12.8 are NOT, and this section isolates exactly why.

`Refinement.WellFormed.thinLayer_le_of_parent` of `RefinedLayers.lean` splits
into two halves.  Its original-layer half is `data.ParentLayersMonotone`, which
holds for every atom of `M`; that is what the previous section used, and it
crosses a deleted atom without difficulty.  Its index half is the field

  `parent_index_le : forall a in survivors, forall b in survivors,
     M.Parent a b -> atomLayer a = atomLayer b -> index b <= index a`

whose bond `M.Parent a b` is a bond of the AMBIENT molecule.  Two survivors of
one particle line separated only by deleted O-atoms have no ambient bond
between them, so this field says nothing about them and the index does not
chain along the line.  That is the whole obstruction, and it is not a
convexity statement.

In the print there is no obstruction, because Definition 12.8(2) applies Lemma
12.7 to a component `Q` of `M~_l'`, that is, to the molecule AFTER the
deletions of Definition 12.8(1), whose bonds already include the replacement
bonds of Definition 8.1(1); Lemma 12.7(ii), printed page 136, verbatim,

> "(ii) if `k < k'` then no atom in `M_(k)` can be parent of any atom in
> `M_(k')`"

is therefore a statement about refined parenthood.  `RefinedParentIndexLe`
below is `parent_index_le` with `M.Parent` replaced by that refined parenthood.
It is NOT assumed anywhere in this file: it is an explicit hypothesis of the
three theorems at the end of this section, which are accordingly CONDITIONAL.
`refinedParentIndexLe_parent_index_le` shows it implies the existing field, so
adding it to `Refinement.WellFormed` would strengthen that structure rather
than replace part of it.  Making that change is a change to
`RefinedLayers.lean`, which this file does not edit. -/

/-- **Definition 8.1(1) iterated, with the printed top/bottom assignment
kept.**  `a` is a refined parent of `b`: a chain of parent bonds of `M` from
`a` down to `b` all of whose interior atoms lie in `D`.

Definition 8.1(1), printed page 67, adds the replacement bonds "with the same
top/bottom assignment as `(e_1, e_3)` and `(e_2, e_4)`", and `e_1`, `e_3` are
serial at the deleted atom, so one is its bottom edge and the other its top
edge.  A single deletion therefore joins a child of `o` to a parent of `o`,
oriented the same way; this inductive is that, iterated.

`DeletedParentChain.toBondChain` forgets the orientation and lands in
`DeletedBondChain`, so refined parenthood implies refined adjacency exactly as
`M.Parent` implies `M.BondAdjacent`. -/
inductive DeletedParentChain (M : RawIncidence) (D : Finset M.Atom) :
    M.Atom → M.Atom → Prop where
  /-- A parent bond of `M`: a chain with no interior atom. -/
  | direct {a b : M.Atom} (h : M.Parent a b) : DeletedParentChain M D a b
  /-- One printed replacement bond, oriented: step down across the deleted
  atom `m`. -/
  | bridge {a m b : M.Atom} (h : M.Parent a m) (hm : m ∈ D)
      (rest : DeletedParentChain M D m b) : DeletedParentChain M D a b

/-- A chain of refined parenthood may be extended at its lower end across a
deleted atom. -/
theorem DeletedParentChain.snoc {D : Finset M.Atom} {a b c : M.Atom}
    (h : DeletedParentChain M D a b) :
    b ∈ D → M.Parent b c → DeletedParentChain M D a c := by
  induction h with
  | direct hab => exact fun hb hbc => .bridge hab hb (.direct hbc)
  | bridge hx hmx _ ih => exact fun hb hbc => .bridge hx hmx (ih hb hbc)

/-- Refined parenthood is refined adjacency, forgetting the orientation. -/
theorem DeletedParentChain.toBondChain {D : Finset M.Atom} {a b : M.Atom}
    (h : DeletedParentChain M D a b) : DeletedBondChain M D a b := by
  induction h with
  | direct hab => exact .direct (Or.inl hab)
  | bridge ham hm _ ih => exact .bridge (Or.inl ham) hm ih

/-- The original layer never increases going down a chain of refined
parenthood.  Unconditional: `ParentLayersMonotone` is Definition 3.1(5c), a
statement about all atoms of `M`. -/
theorem atomLayer_le_of_deletedParentChain {data : LayerData M}
    (hmono : data.ParentLayersMonotone) {D : Finset M.Atom} {a b : M.Atom}
    (h : DeletedParentChain M D a b) :
    (data.atomLayer b).1 ≤ (data.atomLayer a).1 := by
  induction h with
  | direct hab => exact hmono hab
  | bridge ham _ _ ih => exact Nat.le_trans ih (hmono ham)

/-- **The one input the thin-layer intervals still need.**  This is the field
`Refinement.WellFormed.parent_index_le` of `RefinedLayers.lean`, which is
Lemma 12.7(ii) of printed page 136, with the ambient bond `M.Parent a b`
replaced by the refined parenthood `DeletedParentChain M R.deleted a b` of
Definition 8.1(1).

It is NOT a theorem of this development and it is NOT assumed anywhere in this
file; the theorems that take it say so in their statements. -/
def RefinedParentIndexLe (M : RawIncidence) {data : LayerData M}
    (R : data.Refinement) : Prop :=
  ∀ a ∈ R.survivors, ∀ b ∈ R.survivors,
    DeletedParentChain M R.deleted a b →
      data.atomLayer a = data.atomLayer b → R.index b ≤ R.index a

/-- The refined input implies the existing ambient field
`Refinement.WellFormed.parent_index_le`, by the `direct` constructor.  So
`RefinedParentIndexLe` strengthens `Refinement.WellFormed`; it does not
contradict or replace any part of it. -/
theorem refinedParentIndexLe_parent_index_le (M : RawIncidence)
    {data : LayerData M} {R : data.Refinement}
    (hidx : M.RefinedParentIndexLe R) :
    ∀ a ∈ R.survivors, ∀ b ∈ R.survivors, M.Parent a b →
      data.atomLayer a = data.atomLayer b → R.index b ≤ R.index a :=
  fun a ha b hb hparent => hidx a ha b hb (.direct hparent)

/-- `Refinement.WellFormed.thinLayer_le_of_parent` over refined parenthood.
The original layer half is unconditional; the index half is the named input. -/
theorem thinLayer_le_of_deletedParentChain {data : LayerData M}
    {R : data.Refinement} (hmono : data.ParentLayersMonotone)
    (hidx : M.RefinedParentIndexLe R) {a b : M.Atom} (ha : a ∈ R.survivors)
    (hb : b ∈ R.survivors) (h : DeletedParentChain M R.deleted a b) :
    (R.thinLayer b).Le (R.thinLayer a) := by
  have hlayer := atomLayer_le_of_deletedParentChain hmono h
  by_cases heq : (data.atomLayer b).1 = (data.atomLayer a).1
  · have hsame : data.atomLayer a = data.atomLayer b := (Subtype.ext heq).symm
    exact Or.inr ⟨heq, hidx a ha b hb h hsame⟩
  · refine Or.inl ?_
    show (data.atomLayer b).1 < (data.atomLayer a).1
    omega

/-- **The thin layer is monotone along a chain of parent bonds of `M`, across
deletions**, GIVEN the named input `RefinedParentIndexLe`.  The proof groups
the chain at its deleted atoms into steps of refined parenthood, exactly as
`refinedSameComponentWithin_of_lineParentChain` groups it into steps of refined
adjacency. -/
theorem ra_thinLayer_le_of_lineChain {data : LayerData M} {R : data.Refinement}
    (hmono : data.ParentLayersMonotone) (hidx : M.RefinedParentIndexLe R)
    {Q : M.Atom → Prop} {high low : M.Atom} (hhigh : high ∈ R.survivors)
    (hlow : low ∈ R.survivors)
    (h : Relation.ReflTransGen
      (fun parent child => M.Parent parent child ∧ Q parent ∧ Q child)
      high low) :
    (R.thinLayer low).Le (R.thinLayer high) := by
  have key : ∀ y : M.Atom,
      Relation.ReflTransGen
        (fun parent child => M.Parent parent child ∧ Q parent ∧ Q child)
        high y →
      (y ∈ R.survivors ∧ (R.thinLayer y).Le (R.thinLayer high)) ∨
        (y ∈ R.deleted ∧ ∃ u : M.Atom, u ∈ R.survivors ∧
          (R.thinLayer u).Le (R.thinLayer high) ∧
            DeletedParentChain M R.deleted u y) := by
    intro y hy
    induction hy with
    | refl => exact Or.inl ⟨hhigh, ThinLayer.le_refl _⟩
    | @tail b c _ hstep ih =>
        by_cases hcdel : c ∈ R.deleted
        · rcases ih with ⟨hbS, hble⟩ | ⟨hbdel, u, huS, hule, hchain⟩
          · exact Or.inr ⟨hcdel, b, hbS, hble, .direct hstep.1⟩
          · exact Or.inr ⟨hcdel, u, huS, hule, hchain.snoc hbdel hstep.1⟩
        · have hcS : c ∈ R.survivors := (R.mem_survivors c).mpr hcdel
          rcases ih with ⟨hbS, hble⟩ | ⟨hbdel, u, huS, hule, hchain⟩
          · exact Or.inl ⟨hcS, ThinLayer.le_trans
              (thinLayer_le_of_deletedParentChain hmono hidx hbS hcS
                (.direct hstep.1)) hble⟩
          · exact Or.inl ⟨hcS, ThinLayer.le_trans
              (thinLayer_le_of_deletedParentChain hmono hidx huS hcS
                (hchain.snoc hbdel hstep.1)) hule⟩
  rcases key low h with ⟨_, hle⟩ | ⟨hdel, _⟩
  · exact hle
  · exact absurd hdel ((R.mem_survivors low).mp hlow)

/-- **The thin layer is monotone along every particle line**, GIVEN the named
input `RefinedParentIndexLe`.  Compare
`Remark105.r105_thinLayer_le_of_between`, which obtains the same conclusion
from a convexity certificate asserting that no atom between two survivors is
deleted -- a certificate a probe refutes.  Here the deleted atoms are crossed
rather than assumed away. -/
theorem ra_thinLayer_le_of_between (M : RawIncidence)
    (hpath : M.LinePathWellFormed) {data : LayerData M} {R : data.Refinement}
    (hmono : data.ParentLayersMonotone) (hidx : M.RefinedParentIndexLe R)
    {line : M.Line} {n m n' : M.Atom} (hn : n ∈ R.survivors)
    (hm : m ∈ R.survivors) (hn' : n' ∈ R.survivors)
    (hbetween : M.RaBetween line n m n') :
    (R.thinLayer n).Le (R.thinLayer m) ∧ (R.thinLayer m).Le (R.thinLayer n') := by
  obtain ⟨edgeN, edgeM, edgeN', hlineN, hBEn, hBEm, hBEn', hnm, hmn'⟩ :=
    hbetween
  have hlineM : M.lineOfEdge edgeM = line :=
    (M.lineOfEdge_eq_of_edgePrecedes hnm).symm.trans hlineN
  exact ⟨ra_thinLayer_le_of_lineChain hmono hidx hm hn
      (raParentChain_of_edgePrecedes hpath hBEn hBEm hlineN hnm),
    ra_thinLayer_le_of_lineChain hmono hidx hn' hm
      (raParentChain_of_edgePrecedes hpath hBEm hBEn' hlineM hmn')⟩

/-- **Remark 10.5(i) over the refined adjacency for a thin layer interval**,
printed page 98 ("or the same for thin layers (defined in Definition 12.8
below)"), CONDITIONAL on the named input `RefinedParentIndexLe`.

This theorem is not unconditional, and the hypothesis `hidx` is not a
convexity certificate: it is Lemma 12.7(ii) read over the refined bonds, and
`refinedParentIndexLe_parent_index_le` shows it strengthens the existing field
`Refinement.WellFormed.parent_index_le`.  Without it the index half of
`Refinement.WellFormed.thinLayer_le_of_parent` does not chain across a deleted
atom and the surviving atoms of a particle line between two atoms of a thin
interval are not known to lie in that interval. -/
theorem refinedRemark105_of_thinLayerConvex (M : RawIncidence)
    (hpath : M.LinePathWellFormed) {data : LayerData M}
    (hmono : data.ParentLayersMonotone) (R : data.Refinement)
    (hidx : M.RefinedParentIndexLe R) (A : Finset M.Atom)
    (P : ThinLayer data.bounds → Prop)
    (hmem : ∀ a : M.Atom, a ∈ A ↔ a ∉ R.deleted ∧ P (R.thinLayer a))
    (hP : ∀ zeta xi eta : ThinLayer data.bounds, P zeta → P eta →
      zeta.Le xi → xi.Le eta → P xi) :
    M.RefinedRemark105 R A := by
  have hA : A ⊆ R.survivors := fun a ha =>
    (R.mem_survivors a).mpr ((hmem a).mp ha).1
  refine M.refinedRemark105_of_survivorLineConvex hpath R hA ?_
  intro line n m n' hn hn' hbetween hms
  have hnS : n ∈ R.survivors := hA hn
  have hn'S : n' ∈ R.survivors := hA hn'
  rw [hmem] at hn hn' ⊢
  refine ⟨(R.mem_survivors m).mp hms, ?_⟩
  obtain ⟨hlow, hhigh⟩ := M.ra_thinLayer_le_of_between hpath hmono hidx hnS hms
    hn'S hbetween
  exact hP _ _ _ hn.2 hn'.2 hlow hhigh

/-- **Remark 10.5(i) over the refined adjacency for one thin layer `M~_z`**,
conditional on `RefinedParentIndexLe`. -/
theorem refinedRemark105_atomsAtThin (M : RawIncidence)
    (hpath : M.LinePathWellFormed) {data : LayerData M}
    (hmono : data.ParentLayersMonotone) (R : data.Refinement)
    (hidx : M.RefinedParentIndexLe R) (zeta : ThinLayer data.bounds) :
    M.RefinedRemark105 R (R.atomsAtThin zeta) := by
  refine M.refinedRemark105_of_thinLayerConvex hpath hmono R hidx _
    (fun z => z = zeta) (fun a => R.mem_atomsAtThin zeta a) ?_
  intro zeta0 xi eta hzeta0 heta hlow hhigh
  rw [ThinLayer.ext_iff'] at hzeta0 heta ⊢
  simp only [ThinLayer.Le] at hlow hhigh
  omega

/-- **Remark 10.5(i) over the refined adjacency for a closed thin layer
interval `M~_[z:x]`**, conditional on `RefinedParentIndexLe`. -/
theorem refinedRemark105_atomsThinIcc (M : RawIncidence)
    (hpath : M.LinePathWellFormed) {data : LayerData M}
    (hmono : data.ParentLayersMonotone) (R : data.Refinement)
    (hidx : M.RefinedParentIndexLe R) (zeta xi : ThinLayer data.bounds) :
    M.RefinedRemark105 R (R.atomsThinIcc zeta xi) := by
  refine M.refinedRemark105_of_thinLayerConvex hpath hmono R hidx _
    (fun z => zeta.Le z ∧ z.Le xi) (fun a => R.mem_atomsThinIcc zeta xi a) ?_
  intro _ _ _ hzeta0 heta hlow hhigh
  exact ⟨ThinLayer.le_trans hzeta0.1 hlow, ThinLayer.le_trans hhigh heta.2⟩

/-- **Remark 10.5(i) over the refined adjacency for an open thin layer interval
`M~_(z:x)`**, conditional on `RefinedParentIndexLe`. -/
theorem refinedRemark105_atomsThinIoo (M : RawIncidence)
    (hpath : M.LinePathWellFormed) {data : LayerData M}
    (hmono : data.ParentLayersMonotone) (R : data.Refinement)
    (hidx : M.RefinedParentIndexLe R) (zeta xi : ThinLayer data.bounds) :
    M.RefinedRemark105 R (R.atomsThinIoo zeta xi) := by
  refine M.refinedRemark105_of_thinLayerConvex hpath hmono R hidx _
    (fun z => zeta.Lt z ∧ z.Lt xi) (fun a => R.mem_atomsThinIoo zeta xi a) ?_
  intro _ _ _ hzeta0 heta hlow hhigh
  exact ⟨ThinLayer.lt_of_lt_of_le hzeta0.1 hlow,
    ThinLayer.lt_of_le_of_lt hhigh heta.2⟩

/-- **Remark 10.5(i) over the refined adjacency for an upper thin layer
interval `M~_>z`**, conditional on `RefinedParentIndexLe`.  This is the shape
of `remark105AboveU` and `remark105AboveD` of `b1213Hypotheses`. -/
theorem refinedRemark105_atomsThinIoi (M : RawIncidence)
    (hpath : M.LinePathWellFormed) {data : LayerData M}
    (hmono : data.ParentLayersMonotone) (R : data.Refinement)
    (hidx : M.RefinedParentIndexLe R) (zeta : ThinLayer data.bounds) :
    M.RefinedRemark105 R (R.atomsThinIoi zeta) := by
  refine M.refinedRemark105_of_thinLayerConvex hpath hmono R hidx _
    (fun z => zeta.Lt z) (fun a => R.mem_atomsThinIoi zeta a) ?_
  intro _ _ _ hzeta0 _ hlow _
  exact ThinLayer.lt_of_lt_of_le hzeta0 hlow

/-- **Remark 10.5(i) over the refined adjacency for a lower thin layer interval
`M~_<x`**, conditional on `RefinedParentIndexLe`.  For `x` of index `0` this is
already unconditional, by
`refinedRemark105_atomsThinIio_of_index_zero`. -/
theorem refinedRemark105_atomsThinIio (M : RawIncidence)
    (hpath : M.LinePathWellFormed) {data : LayerData M}
    (hmono : data.ParentLayersMonotone) (R : data.Refinement)
    (hidx : M.RefinedParentIndexLe R) (xi : ThinLayer data.bounds) :
    M.RefinedRemark105 R (R.atomsThinIio xi) := by
  refine M.refinedRemark105_of_thinLayerConvex hpath hmono R hidx _
    (fun z => z.Lt xi) (fun a => R.mem_atomsThinIio xi a) ?_
  intro _ _ _ _ heta _ hhigh
  exact ThinLayer.lt_of_le_of_lt hhigh heta

end RawIncidence

end Boltzmann.Molecule
