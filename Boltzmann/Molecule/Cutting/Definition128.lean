import Boltzmann.Molecule.Cutting.Section122
import Boltzmann.Molecule.Cutting.Lemma127Cycle
import Boltzmann.Molecule.Definition320

/-!
# Definition 12.8 as a construction, and Proposition 12.9(1)-(5)

Locked source: arXiv:2408.07818v3 (Deng-Hani-Ma), printed pages 137-138.

`Boltzmann.Molecule.Cutting.RefinedLayers` records Definition 12.8 as a
structure `LayerData.Refinement` whose guarantees are the assumed fields of
`LayerData.Refinement.WellFormed`, and nothing in the repository builds one.
This file runs the deletion process of Definition 12.8(1) as an actual finite
process, builds the thin layer assignment of Definition 12.8(1)-(2) out of the
proved Lemma 12.7 (`RawIncidence.cyc127_lemma127`), and proves Proposition
12.9(1), (3), (4) and (5) of the object so constructed.

Proposition 12.9(2) is NOT proved here.  It is derived from two named
predicates that stand for two printed inputs, Proposition 10.4(4) and the
rho-accounting sentence of the printed proof; neither is proved anywhere in
this repository.  The refinement built here refines one single layer, so the
`forest` field of `LayerData.Refinement.WellFormed`, which quantifies over the
thin layers of every layer, is out of reach of it; no `WellFormed` is built
here either.

Definition 12.8 (Layer refining), printed page 137, verbatim:

> "Let `M` be a molecule formed by layers `M_l'`, as in Proposition 10.4.  We
> define the following operation of layer refining to turn `M_l'` into a new
> layered molecule `M~_l'`.  Here the atoms and edges of `M~_l'` are the same
> as `M_l'` except some O-atoms being deleted as in Definition 8.1 (for
> convenience, we will not distinguish between `M_l'` and `M~_l'` below), but
> the layering of the atoms are different: the atoms in `M~_l'` are divided
> into at most `Gamma + 2` disjoint subsets, each of them indicated by a
> refined layer number.  We will call these thin layers.  The layer refining
> process is defined as follows:
>   (1) Recall all the clusters (i.e. C-molecules) in `M_l'`.  We repeatedly
>       delete O-atoms in `M_l'`, as long as each deletion disconnects two
>       cyclic clusters `Qj` (i.e. these two clusters belong to different
>       components after deletion), until no more O-atoms can be deleted.  For
>       each connected component of `M_l'` that does not contain a cyclic
>       cluster, we assign thin layer `(l', 0)` to all its atoms; note that
>       with this definition, the thin layer `(l', 0)` plays a special role
>       different from those thin layers `(l', k)` for `k >= 1`.
>   (2) Apply Lemma 12.7 to each component `Q` of `M_l'` that contains a
>       cyclic cluster (we are guaranteed to have `rho(Q) <= Gamma`, which will
>       be proved in Proposition 12.9 below), to divide it into `Qk`, where
>       `1 <= k <= Gamma + 1`.  Then, for each atom in `M_l'`, assign it thin
>       layer `(l', k)` if it belongs to `Qk` for some component `Q`.
> The thin layers defined above are linearly ordered by lexicographic ordering
> (where we first compare `l'` and then compare `k`); if layer `l'` is not
> refined, we identify it with `(l', 0)`.  Note that the original layer `l'`
> precisely contains all the thin layers `(l', k)`.  For any `z` and `x`, we
> define `M~_z` to be the set of atoms with thin layer `z`; the associated
> notions `M~_(z:x)`, `M~_[z:h]` etc. are defined similarly."

Proposition 12.9, printed pages 137-138, verbatim:

> "If we perform the layer refining for `l'` as in Definition 12.8, then
>   (1) The number of O-atoms deleted in the process is at most
>       `R_l' := rho(M_l')`.
>   (2) After deleting the O-atoms, each component `Q` of `M_l'` that contains
>       a cyclic cluster satisfies `rho(Q) <= Gamma`, in particular Lemma 12.7
>       is applicable in Definition 12.8.
>   (3) Each `M~_(l',k)` (where `1 <= k <= Gamma + 1`) is a forest, and has
>       most `R_l'` connected components.
>   (4) `M~_(l',0)` is a forest, and the number of components of `M~_(l',0)` is
>       not more than the number of components of `M_l'` before refining.
> Now consider the result of refining any set of layers in `M`, which we still
> denote by `M` for convenience.  Then we have the followings
>   (5) For `z < x`, no atom in `M~_z` can be parent of any atom in `M~_x`.
>   (6) Each connected component of `M~_(l',0)` (where `l' <= l`) must
>       intersect some particle line `p` in `r(M_l')`.
>   (7) With at most `2 R_l'` exceptions, for each particle line `p` in
>       `p(M_l')`, either `p` intersects a component of `M~_(l',0)`, or it
>       intersects a component of `M~_(l',k)` for some `1 <= k <= Gamma + 1`,
>       or `p` is in `r(M_l')`.
>   (8) Recall `R = sum over l' of R_l'`.  For each `l' < l`, with at most `2R`
>       exceptions, each particle line `p` in `r(M_l')` either forms an initial
>       link within `M~_<(l'+1,0)`, or is connected to a cycle or another
>       particle line `p'` in `r(M_l')` via the subset `M~_<(l'+1,0)`."

The proof, Parts 1 and 2, printed page 138, verbatim:

> "Proof part 1.  First note the following facts about the refinement in
> Definition 12.8:
>   (i) Deleting any O-atom `o` in `M_l'` always breaks a component of `M_l'`
>       into two;
>  (ii) Each component of `M_l'` that does not contain a cyclic cluster remain
>       the same after refining.  Each of the other components after refining
>       contains a unique cyclic cluster.
> In fact, (i) is true because if `n1` and `n2` are the two atoms adjacent to
> `o` along two ov-segments in two different particle lines, then they cannot
> be connected after deleting `o`, otherwise we get a cycle (before deleting
> `o`) in view of the two bonds from `o` to `nj` (`j` in `{1, 2}`), such that
> the two bonds at `o` are not serial in the cycle, contradicting Proposition
> 10.4 (3).  Also (ii) is obvious by our construction (each component not
> containing cyclic clusters is not affected, and each component after refining
> cannot contain two cyclic clusters, otherwise we would be able to delete one
> more O-atom).
> Proof part 2.  Next we prove (1)-(4).  Note first that the number of cyclic
> clusters in `M_l'` does not exceed `R_l'` (because each cyclic cluster
> contributes one the to the value of `rho(M_l')`).  Now (1) is easy because
> each deletion increases the number of cyclic components by 1 (due to (i)
> above), and this number cannot exceed `R_l'` which is the total number of
> cyclic clusters (imagine we delete all O-atoms, then the number of cyclic
> components would be equal to `R_l'`), so the number of O-atoms deleted cannot
> exceed `R_l'`.  Moreover, (2) follows from the fact that each component
> contains only one cyclic cluster (the other clusters are trees and do not add
> to the `rho` value, and joining the clusters by O-atoms also does not
> increase the `rho` value).
> Also (4) is obvious because `M~_(l',0)` has not been affected by the deletion
> of O-atoms, and is a forest because it does not contain any cyclic cluster
> (cf. Proposition 10.4 (3)).  As for (3), the number of components of
> `M~_(l',k)` (`k >= 1`) is at most `R_l'` because this is an upper bound for
> the number of components of `M_l'` containing one cyclic cluster; also each
> `M~_(l',k)` (`k >= 1`) is a forest which directly follows from Lemma 12.7.
> Proof part 3.  Now we prove (5)-(8), where we perform layer refining to any
> set of layers `l'`, and denote the result still by `M`.  To prove (5), due to
> the lexicographic ordering of thin layers, we only need to prove it for a
> single layer `l'`, and we only need to consider those components containing
> one cyclic cluster `Qj` (otherwise all thin layers are `(l', 0)`).  But by
> definition, this follows from Lemma 12.7 (for each component of `M_l'`) and
> the fact that no bond exists between different components of `M_l'`."

Definition 8.1(1), printed page 67, verbatim:

> "(1) Delete an O-atom.  Let `o` be an O-atom with 4 edges `ei` (`1 <= i <=
> 4`) connected to other atoms `ni`, where `e1` and `e3` are serial and same
> for `e2` and `e4`.  By deleting the O-atom `o`, we remove `o` and the 4 edges
> `ej` from `M`, and add two bonds `e1'` between `n1` and `n3`, and `e2'`
> between `n2` and `n4`, with the same top/bottom assignment as `(e1, e3)` and
> `(e2, e4)`.  Here if some `ni` is absent, say `e3` is a free end at `o`, then
> the bond `(e1, e3)` should be replaced by a free end at `n1`, etc."

Definition 3.11 (Clusters), printed page 29, verbatim:

> "Given a molecule `M`, we obtain a new molecule `M'` by deleting all O-atoms
> from `M` as in Definition 3.10, leaving only C-atoms.  The connected
> components `(M1, ..., Mk)` of `M'` are called the clusters of `M`.  We say
> that an O-atom `o` joins `Mj` and `Mj'` if the two particle lines at `o`
> connects the C-atoms in `Mj` and in `Mj'` respectively.  We also define the
> auxiliary cluster graph to be the graph with nodes being clusters `Mj`, and
> an edge is drawn between `Mj` and `Mj'` for each O-atom joining them."

Definition 3.13 (Recollision number), printed page 29, verbatim:

> "Given a subset `A` of `M`, we define its recollision number by
> `rho(A) = #bond(A) - |A| + #comp(A)`, where `#bond(A)` and `#comp(A)` are
> respectively the number of bonds between atoms in `A`, and the number of
> connected components of `A`.  We say a set `A` is recollisional (or
> equivalently cyclic) if `rho(A) > 0`."

Proposition 10.4(3)-(4), printed page 96, verbatim:

> "(3) Any cycle in a single layer `M_l'` must be formed by ov-segments
> connecting C-atoms in the same cluster.  In particular, for any cycle in a
> single layer `M_l'` and any O-atom in this cycle, the two bonds of the cycle
> at this O-atom must be serial.  see Figure 18.
> (4) For any cluster `Q` in each layer `M_l'`, we have that `rho(Q) <= Gamma`
> (Definition 3.13).  Recall that a cluster `Q` or component is cyclic (or
> recollisional) if `rho(Q) > 0`, i.e. if it contains a cycle."

## The model of "deleting an O-atom"

Definition 8.1(1) removes the atom `o` together with its four edges and adds
back two bonds, one joining `n1` to `n3` and one joining `n2` to `n4`.  This
development has no operation that builds a new `RawIncidence`, and the whole
Definition 12.8 development in `RefinedLayers` models the deletions by
`Refinement.survivors = M.atomFinset \ R.deleted`, that is, by restricting the
ambient incidence structure to the surviving atoms.  This file keeps that
model: a deletion step replaces the surviving atom set `S` by `S.erase o`, and
the two replacement bonds of Definition 8.1(1) are simply absent.  This is
recorded as a gap in the list below.

## The two circuit ranks below are different numbers

Two Definition 3.13 numbers occur below and they must not be confused.

* The `rho` of a *component* of the layer is
  `RawIncidence.recollisionNumber hbond`, Definition 3.13 evaluated on a set
  of atoms of `M` counting the bonds of `M` between them.  This is the
  quantity that Proposition 12.9(2) bounds and that Lemma 12.7 consumes, and
  it is computed in the surviving-atom model described above.
* The `rho` of a *cluster* is `MoleculeData.layerClusterRecollisionNumber`,
  the circuit rank `#bond - #C-atom + 1` of the C-skeleton of the layer
  restricted to that cluster.  Its vertices are the C-atoms of the layer and
  its edge identities are the maximal ov-segments of the layer with two
  retained C-endpoints, so a bond of the cluster that runs through an O-atom
  is present as the merged bond of Definition 8.1(1), which is what Definition
  3.11 prescribes and what makes a cluster a C-molecule.

Evaluating Definition 3.13 on the raw C-atoms of a cluster inside `M` itself
would be a third, wrong, number: every bond of the cluster that runs through
an O-atom is missing there, while by Proposition 10.4(3) a cycle of a single
layer is formed by ov-segments joining C-atoms of one cluster, so those merged
bonds are precisely what carries it.  Both named predicates below use the
cluster circuit rank, so neither is falsified by a cycle through an O-atom.

## What is NOT proved here

* The two replacement bonds of Definition 8.1(1) inside the surviving-atom
  model; see the paragraph above.  They are present in the cluster circuit
  rank, which is computed in the C-skeleton and not in `M`.
* The cluster decomposition of Definition 3.11 is used for the cluster circuit
  rank, but "component containing a cyclic cluster" is still read throughout
  as "cyclic component", as already in `RefinedLayers`; the two agree under
  Proposition 10.4(3), which this development does not have.
* Printed facts (i) and (ii) of Proof part 1.  The paper derives (i) from
  Proposition 10.4(3) and reads (ii) off its construction; neither route is
  available here.  What survives of them is imposed as the legality
  requirement `cyclicStays` on a deletion step, see `def128DeletionStep`,
  which only shrinks the set of legal steps.  The other half of (ii) is not
  imposed: it is proved in `clr_deletionStep_acyclicFixed`.
* The printed sentence of Proposition 12.9(2), "the other clusters are trees
  and do not add to the `rho` value, and joining the clusters by O-atoms also
  does not increase the `rho` value": this is the named predicate
  `def128ComponentRankFromCluster`.
* Proposition 10.4(4) itself: this is the named predicate
  `def128Proposition104Four`.
* Proposition 10.4(3) is quoted above but appears in no proof.  Two printed
  steps rest on it and are absorbed by the reading "cyclic cluster = cyclic
  component": the forest half of Proposition 12.9(4), which becomes the
  triviality that a set all of whose components are acyclic has circuit rank
  zero, and printed fact (i) above.
* Proposition 12.9(6), (7) and (8), which are statements about the particle
  line sets `p(M_l')` and `r(M_l')` and about initial links.
* No `LayerData.Refinement.WellFormed` is constructed, here or anywhere in the
  repository.  `LayerData.def128RefinementOfLayer` refines one layer, so for
  any other layer every atom keeps index `0` and the thin set `(layer2, 0)` is
  the whole of `atomsAt layer2`, which need not be a forest; the `forest`
  field of `WellFormed` quantifies over all thin layers and would claim that
  it is.
* No legal deletion step is exhibited anywhere in the repository, so nothing
  here certifies that the process of Definition 12.8(1) can take even one
  step.  Every statement below about `def128Reaches` would remain true, with
  `def128_exists_terminal_run` discharged by the reflexive run, if no legal
  step existed in any model.  This is a repository-wide pattern and not
  specific to this file.

The cycle-extraction input `RawIncidence.lemma127HasLowestCycleAtom` is not
assumed anywhere in this file and is not a parameter of anything built here.
Lemma 12.7 is invoked once, in `RawIncidence.def128_lemma127_applicable`,
through `RawIncidence.cyc127_lemma127` of
`Boltzmann.Molecule.Cutting.Lemma127Cycle`, which proves Lemma 12.7 outright
out of the acyclicity of Definition 3.1(5b).  Accordingly the construction
below carries `hacyclic : M.ParentAcyclic` where it used to carry the
cycle-extraction assumption: a certificate that every molecule of Definition
3.1 already has, in place of an unproved input.
-/

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

namespace RawIncidence

variable {M : RawIncidence}

/-- Equality of connected components of a selected atom set is decided
classically, exactly as in `RawIncidence.bondComponentNumber`. -/
noncomputable instance def128DecidableEqBondComponent (M : RawIncidence)
    (A : Finset M.Atom) : DecidableEq (M.BondComponent A) :=
  Classical.decEq _

/-- The connected components of a selected atom set form a finite type.  The
decidability of the component relation is classical, exactly as in
`RawIncidence.bondComponentNumber`, which is where Definition 3.13's
`#comp(A)` is defined. -/
noncomputable instance def128BondComponentFintype (M : RawIncidence)
    (A : Finset M.Atom) : Fintype (M.BondComponent A) := by
  classical
  infer_instance

/-- Definition 3.13's `#comp(A)` is the cardinality of the component type. -/
theorem def128_card_bondComponent (M : RawIncidence) (A : Finset M.Atom) :
    Fintype.card (M.BondComponent A) = M.bondComponentNumber A := by
  classical
  unfold bondComponentNumber
  congr

/-! ## Connected components of a selected atom set, without a membership proof

`RawIncidence.componentOfAtomIn` of `RefinedLayers` takes an element of the
subtype `M.AtomIn A`.  Every statement about the deletion process compares
components of two different atom sets, so a version whose argument is a bare
atom is much more convenient; `def128_compOf_eq_componentOfAtomIn` identifies
the two. -/

/-- The connected component of `x` inside the selected atom set `S`, empty
when `x` is not selected. -/
noncomputable def def128CompOf (M : RawIncidence) (S : Finset M.Atom)
    (x : M.Atom) : Finset M.Atom := by
  classical
  exact S.filter fun y => ∃ hy : y ∈ S, ∃ hx : x ∈ S,
    M.SameBondComponentWithin S ⟨y, hy⟩ ⟨x, hx⟩

/-- Membership in the component of an atom. -/
theorem def128_mem_compOf (M : RawIncidence) (S : Finset M.Atom)
    (x y : M.Atom) :
    y ∈ M.def128CompOf S x ↔ ∃ hy : y ∈ S, ∃ hx : x ∈ S,
      M.SameBondComponentWithin S ⟨y, hy⟩ ⟨x, hx⟩ := by
  classical
  simp [def128CompOf]

/-- A component is part of the selected atom set. -/
theorem def128_compOf_subset (M : RawIncidence) (S : Finset M.Atom)
    (x : M.Atom) : M.def128CompOf S x ⊆ S := by
  intro y hy
  exact ((M.def128_mem_compOf S x y).mp hy).fst

/-- A selected atom lies in its own component. -/
theorem def128_self_mem_compOf (M : RawIncidence) {S : Finset M.Atom}
    {x : M.Atom} (hx : x ∈ S) : x ∈ M.def128CompOf S x := by
  rw [M.def128_mem_compOf]
  exact ⟨hx, hx, Relation.EqvGen.refl _⟩

/-- The bare-atom component agrees with `componentOfAtomIn`. -/
theorem def128_compOf_eq_componentOfAtomIn (M : RawIncidence)
    {S : Finset M.Atom} {x : M.Atom} (hx : x ∈ S) :
    M.def128CompOf S x = M.componentOfAtomIn S ⟨x, hx⟩ := by
  ext y
  rw [M.def128_mem_compOf, M.mem_componentOfAtomIn]
  constructor
  · rintro ⟨hy, _, hsame⟩
    exact ⟨hy, hsame⟩
  · rintro ⟨hy, hsame⟩
    exact ⟨hy, hx, hsame⟩

/-- Two connected selected atoms have the same component. -/
theorem def128_compOf_eq_of_same (M : RawIncidence) {S : Finset M.Atom}
    {x y : M.Atom} (hx : x ∈ S) (hy : y ∈ S)
    (h : M.SameBondComponentWithin S ⟨x, hx⟩ ⟨y, hy⟩) :
    M.def128CompOf S x = M.def128CompOf S y := by
  ext z
  rw [M.def128_mem_compOf, M.def128_mem_compOf]
  constructor
  · rintro ⟨hz, _, hzx⟩
    exact ⟨hz, hy, Relation.EqvGen.trans _ _ _ hzx h⟩
  · rintro ⟨hz, _, hzy⟩
    exact ⟨hz, hx, Relation.EqvGen.trans _ _ _ hzy
      (Relation.EqvGen.symm _ _ h)⟩

/-- An atom of a component has that component as its own. -/
theorem def128_compOf_eq_of_mem (M : RawIncidence) {S : Finset M.Atom}
    {x y : M.Atom} (hy : y ∈ M.def128CompOf S x) :
    M.def128CompOf S y = M.def128CompOf S x := by
  obtain ⟨hyS, hxS, hsame⟩ := (M.def128_mem_compOf S x y).mp hy
  exact M.def128_compOf_eq_of_same hyS hxS hsame

/-- Bond-adjacent selected atoms have the same component. -/
theorem def128_compOf_eq_of_bondAdjacent (M : RawIncidence)
    {S : Finset M.Atom} {x y : M.Atom} (hx : x ∈ S) (hy : y ∈ S)
    (hadj : M.BondAdjacent x y) :
    M.def128CompOf S x = M.def128CompOf S y :=
  M.def128_compOf_eq_of_same hx hy
    (Relation.EqvGen.rel (⟨x, hx⟩ : M.AtomIn S) ⟨y, hy⟩ hadj)

/-- Equal components detect connectedness. -/
theorem def128_same_of_compOf_eq (M : RawIncidence) {S : Finset M.Atom}
    {x y : M.Atom} (hx : x ∈ S) (hy : y ∈ S)
    (h : M.def128CompOf S x = M.def128CompOf S y) :
    M.SameBondComponentWithin S ⟨x, hx⟩ ⟨y, hy⟩ := by
  have hmem : x ∈ M.def128CompOf S y := by
    rw [← h]
    exact M.def128_self_mem_compOf hx
  obtain ⟨_, _, hsame⟩ := (M.def128_mem_compOf S y x).mp hmem
  exact hsame

/-! ## Paths inside a selected atom set -/

/-- Bond connectivity inside a selected atom set, as a reflexive transitive
closure.  Bond adjacency is symmetric, so this is the same relation as
`SameBondComponentWithin`, and only the one-directional form allows the head
induction used below. -/
def def128Reach (M : RawIncidence) (S : Finset M.Atom) (a b : M.AtomIn S) :
    Prop :=
  Relation.ReflTransGen (fun x y : M.AtomIn S => M.BondAdjacent x.1 y.1) a b

/-- Bond connectivity inside a selected atom set is symmetric. -/
theorem def128_reach_symm (M : RawIncidence) (S : Finset M.Atom)
    {a b : M.AtomIn S} (h : M.def128Reach S a b) : M.def128Reach S b a := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih =>
      exact Relation.ReflTransGen.head (M.bondAdjacent_symm hstep) ih

/-- A path inside a selected atom set gives a component equality. -/
theorem def128_same_of_reach (M : RawIncidence) (S : Finset M.Atom)
    {a b : M.AtomIn S} (h : M.def128Reach S a b) :
    M.SameBondComponentWithin S a b := by
  induction h with
  | refl => exact Relation.EqvGen.refl _
  | tail _ hstep ih =>
      exact Relation.EqvGen.trans _ _ _ ih (Relation.EqvGen.rel _ _ hstep)

/-- A component equality gives a path inside the selected atom set. -/
theorem def128_reach_of_same (M : RawIncidence) (S : Finset M.Atom)
    {a b : M.AtomIn S} (h : M.SameBondComponentWithin S a b) :
    M.def128Reach S a b := by
  induction h with
  | rel _ _ hstep => exact Relation.ReflTransGen.single hstep
  | refl _ => exact Relation.ReflTransGen.refl
  | symm _ _ _ ih => exact M.def128_reach_symm S ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact Relation.ReflTransGen.trans ih₁ ih₂


/-! ## The circuit rank is the sum of the circuit ranks of the components -/

/-- Distinct components of a selected atom set are disjoint. -/
theorem def128_disjoint_componentOfClass (M : RawIncidence)
    (A : Finset M.Atom) {c c' : M.BondComponent A} (hne : c ≠ c') :
    Disjoint (M.componentOfClass A c) (M.componentOfClass A c') := by
  refine Finset.disjoint_left.mpr ?_
  intro a hac hac'
  obtain ⟨_, hc⟩ := (M.mem_componentOfClass A c a).mp hac
  obtain ⟨_, hc'⟩ := (M.mem_componentOfClass A c' a).mp hac'
  exact hne (hc.symm.trans hc')

/-- The components of a selected atom set partition its atoms. -/
theorem def128_card_eq_sum_components (M : RawIncidence)
    (A : Finset M.Atom) :
    A.card = ∑ c : M.BondComponent A, (M.componentOfClass A c).card := by
  classical
  have hunion : A = Finset.univ.biUnion
      (fun c : M.BondComponent A => M.componentOfClass A c) := by
    ext a
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
    constructor
    · intro ha
      exact ⟨M.atomBondComponent A ⟨a, ha⟩,
        (M.mem_componentOfClass A _ a).mpr ⟨ha, rfl⟩⟩
    · rintro ⟨c, hc⟩
      exact M.componentOfClass_subset A c hc
  conv_lhs => rw [hunion]
  exact Finset.card_biUnion fun c _ c' _ hne =>
    M.def128_disjoint_componentOfClass A hne

/-- The components of a selected atom set partition its bonds. -/
theorem def128_bondNumberWithin_eq_sum_components (M : RawIncidence)
    (hbond : M.BondOrientationWellFormed) (A : Finset M.Atom) :
    M.bondNumberWithin hbond A =
      ∑ c : M.BondComponent A,
        M.bondNumberWithin hbond (M.componentOfClass A c) := by
  classical
  have hunion : M.bondsWithin hbond A = Finset.univ.biUnion
      (fun c : M.BondComponent A =>
        M.bondsWithin hbond (M.componentOfClass A c)) := by
    ext b
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
    constructor
    · intro hb
      rw [M.mem_bondsWithin] at hb
      have hadj : M.BondAdjacent (hbond.parentAtom b) (hbond.childAtom b) :=
        Or.inl ((hbond.parent_iff_exists_bondEdge _ _).mpr ⟨b, rfl, rfl⟩)
      refine ⟨M.atomBondComponent A ⟨hbond.parentAtom b, hb.1⟩, ?_⟩
      rw [M.mem_bondsWithin]
      refine ⟨(M.mem_componentOfClass A _ _).mpr ⟨hb.1, rfl⟩, ?_⟩
      refine (M.mem_componentOfClass A _ _).mpr ⟨hb.2, ?_⟩
      exact (M.bondComponentMk_eq_iff A ⟨hbond.childAtom b, hb.2⟩
        ⟨hbond.parentAtom b, hb.1⟩).mpr
        (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ hadj))
    · rintro ⟨c, hc⟩
      rw [M.mem_bondsWithin] at hc ⊢
      exact ⟨M.componentOfClass_subset A c hc.1,
        M.componentOfClass_subset A c hc.2⟩
  unfold bondNumberWithin
  conv_lhs => rw [hunion]
  refine Finset.card_biUnion fun c _ c' _ hne => ?_
  refine Finset.disjoint_left.mpr ?_
  intro b hb hb'
  rw [M.mem_bondsWithin] at hb hb'
  exact (Finset.disjoint_left.mp
    (M.def128_disjoint_componentOfClass A hne) hb.1) hb'.1

/-- Definition 3.13's `rho` is additive over the connected components: the
atoms, the bonds and the components of a selected set are all partitioned by
its components, and each component has exactly one component. -/
theorem def128_recollisionNumber_eq_sum_components (M : RawIncidence)
    (hbond : M.BondOrientationWellFormed) (A : Finset M.Atom) :
    M.recollisionNumber hbond A =
      ∑ c : M.BondComponent A,
        M.recollisionNumber hbond (M.componentOfClass A c) := by
  classical
  have hone := M.proposition129_bondComponentNumber_componentOfClass A
  have hstep : ∀ c : M.BondComponent A,
      M.recollisionNumber hbond (M.componentOfClass A c) =
        (M.bondNumberWithin hbond (M.componentOfClass A c) : ℤ)
          - ((M.componentOfClass A c).card : ℤ) + 1 := by
    intro c
    unfold recollisionNumber
    rw [hone c]
    norm_num
  rw [Finset.sum_congr rfl fun c _ => hstep c]
  have hconst : ∑ _c : M.BondComponent A, (1 : ℤ) =
      (M.bondComponentNumber A : ℤ) := by
    rw [Finset.sum_const, Finset.card_univ, M.def128_card_bondComponent A]
    simp
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, hconst,
    ← Nat.cast_sum, ← Nat.cast_sum,
    ← M.def128_card_eq_sum_components A,
    ← M.def128_bondNumberWithin_eq_sum_components hbond A]
  unfold recollisionNumber
  ring

/-- Every component of a selected atom set is the component of one of its
atoms. -/
theorem def128_exists_atom_componentOfClass (M : RawIncidence)
    (A : Finset M.Atom) (c : M.BondComponent A) :
    ∃ x ∈ A, M.componentOfClass A c = M.def128CompOf A x := by
  refine ⟨(Quotient.out c).1, (Quotient.out c).2, ?_⟩
  rw [M.def128_compOf_eq_componentOfAtomIn (Quotient.out c).2]
  unfold componentOfAtomIn
  congr 1
  exact (Quotient.out_eq c).symm

/-- The component of a selected atom is the component of its class. -/
theorem def128_compOf_eq_componentOfClass (M : RawIncidence)
    {A : Finset M.Atom} {x : M.Atom} (hx : x ∈ A) :
    M.def128CompOf A x =
      M.componentOfClass A (M.atomBondComponent A ⟨x, hx⟩) :=
  M.def128_compOf_eq_componentOfAtomIn hx

/-- A selected atom set is a forest exactly when each of the components of
its atoms is a forest. -/
theorem def128_isForestIn_iff_compOf (M : RawIncidence)
    (hbond : M.BondOrientationWellFormed) (A : Finset M.Atom) :
    M.IsForestIn hbond A ↔
      ∀ x ∈ A, M.IsForestIn hbond (M.def128CompOf A x) := by
  have hsum := M.def128_recollisionNumber_eq_sum_components hbond A
  have hnonneg : ∀ c : M.BondComponent A, c ∈ Finset.univ →
      0 ≤ M.recollisionNumber hbond (M.componentOfClass A c) :=
    fun c _ => M.recollisionNumber_nonneg hbond _
  unfold IsForestIn
  rw [hsum, Finset.sum_eq_zero_iff_of_nonneg hnonneg]
  constructor
  · intro hall x hx
    have := hall (M.atomBondComponent A ⟨x, hx⟩) (Finset.mem_univ _)
    rw [M.def128_compOf_eq_componentOfClass hx]
    exact this
  · intro hall c _
    obtain ⟨x, hx, hEq⟩ := M.def128_exists_atom_componentOfClass A c
    rw [hEq]
    exact hall x hx

/-! ## Subsets closed under the bonds of the ambient set -/

/-- A selected subset is closed in an ambient selected set when no bond of the
ambient set leaves it.  This is the property that makes the components of the
subset components of the ambient set. -/
def def128ClosedIn (M : RawIncidence) (A B : Finset M.Atom) : Prop :=
  ∀ u ∈ A, ∀ v ∈ B, M.BondAdjacent u v → v ∈ A

/-- A path of the ambient set starting in a closed subset stays in it. -/
theorem def128_mem_and_same_of_closed (M : RawIncidence)
    {A B : Finset M.Atom} (hAB : A ⊆ B) (hclosed : M.def128ClosedIn A B)
    {x : M.Atom} (hx : x ∈ A) {v : M.AtomIn B}
    (h : M.def128Reach B ⟨x, hAB hx⟩ v) :
    ∃ hv : v.1 ∈ A, M.SameBondComponentWithin A ⟨x, hx⟩ ⟨v.1, hv⟩ := by
  induction h with
  | refl => exact ⟨hx, Relation.EqvGen.refl _⟩
  | @tail w v' _ hstep ih =>
      obtain ⟨hw, hsame⟩ := ih
      have hv : v'.1 ∈ A := hclosed w.1 hw v'.1 v'.2 hstep
      exact ⟨hv, Relation.EqvGen.trans _ _ _ hsame
        (Relation.EqvGen.rel (⟨w.1, hw⟩ : M.AtomIn A) ⟨v'.1, hv⟩ hstep)⟩

/-- A closed subset has the same components as the ambient set. -/
theorem def128_compOf_eq_of_closed (M : RawIncidence) {A B : Finset M.Atom}
    (hAB : A ⊆ B) (hclosed : M.def128ClosedIn A B) {x : M.Atom} (hx : x ∈ A) :
    M.def128CompOf A x = M.def128CompOf B x := by
  ext y
  rw [M.def128_mem_compOf, M.def128_mem_compOf]
  constructor
  · rintro ⟨hy, _, hsame⟩
    exact ⟨hAB hy, hAB hx,
      M.lemma127_sameBondComponentWithin_mono hAB hsame⟩
  · rintro ⟨hy, _, hsame⟩
    have hreach : M.def128Reach B ⟨x, hAB hx⟩ ⟨y, hy⟩ :=
      M.def128_reach_symm B (M.def128_reach_of_same B hsame)
    obtain ⟨hyA, hsameA⟩ :=
      M.def128_mem_and_same_of_closed hAB hclosed hx hreach
    exact ⟨hyA, hx, Relation.EqvGen.symm _ _ hsameA⟩

/-- A subset closed under the bonds of a forest is itself a forest. -/
theorem def128_isForestIn_of_closed (M : RawIncidence)
    (hbond : M.BondOrientationWellFormed) {A B : Finset M.Atom}
    (hAB : A ⊆ B) (hclosed : M.def128ClosedIn A B)
    (hB : M.IsForestIn hbond B) : M.IsForestIn hbond A := by
  rw [M.def128_isForestIn_iff_compOf hbond]
  intro x hx
  rw [M.def128_compOf_eq_of_closed hAB hclosed hx]
  exact (M.def128_isForestIn_iff_compOf hbond B).mp hB x (hAB hx)


/-! ## Remark 3.14: the circuit rank does not grow when atoms are removed

Definition 8.1(1) replaces the four edges at the deleted O-atom by two bonds,
so in the paper's model the circuit rank of a layer is literally unchanged by
a deletion.  In the surviving-atom model used here the two replacement bonds
are absent, and what survives of that bookkeeping is the inequality proved in
this section: deleting atoms never increases Definition 3.13's `rho`.  This is
the circuit-rank monotonicity of Remark 3.14 and is what Proposition 12.9(1)
needs. -/

/-- The bonds of `A` that are incident to the atom `a`. -/
noncomputable def def128BondsAt (M : RawIncidence)
    (hbond : M.BondOrientationWellFormed) (A : Finset M.Atom) (a : M.Atom) :
    Finset M.BondEdge := by
  classical
  exact (M.bondsWithin hbond A).filter fun bd =>
    hbond.parentAtom bd = a ∨ hbond.childAtom bd = a

/-- Membership in the set of bonds at an atom. -/
theorem def128_mem_bondsAt (M : RawIncidence)
    (hbond : M.BondOrientationWellFormed) (A : Finset M.Atom) (a : M.Atom)
    (bd : M.BondEdge) :
    bd ∈ M.def128BondsAt hbond A a ↔
      (hbond.parentAtom bd ∈ A ∧ hbond.childAtom bd ∈ A) ∧
        (hbond.parentAtom bd = a ∨ hbond.childAtom bd = a) := by
  classical
  simp [def128BondsAt, M.mem_bondsWithin]

/-- The endpoint of a bond at `a` that is not `a`. -/
noncomputable def def128OtherEnd (M : RawIncidence)
    (hbond : M.BondOrientationWellFormed) (a : M.Atom) (bd : M.BondEdge) :
    M.Atom := by
  classical
  exact if hbond.parentAtom bd = a then hbond.childAtom bd
    else hbond.parentAtom bd

/-- Removing an atom removes exactly the bonds incident to it. -/
theorem def128_bondsWithin_erase (M : RawIncidence)
    (hbond : M.BondOrientationWellFormed) (A : Finset M.Atom) (a : M.Atom) :
    M.bondsWithin hbond (A.erase a) =
      (M.bondsWithin hbond A).filter fun bd =>
        ¬ (hbond.parentAtom bd = a ∨ hbond.childAtom bd = a) := by
  classical
  ext bd
  simp only [M.mem_bondsWithin, Finset.mem_filter, Finset.mem_erase]
  constructor
  · rintro ⟨⟨hp, hpA⟩, hc, hcA⟩
    exact ⟨⟨hpA, hcA⟩, by tauto⟩
  · rintro ⟨⟨hpA, hcA⟩, hnot⟩
    refine ⟨⟨?_, hpA⟩, ?_, hcA⟩ <;> tauto

/-- Definition 3.13's `#bond` drops by the number of bonds at the removed
atom. -/
theorem def128_bondNumberWithin_erase (M : RawIncidence)
    (hbond : M.BondOrientationWellFormed) (A : Finset M.Atom) (a : M.Atom) :
    M.bondNumberWithin hbond (A.erase a) +
        (M.def128BondsAt hbond A a).card =
      M.bondNumberWithin hbond A := by
  classical
  unfold bondNumberWithin
  rw [M.def128_bondsWithin_erase hbond A a]
  have := Finset.card_filter_add_card_filter_not
    (s := M.bondsWithin hbond A)
    (p := fun bd => hbond.parentAtom bd = a ∨ hbond.childAtom bd = a)
  unfold def128BondsAt
  omega

/-- An atom bond-adjacent to `a` is the far endpoint of a bond at `a`. -/
theorem def128_exists_bondAt_of_bondAdjacent (M : RawIncidence)
    (hbond : M.BondOrientationWellFormed) {A : Finset M.Atom} {a x : M.Atom}
    (ha : a ∈ A) (hx : x ∈ A) (hadj : M.BondAdjacent x a) (hne : x ≠ a) :
    ∃ bd ∈ M.def128BondsAt hbond A a, M.def128OtherEnd hbond a bd = x := by
  classical
  rcases hadj with hpar | hpar
  · obtain ⟨bd, hp, hc⟩ := (hbond.parent_iff_exists_bondEdge x a).mp hpar
    refine ⟨bd, (M.def128_mem_bondsAt hbond A a bd).mpr
      ⟨⟨hp ▸ hx, hc ▸ ha⟩, Or.inr hc.symm⟩, ?_⟩
    unfold def128OtherEnd
    rw [if_neg (by rw [← hp]; exact hne)]
    exact hp.symm
  · obtain ⟨bd, hp, hc⟩ := (hbond.parent_iff_exists_bondEdge a x).mp hpar
    refine ⟨bd, (M.def128_mem_bondsAt hbond A a bd).mpr
      ⟨⟨hp ▸ ha, hc ▸ hx⟩, Or.inl hp.symm⟩, ?_⟩
    unfold def128OtherEnd
    rw [if_pos hp.symm]
    exact hc.symm

/-- A path of `A` ending at `a` and starting elsewhere reaches `a` through a
bond at `a`, and the far endpoint of that bond is connected to the start of the
path inside `A.erase a`.  This is the "first arrival at `a`" step of the
circuit-rank monotonicity. -/
theorem def128_exists_bondAt_of_reach (M : RawIncidence)
    (hbond : M.BondOrientationWellFormed) {A : Finset M.Atom} {a : M.Atom}
    (ha : a ∈ A) {u : M.AtomIn A} (h : M.def128Reach A u ⟨a, ha⟩) :
    u.1 ≠ a →
      ∃ bd ∈ M.def128BondsAt hbond A a,
        M.def128CompOf (A.erase a) (M.def128OtherEnd hbond a bd) =
          M.def128CompOf (A.erase a) u.1 := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact fun hcon => absurd rfl hcon
  | @head u' w hstep _ ih =>
      intro hu
      by_cases hw : w.1 = a
      · obtain ⟨bd, hbd, hEq⟩ := M.def128_exists_bondAt_of_bondAdjacent hbond
          ha u'.2 (hw ▸ hstep) hu
        exact ⟨bd, hbd, by rw [hEq]⟩
      · obtain ⟨bd, hbd, hEq⟩ := ih hw
        refine ⟨bd, hbd, ?_⟩
        rw [hEq]
        exact (M.def128_compOf_eq_of_bondAdjacent
          (Finset.mem_erase.mpr ⟨hu, u'.2⟩)
          (Finset.mem_erase.mpr ⟨hw, w.2⟩) hstep).symm

/-- A path of `A` between two atoms other than `a` either stays away from `a`,
in which case its endpoints are already connected in `A.erase a`, or it passes
through `a`, in which case a bond at `a` reaches its start inside
`A.erase a`. -/
theorem def128_compOf_erase_eq_or_bondAt (M : RawIncidence)
    (hbond : M.BondOrientationWellFormed) {A : Finset M.Atom} {a : M.Atom}
    (ha : a ∈ A) {u v : M.AtomIn A} (h : M.def128Reach A u v) :
    u.1 ≠ a →
      M.def128CompOf (A.erase a) u.1 = M.def128CompOf (A.erase a) v.1 ∨
        ∃ bd ∈ M.def128BondsAt hbond A a,
          M.def128CompOf (A.erase a) (M.def128OtherEnd hbond a bd) =
            M.def128CompOf (A.erase a) u.1 := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact fun _ => Or.inl rfl
  | @head u' w hstep _ ih =>
      intro hu
      by_cases hw : w.1 = a
      · obtain ⟨bd, hbd, hEq⟩ := M.def128_exists_bondAt_of_bondAdjacent hbond
          ha u'.2 (hw ▸ hstep) hu
        exact Or.inr ⟨bd, hbd, by rw [hEq]⟩
      · have hadj := M.def128_compOf_eq_of_bondAdjacent
          (S := A.erase a) (Finset.mem_erase.mpr ⟨hu, u'.2⟩)
          (Finset.mem_erase.mpr ⟨hw, w.2⟩) hstep
        rcases ih hw with hcase | ⟨bd, hbd, hEq⟩
        · exact Or.inl (hadj.trans hcase)
        · exact Or.inr ⟨bd, hbd, hEq.trans hadj.symm⟩


/-- A component of `A.erase a` touches the removed atom when some bond of `A`
at `a` has its far endpoint in that component. -/
noncomputable def def128MeetsDeleted (M : RawIncidence)
    (hbond : M.BondOrientationWellFormed) (A : Finset M.Atom) (a : M.Atom)
    (c : M.BondComponent (A.erase a)) : Prop :=
  ∃ bd ∈ M.def128BondsAt hbond A a,
    M.def128CompOf (A.erase a) (M.def128OtherEnd hbond a bd) =
      M.def128CompOf (A.erase a) (Quotient.out c).1

/-- The injection behind the component count of a one-atom deletion: a
component of `A.erase a` is labelled by the component of `A` that contains it
when it does not touch `a`, and by a bond of `A` at `a` reaching it when it
does. -/
noncomputable def def128EraseCode (M : RawIncidence)
    (hbond : M.BondOrientationWellFormed) (A : Finset M.Atom) (a : M.Atom)
    (c : M.BondComponent (A.erase a)) : M.BondComponent A ⊕ M.BondEdge := by
  classical
  exact if h : M.def128MeetsDeleted hbond A a c then
      Sum.inr (Classical.choose h)
    else Sum.inl (M.atomBondComponent A
      ⟨(Quotient.out c).1, Finset.mem_of_mem_erase (Quotient.out c).2⟩)

/-- The component of `A.erase a` determined by a class is the component of its
chosen representative. -/
theorem def128_compOf_out (M : RawIncidence) (S : Finset M.Atom)
    (c : M.BondComponent S) {x : M.Atom} (hx : x ∈ S)
    (hEq : M.def128CompOf S x = M.def128CompOf S (Quotient.out c).1) :
    M.atomBondComponent S ⟨x, hx⟩ = c := by
  have hsame := M.def128_same_of_compOf_eq hx (Quotient.out c).2 hEq
  have : M.atomBondComponent S ⟨x, hx⟩ =
      M.atomBondComponent S (Quotient.out c) :=
    (M.bondComponentMk_eq_iff S ⟨x, hx⟩ (Quotient.out c)).mpr hsame
  rw [this]
  exact Quotient.out_eq c

/-- Two classes of `A.erase a` whose representatives have the same component
are equal. -/
theorem def128_bondComponent_eq_of_compOf_eq (M : RawIncidence)
    (S : Finset M.Atom) {c c' : M.BondComponent S}
    (hEq : M.def128CompOf S (Quotient.out c).1 =
      M.def128CompOf S (Quotient.out c').1) : c = c' := by
  have := M.def128_compOf_out S c' (Quotient.out c).2 hEq
  rw [← this]
  exact (Quotient.out_eq c).symm

/-- The label of a component of `A.erase a` is either a component of `A` other
than the one containing `a`, or a bond of `A` at `a`. -/
theorem def128_eraseCode_mem (M : RawIncidence)
    (hbond : M.BondOrientationWellFormed) {A : Finset M.Atom} {a : M.Atom}
    (ha : a ∈ A) (c : M.BondComponent (A.erase a)) :
    M.def128EraseCode hbond A a c ∈
      (Finset.univ.erase (M.atomBondComponent A ⟨a, ha⟩)).disjSum
        (M.def128BondsAt hbond A a) := by
  classical
  unfold def128EraseCode
  by_cases h : M.def128MeetsDeleted hbond A a c
  · rw [dif_pos h]
    exact Finset.mem_disjSum.mpr (Or.inr ⟨_, (Classical.choose_spec h).1, rfl⟩)
  · rw [dif_neg h]
    refine Finset.mem_disjSum.mpr (Or.inl ⟨_, ?_, rfl⟩)
    refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
    intro hcon
    have hout : (Quotient.out c).1 ≠ a :=
      Finset.ne_of_mem_erase (Quotient.out c).2
    have hsame : M.SameBondComponentWithin A
        ⟨(Quotient.out c).1,
          Finset.mem_of_mem_erase (Quotient.out c).2⟩ ⟨a, ha⟩ :=
      (M.bondComponentMk_eq_iff A _ ⟨a, ha⟩).mp hcon
    exact h (M.def128_exists_bondAt_of_reach hbond ha
      (M.def128_reach_of_same A hsame) hout)

/-- The label of a component of `A.erase a` determines it. -/
theorem def128_eraseCode_injOn (M : RawIncidence)
    (hbond : M.BondOrientationWellFormed) {A : Finset M.Atom} {a : M.Atom}
    (ha : a ∈ A) {c c' : M.BondComponent (A.erase a)}
    (hEq : M.def128EraseCode hbond A a c = M.def128EraseCode hbond A a c') :
    c = c' := by
  classical
  unfold def128EraseCode at hEq
  by_cases h : M.def128MeetsDeleted hbond A a c <;>
    by_cases h' : M.def128MeetsDeleted hbond A a c'
  · rw [dif_pos h, dif_pos h'] at hEq
    have hbd : Classical.choose h = Classical.choose h' := by
      exact Sum.inr_injective hEq
    have h1 := (Classical.choose_spec h).2
    have h2 := (Classical.choose_spec h').2
    rw [hbd] at h1
    exact M.def128_bondComponent_eq_of_compOf_eq (A.erase a) (h1.symm.trans h2)
  · rw [dif_pos h, dif_neg h'] at hEq
    exact absurd hEq (by simp)
  · rw [dif_neg h, dif_pos h'] at hEq
    exact absurd hEq (by simp)
  · rw [dif_neg h, dif_neg h'] at hEq
    have hclass : M.atomBondComponent A
        ⟨(Quotient.out c).1,
          Finset.mem_of_mem_erase (Quotient.out c).2⟩ =
        M.atomBondComponent A
          ⟨(Quotient.out c').1,
            Finset.mem_of_mem_erase (Quotient.out c').2⟩ :=
      Sum.inl_injective hEq
    have hsame := (M.bondComponentMk_eq_iff A _ _).mp hclass
    have hout : (Quotient.out c).1 ≠ a :=
      Finset.ne_of_mem_erase (Quotient.out c).2
    rcases M.def128_compOf_erase_eq_or_bondAt hbond ha
      (M.def128_reach_of_same A hsame) hout with hcase | hcase
    · exact M.def128_bondComponent_eq_of_compOf_eq (A.erase a) hcase
    · exact absurd hcase h

/-- Removing one atom increases Definition 3.13's `#comp` by less than the
number of bonds at that atom. -/
theorem def128_bondComponentNumber_erase_le (M : RawIncidence)
    (hbond : M.BondOrientationWellFormed) {A : Finset M.Atom} {a : M.Atom}
    (ha : a ∈ A) :
    M.bondComponentNumber (A.erase a) + 1 ≤
      M.bondComponentNumber A + (M.def128BondsAt hbond A a).card := by
  classical
  have hcard : (Finset.univ : Finset (M.BondComponent (A.erase a))).card ≤
      ((Finset.univ.erase (M.atomBondComponent A ⟨a, ha⟩)).disjSum
        (M.def128BondsAt hbond A a)).card :=
    Finset.card_le_card_of_injOn (M.def128EraseCode hbond A a)
      (fun c _ => M.def128_eraseCode_mem hbond ha c)
      (fun c _ c' _ hEq => M.def128_eraseCode_injOn hbond ha hEq)
  rw [Finset.card_disjSum, Finset.card_erase_of_mem (Finset.mem_univ _),
    Finset.card_univ, Finset.card_univ, M.def128_card_bondComponent A,
    M.def128_card_bondComponent (A.erase a)] at hcard
  have hpos : 0 < M.bondComponentNumber A := by
    rw [← M.def128_card_bondComponent A]
    exact Fintype.card_pos_iff.mpr ⟨M.atomBondComponent A ⟨a, ha⟩⟩
  omega

/-- **Remark 3.14**, printed page 29: removing one atom does not increase
Definition 3.13's recollision number. -/
theorem def128_recollisionNumber_erase_le (M : RawIncidence)
    (hbond : M.BondOrientationWellFormed) (A : Finset M.Atom) (a : M.Atom) :
    M.recollisionNumber hbond (A.erase a) ≤ M.recollisionNumber hbond A := by
  classical
  by_cases ha : a ∈ A
  · have hcomp := M.def128_bondComponentNumber_erase_le hbond ha
    have hbondsCount := M.def128_bondNumberWithin_erase hbond A a
    have hcards : A.card = (A.erase a).card + 1 := by
      rw [Finset.card_erase_of_mem ha]
      have : 0 < A.card := Finset.card_pos.mpr ⟨a, ha⟩
      omega
    unfold recollisionNumber
    omega
  · rw [Finset.erase_eq_of_notMem ha]

/-- **Remark 3.14**, printed page 29: Definition 3.13's recollision number is
monotone in the selected atom set. -/
theorem def128_recollisionNumber_subset_le (M : RawIncidence)
    (hbond : M.BondOrientationWellFormed) {A B : Finset M.Atom} (hAB : A ⊆ B) :
    M.recollisionNumber hbond A ≤ M.recollisionNumber hbond B := by
  classical
  generalize hn : (B \ A).card = n
  induction n using Nat.strong_induction_on generalizing B with
  | _ n ih =>
    by_cases hempty : B \ A = ∅
    · have : B = A := by
        refine Finset.Subset.antisymm ?_ hAB
        intro x hx
        by_contra hcon
        exact absurd (Finset.mem_sdiff.mpr ⟨hx, hcon⟩)
          (by rw [hempty]; exact Finset.notMem_empty x)
      rw [this]
    · obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hempty
      rw [Finset.mem_sdiff] at hx
      have hsub : A ⊆ B.erase x := fun y hy =>
        Finset.mem_erase.mpr ⟨fun hcon => hx.2 (hcon ▸ hy), hAB hy⟩
      have hlt : (B.erase x \ A).card < n := by
        have hss : B.erase x \ A ⊂ B \ A := by
          refine Finset.ssubset_iff_of_subset ?_ |>.mpr ⟨x, ?_, ?_⟩
          · intro y hy
            rw [Finset.mem_sdiff] at hy ⊢
            exact ⟨Finset.mem_of_mem_erase hy.1, hy.2⟩
          · exact Finset.mem_sdiff.mpr ⟨hx.1, hx.2⟩
          · intro hcon
            exact (Finset.mem_erase.mp (Finset.mem_sdiff.mp hcon).1).1 rfl
        rw [← hn]
        exact Finset.card_lt_card hss
      exact le_trans (ih _ hlt hsub rfl)
        (M.def128_recollisionNumber_erase_le hbond B x)


/-! ## Two printed facts that are consequences of the legality condition

An earlier version of this file carried, as extra fields of a legal deletion
step, the statement that the component of the deleted O-atom is cyclic and the
first sentence of printed fact (ii), that a component without a cycle is
untouched by the deletion.  Neither is an assumption: both are proved below
out of the legality condition "each deletion disconnects two cyclic clusters"
alone, so the assumed content of a legal step is smaller than it looks. -/

/-- A component of a selected atom set is closed under the bonds of that
set. -/
theorem clr_closedIn_compOf (M : RawIncidence) (S : Finset M.Atom)
    (x : M.Atom) : M.def128ClosedIn (M.def128CompOf S x) S := by
  intro u hu v hv hadj
  have huS : u ∈ S := M.def128_compOf_subset S x hu
  have h1 : M.def128CompOf S u = M.def128CompOf S x :=
    M.def128_compOf_eq_of_mem hu
  have h2 : M.def128CompOf S u = M.def128CompOf S v :=
    M.def128_compOf_eq_of_bondAdjacent huS hv hadj
  rw [← h1, h2]
  exact M.def128_self_mem_compOf hv

/-- Erasing an atom outside the component of `x` leaves that component
unchanged. -/
theorem clr_compOf_erase_eq (M : RawIncidence) (S : Finset M.Atom)
    {o x : M.Atom} (hx : x ∈ S) (hox : o ∉ M.def128CompOf S x) :
    M.def128CompOf (S.erase o) x = M.def128CompOf S x := by
  classical
  have hxA : x ∈ M.def128CompOf S x := M.def128_self_mem_compOf hx
  have hclosedS : M.def128ClosedIn (M.def128CompOf S x) S :=
    M.clr_closedIn_compOf S x
  have hsubS : M.def128CompOf S x ⊆ S := M.def128_compOf_subset S x
  have hsubS' : M.def128CompOf S x ⊆ S.erase o := by
    intro y hy
    exact Finset.mem_erase.mpr ⟨fun hcon => hox (hcon ▸ hy), hsubS hy⟩
  have hclosedS' : M.def128ClosedIn (M.def128CompOf S x) (S.erase o) := by
    intro u hu v hv hadj
    exact hclosedS u hu v (Finset.mem_of_mem_erase hv) hadj
  have e1 := M.def128_compOf_eq_of_closed hsubS hclosedS hxA
  have e2 := M.def128_compOf_eq_of_closed hsubS' hclosedS' hxA
  rw [← e2, e1]

/-- Components only grow when the selected atom set grows. -/
theorem clr_compOf_mono (M : RawIncidence) {A B : Finset M.Atom} (hAB : A ⊆ B)
    (x : M.Atom) : M.def128CompOf A x ⊆ M.def128CompOf B x := by
  intro y hy
  obtain ⟨hyA, hxA, hsame⟩ := (M.def128_mem_compOf A x y).mp hy
  exact (M.def128_mem_compOf B x y).mpr
    ⟨hAB hyA, hAB hxA, M.lemma127_sameBondComponentWithin_mono hAB hsame⟩

/-- **Printed fact (ii), first sentence**, printed page 138:

> "Each component of `M_l'` that does not contain a cyclic cluster remain the
> same after refining."

Once the component of the erased O-atom is known to be cyclic, a component
that carries no cycle cannot be the component of that O-atom, so the erasure
happens outside it and leaves it alone.  No further legality condition is
needed. -/
theorem clr_compOf_erase_eq_of_isCyclic (M : RawIncidence)
    (hbond : M.BondOrientationWellFormed) {S : Finset M.Atom} {o : M.Atom}
    (hsrc : M.IsCyclic hbond (M.def128CompOf S o)) :
    ∀ x ∈ S.erase o, ¬ M.IsCyclic hbond (M.def128CompOf S x) →
      M.def128CompOf (S.erase o) x = M.def128CompOf S x := by
  intro x hx hacyc
  have hxS : x ∈ S := Finset.mem_of_mem_erase hx
  refine M.clr_compOf_erase_eq S hxS ?_
  intro hcon
  exact hacyc (by rw [← M.def128_compOf_eq_of_mem hcon]; exact hsrc)

/-- The legality condition of Definition 12.8(1) already forces the component
of the erased O-atom to carry a cycle.

Every cyclic component of `S.erase o` sits inside a component of `S` whose
circuit rank is at least as large, by `def128_recollisionNumber_subset_le`, so
it sits inside a cyclic component of `S`.  Were the component of `o` a forest,
that assignment would be injective -- two cyclic components of `S.erase o`
inside one component `C` of `S` force `C` to be the component of `o`, since
otherwise erasing `o` does not touch `C` -- and the number of cyclic
components could not go up. -/
theorem clr_isCyclic_compOf_of_splits (M : RawIncidence)
    (hbond : M.BondOrientationWellFormed) {S : Finset M.Atom} {o : M.Atom}
    (hsplit : M.cyclicComponentNumber hbond S <
      M.cyclicComponentNumber hbond (S.erase o)) :
    M.IsCyclic hbond (M.def128CompOf S o) := by
  classical
  by_contra hacyc
  set S' := S.erase o with hS'
  have hS'S : S' ⊆ S := Finset.erase_subset _ _
  have key : ∀ c : M.BondComponent S',
      M.IsCyclic hbond (M.componentOfClass S' c) →
      M.IsCyclic hbond (M.def128CompOf S (Quotient.out c).1) ∧
        o ∉ M.def128CompOf S (Quotient.out c).1 := by
    intro c hc
    have hy : (Quotient.out c).1 ∈ S' := (Quotient.out c).2
    have hclass : M.atomBondComponent S' ⟨(Quotient.out c).1, hy⟩ = c :=
      M.def128_compOf_out S' c hy rfl
    have hEq : M.componentOfClass S' c =
        M.def128CompOf S' (Quotient.out c).1 := by
      rw [M.def128_compOf_eq_componentOfClass hy, hclass]
    have hsub : M.def128CompOf S' (Quotient.out c).1 ⊆
        M.def128CompOf S (Quotient.out c).1 :=
      M.clr_compOf_mono hS'S _
    have hmono := M.def128_recollisionNumber_subset_le hbond hsub
    have hcyc' : M.IsCyclic hbond (M.def128CompOf S' (Quotient.out c).1) := by
      rw [← hEq]; exact hc
    have hcycS : M.IsCyclic hbond (M.def128CompOf S (Quotient.out c).1) := by
      unfold IsCyclic IsRecollisional at hcyc' ⊢; omega
    refine ⟨hcycS, ?_⟩
    intro hcon
    exact hacyc (by rw [M.def128_compOf_eq_of_mem hcon]; exact hcycS)
  have hcard := Finset.card_le_card_of_injOn
    (s := (Finset.univ.filter fun c : M.BondComponent S' =>
      M.IsCyclic hbond (M.componentOfClass S' c)))
    (t := (Finset.univ.filter fun c : M.BondComponent S =>
      M.IsCyclic hbond (M.componentOfClass S c)))
    (fun c => M.atomBondComponent S
      ⟨(Quotient.out c).1, hS'S (Quotient.out c).2⟩)
    ?maps ?inj
  · unfold cyclicComponentNumber at hsplit
    omega
  case maps =>
    intro c hc
    rw [Finset.mem_coe, Finset.mem_filter] at hc
    rw [Finset.mem_coe, Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [← M.def128_compOf_eq_componentOfClass (hS'S (Quotient.out c).2)]
    exact (key c hc.2).1
  case inj =>
    intro c hc c' hc' hEq
    rw [Finset.mem_coe, Finset.mem_filter] at hc hc'
    have h1 := key c hc.2
    have h2 := key c' hc'.2
    have hcompEq : M.def128CompOf S (Quotient.out c).1 =
        M.def128CompOf S (Quotient.out c').1 := by
      rw [M.def128_compOf_eq_componentOfClass (hS'S (Quotient.out c).2),
        M.def128_compOf_eq_componentOfClass (hS'S (Quotient.out c').2)]
      exact congrArg (M.componentOfClass S) hEq
    have e1 := M.clr_compOf_erase_eq S (hS'S (Quotient.out c).2) h1.2
    have e2 := M.clr_compOf_erase_eq S (hS'S (Quotient.out c').2) h2.2
    refine M.def128_bondComponent_eq_of_compOf_eq S' ?_
    exact e1.trans (hcompEq.trans e2.symm)


/-! ## Definition 12.8(1): the deletion process

> "(1) Recall all the clusters (i.e. C-molecules) in `M_l'`.  We repeatedly
>      delete O-atoms in `M_l'`, as long as each deletion disconnects two
>      cyclic clusters `Qj` (i.e. these two clusters belong to different
>      components after deletion), until no more O-atoms can be deleted."

A configuration is the set of atoms of the layer that survive so far, and a
legal step erases one O-atom from it, exactly the way
`Boltzmann.Molecule.Cutting.Up` models Definition 12.1 by a legal-step relation
on the atoms not yet cut. -/

/-- One legal deletion step of Definition 12.8(1), erasing the O-atom `o` from
the surviving set `S`.

`mem`, `isOverlap` and `erase` are "we repeatedly delete O-atoms in `M_l'`",
in the surviving-atom model of the module docstring.  `splits` is "each
deletion disconnects two cyclic clusters `Qj` (i.e. these two clusters belong
to different components after deletion)", read through the reading of
"cyclic cluster" as "cyclic component" fixed in `RefinedLayers`: after the
deletion there is one more cyclic component than before.

The last field is the second sentence of printed fact (ii) of Proof part 1,
printed page 138:

> "(i) Deleting any O-atom `o` in `M_l'` always breaks a component of `M_l'`
>      into two;
> (ii) Each component of `M_l'` that does not contain a cyclic cluster remain
>      the same after refining.  Each of the other components after refining
>      contains a unique cyclic cluster."

`cyclicStays` says that a component which carried a cycle before the deletion
still carries one after it, which is what fact (i) gives, both pieces of the
split containing one of the two separated cyclic clusters.  Its printed proof
rests on Proposition 10.4(3), which this development does not have, so it is
imposed here as a requirement on a legal step; this only shrinks the set of
legal steps.  It is genuinely needed: in the surviving-atom model the two
replacement bonds of Definition 8.1(1) are absent, so erasing an O-atom drops
four bonds and can destroy a cycle outright.

The two remaining printed facts are NOT fields, because they are consequences
of the five above: that the component of the erased O-atom is cyclic is
`clr_deletionStep_sourceCyclic`, and the first sentence of (ii) is
`clr_deletionStep_acyclicFixed`. -/
structure def128DeletionStep (M : RawIncidence)
    (hbond : M.BondOrientationWellFormed) (S S' : Finset M.Atom)
    (o : M.Atom) : Prop where
  /-- The erased atom is still there. -/
  mem : o ∈ S
  /-- "We repeatedly delete O-atoms in `M_l'`". -/
  isOverlap : M.atomKind o = .O
  /-- The step erases the atom from the surviving set. -/
  erase : S' = S.erase o
  /-- "each deletion disconnects two cyclic clusters `Qj`". -/
  splits : M.cyclicComponentNumber hbond S <
    M.cyclicComponentNumber hbond S'
  /-- Printed facts (i) and (ii): both pieces of the split component still
  carry a cycle. -/
  cyclicStays : ∀ x ∈ S', M.IsCyclic hbond (M.def128CompOf S x) →
    M.IsCyclic hbond (M.def128CompOf S' x)

/-- The erased O-atom of a legal step joins two cyclic clusters, so its own
component carries a cycle.  This is a consequence of the legality condition
`splits`, not an assumption. -/
theorem clr_deletionStep_sourceCyclic (M : RawIncidence)
    {hbond : M.BondOrientationWellFormed} {S S' : Finset M.Atom} {o : M.Atom}
    (hs : M.def128DeletionStep hbond S S' o) :
    M.IsCyclic hbond (M.def128CompOf S o) := by
  refine M.clr_isCyclic_compOf_of_splits hbond ?_
  rw [← hs.erase]
  exact hs.splits

/-- Printed fact (ii), first sentence, printed page 138: a component of a
legal step that carries no cycle is untouched by the deletion.  This is a
consequence of the fields above, not an assumption. -/
theorem clr_deletionStep_acyclicFixed (M : RawIncidence)
    {hbond : M.BondOrientationWellFormed} {S S' : Finset M.Atom} {o : M.Atom}
    (hs : M.def128DeletionStep hbond S S' o) :
    ∀ x ∈ S', ¬ M.IsCyclic hbond (M.def128CompOf S x) →
      M.def128CompOf S' x = M.def128CompOf S x := by
  intro x hx hacyc
  have hsrc := M.clr_deletionStep_sourceCyclic hs
  rw [hs.erase] at hx ⊢
  exact M.clr_compOf_erase_eq_of_isCyclic hbond hsrc x hx hacyc

/-- One step of the deletion process of Definition 12.8(1), forgetting which
O-atom was erased. -/
def def128Next (M : RawIncidence) (hbond : M.BondOrientationWellFormed)
    (S S' : Finset M.Atom) : Prop :=
  ∃ o : M.Atom, M.def128DeletionStep hbond S S' o

/-- Reachability along legal deletion steps of Definition 12.8(1). -/
def def128Reaches (M : RawIncidence) (hbond : M.BondOrientationWellFormed) :
    Finset M.Atom → Finset M.Atom → Prop :=
  Relation.ReflTransGen (M.def128Next hbond)

/-- Definition 12.8(1)'s stopping condition, "until no more O-atoms can be
deleted". -/
def def128Terminal (M : RawIncidence) (hbond : M.BondOrientationWellFormed)
    (S : Finset M.Atom) : Prop :=
  ¬ ∃ S' : Finset M.Atom, M.def128Next hbond S S'

/-- The measure that every legal deletion step strictly decreases. -/
theorem def128_card_lt_of_step (M : RawIncidence)
    {hbond : M.BondOrientationWellFormed} {S S' : Finset M.Atom} {o : M.Atom}
    (h : M.def128DeletionStep hbond S S' o) : S'.card < S.card := by
  classical
  rw [h.erase, Finset.card_erase_of_mem h.mem]
  have : 0 < S.card := Finset.card_pos.mpr ⟨o, h.mem⟩
  omega

/-- **Definition 12.8(1) terminates.**  From any surviving set, a legal
execution of the deletion process reaches a configuration from which no more
O-atom can be deleted. -/
theorem def128_exists_terminal_run (M : RawIncidence)
    (hbond : M.BondOrientationWellFormed) (S : Finset M.Atom) :
    ∃ T : Finset M.Atom, M.def128Reaches hbond S T ∧
      M.def128Terminal hbond T := by
  classical
  generalize hmeasure : S.card = fuel
  induction fuel using Nat.strong_induction_on generalizing S with
  | _ fuel ih =>
    by_cases hstuck : M.def128Terminal hbond S
    · exact ⟨S, Relation.ReflTransGen.refl, hstuck⟩
    · rw [def128Terminal, not_not] at hstuck
      obtain ⟨S', o, hstep⟩ := hstuck
      have hlt : S'.card < fuel := by
        rw [← hmeasure]
        exact M.def128_card_lt_of_step hstep
      obtain ⟨T, hreach, hterm⟩ := ih S'.card hlt S' rfl
      exact ⟨T, Relation.ReflTransGen.head ⟨o, hstep⟩ hreach, hterm⟩

/-- A legal execution only removes atoms. -/
theorem def128_reaches_subset (M : RawIncidence)
    {hbond : M.BondOrientationWellFormed} {S T : Finset M.Atom}
    (h : M.def128Reaches hbond S T) : T ⊆ S := by
  induction h with
  | refl => exact Finset.Subset.refl S
  | tail _ hstep ih =>
      obtain ⟨_, hs⟩ := hstep
      rw [hs.erase]
      exact Finset.Subset.trans (Finset.erase_subset _ _) ih

/-- Only O-atoms are deleted, as Definition 12.8(1) prescribes. -/
theorem def128_deleted_isOverlap (M : RawIncidence)
    {hbond : M.BondOrientationWellFormed} {S T : Finset M.Atom}
    (h : M.def128Reaches hbond S T) :
    ∀ x ∈ S \ T, M.atomKind x = .O := by
  classical
  induction h with
  | refl => intro x hx; simp at hx
  | @tail U V _ hstep ih =>
      obtain ⟨o, hs⟩ := hstep
      intro x hx
      rw [Finset.mem_sdiff, hs.erase, Finset.mem_erase] at hx
      by_cases hxo : x = o
      · rw [hxo]; exact hs.isOverlap
      · exact ih x (Finset.mem_sdiff.mpr ⟨hx.1, fun hcon => hx.2 ⟨hxo, hcon⟩⟩)

/-- Each legal deletion step removes one atom from the set of survivors. -/
theorem def128_sdiff_card_step (M : RawIncidence)
    {hbond : M.BondOrientationWellFormed} {S U V : Finset M.Atom} {o : M.Atom}
    (hUS : U ⊆ S) (hstep : M.def128DeletionStep hbond U V o) :
    (S \ V).card = (S \ U).card + 1 := by
  classical
  have hEq : S \ V = insert o (S \ U) := by
    rw [hstep.erase]
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_insert]
    constructor
    · rintro ⟨hxS, hx⟩
      by_cases hxo : x = o
      · exact Or.inl hxo
      · exact Or.inr ⟨hxS, fun hcon => hx ⟨hxo, hcon⟩⟩
    · rintro (rfl | ⟨hxS, hxU⟩)
      · exact ⟨hUS hstep.mem, fun hcon => hcon.1 rfl⟩
      · exact ⟨hxS, fun hcon => hxU hcon.2⟩
  rw [hEq, Finset.card_insert_of_notMem]
  intro hcon
  exact (Finset.mem_sdiff.mp hcon).2 hstep.mem

/-- **Proposition 12.9(1)**, the counting invariant: every deletion adds a
cyclic component, printed page 138, verbatim:

> "each deletion increases the number of cyclic components by 1 (due to (i)
> above)". -/
theorem def128_sdiff_card_le_cyclicComponentNumber (M : RawIncidence)
    {hbond : M.BondOrientationWellFormed} {S T : Finset M.Atom}
    (h : M.def128Reaches hbond S T) :
    (S \ T).card + M.cyclicComponentNumber hbond S ≤
      M.cyclicComponentNumber hbond T := by
  classical
  induction h with
  | refl => simp
  | @tail U V hSU hstep ih =>
      obtain ⟨o, hs⟩ := hstep
      have hcount := M.def128_sdiff_card_step (M.def128_reaches_subset hSU) hs
      have hsplit := hs.splits
      omega

/-- **Proposition 12.9(1)**, printed page 137, verbatim:

> "(1) The number of O-atoms deleted in the process is at most
>      `R_l' := rho(M_l')`."

The printed proof, page 138, verbatim:

> "Note first that the number of cyclic clusters in `M_l'` does not exceed
> `R_l'` (because each cyclic cluster contributes one the to the value of
> `rho(M_l')`).  Now (1) is easy because each deletion increases the number of
> cyclic components by 1 (due to (i) above), and this number cannot exceed
> `R_l'` which is the total number of cyclic clusters (imagine we delete all
> O-atoms, then the number of cyclic components would be equal to `R_l'`), so
> the number of O-atoms deleted cannot exceed `R_l'`."

The first sentence is the counting input
`proposition129_cyclicComponentNumber_le_recollisionNumber` of
`Boltzmann.Molecule.Cutting.Section122`, the second is
`def128_sdiff_card_le_cyclicComponentNumber` above, and the parenthetical
"imagine we delete all O-atoms" is the circuit-rank monotonicity
`def128_recollisionNumber_subset_le`.  The deleted set is `L \ T`, which
consists of O-atoms by `def128_deleted_isOverlap`. -/
theorem def128_proposition129_one (M : RawIncidence)
    (hbond : M.BondOrientationWellFormed) {L T : Finset M.Atom}
    (h : M.def128Reaches hbond L T) :
    ((L \ T).card : ℤ) ≤ M.recollisionNumber hbond L := by
  classical
  have hcount := M.def128_sdiff_card_le_cyclicComponentNumber h
  have hcyc :=
    M.proposition129_cyclicComponentNumber_le_recollisionNumber hbond T
  have hmono := M.def128_recollisionNumber_subset_le hbond
    (M.def128_reaches_subset h)
  have hcast : ((L \ T).card : ℤ) ≤ (M.cyclicComponentNumber hbond T : ℤ) := by
    exact_mod_cast Nat.le_trans (Nat.le_add_right _ _) hcount
  omega


/-- Printed fact (ii) along a whole execution, printed page 138:

> "Each component of `M_l'` that does not contain a cyclic cluster remain the
> same after refining."

A component of the terminal set that carries no cycle is already a component of
the layer before any deletion.  Each step contributes the derived first
sentence of (ii), `clr_deletionStep_acyclicFixed`, which is not an assumption;
the legality field used is `cyclicStays`, the second sentence of (ii) together
with printed fact (i). -/
theorem def128_reaches_acyclic_compOf (M : RawIncidence)
    {hbond : M.BondOrientationWellFormed} {S T : Finset M.Atom}
    (h : M.def128Reaches hbond S T) :
    ∀ x ∈ T, ¬ M.IsCyclic hbond (M.def128CompOf T x) →
      M.def128CompOf T x = M.def128CompOf S x := by
  induction h with
  | refl => exact fun _ _ _ => rfl
  | @tail U V _ hstep ih =>
      obtain ⟨_, hs⟩ := hstep
      intro x hx hacyc
      have hxU : x ∈ U := by
        rw [hs.erase] at hx
        exact Finset.mem_of_mem_erase hx
      have hUacyc : ¬ M.IsCyclic hbond (M.def128CompOf U x) := fun hcon =>
        hacyc (hs.cyclicStays x hx hcon)
      rw [M.clr_deletionStep_acyclicFixed hs x hx hUacyc]
      exact ih x hxU hUacyc

/-! ## Proposition 12.9(2) -/

/-- The number that the two named predicates below compare against is
Definition 3.13's `#bond(A) - |A| + #comp(A)` for the cluster, with
`#comp(A) = 1` because a cluster is one connected component of the layer
C-skeleton.  Re-exported from `MoleculeData` so that the reading of the two
predicates can be checked where they are stated. -/
theorem clr_layerClusterRecollisionNumber_eq_card_excess (data : MoleculeData)
    (h : data.WellFormed) (layer : AtomLayer data.layers.bounds)
    (cluster : data.LayerCluster h layer) :
    data.layerClusterRecollisionNumber h layer cluster =
      ((data.layerClusterBonds h layer cluster).card : ℤ) -
        ((data.layerClusterCAtoms h layer cluster).card : ℤ) + 1 :=
  data.layerClusterRecollisionNumber_eq_card_excess h layer cluster

/-- Every edge counted by that number is a maximal ov-segment of `M` whose two
retained C-endpoint slots are both present, that is, a bond of the C-molecule
of Definition 3.11 and not a bond of `M` between two C-atoms.  A segment that
runs through O-atoms of the layer is therefore counted once, as the merged
bond of Definition 8.1(1); Definition 3.13 evaluated on the raw C-atoms of the
cluster inside `M` would drop it. -/
theorem clr_layerClusterBond_edgeForm (data : MoleculeData)
    (h : data.WellFormed) (layer : AtomLayer data.layers.bounds)
    (cluster : data.LayerCluster h layer)
    (bond : data.LayerClusterBond h layer cluster) :
    data.incidence.cSkeletonEdgeForm h.linePathWellFormed bond.1.1.1 =
      .bond :=
  bond.1.1.2

/-- Proposition 10.4(4)'s "a cluster `Q` or component is cyclic (or
recollisional) if `rho(Q) > 0`" is decided in the C-skeleton of the layer: the
cluster rank is zero exactly when that multigraph is a forest.  A cluster
whose only cycle runs through O-atoms of the layer is therefore cyclic in this
sense, while Definition 3.13 evaluated on its raw C-atoms inside `M` would not
see that cycle.  Re-exported from `MoleculeData`. -/
theorem clr_layerClusterRecollisionNumber_eq_zero_iff (data : MoleculeData)
    (h : data.WellFormed) (layer : AtomLayer data.layers.bounds)
    (cluster : data.LayerCluster h layer) :
    data.layerClusterRecollisionNumber h layer cluster = 0 ↔
      data.LayerClusterBondGraphIsForest h layer cluster :=
  data.layerClusterRecollisionNumber_eq_zero_iff_isForest h layer cluster

/-- **Proposition 10.4(4)**, printed page 96, verbatim:

> "(4) For any cluster `Q` in each layer `M_l'`, we have that `rho(Q) <= Gamma`
> (Definition 3.13).  Recall that a cluster `Q` or component is cyclic (or
> recollisional) if `rho(Q) > 0`, i.e. if it contains a cycle."

Proposition 10.4 is not proved anywhere in this development, so its clause (4)
is this named predicate, taken as an explicit hypothesis by
`def128_proposition129_two` below.

`Q` ranges over `MoleculeData.LayerCluster`, which is Definition 3.11's
cluster formed inside the single layer `M_l'`: a connected component of the
C-skeleton of that layer, whose vertices are the C-atoms of the layer and
whose edge identities are the maximal ov-segments of the layer with two
retained C-endpoints.  `rho(Q)` is
`MoleculeData.layerClusterRecollisionNumber`, the circuit rank
`#bond - #C-atom + 1` of that connected multigraph, so a bond of `Q` running
through an O-atom of the layer is counted, as the merged bond of Definition
8.1(1).  See the module docstring for why Definition 3.13 evaluated on the raw
C-atoms of `Q` inside `M` is a different and wrong number.

The declaration is placed in the `RawIncidence` namespace, where its name is
registered, although its subject is a `MoleculeData`. -/
def def128Proposition104Four (data : MoleculeData) (h : data.WellFormed)
    (gamma : ℕ) (layer : AtomLayer data.layers.bounds) : Prop :=
  ∀ cluster : data.LayerCluster h layer,
    data.layerClusterRecollisionNumber h layer cluster ≤ (gamma : ℤ)

/-- The printed rho-accounting step of **Proposition 12.9(2)**, printed page
138, verbatim:

> "Moreover, (2) follows from the fact that each component contains only one
> cyclic cluster (the other clusters are trees and do not add to the `rho`
> value, and joining the clusters by O-atoms also does not increase the `rho`
> value)."

This says that after the deletions the circuit rank of a cyclic component `Q`
of the layer is already accounted for by the one cyclic cluster inside it.
The auxiliary cluster graph of Definition 3.11, with which the printed
argument counts, is not available here, so the sentence is this named
predicate, taken as an explicit hypothesis by `def128_proposition129_two`
below.

The left-hand side is Definition 3.13 for the component in the surviving-atom
model, and the right-hand side is the cluster circuit rank of Proposition
10.4(4) above.  The printed sentence names the unique cyclic cluster of the
component; this predicate only asks for some cluster of the layer, which is
the weaker demand, so it is implied by the printed sentence.

An illustration of what the choice of the right-hand side decides, not a
statement proved here: in the canonical Definition 12.8 picture of a cyclic
cluster whose cycle runs through one O-atom, `n1 - n2 - n3 - o - n1`, the
component `{n1, n2, n3, o}` has `4 - 4 + 1 = 1` and the cluster `{n1, n2, n3}`
has, in the C-skeleton where the segment `n3 - o - n1` is one bond,
`3 - 3 + 1 = 1`, so the predicate reads `1 <= 1`.  Evaluating Definition 3.13
on the raw C-atoms `n1, n2, n3` inside `M` instead gives `2 - 3 + 1 = 0`, and
the predicate would read `1 <= 0`.  Proposition 10.4(3) says a cycle of a
single layer is formed by ov-segments joining C-atoms of one cluster, so a
cycle through an O-atom is the ordinary case and not a corner case.

The declaration is placed in the `RawIncidence` namespace, where its name is
registered, although its subject is a `MoleculeData`. -/
def def128ComponentRankFromCluster (data : MoleculeData)
    (h : data.WellFormed) (layer : AtomLayer data.layers.bounds)
    (T : Finset data.incidence.Atom) : Prop :=
  ∀ x ∈ T, data.incidence.IsCyclic h.bondOrientation
      (data.incidence.def128CompOf T x) →
    ∃ cluster : data.LayerCluster h layer,
      data.incidence.recollisionNumber h.bondOrientation
          (data.incidence.def128CompOf T x) ≤
        data.layerClusterRecollisionNumber h layer cluster

/-- **Proposition 12.9(2)**, printed page 137, verbatim:

> "(2) After deleting the O-atoms, each component `Q` of `M_l'` that contains a
> cyclic cluster satisfies `rho(Q) <= Gamma`, in particular Lemma 12.7 is
> applicable in Definition 12.8."

The two inputs are the named predicates above: Proposition 10.4(4) itself, and
the printed sentence that passes from a component to the cyclic cluster inside
it.  Both speak about the same clusters of the same layer and about the same
cluster circuit rank, so the printed derivation is the transitivity of `<=`
and nothing else is proved here.  "Component containing a cyclic cluster" is
read as "cyclic component" as everywhere in this development.

The terminal set `T` is unconstrained: the statement holds for whatever set of
surviving atoms the two hypotheses are supplied for. -/
theorem def128_proposition129_two (data : MoleculeData) (h : data.WellFormed)
    (gamma : ℕ) (layer : AtomLayer data.layers.bounds)
    {T : Finset data.incidence.Atom}
    (h104 : def128Proposition104Four data h gamma layer)
    (hcluster : def128ComponentRankFromCluster data h layer T) :
    ∀ x ∈ T, data.incidence.IsCyclic h.bondOrientation
        (data.incidence.def128CompOf T x) →
      data.incidence.recollisionNumber h.bondOrientation
        (data.incidence.def128CompOf T x) ≤ (gamma : ℤ) := by
  intro x hx hcyc
  obtain ⟨cluster, hle⟩ := hcluster x hx hcyc
  exact hle.trans (h104 cluster)

/-- **Proposition 12.9(2)**, printed page 137: "in particular Lemma 12.7 is
applicable in Definition 12.8".

Every component of the terminal set of the deletion process, cyclic or not,
splits into at most `gamma + 1` thin layers by Lemma 12.7 in the form
`RawIncidence.cyc127_lemma127`: a cyclic component because Proposition
12.9(2) bounds its circuit rank by `gamma`, and an acyclic one because its
circuit rank is zero.

Nothing beyond the two structural certificates is used.
`RawIncidence.cyc127_lemma127` of `Boltzmann.Molecule.Cutting.Lemma127Cycle`
proves Lemma 12.7 out of `M.ParentAcyclic`, the acyclicity of Definition
3.1(5b) that every molecule of Definition 3.1 carries as a field, plus the
bond orientation certificate, and assumes no cycle extraction at all. -/
theorem def128_lemma127_applicable (M : RawIncidence)
    (hbond : M.BondOrientationWellFormed)
    (hacyclic : M.ParentAcyclic) (gamma : ℕ)
    {T : Finset M.Atom}
    (hrank : ∀ x ∈ T, M.IsCyclic hbond (M.def128CompOf T x) →
      M.recollisionNumber hbond (M.def128CompOf T x) ≤ (gamma : ℤ))
    (c : M.BondComponent T) :
    Nonempty (M.TreeSplitting hbond (M.componentOfClass T c) gamma) := by
  obtain ⟨x, hx, hEq⟩ := M.def128_exists_atom_componentOfClass T c
  refine M.cyc127_lemma127 hacyclic hbond gamma
    (M.lemma127_isConnectedIn_componentOfClass T c) ?_
  by_cases hcyc : M.IsCyclic hbond (M.def128CompOf T x)
  · rw [hEq]
    exact hrank x hx hcyc
  · have hzero : M.recollisionNumber hbond (M.def128CompOf T x) = 0 := by
      have hnn := M.recollisionNumber_nonneg hbond (M.def128CompOf T x)
      unfold IsCyclic IsRecollisional at hcyc
      omega
    rw [hEq, hzero]
    exact Int.natCast_nonneg gamma


/-! ## Definition 12.8(1)-(2): the thin layer assignment

> "For each connected component of `M_l'` that does not contain a cyclic
> cluster, we assign thin layer `(l', 0)` to all its atoms [...]
> (2) Apply Lemma 12.7 to each component `Q` of `M_l'` that contains a cyclic
> cluster [...] to divide it into `Qk`, where `1 <= k <= Gamma + 1`.  Then, for
> each atom in `M_l'`, assign it thin layer `(l', k)` if it belongs to `Qk` for
> some component `Q`."

Here `T` is the terminal set of the deletion process and `hrank` is the
conclusion of Proposition 12.9(2). -/

/-- The splitting of one component of the terminal set supplied by the proved
Lemma 12.7 `RawIncidence.cyc127_lemma127`.  This is the `Qk` of Definition
12.8(2). -/
noncomputable def def128Splitting (M : RawIncidence)
    (hbond : M.BondOrientationWellFormed)
    (hacyclic : M.ParentAcyclic) (gamma : ℕ)
    {T : Finset M.Atom}
    (hrank : ∀ x ∈ T, M.IsCyclic hbond (M.def128CompOf T x) →
      M.recollisionNumber hbond (M.def128CompOf T x) ≤ (gamma : ℤ))
    (c : M.BondComponent T) :
    M.TreeSplitting hbond (M.componentOfClass T c) gamma :=
  Classical.choice (M.def128_lemma127_applicable hbond hacyclic gamma hrank c)

/-- Definition 12.8(1)-(2): the refined layer number `k` of an atom.  An atom
of a component that carries no cycle, and every atom outside the layer, gets
the special value `0` of Definition 12.8(1); an atom of a component that
carries a cycle gets the index that Lemma 12.7 assigns to it. -/
noncomputable def def128ThinIndex (M : RawIncidence)
    (hbond : M.BondOrientationWellFormed)
    (hacyclic : M.ParentAcyclic) (gamma : ℕ)
    {T : Finset M.Atom}
    (hrank : ∀ x ∈ T, M.IsCyclic hbond (M.def128CompOf T x) →
      M.recollisionNumber hbond (M.def128CompOf T x) ≤ (gamma : ℤ))
    (a : M.Atom) : ℕ := by
  classical
  exact if ha : a ∈ T then
      if M.IsCyclic hbond (M.def128CompOf T a) then
        (M.def128Splitting hbond hacyclic gamma hrank
          (M.atomBondComponent T ⟨a, ha⟩)).index a
      else 0
    else 0

section ThinIndex

variable {M : RawIncidence} {hbond : M.BondOrientationWellFormed}
variable {hacyclic : M.ParentAcyclic} {gamma : ℕ}
variable {T : Finset M.Atom}
variable {hrank : ∀ x ∈ T, M.IsCyclic hbond (M.def128CompOf T x) →
  M.recollisionNumber hbond (M.def128CompOf T x) ≤ (gamma : ℤ)}

/-- Atoms outside the layer keep the special index `0`. -/
theorem def128_thinIndex_of_notMem {a : M.Atom} (ha : a ∉ T) :
    M.def128ThinIndex hbond hacyclic gamma hrank a = 0 := by
  classical
  unfold def128ThinIndex
  rw [dif_neg ha]

/-- Definition 12.8(1): the atoms of a component without a cycle get the
special index `0`. -/
theorem def128_thinIndex_of_not_cyclic {a : M.Atom} (ha : a ∈ T)
    (hcyc : ¬ M.IsCyclic hbond (M.def128CompOf T a)) :
    M.def128ThinIndex hbond hacyclic gamma hrank a = 0 := by
  classical
  unfold def128ThinIndex
  rw [dif_pos ha, if_neg hcyc]

/-- Definition 12.8(2): the atoms of a component with a cycle get the index
that Lemma 12.7 assigns. -/
theorem def128_thinIndex_of_cyclic {a : M.Atom} (ha : a ∈ T)
    (hcyc : M.IsCyclic hbond (M.def128CompOf T a)) :
    M.def128ThinIndex hbond hacyclic gamma hrank a =
      (M.def128Splitting hbond hacyclic gamma hrank
        (M.atomBondComponent T ⟨a, ha⟩)).index a := by
  classical
  unfold def128ThinIndex
  rw [dif_pos ha, if_pos hcyc]

/-- Connected atoms of a component with a cycle are indexed by one and the
same splitting. -/
theorem def128_thinIndex_eq_splitting {x y : M.Atom} (hx : x ∈ T)
    (hcyc : M.IsCyclic hbond (M.def128CompOf T x))
    (hy : y ∈ M.def128CompOf T x) :
    M.def128ThinIndex hbond hacyclic gamma hrank y =
      (M.def128Splitting hbond hacyclic gamma hrank
        (M.atomBondComponent T ⟨x, hx⟩)).index y := by
  have hyT : y ∈ T := M.def128_compOf_subset T x hy
  have hEq : M.def128CompOf T y = M.def128CompOf T x :=
    M.def128_compOf_eq_of_mem hy
  have hcycY : M.IsCyclic hbond (M.def128CompOf T y) := by
    rw [hEq]; exact hcyc
  rw [show M.atomBondComponent T ⟨x, hx⟩ = M.atomBondComponent T ⟨y, hyT⟩ from
    (M.bondComponentMk_eq_iff T ⟨x, hx⟩ ⟨y, hyT⟩).mpr
      (M.def128_same_of_compOf_eq hx hyT hEq.symm)]
  exact M.def128_thinIndex_of_cyclic hyT hcycY

/-- Definition 12.8(2): an atom of a component with a cycle has index at
least `1`. -/
theorem def128_one_le_thinIndex {a : M.Atom} (ha : a ∈ T)
    (hcyc : M.IsCyclic hbond (M.def128CompOf T a)) :
    1 ≤ M.def128ThinIndex hbond hacyclic gamma hrank a := by
  rw [M.def128_thinIndex_of_cyclic (hacyclic := hacyclic) (gamma := gamma)
    (hrank := hrank) ha hcyc]
  refine (M.def128Splitting hbond hacyclic gamma hrank
    (M.atomBondComponent T ⟨a, ha⟩)).index_pos a ?_
  rw [← M.def128_compOf_eq_componentOfClass ha]
  exact M.def128_self_mem_compOf ha

/-- Definition 12.8: "the atoms in `M~_l'` are divided into at most
`Gamma + 2` disjoint subsets", so every index is at most `gamma + 1`. -/
theorem def128_thinIndex_le (a : M.Atom) :
    M.def128ThinIndex hbond hacyclic gamma hrank a ≤ gamma + 1 := by
  classical
  by_cases ha : a ∈ T
  · by_cases hcyc : M.IsCyclic hbond (M.def128CompOf T a)
    · rw [M.def128_thinIndex_of_cyclic (hacyclic := hacyclic) (gamma := gamma)
        (hrank := hrank) ha hcyc]
      refine (M.def128Splitting hbond hacyclic gamma hrank
        (M.atomBondComponent T ⟨a, ha⟩)).index_le a ?_
      rw [← M.def128_compOf_eq_componentOfClass ha]
      exact M.def128_self_mem_compOf ha
    · rw [M.def128_thinIndex_of_not_cyclic (hacyclic := hacyclic)
        (gamma := gamma) (hrank := hrank) ha hcyc]
      omega
  · rw [M.def128_thinIndex_of_notMem (hacyclic := hacyclic) (gamma := gamma)
      (hrank := hrank) ha]
    omega

/-- A positive index detects a selected atom of a component with a cycle. -/
theorem def128_cyclic_of_one_le_thinIndex {a : M.Atom}
    (h : 1 ≤ M.def128ThinIndex hbond hacyclic gamma hrank a) :
    a ∈ T ∧ M.IsCyclic hbond (M.def128CompOf T a) := by
  classical
  by_cases ha : a ∈ T
  · refine ⟨ha, ?_⟩
    by_contra hcyc
    rw [M.def128_thinIndex_of_not_cyclic (hacyclic := hacyclic) (gamma := gamma)
      (hrank := hrank) ha hcyc] at h
    omega
  · rw [M.def128_thinIndex_of_notMem (hacyclic := hacyclic) (gamma := gamma)
      (hrank := hrank) ha] at h
    omega

end ThinIndex

/-- Definition 12.8's set of atoms of the refined layer `(l', k)`, before it is
placed inside a `LayerData.Refinement`. -/
noncomputable def def128ThinSet (M : RawIncidence)
    (hbond : M.BondOrientationWellFormed)
    (hacyclic : M.ParentAcyclic) (gamma : ℕ)
    {T : Finset M.Atom}
    (hrank : ∀ x ∈ T, M.IsCyclic hbond (M.def128CompOf T x) →
      M.recollisionNumber hbond (M.def128CompOf T x) ≤ (gamma : ℤ))
    (k : ℕ) : Finset M.Atom := by
  classical
  exact T.filter fun a => M.def128ThinIndex hbond hacyclic gamma hrank a = k

section ThinSet

variable {M : RawIncidence} {hbond : M.BondOrientationWellFormed}
variable {hacyclic : M.ParentAcyclic} {gamma : ℕ}
variable {T : Finset M.Atom}
variable {hrank : ∀ x ∈ T, M.IsCyclic hbond (M.def128CompOf T x) →
  M.recollisionNumber hbond (M.def128CompOf T x) ≤ (gamma : ℤ)}

/-- Membership in a thin layer. -/
theorem def128_mem_thinSet (k : ℕ) (a : M.Atom) :
    a ∈ M.def128ThinSet hbond hacyclic gamma hrank k ↔
      a ∈ T ∧ M.def128ThinIndex hbond hacyclic gamma hrank a = k := by
  classical
  simp [def128ThinSet]

/-- A thin layer is part of the surviving atoms of the layer. -/
theorem def128_thinSet_subset (k : ℕ) :
    M.def128ThinSet hbond hacyclic gamma hrank k ⊆ T := by
  intro a ha
  exact ((M.def128_mem_thinSet (hacyclic := hacyclic) (gamma := gamma)
    (hrank := hrank) k a).mp ha).1

/-- For a component of the terminal set that carries a cycle, the part of that
component with a fixed refined index is exactly the corresponding thin layer
`Qk` of the splitting that Lemma 12.7 supplies for the component.  Both the
forest half and the connectedness half of Lemma 12.7(i) are read off from this
identity. -/
theorem fcn_def128_component_filter_eq {x : M.Atom} (hx : x ∈ T)
    (hcyc : M.IsCyclic hbond (M.def128CompOf T x)) (k : ℕ) :
    ((M.def128CompOf T x).filter fun a =>
        M.def128ThinIndex hbond hacyclic gamma hrank a = k) =
      (M.componentOfClass T (M.atomBondComponent T ⟨x, hx⟩)).filter
        fun a => (M.def128Splitting hbond hacyclic gamma hrank
          (M.atomBondComponent T ⟨x, hx⟩)).index a = k := by
  classical
  ext a
  have hmem : a ∈ M.def128CompOf T x ↔
      a ∈ M.componentOfClass T (M.atomBondComponent T ⟨x, hx⟩) := by
    rw [M.def128_compOf_eq_componentOfClass hx]
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨haC, hai⟩
    refine ⟨hmem.mp haC, ?_⟩
    rw [← M.def128_thinIndex_eq_splitting hx hcyc haC]
    exact hai
  · rintro ⟨haC, hai⟩
    have haC' : a ∈ M.def128CompOf T x := hmem.mpr haC
    refine ⟨haC', ?_⟩
    rw [M.def128_thinIndex_eq_splitting hx hcyc haC']
    exact hai

/-- The part of one component of the terminal set carrying a fixed index is a
forest: for a component with a cycle this is Lemma 12.7(i), and for a component
without a cycle the part is the whole component, whose circuit rank is zero. -/
theorem def128_isForestIn_component_filter {x : M.Atom} (hx : x ∈ T)
    (k : ℕ) (hk : M.def128ThinIndex hbond hacyclic gamma hrank x = k) :
    M.IsForestIn hbond ((M.def128CompOf T x).filter fun a =>
      M.def128ThinIndex hbond hacyclic gamma hrank a = k) := by
  classical
  by_cases hcyc : M.IsCyclic hbond (M.def128CompOf T x)
  · rw [M.fcn_def128_component_filter_eq (hacyclic := hacyclic) (gamma := gamma)
      (hrank := hrank) hx hcyc k]
    refine (M.def128Splitting hbond hacyclic gamma hrank
      (M.atomBondComponent T ⟨x, hx⟩)).forest k ?_ ?_
    · rw [← hk]
      exact M.def128_one_le_thinIndex hx hcyc
    · rw [← hk]
      exact M.def128_thinIndex_le x
  · have hzero : M.def128ThinIndex hbond hacyclic gamma hrank x = 0 :=
      M.def128_thinIndex_of_not_cyclic hx hcyc
    have hk0 : k = 0 := by omega
    have hall : ((M.def128CompOf T x).filter fun a =>
        M.def128ThinIndex hbond hacyclic gamma hrank a = k) =
        M.def128CompOf T x := by
      refine Finset.filter_true_of_mem ?_
      intro a ha
      have haT : a ∈ T := M.def128_compOf_subset T x ha
      have hEq : M.def128CompOf T a = M.def128CompOf T x :=
        M.def128_compOf_eq_of_mem ha
      have hacyc : ¬ M.IsCyclic hbond (M.def128CompOf T a) := by
        rw [hEq]; exact hcyc
      rw [M.def128_thinIndex_of_not_cyclic haT hacyc, hk0]
    rw [hall]
    unfold IsForestIn
    have hnn := M.recollisionNumber_nonneg hbond (M.def128CompOf T x)
    unfold IsCyclic IsRecollisional at hcyc
    omega

/-- **Proposition 12.9(3)-(4)**, the forest halves, printed page 137:

> "(3) Each `M~_(l',k)` (where `1 <= k <= Gamma + 1`) is a forest [...]
>  (4) `M~_(l',0)` is a forest".

Printed page 138:

> "Also (4) is obvious because `M~_(l',0)` has not been affected by the
> deletion of O-atoms, and is a forest because it does not contain any cyclic
> cluster (cf. Proposition 10.4 (3)).  [...] also each `M~_(l',k)` (`k >= 1`)
> is a forest which directly follows from Lemma 12.7."

Both halves at once, for every value of the refined index: a component of a
thin layer is a component of the part of one component of the terminal set
carrying that index, which is a forest by
`def128_isForestIn_component_filter`.

Only the half for `k >= 1` has content.  For `k = 0` the statement is a
triviality of the reading "cyclic cluster = cyclic component" adopted
throughout: `def128ThinIndex` assigns `0` precisely to the atoms of the
components that carry no cycle, so the thin layer `(l', 0)` is a union of
components of circuit rank zero.  The printed justification for that half,
"is a forest because it does not contain any cyclic cluster (cf. Proposition
10.4 (3))", is the step that the adopted reading absorbs; Proposition 10.4(3)
is used nowhere in this file. -/
theorem def128_isForestIn_thinSet (k : ℕ) :
    M.IsForestIn hbond (M.def128ThinSet hbond hacyclic gamma hrank k) := by
  classical
  rw [M.def128_isForestIn_iff_compOf hbond]
  intro x hx
  obtain ⟨hxT, hxk⟩ := (M.def128_mem_thinSet (hacyclic := hacyclic)
    (gamma := gamma) (hrank := hrank) k x).mp hx
  refine M.def128_isForestIn_of_closed hbond ?_ ?_
    (M.def128_isForestIn_component_filter hxT k hxk)
  · intro y hy
    have hyT : y ∈ M.def128ThinSet hbond hacyclic gamma hrank k :=
      M.def128_compOf_subset _ x hy
    obtain ⟨hyT', hyk⟩ := (M.def128_mem_thinSet (hacyclic := hacyclic)
      (gamma := gamma) (hrank := hrank) k y).mp hyT
    refine Finset.mem_filter.mpr ⟨?_, hyk⟩
    obtain ⟨_, _, hsame⟩ := (M.def128_mem_compOf _ x y).mp hy
    rw [M.def128_mem_compOf]
    exact ⟨hyT', hxT, M.lemma127_sameBondComponentWithin_mono
      (M.def128_thinSet_subset (hacyclic := hacyclic) (gamma := gamma)
        (hrank := hrank) k) hsame⟩
  · intro u hu v hv hadj
    obtain ⟨hvC, hvk⟩ := Finset.mem_filter.mp hv
    have hvT : v ∈ M.def128ThinSet hbond hacyclic gamma hrank k :=
      (M.def128_mem_thinSet (hacyclic := hacyclic) (gamma := gamma)
        (hrank := hrank) k v).mpr ⟨M.def128_compOf_subset T x hvC, hvk⟩
    have huT : u ∈ M.def128ThinSet hbond hacyclic gamma hrank k :=
      M.def128_compOf_subset _ x hu
    have hEq := M.def128_compOf_eq_of_bondAdjacent huT hvT hadj
    rw [← M.def128_compOf_eq_of_mem hu, hEq]
    exact M.def128_self_mem_compOf hvT

end ThinSet


/-! ## The component counts of Proposition 12.9(3) and (4) -/

/-- **Lemma 12.7(i)**, printed page 136, verbatim:

> "(i) each `M^(k)` is a tree".

The component count of Proposition 12.9(3), printed page 138, verbatim:

> "the number of components of `M~_(l',k)` (`k >= 1`) is at most `R_l'` because
> this is an upper bound for the number of components of `M_l'` containing one
> cyclic cluster"

counts one component of `M~_(l',k)` per component of `M_l'`, which needs each
`Qk` to be connected -- the half of the printed clause (i) that circuit rank
zero alone does not give.  This predicate names that connectedness.  It is NOT
an assumption: the `fibers_connected` field of `RawIncidence.TreeSplitting`
carries it through the whole induction of Lemma 12.7, and
`fcn_def128_fibersConnected` below discharges this predicate for the splitting
that Definition 12.8 actually chooses. -/
def def128FibersConnected (M : RawIncidence) (T : Finset M.Atom)
    (idx : M.Atom → ℕ) : Prop :=
  ∀ (x : M.Atom) (k : ℕ), M.lemma127IsConnectedIn
    ((M.def128CompOf T x).filter fun a => idx a = k)

section Counts

variable {M : RawIncidence} {hbond : M.BondOrientationWellFormed}
variable {hacyclic : M.ParentAcyclic} {gamma : ℕ}
variable {T : Finset M.Atom}
variable {hrank : ∀ x ∈ T, M.IsCyclic hbond (M.def128CompOf T x) →
  M.recollisionNumber hbond (M.def128CompOf T x) ≤ (gamma : ℤ)}

/-- **Lemma 12.7(i)** for the thin layers of Definition 12.8, printed page
136: "each `M^(k)` is a tree".  The predicate `def128FibersConnected` is not an
assumption: it is the `fibers_connected` field of `RawIncidence.TreeSplitting`,
read through `fcn_def128_component_filter_eq`.

Three cases, matching the three ways an atom `x` can sit in the terminal set.
If `x` is not selected, its component is empty and so is every part of it.  If
the component of `x` carries a cycle, the part with index `k` is the thin layer
`Qk` of the splitting Lemma 12.7 supplies for that component, connected by the
`fibers_connected` field.  If the component of `x` carries no cycle, every one
of its atoms has the special index `0` of Definition 12.8(1), so the part with
index `0` is the whole component, connected because a component is, and every
other part is empty. -/
theorem fcn_def128_fibersConnected :
    M.def128FibersConnected T
      (M.def128ThinIndex hbond hacyclic gamma hrank) := by
  classical
  intro x k
  by_cases hxT : x ∈ T
  · by_cases hcyc : M.IsCyclic hbond (M.def128CompOf T x)
    · rw [M.fcn_def128_component_filter_eq (hacyclic := hacyclic)
        (gamma := gamma) (hrank := hrank) hxT hcyc k]
      exact (M.def128Splitting hbond hacyclic gamma hrank
        (M.atomBondComponent T ⟨x, hxT⟩)).fibers_connected k
    · have hzero : ∀ a ∈ M.def128CompOf T x,
          M.def128ThinIndex hbond hacyclic gamma hrank a = 0 := by
        intro a ha
        have haT : a ∈ T := M.def128_compOf_subset T x ha
        have hEq : M.def128CompOf T a = M.def128CompOf T x :=
          M.def128_compOf_eq_of_mem ha
        have hacyc : ¬ M.IsCyclic hbond (M.def128CompOf T a) := by
          rw [hEq]; exact hcyc
        exact M.def128_thinIndex_of_not_cyclic haT hacyc
      by_cases hk0 : k = 0
      · subst hk0
        have hall : ((M.def128CompOf T x).filter fun a =>
            M.def128ThinIndex hbond hacyclic gamma hrank a = 0) =
            M.def128CompOf T x :=
          Finset.filter_true_of_mem hzero
        rw [hall, M.def128_compOf_eq_componentOfClass hxT]
        exact M.lemma127_isConnectedIn_componentOfClass T _
      · have hnone : ((M.def128CompOf T x).filter fun a =>
            M.def128ThinIndex hbond hacyclic gamma hrank a = k) = ∅ :=
          Finset.filter_false_of_mem fun a ha hval =>
            hk0 (hval.symm.trans (hzero a ha))
        rw [hnone]
        exact M.fcn_isConnectedIn_empty
  · have hnone : ((M.def128CompOf T x).filter fun a =>
        M.def128ThinIndex hbond hacyclic gamma hrank a = k) = ∅ := by
      refine Finset.eq_empty_of_forall_notMem ?_
      intro y hy
      obtain ⟨hyC, _⟩ := Finset.mem_filter.mp hy
      obtain ⟨_, hx, _⟩ := (M.def128_mem_compOf T x y).mp hyC
      exact hxT hx
    rw [hnone]
    exact M.fcn_isConnectedIn_empty

/-- **Proposition 12.9(3)**, the component count, printed page 138: a thin
layer with a positive index has at most one component per cyclic component of
the terminal set.  The connectedness of the fibers `Qk` this count needs is
`fcn_def128_fibersConnected`, that is, Lemma 12.7(i) in the printed reading
"each `M^(k)` is a tree"; it is no longer a hypothesis. -/
theorem def128_bondComponentNumber_thinSet_le {k : ℕ} (hk : 1 ≤ k) :
    M.bondComponentNumber (M.def128ThinSet hbond hacyclic gamma hrank k) ≤
      M.cyclicComponentNumber hbond T := by
  classical
  have hconn : M.def128FibersConnected T
      (M.def128ThinIndex hbond hacyclic gamma hrank) :=
    M.fcn_def128_fibersConnected (hacyclic := hacyclic) (gamma := gamma)
      (hrank := hrank)
  have hsub : M.def128ThinSet hbond hacyclic gamma hrank k ⊆ T :=
    M.def128_thinSet_subset (hacyclic := hacyclic) (gamma := gamma)
      (hrank := hrank) k
  have hrep : ∀ c :
      M.BondComponent (M.def128ThinSet hbond hacyclic gamma hrank k),
      (Quotient.out c).1 ∈ T ∧
        M.def128ThinIndex hbond hacyclic gamma hrank
          (Quotient.out c).1 = k := by
    intro c
    exact (M.def128_mem_thinSet (hacyclic := hacyclic) (gamma := gamma)
      (hrank := hrank) k _).mp (Quotient.out c).2
  have hcyc : ∀ c :
      M.BondComponent (M.def128ThinSet hbond hacyclic gamma hrank k),
      M.IsCyclic hbond (M.def128CompOf T (Quotient.out c).1) := by
    intro c
    have := M.def128_cyclic_of_one_le_thinIndex (hacyclic := hacyclic)
      (gamma := gamma) (hrank := hrank) (a := (Quotient.out c).1)
      (by rw [(hrep c).2]; exact hk)
    exact this.2
  have hcard := Finset.card_le_card_of_injOn
    (s := (Finset.univ :
      Finset (M.BondComponent (M.def128ThinSet hbond hacyclic gamma hrank k))))
    (t := Finset.univ.filter fun c : M.BondComponent T =>
      M.IsCyclic hbond (M.componentOfClass T c))
    (fun c => M.atomBondComponent T ⟨(Quotient.out c).1, (hrep c).1⟩)
    ?maps ?inj
  · rw [Finset.card_univ, M.def128_card_bondComponent
      (M.def128ThinSet hbond hacyclic gamma hrank k)] at hcard
    unfold cyclicComponentNumber
    exact hcard
  case maps =>
    intro c _
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rw [← M.def128_compOf_eq_componentOfClass (hrep c).1]
    exact hcyc c
  case inj =>
    intro c _ c' _ hEq
    have hEq2 : M.atomBondComponent T ⟨(Quotient.out c).1, (hrep c).1⟩ =
        M.atomBondComponent T ⟨(Quotient.out c').1, (hrep c').1⟩ := hEq
    have hcompEq : M.def128CompOf T (Quotient.out c).1 =
        M.def128CompOf T (Quotient.out c').1 := by
      rw [M.def128_compOf_eq_componentOfClass (hrep c).1,
        M.def128_compOf_eq_componentOfClass (hrep c').1, hEq2]
    have hmemG : (Quotient.out c').1 ∈
        (M.def128CompOf T (Quotient.out c).1).filter fun a =>
          M.def128ThinIndex hbond hacyclic gamma hrank a = k := by
      refine Finset.mem_filter.mpr ⟨?_, (hrep c').2⟩
      rw [hcompEq]
      exact M.def128_self_mem_compOf (hrep c').1
    have hmemGc : (Quotient.out c).1 ∈
        (M.def128CompOf T (Quotient.out c).1).filter fun a =>
          M.def128ThinIndex hbond hacyclic gamma hrank a = k :=
      Finset.mem_filter.mpr
        ⟨M.def128_self_mem_compOf (hrep c).1, (hrep c).2⟩
    have hGsub : ((M.def128CompOf T (Quotient.out c).1).filter fun a =>
        M.def128ThinIndex hbond hacyclic gamma hrank a = k) ⊆
        M.def128ThinSet hbond hacyclic gamma hrank k := by
      intro a ha
      obtain ⟨haC, hai⟩ := Finset.mem_filter.mp ha
      exact (M.def128_mem_thinSet (hacyclic := hacyclic) (gamma := gamma)
        (hrank := hrank) k a).mpr
        ⟨M.def128_compOf_subset T (Quotient.out c).1 haC, hai⟩
    have hsame := hconn (Quotient.out c).1 k ⟨_, hmemGc⟩ ⟨_, hmemG⟩
    have hsame' := M.lemma127_sameBondComponentWithin_mono hGsub hsame
    refine M.def128_bondComponent_eq_of_compOf_eq
      (M.def128ThinSet hbond hacyclic gamma hrank k) ?_
    exact M.def128_compOf_eq_of_same _ _ hsame'

/-- The atoms of the zero thin layer are exactly the surviving atoms whose
component carries no cycle. -/
theorem def128_mem_thinSet_zero (a : M.Atom) :
    a ∈ M.def128ThinSet hbond hacyclic gamma hrank 0 ↔
      a ∈ T ∧ ¬ M.IsCyclic hbond (M.def128CompOf T a) := by
  rw [M.def128_mem_thinSet (hacyclic := hacyclic) (gamma := gamma)
    (hrank := hrank)]
  constructor
  · rintro ⟨ha, hzero⟩
    refine ⟨ha, fun hcon => ?_⟩
    have := M.def128_one_le_thinIndex (hacyclic := hacyclic) (gamma := gamma)
      (hrank := hrank) ha hcon
    omega
  · rintro ⟨ha, hacyc⟩
    exact ⟨ha, M.def128_thinIndex_of_not_cyclic (hacyclic := hacyclic)
      (gamma := gamma) (hrank := hrank) ha hacyc⟩

/-- The zero thin layer is closed under the bonds of the terminal set. -/
theorem def128_closedIn_thinSet_zero :
    M.def128ClosedIn (M.def128ThinSet hbond hacyclic gamma hrank 0) T := by
  intro u hu v hv hadj
  obtain ⟨huT, hucyc⟩ := (M.def128_mem_thinSet_zero (hacyclic := hacyclic)
    (gamma := gamma) (hrank := hrank) u).mp hu
  refine (M.def128_mem_thinSet_zero (hacyclic := hacyclic) (gamma := gamma)
    (hrank := hrank) v).mpr ⟨hv, ?_⟩
  rw [← M.def128_compOf_eq_of_bondAdjacent huT hv hadj]
  exact hucyc

end Counts


section ZeroCount

variable {M : RawIncidence} {hbond : M.BondOrientationWellFormed}
variable {hacyclic : M.ParentAcyclic} {gamma : ℕ}
variable {L T : Finset M.Atom}
variable {hrank : ∀ x ∈ T, M.IsCyclic hbond (M.def128CompOf T x) →
  M.recollisionNumber hbond (M.def128CompOf T x) ≤ (gamma : ℤ)}

/-- **Proposition 12.9(4)**, printed page 138: "`M~_(l',0)` has not been
affected by the deletion of O-atoms".  A component of the zero thin layer is
already a component of the layer before any deletion. -/
theorem def128_compOf_thinSet_zero (hreach : M.def128Reaches hbond L T)
    {x : M.Atom} (hx : x ∈ M.def128ThinSet hbond hacyclic gamma hrank 0) :
    M.def128CompOf (M.def128ThinSet hbond hacyclic gamma hrank 0) x =
      M.def128CompOf L x := by
  obtain ⟨hxT, hacyc⟩ := (M.def128_mem_thinSet_zero (hacyclic := hacyclic)
    (gamma := gamma) (hrank := hrank) x).mp hx
  rw [M.def128_compOf_eq_of_closed
    (M.def128_thinSet_subset (hacyclic := hacyclic) (gamma := gamma)
      (hrank := hrank) 0)
    (M.def128_closedIn_thinSet_zero (hacyclic := hacyclic) (gamma := gamma)
      (hrank := hrank)) hx]
  exact M.def128_reaches_acyclic_compOf hreach x hxT hacyc

/-- **Proposition 12.9(4)**, the component count, printed page 137:

> "the number of components of `M~_(l',0)` is not more than the number of
> components of `M_l'` before refining". -/
theorem def128_bondComponentNumber_thinSet_zero_le
    (hreach : M.def128Reaches hbond L T) :
    M.bondComponentNumber (M.def128ThinSet hbond hacyclic gamma hrank 0) ≤
      M.bondComponentNumber L := by
  classical
  have hT0T : M.def128ThinSet hbond hacyclic gamma hrank 0 ⊆ T :=
    M.def128_thinSet_subset (hacyclic := hacyclic) (gamma := gamma)
      (hrank := hrank) 0
  have hTL : T ⊆ L := M.def128_reaches_subset hreach
  have hinj : Function.Injective
      (fun c : M.BondComponent (M.def128ThinSet hbond hacyclic gamma hrank 0) =>
        M.atomBondComponent L
          ⟨(Quotient.out c).1, hTL (hT0T (Quotient.out c).2)⟩) := by
    intro c c' hEq
    have hEq2 : M.atomBondComponent L
        ⟨(Quotient.out c).1, hTL (hT0T (Quotient.out c).2)⟩ =
        M.atomBondComponent L
          ⟨(Quotient.out c').1, hTL (hT0T (Quotient.out c').2)⟩ := hEq
    have h1 : M.def128CompOf L (Quotient.out c).1 =
        M.def128CompOf L (Quotient.out c').1 := by
      rw [M.def128_compOf_eq_componentOfClass (hTL (hT0T (Quotient.out c).2)),
        M.def128_compOf_eq_componentOfClass (hTL (hT0T (Quotient.out c').2)),
        hEq2]
    refine M.def128_bondComponent_eq_of_compOf_eq
      (M.def128ThinSet hbond hacyclic gamma hrank 0) ?_
    rw [M.def128_compOf_thinSet_zero hreach (Quotient.out c).2,
      M.def128_compOf_thinSet_zero hreach (Quotient.out c').2]
    exact h1
  have hcard := Fintype.card_le_of_injective _ hinj
  rw [M.def128_card_bondComponent
      (M.def128ThinSet hbond hacyclic gamma hrank 0),
    M.def128_card_bondComponent L] at hcard
  exact hcard

end ZeroCount

section ParentOrder

variable {M : RawIncidence} {hbond : M.BondOrientationWellFormed}
variable {hacyclic : M.ParentAcyclic} {gamma : ℕ}
variable {T : Finset M.Atom}
variable {hrank : ∀ x ∈ T, M.IsCyclic hbond (M.def128CompOf T x) →
  M.recollisionNumber hbond (M.def128CompOf T x) ≤ (gamma : ℤ)}

/-- **Lemma 12.7(ii)** for the constructed index, printed page 136:

> "(ii) if `k < k'` then no atom in `M^(k)` can be parent of any atom in
> `M^(k')`."

Two atoms of the terminal set joined by a bond lie in the same component, so
they are indexed by one and the same splitting, and Lemma 12.7(ii) for that
splitting applies. -/
theorem def128_not_thinIndex_lt_of_parent {a b : M.Atom} (ha : a ∈ T)
    (hb : b ∈ T) (hparent : M.Parent a b) :
    ¬ M.def128ThinIndex hbond hacyclic gamma hrank a <
      M.def128ThinIndex hbond hacyclic gamma hrank b := by
  intro hlt
  obtain ⟨_, hcycb⟩ := M.def128_cyclic_of_one_le_thinIndex
    (hacyclic := hacyclic) (gamma := gamma) (hrank := hrank) (a := b)
    (by omega)
  have hcompEq : M.def128CompOf T a = M.def128CompOf T b :=
    M.def128_compOf_eq_of_bondAdjacent ha hb (Or.inl hparent)
  have hamem : a ∈ M.def128CompOf T b := by
    rw [← hcompEq]
    exact M.def128_self_mem_compOf ha
  have hbmem : b ∈ M.def128CompOf T b := M.def128_self_mem_compOf hb
  rw [M.def128_thinIndex_eq_splitting hb hcycb hamem,
    M.def128_thinIndex_eq_splitting hb hcycb hbmem] at hlt
  have hcomp : M.componentOfClass T (M.atomBondComponent T ⟨b, hb⟩) =
      M.def128CompOf T b := (M.def128_compOf_eq_componentOfClass hb).symm
  refine (M.def128Splitting hbond hacyclic gamma hrank
    (M.atomBondComponent T ⟨b, hb⟩)).no_parent_upward a ?_ b ?_ hparent hlt
  · rw [hcomp]; exact hamem
  · rw [hcomp]; exact hbmem

end ParentOrder

end RawIncidence


namespace LayerData

variable {M : RawIncidence}

/-! ## Definition 12.8 as a `LayerData.Refinement`

The refinement of one layer produced by the deletion process of Definition
12.8(1) and by Lemma 12.7 as in Definition 12.8(2).  `T` is a terminal
configuration of the deletion process started at `M_l'`, so `M_l' \ T` is the
set of deleted O-atoms, and `hrank` is the conclusion of Proposition 12.9(2),
supplied by `RawIncidence.def128_proposition129_two`. -/

/-- **Definition 12.8**, printed page 137, as an actual `Refinement`. -/
noncomputable def def128Refinement (data : LayerData M)
    (hbond : M.BondOrientationWellFormed)
    (hacyclic : M.ParentAcyclic) (gamma : ℕ)
    (layer : AtomLayer data.bounds) {T : Finset M.Atom}
    (hrank : ∀ x ∈ T, M.IsCyclic hbond (M.def128CompOf T x) →
      M.recollisionNumber hbond (M.def128CompOf T x) ≤ (gamma : ℤ)) :
    data.Refinement where
  deleted := data.atomsAt layer \ T
  index := M.def128ThinIndex hbond hacyclic gamma hrank

section Refined

variable {data : LayerData M} {hbond : M.BondOrientationWellFormed}
variable {hacyclic : M.ParentAcyclic} {gamma : ℕ}
variable {layer : AtomLayer data.bounds} {T : Finset M.Atom}
variable {hrank : ∀ x ∈ T, M.IsCyclic hbond (M.def128CompOf T x) →
  M.recollisionNumber hbond (M.def128CompOf T x) ≤ (gamma : ℤ)}

/-- The deleted set of the constructed refinement. -/
theorem def128_refinement_deleted :
    (data.def128Refinement hbond hacyclic gamma layer hrank).deleted =
      data.atomsAt layer \ T := rfl

/-- The refined layer number of the constructed refinement. -/
theorem def128_refinement_index :
    (data.def128Refinement hbond hacyclic gamma layer hrank).index =
      M.def128ThinIndex hbond hacyclic gamma hrank := rfl

/-- Definition 12.8's set `M~_(l',k)` of the constructed refinement is the
thin layer of `RawIncidence.def128ThinSet`. -/
theorem def128_atomsAtThin_eq (hTlayer : T ⊆ data.atomsAt layer) (k : ℕ) :
    (data.def128Refinement hbond hacyclic gamma layer hrank).atomsAtThin
        ⟨layer, k⟩ =
      M.def128ThinSet hbond hacyclic gamma hrank k := by
  classical
  ext a
  rw [Refinement.mem_atomsAtThin, ThinLayer.ext_iff',
    M.def128_mem_thinSet (hacyclic := hacyclic) (gamma := gamma)
      (hrank := hrank),
    def128_refinement_deleted]
  simp only [Refinement.thinLayer_layer, Refinement.thinLayer_index,
    def128_refinement_index]
  constructor
  · rintro ⟨hdel, hlay, hidx⟩
    refine ⟨?_, hidx⟩
    by_contra hcon
    exact hdel (Finset.mem_sdiff.mpr
      ⟨(data.mem_atomsAt layer a).mpr (Subtype.ext hlay), hcon⟩)
  · rintro ⟨haT, hidx⟩
    have hlayer : data.atomLayer a = layer :=
      (data.mem_atomsAt layer a).mp (hTlayer haT)
    exact ⟨fun hcon => (Finset.mem_sdiff.mp hcon).2 haT,
      by rw [hlayer], hidx⟩

/-- **Proposition 12.9(1)**, printed page 137, for the constructed
refinement. -/
theorem def128_proposition129_one_refinement
    (hreach : M.def128Reaches hbond (data.atomsAt layer) T) :
    (((data.def128Refinement hbond hacyclic gamma layer
      hrank).deleted.card : ℤ))
      ≤ M.recollisionNumber hbond (data.atomsAt layer) := by
  rw [def128_refinement_deleted]
  exact M.def128_proposition129_one hbond hreach

/-- **Proposition 12.9(3)**, printed page 137, for the constructed refinement,
verbatim:

> "(3) Each `M~_(l',k)` (where `1 <= k <= Gamma + 1`) is a forest, and has most
> `R_l'` connected components."

The forest half is `RawIncidence.def128_isForestIn_thinSet`, proved from Lemma
12.7(i); the component count is
`RawIncidence.def128_bondComponentNumber_thinSet_le`, which gets the
connectedness of the fibers from `RawIncidence.fcn_def128_fibersConnected`,
followed by the counting input
`proposition129_cyclicComponentNumber_le_recollisionNumber` and the circuit
rank monotonicity `RawIncidence.def128_recollisionNumber_subset_le`.  Nothing
here is assumed any more. -/
theorem def128_proposition129_three
    (hreach : M.def128Reaches hbond (data.atomsAt layer) T)
    {k : ℕ} (hk : 1 ≤ k) :
    M.IsForestIn hbond
        ((data.def128Refinement hbond hacyclic gamma layer hrank).atomsAtThin
          ⟨layer, k⟩) ∧
      ((M.bondComponentNumber
          ((data.def128Refinement hbond hacyclic gamma layer hrank).atomsAtThin
            ⟨layer, k⟩) : ℤ)) ≤
        M.recollisionNumber hbond (data.atomsAt layer) := by
  have hTlayer : T ⊆ data.atomsAt layer := M.def128_reaches_subset hreach
  rw [def128_atomsAtThin_eq hTlayer k]
  refine ⟨M.def128_isForestIn_thinSet (hacyclic := hacyclic) (gamma := gamma)
    (hrank := hrank) k, ?_⟩
  have hcount := M.def128_bondComponentNumber_thinSet_le (hacyclic := hacyclic)
    (gamma := gamma) (hrank := hrank) hk
  have hcyc :=
    M.proposition129_cyclicComponentNumber_le_recollisionNumber hbond T
  have hmono := M.def128_recollisionNumber_subset_le hbond hTlayer
  have hcast : (M.bondComponentNumber
      (M.def128ThinSet hbond hacyclic gamma hrank k) : ℤ) ≤
      (M.cyclicComponentNumber hbond T : ℤ) := by
    exact_mod_cast hcount
  omega

/-- **Proposition 12.9(4)**, printed page 137, for the constructed refinement,
verbatim:

> "(4) `M~_(l',0)` is a forest, and the number of components of `M~_(l',0)` is
> not more than the number of components of `M_l'` before refining."

The forest half is `RawIncidence.def128_isForestIn_thinSet` again, where for
the index `0` it is a triviality of the adopted reading of "cyclic cluster";
see the docstring there.  The component count is
`RawIncidence.def128_bondComponentNumber_thinSet_zero_le`, which runs
`RawIncidence.def128_reaches_acyclic_compOf` along the whole execution.  That
uses the legality field `cyclicStays`, which is printed fact (i) together with
the second sentence of (ii), and the first sentence of (ii) in the derived
form `RawIncidence.clr_deletionStep_acyclicFixed`, which is not an
assumption. -/
theorem def128_proposition129_four
    (hreach : M.def128Reaches hbond (data.atomsAt layer) T) :
    M.IsForestIn hbond
        ((data.def128Refinement hbond hacyclic gamma layer hrank).atomsAtThin
          ⟨layer, 0⟩) ∧
      M.bondComponentNumber
          ((data.def128Refinement hbond hacyclic gamma layer hrank).atomsAtThin
            ⟨layer, 0⟩) ≤
        M.bondComponentNumber (data.atomsAt layer) := by
  have hTlayer : T ⊆ data.atomsAt layer := M.def128_reaches_subset hreach
  rw [def128_atomsAtThin_eq hTlayer 0]
  exact ⟨M.def128_isForestIn_thinSet (hacyclic := hacyclic) (gamma := gamma)
      (hrank := hrank) 0,
    M.def128_bondComponentNumber_thinSet_zero_le (hacyclic := hacyclic)
      (gamma := gamma) (hrank := hrank) hreach⟩

/-- **Proposition 12.9(5)**, printed page 137, for the constructed refinement,
verbatim:

> "(5) For `z < x`, no atom in `M~_z` can be parent of any atom in `M~_x`."

The printed proof, page 138, verbatim:

> "To prove (5), due to the lexicographic ordering of thin layers, we only need
> to prove it for a single layer `l'`, and we only need to consider those
> components containing one cyclic cluster `Qj` (otherwise all thin layers are
> `(l', 0)`).  But by definition, this follows from Lemma 12.7 (for each
> component of `M_l'`) and the fact that no bond exists between different
> components of `M_l'`."

Both steps are proved here of the constructed refinement: the passage between
different original layers is Definition 3.1(5c), carried by
`LayerData.ParentLayersMonotone`, and within the refined layer the two atoms
are joined by a bond, hence lie in the same component and are indexed by one
splitting, so `RawIncidence.def128_not_thinIndex_lt_of_parent` applies. -/
theorem def128_proposition129_five (hTlayer : T ⊆ data.atomsAt layer)
    (hmono : data.ParentLayersMonotone)
    {zeta xi : ThinLayer data.bounds} (hlt : zeta.Lt xi) {a b : M.Atom}
    (ha : a ∈ (data.def128Refinement hbond hacyclic gamma layer
        hrank).atomsAtThin zeta)
    (hb : b ∈ (data.def128Refinement hbond hacyclic gamma layer
        hrank).atomsAtThin xi) : ¬ M.Parent a b := by
  classical
  intro hparent
  rw [Refinement.mem_atomsAtThin] at ha hb
  have hza : zeta = ⟨data.atomLayer a,
      M.def128ThinIndex hbond hacyclic gamma hrank a⟩ := ha.2.symm
  have hxb : xi = ⟨data.atomLayer b,
      M.def128ThinIndex hbond hacyclic gamma hrank b⟩ := hb.2.symm
  rw [hza, hxb, ThinLayer.Lt] at hlt
  simp only at hlt
  have hlayers := hmono hparent
  rcases hlt with hcase | ⟨hlayerEq, hidx⟩
  · omega
  · obtain ⟨hbT, _⟩ := M.def128_cyclic_of_one_le_thinIndex
      (hacyclic := hacyclic) (gamma := gamma) (hrank := hrank) (a := b)
      (by omega)
    have hblayer : data.atomLayer b = layer :=
      (data.mem_atomsAt layer b).mp (hTlayer hbT)
    have halayer : data.atomLayer a = layer := by
      refine Subtype.ext ?_
      rw [hlayerEq, hblayer]
    have haT : a ∈ T := by
      by_contra hcon
      refine ha.1 ?_
      rw [def128_refinement_deleted]
      exact Finset.mem_sdiff.mpr
        ⟨(data.mem_atomsAt layer a).mpr halayer, hcon⟩
    exact M.def128_not_thinIndex_lt_of_parent (hacyclic := hacyclic)
      (gamma := gamma) (hrank := hrank) haT hbT hparent hidx

end Refined

/-- **Definition 12.8(1) on a layer.**  The deletion process started at the
layer `M_l'` reaches a configuration from which no more O-atom can be
deleted. -/
theorem def128_exists_terminal_layer_run (data : LayerData M)
    (hbond : M.BondOrientationWellFormed)
    (layer : AtomLayer data.bounds) :
    ∃ T : Finset M.Atom, M.def128Reaches hbond (data.atomsAt layer) T ∧
      M.def128Terminal hbond T :=
  M.def128_exists_terminal_run hbond (data.atomsAt layer)

/-- **Definition 12.8 on one layer.**  Proposition 12.9(2) supplies exactly the
hypothesis that `LayerData.def128Refinement` consumes, so the whole of
Definition 12.8 is carried out from the two printed inputs of Proposition
12.9(2): Proposition 10.4(4) and the rho-accounting sentence of its proof.
Nothing else is assumed about the refinement.

The surviving set `T` is an argument, and it is the caller who ties it to the
deletion process by `LayerData.def128_exists_terminal_layer_run`; the printed
inputs no longer need it to be reachable, because both of them now speak about
the clusters of the layer and not about `T`.

No `LayerData.Refinement.WellFormed` is produced: this refines one layer only,
and the `forest` field of `WellFormed` quantifies over the thin layers of every
layer.  See the module docstring. -/
noncomputable def def128RefinementOfLayer (mol : MoleculeData)
    (h : mol.WellFormed) (gamma : ℕ)
    (layer : AtomLayer mol.layers.bounds) {T : Finset mol.incidence.Atom}
    (h104 : RawIncidence.def128Proposition104Four mol h gamma layer)
    (hcluster : RawIncidence.def128ComponentRankFromCluster mol h layer T) :
    mol.layers.Refinement :=
  mol.layers.def128Refinement h.bondOrientation h.parentAcyclic gamma layer
    (RawIncidence.def128_proposition129_two mol h gamma layer h104 hcluster)

/-- The refinement built from the printed inputs deletes exactly the atoms of
the layer that the surviving set leaves out. -/
theorem def128_refinementOfLayer_deleted (mol : MoleculeData)
    (h : mol.WellFormed) (gamma : ℕ)
    (layer : AtomLayer mol.layers.bounds) {T : Finset mol.incidence.Atom}
    (h104 : RawIncidence.def128Proposition104Four mol h gamma layer)
    (hcluster : RawIncidence.def128ComponentRankFromCluster mol h layer T) :
    (def128RefinementOfLayer mol h gamma layer h104 hcluster).deleted =
      mol.layers.atomsAt layer \ T := rfl

end LayerData

end Boltzmann.Molecule
