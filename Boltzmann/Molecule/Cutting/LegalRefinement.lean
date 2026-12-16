module

public import Boltzmann.Molecule.Cutting.CutSingle
public import Boltzmann.Molecule.Cutting.Definition128
public import Boltzmann.Molecule.Cutting.PLAscentBase
public import Boltzmann.Molecule.Cutting.Regular

/-!
# The legality condition of Definition 12.8(1) as a predicate on a refinement

Locked source: arXiv:2408.07818v3 (Deng-Hani-Ma), printed pages 67, 96, 98, 137.

## What this file defines

`LayerData.Refinement.EachDeletionDisconnectsTwoCyclicClusters`, an ambient-erasure surrogate for the printed
legality condition on the deletions that produced a `LayerData.Refinement`:
inside every original layer `M_l'`, the surviving atoms of that layer are
reachable from all of its atoms along the legal deletion steps
`RawIncidence.def128DeletionStep` of
`Boltzmann.Molecule.Cutting.Definition128`, whose `splits` field counts ambient induced cyclic components, not the printed replacement-bond components.

Definition 12.8(1) (Layer refining), printed page 137, verbatim:

> "Recall all the clusters (i.e. C-molecules) in `M_l'`.  We repeatedly delete
> O-atoms in `M_l'`, as long as each deletion disconnects two cyclic clusters
> `Q_j` (i.e. these two clusters belong to different components after
> deletion), until no more O-atoms can be deleted.  For each connected
> component of `M_l'` that does not contain a cyclic cluster, we assign thin
> layer `(l', 0)` to all its atoms; note that with this definition, the thin
> layer `(l', 0)` plays a special role different from those thin layers
> `(l', k)` for `k >= 1`."

The ambient set of each run is one original layer, `data.atomsAt layer`, and
not the whole molecule: the print recalls "all the clusters in `M_l'`", deletes
"O-atoms in `M_l'`", and asks that the two cyclic clusters "belong to different
components after deletion" -- components of `M_l'`, since that is the molecule
the process is running on -- so the components, and hence the cyclic component
count in the `splits` field, are computed inside the layer.  Proposition 12.9
then refines "any set of layers in `M`", which is why the condition is imposed
layer by layer, every layer being covered: an unrefined layer loses no atom and
is reached in zero steps.  The witnesses below put every atom in one layer, so
for them the layerwise and whole-molecule readings agree, and both are recorded
(`Ten.legal` and `Ten.legal_global`, `Line3.not_legal` and
`Line3.not_legal_global`).

## What is proved about it

* It is a REAL restriction, not a tautology: `Line3` is a full regular molecule
  with well-formed layer data carrying a refinement that deletes one interior
  O-atom of a particle line, satisfies `LayerData.Refinement.WellFormed` for
  every `Gamma`, and FAILS the predicate -- its single deletion disconnects no
  two cyclic clusters, the molecule having no cycle at all
  (`Line3.RfWF`, `Line3.not_legal`, packaged as
  `Summary.wellFormed_does_not_imply_legal`).  That refinement is exactly the
  one on which `RawIncidence.b1213Remark105` fails for the trivial reason
  (`Line3.remark105_false`), so the printed legality condition does exclude the
  obvious counterexample.
* It is satisfiable with a NONEMPTY deletion: `Ten.Rf` deletes one O-atom and
  satisfies both `LayerData.Refinement.WellFormed` (with `Gamma = 2`) and the
  predicate (`Ten.RfWF`, `Ten.legal`); its run is also terminal in the printed
  sense, no further O-atom being deletable (`Ten.terminal`).
* It implies the `deleted_isOverlap` field of `LayerData.Refinement.WellFormed`
  (`lgr_deleted_isOverlap`), so it is strictly stronger than that field.

## The research question, and the answer

Does `M.b1213Remark105 R.survivors` -- Remark 10.5(i), "any particle line `p`
can intersect at most one component of `A`" -- follow from
`LayerData.Refinement.WellFormed` plus this legality predicate plus the
standard certificates?

NO.  `Summary.legal_does_not_imply_remark105` exhibits a molecule `Ten.MOL2`
with `MOL2.LinePathWellFormed`, `MOL2.IsFull`, `MOL2.IsRegular` (Definition
8.2), well-formed layer data, and a refinement with nonempty deleted set
satisfying `WellFormed` AND the legality predicate, on whose survivors
`b1213Remark105` is FALSE.

`Ten.MOL2` contains three cyclic triangles joined in the ambient graph
through `ov`. Ambient erasure separates them and breaks the survivor
predicate (`Ten.remark105_false`). Under printed serial deletion, the
lower and upper triangles remain joined by the `c1`--`a2` replacement
bond, forming one C-skeleton cluster A; the side triangle forms cluster B.

The counterexample is NOT an artifact of a deletion that only the model calls
legal.  Printed Definition 8.1(1) does not merely remove the O-atom: it also
adds a replacement bond for each of its two serial pairs.  At `ov` the two
serial pairs are `(f3, f4)` on `lP` and `(f5, f15)` on `lQ`, and `f15` is a
free end, so the printed deletion adds exactly one replacement bond, between
`c1` and `a2`.  `Ten.splits_even_with_replacement_bonds` proves that the
survivors still split into two parts, each carrying a cycle, with no bond of
the molecule between them and with both endpoints of that replacement bond on
the same side.  So this deletion disconnects two cyclic clusters in the printed
sense as well, not only in the surviving-atom model.  The answer also does not
change if Definition 12.8(1)'s stopping clause "until no more O-atoms can be
deleted" is added to the predicate: the witness satisfies it (`Ten.terminal`),
no survivor being an O-atom.

## Where the gap is, and what is NOT claimed

The failure is located in the model of deletion that `LayerData.Refinement`
uses, not in the printed criterion.  `Refinement.survivors` is
`M.atomFinset \ R.deleted`: the atoms, edges, ports and particle lines of `M`
are untouched, so a deleted O-atom still lies on its two particle lines, and
the bonds it carried are simply gone.  The printed deletion, Definition 8.1(1),
printed page 67, verbatim:

> "Delete an O-atom.  Let `o` be an O-atom with 4 edges `ei (1 <= i <= 4)`
> connected to other atoms `ni`, where `e1` and `e3` are serial and same for
> `e2` and `e4`.  By deleting the O-atom `o`, we remove `o` and the 4 edges
> `ej` from `M`, and add two bonds `e1'` between `n1` and `n3`, and `e2'`
> between `n2` and `n4`, with the same top/bottom assignment as `(e1, e3)` and
> `(e2, e4)`.  Here if some `ni` is absent, say `e3` is a free end at `o`, then
> the bond `(e1, e3)` should be replaced by a free end at `n1`, etc."

replaces the deleted atom by those bonds, and the printed justification of
Remark 10.5, printed page 98, verbatim, is convexity along particle lines:

> "Let `A` be a layer interval `M_[l1:l2]` (Definition 10.3), or any union of
> connected components of a layer interval, or the same for thin layers
> (defined in Definition 12.8 below).  It is easy to see that: for any atoms
> `n`, `n'` in `A` that belong to the same particle line, and any atom `m` in
> the same particle line between `n` and `n'`, we must have `m` in `A`.  This
> implies that (i) any particle line `p` can intersect at most one component of
> `A` ..."

In the printed molecule after the printed deletion the line `lP` runs straight
from `c1` to `a2` and the two are in one component, so nothing above
contradicts the paper; in the surviving-atom model the deleted atom still sits
on `lP` between the two survivors, convexity fails, and with it Remark 10.5(i).
The conclusion this file supports is therefore: the printed legality condition
of Definition 12.8(1) -- read layerwise or globally, and even required to
survive the replacement bonds -- does not by itself yield
`b1213Remark105 R.survivors` for a `LayerData.Refinement`; closing that gap
needs the replacement bonds of Definition 8.1(1) in the model, or a separate
hypothesis to the same effect.  Nothing here says that no such strengthening
exists, and nothing here is a statement about the printed argument.

## Fidelity of the two witnesses, checked and unchecked

CHECKED in Lean for both `Line3.CX` and `Ten.MOL2`: `LinePathWellFormed` (each
particle line is a single oriented path from its bottom end to its top end),
`AtomsHaveTwoTopPorts`, `AtomsHaveTwoBottomPorts`, `BondOrientationWellFormed`,
`LineEndWellFormed`, `IsFull` (no fixed end) and `IsRegular` (Definition 8.2),
plus `LayerData.WellFormed` for the layer data.

Printed Proposition 10.4(2), "no two atoms can be connected by two different
ov-segments", IS stateable here: it is `RawIncidence.NoTwoOvSegments` of
`Boltzmann/Molecule/Cutting/CutSingle.lean`, which is in this module's import
closure, and its same-particle-line case is proved in
`Boltzmann/Molecule/Cutting/Proposition104.lean`.  Both witnesses are PROVED
to satisfy it -- `Ten.noTwoOvSegments` and `Line3.noTwoOvSegments` -- so
neither evades Remark 10.5(i) by violating that printed structural fact.

NOT formalized anywhere in this development, hence only remarked here:
printed 10.4(3) (any cycle in a single layer is formed by ov-segments
connecting C-atoms of one cluster, so the two bonds of a cycle at an O-atom
are serial), and the forest cluster graph of Definition 3.20(1c).  Both
witnesses were built to respect them: in `Ten.MOL2` the cycles are the three
triangles of C-atoms, no O-atom lies on a cycle, and the cluster graph is the
two-node graph with clusters A and B joined by the O-atom edge, a tree; in `Line3.CX` there is no cycle at
all.  This is why the cycles are triangles and
not double bonds: a double bond would be two ov-segments joining one pair of
atoms, which Proposition 10.4(2) forbids.

## The predicate strengthens ambient erasure, not the printed operation

`def128DeletionStep` carries the additional `cyclicStays` field motivated
by printed facts (i)/(ii). This strengthens its ambient surviving-atom
criterion. It does not establish an implication to printed Definition
12.8(1): `erase` omits the serial replacement bonds of Definition 8.1(1),
and `splits` counts ambient induced components, not components after
that operation.

`Ten.legal` proves the ambient predicate. The separate theorem
`Ten.splits_even_with_replacement_bonds`, with its explicit serial-edge
readbacks, verifies the relevant separation for this particular witness
after replacement bonds are included. No general equivalence or
implication between the two deletion processes is proved. `Line3.not_legal`
refutes the ambient predicate; its forest geometry also explains why the
printed process would make no deletion there.

## What this module does NOT do

It does NOT modify `LayerData.Refinement` or `LayerData.Refinement.WellFormed`
of `Boltzmann.Molecule.Cutting.RefinedLayers`; those are used exactly as they
stand, and the predicate defined here is a separate, additional requirement
that no existing declaration assumes.

It does NOT discharge any `remark105...` field of `b1213Hypotheses`, nor any
other assumed field of any hypothesis bundle: the result of this file is
negative, so the `remark105...` fields keep exactly the status they had.  Every
theorem below is either about the new predicate or about one of the two
explicit finite witnesses.
-/

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

namespace Boltzmann.Molecule

namespace RawIncidence

variable {M : RawIncidence}

/-! ## Generic tools used by the two witnesses below -/

/-- A function constant along the bonds inside a selected atom set is constant
on each of its connected components. -/
theorem lgr_const_of_same {beta : Type} {A : Finset M.Atom} (phi : M.Atom → beta)
    (hinv : ∀ x y : M.Atom, x ∈ A → y ∈ A → M.BondAdjacent x y → phi x = phi y)
    {a b : M.AtomIn A} (h : M.SameBondComponentWithin A a b) :
    phi a.1 = phi b.1 := by
  induction h with
  | rel x y hxy => exact hinv x.1 y.1 x.2 y.2 hxy
  | refl x => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Inside a bond-free atom set, connectivity is equality. -/
theorem lgr_eq_of_same_of_no_bond {A : Finset M.Atom}
    (hno : ∀ x y : M.Atom, x ∈ A → y ∈ A → ¬ M.BondAdjacent x y)
    {a b : M.AtomIn A} (h : M.SameBondComponentWithin A a b) : a = b := by
  induction h with
  | rel x y hxy => exact absurd hxy (hno x.1 y.1 x.2 y.2)
  | refl x => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- A bond-free atom set is a forest: it has one component per atom. -/
theorem lgr_forest_of_no_bond (hbond : M.BondOrientationWellFormed)
    {A : Finset M.Atom}
    (hno : ∀ x y : M.Atom, x ∈ A → y ∈ A → ¬ M.BondAdjacent x y) :
    M.IsForestIn hbond A := by
  classical
  have hbonds : M.bondsWithin hbond A = ∅ := by
    ext bond
    simp only [Finset.notMem_empty, iff_false]
    intro hmem
    rw [M.mem_bondsWithin] at hmem
    exact hno _ _ hmem.1 hmem.2
      (Or.inl ⟨bond.1, hbond.parentVia_endpoints bond⟩)
  have hinj : Function.Injective
      (Quotient.mk (M.bondComponentSetoid A)) := by
    intro a b hab
    exact M.lgr_eq_of_same_of_no_bond hno
      ((M.bondComponentMk_eq_iff A a b).mp hab)
  have hbij : Function.Bijective
      (Quotient.mk (M.bondComponentSetoid A)) :=
    ⟨hinj, Quotient.mk_surjective⟩
  have hsub : Nat.card {x : M.Atom // x ∈ A} = A.card := by
    rw [Nat.card_eq_fintype_card]
    exact Fintype.card_coe A
  have hcard : M.bondComponentNumber A = A.card := by
    rw [M.b1213BondComponentNumber_eq A, ← hsub]
    exact Nat.card_congr (Equiv.ofBijective _ hbij).symm
  unfold IsForestIn recollisionNumber bondNumberWithin
  rw [hbonds, Finset.card_empty, hcard]
  omega

/-- A bond-free atom set has no cyclic component. -/
theorem lgr_cyclicComponentNumber_eq_zero_of_no_bond
    (hbond : M.BondOrientationWellFormed) {A : Finset M.Atom}
    (hno : ∀ x y : M.Atom, x ∈ A → y ∈ A → ¬ M.BondAdjacent x y) :
    M.cyclicComponentNumber hbond A = 0 := by
  classical
  unfold cyclicComponentNumber
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro c _
  refine M.not_isCyclic_of_isForestIn (M.lgr_forest_of_no_bond hbond ?_)
  intro x y hx hy
  exact hno x y (M.componentOfClass_subset A c hx)
    (M.componentOfClass_subset A c hy)

/-- The contrapositive of the counting invariant
`def128_sdiff_card_le_cyclicComponentNumber`: a deletion run that would have to
create more cyclic components than the target has is not a legal run of
Definition 12.8(1). -/
theorem lgr_not_reaches (hbond : M.BondOrientationWellFormed)
    {S T : Finset M.Atom}
    (hcount : M.cyclicComponentNumber hbond T <
      (S \ T).card + M.cyclicComponentNumber hbond S) :
    ¬ M.def128Reaches hbond S T := by
  intro h
  have hle := M.def128_sdiff_card_le_cyclicComponentNumber h
  omega

/-- A bond whose two endpoints are selected belongs to the selected bonds. -/
theorem lgr_mem_bondsWithin_of_parentVia (hbond : M.BondOrientationWellFormed)
    {A : Finset M.Atom} {x y : M.Atom} {d : M.Edge}
    (hd : M.ParentVia d x y) (hx : x ∈ A) (hy : y ∈ A) :
    (⟨d, hd.1⟩ : M.BondEdge) ∈ M.bondsWithin hbond A := by
  have h1 : hbond.parentAtom ⟨d, hd.1⟩ = x :=
    (hbond.eq_parentAtom_of_parentVia hd).symm
  have h2 : hbond.childAtom ⟨d, hd.1⟩ = y :=
    (hbond.eq_childAtom_of_parentVia hd).symm
  rw [M.mem_bondsWithin, h1, h2]
  exact ⟨hx, hy⟩

/-- **A connected selected set with at least as many bonds as atoms is
cyclic.**  Its circuit rank is `#bond - |A| + 1 >= 1`. -/
theorem lgr_isCyclic_of_card_le_bonds (hbond : M.BondOrientationWellFormed)
    {A : Finset M.Atom} {B : Finset M.BondEdge}
    (hB : B ⊆ M.bondsWithin hbond A) (hcard : A.card ≤ B.card)
    {x : M.Atom} (hx : x ∈ A) (hconn : M.lemma127IsConnectedIn A) :
    M.IsCyclic hbond A := by
  have hcomp : M.bondComponentNumber A = 1 :=
    M.lemma127_bondComponentNumber_eq_one hconn hx
  have hle := Finset.card_le_card hB
  unfold IsCyclic IsRecollisional recollisionNumber bondNumberWithin
  rw [hcomp]
  omega

/-- A selected set containing a cyclic subset is cyclic, by Remark 3.14's
monotonicity of the circuit rank. -/
theorem lgr_isCyclic_of_subset (hbond : M.BondOrientationWellFormed)
    {T A : Finset M.Atom} (hTA : T ⊆ A) (h : M.IsCyclic hbond T) :
    M.IsCyclic hbond A :=
  lt_of_lt_of_le h (M.def128_recollisionNumber_subset_le hbond hTA)

end RawIncidence

namespace LayerData

namespace Refinement

variable {M : RawIncidence} {data : LayerData M}

/-! ## Definition 12.8(1)'s legality condition on a refinement -/

/-- **The printed legality condition of Definition 12.8(1)**, printed page
137, verbatim:

> "Recall all the clusters (i.e. C-molecules) in `M_l'`.  We repeatedly delete
> O-atoms in `M_l'`, as long as each deletion disconnects two cyclic clusters
> `Q_j` (i.e. these two clusters belong to different components after
> deletion), until no more O-atoms can be deleted."

A `LayerData.Refinement` records only the finished deletion set, so it cannot
say by itself that the deletions were legal.  This predicate says that they
were: inside every original layer `M_l'`, the surviving atoms of that layer are
reachable from all of its atoms along the legal deletion steps
`RawIncidence.def128DeletionStep` of
`Boltzmann.Molecule.Cutting.Definition128`, whose `splits` field requires a strict increase of the ambient induced cyclic-component count. This is a surrogate criterion, not a proved equivalence with printed serial deletion.

The ambient set of each run is one original layer `data.atomsAt layer`, not the
whole molecule.  The print operates inside `M_l'`: it recalls "all the clusters
in `M_l'`", deletes "O-atoms in `M_l'`", and asks that the two cyclic clusters
"belong to different components after deletion" -- components of `M_l'`, since
that is the molecule the process is running on.  The components, and hence the
cyclic component count of the `splits` field, therefore have to be computed
inside the layer.  Proposition 12.9 then refines "any set of layers in `M`",
which is why the condition is imposed layer by layer and every layer, refined
or not, is covered: an unrefined layer loses no atom and is reached in zero
steps (`lgr_legal_of_deleted_eq_empty`).

The stopping clause "until no more O-atoms can be deleted"
(`RawIncidence.def128Terminal`) is NOT part of this predicate.  It is what
makes each component carry at most one cyclic cluster, which is used for
Proposition 12.9(2)-(3); the results below neither need it nor are weakened by
it, and the witness `LegalRefinement.Ten.Rf` of this file satisfies it anyway
(`LegalRefinement.Ten.terminal`). -/
def EachDeletionDisconnectsTwoCyclicClusters (R : data.Refinement)
    (hbond : M.BondOrientationWellFormed) : Prop :=
  ∀ layer : AtomLayer data.bounds,
    M.def128Reaches hbond (data.atomsAt layer) (R.survivingLayer layer)

/-- The surviving part of a layer is part of that layer. -/
theorem lgr_survivingLayer_subset_atomsAt (R : data.Refinement)
    (layer : AtomLayer data.bounds) :
    R.survivingLayer layer ⊆ data.atomsAt layer := by
  intro a ha
  rw [R.mem_survivingLayer] at ha
  exact (data.mem_atomsAt layer a).mpr ha.2

/-- The atoms of a layer that the refinement deletes. -/
theorem lgr_mem_sdiff_survivingLayer (R : data.Refinement) {a : M.Atom}
    (ha : a ∈ R.deleted) :
    a ∈ data.atomsAt (data.atomLayer a) \ R.survivingLayer (data.atomLayer a) := by
  refine Finset.mem_sdiff.mpr ⟨(data.mem_atomsAt _ a).mpr rfl, ?_⟩
  intro hcon
  exact ((R.mem_survivingLayer _ a).mp hcon).1 ha

/-- **The legality condition implies the `deleted_isOverlap` field of
`Refinement.WellFormed`**: a refinement that arose from legal deletions deleted
only O-atoms, because `def128DeletionStep.isOverlap` says each single deletion
did. -/
theorem lgr_deleted_isOverlap {R : data.Refinement}
    {hbond : M.BondOrientationWellFormed}
    (h : R.EachDeletionDisconnectsTwoCyclicClusters hbond) :
    ∀ a ∈ R.deleted, M.atomKind a = .O := by
  intro a ha
  exact M.def128_deleted_isOverlap (h (data.atomLayer a))
    a (R.lgr_mem_sdiff_survivingLayer ha)

/-- A refinement that deletes nothing is legal, in zero steps. -/
theorem lgr_legal_of_deleted_eq_empty (R : data.Refinement)
    (hbond : M.BondOrientationWellFormed) (h : R.deleted = ∅) :
    R.EachDeletionDisconnectsTwoCyclicClusters hbond := by
  intro layer
  have hEq : R.survivingLayer layer = data.atomsAt layer := by
    ext a
    rw [R.mem_survivingLayer, data.mem_atomsAt]
    constructor
    · exact fun hx => hx.2
    · intro hx
      refine ⟨?_, hx⟩
      rw [h]
      exact Finset.notMem_empty a
  rw [hEq]
  exact Relation.ReflTransGen.refl

end Refinement

end LayerData

namespace LegalRefinement

namespace Line3

open Boltzmann.Molecule

/-! ## The three-atom witness molecule

One particle line carrying, bottom to top, the atoms `nLo` (C), `oMid` (O) and
`nHi` (C), joined by two bonds; each of the three atoms carries a second
particle line made of one bottom and one top free end, so the molecule has no
cycle at all.  Deleting the interior O-atom `oMid` disconnects `nLo` from `nHi`
and disconnects no cyclic cluster whatsoever. -/

/-- Edge index to particle-line index. -/
def lineIdx (n : ℕ) : Fin 4 :=
  if n < 4 then 0 else if n < 6 then 1 else if n < 8 then 2 else 3

/-- Port index to edge index. -/
def peIdx (p : ℕ) : Fin 10 :=
  if p = 0 then 0 else if p = 1 then 4 else if p = 2 then 1
  else if p = 3 then 5 else if p = 4 then 1 else if p = 5 then 6
  else if p = 6 then 2 else if p = 7 then 7 else if p = 8 then 2
  else if p = 9 then 8 else if p = 10 then 3 else 9

/-- The three-atom molecule. -/
def CX : RawIncidence where
  atomCount := 3
  edgeCount := 10
  portCount := 12
  lineCount := 4
  linkCount := 0
  atomKind a := if a.val.val = 1 then .O else .C
  edgeForm e := if e.val.val = 1 ∨ e.val.val = 2 then .bond
    else .nonemptyEnd .free
  portEdge p := ⟨peIdx p.val.val⟩
  portAtom p := ⟨⟨p.val.val / 4, by have := p.val.isLt; omega⟩⟩
  portSide p := if p.val.val % 4 < 2 then .bottom else .top
  lineOfEdge e := ⟨lineIdx e.val.val⟩

/-- The lower atom of the particle line. -/
def nLo : CX.Atom := ⟨⟨0, by change 0 < 3; omega⟩⟩
/-- The interior O-atom of the particle line. -/
def oMid : CX.Atom := ⟨⟨1, by change 1 < 3; omega⟩⟩
/-- The upper atom of the particle line. -/
def nHi : CX.Atom := ⟨⟨2, by change 2 < 3; omega⟩⟩

theorem oMid_isO : CX.atomKind oMid = .O := rfl

/-- The bottom end of `l0`. -/
def e0 : CX.Edge := ⟨⟨0, by change 0 < 10; omega⟩⟩
/-- The lower bond. -/
def e1 : CX.Edge := ⟨⟨1, by change 1 < 10; omega⟩⟩
/-- The upper bond. -/
def e2 : CX.Edge := ⟨⟨2, by change 2 < 10; omega⟩⟩
/-- The top end of `l0`. -/
def e3 : CX.Edge := ⟨⟨3, by change 3 < 10; omega⟩⟩
/-- The bottom end of `l1`. -/
def e4 : CX.Edge := ⟨⟨4, by change 4 < 10; omega⟩⟩
/-- The top end of `l1`. -/
def e5 : CX.Edge := ⟨⟨5, by change 5 < 10; omega⟩⟩
/-- The bottom end of `l2`. -/
def e6 : CX.Edge := ⟨⟨6, by change 6 < 10; omega⟩⟩
/-- The top end of `l2`. -/
def e7 : CX.Edge := ⟨⟨7, by change 7 < 10; omega⟩⟩
/-- The bottom end of `l3`. -/
def e8 : CX.Edge := ⟨⟨8, by change 8 < 10; omega⟩⟩
/-- The top end of `l3`. -/
def e9 : CX.Edge := ⟨⟨9, by change 9 < 10; omega⟩⟩

/-- The particle line carrying all three atoms. -/
def l0 : CX.Line := ⟨⟨0, by change 0 < 4; omega⟩⟩
/-- The second line through `nLo`. -/
def l1 : CX.Line := ⟨⟨1, by change 1 < 4; omega⟩⟩
/-- The second line through `oMid`. -/
def l2 : CX.Line := ⟨⟨2, by change 2 < 4; omega⟩⟩
/-- The second line through `nHi`. -/
def l3 : CX.Line := ⟨⟨3, by change 3 < 4; omega⟩⟩

/-- A port by its index. -/
def pt (k : ℕ) (h : k < 12) : CX.Port := ⟨⟨k, h⟩⟩

theorem twoTop : CX.AtomsHaveTwoTopPorts := by intro a; revert a; decide

theorem twoBottom : CX.AtomsHaveTwoBottomPorts := by intro a; revert a; decide

theorem bondOrient : CX.BondOrientationWellFormed := by
  constructor <;> (intro e he) <;> revert he <;> (rcases e with ⟨e⟩) <;>
    (fin_cases e) <;> decide

theorem lineEnds : CX.LineEndWellFormed := by constructor <;> decide

theorem serial_nLo : CX.SerialAt nLo e0 e1 :=
  ⟨(CX.edgeAtAtomOnSide_iff _ _ _).mpr ⟨pt 0 (by omega), rfl, rfl, rfl⟩,
    (CX.edgeAtAtomOnSide_iff _ _ _).mpr ⟨pt 2 (by omega), rfl, rfl, rfl⟩, rfl⟩

theorem serial_oMid : CX.SerialAt oMid e1 e2 :=
  ⟨(CX.edgeAtAtomOnSide_iff _ _ _).mpr ⟨pt 4 (by omega), rfl, rfl, rfl⟩,
    (CX.edgeAtAtomOnSide_iff _ _ _).mpr ⟨pt 6 (by omega), rfl, rfl, rfl⟩, rfl⟩

theorem serial_nHi : CX.SerialAt nHi e2 e3 :=
  ⟨(CX.edgeAtAtomOnSide_iff _ _ _).mpr ⟨pt 8 (by omega), rfl, rfl, rfl⟩,
    (CX.edgeAtAtomOnSide_iff _ _ _).mpr ⟨pt 10 (by omega), rfl, rfl, rfl⟩, rfl⟩

theorem serial_nLo_side : CX.SerialAt nLo e4 e5 :=
  ⟨(CX.edgeAtAtomOnSide_iff _ _ _).mpr ⟨pt 1 (by omega), rfl, rfl, rfl⟩,
    (CX.edgeAtAtomOnSide_iff _ _ _).mpr ⟨pt 3 (by omega), rfl, rfl, rfl⟩, rfl⟩

theorem serial_oMid_side : CX.SerialAt oMid e6 e7 :=
  ⟨(CX.edgeAtAtomOnSide_iff _ _ _).mpr ⟨pt 5 (by omega), rfl, rfl, rfl⟩,
    (CX.edgeAtAtomOnSide_iff _ _ _).mpr ⟨pt 7 (by omega), rfl, rfl, rfl⟩, rfl⟩

theorem serial_nHi_side : CX.SerialAt nHi e8 e9 :=
  ⟨(CX.edgeAtAtomOnSide_iff _ _ _).mpr ⟨pt 9 (by omega), rfl, rfl, rfl⟩,
    (CX.edgeAtAtomOnSide_iff _ _ _).mpr ⟨pt 11 (by omega), rfl, rfl, rfl⟩, rfl⟩

/-- The lower bond: `oMid` is the parent of `nLo`. -/
theorem pv_e1 : CX.ParentVia e1 oMid nLo :=
  ⟨rfl, (CX.edgeAtAtomOnSide_iff _ _ _).mpr ⟨pt 4 (by omega), rfl, rfl, rfl⟩,
    (CX.edgeAtAtomOnSide_iff _ _ _).mpr ⟨pt 2 (by omega), rfl, rfl, rfl⟩⟩

/-- The upper bond: `nHi` is the parent of `oMid`. -/
theorem pv_e2 : CX.ParentVia e2 nHi oMid :=
  ⟨rfl, (CX.edgeAtAtomOnSide_iff _ _ _).mpr ⟨pt 8 (by omega), rfl, rfl, rfl⟩,
    (CX.edgeAtAtomOnSide_iff _ _ _).mpr ⟨pt 6 (by omega), rfl, rfl, rfl⟩⟩

theorem bottom_l0 : (lineEnds.bottomEndOf l0).1 = e0 :=
  congrArg Subtype.val (lineEnds.bottomEndOf_lineOfEdge
    ⟨e0, by change e0 ∈ CX.bottomEndEdges; decide⟩)
theorem top_l0 : (lineEnds.topEndOf l0).1 = e3 :=
  congrArg Subtype.val (lineEnds.topEndOf_lineOfEdge
    ⟨e3, by change e3 ∈ CX.topEndEdges; decide⟩)
theorem bottom_l1 : (lineEnds.bottomEndOf l1).1 = e4 :=
  congrArg Subtype.val (lineEnds.bottomEndOf_lineOfEdge
    ⟨e4, by change e4 ∈ CX.bottomEndEdges; decide⟩)
theorem top_l1 : (lineEnds.topEndOf l1).1 = e5 :=
  congrArg Subtype.val (lineEnds.topEndOf_lineOfEdge
    ⟨e5, by change e5 ∈ CX.topEndEdges; decide⟩)
theorem bottom_l2 : (lineEnds.bottomEndOf l2).1 = e6 :=
  congrArg Subtype.val (lineEnds.bottomEndOf_lineOfEdge
    ⟨e6, by change e6 ∈ CX.bottomEndEdges; decide⟩)
theorem top_l2 : (lineEnds.topEndOf l2).1 = e7 :=
  congrArg Subtype.val (lineEnds.topEndOf_lineOfEdge
    ⟨e7, by change e7 ∈ CX.topEndEdges; decide⟩)
theorem bottom_l3 : (lineEnds.bottomEndOf l3).1 = e8 :=
  congrArg Subtype.val (lineEnds.bottomEndOf_lineOfEdge
    ⟨e8, by change e8 ∈ CX.bottomEndEdges; decide⟩)
theorem top_l3 : (lineEnds.topEndOf l3).1 = e9 :=
  congrArg Subtype.val (lineEnds.topEndOf_lineOfEdge
    ⟨e9, by change e9 ∈ CX.topEndEdges; decide⟩)

theorem all_lines (line : CX.Line) :
    line = l0 ∨ line = l1 ∨ line = l2 ∨ line = l3 := by revert line; decide

/-- **The three-atom witness is a molecule.** -/
theorem linePath : CX.LinePathWellFormed where
  bondOrientation := bondOrient
  nonemptyEndArity := by
    intro e status he
    revert he; rcases e with ⟨e⟩; fin_cases e <;> cases status <;> decide
  emptyEndArity := by
    intro e he
    revert he; rcases e with ⟨e⟩; fin_cases e <;> decide
  lineEnds := lineEnds
  formsPath := by
    intro line
    rcases all_lines line with rfl | rfl | rfl | rfl
    · unfold RawIncidence.FormsOrientedLinePath
      rw [bottom_l0, top_l0]
      exact Or.inr ⟨by decide, by decide, nLo,
        .step serial_nLo pv_e1 (.step serial_oMid pv_e2 (.finish serial_nHi)),
        by decide, by decide, by decide⟩
    · unfold RawIncidence.FormsOrientedLinePath
      rw [bottom_l1, top_l1]
      exact Or.inr ⟨by decide, by decide, nLo, .finish serial_nLo_side,
        by decide, by decide, by decide⟩
    · unfold RawIncidence.FormsOrientedLinePath
      rw [bottom_l2, top_l2]
      exact Or.inr ⟨by decide, by decide, oMid, .finish serial_oMid_side,
        by decide, by decide, by decide⟩
    · unfold RawIncidence.FormsOrientedLinePath
      rw [bottom_l3, top_l3]
      exact Or.inr ⟨by decide, by decide, nHi, .finish serial_nHi_side,
        by decide, by decide, by decide⟩

/-! ## Bond adjacency, the layer data, and the refinement -/

/-- Decidable spelling of `RawIncidence.ParentVia` for the witness. -/
def PV (e : CX.Edge) (x y : CX.Atom) : Prop :=
  CX.edgeForm e = .bond ∧
    (∃ p : CX.Port,
      CX.portAtom p = x ∧ CX.portSide p = .bottom ∧ CX.portEdge p = e) ∧
    (∃ p : CX.Port,
      CX.portAtom p = y ∧ CX.portSide p = .top ∧ CX.portEdge p = e)

instance decidablePV (e : CX.Edge) (x y : CX.Atom) : Decidable (PV e x y) := by
  unfold PV; infer_instance

theorem parentVia_iff (e : CX.Edge) (x y : CX.Atom) :
    CX.ParentVia e x y ↔ PV e x y := by
  unfold RawIncidence.ParentVia PV
  rw [CX.edgeAtAtomOnSide_iff, CX.edgeAtAtomOnSide_iff]

theorem bondAdj_iff (x y : CX.Atom) :
    CX.BondAdjacent x y ↔
      (∃ e : CX.Edge, PV e x y) ∨ (∃ e : CX.Edge, PV e y x) := by
  unfold RawIncidence.BondAdjacent RawIncidence.Parent
  constructor
  · rintro (⟨e, h⟩ | ⟨e, h⟩)
    · exact Or.inl ⟨e, (parentVia_iff _ _ _).mp h⟩
    · exact Or.inr ⟨e, (parentVia_iff _ _ _).mp h⟩
  · rintro (⟨e, h⟩ | ⟨e, h⟩)
    · exact Or.inl ⟨e, (parentVia_iff _ _ _).mpr h⟩
    · exact Or.inr ⟨e, (parentVia_iff _ _ _).mpr h⟩

/-- **No two atoms off the O-atom are bond adjacent**: the interior O-atom
carries the only two bonds, so deleting it leaves nothing joined.  This is the
missing replacement bond of Definition 8.1 in the surviving-atom model. -/
theorem no_bond_off_oMid : ∀ x y : CX.Atom, x ≠ oMid → y ≠ oMid →
    ¬ CX.BondAdjacent x y := by
  have key : ∀ x y : CX.Atom, x ≠ oMid → y ≠ oMid →
      ¬ ((∃ e : CX.Edge, PV e x y) ∨ (∃ e : CX.Edge, PV e y x)) := by decide
  intro x y hx hy h
  exact key x y hx hy ((bondAdj_iff x y).mp h)

/-- Layer bounds wide enough to carry the single physical layer used. -/
def bnd : LayerBounds := ⟨0, 3, by omega⟩

/-- The layer that lines start in. -/
def L0 : AtomLayer bnd := ⟨0, by decide⟩

/-- The single physical layer holding all three atoms. -/
def LL : AtomLayer bnd := ⟨2, by decide⟩

/-- All three atoms sit in one original layer. -/
def dta : LayerData CX where
  bounds := bnd
  atomLayer _ := LL
  startLayer _ := L0
  finishLayer _ := .rootSentinel

theorem dtaWF : dta.WellFormed where
  parentLayersMonotone := fun _ _ _ => Nat.le_refl _
  atomsWithinLifespans := fun _ _ _ => ⟨Nat.zero_le _, trivial⟩

/-- The refinement that deletes the interior O-atom of the particle line and
refines nothing further. -/
def Rf : dta.Refinement where
  deleted := {oMid}
  index _ := 0

theorem mem_surv (a : CX.Atom) : a ∈ Rf.survivors ↔ a ≠ oMid := by
  rw [LayerData.Refinement.mem_survivors]
  change a ∉ ({oMid} : Finset CX.Atom) ↔ a ≠ oMid
  simp

theorem nLo_mem : nLo ∈ Rf.survivors := (mem_surv nLo).mpr (by decide)
theorem nHi_mem : nHi ∈ Rf.survivors := (mem_surv nHi).mpr (by decide)

theorem hno_surv : ∀ x y : CX.Atom, x ∈ Rf.survivors → y ∈ Rf.survivors →
    ¬ CX.BondAdjacent x y :=
  fun x y hx hy =>
    no_bond_off_oMid x y ((mem_surv x).mp hx) ((mem_surv y).mp hy)

theorem hno_sub {A : Finset CX.Atom} (hA : A ⊆ Rf.survivors) :
    ∀ x y : CX.Atom, x ∈ A → y ∈ A → ¬ CX.BondAdjacent x y :=
  fun x y hx hy => hno_surv x y (hA hx) (hA hy)

theorem survivingLayer_subset (layer : AtomLayer dta.bounds) :
    Rf.survivingLayer layer ⊆ Rf.survivors := Finset.filter_subset _ _

theorem atomsAtThin_subset (zeta : ThinLayer dta.bounds) :
    Rf.atomsAtThin zeta ⊆ Rf.survivors := Finset.filter_subset _ _

/-- **The refinement is well formed**, for every `Gamma`: it deletes only
O-atoms, uses only the thin index `0`, and every set it produces is a forest,
the molecule having no bond at all among the survivors. -/
theorem RfWF (gamma : ℕ) : Rf.WellFormed bondOrient gamma where
  deleted_isOverlap := by decide
  index_le := fun _ => Nat.zero_le _
  index_eq_zero_iff := by
    intro layer a ha
    refine iff_of_true rfl ?_
    refine (CX.isForestIn_iff_not_isCyclic bondOrient _).mp
      (CX.lgr_forest_of_no_bond bondOrient (hno_sub ?_))
    exact fun b hb => survivingLayer_subset layer
      (CX.componentOfAtomIn_subset _ ⟨a, ha⟩ hb)
  forest := fun zeta =>
    CX.lgr_forest_of_no_bond bondOrient (hno_sub (atomsAtThin_subset zeta))
  parent_index_le := fun _ _ _ _ _ _ => Nat.le_refl 0

/-- The witness has no fixed end, so it is a full molecule. -/
theorem isFull : CX.IsFull := by
  change CX.fixedEndEdges = ∅
  decide

/-- The witness is regular in the sense of Definition 8.2. -/
theorem isRegular : CX.IsRegular := CX.isRegular_of_isFull isFull

theorem deleted_nonempty : Rf.deleted.Nonempty := ⟨oMid, by decide⟩

/-! ## This well-formed refinement is NOT legal -/

theorem atomsAt_eq : dta.atomsAt LL = (Finset.univ : Finset CX.Atom) := by
  ext a
  simp only [Finset.mem_univ, iff_true, LayerData.atomsAt, Finset.mem_filter]
  exact ⟨CX.mem_atomFinset a, rfl⟩

theorem survivingLayer_eq : Rf.survivingLayer LL = Rf.survivors := by
  ext a
  rw [Rf.mem_survivingLayer, LayerData.Refinement.mem_survivors]
  exact ⟨fun h => h.1, fun h => ⟨h, rfl⟩⟩

theorem sdiff_card :
    ((Finset.univ : Finset CX.Atom) \ Rf.survivors).card = 1 := by
  have hEq : (Finset.univ : Finset CX.Atom) \ Rf.survivors = {oMid} := by
    ext a
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, mem_surv, not_not,
      Finset.mem_singleton]
  rw [hEq]
  exact Finset.card_singleton oMid

/-- The survivors carry no cyclic component at all: the molecule has no cycle. -/
theorem cyc_surv_zero :
    CX.cyclicComponentNumber bondOrient Rf.survivors = 0 :=
  CX.lgr_cyclicComponentNumber_eq_zero_of_no_bond bondOrient hno_surv

/-- The deletion is not reachable by legal steps: it would have to create a
cyclic component, and there is none. -/
theorem not_reaches : ¬ CX.def128Reaches bondOrient
    (Finset.univ : Finset CX.Atom) Rf.survivors := by
  refine CX.lgr_not_reaches bondOrient ?_
  rw [cyc_surv_zero, sdiff_card]
  omega

/-- **THE PREDICATE IS A REAL RESTRICTION.**  This refinement satisfies
`LayerData.Refinement.WellFormed` for every `Gamma` (`RfWF`) but FAILS the
printed legality condition of Definition 12.8(1): its single deletion
disconnects no two cyclic clusters, since the molecule has no cycle. -/
theorem not_legal : ¬ Rf.EachDeletionDisconnectsTwoCyclicClusters bondOrient := by
  intro h
  have hL := h LL
  rw [atomsAt_eq, survivingLayer_eq] at hL
  exact not_reaches hL

/-- The whole-molecule reading of the ambient set is refuted too. -/
theorem not_legal_global :
    ¬ CX.def128Reaches bondOrient CX.atomFinset Rf.survivors := not_reaches

/-! ## ... and it is exactly the refinement that breaks Remark 10.5(i) -/

/-- The component of the lower atom after the deletion. -/
noncomputable def cLo : CX.BondComponent Rf.survivors :=
  CX.atomBondComponent Rf.survivors ⟨nLo, nLo_mem⟩

/-- The component of the upper atom after the deletion. -/
noncomputable def cHi : CX.BondComponent Rf.survivors :=
  CX.atomBondComponent Rf.survivors ⟨nHi, nHi_mem⟩

theorem cLo_ne_cHi : cLo ≠ cHi := by
  intro h
  have hsame := (CX.bondComponentMk_eq_iff Rf.survivors _ _).mp h
  have hEq := congrArg Subtype.val
    (CX.lgr_eq_of_same_of_no_bond hno_surv hsame)
  exact absurd hEq (by decide)

theorem onLine_nLo : CX.AtomOnLine nLo l0 := ⟨pt 0 (by omega), rfl, rfl⟩

theorem onLine_nHi : CX.AtomOnLine nHi l0 := ⟨pt 10 (by omega), rfl, rfl⟩

theorem meets_cLo :
    CX.LineIntersectsAtomSet (CX.componentOfClass Rf.survivors cLo) l0 :=
  ⟨nLo, (CX.mem_componentOfClass _ _ _).mpr ⟨nLo_mem, rfl⟩, onLine_nLo⟩

theorem meets_cHi :
    CX.LineIntersectsAtomSet (CX.componentOfClass Rf.survivors cHi) l0 :=
  ⟨nHi, (CX.mem_componentOfClass _ _ _).mpr ⟨nHi_mem, rfl⟩, onLine_nHi⟩

/-- Remark 10.5(i) is false for the survivors of this ILLEGAL refinement: the
line `l0` meets the components of `nLo` and of `nHi`, which are different.
So the printed legality condition does exclude this counterexample -- and the
`Ten` witness below shows that excluding it is not enough. -/
theorem remark105_false : ¬ CX.b1213Remark105 Rf.survivors :=
  fun h => cLo_ne_cHi (h l0 cLo cHi meets_cLo meets_cHi)


/-! ### Printed Proposition 10.4(2) for this witness

`RawIncidence.NoTwoOvSegments` of `Boltzmann/Molecule/Cutting/CutSingle.lean`
is printed Proposition 10.4(2), "no two atoms can be connected by two
different ov-segments".  Proving it here closes the obvious escape: the
witness is not evading Remark 10.5(i) by violating a printed structural fact
about molecules. -/

instance instDecEAAOS (a : CX.Atom) (side : Side) (e : CX.Edge) :
    Decidable (CX.EdgeAtAtomOnSide a side e) := by
  unfold RawIncidence.EdgeAtAtomOnSide; infer_instance
instance instDecSerial (a : CX.Atom) (b t : CX.Edge) :
    Decidable (CX.SerialAt a b t) := by
  unfold RawIncidence.SerialAt; infer_instance
instance instDecONext (e f : CX.Edge) : Decidable (CX.OSerialNext e f) := by
  unfold RawIncidence.OSerialNext; infer_instance
instance instDecOAdj (e f : CX.Edge) : Decidable (CX.OSerialAdjacent e f) := by
  unfold RawIncidence.OSerialAdjacent; infer_instance

/-- Segment identifier: merges e2 with e1 and e7 with e6. -/
def segId (e : CX.Edge) : ℕ :=
  if e.val.val = 2 then 1 else if e.val.val = 7 then 6 else e.val.val

theorem step_invariant : ∀ e f : CX.Edge,
    CX.OSerialAdjacent e f → segId e = segId f := by decide

theorem same_invariant : ∀ e f : CX.Edge,
    CX.SameMaximalOvSegment e f → segId e = segId f := by
  intro e f h
  induction h with
  | refl => rfl
  | tail _ hstep ih => exact ih.trans (step_invariant _ _ hstep)

theorem same_of_segId : ∀ e f : CX.Edge, segId e = segId f →
    CX.SameMaximalOvSegment e f := by
  have key : ∀ e f : CX.Edge, segId e = segId f →
      e = f ∨ CX.OSerialAdjacent e f := by decide
  intro e f h
  rcases key e f h with h' | h'
  · exact h' ▸ Relation.ReflTransGen.refl
  · exact Relation.ReflTransGen.single h'

def segAt (a : CX.Atom) : Finset ℕ :=
  ((Finset.univ : Finset CX.Port).filter fun p => CX.portAtom p = a).image
    fun p => segId (CX.portEdge p)

theorem segId_mem_segAt (e : CX.Edge) (a : CX.Atom)
    (h : a ∈ CX.segmentAtoms e) : segId e ∈ segAt a := by
  obtain ⟨p, hp, hsame⟩ := (CX.mem_segmentAtoms e a).mp h
  refine Finset.mem_image.mpr ⟨p, ?_, (same_invariant _ _ hsame).symm⟩
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ p, hp⟩

/-- **Printed Proposition 10.4(2) holds for the `Line3` witness molecule.** -/
theorem noTwoOvSegments : CX.NoTwoOvSegments := by
  intro a b hab e f hae hbe haf hbf
  refine same_of_segId e f ?_
  have key : ∀ x y : CX.Atom, x ≠ y →
      ∀ s ∈ segAt x, s ∈ segAt y → ∀ t ∈ segAt x, t ∈ segAt y → s = t := by
    decide
  exact key a b hab (segId e) (segId_mem_segAt e a hae) (segId_mem_segAt e b hbe)
    (segId f) (segId_mem_segAt f a haf) (segId_mem_segAt f b hbf)

end Line3

namespace Ten

open Boltzmann.Molecule

/-! ## The ten-atom witness molecule

Three cyclic triangles, each a triangle of C-atoms, joined by ONE O-atom `ov`:

* the lower triangle `a1, b1, c1`, attached to `ov` from below along the long
  particle line `lP` (bond `f3` from `c1` up to `ov`);
* the upper triangle `a2, b2, c2`, attached to `ov` from above along the SAME
  line `lP` (bond `f4` from `ov` up to `a2`);
* the side triangle `a3, b3, c3`, attached to `ov` from below along the OTHER
  particle line `lQ` through `ov` (bond `f5` from `c3` up to `ov`), whose
  fourth edge at `ov` is a free end.

The cycles are triangles, not double bonds, so printed Proposition 10.4(2)
("no two atoms can be connected by two different ov-segments", printed page 96)
is respected; no O-atom lies on a cycle, so printed Proposition 10.4(3) is
respected as well; and the cluster graph is the two-node graph with clusters A and B joined by the O-atom edge, a tree.

This is the configuration of printed Figure 18 and of Definition 12.8(1): an
O-atom joining cyclic clusters, whose deletion separates them.  It is designed
so that the deletion of `ov` disconnects two cyclic clusters EVEN WHEN the two
replacement bonds of printed Definition 8.1(1) are taken into account -- see
`splits_even_with_replacement_bonds` below -- while in the surviving-atom model
of `LayerData.Refinement` it also severs the line `lP`, on which `c1` and `a2`
both survive. -/

/-- Edge index to particle-line index.  Bonds are `0`-`11`, free ends
`12`-`27`. -/
def lineIdx (n : ℕ) : Fin 8 :=
  if n = 0 then 0 else
  if n = 1 then 0 else
  if n = 2 then 2 else
  if n = 3 then 0 else
  if n = 4 then 0 else
  if n = 5 then 1 else
  if n = 6 then 0 else
  if n = 7 then 0 else
  if n = 8 then 4 else
  if n = 9 then 1 else
  if n = 10 then 1 else
  if n = 11 then 6 else
  if n = 12 then 0 else
  if n = 13 then 0 else
  if n = 14 then 1 else
  if n = 15 then 1 else
  if n = 16 then 2 else
  if n = 17 then 2 else
  if n = 18 then 3 else
  if n = 19 then 3 else
  if n = 20 then 4 else
  if n = 21 then 4 else
  if n = 22 then 5 else
  if n = 23 then 5 else
  if n = 24 then 6 else
  if n = 25 then 6 else
  if n = 26 then 7 else
  7

/-- Port index to edge index. -/
def peIdx (n : ℕ) : Fin 28 :=
  if n = 0 then 12 else
  if n = 1 then 16 else
  if n = 2 then 0 else
  if n = 3 then 2 else
  if n = 4 then 0 else
  if n = 5 then 18 else
  if n = 6 then 1 else
  if n = 7 then 19 else
  if n = 8 then 1 else
  if n = 9 then 2 else
  if n = 10 then 3 else
  if n = 11 then 17 else
  if n = 12 then 3 else
  if n = 13 then 5 else
  if n = 14 then 4 else
  if n = 15 then 15 else
  if n = 16 then 4 else
  if n = 17 then 20 else
  if n = 18 then 6 else
  if n = 19 then 8 else
  if n = 20 then 6 else
  if n = 21 then 22 else
  if n = 22 then 7 else
  if n = 23 then 23 else
  if n = 24 then 7 else
  if n = 25 then 8 else
  if n = 26 then 13 else
  if n = 27 then 21 else
  if n = 28 then 14 else
  if n = 29 then 24 else
  if n = 30 then 9 else
  if n = 31 then 11 else
  if n = 32 then 9 else
  if n = 33 then 26 else
  if n = 34 then 10 else
  if n = 35 then 27 else
  if n = 36 then 10 else
  if n = 37 then 11 else
  if n = 38 then 5 else
  25

/-- The ten-atom witness molecule. -/
def MOL2 : RawIncidence where
  atomCount := 10
  edgeCount := 28
  portCount := 40
  lineCount := 8
  linkCount := 0
  atomKind a := if a.val.val = 3 then .O else .C
  edgeForm e := if e.val.val < 12 then .bond else .nonemptyEnd .free
  portEdge p := ⟨peIdx p.val.val⟩
  portAtom p := ⟨⟨p.val.val / 4, by have := p.val.isLt; omega⟩⟩
  portSide p := if p.val.val % 4 < 2 then .bottom else .top
  lineOfEdge e := ⟨lineIdx e.val.val⟩

/-- The bottom atom of the lower triangle. -/
def a1 : MOL2.Atom := ⟨⟨0, by change 0 < 10; omega⟩⟩
/-- The middle atom of the lower triangle. -/
def b1 : MOL2.Atom := ⟨⟨1, by change 1 < 10; omega⟩⟩
/-- The top atom of the lower triangle, bonded to the O-atom. -/
def c1 : MOL2.Atom := ⟨⟨2, by change 2 < 10; omega⟩⟩
/-- The O-atom joining the three cyclic triangles. -/
def ov : MOL2.Atom := ⟨⟨3, by change 3 < 10; omega⟩⟩
/-- The bottom atom of the upper triangle, bonded to the O-atom. -/
def a2 : MOL2.Atom := ⟨⟨4, by change 4 < 10; omega⟩⟩
/-- The middle atom of the upper triangle. -/
def b2 : MOL2.Atom := ⟨⟨5, by change 5 < 10; omega⟩⟩
/-- The top atom of the upper triangle. -/
def c2 : MOL2.Atom := ⟨⟨6, by change 6 < 10; omega⟩⟩
/-- The bottom atom of the side triangle. -/
def a3 : MOL2.Atom := ⟨⟨7, by change 7 < 10; omega⟩⟩
/-- The middle atom of the side triangle. -/
def b3 : MOL2.Atom := ⟨⟨8, by change 8 < 10; omega⟩⟩
/-- The top atom of the side triangle, bonded to the O-atom. -/
def c3 : MOL2.Atom := ⟨⟨9, by change 9 < 10; omega⟩⟩

theorem ov_isO : MOL2.atomKind ov = .O := rfl

/-- Bond `a1`-`b1` of the lower triangle, on line `lP`. -/
def f0 : MOL2.Edge := ⟨⟨0, by change 0 < 28; omega⟩⟩
/-- Bond `b1`-`c1` of the lower triangle, on line `lP`. -/
def f1 : MOL2.Edge := ⟨⟨1, by change 1 < 28; omega⟩⟩
/-- Bond `a1`-`c1` of the lower triangle, on line `lL1`. -/
def f2 : MOL2.Edge := ⟨⟨2, by change 2 < 28; omega⟩⟩
/-- Bond `c1`-`ov`, on line `lP`. -/
def f3 : MOL2.Edge := ⟨⟨3, by change 3 < 28; omega⟩⟩
/-- Bond `ov`-`a2`, on line `lP`. -/
def f4 : MOL2.Edge := ⟨⟨4, by change 4 < 28; omega⟩⟩
/-- Bond `c3`-`ov`, on line `lQ`. -/
def f5 : MOL2.Edge := ⟨⟨5, by change 5 < 28; omega⟩⟩
/-- Bond `a2`-`b2` of the upper triangle, on line `lP`. -/
def f6 : MOL2.Edge := ⟨⟨6, by change 6 < 28; omega⟩⟩
/-- Bond `b2`-`c2` of the upper triangle, on line `lP`. -/
def f7 : MOL2.Edge := ⟨⟨7, by change 7 < 28; omega⟩⟩
/-- Bond `a2`-`c2` of the upper triangle, on line `lL3`. -/
def f8 : MOL2.Edge := ⟨⟨8, by change 8 < 28; omega⟩⟩
/-- Bond `a3`-`b3` of the side triangle, on line `lQ`. -/
def f9 : MOL2.Edge := ⟨⟨9, by change 9 < 28; omega⟩⟩
/-- Bond `b3`-`c3` of the side triangle, on line `lQ`. -/
def f10 : MOL2.Edge := ⟨⟨10, by change 10 < 28; omega⟩⟩
/-- Bond `a3`-`c3` of the side triangle, on line `lL5`. -/
def f11 : MOL2.Edge := ⟨⟨11, by change 11 < 28; omega⟩⟩
/-- The bottom end of `lP`. -/
def f12 : MOL2.Edge := ⟨⟨12, by change 12 < 28; omega⟩⟩
/-- The top end of `lP`. -/
def f13 : MOL2.Edge := ⟨⟨13, by change 13 < 28; omega⟩⟩
/-- The bottom end of `lQ`. -/
def f14 : MOL2.Edge := ⟨⟨14, by change 14 < 28; omega⟩⟩
/-- The top end of `lQ`, a free end at the O-atom. -/
def f15 : MOL2.Edge := ⟨⟨15, by change 15 < 28; omega⟩⟩
/-- The bottom end of `lL1`. -/
def f16 : MOL2.Edge := ⟨⟨16, by change 16 < 28; omega⟩⟩
/-- The top end of `lL1`. -/
def f17 : MOL2.Edge := ⟨⟨17, by change 17 < 28; omega⟩⟩
/-- The bottom end of `lL2`. -/
def f18 : MOL2.Edge := ⟨⟨18, by change 18 < 28; omega⟩⟩
/-- The top end of `lL2`. -/
def f19 : MOL2.Edge := ⟨⟨19, by change 19 < 28; omega⟩⟩
/-- The bottom end of `lL3`. -/
def f20 : MOL2.Edge := ⟨⟨20, by change 20 < 28; omega⟩⟩
/-- The top end of `lL3`. -/
def f21 : MOL2.Edge := ⟨⟨21, by change 21 < 28; omega⟩⟩
/-- The bottom end of `lL4`. -/
def f22 : MOL2.Edge := ⟨⟨22, by change 22 < 28; omega⟩⟩
/-- The top end of `lL4`. -/
def f23 : MOL2.Edge := ⟨⟨23, by change 23 < 28; omega⟩⟩
/-- The bottom end of `lL5`. -/
def f24 : MOL2.Edge := ⟨⟨24, by change 24 < 28; omega⟩⟩
/-- The top end of `lL5`. -/
def f25 : MOL2.Edge := ⟨⟨25, by change 25 < 28; omega⟩⟩
/-- The bottom end of `lL6`. -/
def f26 : MOL2.Edge := ⟨⟨26, by change 26 < 28; omega⟩⟩
/-- The top end of `lL6`. -/
def f27 : MOL2.Edge := ⟨⟨27, by change 27 < 28; omega⟩⟩

/-- The long particle line through the lower triangle, the O-atom and the upper triangle. -/
def lP : MOL2.Line := ⟨⟨0, by change 0 < 8; omega⟩⟩
/-- The second particle line through the O-atom, carrying the side triangle. -/
def lQ : MOL2.Line := ⟨⟨1, by change 1 < 8; omega⟩⟩
/-- The second line of the lower triangle. -/
def lL1 : MOL2.Line := ⟨⟨2, by change 2 < 8; omega⟩⟩
/-- The third line of the lower triangle. -/
def lL2 : MOL2.Line := ⟨⟨3, by change 3 < 8; omega⟩⟩
/-- The second line of the upper triangle. -/
def lL3 : MOL2.Line := ⟨⟨4, by change 4 < 8; omega⟩⟩
/-- The third line of the upper triangle. -/
def lL4 : MOL2.Line := ⟨⟨5, by change 5 < 8; omega⟩⟩
/-- The second line of the side triangle. -/
def lL5 : MOL2.Line := ⟨⟨6, by change 6 < 8; omega⟩⟩
/-- The third line of the side triangle. -/
def lL6 : MOL2.Line := ⟨⟨7, by change 7 < 8; omega⟩⟩

/-- A port by its index. -/
def pt (k : ℕ) (h : k < 40) : MOL2.Port := ⟨⟨k, h⟩⟩

/-! ## The incidence certificates -/

theorem twoTop : MOL2.AtomsHaveTwoTopPorts := by intro a; revert a; decide

theorem twoBottom : MOL2.AtomsHaveTwoBottomPorts := by intro a; revert a; decide

theorem bondOrient : MOL2.BondOrientationWellFormed := by
  constructor <;> (intro e he) <;> revert he <;> (rcases e with ⟨e⟩) <;>
    (fin_cases e) <;> decide

theorem lineEnds : MOL2.LineEndWellFormed := by constructor <;> decide

/-- The witness has no fixed end, so it is a full molecule. -/
theorem isFull : MOL2.IsFull := by
  change MOL2.fixedEndEdges = ∅
  decide

/-- The witness is regular in the sense of Definition 8.2. -/
theorem isRegular : MOL2.IsRegular := MOL2.isRegular_of_isFull isFull

/-! ## The particle-line certificate -/

theorem s_a1_P : MOL2.SerialAt a1 f12 f0 :=
  ⟨(MOL2.edgeAtAtomOnSide_iff _ _ _).mpr ⟨pt 0 (by omega), rfl, rfl, rfl⟩,
    (MOL2.edgeAtAtomOnSide_iff _ _ _).mpr ⟨pt 2 (by omega), rfl, rfl, rfl⟩, rfl⟩

theorem s_a1_L1 : MOL2.SerialAt a1 f16 f2 :=
  ⟨(MOL2.edgeAtAtomOnSide_iff _ _ _).mpr ⟨pt 1 (by omega), rfl, rfl, rfl⟩,
    (MOL2.edgeAtAtomOnSide_iff _ _ _).mpr ⟨pt 3 (by omega), rfl, rfl, rfl⟩, rfl⟩

theorem s_b1_P : MOL2.SerialAt b1 f0 f1 :=
  ⟨(MOL2.edgeAtAtomOnSide_iff _ _ _).mpr ⟨pt 4 (by omega), rfl, rfl, rfl⟩,
    (MOL2.edgeAtAtomOnSide_iff _ _ _).mpr ⟨pt 6 (by omega), rfl, rfl, rfl⟩, rfl⟩

theorem s_b1_L2 : MOL2.SerialAt b1 f18 f19 :=
  ⟨(MOL2.edgeAtAtomOnSide_iff _ _ _).mpr ⟨pt 5 (by omega), rfl, rfl, rfl⟩,
    (MOL2.edgeAtAtomOnSide_iff _ _ _).mpr ⟨pt 7 (by omega), rfl, rfl, rfl⟩, rfl⟩

theorem s_c1_P : MOL2.SerialAt c1 f1 f3 :=
  ⟨(MOL2.edgeAtAtomOnSide_iff _ _ _).mpr ⟨pt 8 (by omega), rfl, rfl, rfl⟩,
    (MOL2.edgeAtAtomOnSide_iff _ _ _).mpr ⟨pt 10 (by omega), rfl, rfl, rfl⟩, rfl⟩

theorem s_c1_L1 : MOL2.SerialAt c1 f2 f17 :=
  ⟨(MOL2.edgeAtAtomOnSide_iff _ _ _).mpr ⟨pt 9 (by omega), rfl, rfl, rfl⟩,
    (MOL2.edgeAtAtomOnSide_iff _ _ _).mpr ⟨pt 11 (by omega), rfl, rfl, rfl⟩, rfl⟩

theorem s_ov_P : MOL2.SerialAt ov f3 f4 :=
  ⟨(MOL2.edgeAtAtomOnSide_iff _ _ _).mpr ⟨pt 12 (by omega), rfl, rfl, rfl⟩,
    (MOL2.edgeAtAtomOnSide_iff _ _ _).mpr ⟨pt 14 (by omega), rfl, rfl, rfl⟩, rfl⟩

theorem s_ov_Q : MOL2.SerialAt ov f5 f15 :=
  ⟨(MOL2.edgeAtAtomOnSide_iff _ _ _).mpr ⟨pt 13 (by omega), rfl, rfl, rfl⟩,
    (MOL2.edgeAtAtomOnSide_iff _ _ _).mpr ⟨pt 15 (by omega), rfl, rfl, rfl⟩, rfl⟩

theorem s_a2_P : MOL2.SerialAt a2 f4 f6 :=
  ⟨(MOL2.edgeAtAtomOnSide_iff _ _ _).mpr ⟨pt 16 (by omega), rfl, rfl, rfl⟩,
    (MOL2.edgeAtAtomOnSide_iff _ _ _).mpr ⟨pt 18 (by omega), rfl, rfl, rfl⟩, rfl⟩

theorem s_a2_L3 : MOL2.SerialAt a2 f20 f8 :=
  ⟨(MOL2.edgeAtAtomOnSide_iff _ _ _).mpr ⟨pt 17 (by omega), rfl, rfl, rfl⟩,
    (MOL2.edgeAtAtomOnSide_iff _ _ _).mpr ⟨pt 19 (by omega), rfl, rfl, rfl⟩, rfl⟩

theorem s_b2_P : MOL2.SerialAt b2 f6 f7 :=
  ⟨(MOL2.edgeAtAtomOnSide_iff _ _ _).mpr ⟨pt 20 (by omega), rfl, rfl, rfl⟩,
    (MOL2.edgeAtAtomOnSide_iff _ _ _).mpr ⟨pt 22 (by omega), rfl, rfl, rfl⟩, rfl⟩

theorem s_b2_L4 : MOL2.SerialAt b2 f22 f23 :=
  ⟨(MOL2.edgeAtAtomOnSide_iff _ _ _).mpr ⟨pt 21 (by omega), rfl, rfl, rfl⟩,
    (MOL2.edgeAtAtomOnSide_iff _ _ _).mpr ⟨pt 23 (by omega), rfl, rfl, rfl⟩, rfl⟩

theorem s_c2_P : MOL2.SerialAt c2 f7 f13 :=
  ⟨(MOL2.edgeAtAtomOnSide_iff _ _ _).mpr ⟨pt 24 (by omega), rfl, rfl, rfl⟩,
    (MOL2.edgeAtAtomOnSide_iff _ _ _).mpr ⟨pt 26 (by omega), rfl, rfl, rfl⟩, rfl⟩

theorem s_c2_L3 : MOL2.SerialAt c2 f8 f21 :=
  ⟨(MOL2.edgeAtAtomOnSide_iff _ _ _).mpr ⟨pt 25 (by omega), rfl, rfl, rfl⟩,
    (MOL2.edgeAtAtomOnSide_iff _ _ _).mpr ⟨pt 27 (by omega), rfl, rfl, rfl⟩, rfl⟩

theorem s_a3_Q : MOL2.SerialAt a3 f14 f9 :=
  ⟨(MOL2.edgeAtAtomOnSide_iff _ _ _).mpr ⟨pt 28 (by omega), rfl, rfl, rfl⟩,
    (MOL2.edgeAtAtomOnSide_iff _ _ _).mpr ⟨pt 30 (by omega), rfl, rfl, rfl⟩, rfl⟩

theorem s_a3_L5 : MOL2.SerialAt a3 f24 f11 :=
  ⟨(MOL2.edgeAtAtomOnSide_iff _ _ _).mpr ⟨pt 29 (by omega), rfl, rfl, rfl⟩,
    (MOL2.edgeAtAtomOnSide_iff _ _ _).mpr ⟨pt 31 (by omega), rfl, rfl, rfl⟩, rfl⟩

theorem s_b3_Q : MOL2.SerialAt b3 f9 f10 :=
  ⟨(MOL2.edgeAtAtomOnSide_iff _ _ _).mpr ⟨pt 32 (by omega), rfl, rfl, rfl⟩,
    (MOL2.edgeAtAtomOnSide_iff _ _ _).mpr ⟨pt 34 (by omega), rfl, rfl, rfl⟩, rfl⟩

theorem s_b3_L6 : MOL2.SerialAt b3 f26 f27 :=
  ⟨(MOL2.edgeAtAtomOnSide_iff _ _ _).mpr ⟨pt 33 (by omega), rfl, rfl, rfl⟩,
    (MOL2.edgeAtAtomOnSide_iff _ _ _).mpr ⟨pt 35 (by omega), rfl, rfl, rfl⟩, rfl⟩

theorem s_c3_Q : MOL2.SerialAt c3 f10 f5 :=
  ⟨(MOL2.edgeAtAtomOnSide_iff _ _ _).mpr ⟨pt 36 (by omega), rfl, rfl, rfl⟩,
    (MOL2.edgeAtAtomOnSide_iff _ _ _).mpr ⟨pt 38 (by omega), rfl, rfl, rfl⟩, rfl⟩

theorem s_c3_L5 : MOL2.SerialAt c3 f11 f25 :=
  ⟨(MOL2.edgeAtAtomOnSide_iff _ _ _).mpr ⟨pt 37 (by omega), rfl, rfl, rfl⟩,
    (MOL2.edgeAtAtomOnSide_iff _ _ _).mpr ⟨pt 39 (by omega), rfl, rfl, rfl⟩, rfl⟩

/-- The bond `f0`: `b1` is the parent of `a1`. -/
theorem pv_f0 : MOL2.ParentVia f0 b1 a1 :=
  ⟨rfl, (MOL2.edgeAtAtomOnSide_iff _ _ _).mpr ⟨pt 4 (by omega), rfl, rfl, rfl⟩,
    (MOL2.edgeAtAtomOnSide_iff _ _ _).mpr ⟨pt 2 (by omega), rfl, rfl, rfl⟩⟩

/-- The bond `f1`: `c1` is the parent of `b1`. -/
theorem pv_f1 : MOL2.ParentVia f1 c1 b1 :=
  ⟨rfl, (MOL2.edgeAtAtomOnSide_iff _ _ _).mpr ⟨pt 8 (by omega), rfl, rfl, rfl⟩,
    (MOL2.edgeAtAtomOnSide_iff _ _ _).mpr ⟨pt 6 (by omega), rfl, rfl, rfl⟩⟩

/-- The bond `f2`: `c1` is the parent of `a1`. -/
theorem pv_f2 : MOL2.ParentVia f2 c1 a1 :=
  ⟨rfl, (MOL2.edgeAtAtomOnSide_iff _ _ _).mpr ⟨pt 9 (by omega), rfl, rfl, rfl⟩,
    (MOL2.edgeAtAtomOnSide_iff _ _ _).mpr ⟨pt 3 (by omega), rfl, rfl, rfl⟩⟩

/-- The bond `f3`: `ov` is the parent of `c1`. -/
theorem pv_f3 : MOL2.ParentVia f3 ov c1 :=
  ⟨rfl, (MOL2.edgeAtAtomOnSide_iff _ _ _).mpr ⟨pt 12 (by omega), rfl, rfl, rfl⟩,
    (MOL2.edgeAtAtomOnSide_iff _ _ _).mpr ⟨pt 10 (by omega), rfl, rfl, rfl⟩⟩

/-- The bond `f4`: `a2` is the parent of `ov`. -/
theorem pv_f4 : MOL2.ParentVia f4 a2 ov :=
  ⟨rfl, (MOL2.edgeAtAtomOnSide_iff _ _ _).mpr ⟨pt 16 (by omega), rfl, rfl, rfl⟩,
    (MOL2.edgeAtAtomOnSide_iff _ _ _).mpr ⟨pt 14 (by omega), rfl, rfl, rfl⟩⟩

/-- The bond `f5`: `ov` is the parent of `c3`. -/
theorem pv_f5 : MOL2.ParentVia f5 ov c3 :=
  ⟨rfl, (MOL2.edgeAtAtomOnSide_iff _ _ _).mpr ⟨pt 13 (by omega), rfl, rfl, rfl⟩,
    (MOL2.edgeAtAtomOnSide_iff _ _ _).mpr ⟨pt 38 (by omega), rfl, rfl, rfl⟩⟩

/-- The bond `f6`: `b2` is the parent of `a2`. -/
theorem pv_f6 : MOL2.ParentVia f6 b2 a2 :=
  ⟨rfl, (MOL2.edgeAtAtomOnSide_iff _ _ _).mpr ⟨pt 20 (by omega), rfl, rfl, rfl⟩,
    (MOL2.edgeAtAtomOnSide_iff _ _ _).mpr ⟨pt 18 (by omega), rfl, rfl, rfl⟩⟩

/-- The bond `f7`: `c2` is the parent of `b2`. -/
theorem pv_f7 : MOL2.ParentVia f7 c2 b2 :=
  ⟨rfl, (MOL2.edgeAtAtomOnSide_iff _ _ _).mpr ⟨pt 24 (by omega), rfl, rfl, rfl⟩,
    (MOL2.edgeAtAtomOnSide_iff _ _ _).mpr ⟨pt 22 (by omega), rfl, rfl, rfl⟩⟩

/-- The bond `f8`: `c2` is the parent of `a2`. -/
theorem pv_f8 : MOL2.ParentVia f8 c2 a2 :=
  ⟨rfl, (MOL2.edgeAtAtomOnSide_iff _ _ _).mpr ⟨pt 25 (by omega), rfl, rfl, rfl⟩,
    (MOL2.edgeAtAtomOnSide_iff _ _ _).mpr ⟨pt 19 (by omega), rfl, rfl, rfl⟩⟩

/-- The bond `f9`: `b3` is the parent of `a3`. -/
theorem pv_f9 : MOL2.ParentVia f9 b3 a3 :=
  ⟨rfl, (MOL2.edgeAtAtomOnSide_iff _ _ _).mpr ⟨pt 32 (by omega), rfl, rfl, rfl⟩,
    (MOL2.edgeAtAtomOnSide_iff _ _ _).mpr ⟨pt 30 (by omega), rfl, rfl, rfl⟩⟩

/-- The bond `f10`: `c3` is the parent of `b3`. -/
theorem pv_f10 : MOL2.ParentVia f10 c3 b3 :=
  ⟨rfl, (MOL2.edgeAtAtomOnSide_iff _ _ _).mpr ⟨pt 36 (by omega), rfl, rfl, rfl⟩,
    (MOL2.edgeAtAtomOnSide_iff _ _ _).mpr ⟨pt 34 (by omega), rfl, rfl, rfl⟩⟩

/-- The bond `f11`: `c3` is the parent of `a3`. -/
theorem pv_f11 : MOL2.ParentVia f11 c3 a3 :=
  ⟨rfl, (MOL2.edgeAtAtomOnSide_iff _ _ _).mpr ⟨pt 37 (by omega), rfl, rfl, rfl⟩,
    (MOL2.edgeAtAtomOnSide_iff _ _ _).mpr ⟨pt 31 (by omega), rfl, rfl, rfl⟩⟩

theorem bottom_lP : (lineEnds.bottomEndOf lP).1 = f12 :=
  congrArg Subtype.val (lineEnds.bottomEndOf_lineOfEdge
    ⟨f12, by change f12 ∈ MOL2.bottomEndEdges; decide⟩)
theorem top_lP : (lineEnds.topEndOf lP).1 = f13 :=
  congrArg Subtype.val (lineEnds.topEndOf_lineOfEdge
    ⟨f13, by change f13 ∈ MOL2.topEndEdges; decide⟩)
theorem bottom_lQ : (lineEnds.bottomEndOf lQ).1 = f14 :=
  congrArg Subtype.val (lineEnds.bottomEndOf_lineOfEdge
    ⟨f14, by change f14 ∈ MOL2.bottomEndEdges; decide⟩)
theorem top_lQ : (lineEnds.topEndOf lQ).1 = f15 :=
  congrArg Subtype.val (lineEnds.topEndOf_lineOfEdge
    ⟨f15, by change f15 ∈ MOL2.topEndEdges; decide⟩)
theorem bottom_lL1 : (lineEnds.bottomEndOf lL1).1 = f16 :=
  congrArg Subtype.val (lineEnds.bottomEndOf_lineOfEdge
    ⟨f16, by change f16 ∈ MOL2.bottomEndEdges; decide⟩)
theorem top_lL1 : (lineEnds.topEndOf lL1).1 = f17 :=
  congrArg Subtype.val (lineEnds.topEndOf_lineOfEdge
    ⟨f17, by change f17 ∈ MOL2.topEndEdges; decide⟩)
theorem bottom_lL2 : (lineEnds.bottomEndOf lL2).1 = f18 :=
  congrArg Subtype.val (lineEnds.bottomEndOf_lineOfEdge
    ⟨f18, by change f18 ∈ MOL2.bottomEndEdges; decide⟩)
theorem top_lL2 : (lineEnds.topEndOf lL2).1 = f19 :=
  congrArg Subtype.val (lineEnds.topEndOf_lineOfEdge
    ⟨f19, by change f19 ∈ MOL2.topEndEdges; decide⟩)
theorem bottom_lL3 : (lineEnds.bottomEndOf lL3).1 = f20 :=
  congrArg Subtype.val (lineEnds.bottomEndOf_lineOfEdge
    ⟨f20, by change f20 ∈ MOL2.bottomEndEdges; decide⟩)
theorem top_lL3 : (lineEnds.topEndOf lL3).1 = f21 :=
  congrArg Subtype.val (lineEnds.topEndOf_lineOfEdge
    ⟨f21, by change f21 ∈ MOL2.topEndEdges; decide⟩)
theorem bottom_lL4 : (lineEnds.bottomEndOf lL4).1 = f22 :=
  congrArg Subtype.val (lineEnds.bottomEndOf_lineOfEdge
    ⟨f22, by change f22 ∈ MOL2.bottomEndEdges; decide⟩)
theorem top_lL4 : (lineEnds.topEndOf lL4).1 = f23 :=
  congrArg Subtype.val (lineEnds.topEndOf_lineOfEdge
    ⟨f23, by change f23 ∈ MOL2.topEndEdges; decide⟩)
theorem bottom_lL5 : (lineEnds.bottomEndOf lL5).1 = f24 :=
  congrArg Subtype.val (lineEnds.bottomEndOf_lineOfEdge
    ⟨f24, by change f24 ∈ MOL2.bottomEndEdges; decide⟩)
theorem top_lL5 : (lineEnds.topEndOf lL5).1 = f25 :=
  congrArg Subtype.val (lineEnds.topEndOf_lineOfEdge
    ⟨f25, by change f25 ∈ MOL2.topEndEdges; decide⟩)
theorem bottom_lL6 : (lineEnds.bottomEndOf lL6).1 = f26 :=
  congrArg Subtype.val (lineEnds.bottomEndOf_lineOfEdge
    ⟨f26, by change f26 ∈ MOL2.bottomEndEdges; decide⟩)
theorem top_lL6 : (lineEnds.topEndOf lL6).1 = f27 :=
  congrArg Subtype.val (lineEnds.topEndOf_lineOfEdge
    ⟨f27, by change f27 ∈ MOL2.topEndEdges; decide⟩)

theorem all_lines (line : MOL2.Line) :
    line = lP ∨ line = lQ ∨ line = lL1 ∨ line = lL2 ∨ line = lL3 ∨
      line = lL4 ∨ line = lL5 ∨ line = lL6 := by revert line; decide

/-- **The ten-atom witness is a molecule**: every particle line is one
oriented path from its bottom end to its top end. -/
theorem linePath : MOL2.LinePathWellFormed where
  bondOrientation := bondOrient
  nonemptyEndArity := by
    intro e status he
    revert he; rcases e with ⟨e⟩; fin_cases e <;> cases status <;> decide
  emptyEndArity := by
    intro e he
    revert he; rcases e with ⟨e⟩; fin_cases e <;> decide
  lineEnds := lineEnds
  formsPath := by
    intro line
    rcases all_lines line with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · unfold RawIncidence.FormsOrientedLinePath
      rw [bottom_lP, top_lP]
      exact Or.inr ⟨by decide, by decide, a1,
        .step s_a1_P pv_f0 (.step s_b1_P pv_f1 (.step s_c1_P pv_f3
          (.step s_ov_P pv_f4 (.step s_a2_P pv_f6 (.step s_b2_P pv_f7
            (.finish s_c2_P)))))),
        by decide, by decide, by decide⟩
    · unfold RawIncidence.FormsOrientedLinePath
      rw [bottom_lQ, top_lQ]
      exact Or.inr ⟨by decide, by decide, a3,
        .step s_a3_Q pv_f9 (.step s_b3_Q pv_f10 (.step s_c3_Q pv_f5
          (.finish s_ov_Q))),
        by decide, by decide, by decide⟩
    · unfold RawIncidence.FormsOrientedLinePath
      rw [bottom_lL1, top_lL1]
      exact Or.inr ⟨by decide, by decide, a1,
        .step s_a1_L1 pv_f2 (.finish s_c1_L1),
        by decide, by decide, by decide⟩
    · unfold RawIncidence.FormsOrientedLinePath
      rw [bottom_lL2, top_lL2]
      exact Or.inr ⟨by decide, by decide, b1,
        .finish s_b1_L2,
        by decide, by decide, by decide⟩
    · unfold RawIncidence.FormsOrientedLinePath
      rw [bottom_lL3, top_lL3]
      exact Or.inr ⟨by decide, by decide, a2,
        .step s_a2_L3 pv_f8 (.finish s_c2_L3),
        by decide, by decide, by decide⟩
    · unfold RawIncidence.FormsOrientedLinePath
      rw [bottom_lL4, top_lL4]
      exact Or.inr ⟨by decide, by decide, b2,
        .finish s_b2_L4,
        by decide, by decide, by decide⟩
    · unfold RawIncidence.FormsOrientedLinePath
      rw [bottom_lL5, top_lL5]
      exact Or.inr ⟨by decide, by decide, a3,
        .step s_a3_L5 pv_f11 (.finish s_c3_L5),
        by decide, by decide, by decide⟩
    · unfold RawIncidence.FormsOrientedLinePath
      rw [bottom_lL6, top_lL6]
      exact Or.inr ⟨by decide, by decide, b3,
        .finish s_b3_L6,
        by decide, by decide, by decide⟩

/-! ## Bond adjacency in the witness -/

/-- Decidable spelling of `RawIncidence.ParentVia` for the witness. -/
def PV (e : MOL2.Edge) (x y : MOL2.Atom) : Prop :=
  MOL2.edgeForm e = .bond ∧
    (∃ p : MOL2.Port,
      MOL2.portAtom p = x ∧ MOL2.portSide p = .bottom ∧ MOL2.portEdge p = e) ∧
    (∃ p : MOL2.Port,
      MOL2.portAtom p = y ∧ MOL2.portSide p = .top ∧ MOL2.portEdge p = e)

instance decidablePV (e : MOL2.Edge) (x y : MOL2.Atom) :
    Decidable (PV e x y) := by
  unfold PV; infer_instance

theorem parentVia_iff (e : MOL2.Edge) (x y : MOL2.Atom) :
    MOL2.ParentVia e x y ↔ PV e x y := by
  unfold RawIncidence.ParentVia PV
  rw [MOL2.edgeAtAtomOnSide_iff, MOL2.edgeAtAtomOnSide_iff]

theorem bondAdj_iff (x y : MOL2.Atom) :
    MOL2.BondAdjacent x y ↔
      (∃ e : MOL2.Edge, PV e x y) ∨ (∃ e : MOL2.Edge, PV e y x) := by
  unfold RawIncidence.BondAdjacent RawIncidence.Parent
  constructor
  · rintro (⟨e, h⟩ | ⟨e, h⟩)
    · exact Or.inl ⟨e, (parentVia_iff _ _ _).mp h⟩
    · exact Or.inr ⟨e, (parentVia_iff _ _ _).mp h⟩
  · rintro (⟨e, h⟩ | ⟨e, h⟩)
    · exact Or.inl ⟨e, (parentVia_iff _ _ _).mpr h⟩
    · exact Or.inr ⟨e, (parentVia_iff _ _ _).mpr h⟩

theorem adj_a1_b1 : MOL2.BondAdjacent a1 b1 := by rw [bondAdj_iff]; decide
theorem adj_b1_c1 : MOL2.BondAdjacent b1 c1 := by rw [bondAdj_iff]; decide
theorem adj_c1_ov : MOL2.BondAdjacent c1 ov := by rw [bondAdj_iff]; decide
theorem adj_ov_a2 : MOL2.BondAdjacent ov a2 := by rw [bondAdj_iff]; decide
theorem adj_a2_b2 : MOL2.BondAdjacent a2 b2 := by rw [bondAdj_iff]; decide
theorem adj_b2_c2 : MOL2.BondAdjacent b2 c2 := by rw [bondAdj_iff]; decide
theorem adj_c3_ov : MOL2.BondAdjacent c3 ov := by rw [bondAdj_iff]; decide
theorem adj_a3_b3 : MOL2.BondAdjacent a3 b3 := by rw [bondAdj_iff]; decide
theorem adj_b3_c3 : MOL2.BondAdjacent b3 c3 := by rw [bondAdj_iff]; decide

/-- Which of the three triangles an atom belongs to. -/
def grp (a : MOL2.Atom) : ℕ :=
  if a.val.val ≤ 2 then 0 else if a.val.val ≤ 6 then 1 else 2

/-- **Every bond of the molecule that avoids the O-atom stays inside one
triangle.**  The O-atom is the only join between the three cyclic triangles. -/
theorem grp_eq_of_adj (x y : MOL2.Atom) (hx : x ≠ ov) (hy : y ≠ ov)
    (h : MOL2.BondAdjacent x y) : grp x = grp y := by
  have key : ∀ u v : MOL2.Atom, u ≠ ov → v ≠ ov →
      ((∃ e : MOL2.Edge, PV e u v) ∨ (∃ e : MOL2.Edge, PV e v u)) →
        grp u = grp v := by decide
  exact key x y hx hy ((bondAdj_iff x y).mp h)

/-! ## The layer data and the refinement -/

/-- Layer bounds wide enough to carry the single physical layer used. -/
def bnd : LayerBounds := ⟨0, 3, by omega⟩

/-- The layer that lines start in. -/
def L0 : AtomLayer bnd := ⟨0, by decide⟩

/-- The single physical layer holding all ten atoms. -/
def LL : AtomLayer bnd := ⟨2, by decide⟩

/-- All ten atoms sit in one original layer `M_l'`. -/
def dta : LayerData MOL2 where
  bounds := bnd
  atomLayer _ := LL
  startLayer _ := L0
  finishLayer _ := .rootSentinel

theorem dtaWF : dta.WellFormed where
  parentLayersMonotone := fun _ _ _ => Nat.le_refl _
  atomsWithinLifespans := fun _ _ _ => ⟨Nat.zero_le _, trivial⟩

/-- **The refinement**: Definition 12.8(1) deletes the single O-atom `ov`, and
Lemma 12.7 then splits each surviving triangle into its three atoms, which is
what makes every thin layer a forest. -/
def Rf : dta.Refinement where
  deleted := {ov}
  index a := if a.val.val = 0 ∨ a.val.val = 4 ∨ a.val.val = 7 then 1
    else if a.val.val = 1 ∨ a.val.val = 5 ∨ a.val.val = 8 then 2 else 3

/-- The surviving atoms. -/
def SV : Finset MOL2.Atom := {a1, b1, c1, a2, b2, c2, a3, b3, c3}

theorem mem_surv (a : MOL2.Atom) : a ∈ Rf.survivors ↔ a ≠ ov := by
  rw [LayerData.Refinement.mem_survivors]
  change a ∉ ({ov} : Finset MOL2.Atom) ↔ a ≠ ov
  simp

theorem survivors_eq : Rf.survivors = SV := by
  ext a
  rw [mem_surv]
  revert a
  decide

theorem a1_mem : a1 ∈ Rf.survivors := (mem_surv a1).mpr (by decide)
theorem b1_mem : b1 ∈ Rf.survivors := (mem_surv b1).mpr (by decide)
theorem c1_mem : c1 ∈ Rf.survivors := (mem_surv c1).mpr (by decide)
theorem a2_mem : a2 ∈ Rf.survivors := (mem_surv a2).mpr (by decide)
theorem b2_mem : b2 ∈ Rf.survivors := (mem_surv b2).mpr (by decide)
theorem c2_mem : c2 ∈ Rf.survivors := (mem_surv c2).mpr (by decide)
theorem a3_mem : a3 ∈ Rf.survivors := (mem_surv a3).mpr (by decide)
theorem b3_mem : b3 ∈ Rf.survivors := (mem_surv b3).mpr (by decide)
theorem c3_mem : c3 ∈ Rf.survivors := (mem_surv c3).mpr (by decide)

theorem ne_ov_of_mem_surv {a : MOL2.Atom} (h : a ∈ Rf.survivors) : a ≠ ov :=
  (mem_surv a).mp h

theorem deleted_nonempty : Rf.deleted.Nonempty := ⟨ov, by decide⟩

/-! ## The components before and after the deletion -/

/-- The lower cyclic triangle, not a separate printed C-skeleton cluster. -/
def T1 : Finset MOL2.Atom := {a1, b1, c1}

/-- The upper cyclic triangle, not a separate printed C-skeleton cluster. -/
def T2 : Finset MOL2.Atom := {a2, b2, c2}

/-- The side cyclic triangle, which forms printed C-skeleton cluster B. -/
def T3 : Finset MOL2.Atom := {a3, b3, c3}

theorem conn_univ : MOL2.lemma127IsConnectedIn (Finset.univ : Finset MOL2.Atom) := by
  have step1 : MOL2.def128CompOf Finset.univ a1 = MOL2.def128CompOf Finset.univ b1 :=
    MOL2.def128_compOf_eq_of_bondAdjacent (Finset.mem_univ _) (Finset.mem_univ _)
      adj_a1_b1
  have step2 : MOL2.def128CompOf Finset.univ b1 = MOL2.def128CompOf Finset.univ c1 :=
    MOL2.def128_compOf_eq_of_bondAdjacent (Finset.mem_univ _) (Finset.mem_univ _)
      adj_b1_c1
  have step3 : MOL2.def128CompOf Finset.univ c1 = MOL2.def128CompOf Finset.univ ov :=
    MOL2.def128_compOf_eq_of_bondAdjacent (Finset.mem_univ _) (Finset.mem_univ _)
      adj_c1_ov
  have step4 : MOL2.def128CompOf Finset.univ ov = MOL2.def128CompOf Finset.univ a2 :=
    MOL2.def128_compOf_eq_of_bondAdjacent (Finset.mem_univ _) (Finset.mem_univ _)
      adj_ov_a2
  have step5 : MOL2.def128CompOf Finset.univ a2 = MOL2.def128CompOf Finset.univ b2 :=
    MOL2.def128_compOf_eq_of_bondAdjacent (Finset.mem_univ _) (Finset.mem_univ _)
      adj_a2_b2
  have step6 : MOL2.def128CompOf Finset.univ b2 = MOL2.def128CompOf Finset.univ c2 :=
    MOL2.def128_compOf_eq_of_bondAdjacent (Finset.mem_univ _) (Finset.mem_univ _)
      adj_b2_c2
  have step7 : MOL2.def128CompOf Finset.univ c3 = MOL2.def128CompOf Finset.univ ov :=
    MOL2.def128_compOf_eq_of_bondAdjacent (Finset.mem_univ _) (Finset.mem_univ _)
      adj_c3_ov
  have step8 : MOL2.def128CompOf Finset.univ a3 = MOL2.def128CompOf Finset.univ b3 :=
    MOL2.def128_compOf_eq_of_bondAdjacent (Finset.mem_univ _) (Finset.mem_univ _)
      adj_a3_b3
  have step9 : MOL2.def128CompOf Finset.univ b3 = MOL2.def128CompOf Finset.univ c3 :=
    MOL2.def128_compOf_eq_of_bondAdjacent (Finset.mem_univ _) (Finset.mem_univ _)
      adj_b3_c3
  have key : ∀ z : MOL2.Atom,
      MOL2.def128CompOf Finset.univ z = MOL2.def128CompOf Finset.univ ov := by
    intro z
    have hcases : z = a1 ∨ z = b1 ∨ z = c1 ∨ z = ov ∨ z = a2 ∨ z = b2 ∨
        z = c2 ∨ z = a3 ∨ z = b3 ∨ z = c3 := by revert z; decide
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact step1.trans (step2.trans step3)
    · exact step2.trans step3
    · exact step3
    · rfl
    · exact step4.symm
    · exact step5.symm.trans step4.symm
    · exact step6.symm.trans (step5.symm.trans step4.symm)
    · exact step8.trans (step9.trans step7)
    · exact step9.trans step7
    · exact step7
  rintro ⟨x, hx⟩ ⟨y, hy⟩
  exact MOL2.def128_same_of_compOf_eq hx hy ((key x).trans (key y).symm)

/-- Before the deletion there is one component. -/
theorem comp_univ :
    MOL2.bondComponentNumber (Finset.univ : Finset MOL2.Atom) = 1 :=
  MOL2.lemma127_bondComponentNumber_eq_one conn_univ (Finset.mem_univ ov)

/-- Before the deletion there is at most one cyclic component. -/
theorem cyc_univ_le :
    MOL2.cyclicComponentNumber bondOrient (Finset.univ : Finset MOL2.Atom) ≤ 1 := by
  have h := MOL2.cyclicComponentNumber_le_bondComponentNumber bondOrient
    (Finset.univ : Finset MOL2.Atom)
  rw [comp_univ] at h
  exact h

theorem conn_T1 : MOL2.lemma127IsConnectedIn T1 := by
  have step1 : MOL2.def128CompOf T1 a1 = MOL2.def128CompOf T1 b1 :=
    MOL2.def128_compOf_eq_of_bondAdjacent (by decide) (by decide) adj_a1_b1
  have step2 : MOL2.def128CompOf T1 b1 = MOL2.def128CompOf T1 c1 :=
    MOL2.def128_compOf_eq_of_bondAdjacent (by decide) (by decide) adj_b1_c1
  have key : ∀ z : MOL2.Atom, z ∈ T1 →
      MOL2.def128CompOf T1 z = MOL2.def128CompOf T1 a1 := by
    intro z hz
    have hcases : z = a1 ∨ z = b1 ∨ z = c1 := by revert hz; revert z; decide
    rcases hcases with rfl | rfl | rfl
    · rfl
    · exact step1.symm
    · exact (step1.trans step2).symm
  rintro ⟨x, hx⟩ ⟨y, hy⟩
  exact MOL2.def128_same_of_compOf_eq hx hy ((key x hx).trans (key y hy).symm)

theorem conn_T2 : MOL2.lemma127IsConnectedIn T2 := by
  have step1 : MOL2.def128CompOf T2 a2 = MOL2.def128CompOf T2 b2 :=
    MOL2.def128_compOf_eq_of_bondAdjacent (by decide) (by decide) adj_a2_b2
  have step2 : MOL2.def128CompOf T2 b2 = MOL2.def128CompOf T2 c2 :=
    MOL2.def128_compOf_eq_of_bondAdjacent (by decide) (by decide) adj_b2_c2
  have key : ∀ z : MOL2.Atom, z ∈ T2 →
      MOL2.def128CompOf T2 z = MOL2.def128CompOf T2 a2 := by
    intro z hz
    have hcases : z = a2 ∨ z = b2 ∨ z = c2 := by revert hz; revert z; decide
    rcases hcases with rfl | rfl | rfl
    · rfl
    · exact step1.symm
    · exact (step1.trans step2).symm
  rintro ⟨x, hx⟩ ⟨y, hy⟩
  exact MOL2.def128_same_of_compOf_eq hx hy ((key x hx).trans (key y hy).symm)

theorem conn_T3 : MOL2.lemma127IsConnectedIn T3 := by
  have step1 : MOL2.def128CompOf T3 a3 = MOL2.def128CompOf T3 b3 :=
    MOL2.def128_compOf_eq_of_bondAdjacent (by decide) (by decide) adj_a3_b3
  have step2 : MOL2.def128CompOf T3 b3 = MOL2.def128CompOf T3 c3 :=
    MOL2.def128_compOf_eq_of_bondAdjacent (by decide) (by decide) adj_b3_c3
  have key : ∀ z : MOL2.Atom, z ∈ T3 →
      MOL2.def128CompOf T3 z = MOL2.def128CompOf T3 a3 := by
    intro z hz
    have hcases : z = a3 ∨ z = b3 ∨ z = c3 := by revert hz; revert z; decide
    rcases hcases with rfl | rfl | rfl
    · rfl
    · exact step1.symm
    · exact (step1.trans step2).symm
  rintro ⟨x, hx⟩ ⟨y, hy⟩
  exact MOL2.def128_same_of_compOf_eq hx hy ((key x hx).trans (key y hy).symm)

theorem bonds_T1 : ({⟨f0, rfl⟩, ⟨f1, rfl⟩, ⟨f2, rfl⟩} : Finset MOL2.BondEdge) ⊆
    MOL2.bondsWithin bondOrient T1 := by
  intro b hb
  simp only [Finset.mem_insert, Finset.mem_singleton] at hb
  rcases hb with rfl | rfl | rfl
  · exact MOL2.lgr_mem_bondsWithin_of_parentVia bondOrient pv_f0 (by decide)
      (by decide)
  · exact MOL2.lgr_mem_bondsWithin_of_parentVia bondOrient pv_f1 (by decide)
      (by decide)
  · exact MOL2.lgr_mem_bondsWithin_of_parentVia bondOrient pv_f2 (by decide)
      (by decide)

theorem bonds_T2 : ({⟨f6, rfl⟩, ⟨f7, rfl⟩, ⟨f8, rfl⟩} : Finset MOL2.BondEdge) ⊆
    MOL2.bondsWithin bondOrient T2 := by
  intro b hb
  simp only [Finset.mem_insert, Finset.mem_singleton] at hb
  rcases hb with rfl | rfl | rfl
  · exact MOL2.lgr_mem_bondsWithin_of_parentVia bondOrient pv_f6 (by decide)
      (by decide)
  · exact MOL2.lgr_mem_bondsWithin_of_parentVia bondOrient pv_f7 (by decide)
      (by decide)
  · exact MOL2.lgr_mem_bondsWithin_of_parentVia bondOrient pv_f8 (by decide)
      (by decide)

theorem bonds_T3 : ({⟨f9, rfl⟩, ⟨f10, rfl⟩, ⟨f11, rfl⟩} : Finset MOL2.BondEdge) ⊆
    MOL2.bondsWithin bondOrient T3 := by
  intro b hb
  simp only [Finset.mem_insert, Finset.mem_singleton] at hb
  rcases hb with rfl | rfl | rfl
  · exact MOL2.lgr_mem_bondsWithin_of_parentVia bondOrient pv_f9 (by decide)
      (by decide)
  · exact MOL2.lgr_mem_bondsWithin_of_parentVia bondOrient pv_f10 (by decide)
      (by decide)
  · exact MOL2.lgr_mem_bondsWithin_of_parentVia bondOrient pv_f11 (by decide)
      (by decide)

/-- **The lower cluster is cyclic**: a triangle of three C-atoms. -/
theorem cyclic_T1 : MOL2.IsCyclic bondOrient T1 :=
  MOL2.lgr_isCyclic_of_card_le_bonds bondOrient bonds_T1 (by decide)
    (by decide : a1 ∈ T1) conn_T1

/-- **The upper cluster is cyclic**. -/
theorem cyclic_T2 : MOL2.IsCyclic bondOrient T2 :=
  MOL2.lgr_isCyclic_of_card_le_bonds bondOrient bonds_T2 (by decide)
    (by decide : a2 ∈ T2) conn_T2

/-- **The side cluster is cyclic**. -/
theorem cyclic_T3 : MOL2.IsCyclic bondOrient T3 :=
  MOL2.lgr_isCyclic_of_card_le_bonds bondOrient bonds_T3 (by decide)
    (by decide : a3 ∈ T3) conn_T3

theorem grp_inv_surv : ∀ x y : MOL2.Atom, x ∈ Rf.survivors → y ∈ Rf.survivors →
    MOL2.BondAdjacent x y → grp x = grp y :=
  fun x y hx hy h =>
    grp_eq_of_adj x y (ne_ov_of_mem_surv hx) (ne_ov_of_mem_surv hy) h

theorem compOf_b1 :
    MOL2.def128CompOf Rf.survivors b1 = MOL2.def128CompOf Rf.survivors a1 :=
  (MOL2.def128_compOf_eq_of_bondAdjacent a1_mem b1_mem adj_a1_b1).symm

theorem compOf_c1 :
    MOL2.def128CompOf Rf.survivors c1 = MOL2.def128CompOf Rf.survivors a1 :=
  ((MOL2.def128_compOf_eq_of_bondAdjacent b1_mem c1_mem adj_b1_c1).symm).trans
    compOf_b1

theorem compOf_b2 :
    MOL2.def128CompOf Rf.survivors b2 = MOL2.def128CompOf Rf.survivors a2 :=
  (MOL2.def128_compOf_eq_of_bondAdjacent a2_mem b2_mem adj_a2_b2).symm

theorem compOf_c2 :
    MOL2.def128CompOf Rf.survivors c2 = MOL2.def128CompOf Rf.survivors a2 :=
  ((MOL2.def128_compOf_eq_of_bondAdjacent b2_mem c2_mem adj_b2_c2).symm).trans
    compOf_b2

theorem compOf_b3 :
    MOL2.def128CompOf Rf.survivors b3 = MOL2.def128CompOf Rf.survivors a3 :=
  (MOL2.def128_compOf_eq_of_bondAdjacent a3_mem b3_mem adj_a3_b3).symm

theorem compOf_c3 :
    MOL2.def128CompOf Rf.survivors c3 = MOL2.def128CompOf Rf.survivors a3 :=
  ((MOL2.def128_compOf_eq_of_bondAdjacent b3_mem c3_mem adj_b3_c3).symm).trans
    compOf_b3

/-- **After the deletion the lower cluster is a full component.** -/
theorem compOf_a1_eq : MOL2.def128CompOf Rf.survivors a1 = T1 := by
  ext y
  constructor
  · intro hy
    obtain ⟨hyS, _, hsame⟩ := (MOL2.def128_mem_compOf _ _ _).mp hy
    have hg : grp y = grp a1 := MOL2.lgr_const_of_same grp grp_inv_surv hsame
    have key : ∀ z : MOL2.Atom, z ∈ SV → grp z = grp a1 → z ∈ T1 := by decide
    rw [survivors_eq] at hyS
    exact key y hyS hg
  · intro hy
    have hcases : y = a1 ∨ y = b1 ∨ y = c1 := by revert hy; revert y; decide
    rcases hcases with rfl | rfl | rfl
    · exact MOL2.def128_self_mem_compOf a1_mem
    · rw [← compOf_b1]; exact MOL2.def128_self_mem_compOf b1_mem
    · rw [← compOf_c1]; exact MOL2.def128_self_mem_compOf c1_mem

/-- **After the deletion the upper cluster is a full component.** -/
theorem compOf_a2_eq : MOL2.def128CompOf Rf.survivors a2 = T2 := by
  ext y
  constructor
  · intro hy
    obtain ⟨hyS, _, hsame⟩ := (MOL2.def128_mem_compOf _ _ _).mp hy
    have hg : grp y = grp a2 := MOL2.lgr_const_of_same grp grp_inv_surv hsame
    have key : ∀ z : MOL2.Atom, z ∈ SV → grp z = grp a2 → z ∈ T2 := by decide
    rw [survivors_eq] at hyS
    exact key y hyS hg
  · intro hy
    have hcases : y = a2 ∨ y = b2 ∨ y = c2 := by revert hy; revert y; decide
    rcases hcases with rfl | rfl | rfl
    · exact MOL2.def128_self_mem_compOf a2_mem
    · rw [← compOf_b2]; exact MOL2.def128_self_mem_compOf b2_mem
    · rw [← compOf_c2]; exact MOL2.def128_self_mem_compOf c2_mem

/-- **After the deletion the side cluster is a full component.** -/
theorem compOf_a3_eq : MOL2.def128CompOf Rf.survivors a3 = T3 := by
  ext y
  constructor
  · intro hy
    obtain ⟨hyS, _, hsame⟩ := (MOL2.def128_mem_compOf _ _ _).mp hy
    have hg : grp y = grp a3 := MOL2.lgr_const_of_same grp grp_inv_surv hsame
    have key : ∀ z : MOL2.Atom, z ∈ SV → grp z = grp a3 → z ∈ T3 := by decide
    rw [survivors_eq] at hyS
    exact key y hyS hg
  · intro hy
    have hcases : y = a3 ∨ y = b3 ∨ y = c3 := by revert hy; revert y; decide
    rcases hcases with rfl | rfl | rfl
    · exact MOL2.def128_self_mem_compOf a3_mem
    · rw [← compOf_b3]; exact MOL2.def128_self_mem_compOf b3_mem
    · rw [← compOf_c3]; exact MOL2.def128_self_mem_compOf c3_mem

/-- Each surviving atom lies in one of the three cyclic triangles. -/
theorem compOf_surv (x : MOL2.Atom) (hx : x ∈ Rf.survivors) :
    MOL2.def128CompOf Rf.survivors x = T1 ∨
      MOL2.def128CompOf Rf.survivors x = T2 ∨
      MOL2.def128CompOf Rf.survivors x = T3 := by
  have hcases : x ∈ T1 ∨ x ∈ T2 ∨ x ∈ T3 := by
    rw [survivors_eq] at hx
    revert hx
    revert x
    decide
  rcases hcases with h | h | h
  · left
    rw [← compOf_a1_eq] at h ⊢
    exact MOL2.def128_compOf_eq_of_mem h
  · right; left
    rw [← compOf_a2_eq] at h ⊢
    exact MOL2.def128_compOf_eq_of_mem h
  · right; right
    rw [← compOf_a3_eq] at h ⊢
    exact MOL2.def128_compOf_eq_of_mem h

/-- Every component of the surviving set is cyclic. -/
theorem cyclic_compOf_surv (x : MOL2.Atom) (hx : x ∈ Rf.survivors) :
    MOL2.IsCyclic bondOrient (MOL2.def128CompOf Rf.survivors x) := by
  rcases compOf_surv x hx with h | h | h
  · rw [h]; exact cyclic_T1
  · rw [h]; exact cyclic_T2
  · rw [h]; exact cyclic_T3

/-- The component class of the lower cluster. -/
noncomputable def cOne : MOL2.BondComponent Rf.survivors :=
  MOL2.atomBondComponent Rf.survivors ⟨a1, a1_mem⟩

/-- The component class of the upper cluster. -/
noncomputable def cTwo : MOL2.BondComponent Rf.survivors :=
  MOL2.atomBondComponent Rf.survivors ⟨a2, a2_mem⟩

theorem class_cOne : MOL2.componentOfClass Rf.survivors cOne = T1 := by
  unfold cOne
  rw [← MOL2.def128_compOf_eq_componentOfClass a1_mem]
  exact compOf_a1_eq

theorem class_cTwo : MOL2.componentOfClass Rf.survivors cTwo = T2 := by
  unfold cTwo
  rw [← MOL2.def128_compOf_eq_componentOfClass a2_mem]
  exact compOf_a2_eq

/-- **The lower and upper clusters are different components after the
deletion.** -/
theorem cOne_ne_cTwo : cOne ≠ cTwo := by
  intro hcon
  have h : T1 = T2 := by rw [← class_cOne, ← class_cTwo, hcon]
  have hmem : a1 ∈ T2 := by rw [← h]; decide
  revert hmem
  decide

/-- **After the deletion there are at least two cyclic components.** -/
theorem cyc_surv_ge : 2 ≤ MOL2.cyclicComponentNumber bondOrient Rf.survivors := by
  classical
  have hlt : 1 < (Finset.univ.filter fun c : MOL2.BondComponent Rf.survivors =>
      MOL2.IsCyclic bondOrient (MOL2.componentOfClass Rf.survivors c)).card := by
    refine Finset.one_lt_card.mpr ⟨cOne, ?_, cTwo, ?_, cOne_ne_cTwo⟩
    · rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, by rw [class_cOne]; exact cyclic_T1⟩
    · rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, by rw [class_cTwo]; exact cyclic_T2⟩
  unfold RawIncidence.cyclicComponentNumber
  omega

/-! ## The deletion is a legal step of Definition 12.8(1) -/

theorem erase_eq : Rf.survivors = (Finset.univ : Finset MOL2.Atom).erase ov := by
  ext a
  rw [mem_surv, Finset.mem_erase]
  exact ⟨fun h => ⟨h, Finset.mem_univ a⟩, fun h => h.1⟩

/-- **Deleting the O-atom is a legal deletion of Definition 12.8(1)**: it
erases an O-atom, and it disconnects two cyclic clusters, which is recorded by
the strict increase of the cyclic component number. -/
theorem step :
    MOL2.def128DeletionStep bondOrient (Finset.univ : Finset MOL2.Atom)
      Rf.survivors ov where
  mem := Finset.mem_univ ov
  isOverlap := ov_isO
  erase := erase_eq
  splits := by
    have h1 := cyc_univ_le
    have h2 := cyc_surv_ge
    omega
  cyclicStays := fun x hx _ => cyclic_compOf_surv x hx

theorem atomsAt_eq : dta.atomsAt LL = (Finset.univ : Finset MOL2.Atom) := by
  ext a
  simp only [Finset.mem_univ, iff_true, LayerData.atomsAt, Finset.mem_filter]
  exact ⟨MOL2.mem_atomFinset a, rfl⟩

theorem survivingLayer_eq : Rf.survivingLayer LL = Rf.survivors := by
  ext a
  rw [Rf.mem_survivingLayer, LayerData.Refinement.mem_survivors]
  exact ⟨fun h => h.1, fun h => ⟨h, rfl⟩⟩

theorem atomsAt_ne (layer : AtomLayer dta.bounds) (h : layer ≠ LL) :
    dta.atomsAt layer = ∅ := by
  ext a
  simp only [Finset.notMem_empty, iff_false, LayerData.atomsAt,
    Finset.mem_filter, not_and]
  intro _ hcon
  exact h hcon.symm

theorem survivingLayer_ne (layer : AtomLayer dta.bounds) (h : layer ≠ LL) :
    Rf.survivingLayer layer = ∅ := by
  ext a
  simp only [Finset.notMem_empty, iff_false, Rf.mem_survivingLayer, not_and]
  intro _ hcon
  exact h hcon.symm

/-- **The refinement is legal in the printed sense of Definition 12.8(1).** -/
theorem legal : Rf.EachDeletionDisconnectsTwoCyclicClusters bondOrient := by
  intro layer
  by_cases h : layer = LL
  · subst h
    rw [atomsAt_eq, survivingLayer_eq]
    exact Relation.ReflTransGen.single ⟨ov, step⟩
  · rw [atomsAt_ne layer h, survivingLayer_ne layer h]
    exact Relation.ReflTransGen.refl

/-- The whole-molecule reading of the ambient set gives the same run. -/
theorem legal_global :
    MOL2.def128Reaches bondOrient MOL2.atomFinset Rf.survivors := by
  have hEq : MOL2.atomFinset = (Finset.univ : Finset MOL2.Atom) := rfl
  rw [hEq]
  exact Relation.ReflTransGen.single ⟨ov, step⟩

/-- **The run has stopped**: no survivor is an O-atom, so no further deletion
is possible.  This is Definition 12.8(1)'s "until no more O-atoms can be
deleted". -/
theorem terminal : MOL2.def128Terminal bondOrient Rf.survivors := by
  rintro ⟨_, o, hs⟩
  have key : ∀ z : MOL2.Atom, z ∈ SV → MOL2.atomKind z ≠ .O := by decide
  exact key o (by rw [← survivors_eq]; exact hs.mem) hs.isOverlap

/-! ## The refinement satisfies `Refinement.WellFormed` -/

/-- Bond-adjacent survivors get different thin indices, which is what makes
each thin layer a forest: the three atoms of each surviving triangle get the
three different indices `1`, `2`, `3`. -/
theorem index_ne_of_adj (x y : MOL2.Atom) (hx : x ≠ ov) (hy : y ≠ ov)
    (h : MOL2.BondAdjacent x y) : Rf.index x ≠ Rf.index y := by
  have key : ∀ u v : MOL2.Atom, u ≠ ov → v ≠ ov →
      ((∃ e : MOL2.Edge, PV e u v) ∨ (∃ e : MOL2.Edge, PV e v u)) →
        Rf.index u ≠ Rf.index v := by decide
  exact key x y hx hy ((bondAdj_iff x y).mp h)

/-- **The refinement is well formed** in the sense of
`LayerData.Refinement.WellFormed`, with `Gamma = 2`. -/
theorem RfWF : Rf.WellFormed bondOrient 2 where
  deleted_isOverlap := by decide
  index_le := by intro a; revert a; decide
  index_eq_zero_iff := by
    intro layer a ha
    by_cases hlayer : layer = LL
    · subst hlayer
      rw [← MOL2.def128_compOf_eq_componentOfAtomIn ha, survivingLayer_eq]
      have hmem : a ∈ Rf.survivors := by rw [← survivingLayer_eq]; exact ha
      have hzero : ∀ z : MOL2.Atom, Rf.index z ≠ 0 := by decide
      exact iff_of_false (hzero a) (fun hcon => hcon (cyclic_compOf_surv a hmem))
    · exact absurd ha
        (by rw [survivingLayer_ne layer hlayer]; exact Finset.notMem_empty a)
  forest := by
    intro zeta
    refine MOL2.lgr_forest_of_no_bond bondOrient ?_
    intro x y hx hy hadj
    rw [Rf.mem_atomsAtThin] at hx hy
    have hxs : x ∈ Rf.survivors := (Rf.mem_survivors x).mpr hx.1
    have hys : y ∈ Rf.survivors := (Rf.mem_survivors y).mpr hy.1
    have hthin : Rf.thinLayer x = Rf.thinLayer y := by rw [hx.2, hy.2]
    have hidx : Rf.index x = Rf.index y := congrArg ThinLayer.index hthin
    exact index_ne_of_adj x y (ne_ov_of_mem_surv hxs) (ne_ov_of_mem_surv hys)
      hadj hidx
  parent_index_le := by
    intro a ha b hb hpar _
    have key : ∀ u v : MOL2.Atom, u ≠ ov → v ≠ ov →
        (∃ e : MOL2.Edge, PV e u v) → Rf.index v ≤ Rf.index u := by decide
    obtain ⟨e, hvia⟩ := hpar
    exact key a b (ne_ov_of_mem_surv ha) (ne_ov_of_mem_surv hb)
      ⟨e, (parentVia_iff e a b).mp hvia⟩

/-! ## Remark 10.5(i) is false on the survivors of this legal refinement -/

theorem onLine_c1 : MOL2.AtomOnLine c1 lP := ⟨pt 10 (by omega), rfl, rfl⟩

theorem onLine_a2 : MOL2.AtomOnLine a2 lP := ⟨pt 16 (by omega), rfl, rfl⟩

theorem meets_cOne :
    MOL2.LineIntersectsAtomSet (MOL2.componentOfClass Rf.survivors cOne) lP :=
  ⟨c1, by rw [class_cOne]; decide, onLine_c1⟩

theorem meets_cTwo :
    MOL2.LineIntersectsAtomSet (MOL2.componentOfClass Rf.survivors cTwo) lP :=
  ⟨a2, by rw [class_cTwo]; decide, onLine_a2⟩

/-- **THE ANSWER TO THE RESEARCH QUESTION, negative, on the stronger witness.**
The particle line `lP` meets the two distinct components `cOne` and `cTwo` of
the surviving atom set, so Remark 10.5(i) is FALSE for the survivors of a
refinement that satisfies `LayerData.Refinement.WellFormed` (`RfWF`) and the
printed legality condition of Definition 12.8(1) (`legal`). -/
theorem remark105_false : ¬ MOL2.b1213Remark105 Rf.survivors :=
  fun h => cOne_ne_cTwo (h lP cOne cTwo meets_cOne meets_cTwo)

/-! ## The deletion is legal even for the printed deletion of Definition 8.1 -/

/-- The part of the survivors on the `lP` side of the O-atom. -/
def A : Finset MOL2.Atom := {a1, b1, c1, a2, b2, c2}

/-- The part of the survivors on the `lQ` side of the O-atom. -/
def B : Finset MOL2.Atom := {a3, b3, c3}

/-- The four edges at the O-atom are `f3`, `f4` (serial, on `lP`) and `f5`,
`f15` (serial, on `lQ`).  This is the data `e_i (1 <= i <= 4)` of printed
Definition 8.1(1). -/
theorem ov_edges (p : MOL2.Port) (h : MOL2.portAtom p = ov) :
    MOL2.portEdge p = f3 ∨ MOL2.portEdge p = f4 ∨ MOL2.portEdge p = f5 ∨
      MOL2.portEdge p = f15 := by
  revert h
  revert p
  decide

/-- The fourth edge at the O-atom is a free end, so printed Definition 8.1(1)
replaces the serial pair `(f5, f15)` by a free end at `c3` and adds NO bond
there. -/
theorem f15_free : MOL2.edgeForm f15 = .nonemptyEnd .free := rfl

/-- **The deletion disconnects two cyclic clusters in the printed sense of
Definition 8.1(1)**, replacement bonds included.

Printed Definition 8.1(1), page 67, verbatim:

> "Delete an O-atom.  Let `o` be an O-atom with 4 edges `ei (1 <= i <= 4)`
> connected to other atoms `ni`, where `e1` and `e3` are serial and same for
> `e2` and `e4`.  By deleting the O-atom `o`, we remove `o` and the 4 edges
> `ej` from `M`, and add two bonds `e1'` between `n1` and `n3`, and `e2'`
> between `n2` and `n4`, with the same top/bottom assignment as `(e1, e3)` and
> `(e2, e4)`.  Here if some `ni` is absent, say `e3` is a free end at `o`, then
> the bond `(e1, e3)` should be replaced by a free end at `n1`, etc."

At `ov` the four edges are exactly `f3`, `f4`, `f5`, `f15` (`ov_edges`); the
two serial pairs among them are `(f3, f4)` on the line `lP` (`s_ov_P`) and
`(f5, f15)` on the line `lQ` (`s_ov_Q`); the other endpoint of `f3` is `c1` and
of `f4` is `a2` (`pv_f3`, `pv_f4`), the other endpoint of `f5` is `c3`
(`pv_f5`), and `f15` is a free end (`f15_free`).  So the printed deletion adds
exactly ONE replacement bond, between `c1` and `a2`, and turns the pair
`(f5, f15)` into a free end at `c3`.  The statement below says
that the surviving atoms split into `A` and `B` with no bond of the molecule
between them, that `c1` and `a2` -- the endpoints of that one replacement bond
-- both lie in `A`, and that `A` and `B` each carry a cycle.  So after the
printed deletion the two cyclic clusters `A` and `B` still belong to different
components: this deletion is legal for Definition 12.8(1) read in the printed
molecule, not only in the surviving-atom model. -/
theorem splits_even_with_replacement_bonds :
    A ∪ B = Rf.survivors ∧ Disjoint A B ∧
      (∀ x ∈ A, ∀ y ∈ B, ¬ MOL2.BondAdjacent x y) ∧
      c1 ∈ A ∧ a2 ∈ A ∧
      MOL2.IsCyclic bondOrient A ∧ MOL2.IsCyclic bondOrient B := by
  refine ⟨?_, by decide, ?_, by decide, by decide, ?_, cyclic_T3⟩
  · rw [survivors_eq]
    decide
  · intro x hx y hy hadj
    have hxo : ∀ u : MOL2.Atom, u ∈ A → u ≠ ov := by decide
    have hyo : ∀ v : MOL2.Atom, v ∈ B → v ≠ ov := by decide
    have key : ∀ u v : MOL2.Atom, u ∈ A → v ∈ B → grp u ≠ grp v := by decide
    exact key x y hx hy (grp_eq_of_adj x y (hxo x hx) (hyo y hy) hadj)
  · exact MOL2.lgr_isCyclic_of_subset bondOrient (by decide : T1 ⊆ A) cyclic_T1


/-! ### Printed Proposition 10.4(2) for this witness

`RawIncidence.NoTwoOvSegments` of `Boltzmann/Molecule/Cutting/CutSingle.lean`
is printed Proposition 10.4(2), "no two atoms can be connected by two
different ov-segments".  Proving it here closes the obvious escape: the
witness is not evading Remark 10.5(i) by violating a printed structural fact
about molecules. -/

instance instDecEAAOS (a : MOL2.Atom) (side : Side) (e : MOL2.Edge) :
    Decidable (MOL2.EdgeAtAtomOnSide a side e) := by
  unfold RawIncidence.EdgeAtAtomOnSide; infer_instance

instance instDecSerial (a : MOL2.Atom) (b t : MOL2.Edge) :
    Decidable (MOL2.SerialAt a b t) := by
  unfold RawIncidence.SerialAt; infer_instance

instance instDecONext (e f : MOL2.Edge) : Decidable (MOL2.OSerialNext e f) := by
  unfold RawIncidence.OSerialNext; infer_instance

instance instDecOAdj (e f : MOL2.Edge) : Decidable (MOL2.OSerialAdjacent e f) := by
  unfold RawIncidence.OSerialAdjacent; infer_instance

/-- Segment identifier: merges f4 with f3 and f15 with f5. -/
def segId (e : MOL2.Edge) : ℕ :=
  if e.val.val = 4 then 3 else if e.val.val = 15 then 5 else e.val.val

theorem step_invariant : ∀ e f : MOL2.Edge,
    MOL2.OSerialAdjacent e f → segId e = segId f := by decide

theorem same_invariant : ∀ e f : MOL2.Edge,
    MOL2.SameMaximalOvSegment e f → segId e = segId f := by
  intro e f h
  induction h with
  | refl => rfl
  | tail _ hstep ih => exact ih.trans (step_invariant _ _ hstep)

theorem same_of_segId : ∀ e f : MOL2.Edge, segId e = segId f →
    MOL2.SameMaximalOvSegment e f := by
  have key : ∀ e f : MOL2.Edge, segId e = segId f →
      e = f ∨ MOL2.OSerialAdjacent e f := by decide
  intro e f h
  rcases key e f h with h' | h'
  · exact h' ▸ Relation.ReflTransGen.refl
  · exact Relation.ReflTransGen.single h'

/-- The segment identifiers of the edges incident to an atom. -/
def segAt (a : MOL2.Atom) : Finset ℕ :=
  ((Finset.univ : Finset MOL2.Port).filter fun p => MOL2.portAtom p = a).image
    fun p => segId (MOL2.portEdge p)

theorem segId_mem_segAt (e : MOL2.Edge) (a : MOL2.Atom)
    (h : a ∈ MOL2.segmentAtoms e) : segId e ∈ segAt a := by
  obtain ⟨p, hp, hsame⟩ := (MOL2.mem_segmentAtoms e a).mp h
  refine Finset.mem_image.mpr ⟨p, ?_, (same_invariant _ _ hsame).symm⟩
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ p, hp⟩

/-- **Printed Proposition 10.4(2) holds for the witness molecule `MOL2`.** -/
theorem noTwoOvSegments : MOL2.NoTwoOvSegments := by
  intro a b hab e f hae hbe haf hbf
  refine same_of_segId e f ?_
  have key : ∀ x y : MOL2.Atom, x ≠ y →
      ∀ s ∈ segAt x, s ∈ segAt y → ∀ t ∈ segAt x, t ∈ segAt y → s = t := by
    decide
  exact key a b hab (segId e) (segId_mem_segAt e a hae) (segId_mem_segAt e b hbe)
    (segId f) (segId_mem_segAt f a haf) (segId_mem_segAt f b hbf)

end Ten

/-! ## The two outcomes, packaged -/

namespace Summary

open Boltzmann.Molecule

/-- **Step 2: the printed legality condition is a REAL restriction.**  There is
a regular full molecule with well-formed layer data carrying a refinement that
deletes one O-atom, satisfies `LayerData.Refinement.WellFormed` for every
`Gamma`, and FAILS
`LayerData.Refinement.EachDeletionDisconnectsTwoCyclicClusters`. -/
theorem wellFormed_does_not_imply_legal :
    ∃ (M : RawIncidence) (data : LayerData M) (R : data.Refinement)
      (hbond : M.BondOrientationWellFormed),
      M.LinePathWellFormed ∧ M.IsRegular ∧ data.WellFormed ∧
        R.deleted.Nonempty ∧ (∀ gamma : ℕ, R.WellFormed hbond gamma) ∧
        ¬ R.EachDeletionDisconnectsTwoCyclicClusters hbond :=
  ⟨Line3.CX, Line3.dta, Line3.Rf, Line3.bondOrient, Line3.linePath,
    Line3.isRegular, Line3.dtaWF, Line3.deleted_nonempty, Line3.RfWF,
    Line3.not_legal⟩

/-- **Steps 3 and 4: the printed legality condition is satisfiable with a
nonempty deletion, and it does NOT yield Remark 10.5(i).**  There is a regular
full molecule with well-formed layer data carrying a refinement that deletes one
O-atom, satisfies `LayerData.Refinement.WellFormed` with `Gamma = 2`, satisfies
`LayerData.Refinement.EachDeletionDisconnectsTwoCyclicClusters`, and on whose
survivors `RawIncidence.b1213Remark105` is FALSE. -/
theorem legal_does_not_imply_remark105 :
    ∃ (M : RawIncidence) (data : LayerData M) (R : data.Refinement)
      (hbond : M.BondOrientationWellFormed) (gamma : ℕ),
      M.LinePathWellFormed ∧ M.IsRegular ∧ data.WellFormed ∧
        R.deleted.Nonempty ∧ R.WellFormed hbond gamma ∧
        R.EachDeletionDisconnectsTwoCyclicClusters hbond ∧
        ¬ M.b1213Remark105 R.survivors :=
  ⟨Ten.MOL2, Ten.dta, Ten.Rf, Ten.bondOrient, 2, Ten.linePath,
    Ten.isRegular, Ten.dtaWF, Ten.deleted_nonempty, Ten.RfWF, Ten.legal,
    Ten.remark105_false⟩

end Summary

end LegalRefinement

end Boltzmann.Molecule
