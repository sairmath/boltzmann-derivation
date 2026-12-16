module

public import Boltzmann.Molecule.Cutting.LayerSelection
public import Boltzmann.Molecule.Cutting.PLExceptions

/-!
# Proposition 12.15(3c): the counting core

Locked source: arXiv:2408.07818v3 (Deng-Hani-Ma), printed pages 147-149.

## Proposition 12.15(3), printed page 147, verbatim

> "(3) If `zD` exists, then after Option 1, the molecule `M_UD` consists of
>      parts of `M~_zU`, parts of `M~_zD`, and `Y`.  Define `M_U` to be the
>      union of `M~_zU` and `Y`, and all the components in `M~_zD` that are
>      full (after Option 1) and have exactly one bond connecting to
>      `M~_zU` union `Y`.  Let also `M_D := M_UD \ M_U` (which is a subset of
>      `M~_zD`).  Then we have the following properties for `M_U` and `M_D`:
>      ...
>       (c) Define the set of UD connections to be the set of bonds connecting
>           an atom in `M_U` and an atom in `M_D`.  We say two UD connections
>           are connected via `M_D`, if the `M_D` endpoints of them belong to
>           the same connected component of `M_D`.  Then, there exist at least
>           `(rho'''/4)` many UD connections, such that each UD connection is
>           either connected to another UD connection via `M_D`, or has its
>           `M_D` endpoint belonging to component of `M_D` that contains a deg
>           3 atom."

## The proof of (3c), printed page 148, verbatim

> "Proof of (3c).  For `p, p'` in `r(M_{l1-1})` and `zD <= z <= z0` (recall
> `z0` is the highest thin layer below `zU`), define `p ~_z p'` if the
> particle lines `p` and `p'` are connected via `M~_[z:z0]`.  It is easy to
> see that `~_z` is an equivalence relation, which again follows from Remark
> 10.5.
>    Recall the definition of `S` in Definition 12.12 (3); define `S1` to be
> the set of `p` in `r(M_{l1-1})` that do not contain any atom in
> `M~_(l1,k)` for `k <= g`.  Define `S2` to be the set of `p` in `S` that is
> either connected to a cycle within `M~_[zD:z0]` or satisfies `p ~_zD p'`
> for some other `p'` in `r(M_{l1-1})`, but does not have the same property
> if `zD` is replaced by any `z > zD`.  By (12.24) and (12.25), we have
> `|S1| < (10 C5*)^{-1} . rho'''`, `|S2| >= (0.9) rho'''` and
> `S1 cap S2 = empty`.  Then define `S3` same as `S2`, but with the extra
> restriction `p' not in S1` in the relation `p ~_zD p'` above; since `~_zD`
> is an equivalence relation, we know that `|S3| >= |S2| - |S1| >=
> (0.8) rho'''` (indeed, if `p ~_zD p'` for some `p'` in `S1`, then each `p'`
> would lead to a unique `p`, unless two `p` are `~_zD` with the same `p'`,
> in which case these two `p` are `~_zD` with each other and they will belong
> to `S3`)."

## The rest of the proof of (3c), printed pages 148-149, verbatim

This half is NOT formalized here; see "What is not formalized" below.

> "Now we claim that after Option 1, for each `p` in `S3`, there exists a UD
> connection `e` in `M_UD` such that (i) it is either connected to some other
> UD connection `e'` via `M_D`, or has its `M_D` endpoint in a component of
> `M_D` that contains at least one deg 3 atom, and (ii) it either belongs to
> `p`, or its `M_U` endpoint belongs to a connected component of `Y`
> intersecting `p`.  Once this is proved, is follows from (ii) that the UD
> connection obtained for different `p` must be different (because each `Y`
> intersects a unique `p`), so the desired result (3c) follows from (i).
>    To prove the above claim, first assume there exists `p' /= p` and
> `p' not in S1` such that `p ~_zD p'`.  Since `p in S3 subset S2 subset S`
> and `p' not in S1`, we know that `p` intersects `M~_zU`, and either does
> not intersect `M~_(zD:zU)`, or intersects a unique component `Z` of
> `M~_(zD:zU)` contained in `Y`; moreover `p' not in S1` must either
> intersect `M~_zU`, or intersect a unique component `W /= Z` of
> `M~_(zD:zU)`.  Since `p ~_zD p'`, we consider a path going from an atom on
> `p` to an atom on `p'` within `M~_[zD:z0]`.  This path must enter `zD`
> because `p /~_z p'` for the layer `z > zD`; moreover, it must then exit
> `zD` because in the end it reaches `p'` which contains an atom in either
> `M~_(zD:zU)` or `M~_zU`.
>    Consider the first entry and first exit to `M~_zD`, then we can find two
> bonds `e` and `e'` such that (i) each has only one endpoint in `M~_zD` and
> these two endpoints (say `n` and `n'`) belong to the same component `X` of
> `M~_zD` before Option 1, (ii) either `e` belongs to `p` or the other
> endpoint of `e` belongs to `Z`, and (iii) either `e'` belongs to `p'` or
> the other endpoint of `e'` belongs to a component `Z1` of `M~_(zD:zU)`
> other than `Z` (which may or may not be `W`).  See Figure 55. ...
>    Finally, if the above `p'` does not exist, then `p` must form a cycle.
> In this case, using this cycle within `M~_[zD:z0]` and note that `M~_zD`
> itself is a forest, we can still find the `e` and `e'` satisfying (a)-(c)
> above with `e /= e'`, except that it is now possible to have `Z1 = Z`; but
> this does not affect the proof, and the same arguments as above then proves
> (3c)."

## Definition 12.12(2)-(3), printed pages 142-143, verbatim

> "  (2) After refining, consider all particle lines `p` in `r(M_{l1-1})`
>       (there are `rho'` of them), for any `0 <= g <= Gamma + 1`, define
>       `u*_g` to be the number of these `rho'` particle lines that do not
>       contain any atom in `M~_(l1,k)` for any `k <= g` (denote
>       `u*_{-1} := s_{l1-1}`).  Then choose `0 <= g <= Gamma + 1` such that
>
>         u*_{g-1} >= (C6*)^{-g} . rho' ,
>         u*_g < (C6*)^{-g-1} . rho' <= (C6*)^{-1} . u*_{g-1}.   (12.24)
>
>       Fix the thin layer `zU := (l1, g)`.  Define also
>       `u*_{g-1} - u*_g := rho''`.  If `l1 = 1`, then we stop the process
>       with `zD` absent.
>   (3) If `l1 > 1`, refine the layers `M_l'` for all `l' <= l1 - 1`, and
>       consider all the particle lines `p` in `r(M_{l1-1})` that does not
>       contain any atom in `M~_(l1,k)` for any `k <= g - 1` but does contain
>       an atom in `M~_(l1,g)`; there are `rho''` of them, and define the set
>       of them to be `S`.  Let `z0` be the highest thin layer below `zU`.
>       For each thin layer `z <= z0`, define `v*_z` to be the number of
>       particle lines in `S` that are either connected to a cycle via
>       `M~_[z:z0]`, or are connected to another particle line `p'` in
>       `r(M_{l1-1})` via `M~_[z:z0]` (this `p'` need not be in `S`).  Now,
>       if for the lowest thin layer `(1,0)` we have
>       `v*_(1,0) <= (C5*)^{-1} . rho''`, then stop the process with `zD`
>       absent; otherwise choose a thin layer `z = zD` such that
>
>         v*_{zD} >= (C5*)^{-n(zD)} . rho'' ,
>         v*_z < (C5*)^{-n(z)} . rho'' <= (C5*)^{-1} . v*_{zD},
>                                              for all zD < z <= z0,  (12.25)
>
>       where `n(z)` is the number of thin layers below or equal to `z`.
>       Define also `v*_{zD} := rho'''`.  In the case when `zD` is absent, we
>       also define `rho''' := rho''`."

## Remark 10.5, printed page 98, verbatim

> "Remark 10.5.  Let `A` be a layer interval `M_[l1:l2]` (Definition 10.3),
> or any union of connected components of a layer interval, or the same for
> thin layers (defined in Definition 12.8 below).  It is easy to see that:
> for any atoms `n, n'` in `A` that belong to the same particle line, and any
> atom `m` in the same particle line between `n` and `n'`, we must have
> `m in A`.  This implies that (i) any particle line `p` can intersect at
> most one component of `A`, and (ii) if two particle lines `p1, p2` are both
> connected to a particle line `p` via `A` (Definition 3.19), then `p1` and
> `p2` are also connected via `A`.  This is used in the proof of Proposition
> 10.4 (9) above; see Figure 19."

## What this file contains

Definition 12.12 is formalized in `LayerSelection`, and every quantity of the
printed proof is read from there: `S` is `Definition1212Upper.lineSet`,
`rho'` is `rhoPrime`, `rho''` is `rhoSecond`, `rho'''` is
`Definition1212.rhoThird`, `v*` is `Definition1212Upper.vStar`, `u*` is
`layerSelectionUShift`, `z0` is `Definition1212Upper.zetaZero`, and (12.24)
and (12.25) are fields of `Definition1212Upper` and `Definition1212`.

* `c1215ThinConnected` is the printed relation `p ~_z p'`, and
  `c1215thinConnected_refl`, `c1215thinConnected_symm`,
  `c1215thinConnected_trans` and `c1215thinConnected_equivalence` prove that
  it is an equivalence relation, exactly as the printed proof says, "which
  again follows from Remark 10.5".  Reflexivity holds precisely for the
  particle lines that intersect `M~_[z:z0]`, so the bundled `Equivalence` is
  stated on the subtype of those lines; `c1215thinConnected_intersects` is
  the converse.
* `c1215S1` is the printed `S1`, `c1215card_S1` identifies `|S1|` with
  `u*_g`, `c1215card_S1_lt_cSix` is the consequence `|S1| < (C6*)^{-1} rho'`
  of (12.24), and `c1215card_S1_lt_rhoThird` is the printed
  `|S1| < (10 C5*)^{-1} rho'''`.
* `c1215S2` is the printed `S2` and `c1215card_S2_ge` is the printed
  `|S2| >= (0.9) rho'''`; `c1215disjoint_S1_S2` is the printed
  `S1 cap S2 = empty`.
* `c1215S3` is the printed `S3`;
  `c1215card_S2_le_card_S1_add_card_S3` is the printed counting argument
  "each `p'` would lead to a unique `p`, unless two `p` are `~_zD` with the
  same `p'`, in which case these two `p` are `~_zD` with each other and they
  will belong to `S3`", carried out as an injection of `S2 \ S3` into `S1`
  through `plexcCardLeOfInjOn`, and `c1215card_S3_ge` is the printed
  `|S3| >= |S2| - |S1| >= (0.8) rho'''`.

## What is not formalized here

* The cutting-sequence half of (3c) -- the construction of the bonds `e` and
  `e'` from a path entering and exiting `M~_zD`, their survival under the
  cuttings of Option 1, and the resulting count of UD connections -- is out
  of scope: it needs Definition 12.14, the sets `M_U`, `M_D` and `Y` after
  cutting, Remark 10.6 and Proposition 12.2, none of which is available in
  this file.  The printed text of that half is quoted above.
* The printed passage from (12.24) and (12.25) to
  `|S1| < (10 C5*)^{-1} rho'''` and to `|S2| >= (0.9) rho'''` needs relations
  among the printed constants that the paper never displays: it needs `C5*`
  to be large compared with the number of thin layers, and `C6*` to be large
  compared with a power of `C5*` whose exponent is that same number.  These
  two relations are the named fields of `C1215Constants`, carried as a
  hypothesis; `LayerSelectionConstants` only records that each constant is at
  least `1`.
* Remark 10.5 itself is not proved; its clause (i) for one atom set is the
  named hypothesis `c1215Remark105`, exactly as the printed proof cites it.
  Its printed proof uses the betweenness property of layer intervals along a
  particle line, which is not formalized in this development.
* The printed `S3` restricts `p' not in S1` "in the relation `p ~_zD p'`
  above", that is in the positive clause of the definition of `S2`; the
  clause "does not have the same property if `zD` is replaced by any
  `z > zD`" is kept unrestricted, which is what makes `S3` a subset of `S2`
  as the printed counting argument requires.
* The printed range `zD < z <= z0` of (12.25), and with it the range of the
  printed clause "does not have the same property if `zD` is replaced by any
  `z > zD`" in the definition of `S2` (`c1215AboveSet`), is read, here as in
  `LayerSelection`, over the thin layers of Definition 12.8, that is those
  with index at most `Gamma + 1`.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

namespace RawIncidence

variable {M : RawIncidence}

/-! ## Remark 10.5(i) for one atom set -/

/-- **Remark 10.5(i)**, printed page 98: "any particle line `p` can intersect
at most one component of `A`", stated for one atom set `A` as the statement
that any two atoms of `A` on one particle line lie in one bond component.

The printed remark is available for `A` a layer interval, a union of
connected components of a layer interval, or a thin layer interval, which is
the case used below.

A RESTRICTION, NOT IN THE PRINT, THAT EVERY USE BELOW INHERITS.  Every place
this predicate is assumed takes `A` to be `Rf.atomsThinIcc ...`, and that set
excludes the atoms Definition 12.8(1) deletes.  Definition 8.1(1), printed
page 67, says deleting an O-atom draws two replacement bonds `e'_1` and
`e'_2` joining its neighbours; this development never adds them, and
`M.BondAdjacent` needs ONE edge with one atom at its bottom and the other at
its top, so no bond of `M` joins two survivors across a deleted atom.  That
last fact is provable from `M.LinePathWellFormed` alone.  Hence for a
refinement that deletes an O-atom having survivors both below and above it
on one particle line, this predicate is FALSE of the thin intervals
containing them, and every theorem below that assumes it holds vacuously for
that refinement.

It is a narrowing and not a vacuity: refinements whose deletions never
separate two survivors of a line do satisfy it, and a molecule realizing both
cases has been compiled.  The gap is in the RENDERING of Definition 12.8(1),
not in the paper: printed Definition 12.8(1), page 137, deletes an O-atom
only "as long as each deletion disconnects two cyclic clusters", and
`Refinement.WellFormed` does not carry that criterion, so it admits
refinements the print forbids.  The failure happens exactly there.  The identical restriction
applies to `b1213Remark105` of `PLAscentBase.lean`, whose docstring in
`b1213Hypotheses` (`Prop1213Bounds.lean`) states it at length, and to
Proposition 12.9(6) to (8) through the same missing bonds.  See finding 49 of
`docs/CLAUDE_SECTION12_STATUS.md`. -/
def c1215Remark105 (M : RawIncidence) (A : Finset M.Atom) : Prop :=
  ∀ (line : M.Line) (a b : M.AtomIn A),
    M.AtomOnLine a.1 line → M.AtomOnLine b.1 line →
      M.SameBondComponentWithin A a b

/-! ## The relation `p ~_z p'` and its equivalence properties -/

/-- The printed relation `p ~_z p'`, page 148: "the particle lines `p` and
`p'` are connected via `M~_[z:z0]`". -/
def c1215ThinConnected {data : LayerData M} (Rf : data.Refinement)
    (zeta zetaZero : ThinLayer data.bounds) (p q : M.Line) : Prop :=
  M.LinesConnectedVia (Rf.atomsThinIcc zeta zetaZero) p q

/-- A particle line related by `~_z` intersects `M~_[z:z0]`. -/
theorem c1215thinConnected_intersects {data : LayerData M}
    (Rf : data.Refinement) {zeta zetaZero : ThinLayer data.bounds}
    {p q : M.Line} (h : c1215ThinConnected Rf zeta zetaZero p q) :
    M.LineIntersectsAtomSet (Rf.atomsThinIcc zeta zetaZero) p :=
  LinesConnectedVia.first_intersects M _ h

/-- Reflexivity of `~_z`, on the particle lines that intersect
`M~_[z:z0]`. -/
theorem c1215thinConnected_refl {data : LayerData M} (Rf : data.Refinement)
    {zeta zetaZero : ThinLayer data.bounds} {p : M.Line}
    (hp : M.LineIntersectsAtomSet (Rf.atomsThinIcc zeta zetaZero) p) :
    c1215ThinConnected Rf zeta zetaZero p p := by
  obtain ⟨atom, hmem, hline⟩ := hp
  exact ⟨atom, atom, hmem, hmem, hline, hline, Relation.EqvGen.refl _⟩

/-- Symmetry of `~_z`. -/
theorem c1215thinConnected_symm {data : LayerData M} (Rf : data.Refinement)
    {zeta zetaZero : ThinLayer data.bounds} {p q : M.Line}
    (h : c1215ThinConnected Rf zeta zetaZero p q) :
    c1215ThinConnected Rf zeta zetaZero q p :=
  M.linesConnectedVia_symm _ h

/-- Transitivity of `~_z`, "which again follows from Remark 10.5": the two
middle atoms lie on the common particle line `q`, so Remark 10.5(i) puts them
in one bond component of `M~_[z:z0]`. -/
theorem c1215thinConnected_trans {data : LayerData M} {Rf : data.Refinement}
    {zeta zetaZero : ThinLayer data.bounds}
    (hRemark : c1215Remark105 M (Rf.atomsThinIcc zeta zetaZero))
    {p q r : M.Line} (hpq : c1215ThinConnected Rf zeta zetaZero p q)
    (hqr : c1215ThinConnected Rf zeta zetaZero q r) :
    c1215ThinConnected Rf zeta zetaZero p r := by
  obtain ⟨a, b, ha, hb, hap, hbq, hab⟩ := hpq
  obtain ⟨c, d, hc, hd, hcq, hdr, hcd⟩ := hqr
  refine ⟨a, d, ha, hd, hap, hdr, ?_⟩
  have hbc : M.SameBondComponentWithin (Rf.atomsThinIcc zeta zetaZero)
      ⟨b, hb⟩ ⟨c, hc⟩ := hRemark q ⟨b, hb⟩ ⟨c, hc⟩ hbq hcq
  exact Relation.EqvGen.trans _ _ _ hab (Relation.EqvGen.trans _ _ _ hbc hcd)

/-- **The printed sentence "It is easy to see that `~_z` is an equivalence
relation, which again follows from Remark 10.5"**, printed page 148.

Reflexivity fails for a particle line disjoint from `M~_[z:z0]`, so the
relation is bundled on the subtype of particle lines that intersect
`M~_[z:z0]`; by `c1215thinConnected_intersects` no related line is lost. -/
theorem c1215thinConnected_equivalence {data : LayerData M}
    (Rf : data.Refinement) {zeta zetaZero : ThinLayer data.bounds}
    (hRemark : c1215Remark105 M (Rf.atomsThinIcc zeta zetaZero)) :
    Equivalence fun p q : {p : M.Line //
        M.LineIntersectsAtomSet (Rf.atomsThinIcc zeta zetaZero) p} =>
      c1215ThinConnected Rf zeta zetaZero p.1 q.1 where
  refl p := c1215thinConnected_refl Rf p.2
  symm h := c1215thinConnected_symm Rf h
  trans hpq hqr := c1215thinConnected_trans hRemark hpq hqr

/-! ## The printed set `S1` -/

variable {data : LayerData M} {hbond : M.BondOrientationWellFormed}
variable {Rf : data.Refinement} {gamma : ℕ} {K : LayerSelectionConstants}

/-- The printed set `S1`, page 148: "the set of `p` in `r(M_{l1-1})` that do
not contain any atom in `M~_(l1,k)` for `k <= g`".

With the shift convention of `layerSelectionAvoiding`, whose index `j` means
"avoids `M~_(l1,k)` for every `k < j`", this is the value at `j = g + 1`. -/
def c1215S1 (sel : Definition1212Upper data hbond Rf gamma K) :
    Finset M.Line :=
  layerSelectionAvoiding data Rf sel.layerBelow sel.layerOne
    (sel.thinIndex + 1)

/-- `|S1| = u*_g`, by Definition 12.12(2)'s definition of `u*_g` as the
number of particle lines of `r(M_{l1-1})` avoiding `M~_(l1,k)` for all
`k <= g`. -/
theorem c1215card_S1 (sel : Definition1212Upper data hbond Rf gamma K) :
    (c1215S1 sel).card =
      layerSelectionUShift data Rf sel.layerBelow sel.layerOne
        (sel.thinIndex + 1) :=
  rfl

/-- No particle line of `S` belongs to `S1`: a line of `S` contains an atom
in `M~_(l1,g)`, which the lines of `S1` avoid. -/
theorem c1215not_mem_S1_of_mem_lineSet
    {sel : Definition1212Upper data hbond Rf gamma K} {p : M.Line}
    (hp : p ∈ sel.lineSet) : p ∉ c1215S1 sel := by
  intro hmem
  have hfilter : p ∈ (layerSelectionAvoiding data Rf sel.layerBelow
      sel.layerOne sel.thinIndex).filter fun q =>
        M.LineIntersectsAtomSet
          (Rf.atomsAtThin (ThinLayer.mk sel.layerOne sel.thinIndex)) q := hp
  have hmeets := (Finset.mem_filter.mp hfilter).2
  have havoid : p ∈ (data.linesCrossingAt sel.layerBelow).filter fun q =>
      ∀ k < sel.thinIndex + 1, ¬ M.LineIntersectsAtomSet
        (Rf.atomsAtThin (ThinLayer.mk sel.layerOne k)) q := hmem
  exact (Finset.mem_filter.mp havoid).2 sel.thinIndex
    (Nat.lt_succ_self _) hmeets

/-- The printed `S1 cap S = empty`, in the form of disjointness of finsets. -/
theorem c1215disjoint_S1_lineSet
    (sel : Definition1212Upper data hbond Rf gamma K) :
    Disjoint (c1215S1 sel) sel.lineSet :=
  Finset.disjoint_right.mpr fun _ hp => c1215not_mem_S1_of_mem_lineSet hp

/-- (12.24) gives `|S1| < (C6*)^{-1} . rho'`: the printed second inequality
of (12.24) bounds `u*_g` by `(C6*)^{-g-1} . rho'`, and the exponent `g + 1`
is at least `1`. -/
theorem c1215card_S1_lt_cSix
    (sel : Definition1212Upper data hbond Rf gamma K) :
    ((c1215S1 sel).card : ℝ) < K.cSix⁻¹ * (sel.rhoPrime : ℝ) := by
  have hpow : K.cSix⁻¹ ^ (sel.thinIndex + 1) ≤ K.cSix⁻¹ := by
    have h := layerSelection_inv_pow_le K.one_le_cSix (m := 1)
      (n := sel.thinIndex + 1) (by omega)
    rwa [pow_one] at h
  have hrho : (sel.rhoPrime : ℝ) =
      (layerSelectionCrossingCount data sel.layerBelow : ℝ) := rfl
  calc ((c1215S1 sel).card : ℝ)
      = (layerSelectionUShift data Rf sel.layerBelow sel.layerOne
          (sel.thinIndex + 1) : ℝ) := by rw [c1215card_S1]
    _ < K.cSix⁻¹ ^ (sel.thinIndex + 1) *
          (layerSelectionCrossingCount data sel.layerBelow : ℝ) := sel.u_lt
    _ ≤ K.cSix⁻¹ * (layerSelectionCrossingCount data sel.layerBelow : ℝ) :=
        mul_le_mul_of_nonneg_right hpow (Nat.cast_nonneg _)
    _ = K.cSix⁻¹ * (sel.rhoPrime : ℝ) := by rw [hrho]

/-! ## The relations among the printed constants -/

/-- The two relations among the printed constants that the passage from
(12.24) and (12.25) to the printed bounds on `|S1|` and `|S2|` requires.

The paper never displays them: it fixes `C5* << C6* << C7*` once and for all,
with each constant large compared with `Gamma`, with `L`, and with any fixed
power of the previous one.  Here
`(layerSelectionAdmissibleThin bounds gamma).card` is the total number of
thin layers of Definition 12.8, which is an upper bound for every value
`n(z)` appearing in (12.25). -/
structure C1215Constants (bounds : LayerBounds) (gamma : ℕ)
    (K : LayerSelectionConstants) : Prop where
  /-- `C5*` is large compared with the number of thin layers. -/
  ten_thin_le_cFive :
    10 * ((layerSelectionAdmissibleThin bounds gamma).card : ℝ) ≤ K.cFive
  /-- `C6*` is large compared with the corresponding power of `C5*`. -/
  cSix_ge_cFive_pow :
    10 * K.cFive ^ ((layerSelectionAdmissibleThin bounds gamma).card + 1)
      + 1 ≤ K.cSix

/-- Definition 12.12(3)'s `rho''' := v*_{zD}` when `zD` is present. -/
theorem c1215rhoThird_eq (sel : Definition1212 data hbond Rf gamma K)
    {zetaD : ThinLayer data.bounds} (hzD : sel.zetaD = some zetaD) :
    sel.rhoThird = sel.upper.vStar zetaD := by
  unfold Definition1212.rhoThird
  rw [hzD]

/-- `n(zD)` never exceeds the total number of thin layers. -/
theorem c1215thinCount_le (bounds : LayerBounds) (g : ℕ)
    (zeta : ThinLayer bounds) :
    layerSelectionThinCount bounds g zeta ≤
      (layerSelectionAdmissibleThin bounds g).card :=
  Finset.card_filter_le _ _

/-- The core inequality behind the printed bound on `|S1|`: (12.24) gives
`C6* . |S1| < rho'' + |S1|`, the first inequality of (12.25) gives
`rho'' <= (C5*)^{n(zD)} . rho'''`, and the two printed relations among the
constants combine them. -/
theorem c1215ten_cFive_mul_card_S1_lt
    (sel : Definition1212 data hbond Rf gamma K)
    (hK : C1215Constants data.bounds gamma K)
    {zetaD : ThinLayer data.bounds} (hzD : sel.zetaD = some zetaD) :
    10 * K.cFive * ((c1215S1 sel.upper).card : ℝ) < (sel.rhoThird : ℝ) := by
  classical
  set n := layerSelectionThinCount data.bounds gamma zetaD with hn
  set a := ((c1215S1 sel.upper).card : ℝ) with ha
  set b := (sel.upper.rhoSecond : ℝ) with hb
  set t := (sel.rhoThird : ℝ) with ht
  have hanonneg : (0 : ℝ) ≤ a := by rw [ha]; exact Nat.cast_nonneg _
  have hcFivePos : (0 : ℝ) < K.cFive :=
    lt_of_lt_of_le zero_lt_one K.one_le_cFive
  have hcSixPos : (0 : ℝ) < K.cSix :=
    lt_of_lt_of_le zero_lt_one K.one_le_cSix
  have hpowPos : (0 : ℝ) < K.cFive ^ n := pow_pos hcFivePos n
  have hsum : b + a =
      (layerSelectionUShift data Rf sel.upper.layerBelow sel.upper.layerOne
        sel.upper.thinIndex : ℝ) := by
    rw [ha, hb]
    have hnat := definition1212_card_lineSet_add data Rf sel.upper.layerBelow
      sel.upper.layerOne sel.upper.thinIndex
    exact_mod_cast congrArg (fun m : ℕ => (m : ℝ)) hnat
  have hstep : a < K.cSix⁻¹ * (b + a) := by
    rw [hsum]
    exact lt_of_lt_of_le sel.upper.u_lt (definition1212_u_chain sel.upper)
  have hmul : K.cSix * a < b + a := by
    have h := mul_lt_mul_of_pos_left hstep hcSixPos
    rwa [← mul_assoc, mul_inv_cancel₀ (ne_of_gt hcSixPos), one_mul] at h
  have hpowle : K.cFive ^ (n + 1) ≤
      K.cFive ^ ((layerSelectionAdmissibleThin data.bounds gamma).card + 1) :=
    pow_le_pow_right₀ K.one_le_cFive
      (Nat.succ_le_succ (c1215thinCount_le data.bounds gamma zetaD))
  have hconst : 10 * K.cFive ^ (n + 1) + 1 ≤ K.cSix := by
    refine le_trans ?_ hK.cSix_ge_cFive_pow
    exact add_le_add
      (mul_le_mul_of_nonneg_left hpowle (by norm_num : (0 : ℝ) ≤ 10)) le_rfl
  have hbig : a * (10 * K.cFive ^ (n + 1)) < b := by
    have hle : a * (10 * K.cFive ^ (n + 1) + 1) ≤ K.cSix * a := by
      rw [mul_comm K.cSix a]
      exact mul_le_mul_of_nonneg_left hconst hanonneg
    have hlt : a * (10 * K.cFive ^ (n + 1)) + a < b + a := by
      have hexpand : a * (10 * K.cFive ^ (n + 1) + 1) =
          a * (10 * K.cFive ^ (n + 1)) + a := by
        rw [mul_add, mul_one]
      rw [← hexpand]
      exact lt_of_le_of_lt hle hmul
    exact (add_lt_add_iff_right a).mp hlt
  have hvge := sel.v_ge zetaD hzD
  have hrho : b ≤ K.cFive ^ n * t := by
    have h := mul_le_mul_of_nonneg_left hvge (le_of_lt hpowPos)
    rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ (ne_of_gt hcFivePos),
      one_pow, one_mul] at h
    rw [ht, c1215rhoThird_eq sel hzD]
    exact h
  have hfinal : K.cFive ^ n * (10 * K.cFive * a) < K.cFive ^ n * t := by
    have hkey : K.cFive ^ n * (10 * K.cFive * a) =
        a * (10 * K.cFive ^ (n + 1)) := by
      rw [pow_succ]
      simp only [mul_comm, mul_left_comm, mul_assoc]
    rw [hkey]
    exact lt_of_lt_of_le hbig hrho
  exact lt_of_mul_lt_mul_left hfinal (le_of_lt hpowPos)

/-- **The printed bound on `|S1|`**, page 148: by (12.24) and (12.25) we have
`|S1| < (10 C5*)^{-1} . rho'''`. -/
theorem c1215card_S1_lt_rhoThird
    (sel : Definition1212 data hbond Rf gamma K)
    (hK : C1215Constants data.bounds gamma K)
    {zetaD : ThinLayer data.bounds} (hzD : sel.zetaD = some zetaD) :
    ((c1215S1 sel.upper).card : ℝ) <
      (10 * K.cFive)⁻¹ * (sel.rhoThird : ℝ) := by
  have hcFivePos : (0 : ℝ) < K.cFive :=
    lt_of_lt_of_le zero_lt_one K.one_le_cFive
  have hpos : (0 : ℝ) < 10 * K.cFive := by positivity
  have hcore := c1215ten_cFive_mul_card_S1_lt sel hK hzD
  have h := mul_lt_mul_of_pos_left hcore (inv_pos.mpr hpos)
  rwa [← mul_assoc, inv_mul_cancel₀ (ne_of_gt hpos), one_mul] at h

/-- The form of the printed bound on `|S1|` used below: `C5* >= 1` turns it
into `|S1| <= (1/10) . rho'''`. -/
theorem c1215card_S1_le_tenth
    (sel : Definition1212 data hbond Rf gamma K)
    (hK : C1215Constants data.bounds gamma K)
    {zetaD : ThinLayer data.bounds} (hzD : sel.zetaD = some zetaD) :
    ((c1215S1 sel.upper).card : ℝ) ≤ (1 / 10 : ℝ) * (sel.rhoThird : ℝ) := by
  have hcore := c1215ten_cFive_mul_card_S1_lt sel hK hzD
  have hanonneg : (0 : ℝ) ≤ ((c1215S1 sel.upper).card : ℝ) :=
    Nat.cast_nonneg _
  have hten : 10 * ((c1215S1 sel.upper).card : ℝ) ≤
      10 * K.cFive * ((c1215S1 sel.upper).card : ℝ) := by
    refine mul_le_mul_of_nonneg_right ?_ hanonneg
    calc (10 : ℝ) = 10 * 1 := by norm_num
      _ ≤ 10 * K.cFive :=
        mul_le_mul_of_nonneg_left K.one_le_cFive (by norm_num)
  have hlt : 10 * ((c1215S1 sel.upper).card : ℝ) < (sel.rhoThird : ℝ) :=
    lt_of_le_of_lt hten hcore
  have h := mul_le_mul_of_nonneg_left (le_of_lt hlt)
    (by norm_num : (0 : ℝ) ≤ 1 / 10)
  rwa [← mul_assoc, show (1 / 10 : ℝ) * 10 = 1 by norm_num, one_mul] at h

/-! ## The sets counted by `v*`, and the printed set `S2` -/

/-- The set of particle lines counted by Definition 12.12(3)'s `v*_z`: those
`p` in `S` that "are either connected to a cycle via `M~_[z:z0]`, or are
connected to another particle line `p'` in `r(M_{l1-1})` via `M~_[z:z0]`". -/
noncomputable def c1215ConnectedSet
    (sel : Definition1212Upper data hbond Rf gamma K)
    (zeta : ThinLayer data.bounds) : Finset M.Line := by
  classical
  exact sel.lineSet.filter fun p =>
    M.LineConnectedToCycleWithin hbond
        (Rf.atomsThinIcc zeta sel.zetaZero) p ∨
      ∃ q ∈ data.linesCrossingAt sel.layerBelow, q ≠ p ∧
        M.LinesConnectedVia (Rf.atomsThinIcc zeta sel.zetaZero) p q

/-- Membership in the set counted by `v*_z`. -/
theorem c1215mem_connectedSet
    (sel : Definition1212Upper data hbond Rf gamma K)
    (zeta : ThinLayer data.bounds) (p : M.Line) :
    p ∈ c1215ConnectedSet sel zeta ↔
      p ∈ sel.lineSet ∧
        (M.LineConnectedToCycleWithin hbond
            (Rf.atomsThinIcc zeta sel.zetaZero) p ∨
          ∃ q ∈ data.linesCrossingAt sel.layerBelow, q ≠ p ∧
            M.LinesConnectedVia (Rf.atomsThinIcc zeta sel.zetaZero) p q) := by
  classical
  unfold c1215ConnectedSet
  exact Finset.mem_filter

/-- The set counted by `v*_z` is a subset of `S`. -/
theorem c1215connectedSet_subset
    (sel : Definition1212Upper data hbond Rf gamma K)
    (zeta : ThinLayer data.bounds) :
    c1215ConnectedSet sel zeta ⊆ sel.lineSet := by
  intro p hp
  exact ((c1215mem_connectedSet sel zeta p).mp hp).1

/-- Definition 12.12(3): the set just defined is counted by `v*_z`. -/
theorem c1215card_connectedSet
    (sel : Definition1212Upper data hbond Rf gamma K)
    (zeta : ThinLayer data.bounds) :
    (c1215ConnectedSet sel zeta).card = sel.vStar zeta := by
  classical
  unfold c1215ConnectedSet Definition1212Upper.vStar definition1212VStar
  refine congrArg Finset.card ?_
  ext p
  simp only [Finset.mem_filter]

/-- The thin layers `z` of Definition 12.8 with `zD < z <= z0`, that is the
range of the printed clause "does not have the same property if `zD` is
replaced by any `z > zD`". -/
noncomputable def c1215AboveSet (bounds : LayerBounds) (g : ℕ)
    (zetaD zetaZero : ThinLayer bounds) : Finset (ThinLayer bounds) := by
  classical
  exact (layerSelectionAdmissibleThin bounds g).filter fun xi =>
    zetaD.Lt xi ∧ xi.Le zetaZero

/-- Membership in the range `zD < z <= z0`. -/
theorem c1215mem_aboveSet (bounds : LayerBounds) (g : ℕ)
    (zetaD zetaZero xi : ThinLayer bounds) :
    xi ∈ c1215AboveSet bounds g zetaD zetaZero ↔
      xi.index < g + 2 ∧ zetaD.Lt xi ∧ xi.Le zetaZero := by
  classical
  unfold c1215AboveSet
  rw [Finset.mem_filter, layerSelection_mem_admissibleThin]

/-- The range `zD < z <= z0` consists of thin layers of Definition 12.8. -/
theorem c1215aboveSet_subset (bounds : LayerBounds) (g : ℕ)
    (zetaD zetaZero : ThinLayer bounds) :
    c1215AboveSet bounds g zetaD zetaZero ⊆
      layerSelectionAdmissibleThin bounds g := by
  classical
  unfold c1215AboveSet
  exact Finset.filter_subset _ _

/-- The printed set `S2`, page 148: "the set of `p` in `S` that is either
connected to a cycle within `M~_[zD:z0]` or satisfies `p ~_zD p'` for some
other `p'` in `r(M_{l1-1})`, but does not have the same property if `zD` is
replaced by any `z > zD`". -/
noncomputable def c1215S2 (sel : Definition1212Upper data hbond Rf gamma K)
    (zetaD : ThinLayer data.bounds) : Finset M.Line := by
  classical
  exact (c1215ConnectedSet sel zetaD).filter fun p =>
    ∀ xi ∈ c1215AboveSet data.bounds gamma zetaD sel.zetaZero,
      p ∉ c1215ConnectedSet sel xi

/-- Membership in `S2`. -/
theorem c1215mem_S2 (sel : Definition1212Upper data hbond Rf gamma K)
    (zetaD : ThinLayer data.bounds) (p : M.Line) :
    p ∈ c1215S2 sel zetaD ↔
      p ∈ c1215ConnectedSet sel zetaD ∧
        ∀ xi ∈ c1215AboveSet data.bounds gamma zetaD sel.zetaZero,
          p ∉ c1215ConnectedSet sel xi := by
  classical
  unfold c1215S2
  exact Finset.mem_filter

/-- `S2` is a subset of `S`. -/
theorem c1215S2_subset_lineSet
    (sel : Definition1212Upper data hbond Rf gamma K)
    (zetaD : ThinLayer data.bounds) : c1215S2 sel zetaD ⊆ sel.lineSet := by
  intro p hp
  exact c1215connectedSet_subset sel zetaD ((c1215mem_S2 sel zetaD p).mp hp).1

/-- **The printed `S1 cap S2 = empty`**, page 148: `S2` is contained in `S`,
which is disjoint from `S1`. -/
theorem c1215disjoint_S1_S2 (sel : Definition1212Upper data hbond Rf gamma K)
    (zetaD : ThinLayer data.bounds) :
    Disjoint (c1215S1 sel) (c1215S2 sel zetaD) :=
  Finset.disjoint_right.mpr fun _ hp =>
    c1215not_mem_S1_of_mem_lineSet (c1215S2_subset_lineSet sel zetaD hp)

/-- `S2` is what remains of the set counted by `v*_{zD}` after removing the
sets counted by `v*_z` for the thin layers `zD < z <= z0`. -/
theorem c1215S2_eq_sdiff (sel : Definition1212Upper data hbond Rf gamma K)
    (zetaD : ThinLayer data.bounds) :
    c1215S2 sel zetaD =
      c1215ConnectedSet sel zetaD \
        (c1215AboveSet data.bounds gamma zetaD sel.zetaZero).biUnion
          fun xi => c1215ConnectedSet sel xi := by
  classical
  ext p
  rw [c1215mem_S2, Finset.mem_sdiff, Finset.mem_biUnion]
  constructor
  · rintro ⟨hp, hall⟩
    refine ⟨hp, ?_⟩
    rintro ⟨xi, hxi, hmem⟩
    exact hall xi hxi hmem
  · rintro ⟨hp, hnot⟩
    exact ⟨hp, fun xi hxi hmem => hnot ⟨xi, hxi, hmem⟩⟩

/-- **The printed `|S2| >= (0.9) rho'''`**, page 148.

The printed input is (12.25): each thin layer `z` with `zD < z <= z0` has
`n(z) > n(zD)`, so its `v*_z` is at most `(C5*)^{-1} . v*_{zD} =
(C5*)^{-1} . rho'''`, and there are at most as many such thin layers as
there are thin layers in all.  The printed relation between `C5*` and that
number then makes the total at most `(1/10) rho'''`. -/
theorem c1215card_S2_ge (sel : Definition1212 data hbond Rf gamma K)
    (hK : C1215Constants data.bounds gamma K)
    {zetaD : ThinLayer data.bounds} (hzD : sel.zetaD = some zetaD) :
    (9 / 10 : ℝ) * (sel.rhoThird : ℝ) ≤
      ((c1215S2 sel.upper zetaD).card : ℝ) := by
  classical
  have hcFivePos : (0 : ℝ) < K.cFive :=
    lt_of_lt_of_le zero_lt_one K.one_le_cFive
  have hinvnonneg : (0 : ℝ) ≤ K.cFive⁻¹ := le_of_lt (inv_pos.mpr hcFivePos)
  have htnonneg : (0 : ℝ) ≤ (sel.rhoThird : ℝ) := Nat.cast_nonneg _
  have hcardEq : (c1215ConnectedSet sel.upper zetaD).card = sel.rhoThird := by
    rw [c1215card_connectedSet, c1215rhoThird_eq sel hzD]
  have hsplit :
      sel.rhoThird ≤ (c1215S2 sel.upper zetaD).card +
        ∑ xi ∈ c1215AboveSet data.bounds gamma zetaD sel.upper.zetaZero,
          (c1215ConnectedSet sel.upper xi).card := by
    have h1 := Finset.card_sdiff_add_card_inter
      (c1215ConnectedSet sel.upper zetaD)
      ((c1215AboveSet data.bounds gamma zetaD sel.upper.zetaZero).biUnion
        fun xi => c1215ConnectedSet sel.upper xi)
    have h2 : ((c1215ConnectedSet sel.upper zetaD) ∩
        ((c1215AboveSet data.bounds gamma zetaD sel.upper.zetaZero).biUnion
          fun xi => c1215ConnectedSet sel.upper xi)).card ≤
        ((c1215AboveSet data.bounds gamma zetaD sel.upper.zetaZero).biUnion
          fun xi => c1215ConnectedSet sel.upper xi).card :=
      Finset.card_le_card Finset.inter_subset_right
    have h3 :
        ((c1215AboveSet data.bounds gamma zetaD sel.upper.zetaZero).biUnion
          fun xi => c1215ConnectedSet sel.upper xi).card ≤
          ∑ xi ∈ c1215AboveSet data.bounds gamma zetaD sel.upper.zetaZero,
            (c1215ConnectedSet sel.upper xi).card :=
      Finset.card_biUnion_le
    have h4 := c1215S2_eq_sdiff sel.upper zetaD
    rw [h4, hcardEq] at *
    omega
  have hRsplit : (sel.rhoThird : ℝ) ≤ ((c1215S2 sel.upper zetaD).card : ℝ) +
      ∑ xi ∈ c1215AboveSet data.bounds gamma zetaD sel.upper.zetaZero,
        ((c1215ConnectedSet sel.upper xi).card : ℝ) := by
    have h := (Nat.cast_le (α := ℝ)).mpr hsplit
    push_cast at h
    exact h
  have hterm : ∀ xi ∈ c1215AboveSet data.bounds gamma zetaD
      sel.upper.zetaZero,
      ((c1215ConnectedSet sel.upper xi).card : ℝ) ≤
        K.cFive⁻¹ * (sel.rhoThird : ℝ) := by
    intro xi hxi
    rw [c1215mem_aboveSet] at hxi
    obtain ⟨hadm, hlt, hle⟩ := hxi
    have h1 := sel.v_lt zetaD hzD xi hadm hlt hle
    have h2 := definition1212_v_chain sel zetaD hzD xi hadm hlt
    rw [c1215card_connectedSet, c1215rhoThird_eq sel hzD]
    exact le_of_lt (lt_of_lt_of_le h1 h2)
  have hNc5 :
      ((layerSelectionAdmissibleThin data.bounds gamma).card : ℝ) *
        K.cFive⁻¹ ≤ 1 / 10 := by
    have h := mul_le_mul_of_nonneg_right hK.ten_thin_le_cFive hinvnonneg
    rw [mul_inv_cancel₀ (ne_of_gt hcFivePos), mul_assoc] at h
    have h2 := mul_le_mul_of_nonneg_left h (by norm_num : (0 : ℝ) ≤ 1 / 10)
    rwa [← mul_assoc, show (1 / 10 : ℝ) * 10 = 1 by norm_num, one_mul,
      mul_one] at h2
  have hsum :
      (∑ xi ∈ c1215AboveSet data.bounds gamma zetaD sel.upper.zetaZero,
        ((c1215ConnectedSet sel.upper xi).card : ℝ)) ≤
      (1 / 10 : ℝ) * (sel.rhoThird : ℝ) := by
    have hb1 := Finset.sum_le_sum hterm
    rw [Finset.sum_const, nsmul_eq_mul] at hb1
    have hTle :
        (((c1215AboveSet data.bounds gamma zetaD sel.upper.zetaZero).card :
            ℕ) : ℝ) ≤
          ((layerSelectionAdmissibleThin data.bounds gamma).card : ℝ) := by
      have hcard := Finset.card_le_card
        (c1215aboveSet_subset data.bounds gamma zetaD sel.upper.zetaZero)
      exact_mod_cast hcard
    refine le_trans hb1 ?_
    calc (((c1215AboveSet data.bounds gamma zetaD sel.upper.zetaZero).card :
            ℕ) : ℝ) * (K.cFive⁻¹ * (sel.rhoThird : ℝ))
        ≤ ((layerSelectionAdmissibleThin data.bounds gamma).card : ℝ) *
            (K.cFive⁻¹ * (sel.rhoThird : ℝ)) :=
          mul_le_mul_of_nonneg_right hTle (mul_nonneg hinvnonneg htnonneg)
      _ = (((layerSelectionAdmissibleThin data.bounds gamma).card : ℝ) *
            K.cFive⁻¹) * (sel.rhoThird : ℝ) := by rw [mul_assoc]
      _ ≤ (1 / 10 : ℝ) * (sel.rhoThird : ℝ) :=
          mul_le_mul_of_nonneg_right hNc5 htnonneg
  have hgoal : (9 / 10 : ℝ) * (sel.rhoThird : ℝ) +
      (1 / 10 : ℝ) * (sel.rhoThird : ℝ) ≤
        ((c1215S2 sel.upper zetaD).card : ℝ) +
          (1 / 10 : ℝ) * (sel.rhoThird : ℝ) := by
    have hcollapse : (9 / 10 : ℝ) * (sel.rhoThird : ℝ) +
        (1 / 10 : ℝ) * (sel.rhoThird : ℝ) = (sel.rhoThird : ℝ) := by
      rw [← add_mul]
      norm_num
    rw [hcollapse]
    exact le_trans hRsplit (add_le_add le_rfl hsum)
  exact (add_le_add_iff_right ((1 / 10 : ℝ) * (sel.rhoThird : ℝ))).mp hgoal

/-! ## The printed set `S3` and the printed counting argument -/

/-- A choice of the printed `p'`: a particle line of `r(M_{l1-1})` other than
`p` with `p ~_z p'`, whenever one exists.  This is the map that the printed
argument follows when it says "each `p'` would lead to a unique `p`". -/
noncomputable def c1215Partner
    (sel : Definition1212Upper data hbond Rf gamma K)
    (zeta : ThinLayer data.bounds) (p : M.Line) : M.Line := by
  classical
  exact if h : ∃ q, q ∈ data.linesCrossingAt sel.layerBelow ∧ q ≠ p ∧
      M.LinesConnectedVia (Rf.atomsThinIcc zeta sel.zetaZero) p q then
    h.choose else p

/-- The defining properties of the chosen `p'`. -/
theorem c1215partner_spec (sel : Definition1212Upper data hbond Rf gamma K)
    (zeta : ThinLayer data.bounds) {p : M.Line}
    (h : ∃ q, q ∈ data.linesCrossingAt sel.layerBelow ∧ q ≠ p ∧
      M.LinesConnectedVia (Rf.atomsThinIcc zeta sel.zetaZero) p q) :
    c1215Partner sel zeta p ∈ data.linesCrossingAt sel.layerBelow ∧
      c1215Partner sel zeta p ≠ p ∧
        M.LinesConnectedVia (Rf.atomsThinIcc zeta sel.zetaZero) p
          (c1215Partner sel zeta p) := by
  classical
  unfold c1215Partner
  rw [dite_eq_left h]
  exact h.choose_spec

/-- The printed set `S3`, page 148: "same as `S2`, but with the extra
restriction `p' not in S1` in the relation `p ~_zD p'` above". -/
noncomputable def c1215S3 (sel : Definition1212Upper data hbond Rf gamma K)
    (zetaD : ThinLayer data.bounds) : Finset M.Line := by
  classical
  exact (c1215S2 sel zetaD).filter fun p =>
    M.LineConnectedToCycleWithin hbond
        (Rf.atomsThinIcc zetaD sel.zetaZero) p ∨
      ∃ q ∈ data.linesCrossingAt sel.layerBelow, q ∉ c1215S1 sel ∧ q ≠ p ∧
        M.LinesConnectedVia (Rf.atomsThinIcc zetaD sel.zetaZero) p q

/-- Membership in `S3`. -/
theorem c1215mem_S3 (sel : Definition1212Upper data hbond Rf gamma K)
    (zetaD : ThinLayer data.bounds) (p : M.Line) :
    p ∈ c1215S3 sel zetaD ↔
      p ∈ c1215S2 sel zetaD ∧
        (M.LineConnectedToCycleWithin hbond
            (Rf.atomsThinIcc zetaD sel.zetaZero) p ∨
          ∃ q ∈ data.linesCrossingAt sel.layerBelow, q ∉ c1215S1 sel ∧
            q ≠ p ∧ M.LinesConnectedVia
              (Rf.atomsThinIcc zetaD sel.zetaZero) p q) := by
  classical
  unfold c1215S3
  exact Finset.mem_filter

/-- `S3` is a subset of `S2`, since the printed extra restriction only
strengthens the positive clause of the definition of `S2`. -/
theorem c1215S3_subset_S2 (sel : Definition1212Upper data hbond Rf gamma K)
    (zetaD : ThinLayer data.bounds) :
    c1215S3 sel zetaD ⊆ c1215S2 sel zetaD := by
  intro p hp
  exact ((c1215mem_S3 sel zetaD p).mp hp).1

/-- A line of `S2` outside `S3` fails the printed restricted property. -/
theorem c1215not_S3_property
    (sel : Definition1212Upper data hbond Rf gamma K)
    (zetaD : ThinLayer data.bounds) {p : M.Line}
    (hp2 : p ∈ c1215S2 sel zetaD) (hp3 : p ∉ c1215S3 sel zetaD) :
    ¬ (M.LineConnectedToCycleWithin hbond
          (Rf.atomsThinIcc zetaD sel.zetaZero) p ∨
        ∃ q ∈ data.linesCrossingAt sel.layerBelow, q ∉ c1215S1 sel ∧
          q ≠ p ∧ M.LinesConnectedVia
            (Rf.atomsThinIcc zetaD sel.zetaZero) p q) := by
  intro hyes
  exact hp3 ((c1215mem_S3 sel zetaD p).mpr ⟨hp2, hyes⟩)

/-- A line of `S2` outside `S3` is not connected to a cycle, so the printed
`p'` exists for it. -/
theorem c1215exists_partner
    (sel : Definition1212Upper data hbond Rf gamma K)
    (zetaD : ThinLayer data.bounds) {p : M.Line}
    (hp2 : p ∈ c1215S2 sel zetaD) (hp3 : p ∉ c1215S3 sel zetaD) :
    ∃ q, q ∈ data.linesCrossingAt sel.layerBelow ∧ q ≠ p ∧
      M.LinesConnectedVia (Rf.atomsThinIcc zetaD sel.zetaZero) p q := by
  have hnot := c1215not_S3_property sel zetaD hp2 hp3
  have hmem2 := (c1215mem_S2 sel zetaD p).mp hp2
  have hconn := (c1215mem_connectedSet sel zetaD p).mp hmem2.1
  rcases hconn.2 with hcycle | ⟨q, hq, hne, hlink⟩
  · exact absurd (Or.inl hcycle) hnot
  · exact ⟨q, hq, hne, hlink⟩

/-- The printed "if `p ~_zD p'` for some `p'` in `S1`": the chosen `p'` of a
line of `S2` outside `S3` must belong to `S1`. -/
theorem c1215partner_mem_S1
    (sel : Definition1212Upper data hbond Rf gamma K)
    (zetaD : ThinLayer data.bounds) {p : M.Line}
    (hp2 : p ∈ c1215S2 sel zetaD) (hp3 : p ∉ c1215S3 sel zetaD) :
    c1215Partner sel zetaD p ∈ c1215S1 sel := by
  have hnot := c1215not_S3_property sel zetaD hp2 hp3
  obtain ⟨hmemq, hneq, hlinkq⟩ :=
    c1215partner_spec sel zetaD (c1215exists_partner sel zetaD hp2 hp3)
  by_contra hS1
  exact hnot (Or.inr ⟨c1215Partner sel zetaD p, hmemq, hS1, hneq, hlinkq⟩)

/-- **The printed "each `p'` would lead to a unique `p`, unless two `p` are
`~_zD` with the same `p'`, in which case these two `p` are `~_zD` with each
other and they will belong to `S3`"**, page 148.

Since `~_zD` is an equivalence relation, two lines of `S2` outside `S3` with
the same chosen `p'` are themselves `~_zD`; each lies in `S` and hence not in
`S1`, so each would satisfy the restricted property and belong to `S3`. -/
theorem c1215partner_injOn
    (sel : Definition1212Upper data hbond Rf gamma K)
    (zetaD : ThinLayer data.bounds)
    (hRemark : c1215Remark105 M (Rf.atomsThinIcc zetaD sel.zetaZero))
    {p₁ p₂ : M.Line} (h₁ : p₁ ∈ c1215S2 sel zetaD)
    (h₁' : p₁ ∉ c1215S3 sel zetaD) (h₂ : p₂ ∈ c1215S2 sel zetaD)
    (h₂' : p₂ ∉ c1215S3 sel zetaD)
    (heq : c1215Partner sel zetaD p₁ = c1215Partner sel zetaD p₂) :
    p₁ = p₂ := by
  obtain ⟨-, -, hlink₁⟩ :=
    c1215partner_spec sel zetaD (c1215exists_partner sel zetaD h₁ h₁')
  obtain ⟨-, -, hlink₂⟩ :=
    c1215partner_spec sel zetaD (c1215exists_partner sel zetaD h₂ h₂')
  rw [heq] at hlink₁
  have hsymm : M.LinesConnectedVia (Rf.atomsThinIcc zetaD sel.zetaZero)
      (c1215Partner sel zetaD p₂) p₂ :=
    M.linesConnectedVia_symm _ hlink₂
  have htrans : M.LinesConnectedVia (Rf.atomsThinIcc zetaD sel.zetaZero)
      p₁ p₂ := c1215thinConnected_trans hRemark hlink₁ hsymm
  by_contra hne
  have hmemLine := c1215S2_subset_lineSet sel zetaD h₂
  have hcross : p₂ ∈ data.linesCrossingAt sel.layerBelow :=
    definition1212LineSet_subset data Rf sel.layerBelow sel.layerOne
      sel.thinIndex hmemLine
  have hS1 : p₂ ∉ c1215S1 sel := c1215not_mem_S1_of_mem_lineSet hmemLine
  exact c1215not_S3_property sel zetaD h₁ h₁'
    (Or.inr ⟨p₂, hcross, hS1, fun hEq => hne hEq.symm, htrans⟩)

/-- **The printed `|S3| >= |S2| - |S1|`**, page 148, in the exception form of
the `(PL)` counting scheme: the lines of `S2` outside `S3` map injectively
into `S1`. -/
theorem c1215card_S2_le_card_S1_add_card_S3
    (sel : Definition1212Upper data hbond Rf gamma K)
    (zetaD : ThinLayer data.bounds)
    (hRemark : c1215Remark105 M (Rf.atomsThinIcc zetaD sel.zetaZero)) :
    (c1215S2 sel zetaD).card ≤
      (c1215S1 sel).card + (c1215S3 sel zetaD).card :=
  plexcCardLeOfInjOn (c1215S2 sel zetaD) (c1215S3 sel zetaD)
    (c1215Partner sel zetaD) (c1215S1 sel)
    (fun _ hp hp3 => c1215partner_mem_S1 sel zetaD hp hp3)
    (fun _ h₁ _ h₂ hn₁ hn₂ heq =>
      c1215partner_injOn sel zetaD hRemark h₁ hn₁ h₂ hn₂ heq)

/-- **The printed `|S3| >= |S2| - |S1| >= (0.8) rho'''`**, page 148. -/
theorem c1215card_S3_ge (sel : Definition1212 data hbond Rf gamma K)
    (hK : C1215Constants data.bounds gamma K)
    {zetaD : ThinLayer data.bounds} (hzD : sel.zetaD = some zetaD)
    (hRemark : c1215Remark105 M
      (Rf.atomsThinIcc zetaD sel.upper.zetaZero)) :
    (8 / 10 : ℝ) * (sel.rhoThird : ℝ) ≤
      ((c1215S3 sel.upper zetaD).card : ℝ) := by
  have hcount := c1215card_S2_le_card_S1_add_card_S3 sel.upper zetaD hRemark
  have hcast : ((c1215S2 sel.upper zetaD).card : ℝ) ≤
      ((c1215S1 sel.upper).card : ℝ) +
        ((c1215S3 sel.upper zetaD).card : ℝ) := by
    exact_mod_cast hcount
  have hchain : (9 / 10 : ℝ) * (sel.rhoThird : ℝ) ≤
      ((c1215S3 sel.upper zetaD).card : ℝ) +
        (1 / 10 : ℝ) * (sel.rhoThird : ℝ) := by
    calc (9 / 10 : ℝ) * (sel.rhoThird : ℝ)
        ≤ ((c1215S2 sel.upper zetaD).card : ℝ) := c1215card_S2_ge sel hK hzD
      _ ≤ ((c1215S1 sel.upper).card : ℝ) +
            ((c1215S3 sel.upper zetaD).card : ℝ) := hcast
      _ ≤ (1 / 10 : ℝ) * (sel.rhoThird : ℝ) +
            ((c1215S3 sel.upper zetaD).card : ℝ) :=
          add_le_add (c1215card_S1_le_tenth sel hK hzD) le_rfl
      _ = ((c1215S3 sel.upper zetaD).card : ℝ) +
            (1 / 10 : ℝ) * (sel.rhoThird : ℝ) := add_comm _ _
  have hcollapse : (8 / 10 : ℝ) * (sel.rhoThird : ℝ) +
      (1 / 10 : ℝ) * (sel.rhoThird : ℝ) =
        (9 / 10 : ℝ) * (sel.rhoThird : ℝ) := by
    rw [← add_mul]
    norm_num
  rw [← hcollapse] at hchain
  exact (add_le_add_iff_right ((1 / 10 : ℝ) * (sel.rhoThird : ℝ))).mp hchain

end RawIncidence

end Boltzmann.Molecule
