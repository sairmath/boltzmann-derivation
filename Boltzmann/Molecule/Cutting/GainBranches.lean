module

public import Boltzmann.Molecule.Connections
public import Boltzmann.Molecule.Cutting.RefinedLayers

/-!
# Section 12.1-12.3: the preliminary gain branches

Locked source: arXiv:2408.07818v3, printed pages 129-136.

This file formalizes the `(PL)` argument of the proof of Proposition 12.3
(printed page 130), Definition 12.4 (printed page 132), and the ESTIMATE
CLAUSES of Propositions 12.3, 12.5 and 12.11 (printed pages 129, 132 and
140).

## Proposition 12.3, printed page 129, verbatim

> "Now, with the UP algorithm, we can already prove the first simple case of
> Proposition 9.7, namely when `|H| >= (C12*)^(-1) . rho`, see Proposition
> 12.3.  In this case the proof is easy due to the positive term `|H|` in
> (9.51).
>
> Proposition 12.3.  Proposition 9.7 is true in the case when
> `|H| >= (C12*)^(-1) . rho`."

## The `(PL)` argument, printed page 130, verbatim

> "Proof.  Under the assumption `|H| >= (C12*)^(-1) rho`, we simply cut the
> whole molecule `M` using UP.  By Definition 9.4 we know that
> `#bad = #{4} + #ee`, where `#ee` is the number of empty ends.  Recall (9.51)
> in Proposition 9.7.  We shall prove that `nu := |H| - #{4} - #ee >= 0`, and
> that (note that `d - 1 >= 1` and `C13* >> C12*`, so (12.2) is stronger than
> (9.51))
>
>       `(v/2) . #good + nu >= (v/8) . (C12*)^(-1) . rho`.            (12.2)
>
>   In the proof below, in Part 1 we will show `nu >= 0` by using Proposition
> 12.2 and bounding the number of connected components of `M` by `|H|` (the
> empty ends will be trivial), which is done by repeatedly iterating
> Proposition 10.4 (5)-(7) and showing that every component of `M` must
> intersect a particle line in `H`, a process we call the `(PL)` argument
> below. [...]
>   Proof part 1.  We first prove `nu >= 0`.  By Proposition 12.2 (2) we have
> `#{4} <= #comp`, where `#comp` is the number of components of `M`, so it
> suffices to show `#comp + #ee <= |H|`.  Here we present an argument which
> will be used many times later in different variants, which we refer to as
> the `(PL)` argument below (see Figure 43).  Start from any component `W` of
> `M`; by Proposition 10.4 (5), this `W` must intersect a particle line
> `p in p(M_l')` for some `l'`.  By Proposition 10.4 (7), this `p` is equal to
> or connected to some `p' in r(M_l'+1)` via `M_l'+1`; in either case `p'` also
> intersects `W` (note that each particle line can intersect at most one
> component of `M`, see Remark 10.5).  We then replace `p` by `p'` and repeat
> the same argument to get `p'' in r(M_l'+2)` and so on, in the end we see that
> `W` must intersect a particle line `q in r(M_l) = H` (in particular this
> `q in H` is not an empty end).  Since each `q` intersects at most one
> component of `M`, this shows that `#comp` is bounded by the number of
> particle lines in `H` that are not empty ends.
>   On the other hand, if `p` is any particle line which is an empty end, then
> `p in p(M_l')` for some `l'`, and contains no atom; by repeating Proposition
> 10.4 (7) we know that `p` must also belong to `H`.  This means that `#ee` is
> equal to the number of particle lines in `H` that are empty ends, so putting
> together we obtain that `#comp + #ee <= |H|`, as desired."

Figure 43, printed page 130, verbatim:

> "Figure 43.  The `(PL)` argument in the proof of Proposition 12.3: start
> from the blue particle line `p` intersecting a component of `M_l'` (green
> dotted circle, green edges) that is a subset of `W`.  This `p` is connected
> to the red particle line `p'` via `M_l'+1`, leading to a larger component of
> `M_[l':l'+1]` (pink dotted circle, pink edges) that is also a subset of `W`
> and now intersects `p'`; then connect `p'` to another particle line `p''`,
> and so on.  This argument will be used in a few variants below (e.g.
> Proposition 12.13 relying on Proposition 12.9)."

## The Proposition 10.4 clauses used, printed pages 96-97, verbatim

> "(5) Each particle line `p` must belong to some `p(M_l')` for some `l'`.  If
>      `p` intersects `M_l'` (Definition 3.19), then `p in p(M_l')`.  If `p`
>      contains an atom in both `M_l1` and `M_l2`, then `p in p(M_l')` for all
>      `l' in [l1 : l2]`.
>  (6) We have `r(M_l) = H`, and `r(M_l') = p(M_l') cap p(M_l'+1)` for
>      `1 <= l' <= l - 1`.  Define also `r(M_0) = H_0`.
>  (7) For `1 <= l' <= l`, each component of `M_l'` must intersect a particle
>      line in `r(M_l')`.  Each particle line in `p(M_l')` is either connected
>      to a particle line in `r(M_l')` via `M_l'`, or belongs to `r(M_l')`.
>      See Figure 9."

Remark 10.5, printed page 98, verbatim:

> "Remark 10.5.  Let `A` be a layer interval `M_[l1:l2]` (Definition 10.3), or
> any union of connected components of a layer interval, or the same for thin
> layers (defined in Definition 12.8 below).  It is easy to see that: for any
> atoms `n, n'` in `A` that belong to the same particle line, and any atom `m`
> in the same particle line between `n` and `n'`, we must have `m in A`.  This
> implies that (i) any particle line `p` can intersect at most one component of
> `A`, and (ii) if two particle lines `p1, p2` are both connected to a particle
> line `p` via `A` (Definition 3.19), then `p1` and `p2` are also connected via
> `A`.  This is used in the proof of Proposition 10.4 (9) above; see Figure
> 19."

## What is proved and what is only stated

Everything in the `(PL)` section below is proved: the four Proposition 10.4
inputs enter as the named fields of `plHypotheses`, and the iteration up the
layers, the two counting halves, and the resulting bound
`#comp + #ee <= |H|` are theorems.

Definition 12.4 is a definition.  Of Propositions 12.3, 12.5 and 12.11 only
the estimate clause is stated, as the predicates `proposition123Estimate`,
`proposition125Estimate` and `proposition1211Estimate` on a ledger of the
printed numerical quantities.  Each of the three printed propositions says
"Proposition 9.7 is true" in some case, and Proposition 9.7 asserts four
things at once:

  * there exists an operation sequence (Definition 8.10);
  * it produces at most `C^|M| . |log e|^(C* . rho)` total sub-cases;
  * in each sub-case `M'` contains only good, normal and bad elementary
    molecules (Definition 9.4);
  * the estimate (9.51) holds, with an extra term `-C* . |H|` on the right
    hand side when `M` lies in the error class `F^err_(Lambda l)`.

Only the last of these, and only in its main-class form, is formalized here;
the first three clauses and the error-class variant are NOT.  Neither are the
proofs of the estimate clauses, which need the whole integral apparatus of
Sections 7-9, not available in this combinatorial development.  The two
printed reductions between the estimates (9.51), (12.2) and (12.7) are
proved.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

namespace RawIncidence

variable {M : RawIncidence}

/-! ## The `(PL)` argument: components, lines and the Proposition 10.4 inputs -/

/-- "`W` must intersect a particle line `p`": a connected component of the
whole molecule, presented as a class of the bond-component quotient of
`M.atomFinset`, meets a particle line.

This is Definition 3.19's intersection relation of a particle line with an
atom set, read for the atom set of one component. -/
def plComponentMeetsLine (M : RawIncidence)
    (comp : M.BondComponent M.atomFinset) (line : M.Line) : Prop :=
  ∃ atom : M.AtomIn M.atomFinset,
    M.atomBondComponent M.atomFinset atom = comp ∧ M.AtomOnLine atom.1 line

/-- The structural inputs that the `(PL)` argument consumes.

Each field is one clause of Proposition 10.4 or of Remark 10.5, printed pages
96-98; the names record which one.  Nothing else about the molecule is used by
the theorems below. -/
structure plHypotheses (M : RawIncidence) (data : LayerData M) : Prop where
  /-- **Proposition 10.4(5), first sentence**: "Each particle line `p` must
  belong to some `p(M_l')` for some `l'`." -/
  clauseFiveOccurs : ∀ line : M.Line,
    ∃ layer : AtomLayer data.bounds, data.LineOccursAt line layer
  /-- **Proposition 10.4(5), second sentence**: "If `p` intersects `M_l'`
  (Definition 3.19), then `p in p(M_l')`." -/
  clauseFiveIntersects : ∀ (layer : AtomLayer data.bounds) (line : M.Line),
    M.LineIntersectsAtomSet (data.atomsAt layer) line →
      data.LineOccursAt line layer
  /-- **Proposition 10.4(7), second sentence**: "Each particle line in
  `p(M_l')` is either connected to a particle line in `r(M_l')` via `M_l'`, or
  belongs to `r(M_l')`." -/
  clauseSeven : ∀ (layer : AtomLayer data.bounds) (line : M.Line),
    data.LineOccursAt line layer →
      data.LineCrossesAt line layer ∨
        ∃ line' : M.Line, data.LineCrossesAt line' layer ∧
          M.LinesConnectedVia (data.atomsAt layer) line line'
  /-- **Remark 10.5(i)**: "any particle line `p` can intersect at most one
  component of `A`", for `A` the whole molecule.  Equivalently, any two atoms
  of one particle line lie in one connected component. -/
  lineMeetsOneComponent : ∀ (line : M.Line) (a b : M.AtomIn M.atomFinset),
    M.AtomOnLine a.1 line → M.AtomOnLine b.1 line →
      M.SameBondComponentWithin M.atomFinset a b

/-- Bond connectivity inside a selected atom set persists in any larger atom
set: every bond used by a path inside `A` is still a bond inside `B`. -/
theorem plSameBondComponentWithin_mono (M : RawIncidence)
    {A B : Finset M.Atom} (hAB : A ⊆ B) {a b : M.AtomIn A}
    (h : M.SameBondComponentWithin A a b) :
    M.SameBondComponentWithin B ⟨a.1, hAB a.2⟩ ⟨b.1, hAB b.2⟩ := by
  induction h with
  | rel _ _ hxy => exact Relation.EqvGen.rel _ _ hxy
  | refl _ => exact Relation.EqvGen.refl _
  | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂

/-- Every atom set is contained in the atom set of the whole molecule. -/
theorem plSubset_atomFinset (M : RawIncidence) (A : Finset M.Atom) :
    A ⊆ M.atomFinset :=
  fun atom _ => M.mem_atomFinset atom

/-- Remark 10.5(i) in the form the `(PL)` argument uses it: if a component
meets a particle line, then *every* atom of that line lies in that component. -/
theorem plAtomBondComponent_eq_of_meetsLine (M : RawIncidence)
    {data : LayerData M} (hp : M.plHypotheses data)
    {comp : M.BondComponent M.atomFinset} {line : M.Line}
    (hmeet : M.plComponentMeetsLine comp line)
    {b : M.AtomIn M.atomFinset} (hb : M.AtomOnLine b.1 line) :
    M.atomBondComponent M.atomFinset b = comp := by
  obtain ⟨a, hac, ha⟩ := hmeet
  rw [← hac]
  exact (M.bondComponentMk_eq_iff M.atomFinset b a).mpr
    (hp.lineMeetsOneComponent line b a hb ha)

/-- "in either case `p'` also intersects `W`": a component that meets a
particle line also meets every particle line connected to it inside a layer. -/
theorem plComponentMeetsLine_of_connectedVia (M : RawIncidence)
    {data : LayerData M} (hp : M.plHypotheses data)
    {comp : M.BondComponent M.atomFinset} {line line' : M.Line}
    {A : Finset M.Atom} (hmeet : M.plComponentMeetsLine comp line)
    (hconn : M.LinesConnectedVia A line line') :
    M.plComponentMeetsLine comp line' := by
  obtain ⟨first, second, hfirst, hsecond, hfirstLine, hsecondLine, hsame⟩ :=
    hconn
  have hmono := M.plSameBondComponentWithin_mono (M.plSubset_atomFinset A)
    (a := ⟨first, hfirst⟩) (b := ⟨second, hsecond⟩) hsame
  refine ⟨⟨second, M.mem_atomFinset second⟩, ?_, hsecondLine⟩
  have hfirstComp :
      M.atomBondComponent M.atomFinset ⟨first, M.mem_atomFinset first⟩ =
        comp :=
    M.plAtomBondComponent_eq_of_meetsLine hp hmeet hfirstLine
  rw [← hfirstComp]
  exact ((M.bondComponentMk_eq_iff M.atomFinset
    ⟨second, M.mem_atomFinset second⟩
    ⟨first, M.mem_atomFinset first⟩).mpr hmono.symm)

/-- **Proposition 10.4(6)** in the representation of Definition 3.18: a line
that crosses layer `l'` occurs at layer `l' + 1`.  With the encoding of
equations (3.5) and (3.6) this is an arithmetic consequence, so it does not
have to be assumed. -/
theorem plLineOccursAt_succ_of_lineCrossesAt (data : LayerData M)
    {layer next : AtomLayer data.bounds} (hnext : next.1 = layer.1 + 1)
    {line : M.Line} (h : data.LineCrossesAt line layer) :
    data.LineOccursAt line next := by
  rw [data.lineCrossesAt_iff_endpointIndex] at h
  rw [data.lineOccursAt_iff_endpointIndex, hnext]
  omega

/-- The successor of a physical layer strictly below the top layer. -/
def plSuccLayer {bounds : LayerBounds} (layer : AtomLayer bounds)
    (hlt : layer.1 < bounds.ellHi) : AtomLayer bounds :=
  ⟨layer.1 + 1, by
    rw [Finset.mem_Icc]
    exact ⟨Nat.le_trans (AtomLayer.lower_le layer) (Nat.le_succ _), hlt⟩⟩

@[simp] theorem plSuccLayer_val {bounds : LayerBounds}
    (layer : AtomLayer bounds) (hlt : layer.1 < bounds.ellHi) :
    (plSuccLayer layer hlt).1 = layer.1 + 1 := rfl

/-- A physical layer whose index is the top index is the top layer. -/
theorem plEq_top_of_val_eq {bounds : LayerBounds} {layer : AtomLayer bounds}
    (h : layer.1 = bounds.ellHi) : layer = bounds.top :=
  Subtype.ext h

/-! ## The `(PL)` argument, first half: every component meets a root line -/

/-- One step of the `(PL)` argument: from a particle line in `p(M_l')` that
meets the component, Proposition 10.4(7) produces a particle line in `r(M_l')`
that still meets the component. -/
theorem plStep (M : RawIncidence) {data : LayerData M}
    (hp : M.plHypotheses data) {comp : M.BondComponent M.atomFinset}
    {layer : AtomLayer data.bounds} {line : M.Line}
    (hoccurs : data.LineOccursAt line layer)
    (hmeet : M.plComponentMeetsLine comp line) :
    ∃ line' : M.Line, data.LineCrossesAt line' layer ∧
      M.plComponentMeetsLine comp line' := by
  rcases hp.clauseSeven layer line hoccurs with hcross | ⟨line', hcross, hconn⟩
  · exact ⟨line, hcross, hmeet⟩
  · exact ⟨line', hcross, M.plComponentMeetsLine_of_connectedVia hp hmeet hconn⟩

/-- The iteration of the `(PL)` argument: "we then replace `p` by `p'` and
repeat the same argument to get `p'' in r(M_l'+2)` and so on, in the end we see
that `W` must intersect a particle line `q in r(M_l) = H`".

The natural number `fuel` bounds the number of remaining layers. -/
theorem plIterate (M : RawIncidence) {data : LayerData M}
    (hp : M.plHypotheses data) (comp : M.BondComponent M.atomFinset) :
    ∀ (fuel : ℕ) (layer : AtomLayer data.bounds) (line : M.Line),
      data.bounds.ellHi - layer.1 ≤ fuel → data.LineOccursAt line layer →
        M.plComponentMeetsLine comp line →
        ∃ q : M.Line, data.LineCrossesAt q data.bounds.top ∧
          M.plComponentMeetsLine comp q := by
  intro fuel
  induction fuel with
  | zero =>
      intro layer line hfuel hoccurs hmeet
      obtain ⟨line', hcross, hmeet'⟩ := M.plStep hp hoccurs hmeet
      have htop : layer = data.bounds.top := by
        refine plEq_top_of_val_eq ?_
        have := AtomLayer.le_upper layer
        omega
      rw [htop] at hcross
      exact ⟨line', hcross, hmeet'⟩
  | succ fuel ih =>
      intro layer line hfuel hoccurs hmeet
      obtain ⟨line', hcross, hmeet'⟩ := M.plStep hp hoccurs hmeet
      by_cases hval : layer.1 = data.bounds.ellHi
      · rw [plEq_top_of_val_eq hval] at hcross
        exact ⟨line', hcross, hmeet'⟩
      · have hlt : layer.1 < data.bounds.ellHi := by
          have := AtomLayer.le_upper layer
          omega
        refine ih (plSuccLayer layer hlt) line' ?_ ?_ hmeet'
        · simp only [plSuccLayer_val]
          omega
        · exact plLineOccursAt_succ_of_lineCrossesAt data
            (plSuccLayer_val layer hlt) hcross

/-- **The `(PL)` argument.**  Every connected component of the molecule meets
a root particle line, that is, a line of `H = r(M_l)`.

The starting line is produced by Proposition 10.4(5): a component contains an
atom, that atom lies on a particle line and in its own physical layer, so the
line intersects that layer and therefore occurs at it. -/
theorem plExists_rootLine_meeting (M : RawIncidence) {data : LayerData M}
    (hp : M.plHypotheses data) (htop : M.AtomsHaveTwoTopPorts)
    (comp : M.BondComponent M.atomFinset) :
    ∃ q : M.Line, data.IsRootLine q ∧ M.plComponentMeetsLine comp q := by
  obtain ⟨port, hport⟩ :
      ∃ port : M.Port, port ∈ M.topPortsAt (Quotient.out comp).1 := by
    have hcard := M.card_topPortsAt htop (Quotient.out comp).1
    exact Finset.card_pos.mp (by omega)
  rw [M.mem_topPortsAt] at hport
  set atom : M.AtomIn M.atomFinset := Quotient.out comp with hatom
  set line : M.Line := M.lineOfEdge (M.portEdge port) with hline
  have honLine : M.AtomOnLine atom.1 line := ⟨port, hport.1, rfl⟩
  have hmeet : M.plComponentMeetsLine comp line := by
    refine ⟨atom, ?_, honLine⟩
    exact Quotient.out_eq comp
  have hoccurs : data.LineOccursAt line (data.atomLayer atom.1) :=
    hp.clauseFiveIntersects (data.atomLayer atom.1) line
      ⟨atom.1, (data.mem_atomsAt _ _).mpr rfl, honLine⟩
  obtain ⟨q, hcross, hmeetq⟩ :=
    M.plIterate hp comp (data.bounds.ellHi - (data.atomLayer atom.1).1)
      (data.atomLayer atom.1) line (Nat.le_refl _) hoccurs hmeet
  exact ⟨q, (data.lineCrossesAt_top_iff_isRootLine q).mp hcross, hmeetq⟩

/-! ## The `(PL)` argument, second half: empty ends are root lines -/

/-- "any particle line which is an empty end": the unique bottom end of the
line, under Definition 3.6's bijection between lines and bottom ends, is an
empty end. -/
def plIsEmptyEndLine (M : RawIncidence) (hends : M.LineEndWellFormed)
    (line : M.Line) : Prop :=
  M.edgeForm (hends.bottomEndOf line).1 = .emptyEnd

/-- "and contains no atom": a particle line which is an empty end owns exactly
that one edge, and an empty end has no atomic port. -/
theorem plNot_atomOnLine_of_isEmptyEndLine (M : RawIncidence)
    (hpath : M.LinePathWellFormed) {line : M.Line}
    (hempty : M.plIsEmptyEndLine hpath.lineEnds line) (atom : M.Atom) :
    ¬ M.AtomOnLine atom line := by
  rintro ⟨port, _, howner⟩
  have hedges :=
    hpath.edgesOfLine_eq_singleton_of_bottom_emptyEnd line hempty
  have hmem : M.portEdge port ∈ M.edgesOfLine line := by
    rw [M.mem_edgesOfLine]
    exact howner
  rw [hedges, Finset.mem_singleton] at hmem
  have hno : M.portsOfEdge (hpath.lineEnds.bottomEndOf line).1 = ∅ :=
    M.portsOfEdge_eq_empty_of_emptyEnd hpath.emptyEndArity hempty
  have hportMem : port ∈ M.portsOfEdge (hpath.lineEnds.bottomEndOf line).1 := by
    rw [M.mem_portsOfEdge]
    exact hmem
  rw [hno] at hportMem
  exact absurd hportMem (Finset.notMem_empty port)

/-- "by repeating Proposition 10.4 (7) we know that `p` must also belong to
`H`", for an atom-free particle line: Proposition 10.4(7)'s connection
alternative is impossible, so the line crosses every layer at which it
occurs. -/
theorem plIterateEmptyEnd (M : RawIncidence) {data : LayerData M}
    (hp : M.plHypotheses data) (hpath : M.LinePathWellFormed) {line : M.Line}
    (hempty : M.plIsEmptyEndLine hpath.lineEnds line) :
    ∀ (fuel : ℕ) (layer : AtomLayer data.bounds),
      data.bounds.ellHi - layer.1 ≤ fuel → data.LineOccursAt line layer →
        data.LineCrossesAt line data.bounds.top := by
  have hstep : ∀ layer : AtomLayer data.bounds, data.LineOccursAt line layer →
      data.LineCrossesAt line layer := by
    intro layer hoccurs
    rcases hp.clauseSeven layer line hoccurs with hcross | ⟨_, _, hconn⟩
    · exact hcross
    · obtain ⟨first, _, _, _, hfirstLine, _, _⟩ := hconn
      exact absurd hfirstLine
        (M.plNot_atomOnLine_of_isEmptyEndLine hpath hempty first)
  intro fuel
  induction fuel with
  | zero =>
      intro layer hfuel hoccurs
      have htop : layer = data.bounds.top := by
        refine plEq_top_of_val_eq ?_
        have := AtomLayer.le_upper layer
        omega
      rw [← htop]
      exact hstep layer hoccurs
  | succ fuel ih =>
      intro layer hfuel hoccurs
      by_cases hval : layer.1 = data.bounds.ellHi
      · rw [← plEq_top_of_val_eq hval]
        exact hstep layer hoccurs
      · have hlt : layer.1 < data.bounds.ellHi := by
          have := AtomLayer.le_upper layer
          omega
        refine ih (plSuccLayer layer hlt) ?_ ?_
        · simp only [plSuccLayer_val]
          omega
        · exact plLineOccursAt_succ_of_lineCrossesAt data
            (plSuccLayer_val layer hlt) (hstep layer hoccurs)

/-- **The second half of the `(PL)` argument.**  Every particle line which is
an empty end belongs to `H`. -/
theorem plIsRootLine_of_isEmptyEndLine (M : RawIncidence)
    {data : LayerData M} (hp : M.plHypotheses data)
    (hpath : M.LinePathWellFormed) {line : M.Line}
    (hempty : M.plIsEmptyEndLine hpath.lineEnds line) :
    data.IsRootLine line := by
  obtain ⟨layer, hoccurs⟩ := hp.clauseFiveOccurs line
  exact (data.lineCrossesAt_top_iff_isRootLine line).mp
    (M.plIterateEmptyEnd hp hpath hempty
      (data.bounds.ellHi - layer.1) layer (Nat.le_refl _) hoccurs)

/-! ## Counting: `#comp + #ee <= |H|` -/

/-- Being an empty end is decided by the edge form of the line's bottom end. -/
instance plIsEmptyEndLine.instDecidable (M : RawIncidence)
    (hends : M.LineEndWellFormed) (line : M.Line) :
    Decidable (M.plIsEmptyEndLine hends line) := by
  unfold plIsEmptyEndLine
  infer_instance

/-- `#ee`: the particle lines that are empty ends.  Definition 3.6's bijection
between particle lines and bottom ends turns the printed count of empty ends
into a count of particle lines. -/
def plEmptyEndLines (M : RawIncidence) (hends : M.LineEndWellFormed) :
    Finset M.Line :=
  M.lineFinset.filter fun line => M.plIsEmptyEndLine hends line

/-- The particle lines of `H` that are not empty ends: the lines the first
half of the `(PL)` argument produces. -/
def plNonemptyRootLines (data : LayerData M) (hends : M.LineEndWellFormed) :
    Finset M.Line :=
  data.rootLines.filter fun line => ¬ M.plIsEmptyEndLine hends line

theorem plMem_emptyEndLines (M : RawIncidence) (hends : M.LineEndWellFormed)
    (line : M.Line) :
    line ∈ M.plEmptyEndLines hends ↔ M.plIsEmptyEndLine hends line := by
  simp [plEmptyEndLines]

theorem plMem_nonemptyRootLines (data : LayerData M)
    (hends : M.LineEndWellFormed) (line : M.Line) :
    line ∈ plNonemptyRootLines data hends ↔
      data.IsRootLine line ∧ ¬ M.plIsEmptyEndLine hends line := by
  simp [plNonemptyRootLines]

/-- A choice, for each component of the molecule, of a root particle line that
is not an empty end and that the component meets. -/
noncomputable def plRootLineOf (M : RawIncidence) {data : LayerData M}
    (hp : M.plHypotheses data) (htop : M.AtomsHaveTwoTopPorts)
    (comp : M.BondComponent M.atomFinset) : M.Line :=
  Classical.choose (M.plExists_rootLine_meeting hp htop comp)

theorem plRootLineOf_isRootLine (M : RawIncidence) {data : LayerData M}
    (hp : M.plHypotheses data) (htop : M.AtomsHaveTwoTopPorts)
    (comp : M.BondComponent M.atomFinset) :
    data.IsRootLine (M.plRootLineOf hp htop comp) :=
  (Classical.choose_spec (M.plExists_rootLine_meeting hp htop comp)).1

theorem plRootLineOf_meets (M : RawIncidence) {data : LayerData M}
    (hp : M.plHypotheses data) (htop : M.AtomsHaveTwoTopPorts)
    (comp : M.BondComponent M.atomFinset) :
    M.plComponentMeetsLine comp (M.plRootLineOf hp htop comp) :=
  (Classical.choose_spec (M.plExists_rootLine_meeting hp htop comp)).2

/-- "in particular this `q in H` is not an empty end": the selected root line
carries an atom of the component, so it is not an empty end. -/
theorem plRootLineOf_mem_nonemptyRootLines (M : RawIncidence)
    {data : LayerData M} (hp : M.plHypotheses data)
    (hpath : M.LinePathWellFormed) (htop : M.AtomsHaveTwoTopPorts)
    (comp : M.BondComponent M.atomFinset) :
    M.plRootLineOf hp htop comp ∈
      plNonemptyRootLines data hpath.lineEnds := by
  rw [plMem_nonemptyRootLines]
  refine ⟨M.plRootLineOf_isRootLine hp htop comp, ?_⟩
  intro hempty
  obtain ⟨atom, _, honLine⟩ := M.plRootLineOf_meets hp htop comp
  exact M.plNot_atomOnLine_of_isEmptyEndLine hpath hempty atom.1 honLine

/-- "Since each `q` intersects at most one component of `M`": the selected
root line determines its component. -/
theorem plRootLineOf_injective (M : RawIncidence) {data : LayerData M}
    (hp : M.plHypotheses data) (htop : M.AtomsHaveTwoTopPorts) :
    Function.Injective (M.plRootLineOf hp htop) := by
  intro c₁ c₂ heq
  obtain ⟨atom, hatom, honLine⟩ := M.plRootLineOf_meets hp htop c₂
  rw [← hatom]
  rw [← heq] at honLine
  exact (M.plAtomBondComponent_eq_of_meetsLine hp
    (M.plRootLineOf_meets hp htop c₁) honLine).symm

/-- "this shows that `#comp` is bounded by the number of particle lines in `H`
that are not empty ends". -/
theorem plComponentNumber_le_card_nonemptyRootLines (M : RawIncidence)
    {data : LayerData M} (hp : M.plHypotheses data)
    (hpath : M.LinePathWellFormed) (htop : M.AtomsHaveTwoTopPorts) :
    M.bondComponentNumber M.atomFinset ≤
      (plNonemptyRootLines data hpath.lineEnds).card := by
  classical
  have hcoe :
      (plNonemptyRootLines data hpath.lineEnds).card =
        Fintype.card {line // line ∈ plNonemptyRootLines data hpath.lineEnds} :=
    (Fintype.card_coe _).symm
  rw [bondComponentNumber, hcoe]
  refine Fintype.card_le_of_injective
    (fun comp => ⟨M.plRootLineOf hp htop comp,
      M.plRootLineOf_mem_nonemptyRootLines hp hpath htop comp⟩) ?_
  intro c₁ c₂ heq
  exact M.plRootLineOf_injective hp htop (congrArg Subtype.val heq)

/-- "`#ee` is equal to the number of particle lines in `H` that are empty
ends". -/
theorem plEmptyEndLines_eq_filter_rootLines (M : RawIncidence)
    {data : LayerData M} (hp : M.plHypotheses data)
    (hpath : M.LinePathWellFormed) :
    M.plEmptyEndLines hpath.lineEnds =
      data.rootLines.filter fun line =>
        M.plIsEmptyEndLine hpath.lineEnds line := by
  classical
  ext line
  rw [M.plMem_emptyEndLines, Finset.mem_filter, data.mem_rootLines]
  exact ⟨fun hempty =>
      ⟨M.plIsRootLine_of_isEmptyEndLine hp hpath hempty, hempty⟩,
    fun h => h.2⟩

/-- **The conclusion of Part 1 of the proof of Proposition 12.3**:
"`#comp + #ee <= |H|`, as desired". -/
theorem plComponentNumber_add_emptyEnds_le_card_rootLines (M : RawIncidence)
    {data : LayerData M} (hp : M.plHypotheses data)
    (hpath : M.LinePathWellFormed) (htop : M.AtomsHaveTwoTopPorts) :
    M.bondComponentNumber M.atomFinset +
        (M.plEmptyEndLines hpath.lineEnds).card ≤ data.rootLines.card := by
  classical
  have hsplit :
      (data.rootLines.filter fun line =>
          M.plIsEmptyEndLine hpath.lineEnds line).card +
        (data.rootLines.filter fun line =>
          ¬ M.plIsEmptyEndLine hpath.lineEnds line).card =
          data.rootLines.card :=
    Finset.card_filter_add_card_filter_not (s := data.rootLines)
      (fun line => M.plIsEmptyEndLine hpath.lineEnds line)
  have hcomp :=
    M.plComponentNumber_le_card_nonemptyRootLines hp hpath htop
  have hee := M.plEmptyEndLines_eq_filter_rootLines hp hpath
  have hnon :
      plNonemptyRootLines data hpath.lineEnds =
        data.rootLines.filter fun line =>
          ¬ M.plIsEmptyEndLine hpath.lineEnds line := by
    ext line
    rw [plMem_nonemptyRootLines, Finset.mem_filter, data.mem_rootLines]
  rw [hnon] at hcomp
  rw [hee]
  omega

/-- **The nonnegativity of `nu` in Part 1 of the proof of Proposition 12.3**:
"By Proposition 12.2 (2) we have `#{4} <= #comp`, where `#comp` is the number
of components of `M`, so it suffices to show `#comp + #ee <= |H|`."

The bound `#{4} <= #comp` is Proposition 12.2(2) and enters as a hypothesis. -/
theorem plFour_add_emptyEnds_le_card_rootLines (M : RawIncidence)
    {data : LayerData M} (hp : M.plHypotheses data)
    (hpath : M.LinePathWellFormed) (htop : M.AtomsHaveTwoTopPorts)
    {countFour : ℕ} (hfour : countFour ≤ M.bondComponentNumber M.atomFinset) :
    countFour + (M.plEmptyEndLines hpath.lineEnds).card ≤
      data.rootLines.card := by
  have := M.plComponentNumber_add_emptyEnds_le_card_rootLines hp hpath htop
  omega

/-! ## Definition 12.4: strongly degenerate and primitive atom pairs -/

/-- **Definition 12.4**, printed page 132, verbatim:

> "Let `M` be a molecule as in Proposition 10.4.  Define a pair of atoms
> `{n, n'}` in `M` to be strongly degenerate if
>    (i) They are ov-adjacent and in the same layer (`l[n] = l[n']`).
>   (ii) There exist edges `(e, e')` at `n` and `n'` respectively, such that
>        cutting `{n, n'}` as free in `M` and turning `(e, e')` into fixed ends
>        results in a `{33A}` molecule, as in Definition 8.11;
>  (iii) We have the restriction that `|x_e - x_e'| <= e^(1-v)` and
>        `|v_e - v_e'| <= e^(1-v)`.
>   We also define an atom pair `{n, n'}` in `M` to be primitive, if they are
> in the same layer (`l[n] = l[n']`), `n` is ov-parent of `n'`, and there do
> not exist C-atoms `qj` (`1 <= j <= r`) with `r >= 1`, such that `qj+1` is
> ov-child of `qj` for each `j` with `q0 = n` and `qr+1 = n'`."

Clause (ii) is read exactly as Definition 9.4(3d) reads the same sentence:
`(e, e')` are free ends of the piece `{n, n'}` cut as free out of the whole
molecule, and `IsThirtyThreeAAfterFixing` is the printed conclusion that fixing
them produces a `{33A}` molecule.  Definition 8.11(4)'s `{33A}` condition names
either of the two atoms as the one cut as free, so both orientations are
allowed here.

Clause (iii) is the pair of restrictions (9.49) of Definition 9.4(3d), read at
one point of the variable space exactly as `Good.lean` reads every printed
extra restriction.

The primitivity half of Definition 12.4 is `RawIncidence.IsPrimitivePair`,
already formalized in `RefinedLayers.lean`; it is combined with strong
degeneracy in `definition124IsStronglyDegeneratePrimitivePair` below.

Both of this development's stand-ins for the paper's single layer index `l[n]`
are in play here: clause (i) is read with `LayerData.atomLayer`, taken from
`data`, while the `D` that carries the geometry of clauses (ii)-(iii) also
carries `SplittingData.layer`, the copy of `l[n]` that Definition 9.4(3b)
compares.  Nothing ties the two together, so any statement that uses both must
carry `LayerData.SplittingLayerCompatible`; see
`definition124_splittingLayer_eq` below.  That hypothesis is not discharged
anywhere in this repository. -/
def definition124IsStronglyDegenerate (M : RawIncidence) (data : LayerData M)
    {d : ℕ} (D : M.SplittingData d) (n n' : M.Atom) : Prop :=
  (M.OvAdjacent n n' ∧ data.atomLayer n = data.atomLayer n') ∧
    ∃ e e' : M.Port,
      M.PieceFreeEndAt M.atomFinset {n, n'} n e ∧
        M.PieceFreeEndAt M.atomFinset {n, n'} n' e' ∧
        (M.IsThirtyThreeAAfterFixing M.atomFinset n n' e' ∨
          M.IsThirtyThreeAAfterFixing M.atomFinset n' n e) ∧
        dist (D.x (M.portEdge e)) (D.x (M.portEdge e')) ≤
          D.epsOneMinusUpsilon ∧
        dist (D.v (M.portEdge e)) (D.v (M.portEdge e')) ≤
          D.epsOneMinusUpsilon

/-- Definition 12.4(i): a strongly degenerate pair is ov-adjacent. -/
theorem definition124_ovAdjacent (M : RawIncidence) {data : LayerData M}
    {d : ℕ} {D : M.SplittingData d} {n n' : M.Atom}
    (h : M.definition124IsStronglyDegenerate data D n n') :
    M.OvAdjacent n n' :=
  h.1.1

/-- Definition 12.4(i): a strongly degenerate pair lies in one layer. -/
theorem definition124_atomLayer_eq (M : RawIncidence) {data : LayerData M}
    {d : ℕ} {D : M.SplittingData d} {n n' : M.Atom}
    (h : M.definition124IsStronglyDegenerate data D n n') :
    data.atomLayer n = data.atomLayer n' :=
  h.1.2

/-- **Definition 12.4**, both halves: the pairs counted by Proposition 12.5,
which are "disjoint strongly degenerate primitive pairs". -/
def definition124IsStronglyDegeneratePrimitivePair (M : RawIncidence)
    (data : LayerData M) {d : ℕ} (D : M.SplittingData d) (n n' : M.Atom) :
    Prop :=
  M.definition124IsStronglyDegenerate data D n n' ∧
    M.IsPrimitivePair data n n'

/-- A strongly degenerate primitive pair is strongly degenerate. -/
theorem definition124_stronglyDegenerate_of_primitivePair (M : RawIncidence)
    {data : LayerData M} {d : ℕ} {D : M.SplittingData d} {n n' : M.Atom}
    (h : M.definition124IsStronglyDegeneratePrimitivePair data D n n') :
    M.definition124IsStronglyDegenerate data D n n' :=
  h.1

/-- **Definition 12.4**, the primitivity clause spelled out, so that every
clause of the printed definition is visible here:

> "We also define an atom pair `{n, n'}` in `M` to be primitive, if they are in
> the same layer (`l[n] = l[n']`), `n` is ov-parent of `n'`, and there do not
> exist C-atoms `qj` (`1 <= j <= r`) with `r >= 1`, such that `qj+1` is ov-child
> of `qj` for each `j` with `q0 = n` and `qr+1 = n'`."

The chain condition is `HasCOvChain`, formalized in `RefinedLayers.lean`. -/
theorem definition124_isPrimitivePair_iff (M : RawIncidence)
    (data : LayerData M) (n n' : M.Atom) :
    M.IsPrimitivePair data n n' ↔
      (data.atomLayer n = data.atomLayer n' ∧ M.OvParent n n' ∧
        ¬ M.HasCOvChain n n') :=
  Iff.rfl

/-- A strongly degenerate primitive pair is primitive. -/
theorem definition124_isPrimitivePair_of_primitivePair (M : RawIncidence)
    {data : LayerData M} {d : ℕ} {D : M.SplittingData d} {n n' : M.Atom}
    (h : M.definition124IsStronglyDegeneratePrimitivePair data D n n') :
    M.IsPrimitivePair data n n' :=
  h.2

/-! ## Definition 12.4(ii)-(iii) read as Definition 9.4(3d) -/

/-- Every maximal ov-segment is intact in the whole molecule, because every
atom of the molecule survives there. -/
theorem definition124_segmentIntact_atomFinset (M : RawIncidence)
    (e : M.Edge) : M.SegmentIntact M.atomFinset e :=
  M.plSubset_atomFinset (M.segmentAtoms e)

/-- The piece cut off as free depends on the surrounding state only through
which maximal ov-segments are still intact there: two states that give the
segment at a port the same intactness give that port the same edge form.

This is what lets Definition 12.4(ii), which cuts the pair out of the whole
molecule `M`, be read at a later state of the cutting sequence. -/
theorem definition124_piecePortForm_congr (M : RawIncidence)
    {S T A : Finset M.Atom} {p : M.Port}
    (hiff : M.SegmentIntact S (M.portEdge p) ↔
      M.SegmentIntact T (M.portEdge p)) :
    M.piecePortForm S A p = M.piecePortForm T A p := by
  by_cases hS : M.SegmentIntact S (M.portEdge p)
  · have hT : M.SegmentIntact T (M.portEdge p) := hiff.mp hS
    by_cases hA : M.SegmentIntact A (M.portEdge p)
    · rw [M.piecePortForm_of_inside hS hA, M.piecePortForm_of_inside hT hA]
    · by_cases hnext :
        ∃ target ∈ A, target ≠ M.portAtom p ∧ M.SeesAtom p target
      · rw [M.piecePortForm_eq_bond hS hA hnext,
          M.piecePortForm_eq_bond hT hA hnext]
      · rw [M.piecePortForm_eq_free hS hA hnext,
          M.piecePortForm_eq_free hT hA hnext]
  · have hT : ¬ M.SegmentIntact T (M.portEdge p) :=
      fun hT => hS (hiff.mpr hT)
    rw [M.piecePortForm_of_broken hS, M.piecePortForm_of_broken hT]
    exact M.portForm_eq_of_both_broken hS hT

/-- On a state in which a maximal ov-segment is intact, erasing one atom
breaks that segment exactly when the erased atom lies on it.  That is a
property of the molecule, not of the state, so the whole molecule sees the
same break. -/
theorem definition124_segmentIntact_erase_iff (M : RawIncidence)
    {S : Finset M.Atom} {e : M.Edge} (hS : M.SegmentIntact S e)
    (m : M.Atom) :
    M.SegmentIntact (S.erase m) e ↔
      M.SegmentIntact (M.atomFinset.erase m) e :=
  ⟨fun h a ha =>
      Finset.mem_erase.mpr
        ⟨(Finset.mem_erase.mp (h ha)).1, M.mem_atomFinset a⟩,
    fun h _ ha =>
      Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp (h ha)).1, hS ha⟩⟩

/-- Definition 12.4(ii)'s `{33A}` conclusion, transported from the whole
molecule to any state in which the ov-segments at `n2` are still intact. -/
theorem definition124_isThirtyThreeAAfterFixing_of_intact (M : RawIncidence)
    {S : Finset M.Atom} {n₁ n₂ : M.Atom} {p₇ : M.Port}
    (hintact : ∀ p : M.Port, M.portAtom p = n₂ →
      M.SegmentIntact S (M.portEdge p))
    (hp₇ : M.portAtom p₇ = n₂)
    (h : M.IsThirtyThreeAAfterFixing M.atomFinset n₁ n₂ p₇) :
    M.IsThirtyThreeAAfterFixing S n₁ n₂ p₇ := by
  have hports : ∀ p : M.Port, M.portAtom p = n₂ →
      M.piecePortForm (S.erase n₁) {n₂} p =
        M.piecePortForm (M.atomFinset.erase n₁) {n₂} p := by
    intro p hp
    exact M.definition124_piecePortForm_congr
      (M.definition124_segmentIntact_erase_iff (hintact p hp) n₁)
  have hfixed : M.fixedPiecePortsAt (S.erase n₁) {n₂} n₂ =
      M.fixedPiecePortsAt (M.atomFinset.erase n₁) {n₂} n₂ := by
    ext q
    rw [M.mem_fixedPiecePortsAt, M.mem_fixedPiecePortsAt]
    constructor
    · rintro ⟨hq, hform⟩
      rw [hports q hq] at hform
      exact ⟨hq, hform⟩
    · rintro ⟨hq, hform⟩
      rw [← hports q hq] at hform
      exact ⟨hq, hform⟩
  have hnonfixed : M.nonFixedPiecePortsIn (S.erase n₁) {n₂} n₂ =
      M.nonFixedPiecePortsIn (M.atomFinset.erase n₁) {n₂} n₂ := by
    ext q
    rw [M.mem_nonFixedPiecePortsIn, M.mem_nonFixedPiecePortsIn]
    constructor
    · rintro ⟨hq, hform⟩
      rw [hports q hq] at hform
      exact ⟨hq, hform⟩
    · rintro ⟨hq, hform⟩
      rw [← hports q hq] at hform
      exact ⟨hq, hform⟩
  obtain ⟨hdeg, hfree, hC, hO⟩ := h
  have hdegree : M.pieceDegree (S.erase n₁) {n₂} n₂ =
      M.pieceDegree (M.atomFinset.erase n₁) {n₂} n₂ := by
    unfold pieceDegree
    rw [hnonfixed]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hdegree]
    exact hdeg
  · rw [hports p₇ hp₇]
    exact hfree
  · rw [hfixed]
    exact hC
  · rw [hfixed]
    exact hO

/-- **Definition 12.4(ii)-(iii) implies Definition 9.4(3d)**, for the pair cut
as free out of a state in which nothing around the pair has been cut yet.

Definition 12.4(ii) cuts `{n, n'}` as free out of the whole molecule `M`,
while Choice 1 in the proof of Proposition 12.5 cuts it out of `Q`, the union
of the components of `M_l'` that contain a strongly degenerate primitive pair.
The hypothesis `hintact` is what makes the two cuts agree: it says the maximal
ov-segments at `n` and at `n'` are still intact in the state `S`, which is the
case for `Q` because `Q` is a union of whole components of `M_l'`.

This does NOT formalize Choice 1.  Choice 1 also asserts that the rest of `Q'`
can be cut by UP without violating `(MONO)`, and that the resulting counts are
`#good >= X` and `#{4} = 0`; those quantify over cutting sequences and are not
available here.  Printed page 133, verbatim:

> "Choice 1: in this choice we will gain from `X`.  For each component `Q'` of
> `Q`, choose one pair `{nj, n'j}` in it, then cut `{nj, n'j}` as free (Figure
> 45), which is a good `{44}` molecule due to the restrictions
> `|x_ej - x_e'j| <= e^(1-v)` and `|v_ej - v_e'j| <= e^(1-v)`."

Figure 45, printed page 133, verbatim:

> "Figure 45.  Choice 1 in the proof of Proposition 12.5, cutting out a `{44}`
> molecule `{nj, n'j}` which is good due to the strong degeneracy assumption.
> Note that cutting this `{44}` molecule does not violate the (MONO) property
> (i.e. creates no C-bottom fixed end in `Sn`) if and only if this pair is
> primitive."

The `(MONO)` half of the figure is not formalized either. -/
theorem definition124_goodFortyFour_of_segmentsIntact (M : RawIncidence)
    {data : LayerData M} {d : ℕ} {D : M.SplittingData d} {S : Finset M.Atom}
    {n n' : M.Atom} (hne : n ≠ n')
    (hintact : ∀ p : M.Port, M.portAtom p = n ∨ M.portAtom p = n' →
      M.SegmentIntact S (M.portEdge p))
    (hpiece : M.PieceIsFortyFour S {n, n'})
    (h : M.definition124IsStronglyDegenerate data D n n') :
    M.GoodFortyFour S {n, n'} D := by
  obtain ⟨_, e, e', hfree, hfree', h33A, hx, hv⟩ := h
  have hform : ∀ p : M.Port, M.portAtom p = n ∨ M.portAtom p = n' →
      M.piecePortForm S {n, n'} p =
        M.piecePortForm M.atomFinset {n, n'} p := by
    intro p hp
    exact M.definition124_piecePortForm_congr
      (iff_of_true (hintact p hp)
        (M.definition124_segmentIntact_atomFinset (M.portEdge p)))
  have hfreeS : M.PieceFreeEndAt S {n, n'} n e := by
    refine ⟨hfree.1, ?_⟩
    rw [hform e (Or.inl hfree.1)]
    exact hfree.2
  have hfreeS' : M.PieceFreeEndAt S {n, n'} n' e' := by
    refine ⟨hfree'.1, ?_⟩
    rw [hform e' (Or.inr hfree'.1)]
    exact hfree'.2
  refine ⟨hpiece, ?_⟩
  rcases h33A with h33A | h33A
  · exact ⟨n, n', hne, rfl, e, e', hfreeS, hfreeS',
      M.definition124_isThirtyThreeAAfterFixing_of_intact
        (fun p hp => hintact p (Or.inr hp)) hfree'.1 h33A, hx, hv⟩
  · refine ⟨n', n, hne.symm, Finset.pair_comm n n', e', e, hfreeS', hfreeS,
      M.definition124_isThirtyThreeAAfterFixing_of_intact
        (fun p hp => hintact p (Or.inl hp)) hfree.1 h33A, ?_, ?_⟩
    · rw [dist_comm]
      exact hx
    · rw [dist_comm]
      exact hv

/-- **Definition 12.4(ii)-(iii) implies Definition 9.4(3d)**, for the pair cut
as free out of the whole molecule.

This is the special case `S = M` of
`definition124_goodFortyFour_of_segmentsIntact`, where the intactness
hypothesis is automatic.  It is the state at which Definition 12.4(ii) itself
is written, and it is NOT the state of Choice 1 in the proof of Proposition
12.5, which cuts the pair out of `Q`. -/
theorem definition124_goodFortyFour_wholeMolecule (M : RawIncidence)
    {data : LayerData M} {d : ℕ} {D : M.SplittingData d} {n n' : M.Atom}
    (hne : n ≠ n')
    (hpiece : M.PieceIsFortyFour M.atomFinset {n, n'})
    (h : M.definition124IsStronglyDegenerate data D n n') :
    M.GoodFortyFour M.atomFinset {n, n'} D :=
  M.definition124_goodFortyFour_of_segmentsIntact hne
    (fun p _ => M.definition124_segmentIntact_atomFinset (M.portEdge p))
    hpiece h

/-- Definition 12.4(i)'s clause `l[n] = l[n']`, transported to the layer index
that Definition 9.4(3b) reads.

`definition124IsStronglyDegenerate` has both layer functions in play at once:
its clause (i) is stated with `LayerData.atomLayer`, while the `D` it also
takes carries `SplittingData.layer`, the copy of `l[n]` that Definition
9.4(3b) compares.  Nothing relates the two, so the hypothesis
`data.SplittingLayerCompatible D` must be carried whenever a statement uses
both; it is not discharged anywhere in this repository. -/
theorem definition124_splittingLayer_eq (M : RawIncidence)
    {data : LayerData M} {d : ℕ} {D : M.SplittingData d}
    (hcompat : data.SplittingLayerCompatible D) {n n' : M.Atom}
    (h : M.definition124IsStronglyDegenerate data D n n') :
    D.layer n = D.layer n' :=
  hcompat.layer_eq h.1.2

/-! ## The estimate clauses of Propositions 12.3, 12.5 and 12.11 -/

/-- The printed numerical quantities that Proposition 9.7's estimate (9.51)
and its refinements (12.2), (12.7) and (12.14) are stated in terms of.

All of them are real numbers, as the printed estimates compare them with
products of the constants.  The sign conditions that the printed objects
satisfy are fields of this structure rather than hypotheses of the individual
statements: `rho` is a positive parameter (7.1), the four constants `Ck*` are
positive constants whose inverses appear on the right hand sides, and `#good`,
`#{4}` and `#ee` are cardinalities.  Without them a ledger with, say,
`C13* = 0` would make `(C13*)^(-1) . rho = 0` and satisfy every estimate
below for trivial reasons. -/
structure proposition123Ledger where
  /-- The dimension `d` of Definition 3.1. -/
  dim : ℕ
  /-- The parameter `rho` on the right hand side of (9.51). -/
  rho : ℝ
  /-- `rho` of (7.1) is a positive parameter. -/
  rho_pos : 0 < rho
  /-- The number `|H|` of root particle lines. -/
  cardH : ℝ
  /-- The number `#good` of good molecules of Definition 9.4(3). -/
  good : ℝ
  /-- `#good` counts molecules, so it is nonnegative. -/
  good_nonneg : 0 ≤ good
  /-- The number `#bad` of bad molecules of Definition 9.4(2). -/
  bad : ℝ
  /-- The number `#{4}` of `{4}` molecules. -/
  four : ℝ
  /-- `#{4}` counts molecules, so it is nonnegative. -/
  four_nonneg : 0 ≤ four
  /-- The number `#ee` of empty ends. -/
  emptyEnds : ℝ
  /-- `#ee` counts empty ends, so it is nonnegative. -/
  emptyEnds_nonneg : 0 ≤ emptyEnds
  /-- The total number `R` of cyclic clusters. -/
  cyclicClusters : ℝ
  /-- The number of disjoint strongly degenerate primitive pairs contained in
  the molecule, in the sense of Definition 12.4. -/
  degeneratePairs : ℝ
  /-- The constant `C10*`. -/
  cStarTen : ℝ
  /-- The constant `C10*` is positive. -/
  cStarTen_pos : 0 < cStarTen
  /-- The constant `C11*`. -/
  cStarEleven : ℝ
  /-- The constant `C11*` is positive. -/
  cStarEleven_pos : 0 < cStarEleven
  /-- The constant `C12*`. -/
  cStarTwelve : ℝ
  /-- The constant `C12*` is positive. -/
  cStarTwelve_pos : 0 < cStarTwelve
  /-- The constant `C13*`. -/
  cStarThirteen : ℝ
  /-- The constant `C13*` is positive. -/
  cStarThirteen_pos : 0 < cStarThirteen

/-- **Estimate (9.51) of Proposition 9.7**, printed page 85, verbatim:

> "`(v/2) . #good + (d - 1)(|H| - #bad) >= (C13*)^(-1) . rho`"

This is ONE clause of Proposition 9.7, not the whole of it.  Proposition 9.7,
printed pages 84-85, verbatim:

> "Then, there exist an operation sequence (Definition 8.10) which produces at
> most `C^|M| . |log e|^(C* rho)` total sub-cases, such that in each sub-case
> the `M'` contains only good, normal and bad elementary molecules (Definition
> 9.4).  Moreover, if `M in F_(Lambda l)`, we have the following estimate
> (recall `v = 3^(-d-1)`): [(9.51)] where `#good` and `#bad` are the number of
> good and bad molecules respectively.  If `M in F^err_(Lambda l)`, then
> (9.51) holds with an extra term `-C*|H|` on the right hand side."

So "Proposition 9.7 is true" asserts, besides this estimate, the existence of
the operation sequence, the bound on the number of sub-cases it produces, the
classification of every elementary molecule it produces as good, normal or
bad, and the variant of the estimate for the error class `F^err_(Lambda l)`.
None of those four is formalized in this development. -/
def proposition123EstimateNineFiftyOne (L : proposition123Ledger) : Prop :=
  L.cStarThirteen⁻¹ * L.rho ≤
    (upsilon L.dim / 2) * L.good + ((L.dim : ℝ) - 1) * (L.cardH - L.bad)

/-- "`nu := |H| - #{4} - #ee`", printed page 130. -/
def proposition123Nu (L : proposition123Ledger) : ℝ :=
  L.cardH - L.four - L.emptyEnds

/-- **Estimate (12.2)**, printed page 130, verbatim:

> "`(v/2) . #good + nu >= (v/8) . (C12*)^(-1) . rho`"                (12.2) -/
def proposition123EstimateTwelveTwo (L : proposition123Ledger) : Prop :=
  (upsilon L.dim / 8) * (L.cStarTwelve⁻¹ * L.rho) ≤
    (upsilon L.dim / 2) * L.good + proposition123Nu L

/-- **Estimate (12.7)**, printed page 132, verbatim:

> "`(v/2) . #good - d . #{4} >= (C13*)^(-1) . rho`"                  (12.7) -/
def proposition123EstimateTwelveSeven (L : proposition123Ledger) : Prop :=
  L.cStarThirteen⁻¹ * L.rho ≤
    (upsilon L.dim / 2) * L.good - (L.dim : ℝ) * L.four

/-- **Estimate (12.11)/(12.14)**, printed pages 135 and 140, verbatim:

> "`(v/2) . (#good) - d . (#{4}) >= (C11*)^(-1) . rho`"     (12.11), (12.14) -/
def proposition123EstimateTwelveFourteen (L : proposition123Ledger) : Prop :=
  L.cStarEleven⁻¹ * L.rho ≤
    (upsilon L.dim / 2) * L.good - (L.dim : ℝ) * L.four

/-- **The estimate clause of Proposition 12.3**, printed page 129, verbatim:

> "Proposition 12.3.  Proposition 9.7 is true in the case when
> `|H| >= (C12*)^(-1) . rho`."

This is a statement, not a theorem, and it is only the estimate clause of
"Proposition 9.7 is true": the other three clauses of Proposition 9.7 are
listed in the docstring of `proposition123EstimateNineFiftyOne` and are not
formalized.  Even the estimate clause is not proved here; its proof needs the
whole integral apparatus of Sections 7-9.  What the printed proof's Part 1
establishes combinatorially is
`plComponentNumber_add_emptyEnds_le_card_rootLines` above. -/
def proposition123Estimate (L : proposition123Ledger) : Prop :=
  L.cStarTwelve⁻¹ * L.rho ≤ L.cardH → proposition123EstimateNineFiftyOne L

/-- **The estimate clause of Proposition 12.5**, printed page 132, verbatim:

> "Proposition 12.5.  Recall Definition 12.4.  Suppose we make the further
> restriction that `M` contains at least `(C12*)^(-1) rho` disjoint strongly
> degenerate primitive pairs (by inserting the corresponding indicator function
> `1_str.deg.prm`), then Proposition 9.7 is true."

The standing assumption of Section 12.2, printed page 132, is carried as the
first hypothesis:

> "From now on we only need to consider the case `|H| < (C12*)^(-1) . rho` in
> Proposition 9.7 (we will make this assumption until the end of Section 13)."

This is a statement, not a theorem, and it is only the estimate clause of
"Proposition 9.7 is true"; the other three clauses of Proposition 9.7 are
listed in the docstring of `proposition123EstimateNineFiftyOne` and are not
formalized.  The pairs it counts are exactly the ones defined by
`definition124IsStronglyDegeneratePrimitivePair` above. -/
def proposition125Estimate (L : proposition123Ledger) : Prop :=
  L.cardH < L.cStarTwelve⁻¹ * L.rho →
    L.cStarTwelve⁻¹ * L.rho ≤ L.degeneratePairs →
      proposition123EstimateNineFiftyOne L

/-- **The estimate clause of Proposition 12.11**, printed page 140, verbatim:

> "Proposition 12.11.  Proposition 9.7 is true, if the total number of cyclic
> clusters `R >= (C10*)^(-1) rho`."

The two standing assumptions of its proof, printed page 140, are carried as
hypotheses:

> "In this proof we may assume that `|H| <= (C12*)^(-1) rho`, and restrict that
> `M` contains at most `(C12*)^(-1) rho` disjoint strongly degenerate primitive
> pairs (by inserting the indicator function `1 - 1_str.deg.prm` opposite to
> the one in Proposition 12.5)."

This is a statement, not a theorem, and it is only the estimate clause of
"Proposition 9.7 is true"; the other three clauses of Proposition 9.7 are
listed in the docstring of `proposition123EstimateNineFiftyOne` and are not
formalized. -/
def proposition1211Estimate (L : proposition123Ledger) : Prop :=
  L.cStarTen⁻¹ * L.rho ≤ L.cyclicClusters →
    L.cardH ≤ L.cStarTwelve⁻¹ * L.rho →
      L.degeneratePairs ≤ L.cStarTwelve⁻¹ * L.rho →
        proposition123EstimateNineFiftyOne L

/-! ## What the ledger's sign conditions buy -/

/-- The right hand side of every printed estimate is positive.

This is the content that the ledger's positivity fields supply: each estimate
compares a gain with `(Ck*)^(-1) . rho`, and for a ledger with `Ck* = 0` that
right hand side would be `0` and every estimate below would hold for trivial
reasons, whatever the counts. -/
theorem proposition123_inv_mul_rho_pos (L : proposition123Ledger) {c : ℝ}
    (hc : 0 < c) : 0 < c⁻¹ * L.rho :=
  mul_pos (inv_pos.mpr hc) L.rho_pos

/-- Estimate (9.51) compares its gain with a positive quantity. -/
theorem proposition123_nineFiftyOne_rhs_pos (L : proposition123Ledger) :
    0 < L.cStarThirteen⁻¹ * L.rho :=
  proposition123_inv_mul_rho_pos L L.cStarThirteen_pos

/-- "`|H| >= #ee`", printed page 132.  Given `#{4} >= 0`, which is a field of
the ledger, the nonnegativity of `nu` proved in Part 1 of the proof of
Proposition 12.3 already supplies the second printed input of the reduction to
(12.7). -/
theorem proposition123_emptyEnds_le_cardH_of_nu_nonneg
    (L : proposition123Ledger) (hnu : 0 ≤ proposition123Nu L) :
    L.emptyEnds ≤ L.cardH := by
  rw [proposition123Nu] at hnu
  exact le_trans (sub_nonneg.mp hnu) (sub_le_self _ L.four_nonneg)

/-- A ledger satisfying (12.7) has a positive number of good molecules: with
`#{4} >= 0` and `d >= 0` the left hand side of (12.7) is at most
`(v/2) . #good`, while its right hand side is positive.  This is the sense in
which the estimate has content. -/
theorem proposition123_good_pos_of_twelveSeven (L : proposition123Ledger)
    (h : proposition123EstimateTwelveSeven L) : 0 < L.good := by
  rw [proposition123EstimateTwelveSeven] at h
  have hdrop : (upsilon L.dim / 2) * L.good - (L.dim : ℝ) * L.four ≤
      (upsilon L.dim / 2) * L.good :=
    sub_le_self _ (mul_nonneg (Nat.cast_nonneg L.dim) L.four_nonneg)
  have hpos : 0 < (upsilon L.dim / 2) * L.good :=
    lt_of_lt_of_le (proposition123_nineFiftyOne_rhs_pos L) (le_trans h hdrop)
  have hhalf : 0 < upsilon L.dim / 2 := div_pos (upsilon_pos L.dim) two_pos
  by_contra hgood
  rw [not_lt] at hgood
  have hle : (upsilon L.dim / 2) * L.good ≤ (upsilon L.dim / 2) * 0 :=
    mul_le_mul_of_nonneg_left hgood hhalf.le
  rw [mul_zero] at hle
  exact absurd hpos (not_lt.mpr hle)

/-! ## The printed reductions between the estimates -/

/-- **The reduction of Section 12.2**, printed page 132, verbatim:

> "Note also that `#bad = #{4} + #ee` and `|H| >= #ee` by the same proof as in
> Proposition 12.3, so it suffices to prove (12.7)."

Both printed inputs are hypotheses here: `#bad = #{4} + #ee` is Definition
9.4(2), and `|H| >= #ee` is the second half of the `(PL)` argument, proved
combinatorially in `plEmptyEndLines_eq_filter_rootLines` above. -/
theorem proposition123_nineFiftyOne_of_twelveSeven (L : proposition123Ledger)
    (hdim : (1 : ℝ) ≤ (L.dim : ℝ))
    (hbad : L.bad = L.four + L.emptyEnds) (hee : L.emptyEnds ≤ L.cardH)
    (h : proposition123EstimateTwelveSeven L) :
    proposition123EstimateNineFiftyOne L := by
  unfold proposition123EstimateTwelveSeven at h
  unfold proposition123EstimateNineFiftyOne
  have hrewrite : L.cardH - L.bad = L.cardH - L.emptyEnds - L.four := by
    rw [hbad, sub_add_eq_sub_sub, sub_right_comm]
  have hnonneg : (0 : ℝ) ≤ (L.dim : ℝ) - 1 := sub_nonneg.mpr hdim
  have hstep : -L.four ≤ L.cardH - L.bad := by
    rw [hrewrite, ← zero_sub L.four]
    exact sub_le_sub_right (sub_nonneg.mpr hee) L.four
  have hmul : ((L.dim : ℝ) - 1) * (-L.four) ≤
      ((L.dim : ℝ) - 1) * (L.cardH - L.bad) :=
    mul_le_mul_of_nonneg_left hstep hnonneg
  have hshift : -((L.dim : ℝ) * L.four) ≤ ((L.dim : ℝ) - 1) * (-L.four) := by
    rw [mul_neg, neg_le_neg_iff]
    exact mul_le_mul_of_nonneg_right (sub_le_self _ zero_le_one) L.four_nonneg
  refine le_trans h ?_
  rw [sub_eq_add_neg]
  exact add_le_add (le_refl _) (le_trans hshift hmul)

/-- **The reduction inside the proof of Proposition 12.3**, printed page 130,
verbatim:

> "note that `d - 1 >= 1` and `C13* >> C12*`, so (12.2) is stronger than
> (9.51)".

The two printed inputs are hypotheses: `d - 1 >= 1` and the comparison of
constants `(C13*)^(-1) <= (v/8) . (C12*)^(-1)` that `C13* >> C12*` supplies.
The identification `|H| - #bad = nu` uses `#bad = #{4} + #ee`, and `nu >= 0` is
Part 1 of the printed proof. -/
theorem proposition123_nineFiftyOne_of_twelveTwo (L : proposition123Ledger)
    (hdim : (2 : ℝ) ≤ (L.dim : ℝ)) (hbad : L.bad = L.four + L.emptyEnds)
    (hnu : 0 ≤ proposition123Nu L)
    (hconst : L.cStarThirteen⁻¹ * L.rho ≤
      (upsilon L.dim / 8) * (L.cStarTwelve⁻¹ * L.rho))
    (h : proposition123EstimateTwelveTwo L) :
    proposition123EstimateNineFiftyOne L := by
  unfold proposition123EstimateTwelveTwo at h
  unfold proposition123EstimateNineFiftyOne
  have hrewrite : L.cardH - L.bad = proposition123Nu L := by
    rw [proposition123Nu, hbad, sub_add_eq_sub_sub]
  have htwo : (1 : ℝ) + 1 = 2 := by norm_num
  have hone : (1 : ℝ) ≤ (L.dim : ℝ) - 1 := by
    rw [le_sub_iff_add_le, htwo]
    exact hdim
  have hmul : proposition123Nu L ≤ ((L.dim : ℝ) - 1) * proposition123Nu L :=
    le_mul_of_one_le_left hnu hone
  rw [hrewrite]
  refine le_trans hconst (le_trans h ?_)
  exact add_le_add (le_refl _) hmul

end RawIncidence

end Boltzmann.Molecule
