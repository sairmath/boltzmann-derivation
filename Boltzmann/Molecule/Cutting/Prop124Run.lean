module

public import Boltzmann.Molecule.Cutting.Prop124
public import Boltzmann.Molecule.Cutting.RunHistory

/-!
# Proposition 12.2(4) along an execution of UP

Locked source: arXiv:2408.07818v3 (Deng-Hani-Ma), proof of Proposition
12.2(4), printed page 129:

> "Proof of (4).  Finally we prove (4).  Following UP, we first cut `n in M`
> as free, which is either the only deg 3 atom, or some deg 4 atom in `M`;
> note that this does not create any deg 2 atom (because it creates at most
> one fixed end at any atom, see Proposition 10.4 (2)).  In the subsequent
> cuttings, consider the first `{33A}` molecule (which exists due to (2)) and
> the two fixed ends `(e1, e2)` at it, which are created when cutting previous
> atoms `p1` and `p2` as free, and neither `p1` nor `p2` has deg 2 when it is
> cut, by the same proof in (3).  If `p1 != p2`, say `p1` is cut before `p2`,
> then there exist two free ends `e1'` and `e2'` in the elementary molecules
> `{p1}` and `{p2}` respectively (i.e. with `e1'` belonging to the same
> ov-segment as `e1` in the original molecule, and same for `e2'` and `e2`),
> such that `z_{e1'} = z_{e1}` and `z_{e2'} = z_{e2}` (cf. Remark 8.17; see
> also Figure 42).
>   We perform the splitting by considering the dichotomy:
>
>     either  `|x_{e1'} - x_{e2'}| <= eps^(1-upsilon)`  or
>             `|x_{e1'} - x_{e2'}| >  eps^(1-upsilon)`.
>
> In the former case, we may insert the corresponding indicator function, and
> this extra restriction implies that `{p2}` is cut as a good `{3}` molecule
> due to Definition 9.4 (note that `p1` is cut before `p2`).  In the latter
> case we have `|x_{e1'} - x_{e2'}| = |x_{e1} - x_{e2}| > eps^(1-upsilon)`,
> and this extra restriction implies that the `{33A}` molecule is good due to
> Definition 9.4.
>   Similarly, if `p1 = p2`, then both `e1'` and `e2'` are free ends at `p1`.
> Moreover, if `p1` is an O-atom, then `e1'` and `e2'` cannot be serial
> (otherwise the two atoms in the `{33A}` molecule are connected by an
> ov-segment containing both `(e1, e1')` and `(e2, e2')` and goes through
> `p1`, so they are connected by two different ov-segments, violating
> Proposition 10.4 (2)).  We then perform the same splitting; if
> `|x_{e1'} - x_{e2'}| <= eps^(1-upsilon)`, then `{p1}` is cut as a good `{3}`
> or `{4}` molecule due to Definition 9.4; if
> `|x_{e1'} - x_{e2'}| = |x_{e1} - x_{e2}| > eps^(1-upsilon)`, then again the
> `{33A}` molecule is good due to Definition 9.4.  This completes the proof."

## What this module adds

`Boltzmann.Molecule.Cutting.Prop124` proves the two sub-case implications for
the data the printed proof holds in its hand just before the dichotomy, but
with that data supplied by hand.  This module supplies it instead from an
actual execution of UP, as recorded by `UpRun` of
`Boltzmann.Molecule.Cutting.RunHistory`:

* `Prop124RunStepIn` is "this is a step of that execution": the execution
  factors through the step.
* `prop124Run_exists_pieceFreeEndAt` is Remark 8.17 at such a step: a fixed
  end created by a step that cuts the single atom `p` has a free end of the
  piece `{p}` on the same maximal ov-segment.  These are the ends `e1'` and
  `e2'`.
* `prop124Run_not_sameMaximalOvSegment` is the Proposition 10.4(2) argument of
  the printed proof in the form needed to see that `e1'` and `e2'` are two
  *different* ends of the piece `{p}`, which clause (3a)(ii) of Definition 9.4
  requires; the non-seriality side condition at an O-atom is the same
  argument, already available as `not_serialPortsAt_of_pieceBondBetween`.
* `prop124Run_cover_and_good_of_equal_cut_atoms` and
  `prop124Run_cover_and_good_of_distinct_cut_atoms` are the two shapes of the
  printed proof over an execution, and `prop124Run_cover_and_good` is the two
  of them together.  In each, the conclusion is that the two sub-cases of
  `splitting124` cover every splitting datum, and that in the first sub-case
  the single-atom piece is good while in the second the `{33A}` molecule is
  good, both in the literal sense of Definition 9.4.

## Hypotheses and what is not formalized

*The dichotomy `p1 = p2` versus `p1 != p2`.*  The printed proof splits on
whether the two fixed ends were created by cutting the same atom.  Since an
atom is cut only once, "the same atom" means "the same cutting operation", and
that is how the first case is stated here: one step of the execution creates
both fixed ends.  `UpRun` records reachability rather than a single chosen
sequence of steps, so it does not by itself rule out two distinct reachable
steps cutting the same atom; the dichotomy is therefore a hypothesis
(`hcase`) of `prop124Run_cover_and_good` rather than a theorem.

That shortfall is closed downstream.  `Boltzmann.Molecule.Cutting.Prop124Sequence`
records an execution as an actual list of steps, proves the printed "an atom is
cut only once" as `RawIncidence.seq124_step_unique_of_cuts_atom`, derives the
dichotomy from it as `RawIncidence.seq124_case_of_cut_atoms`, and restates this
theorem without `hcase` as `RawIncidence.seq124_cover_and_good`.  Note also
that `hcase` as written here is STRICTLY STRONGER than excluded middle, because
of its `u1 = u2` conjunct.

*"Neither `p1` nor `p2` has deg 2 when it is cut".*  This is the hypothesis
`hdeg`.  It is not assumed out of thin air:
`prop124Run_allDegreeAtLeastThree_of_upRun` and
`prop124Run_pieceDegree_three_or_four` prove it from the invariant of
Proposition 12.2(3), for an execution none of whose earlier steps cuts a pair
-- which is what "consider the *first* `{33A}` molecule" provides.

*The identification `z_{e1'} = z_{e1}`.*  As in `Prop124`, this is
`SplittingData.AgreesOnSegments`, the statement that the variables of
Definition 7.3(1) are constant along a maximal ov-segment.

*"Note that `p1` is cut before `p2`".*  Also as in `Prop124`, this is not read
off the splitting datum's own `precedesCut` field, which is unconstrained
data.  It is read off a cutting sequence `t`: the datum must order by `t`
(`SplittingData.OrdersBy`) and `t` must cut `{p1}` before `{p2}`
(`CutPrecedes`), which is Definition 8.16.

*The O-atom side condition of Definition 9.4(3a)(iii).*  In the case
`p1 != p2` the good `{3}` molecule `{p2}` is produced through the alternative
`|x_e - x_e'| <= eps^(1-upsilon)`, whose side condition at an O-atom -- as
Proposition 9.2(1) states it, see the header of
`Boltzmann.Molecule.Cutting.Good` -- asks that the free end `e2'` of `{p2}`
not be serial with the fixed end of `{p2}`.  The printed proof does not verify
this, and nothing in the execution supplies it, so it is the hypothesis `hO₂`
of the theorems below: at an O-atom, no free end of the piece `{p2}` is serial
with a fixed end of it.  It is what is still missing from a run-level proof of
this case.

*`#good >= 1`.*  The printed conclusion of Proposition 12.2(4) counts good
molecules over a whole execution.  No count is formed here: the theorems below
exhibit, in each sub-case, one named piece that is good, which is what the
printed proof actually produces.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

namespace RawIncidence

variable {M : RawIncidence}

/-! ## Executions and their steps -/

/-- Executions compose: running to an intermediate configuration and then on
from it is again an execution. -/
theorem prop124Run_upRun_trans {st mid fin : UpState M}
    (hrun : M.UpRun st mid) :
    M.UpRun mid fin → M.UpRun st fin := by
  induction hrun with
  | nil _ => exact fun h => h
  | @cons _ _ _ _ hstep _ ih => exact fun h => UpRun.cons hstep (ih h)

/-- **A step of an execution.**  The execution from `st` to `fin` factors
through the step that cuts `A` out of the configuration `u`.  This is the
sense in which the printed proof speaks of "the first `{33A}` molecule" and of
"cutting previous atoms `p1` and `p2` as free": all three are steps of one run
of UP. -/
def Prop124RunStepIn (M : RawIncidence) (st fin u : UpState M)
    (A : Finset M.Atom) (u' : UpState M) : Prop :=
  M.UpRun st u ∧ M.UpStep u A u' ∧ M.UpRun u' fin

/-- A step of an execution is in particular part of an execution. -/
theorem prop124Run_upRun_of_stepIn {st fin u u' : UpState M}
    {A : Finset M.Atom} (h : M.Prop124RunStepIn st fin u A u') :
    M.UpRun st fin :=
  prop124Run_upRun_trans h.1 (UpRun.cons h.2.1 h.2.2)

/-- A step that cuts a single atom removes exactly that atom. -/
theorem prop124Run_remaining_eq_erase {u u' : UpState M} {A : Finset M.Atom}
    {p : M.Atom} (hstep : M.UpStep u A u') (hA : A = {p}) :
    u'.remaining = u.remaining.erase p := by
  cases hstep with
  | @degTwo n _ _ _ =>
      have hn : n = p := Finset.singleton_inj.mp hA
      rw [hn]
  | chooseDegThree _ _ _ => exact absurd hA.symm (Finset.singleton_ne_empty p)
  | chooseAny _ _ _ _ => exact absurd hA.symm (Finset.singleton_ne_empty p)
  | @cutSingle m _ _ =>
      have hm : m = p := Finset.singleton_inj.mp hA
      rw [hm]
  | @cutPair m k _ _ _ hkm _ _ =>
      exfalso
      have hcard : ({m, k} : Finset M.Atom).card = 2 :=
        Finset.card_pair (Ne.symm hkm)
      rw [hA, Finset.card_singleton] at hcard
      omega

/-! ## Fixed ends of a piece, read in the configuration it is cut from -/

/-- A port that carries a fixed end of a piece already carried a fixed end in
the configuration the piece is cut from: by Definition 8.3(2a) the free side
of a cut gains no fixed end. -/
theorem prop124Run_portForm_of_piecePortForm_fixed {S A : Finset M.Atom}
    {q : M.Port} (h : M.piecePortForm S A q = .nonemptyEnd .fixed) :
    M.portForm S q = .nonemptyEnd .fixed := by
  classical
  by_cases hS : M.SegmentIntact S (M.portEdge q)
  · by_cases hA : M.SegmentIntact A (M.portEdge q)
    · rw [M.portForm_of_intact hS, ← M.piecePortForm_of_inside hS hA]
      exact h
    · exact absurd h (M.piecePortForm_ne_fixed_of_affected hS hA)
  · rw [← M.piecePortForm_of_broken (A := A) hS]
    exact h

/-- The maximal ov-segment of a newly fixed end stays broken for the rest of
the execution. -/
theorem prop124Run_not_segmentIntact_of_created {u u' v : UpState M}
    {A : Finset M.Atom} {f : M.Port} (hstep : M.UpStep u A u')
    (hbefore : M.portForm u.remaining f ≠ .nonemptyEnd .fixed)
    (hafter : M.portForm u'.remaining f = .nonemptyEnd .fixed)
    (hlater : M.UpRun u' v) :
    ¬ M.SegmentIntact v.remaining (M.portEdge f) :=
  not_segmentIntact_of_subset (M.upRun_remaining_subset hlater)
    (not_segmentIntact_of_newlyFixed hstep.remaining_subset hbefore hafter)

/-! ## Remark 8.17 at a step of an execution -/

/-- **Remark 8.17 at a step of an execution.**

> "there exist two free ends `e1'` and `e2'` in the elementary molecules
> `{p1}` and `{p2}` respectively (i.e. with `e1'` belonging to the same
> ov-segment as `e1` in the original molecule, and same for `e2'` and `e2`)."

If a step of an execution cuts the single atom `p` and turns the port `f` of
another atom into a fixed end, then the piece `{p}` carries a free end on the
maximal ov-segment of `f`.  This is `exists_free_end_of_newlyFixed_singleton`,
read at a step of a run. -/
theorem prop124Run_exists_pieceFreeEndAt {u u' : UpState M}
    {A : Finset M.Atom} {p : M.Atom} {f : M.Port} (hstep : M.UpStep u A u')
    (hA : A = {p}) (hfp : M.portAtom f ≠ p)
    (hbefore : M.portForm u.remaining f ≠ .nonemptyEnd .fixed)
    (hafter : M.portForm u'.remaining f = .nonemptyEnd .fixed) :
    ∃ g : M.Port, M.PieceFreeEndAt u.remaining {p} p g ∧
      M.SameMaximalOvSegment (M.portEdge f) (M.portEdge g) := by
  have hrem := prop124Run_remaining_eq_erase hstep hA
  rw [hrem] at hafter
  obtain ⟨g, hgatom, hgseg, hgfree⟩ :=
    M.exists_free_end_of_newlyFixed_singleton hfp hbefore hafter
  exact ⟨g, ⟨hgatom, hgfree⟩, hgseg⟩

/-! ## Proposition 10.4(2): the two free ends lie on different segments -/

/-- **The Proposition 10.4(2) argument of the printed proof.**

> "otherwise the two atoms in the `{33A}` molecule are connected by an
> ov-segment containing both `(e1, e1')` and `(e2, e2')` and goes through
> `p1`, so they are connected by two different ov-segments, violating
> Proposition 10.4 (2)."

If `e1'` and `e2'` lay on one maximal ov-segment, then so would the fixed ends
`e1` and `e2`, and that segment would join the two atoms of the `{33}`
molecule; the bond of the molecule is a second such segment, and
`NoTwoOvSegments` identifies the two.  That is impossible, because the bond's
segment is still intact in the configuration the molecule is cut from while
the segment of `e1` was broken when `e1` was created. -/
theorem prop124Run_not_sameMaximalOvSegment (h104 : M.NoTwoOvSegments)
    {S A : Finset M.Atom} {n₁ n₂ : M.Atom} (hne : n₁ ≠ n₂)
    (hbond : M.PieceBondBetween S A n₁ n₂) {f₁ f₂ g₁ g₂ : M.Port}
    (hf₁ : M.portAtom f₁ = n₁) (hf₂ : M.portAtom f₂ = n₂)
    (hbroken : ¬ M.SegmentIntact S (M.portEdge f₁))
    (hseg₁ : M.SameMaximalOvSegment (M.portEdge f₁) (M.portEdge g₁))
    (hseg₂ : M.SameMaximalOvSegment (M.portEdge f₂) (M.portEdge g₂)) :
    ¬ M.SameMaximalOvSegment (M.portEdge g₁) (M.portEdge g₂) := by
  intro hg
  have h12 : M.SameMaximalOvSegment (M.portEdge f₁) (M.portEdge f₂) :=
    M.sameMaximalOvSegment_trans (M.sameMaximalOvSegment_trans hseg₁ hg)
      (M.sameMaximalOvSegment_symm hseg₂)
  obtain ⟨bp, -, hbp, -, hbpb, -, hsees, -⟩ := hbond
  have hn₁bond : n₁ ∈ M.segmentAtoms (M.portEdge bp) := by
    rw [← hbp]; exact M.portAtom_mem_segmentAtoms bp
  have hn₂bond : n₂ ∈ M.segmentAtoms (M.portEdge bp) :=
    M.mem_segmentAtoms_of_seesAtom hsees
  have hn₁f : n₁ ∈ M.segmentAtoms (M.portEdge f₁) := by
    rw [← hf₁]; exact M.portAtom_mem_segmentAtoms f₁
  have hn₂f : n₂ ∈ M.segmentAtoms (M.portEdge f₁) := by
    rw [M.segmentAtoms_congr h12, ← hf₂]
    exact M.portAtom_mem_segmentAtoms f₂
  have hsame : M.SameMaximalOvSegment (M.portEdge f₁) (M.portEdge bp) :=
    h104 n₁ n₂ hne _ _ hn₁f hn₂f hn₁bond hn₂bond
  exact hbroken ((M.segmentIntact_congr S hsame).mpr
    (section12_segmentIntact_of_piecePortForm_eq_bond hbpb))

/-- The two free ends `e1'` and `e2'` sit on different edges, so they are two
*different* ends of the piece `{p1}` as clause (3a)(ii) of Definition 9.4
requires. -/
theorem prop124Run_portEdge_ne (h104 : M.NoTwoOvSegments)
    {S A : Finset M.Atom} {n₁ n₂ : M.Atom} (hne : n₁ ≠ n₂)
    (hbond : M.PieceBondBetween S A n₁ n₂) {f₁ f₂ g₁ g₂ : M.Port}
    (hf₁ : M.portAtom f₁ = n₁) (hf₂ : M.portAtom f₂ = n₂)
    (hbroken : ¬ M.SegmentIntact S (M.portEdge f₁))
    (hseg₁ : M.SameMaximalOvSegment (M.portEdge f₁) (M.portEdge g₁))
    (hseg₂ : M.SameMaximalOvSegment (M.portEdge f₂) (M.portEdge g₂)) :
    M.portEdge g₁ ≠ M.portEdge g₂ := by
  intro hEq
  refine prop124Run_not_sameMaximalOvSegment h104 hne hbond hf₁ hf₂ hbroken
    hseg₁ hseg₂ ?_
  rw [hEq]
  exact M.sameMaximalOvSegment_refl _

/-! ## "Neither `p1` nor `p2` has deg 2 when it is cut" -/

/-- **The invariant of Proposition 12.2(3) along an execution.**  As long as no
step of the execution cuts a pair, every surviving atom keeps degree at least
3.  This is `allDegreeAtLeastThree_of_upStep` propagated along a run. -/
theorem prop124Run_allDegreeAtLeastThree_of_upRun
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hreg : M.IsRegular) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) (h104 : M.NoTwoOvSegments)
    {st u : UpState M} (hrun : M.UpRun st u) :
    (∀ (v : UpState M) (B : Finset M.Atom) (v' : UpState M),
        M.UpRun st v → M.UpStep v B v' → M.UpRun v' u → B.card ≤ 1) →
      M.UpInvariant st → M.AllDegreeAtLeastThree st.remaining →
        M.AllDegreeAtLeastThree u.remaining := by
  induction hrun with
  | nil _ => intro _ _ hall; exact hall
  | @cons v₀ v₁ w B hstep hrest ih =>
      intro hcard hinv hall
      refine ih (fun v C v' hv hstepv hv' =>
        hcard v C v' (UpRun.cons hstep hv) hstepv hv') (hstep.upInvariant hinv)
        ?_
      exact M.allDegreeAtLeastThree_of_upStep hpath hacyclic hreg htop hbottom
        h104 hstep hinv hall (hcard v₀ B v₁ (UpRun.nil v₀) hstep hrest)

/-- **"Neither `p1` nor `p2` has deg 2 when it is cut".**  An atom cut alone
out of a configuration all of whose atoms have degree at least 3 is cut as a
`{3}` or as a `{4}` molecule, because no atom ever has degree more than 4. -/
theorem prop124Run_pieceDegree_three_or_four (hpath : M.LinePathWellFormed)
    (hreg : M.IsRegular) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) {u u' : UpState M}
    {A : Finset M.Atom} {p : M.Atom} (hstep : M.UpStep u A u') (hA : A = {p})
    (hinv : M.UpInvariant u) (hall : M.AllDegreeAtLeastThree u.remaining) :
    M.pieceDegree u.remaining {p} p = 3 ∨
      M.pieceDegree u.remaining {p} p = 4 := by
  have hp : p ∈ u.remaining :=
    M.mem_remaining_of_mem_cut hstep hinv
      (by rw [hA]; exact Finset.mem_singleton_self p)
  have heq : M.pieceDegree u.remaining {p} p = M.degreeIn u.remaining p :=
    M.pieceDegree_eq_degreeIn hpath hreg (Finset.mem_singleton_self p)
  have hlow := hall p hp
  have hsum := M.degreeIn_add_card_fixedPortsIn htop hbottom u.remaining p
  rcases Nat.lt_or_ge (M.degreeIn u.remaining p) 4 with h4 | h4
  · exact Or.inl (by omega)
  · exact Or.inr (by omega)

/-! ## Definition 9.4(3e) with a free end of an earlier component -/

/-- **Definition 9.4(3e) through the alternative `|x_e - x_e'| <= e^(1-v)`.**
The printed proof names the `{3}` case for the piece `{p2}`; clause (3e)
offers the same alternative for a `{4}` molecule, with no side condition at an
O-atom -- a `{4}` molecule has no fixed end, so Proposition 9.2(2) imposes
none -- so the degree-4 case is covered as well.  As in `Prop124`, the order
`{p1} ≺cut {p2}` is taken from the cutting sequence `t`, not from the
splitting datum's own `precedesCut` field. -/
theorem prop124Run_goodFour_of_priorFreeEndOrBond_dist_le
    {S : Finset M.Atom} {p₁ p₂ : M.Atom} {d : ℕ} {D : M.SplittingData d}
    {t : CutTree M} {q₁ q₂ : M.Port} (hdeg : M.pieceDegree S {p₂} p₂ = 4)
    (h₂ : M.PieceFreeEndAt S {p₂} p₂ q₂) (hord : D.OrdersBy t)
    (hprec : M.CutPrecedes t {p₁} {p₂}) (hatom : M.portAtom q₁ = p₁)
    (hfree : D.freeEndOrBondIn {p₁} q₁)
    (hdist : dist (D.x (M.portEdge q₂)) (D.x (M.portEdge q₁)) ≤
      D.epsOneMinusUpsilon) :
    M.GoodFour S {p₂} D :=
  ⟨p₂, rfl, hdeg, Or.inr (Or.inl ⟨q₂, h₂, p₁, q₁,
    priorFreeEndOrBond_of_cutPrecedes hord hprec hatom hfree, hdist⟩)⟩

/-- **Sub-case one of Proposition 12.2(4) when `p1 != p2`.**  The piece `{p2}`,
of degree 3 or of degree 4, is a good molecule in the sense of Definition 9.4.

The hypothesis `hO` is the O-atom side condition of clause (3a)(iii) for the
degree-3 case; the degree-4 case does not need it. -/
theorem prop124Run_isGoodPiece_single_of_priorFreeEndOrBond
    (htop : M.AtomsHaveTwoTopPorts) (hbottom : M.AtomsHaveTwoBottomPorts)
    {S : Finset M.Atom} {p₁ p₂ : M.Atom} {d : ℕ} {D : M.SplittingData d}
    {t : CutTree M} {q₁ q₂ : M.Port}
    (hdeg : M.pieceDegree S {p₂} p₂ = 3 ∨ M.pieceDegree S {p₂} p₂ = 4)
    (h₂ : M.PieceFreeEndAt S {p₂} p₂ q₂) (hord : D.OrdersBy t)
    (hprec : M.CutPrecedes t {p₁} {p₂}) (hatom : M.portAtom q₁ = p₁)
    (hfree : D.freeEndOrBondIn {p₁} q₁) (hp : p₁ ≠ p₂)
    (hO : M.atomKind p₂ = .O → ∀ r : M.Port,
      M.PieceFixedEndAt S {p₂} p₂ r → ¬ M.SerialPortsAt q₂ r)
    (hdist : dist (D.x (M.portEdge q₂)) (D.x (M.portEdge q₁)) ≤
      D.epsOneMinusUpsilon) :
    M.IsGoodPiece S {p₂} D := by
  rcases hdeg with hdeg | hdeg
  · exact isGoodPiece_single_of_priorFreeEndOrBond_dist_le htop hbottom hdeg h₂
      hord hprec hatom hfree hp hO hdist
  · exact Or.inr (Or.inr (Or.inr (Or.inr
      (prop124Run_goodFour_of_priorFreeEndOrBond_dist_le hdeg h₂ hord hprec
        hatom hfree hdist))))

/-! ## The record of an already cut component -/

/-- The history field `freeEndOrBondIn` of a splitting datum is faithful to the
piece `{p}` cut out of the configuration `S`: every free end of that piece is
recorded as a free end or bond of the component `{p}`.  Clauses (3a) and (3e)
of Definition 9.4 read the end `e'` off that record, and the printed proof
takes `e'` to be the free end `e1'` of the component `{p1}`. -/
def Prop124RunRecordsFreeEnds (M : RawIncidence) {d : ℕ}
    (D : M.SplittingData d) (S : Finset M.Atom) (p : M.Atom) : Prop :=
  ∀ q : M.Port, M.PieceFreeEndAt S {p} p q → D.freeEndOrBondIn {p} q

/-! ## Proposition 12.2(4) over an execution: the case `p1 = p2` -/

/-- **Proposition 12.2(4) over an execution, the case `p1 = p2`.**

Given an execution of UP, a step of it that cuts a `{33A}` molecule
`A = {n1, n2}` with its two fixed ends `e1` and `e2`, and one earlier step of
the same execution that cuts the single atom `p` and creates both fixed ends,
Remark 8.17 produces the two free ends `e1'` and `e2'` of the piece `{p}`, and
the two sub-cases of `splitting124` cover every splitting datum: in the first
the piece `{p}` is a good molecule, and in the second the `{33A}` molecule is,
both in the literal sense of Definition 9.4.

The hypothesis `hdeg` is the printed "neither `p1` nor `p2` has deg 2 when it
is cut"; `prop124Run_pieceDegree_three_or_four` proves it for an execution
that has not yet cut a pair. -/
theorem prop124Run_cover_and_good_of_equal_cut_atoms
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hreg : M.IsRegular) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) (h104 : M.NoTwoOvSegments) (d : ℕ)
    {st fin s₃₃ s₃₃' u u' : UpState M} {A : Finset M.Atom}
    {p n₁ n₂ : M.Atom} {f₁ f₂ : M.Port} (hinv : M.UpInvariant st)
    (hmono : M.MonoProperty st)
    (hocc : M.Prop124RunStepIn st fin s₃₃ A s₃₃')
    (h33A : M.PieceIsThirtyThreeA s₃₃.remaining A) (hne : n₁ ≠ n₂)
    (hA : A = {n₁, n₂})
    (hf₁ : M.PieceFixedEndAt s₃₃.remaining A n₁ f₁)
    (hf₂ : M.PieceFixedEndAt s₃₃.remaining A n₂ f₂)
    (hcut : M.Prop124RunStepIn st s₃₃ u {p} u')
    (hdeg : M.pieceDegree u.remaining {p} p = 3 ∨
      M.pieceDegree u.remaining {p} p = 4)
    (hb₁ : M.portForm u.remaining f₁ ≠ .nonemptyEnd .fixed)
    (ha₁ : M.portForm u'.remaining f₁ = .nonemptyEnd .fixed)
    (hb₂ : M.portForm u.remaining f₂ ≠ .nonemptyEnd .fixed)
    (ha₂ : M.portForm u'.remaining f₂ = .nonemptyEnd .fixed) :
    ∃ g₁ g₂ : M.Port, M.PieceFreeEndAt u.remaining {p} p g₁ ∧
      M.PieceFreeEndAt u.remaining {p} p g₂ ∧
      M.SameMaximalOvSegment (M.portEdge f₁) (M.portEdge g₁) ∧
      M.SameMaximalOvSegment (M.portEdge f₂) (M.portEdge g₂) ∧
      ∀ D : M.SplittingData d, D.AgreesOnSegments →
        ((M.splitting124 d (M.portEdge g₁) (M.portEdge g₂)).Part (0 : Fin 2) D ∨
            (M.splitting124 d (M.portEdge g₁)
              (M.portEdge g₂)).Part (1 : Fin 2) D) ∧
          ((M.splitting124 d (M.portEdge g₁)
              (M.portEdge g₂)).Part (0 : Fin 2) D →
            M.IsGoodPiece u.remaining {p} D) ∧
          ((M.splitting124 d (M.portEdge g₁)
              (M.portEdge g₂)).Part (1 : Fin 2) D →
            M.IsGoodPiece s₃₃.remaining A D) := by
  classical
  obtain ⟨hpre, hstep33, -⟩ := hocc
  obtain ⟨-, hstepp, hafter⟩ := hcut
  have hinv33 : M.UpInvariant s₃₃ :=
    (M.upRun_invariants hpath hacyclic hreg htop hbottom hpre hinv hmono).1
  have hrem : u'.remaining = u.remaining.erase p :=
    prop124Run_remaining_eq_erase hstepp rfl
  have hsub : s₃₃.remaining ⊆ u'.remaining := M.upRun_remaining_subset hafter
  have hp₁ : M.portAtom f₁ ≠ p := by
    rw [hf₁.1]
    intro hEq
    have hmem : n₁ ∈ u'.remaining :=
      hsub (M.mem_remaining_of_mem_cut hstep33 hinv33
        (by rw [hA]; exact Finset.mem_insert_self n₁ {n₂}))
    rw [hrem, hEq] at hmem
    exact (Finset.mem_erase.mp hmem).1 rfl
  have hp₂ : M.portAtom f₂ ≠ p := by
    rw [hf₂.1]
    intro hEq
    have hmem : n₂ ∈ u'.remaining :=
      hsub (M.mem_remaining_of_mem_cut hstep33 hinv33
        (by rw [hA]
            exact Finset.mem_insert_of_mem (Finset.mem_singleton_self n₂)))
    rw [hrem, hEq] at hmem
    exact (Finset.mem_erase.mp hmem).1 rfl
  obtain ⟨g₁, hg₁, hseg₁⟩ :=
    prop124Run_exists_pieceFreeEndAt hstepp rfl hp₁ hb₁ ha₁
  obtain ⟨g₂, hg₂, hseg₂⟩ :=
    prop124Run_exists_pieceFreeEndAt hstepp rfl hp₂ hb₂ ha₂
  have hbroken : ¬ M.SegmentIntact s₃₃.remaining (M.portEdge f₁) :=
    prop124Run_not_segmentIntact_of_created hstepp hb₁ ha₁ hafter
  have hbond : M.PieceBondBetween s₃₃.remaining A n₁ n₂ :=
    pieceBondBetween_of_pieceIsThirtyThree h33A.1 hA
  have hgne : M.portEdge g₁ ≠ M.portEdge g₂ :=
    prop124Run_portEdge_ne h104 hne hbond hf₁.1 hf₂.1 hbroken hseg₁ hseg₂
  have hO : M.atomKind p = .O → ¬ M.SerialPortsAt g₁ g₂ := by
    intro hkind
    refine not_serialPortsAt_of_pieceBondBetween h104 hne hbond hf₁.1 hf₂.1
      hbroken ?_ hseg₁ hseg₂
    rw [hg₁.1]
    exact hkind
  refine ⟨g₁, g₂, hg₁, hg₂, hseg₁, hseg₂, fun D hagree =>
    ⟨splitting124_cover _ _ D, fun hpart => ?_, fun hpart => ?_⟩⟩
  · exact isGoodPiece_single_of_part_zero_of_equal_cut_atoms htop hbottom hdeg
      hg₁ hg₂ hgne hO hpart
  · exact isGoodPiece_thirtyThreeA_of_part_one h33A hne hA hf₁ hf₂ hagree hseg₁
      hseg₂ hpart

/-! ## Proposition 12.2(4) over an execution: the case `p1 != p2` -/

/-- **Proposition 12.2(4) over an execution, the case `p1 != p2`.**

Given an execution of UP, a step of it that cuts a `{33A}` molecule
`A = {n1, n2}` with its two fixed ends `e1` and `e2`, and two earlier steps of
the same execution, cutting the distinct single atoms `p1` and `p2` and
creating `e1` and `e2` respectively, Remark 8.17 produces the free end `e1'`
of the piece `{p1}` and the free end `e2'` of the piece `{p2}`, and the two
sub-cases of `splitting124` cover every splitting datum: in the first the
piece `{p2}` is a good molecule, and in the second the `{33A}` molecule is,
both in the literal sense of Definition 9.4.

The conditions on the splitting datum are the printed "note that `p1` is cut
before `p2`" -- which is `{p1} ≺cut {p2}` of Definition 8.16, taken from a
cutting sequence `t` that the datum orders by, not from the datum's own
unconstrained `precedesCut` field -- and the faithfulness of the datum's
record of the already cut component `{p1}`.  The hypothesis `hO₂` is the
O-atom side condition of Definition 9.4(3a)(iii) described in the module
header; it is assumed, not proved. -/
theorem prop124Run_cover_and_good_of_distinct_cut_atoms
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hreg : M.IsRegular) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) (d : ℕ)
    {st fin s₃₃ s₃₃' u₁ u₁' u₂ u₂' : UpState M} {A : Finset M.Atom}
    {p₁ p₂ n₁ n₂ : M.Atom} {f₁ f₂ : M.Port} (hinv : M.UpInvariant st)
    (hmono : M.MonoProperty st)
    (hocc : M.Prop124RunStepIn st fin s₃₃ A s₃₃')
    (h33A : M.PieceIsThirtyThreeA s₃₃.remaining A) (hne : n₁ ≠ n₂)
    (hA : A = {n₁, n₂})
    (hf₁ : M.PieceFixedEndAt s₃₃.remaining A n₁ f₁)
    (hf₂ : M.PieceFixedEndAt s₃₃.remaining A n₂ f₂)
    (hcut₁ : M.Prop124RunStepIn st s₃₃ u₁ {p₁} u₁')
    (hcut₂ : M.Prop124RunStepIn st s₃₃ u₂ {p₂} u₂') (hp : p₁ ≠ p₂)
    (hdeg : M.pieceDegree u₂.remaining {p₂} p₂ = 3 ∨
      M.pieceDegree u₂.remaining {p₂} p₂ = 4)
    (hO₂ : M.atomKind p₂ = .O → ∀ g r : M.Port,
      M.PieceFreeEndAt u₂.remaining {p₂} p₂ g →
        M.PieceFixedEndAt u₂.remaining {p₂} p₂ r → ¬ M.SerialPortsAt g r)
    (hb₁ : M.portForm u₁.remaining f₁ ≠ .nonemptyEnd .fixed)
    (ha₁ : M.portForm u₁'.remaining f₁ = .nonemptyEnd .fixed)
    (hb₂ : M.portForm u₂.remaining f₂ ≠ .nonemptyEnd .fixed)
    (ha₂ : M.portForm u₂'.remaining f₂ = .nonemptyEnd .fixed) :
    ∃ g₁ g₂ : M.Port, M.PieceFreeEndAt u₁.remaining {p₁} p₁ g₁ ∧
      M.PieceFreeEndAt u₂.remaining {p₂} p₂ g₂ ∧
      M.SameMaximalOvSegment (M.portEdge f₁) (M.portEdge g₁) ∧
      M.SameMaximalOvSegment (M.portEdge f₂) (M.portEdge g₂) ∧
      ∀ D : M.SplittingData d, D.AgreesOnSegments →
        ∀ t : CutTree M, D.OrdersBy t → M.CutPrecedes t {p₁} {p₂} →
        M.Prop124RunRecordsFreeEnds D u₁.remaining p₁ →
        ((M.splitting124 d (M.portEdge g₁) (M.portEdge g₂)).Part (0 : Fin 2) D ∨
            (M.splitting124 d (M.portEdge g₁)
              (M.portEdge g₂)).Part (1 : Fin 2) D) ∧
          ((M.splitting124 d (M.portEdge g₁)
              (M.portEdge g₂)).Part (0 : Fin 2) D →
            M.IsGoodPiece u₂.remaining {p₂} D) ∧
          ((M.splitting124 d (M.portEdge g₁)
              (M.portEdge g₂)).Part (1 : Fin 2) D →
            M.IsGoodPiece s₃₃.remaining A D) := by
  classical
  obtain ⟨hpre, hstep33, -⟩ := hocc
  obtain ⟨-, hstep₁, hafter₁⟩ := hcut₁
  obtain ⟨-, hstep₂, hafter₂⟩ := hcut₂
  have hinv33 : M.UpInvariant s₃₃ :=
    (M.upRun_invariants hpath hacyclic hreg htop hbottom hpre hinv hmono).1
  have hp₁ : M.portAtom f₁ ≠ p₁ := by
    rw [hf₁.1]
    intro hEq
    have hmem : n₁ ∈ u₁'.remaining :=
      M.upRun_remaining_subset hafter₁
        (M.mem_remaining_of_mem_cut hstep33 hinv33
          (by rw [hA]; exact Finset.mem_insert_self n₁ {n₂}))
    rw [prop124Run_remaining_eq_erase hstep₁ rfl, hEq] at hmem
    exact (Finset.mem_erase.mp hmem).1 rfl
  have hp₂ : M.portAtom f₂ ≠ p₂ := by
    rw [hf₂.1]
    intro hEq
    have hmem : n₂ ∈ u₂'.remaining :=
      M.upRun_remaining_subset hafter₂
        (M.mem_remaining_of_mem_cut hstep33 hinv33
          (by rw [hA]
              exact Finset.mem_insert_of_mem (Finset.mem_singleton_self n₂)))
    rw [prop124Run_remaining_eq_erase hstep₂ rfl, hEq] at hmem
    exact (Finset.mem_erase.mp hmem).1 rfl
  obtain ⟨g₁, hg₁, hseg₁⟩ :=
    prop124Run_exists_pieceFreeEndAt hstep₁ rfl hp₁ hb₁ ha₁
  obtain ⟨g₂, hg₂, hseg₂⟩ :=
    prop124Run_exists_pieceFreeEndAt hstep₂ rfl hp₂ hb₂ ha₂
  refine ⟨g₁, g₂, hg₁, hg₂, hseg₁, hseg₂, fun D hagree t hord hprec hrec =>
    ⟨splitting124_cover _ _ D, fun hpart => ?_, fun hpart => ?_⟩⟩
  · refine prop124Run_isGoodPiece_single_of_priorFreeEndOrBond htop hbottom
      hdeg hg₂ hord hprec hg₁.1 (hrec g₁ hg₁) hp
      (fun hkind r hr => hO₂ hkind g₂ r hg₂ hr) ?_
    rw [dist_comm]
    exact (part_zero_splitting124_iff _ _ D).mp hpart
  · exact isGoodPiece_thirtyThreeA_of_part_one h33A hne hA hf₁ hf₂ hagree hseg₁
      hseg₂ hpart

/-! ## Proposition 12.2(4) over an execution -/

/-- **Proposition 12.2(4) over an execution of UP.**

> "In the subsequent cuttings, consider the first `{33A}` molecule (which
> exists due to (2)) and the two fixed ends `(e1, e2)` at it, which are
> created when cutting previous atoms `p1` and `p2` as free."

Given an execution of UP, a step of it that cuts a `{33A}` molecule
`A = {n1, n2}`, the two fixed ends `e1` and `e2` at that molecule, and, for
each of them, an earlier step of the same execution which cuts a single atom
and creates it, the two sub-cases of `splitting124` cover every splitting
datum, and in each sub-case one of the two named pieces -- the single-atom
piece `{p2}` in the first, the `{33A}` molecule in the second -- is a good
molecule in the literal sense of Definition 9.4.

The hypothesis `hcase` is the dichotomy of the printed proof: either the two
fixed ends come from one and the same cutting operation (the printed
`p1 = p2`, an atom being cut only once), or from cuts of two distinct atoms
(the printed `p1 != p2`).  The conditions on the splitting datum are required
only in the second case, where clause (3a) of Definition 9.4 reads the end
`e1'` off the record of the already cut component `{p1}`: there the datum must
order by a cutting sequence `t` that cuts `{p1}` before `{p2}`, and its record
of `{p1}` must be faithful.  The hypothesis `hO₂` is likewise needed only in
that case; it is the O-atom side condition of clause (3a)(iii) described in
the module header, and it is assumed, not proved. -/
theorem prop124Run_cover_and_good (hpath : M.LinePathWellFormed)
    (hacyclic : M.ParentAcyclic) (hreg : M.IsRegular)
    (htop : M.AtomsHaveTwoTopPorts) (hbottom : M.AtomsHaveTwoBottomPorts)
    (h104 : M.NoTwoOvSegments) (d : ℕ)
    {st fin s₃₃ s₃₃' u₁ u₁' u₂ u₂' : UpState M} {A : Finset M.Atom}
    {p₁ p₂ n₁ n₂ : M.Atom} {f₁ f₂ : M.Port} (hinv : M.UpInvariant st)
    (hmono : M.MonoProperty st)
    (hocc : M.Prop124RunStepIn st fin s₃₃ A s₃₃')
    (h33A : M.PieceIsThirtyThreeA s₃₃.remaining A) (hne : n₁ ≠ n₂)
    (hA : A = {n₁, n₂})
    (hf₁ : M.PieceFixedEndAt s₃₃.remaining A n₁ f₁)
    (hf₂ : M.PieceFixedEndAt s₃₃.remaining A n₂ f₂)
    (hcut₁ : M.Prop124RunStepIn st s₃₃ u₁ {p₁} u₁')
    (hcut₂ : M.Prop124RunStepIn st s₃₃ u₂ {p₂} u₂')
    (hcase : (u₁ = u₂ ∧ p₁ = p₂) ∨ p₁ ≠ p₂)
    (hdeg : M.pieceDegree u₂.remaining {p₂} p₂ = 3 ∨
      M.pieceDegree u₂.remaining {p₂} p₂ = 4)
    (hO₂ : M.atomKind p₂ = .O → ∀ g r : M.Port,
      M.PieceFreeEndAt u₂.remaining {p₂} p₂ g →
        M.PieceFixedEndAt u₂.remaining {p₂} p₂ r → ¬ M.SerialPortsAt g r)
    (hb₁ : M.portForm u₁.remaining f₁ ≠ .nonemptyEnd .fixed)
    (ha₁ : M.portForm u₁'.remaining f₁ = .nonemptyEnd .fixed)
    (hb₂ : M.portForm u₂.remaining f₂ ≠ .nonemptyEnd .fixed)
    (ha₂ : M.portForm u₂'.remaining f₂ = .nonemptyEnd .fixed) :
    ∃ g₁ g₂ : M.Port, M.PieceFreeEndAt u₁.remaining {p₁} p₁ g₁ ∧
      M.PieceFreeEndAt u₂.remaining {p₂} p₂ g₂ ∧
      M.SameMaximalOvSegment (M.portEdge f₁) (M.portEdge g₁) ∧
      M.SameMaximalOvSegment (M.portEdge f₂) (M.portEdge g₂) ∧
      ∀ D : M.SplittingData d, D.AgreesOnSegments →
        (p₁ ≠ p₂ →
          (∃ t : CutTree M, D.OrdersBy t ∧ M.CutPrecedes t {p₁} {p₂}) ∧
            M.Prop124RunRecordsFreeEnds D u₁.remaining p₁) →
        ((M.splitting124 d (M.portEdge g₁) (M.portEdge g₂)).Part (0 : Fin 2) D ∨
            (M.splitting124 d (M.portEdge g₁)
              (M.portEdge g₂)).Part (1 : Fin 2) D) ∧
          ((M.splitting124 d (M.portEdge g₁)
              (M.portEdge g₂)).Part (0 : Fin 2) D →
            M.IsGoodPiece u₂.remaining {p₂} D) ∧
          ((M.splitting124 d (M.portEdge g₁)
              (M.portEdge g₂)).Part (1 : Fin 2) D →
            M.IsGoodPiece s₃₃.remaining A D) := by
  classical
  rcases hcase with ⟨hu, hpp⟩ | hp
  · subst hu
    subst hpp
    have hrem : u₂'.remaining = u₁'.remaining := by
      rw [prop124Run_remaining_eq_erase hcut₂.2.1 rfl,
        prop124Run_remaining_eq_erase hcut₁.2.1 rfl]
    rw [hrem] at ha₂
    obtain ⟨g₁, g₂, hg₁, hg₂, hs₁, hs₂, hmain⟩ :=
      prop124Run_cover_and_good_of_equal_cut_atoms hpath hacyclic hreg htop
        hbottom h104 d hinv hmono hocc h33A hne hA hf₁ hf₂ hcut₁ hdeg hb₁ ha₁
        hb₂ ha₂
    exact ⟨g₁, g₂, hg₁, hg₂, hs₁, hs₂, fun D hagree _ => hmain D hagree⟩
  · obtain ⟨g₁, g₂, hg₁, hg₂, hs₁, hs₂, hmain⟩ :=
      prop124Run_cover_and_good_of_distinct_cut_atoms hpath hacyclic hreg htop
        hbottom d hinv hmono hocc h33A hne hA hf₁ hf₂ hcut₁ hcut₂ hp hdeg hO₂
        hb₁ ha₁ hb₂ ha₂
    refine ⟨g₁, g₂, hg₁, hg₂, hs₁, hs₂, fun D hagree hextra => ?_⟩
    obtain ⟨⟨t, hord, hprec⟩, hrec⟩ := hextra hp
    exact hmain D hagree t hord hprec hrec

end RawIncidence

end Boltzmann.Molecule
