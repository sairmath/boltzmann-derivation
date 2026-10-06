module

public import Boltzmann.Molecule.Cutting.Good
public import Boltzmann.Molecule.Cutting.CutOrder
public import Boltzmann.Molecule.Cutting.Splitting

/-!
# Proposition 12.2(4): the two sub-cases that produce a good molecule

Locked source: arXiv:2408.07818v3 (Deng-Hani-Ma), Proposition 12.2(4),
printed page 127:

> "(4) If `M` contains at most one deg 3 atom and contains a cycle, then we
> can split into 2 sub-cases such that for each sub-case we have
> `#good >= 1`."

The proof, printed page 129:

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

Figure 42, printed page 129:

> "Figure 42.  The proof of Proposition 12.2 (4).  Here both `p1 = p2` is cut
> as free before the `{33A}` molecule `{n1, n2}` (and thus `≺cut {n1, n2}` as
> in Definition 8.16), so there exist free ends `e1'` and `e2'` in `{p1}` such
> that we have `z_{e1} = z_{e1'}` and `z_{e2} = z_{e2'}` for the fixed ends
> `e1` and `e2` in `{n1, n2}` (cf. Remark 8.17), which leads to the
> splitting."

Remark 8.17, printed page 74, the sentence the proof cites:

> "Suppose we have a cutting sequence, and one of the cuttings breaks a
> maximal ov-segment `σ` as in Definition 8.3 and creates free and fixed ends.
> Then for any such fixed end `e`, there always exists a free end or bond `e'`
> such that `ze = ze'`, and we have `Y ≺cut X` where `X` and `Y` are the final
> components containing `e` and `e'` respectively."

## What is formalized here

*The splitting.*  `splitting124` is the dichotomy of the displayed formula,
built as a `Splitting` of Definition 8.9 with `numCases = 2` over the
configuration space `M.SplittingData d` of Definition 9.4.  Coverage
(`splitting124_cover`) and disjointness (`splitting124_not_both`) are proved,
not assumed; they are the instances for this splitting of the general
`Splitting.exists_part` and `Splitting.part_unique` of
`Boltzmann.Molecule.Cutting.Splitting`.

*The two sub-case implications.*  Each sub-case implication is proved in the
literal sense of Definition 9.4 as transcribed in
`Boltzmann.Molecule.Cutting.Good`:

* sub-case one, `p1 = p2`: `goodThree_of_pieceEnds_dist_le` and
  `goodFour_of_pieceEnds_dist_le` produce clause (3a) resp. (3e) through the
  alternative `|x_ei - x_ej| <= eps^(1-upsilon)`, whose side condition at an
  O-atom is supplied by `not_serialPortsAt_of_pieceBondBetween`, the
  Proposition 10.4(2) argument of the printed proof;
* sub-case one, `p1 != p2`: `goodThree_of_priorFreeEndOrBond_dist_le`
  produces clause (3a) through the alternative
  `|x_e - x_e'| <= eps^(1-upsilon)`, where `e'` is the free end of the earlier
  component `{p1}`, which `≺cut`-precedes `{p2}` by Definition 8.16;
* sub-case two: `goodThirtyThreeA_of_fixedEnds_dist_gt` produces clause (3b)
  through the alternative `|x_e1 - x_e7| >= eps^(1-upsilon)`.

*The cut order.*  Clause (3a) names the end `e'` in a component `Y` with
`Y ≺cut X`, and `SplittingData` records `≺cut` as a bare relation
`precedesCut`.  A splitting datum is free to declare anything there, so the
lemmas below never take `PriorFreeEndOrBond` as given: they take a cutting
sequence `t` (a `CutTree`), the hypothesis `D.OrdersBy t` that the datum's
`precedesCut` extends the order `CutPrecedes` that `t` determines
(Definition 8.16), and the hypothesis `M.CutPrecedes t {p1} {p2}` that `t`
really does cut `{p1}` before `{p2}`, and build `PriorFreeEndOrBond` from
those with `priorFreeEndOrBond_of_cutPrecedes`.

*The O-atom side condition of clause (3a)(iii).*  For the alternative
`|x_e - x_e'| <= eps^(1-upsilon)` the condition with content, as Proposition
9.2(1) states it on printed page 77, is that the free end `e` at `n` be
non-serial with the fixed end `e1` when `n` is an O-atom; see the header of
`Boltzmann.Molecule.Cutting.Good`.  The printed proof of Proposition 12.2(4)
does not verify it in the case `p1 != p2` -- it verifies the other half,
which is automatic -- so it is carried as an explicit hypothesis `hO` of
every lemma below that uses this alternative, and is discharged nowhere.  In
the case `p1 = p2` no such hypothesis is needed: the alternative used there
is `|x_ei - x_ej| <= eps^(1-upsilon)`, whose side condition is the printed
Proposition 10.4(2) argument.

*The identification of variables.*  The printed equalities
`z_{e1'} = z_{e1}` come from the Dirac factors of Definition 7.3(1), which
force the associated variable to be constant along a maximal ov-segment; this
is the hypothesis `SplittingData.AgreesOnSegments`, and it is the only place
where the equality of variables enters.

*What is not formalized.*  The conclusion `#good >= 1` is a statement about a
whole run of the algorithm UP: it needs the existence of the first `{33A}`
molecule (Proposition 12.2(2)), the record of which atoms were cut before it,
and a count of good pieces over the run.  None of that run-level bookkeeping
is available in this layer, so no theorem here asserts `#good >= 1`.  What is
proved instead, for each of the two shapes of the printed proof, is
`isGoodPiece_single_or_thirtyThreeA_of_equal_cut_atoms` and
`isGoodPiece_single_or_thirtyThreeA_of_distinct_cut_atoms`: given the data the
printed proof has in hand before the dichotomy, at least one of the two named
pieces -- the single-atom piece and the `{33A}` piece -- is a good molecule in
the sense of Definition 9.4, in every configuration.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

namespace RawIncidence

variable {M : RawIncidence}

/-! ## Seriality is local to one atom -/

/-- Seriality of Definition 3.1 relates two ports of one atom, so ports at
different atoms are never serial.  This is why the printed half of clause
(3a)(iii) of Definition 9.4, "`e'` is not serial with `e1`", holds of its own
accord when the end `e'` lies at an atom of an earlier component.  The half
with content, "`e` is not serial with `e1`", is about two ports of the very
same atom `n` and is not touched by this. -/
theorem not_serialPortsAt_of_portAtom_ne {p q : M.Port}
    (h : M.portAtom p ≠ M.portAtom q) : ¬ M.SerialPortsAt p q :=
  fun hs => h hs.1

/-- A free end of a piece is in particular an end of that piece, so it is
admissible as one of the ends `ei` of Definition 9.4. -/
theorem pieceEndAt_of_pieceFreeEndAt {S A : Finset M.Atom} {n : M.Atom}
    {p : M.Port} (h : M.PieceFreeEndAt S A n p) : M.PieceEndAt S A n p :=
  ⟨h.1, by rw [h.2]; exact fun hEq => EdgeForm.noConfusion hEq⟩

/-! ## Ov-segments carrying a bond, and ov-segments already broken -/

/-- A port carrying a bond of a piece sits on a maximal ov-segment that is
still intact in the state the piece is cut from: Definition 8.3(2a) draws a
bond only on a segment that the current state has not yet broken. -/
theorem section12_segmentIntact_of_piecePortForm_eq_bond {S A : Finset M.Atom}
    {p : M.Port} (h : M.piecePortForm S A p = .bond) :
    M.SegmentIntact S (M.portEdge p) := by
  by_contra hS
  rw [M.piecePortForm_of_broken hS] at h
  rcases M.portForm_of_broken hS with hf | hf <;> rw [hf] at h <;>
    exact EdgeForm.noConfusion h

/-- A port that a cut turns into a fixed end sits on a maximal ov-segment that
the cut breaks. -/
theorem not_segmentIntact_of_newlyFixed {S T : Finset M.Atom} {f : M.Port}
    (hsub : T ⊆ S) (hS : M.portForm S f ≠ .nonemptyEnd .fixed)
    (hT : M.portForm T f = .nonemptyEnd .fixed) :
    ¬ M.SegmentIntact T (M.portEdge f) := fun hint =>
  hS ((M.portForm_eq_of_segmentIntact hsub hint).symm.trans hT)

/-- A maximal ov-segment that is broken stays broken as further atoms are cut
away. -/
theorem not_segmentIntact_of_subset {S T : Finset M.Atom} {e : M.Edge}
    (hsub : S ⊆ T) (h : ¬ M.SegmentIntact T e) : ¬ M.SegmentIntact S e :=
  fun hi => h (hi.mono hsub)

/-! ## The bond of a `{33}` molecule, named at its two atoms -/

/-- The bond of Definition 8.11(4) read from the other atom. -/
theorem pieceBondBetween_symm {S A : Finset M.Atom} {m n : M.Atom}
    (h : M.PieceBondBetween S A m n) : M.PieceBondBetween S A n m := by
  obtain ⟨p, q, hp, hq, hpb, hqb, hps, hqs⟩ := h
  exact ⟨q, p, hq, hp, hqb, hpb, hqs, hps⟩

/-- A `{33}` molecule presented as `{n1, n2}` carries a bond between `n1` and
`n2`, whichever way Definition 8.11(4) names its two atoms. -/
theorem pieceBondBetween_of_pieceIsThirtyThree {S A : Finset M.Atom}
    {n₁ n₂ : M.Atom} (h : M.PieceIsThirtyThree S A) (hA : A = {n₁, n₂}) :
    M.PieceBondBetween S A n₁ n₂ := by
  obtain ⟨m, n, hmn, hA', hbond, -, -⟩ := h
  have hpair : ({m, n} : Finset M.Atom) = {n₁, n₂} := by rw [← hA', hA]
  have hm : m = n₁ ∨ m = n₂ := by
    have hmem : m ∈ ({n₁, n₂} : Finset M.Atom) := by
      rw [← hpair]; exact Finset.mem_insert_self m {n}
    rcases Finset.mem_insert.mp hmem with h' | h'
    · exact Or.inl h'
    · exact Or.inr (Finset.mem_singleton.mp h')
  have hn : n = n₁ ∨ n = n₂ := by
    have hmem : n ∈ ({n₁, n₂} : Finset M.Atom) := by
      rw [← hpair]
      exact Finset.mem_insert_of_mem (Finset.mem_singleton_self n)
    rcases Finset.mem_insert.mp hmem with h' | h'
    · exact Or.inl h'
    · exact Or.inr (Finset.mem_singleton.mp h')
  rcases hm with hm | hm
  · rcases hn with hn | hn
    · exact absurd (hm.trans hn.symm) hmn
    · rw [hm, hn] at hbond; exact hbond
  · rcases hn with hn | hn
    · rw [hm, hn] at hbond; exact pieceBondBetween_symm hbond
    · exact absurd (hm.trans hn.symm) hmn

/-! ## A `{3}` molecule has a fixed end -/

/-- Every atom carries four ports, so a one-atom piece of degree 3 has exactly
one fixed end; this is the end `e1` that Definition 9.4(3a) names. -/
theorem exists_pieceFixedEndAt_of_pieceDegree_eq_three
    (htop : M.AtomsHaveTwoTopPorts) (hbottom : M.AtomsHaveTwoBottomPorts)
    {S A : Finset M.Atom} {n : M.Atom} (h : M.pieceDegree S A n = 3) :
    ∃ p : M.Port, M.PieceFixedEndAt S A n p := by
  classical
  have hsum := M.pieceDegree_add_card_fixedPiecePortsAt htop hbottom S A n
  have hpos : 0 < (M.fixedPiecePortsAt S A n).card := by omega
  obtain ⟨p, hp⟩ := Finset.card_pos.mp hpos
  exact ⟨p, (M.mem_fixedPiecePortsAt S A n p).mp hp⟩

/-! ## Remark 8.17: the free ends `e1'` and `e2'` -/

/-- **Remark 8.17, the two free ends of the printed proof.**

> "there exist two free ends `e1'` and `e2'` in the elementary molecules
> `{p1}` and `{p2}` respectively (i.e. with `e1'` belonging to the same
> ov-segment as `e1` in the original molecule, and same for `e2'` and `e2`)."

Each half is `exists_free_end_of_newlyFixed_singleton`, applied to the cut of
`p1` out of the state `S1` and to the cut of `p2` out of the state `S2`. -/
theorem exists_free_ends_of_newlyFixed_pair {S₁ S₂ : Finset M.Atom}
    {p₁ p₂ : M.Atom} {f₁ f₂ : M.Port} (h₁ : M.portAtom f₁ ≠ p₁)
    (hS₁ : M.portForm S₁ f₁ ≠ .nonemptyEnd .fixed)
    (hT₁ : M.portForm (S₁.erase p₁) f₁ = .nonemptyEnd .fixed)
    (h₂ : M.portAtom f₂ ≠ p₂)
    (hS₂ : M.portForm S₂ f₂ ≠ .nonemptyEnd .fixed)
    (hT₂ : M.portForm (S₂.erase p₂) f₂ = .nonemptyEnd .fixed) :
    ∃ q₁ q₂ : M.Port,
      (M.portAtom q₁ = p₁ ∧
          M.SameMaximalOvSegment (M.portEdge f₁) (M.portEdge q₁) ∧
          M.piecePortForm S₁ {p₁} q₁ = .nonemptyEnd .free) ∧
        (M.portAtom q₂ = p₂ ∧
          M.SameMaximalOvSegment (M.portEdge f₂) (M.portEdge q₂) ∧
          M.piecePortForm S₂ {p₂} q₂ = .nonemptyEnd .free) := by
  obtain ⟨q₁, hq₁⟩ := M.exists_free_end_of_newlyFixed_singleton h₁ hS₁ hT₁
  obtain ⟨q₂, hq₂⟩ := M.exists_free_end_of_newlyFixed_singleton h₂ hS₂ hT₂
  exact ⟨q₁, q₂, hq₁, hq₂⟩

/-! ## Definition 8.16 feeding Definition 9.4(3a) -/

/-- The ordering field `precedesCut` of the splitting data is the ordering
`≺cut` of Definition 8.16 determined by the cutting sequence `t`. -/
def SplittingData.OrdersBy {d : ℕ} (D : M.SplittingData d) (t : CutTree M) :
    Prop :=
  ∀ Y X : Finset M.Atom, M.CutPrecedes t Y X → D.precedesCut Y X

/-- **Remark 8.17 feeding Definition 9.4(3a).**  If the cutting sequence cuts
`{p1}` before `{p2}`, so that `{p1} ≺cut {p2}` by Definition 8.16, then a free
end of the piece `{p1}` is one of the ends `e'` that clause (3a) may use for
the piece `{p2}`. -/
theorem priorFreeEndOrBond_of_cutPrecedes {d : ℕ} {D : M.SplittingData d}
    {t : CutTree M} (hord : D.OrdersBy t) {p₁ p₂ : M.Atom} {q₁ : M.Port}
    (hprec : M.CutPrecedes t {p₁} {p₂}) (hatom : M.portAtom q₁ = p₁)
    (hfree : D.freeEndOrBondIn {p₁} q₁) :
    M.PriorFreeEndOrBond D {p₂} p₁ q₁ :=
  ⟨{p₁}, hord _ _ hprec, Finset.mem_singleton_self p₁, hatom, hfree⟩

/-! ## The identification `z_{e1'} = z_{e1}` of Remark 8.17 -/

/-- **The equalities `z_{e1'} = z_{e1}` and `z_{e2'} = z_{e2}`.**

The Dirac factors of Definition 7.3(1) force the associated variable
`z_e = (x_e, v_e)` to be the same for all edges of one maximal ov-segment, and
this is the identification that Definition 8.12(3) performs when a cut breaks
a segment.  A splitting datum that records those variables therefore satisfies
this condition. -/
def SplittingData.AgreesOnSegments {d : ℕ} (D : M.SplittingData d) : Prop :=
  ∀ e f : M.Edge, M.SameMaximalOvSegment e f → D.x e = D.x f ∧ D.v e = D.v f

/-- The position variable is constant along a maximal ov-segment. -/
theorem SplittingData.x_eq_of_sameMaximalOvSegment {d : ℕ}
    {D : M.SplittingData d} (h : D.AgreesOnSegments) {e f : M.Edge}
    (hef : M.SameMaximalOvSegment e f) : D.x e = D.x f := (h e f hef).1

/-- The velocity variable is constant along a maximal ov-segment. -/
theorem SplittingData.v_eq_of_sameMaximalOvSegment {d : ℕ}
    {D : M.SplittingData d} (h : D.AgreesOnSegments) {e f : M.Edge}
    (hef : M.SameMaximalOvSegment e f) : D.v e = D.v f := (h e f hef).2

/-! ## The splitting into two sub-cases -/

/-- **The splitting of Proposition 12.2(4).**

> "We perform the splitting by considering the dichotomy:
>   either `|x_{e1'} - x_{e2'}| <= eps^(1-upsilon)` or
>   `|x_{e1'} - x_{e2'}| > eps^(1-upsilon)`."

This is a splitting in the sense of Definition 8.9 with two sub-cases, over
the configuration space `M.SplittingData d` of Definition 9.4: sub-case `0` is
the former alternative and sub-case `1` the latter. -/
noncomputable def splitting124 (M : RawIncidence) (d : ℕ) (e₁ e₂ : M.Edge) :
    Splitting (M.SplittingData d) where
  numCases := 2
  subCase D := if dist (D.x e₁) (D.x e₂) ≤ D.epsOneMinusUpsilon then 0 else 1

/-- The splitting of Proposition 12.2(4) has exactly two sub-cases. -/
@[simp] theorem splitting124_numCases (M : RawIncidence) (d : ℕ)
    (e₁ e₂ : M.Edge) : (M.splitting124 d e₁ e₂).numCases = 2 := rfl

/-- The classifying map of the splitting of Proposition 12.2(4). -/
theorem subCase_splitting124 {d : ℕ} (e₁ e₂ : M.Edge)
    (D : M.SplittingData d) :
    (M.splitting124 d e₁ e₂).subCase D =
      if dist (D.x e₁) (D.x e₂) ≤ D.epsOneMinusUpsilon then
        (0 : Fin 2) else (1 : Fin 2) := rfl

/-- **Sub-case one.**  A configuration lies in the first sub-case exactly when
`|x_{e1'} - x_{e2'}| <= eps^(1-upsilon)`. -/
theorem part_zero_splitting124_iff {d : ℕ} (e₁ e₂ : M.Edge)
    (D : M.SplittingData d) :
    (M.splitting124 d e₁ e₂).Part (0 : Fin 2) D ↔
      dist (D.x e₁) (D.x e₂) ≤ D.epsOneMinusUpsilon := by
  unfold Splitting.Part
  rw [subCase_splitting124]
  by_cases h : dist (D.x e₁) (D.x e₂) ≤ D.epsOneMinusUpsilon
  · simp [h]
  · simp [h]

/-- **Sub-case two.**  A configuration lies in the second sub-case exactly when
`|x_{e1'} - x_{e2'}| > eps^(1-upsilon)`. -/
theorem part_one_splitting124_iff {d : ℕ} (e₁ e₂ : M.Edge)
    (D : M.SplittingData d) :
    (M.splitting124 d e₁ e₂).Part (1 : Fin 2) D ↔
      D.epsOneMinusUpsilon < dist (D.x e₁) (D.x e₂) := by
  unfold Splitting.Part
  rw [subCase_splitting124]
  by_cases h : dist (D.x e₁) (D.x e₂) ≤ D.epsOneMinusUpsilon
  · simp [h, not_lt.mpr h]
  · simp [h, not_le.mp h]

/-- **Coverage of the splitting of Proposition 12.2(4).**  Every configuration
lies in one of the two sub-cases. -/
theorem splitting124_cover {d : ℕ} (e₁ e₂ : M.Edge) (D : M.SplittingData d) :
    (M.splitting124 d e₁ e₂).Part (0 : Fin 2) D ∨
      (M.splitting124 d e₁ e₂).Part (1 : Fin 2) D := by
  by_cases h : dist (D.x e₁) (D.x e₂) ≤ D.epsOneMinusUpsilon
  · exact Or.inl ((part_zero_splitting124_iff e₁ e₂ D).mpr h)
  · exact Or.inr ((part_one_splitting124_iff e₁ e₂ D).mpr (not_le.mp h))

/-- **Disjointness of the splitting of Proposition 12.2(4).**  No configuration
lies in both sub-cases. -/
theorem splitting124_not_both {d : ℕ} (e₁ e₂ : M.Edge)
    (D : M.SplittingData d)
    (h₀ : (M.splitting124 d e₁ e₂).Part (0 : Fin 2) D)
    (h₁ : (M.splitting124 d e₁ e₂).Part (1 : Fin 2) D) : False := by
  have hle := (part_zero_splitting124_iff e₁ e₂ D).mp h₀
  have hlt := (part_one_splitting124_iff e₁ e₂ D).mp h₁
  exact absurd hle (not_le.mpr hlt)

/-! ## Proposition 10.4(2): two free ends at one O-atom are not serial -/

/-- **The Proposition 10.4(2) argument of the printed proof.**

> "if `p1` is an O-atom, then `e1'` and `e2'` cannot be serial (otherwise the
> two atoms in the `{33A}` molecule are connected by an ov-segment containing
> both `(e1, e1')` and `(e2, e2')` and goes through `p1`, so they are
> connected by two different ov-segments, violating Proposition 10.4 (2))."

Serial ports at an O-atom lie on one maximal ov-segment, so seriality of `e1'`
and `e2'` would put the fixed ends `e1` and `e2` on one maximal ov-segment
through both `n1` and `n2`.  The bond of the `{33}` molecule is a second such
segment, and `NoTwoOvSegments` identifies the two; but the bond's segment is
still intact in the state the molecule is cut from, while the segment of `e1`
was broken when `e1` was created. -/
theorem not_serialPortsAt_of_pieceBondBetween (h104 : M.NoTwoOvSegments)
    {S A : Finset M.Atom} {n₁ n₂ : M.Atom} (hne : n₁ ≠ n₂)
    (hbond : M.PieceBondBetween S A n₁ n₂) {f₁ f₂ q₁ q₂ : M.Port}
    (hf₁ : M.portAtom f₁ = n₁) (hf₂ : M.portAtom f₂ = n₂)
    (hbroken : ¬ M.SegmentIntact S (M.portEdge f₁))
    (hO : M.atomKind (M.portAtom q₁) = .O)
    (hseg₁ : M.SameMaximalOvSegment (M.portEdge f₁) (M.portEdge q₁))
    (hseg₂ : M.SameMaximalOvSegment (M.portEdge f₂) (M.portEdge q₂)) :
    ¬ M.SerialPortsAt q₁ q₂ := by
  intro hser
  have hq : M.SameMaximalOvSegment (M.portEdge q₁) (M.portEdge q₂) :=
    M.sameMaximalOvSegment_of_serialPortsAt hO hser
  have h12 : M.SameMaximalOvSegment (M.portEdge f₁) (M.portEdge f₂) :=
    M.sameMaximalOvSegment_trans (M.sameMaximalOvSegment_trans hseg₁ hq)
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

/-! ## Sub-case one when `p1 = p2`: a good `{3}` or `{4}` molecule -/

/-- **Sub-case one of Proposition 12.2(4) when `p1 = p2`, the `{3}` case.**

> "if `|x_{e1'} - x_{e2'}| <= eps^(1-upsilon)`, then `{p1}` is cut as a good
> `{3}` or `{4}` molecule due to Definition 9.4."

Both `e1'` and `e2'` are ends of the piece `{p}`, so the alternative
`|x_ei - x_ej| <= eps^(1-upsilon)` of (9.46) applies, with the O-atom side
condition of clause (3a)(iii). -/
theorem goodThree_of_pieceEnds_dist_le {S : Finset M.Atom} {p : M.Atom}
    {d : ℕ} {D : M.SplittingData d} {q₁ q₂ r : M.Port}
    (hdeg : M.pieceDegree S {p} p = 3) (hr : M.PieceFixedEndAt S {p} p r)
    (h₁ : M.PieceEndAt S {p} p q₁) (h₂ : M.PieceEndAt S {p} p q₂)
    (hne : M.portEdge q₁ ≠ M.portEdge q₂)
    (hO : M.atomKind p = .O → ¬ M.SerialPortsAt q₁ q₂)
    (hdist : dist (D.x (M.portEdge q₁)) (D.x (M.portEdge q₂)) ≤
      D.epsOneMinusUpsilon) :
    M.GoodThree S {p} D :=
  ⟨p, rfl, hdeg, r, hr,
    Or.inr (Or.inr (Or.inr (Or.inl ⟨q₁, q₂, h₁, h₂, hne, hO, hdist⟩)))⟩

/-- **Sub-case one of Proposition 12.2(4) when `p1 = p2`, the `{4}` case.**
The same two ends of the piece `{p}` satisfy the alternative
`|x_ei - x_ej| <= eps^(1-upsilon)` of (9.50). -/
theorem goodFour_of_pieceEnds_dist_le {S : Finset M.Atom} {p : M.Atom}
    {d : ℕ} {D : M.SplittingData d} {q₁ q₂ : M.Port}
    (hdeg : M.pieceDegree S {p} p = 4)
    (h₁ : M.PieceEndAt S {p} p q₁) (h₂ : M.PieceEndAt S {p} p q₂)
    (hne : M.portEdge q₁ ≠ M.portEdge q₂)
    (hO : M.atomKind p = .O → ¬ M.SerialPortsAt q₁ q₂)
    (hdist : dist (D.x (M.portEdge q₁)) (D.x (M.portEdge q₂)) ≤
      D.epsOneMinusUpsilon) :
    M.GoodFour S {p} D :=
  ⟨p, rfl, hdeg, Or.inr (Or.inr (Or.inl ⟨q₁, q₂, h₁, h₂, hne, hO, hdist⟩))⟩

/-- **Sub-case one of Proposition 12.2(4) when `p1 = p2`.**  The piece `{p}`,
of degree 3 or of degree 4, is a good molecule in the sense of Definition
9.4. -/
theorem isGoodPiece_single_of_pieceEnds_dist_le
    (htop : M.AtomsHaveTwoTopPorts) (hbottom : M.AtomsHaveTwoBottomPorts)
    {S : Finset M.Atom} {p : M.Atom} {d : ℕ} {D : M.SplittingData d}
    {q₁ q₂ : M.Port}
    (hdeg : M.pieceDegree S {p} p = 3 ∨ M.pieceDegree S {p} p = 4)
    (h₁ : M.PieceEndAt S {p} p q₁) (h₂ : M.PieceEndAt S {p} p q₂)
    (hne : M.portEdge q₁ ≠ M.portEdge q₂)
    (hO : M.atomKind p = .O → ¬ M.SerialPortsAt q₁ q₂)
    (hdist : dist (D.x (M.portEdge q₁)) (D.x (M.portEdge q₂)) ≤
      D.epsOneMinusUpsilon) :
    M.IsGoodPiece S {p} D := by
  rcases hdeg with hdeg | hdeg
  · obtain ⟨r, hr⟩ :=
      M.exists_pieceFixedEndAt_of_pieceDegree_eq_three htop hbottom hdeg
    exact Or.inl (goodThree_of_pieceEnds_dist_le hdeg hr h₁ h₂ hne hO hdist)
  · exact Or.inr (Or.inr (Or.inr (Or.inr
      (goodFour_of_pieceEnds_dist_le hdeg h₁ h₂ hne hO hdist))))

/-! ## Sub-case one when `p1 != p2`: a good `{3}` molecule -/

/-- **Sub-case one of Proposition 12.2(4) when `p1 != p2`.**

> "In the former case, we may insert the corresponding indicator function, and
> this extra restriction implies that `{p2}` is cut as a good `{3}` molecule
> due to Definition 9.4 (note that `p1` is cut before `p2`)."

Here `e = e2'` is a free end of the piece `{p2}` and `e' = e1'` is a free end
or bond of the earlier component `{p1}`, so the alternative
`|x_e - x_e'| <= eps^(1-upsilon)` of (9.46) applies.  The order `{p1} ≺cut
{p2}` is not read off the splitting datum but off the cutting sequence `t`,
through `D.OrdersBy t`.  Of clause (3a)(iii), the printed half "`e'` is not
serial with `e1`" holds of its own accord because `e'` sits at the atom `p1`
and `e1` at `p2`; the half with content, "`e` is not serial with `e1`" of
Proposition 9.2(1), is the hypothesis `hO`, which the printed proof does not
supply. -/
theorem goodThree_of_priorFreeEndOrBond_dist_le {S : Finset M.Atom}
    {p₁ p₂ : M.Atom} {d : ℕ} {D : M.SplittingData d} {t : CutTree M}
    {q₁ q₂ r : M.Port}
    (hdeg : M.pieceDegree S {p₂} p₂ = 3) (hr : M.PieceFixedEndAt S {p₂} p₂ r)
    (h₂ : M.PieceFreeEndAt S {p₂} p₂ q₂) (hord : D.OrdersBy t)
    (hprec : M.CutPrecedes t {p₁} {p₂}) (hatom : M.portAtom q₁ = p₁)
    (hfree : D.freeEndOrBondIn {p₁} q₁) (hp : p₁ ≠ p₂)
    (hO : M.atomKind p₂ = .O → ¬ M.SerialPortsAt q₂ r)
    (hdist : dist (D.x (M.portEdge q₂)) (D.x (M.portEdge q₁)) ≤
      D.epsOneMinusUpsilon) :
    M.GoodThree S {p₂} D := by
  have hprior : M.PriorFreeEndOrBond D {p₂} p₁ q₁ :=
    priorFreeEndOrBond_of_cutPrecedes hord hprec hatom hfree
  have hns : ¬ M.SerialPortsAt q₁ r := by
    refine not_serialPortsAt_of_portAtom_ne ?_
    rw [hatom, hr.1]
    exact hp
  have hiii : M.atomKind p₂ = .O →
      ¬ M.SerialPortsAt q₂ r ∧ ¬ M.SerialPortsAt q₁ r :=
    fun hkind => ⟨hO hkind, hns⟩
  exact ⟨p₂, rfl, hdeg, r, hr, Or.inr (Or.inr (Or.inl
    ⟨q₂, h₂, p₁, q₁, hprior, hiii, hdist⟩))⟩

/-- **Sub-case one of Proposition 12.2(4) when `p1 != p2`.**  The piece `{p2}`
is a good molecule in the sense of Definition 9.4.

The fixed end `e1` of the piece is produced here rather than named, so the
O-atom hypothesis `hO` of clause (3a)(iii) is stated for every fixed end of
the piece; a `{3}` molecule has exactly one. -/
theorem isGoodPiece_single_of_priorFreeEndOrBond_dist_le
    (htop : M.AtomsHaveTwoTopPorts) (hbottom : M.AtomsHaveTwoBottomPorts)
    {S : Finset M.Atom} {p₁ p₂ : M.Atom} {d : ℕ} {D : M.SplittingData d}
    {t : CutTree M} {q₁ q₂ : M.Port} (hdeg : M.pieceDegree S {p₂} p₂ = 3)
    (h₂ : M.PieceFreeEndAt S {p₂} p₂ q₂) (hord : D.OrdersBy t)
    (hprec : M.CutPrecedes t {p₁} {p₂}) (hatom : M.portAtom q₁ = p₁)
    (hfree : D.freeEndOrBondIn {p₁} q₁) (hp : p₁ ≠ p₂)
    (hO : M.atomKind p₂ = .O → ∀ r : M.Port,
      M.PieceFixedEndAt S {p₂} p₂ r → ¬ M.SerialPortsAt q₂ r)
    (hdist : dist (D.x (M.portEdge q₂)) (D.x (M.portEdge q₁)) ≤
      D.epsOneMinusUpsilon) :
    M.IsGoodPiece S {p₂} D := by
  obtain ⟨r, hr⟩ :=
    M.exists_pieceFixedEndAt_of_pieceDegree_eq_three htop hbottom hdeg
  exact Or.inl
    (goodThree_of_priorFreeEndOrBond_dist_le hdeg hr h₂ hord hprec hatom hfree
      hp (fun hkind => hO hkind r hr) hdist)

/-! ## Sub-case two: a good `{33A}` molecule -/

/-- **Sub-case two of Proposition 12.2(4).**

> "In the latter case we have
> `|x_{e1'} - x_{e2'}| = |x_{e1} - x_{e2}| > eps^(1-upsilon)`, and this extra
> restriction implies that the `{33A}` molecule is good due to Definition
> 9.4."

The equality of the two distances is the identification of variables along a
maximal ov-segment, and the resulting inequality is the alternative
`|x_e1 - x_e7| >= eps^(1-upsilon)` of (9.47). -/
theorem goodThirtyThreeA_of_fixedEnds_dist_gt {S A : Finset M.Atom}
    {n₁ n₂ : M.Atom} {d : ℕ} {D : M.SplittingData d} {f₁ f₂ : M.Port}
    {e₁ e₂ : M.Edge} (h33A : M.PieceIsThirtyThreeA S A) (hne : n₁ ≠ n₂)
    (hA : A = {n₁, n₂}) (hf₁ : M.PieceFixedEndAt S A n₁ f₁)
    (hf₂ : M.PieceFixedEndAt S A n₂ f₂) (hagree : D.AgreesOnSegments)
    (hseg₁ : M.SameMaximalOvSegment (M.portEdge f₁) e₁)
    (hseg₂ : M.SameMaximalOvSegment (M.portEdge f₂) e₂)
    (hdist : D.epsOneMinusUpsilon < dist (D.x e₁) (D.x e₂)) :
    M.GoodThirtyThreeA S A D := by
  refine ⟨h33A, n₁, n₂, hne, hA, f₁, f₂, hf₁, hf₂, Or.inl ?_⟩
  rw [SplittingData.x_eq_of_sameMaximalOvSegment hagree hseg₁,
    SplittingData.x_eq_of_sameMaximalOvSegment hagree hseg₂]
  exact le_of_lt hdist

/-- **Sub-case two of Proposition 12.2(4).**  The `{33A}` molecule is a good
molecule in the sense of Definition 9.4. -/
theorem isGoodPiece_thirtyThreeA_of_fixedEnds_dist_gt {S A : Finset M.Atom}
    {n₁ n₂ : M.Atom} {d : ℕ} {D : M.SplittingData d} {f₁ f₂ : M.Port}
    {e₁ e₂ : M.Edge} (h33A : M.PieceIsThirtyThreeA S A) (hne : n₁ ≠ n₂)
    (hA : A = {n₁, n₂}) (hf₁ : M.PieceFixedEndAt S A n₁ f₁)
    (hf₂ : M.PieceFixedEndAt S A n₂ f₂) (hagree : D.AgreesOnSegments)
    (hseg₁ : M.SameMaximalOvSegment (M.portEdge f₁) e₁)
    (hseg₂ : M.SameMaximalOvSegment (M.portEdge f₂) e₂)
    (hdist : D.epsOneMinusUpsilon < dist (D.x e₁) (D.x e₂)) :
    M.IsGoodPiece S A D :=
  Or.inr (Or.inl (goodThirtyThreeA_of_fixedEnds_dist_gt h33A hne hA hf₁ hf₂
    hagree hseg₁ hseg₂ hdist))

/-! ## The two sub-cases, read off the splitting -/

/-- **Sub-case one of Proposition 12.2(4) when `p1 = p2`, stated on the
splitting.**  In the first sub-case of `splitting124`, the single-atom piece
`{p}` is good. -/
theorem isGoodPiece_single_of_part_zero_of_equal_cut_atoms
    (htop : M.AtomsHaveTwoTopPorts) (hbottom : M.AtomsHaveTwoBottomPorts)
    {S : Finset M.Atom} {p : M.Atom} {d : ℕ} {D : M.SplittingData d}
    {q₁ q₂ : M.Port}
    (hdeg : M.pieceDegree S {p} p = 3 ∨ M.pieceDegree S {p} p = 4)
    (h₁ : M.PieceFreeEndAt S {p} p q₁) (h₂ : M.PieceFreeEndAt S {p} p q₂)
    (hne : M.portEdge q₁ ≠ M.portEdge q₂)
    (hO : M.atomKind p = .O → ¬ M.SerialPortsAt q₁ q₂)
    (hpart : (M.splitting124 d (M.portEdge q₁) (M.portEdge q₂)).Part
      (0 : Fin 2) D) :
    M.IsGoodPiece S {p} D :=
  isGoodPiece_single_of_pieceEnds_dist_le htop hbottom hdeg
    (pieceEndAt_of_pieceFreeEndAt h₁) (pieceEndAt_of_pieceFreeEndAt h₂) hne hO
    ((part_zero_splitting124_iff _ _ D).mp hpart)

/-- **Sub-case one of Proposition 12.2(4) when `p1 != p2`, stated on the
splitting.**  In the first sub-case of `splitting124`, the single-atom piece
`{p2}` is good. -/
theorem isGoodPiece_single_of_part_zero_of_distinct_cut_atoms
    (htop : M.AtomsHaveTwoTopPorts) (hbottom : M.AtomsHaveTwoBottomPorts)
    {S : Finset M.Atom} {p₁ p₂ : M.Atom} {d : ℕ} {D : M.SplittingData d}
    {t : CutTree M} {q₁ q₂ : M.Port} (hdeg : M.pieceDegree S {p₂} p₂ = 3)
    (h₂ : M.PieceFreeEndAt S {p₂} p₂ q₂) (hord : D.OrdersBy t)
    (hprec : M.CutPrecedes t {p₁} {p₂}) (hatom : M.portAtom q₁ = p₁)
    (hfree : D.freeEndOrBondIn {p₁} q₁) (hp : p₁ ≠ p₂)
    (hO : M.atomKind p₂ = .O → ∀ r : M.Port,
      M.PieceFixedEndAt S {p₂} p₂ r → ¬ M.SerialPortsAt q₂ r)
    (hpart : (M.splitting124 d (M.portEdge q₁) (M.portEdge q₂)).Part
      (0 : Fin 2) D) :
    M.IsGoodPiece S {p₂} D := by
  refine isGoodPiece_single_of_priorFreeEndOrBond_dist_le htop hbottom hdeg h₂
    hord hprec hatom hfree hp hO ?_
  rw [dist_comm]
  exact (part_zero_splitting124_iff _ _ D).mp hpart

/-- **Sub-case two of Proposition 12.2(4), stated on the splitting.**  In the
second sub-case of `splitting124`, the `{33A}` molecule is good. -/
theorem isGoodPiece_thirtyThreeA_of_part_one {S A : Finset M.Atom}
    {n₁ n₂ : M.Atom} {d : ℕ} {D : M.SplittingData d} {f₁ f₂ q₁ q₂ : M.Port}
    (h33A : M.PieceIsThirtyThreeA S A) (hne : n₁ ≠ n₂) (hA : A = {n₁, n₂})
    (hf₁ : M.PieceFixedEndAt S A n₁ f₁) (hf₂ : M.PieceFixedEndAt S A n₂ f₂)
    (hagree : D.AgreesOnSegments)
    (hseg₁ : M.SameMaximalOvSegment (M.portEdge f₁) (M.portEdge q₁))
    (hseg₂ : M.SameMaximalOvSegment (M.portEdge f₂) (M.portEdge q₂))
    (hpart : (M.splitting124 d (M.portEdge q₁) (M.portEdge q₂)).Part
      (1 : Fin 2) D) :
    M.IsGoodPiece S A D :=
  isGoodPiece_thirtyThreeA_of_fixedEnds_dist_gt h33A hne hA hf₁ hf₂ hagree
    hseg₁ hseg₂ ((part_one_splitting124_iff _ _ D).mp hpart)

/-! ## At least one of the two named pieces is good -/

/-- **Proposition 12.2(4) for the data of the printed proof when `p1 = p2`.**

Given what the printed proof has in hand before the dichotomy -- a `{33A}`
molecule `{n1, n2}` cut out of the state `S33` with its two fixed ends `e1`
and `e2`, the earlier single-atom piece `{p}` of degree 3 or 4 carrying two
free ends `e1'` and `e2'` on the same maximal ov-segments as `e1` and `e2`,
and the segment of `e1` already broken when the `{33A}` molecule is cut --
at least one of the two pieces is a good molecule in the sense of Definition
9.4, in every configuration.

This is not the run-level statement `#good >= 1` of Proposition 12.2(4): that
one counts good molecules over a whole execution of UP, and needs the
existence of the first `{33A}` molecule and the record of the cuts preceding
it, neither of which is available here. -/
theorem isGoodPiece_single_or_thirtyThreeA_of_equal_cut_atoms
    (htop : M.AtomsHaveTwoTopPorts) (hbottom : M.AtomsHaveTwoBottomPorts)
    (h104 : M.NoTwoOvSegments) {S S₃₃ A : Finset M.Atom} {p n₁ n₂ : M.Atom}
    {d : ℕ} {D : M.SplittingData d} {q₁ q₂ f₁ f₂ : M.Port}
    (hdeg : M.pieceDegree S {p} p = 3 ∨ M.pieceDegree S {p} p = 4)
    (h₁ : M.PieceFreeEndAt S {p} p q₁) (h₂ : M.PieceFreeEndAt S {p} p q₂)
    (hqne : M.portEdge q₁ ≠ M.portEdge q₂)
    (h33A : M.PieceIsThirtyThreeA S₃₃ A) (hne : n₁ ≠ n₂) (hA : A = {n₁, n₂})
    (hf₁ : M.PieceFixedEndAt S₃₃ A n₁ f₁) (hf₂ : M.PieceFixedEndAt S₃₃ A n₂ f₂)
    (hbroken : ¬ M.SegmentIntact S₃₃ (M.portEdge f₁))
    (hagree : D.AgreesOnSegments)
    (hseg₁ : M.SameMaximalOvSegment (M.portEdge f₁) (M.portEdge q₁))
    (hseg₂ : M.SameMaximalOvSegment (M.portEdge f₂) (M.portEdge q₂)) :
    M.IsGoodPiece S {p} D ∨ M.IsGoodPiece S₃₃ A D := by
  have hO : M.atomKind p = .O → ¬ M.SerialPortsAt q₁ q₂ := by
    intro hkind
    refine not_serialPortsAt_of_pieceBondBetween h104 hne
      (pieceBondBetween_of_pieceIsThirtyThree h33A.1 hA) hf₁.1 hf₂.1
      hbroken ?_ hseg₁ hseg₂
    rw [h₁.1]
    exact hkind
  rcases splitting124_cover (M.portEdge q₁) (M.portEdge q₂) D with hp | hp
  · exact Or.inl (isGoodPiece_single_of_part_zero_of_equal_cut_atoms htop
      hbottom hdeg h₁ h₂ hqne hO hp)
  · exact Or.inr (isGoodPiece_thirtyThreeA_of_part_one h33A hne hA hf₁ hf₂
      hagree hseg₁ hseg₂ hp)

/-- **Proposition 12.2(4) for the data of the printed proof when
`p1 != p2`.**

Given what the printed proof has in hand before the dichotomy -- a `{33A}`
molecule `{n1, n2}` cut out of the state `S33` with its two fixed ends `e1`
and `e2`, the earlier single-atom piece `{p2}` of degree 3 carrying a free end
`e2'` on the maximal ov-segment of `e2`, and the still earlier component
`{p1}`, with `{p1} ≺cut {p2}` because the cutting sequence `t` cuts it first,
carrying a free end or bond `e1'` on the maximal ov-segment of `e1` -- at
least one of the two pieces is a good molecule in the sense of Definition 9.4,
in every configuration.

Two caveats.  The one of the `p1 = p2` statement applies verbatim: this is not
the run-level statement `#good >= 1`.  And `hO` is the side condition of
clause (3a)(iii) that the printed proof leaves unchecked here; see the module
header. -/
theorem isGoodPiece_single_or_thirtyThreeA_of_distinct_cut_atoms
    (htop : M.AtomsHaveTwoTopPorts) (hbottom : M.AtomsHaveTwoBottomPorts)
    {S S₃₃ A : Finset M.Atom} {p₁ p₂ n₁ n₂ : M.Atom} {d : ℕ}
    {D : M.SplittingData d} {t : CutTree M} {q₁ q₂ f₁ f₂ : M.Port}
    (hdeg : M.pieceDegree S {p₂} p₂ = 3)
    (h₂ : M.PieceFreeEndAt S {p₂} p₂ q₂) (hord : D.OrdersBy t)
    (hprec : M.CutPrecedes t {p₁} {p₂}) (hatom : M.portAtom q₁ = p₁)
    (hfree : D.freeEndOrBondIn {p₁} q₁) (hp : p₁ ≠ p₂)
    (hO : M.atomKind p₂ = .O → ∀ r : M.Port,
      M.PieceFixedEndAt S {p₂} p₂ r → ¬ M.SerialPortsAt q₂ r)
    (h33A : M.PieceIsThirtyThreeA S₃₃ A) (hne : n₁ ≠ n₂) (hA : A = {n₁, n₂})
    (hf₁ : M.PieceFixedEndAt S₃₃ A n₁ f₁) (hf₂ : M.PieceFixedEndAt S₃₃ A n₂ f₂)
    (hagree : D.AgreesOnSegments)
    (hseg₁ : M.SameMaximalOvSegment (M.portEdge f₁) (M.portEdge q₁))
    (hseg₂ : M.SameMaximalOvSegment (M.portEdge f₂) (M.portEdge q₂)) :
    M.IsGoodPiece S {p₂} D ∨ M.IsGoodPiece S₃₃ A D := by
  rcases splitting124_cover (M.portEdge q₁) (M.portEdge q₂) D with hpart | hpart
  · exact Or.inl (isGoodPiece_single_of_part_zero_of_distinct_cut_atoms htop
      hbottom hdeg h₂ hord hprec hatom hfree hp hO hpart)
  · exact Or.inr (isGoodPiece_thirtyThreeA_of_part_one h33A hne hA hf₁ hf₂
      hagree hseg₁ hseg₂ hpart)

end RawIncidence

end Boltzmann.Molecule
