module

public import Boltzmann.Molecule.Cutting.Prop1217

/-!
# Proposition 12.17: the initial link case and the weakly degenerate case

Locked source: arXiv:2408.07818v3, printed pages 149--151.  As in
`Boltzmann.Molecule.Cutting.Prop1217`, `e` stands for the paper's scale and
`v` for the constant `upsilon = 3^(-d-1)` of Definition 9.4, `zU` and `zD`
for the thin layers `zeta_U` and `zeta_D` of Definition 12.12, and `rho'''`
for the density selected there.

Printed page 149, the paragraph that introduces the result:

> "Now we can prove the next case of Proposition 9.7, namely Proposition 12.17
> below, which contains the initial link case (when `zD` is absent) and the
> weak degenerate case (where there are many weak degeneracies in `MD` as
> defined in Definition 12.16) below.  In the weakly degenerate case we choose
> Option 2 in Definition 12.14, which allows to gain from the weak degeneracy
> conditions at the `{3}` and `{4}` molecules in `MD`."

Printed page 150, Definition 12.16:

> "Define the atom pair `{n, n'}` to be weakly degenerate if they are
> ov-adjacent C-atoms, and we have the restriction (by indicator functions)
> `|t_n - t_n'| <= e^v`.  Define also one atom `n` to be weakly degenerate if
> it is C-atom and we have the restriction `|v_e - v_e'| <= e^v` for two
> distinct edges `(e, e')` at `n`."

Printed page 150, Proposition 12.17:

> "Suppose `M` satisfies the assumptions in Reduction 1, and we apply the layer
> selection process in Definition 12.12.  Then, Proposition 9.7 is true if `zD`
> is absent.
>   Moreover, recall the definition of weak degeneracy in Definition 12.16.  If
> `G <= (C3*)^(-1) · rho'''` (with `G` defined in Proposition 12.15) and we make
> the restriction that there exist at least `B := (C2*)^(-1) · rho'''` weakly
> degenerate atoms and atom pairs in `V` (by inserting an indicator function
> `1_wea.deg`), then Proposition 9.7 is also true."

Printed page 150, the proof, in full:

> "Proof.  Recall our goal is to prove (12.11), see Reduction 1.
>   Proof part 1.  If `zD` is absent, let `MU` be the remaining molecule after
> applying Option 1 in Definition 12.14.  Note that `MU` is a forest by the
> proof of Proposition 12.15 (1).  We simply cut it into elementary molecules
> using UP.  Clearly `#{33B} = #{44} = 0`, and `#{4} <= (C5*)^(-1) · rho'''` by
> Proposition 12.15 (the number of full components of `MU` equals that of
> `M~_zU` after Option 1 in Definition 12.14, which is at most
> `(C5*)^(-1) · rho'''` by Proposition 12.13).
>   Next, for each `p` as in Proposition 12.15 (1) and the corresponding bottom
> end `e`, consider the maximal ov-segment containing `e` in `MU`, and the
> first atom `m` that is cut in this ov-segment.  This `m` may belong to a
> `{4}` molecule but in at most `(C5*)^(-1) · rho'''` cases.  Moreover it
> cannot belong to a `{2}` molecule; in fact, it cannot be cut as `{2}`
> molecule in Definition 12.1 (1) (as it has a bottom non-fixed edge when it is
> cut), and cannot be cut as `{2}` molecule in 12.1 (3) (because `m` belongs to
> `Sn` for some atom `n` and has only one parent in `Sn` thanks to the fact
> that `MU` is a forest; see Figure 49).
>   As such, we know that with at most `(C5*)^(-1) · rho'''` exceptions, each
> such atom `m` defined above must belong to either a `{33A}` molecule (which
> can be treated as good, see Reduction 1) or a `{3}` molecule `X = {m}`.
> Moreover, if `e` is initial linked to some `e'`, which belongs to an
> elementary molecule that is either `X` or in `MU` and cut before `X` or cut
> in Option 1 of Definition 12.14, then this `X` must be good molecule due to
> Definition 9.4.  In summary, from the `>= rho'''/4` particle lines `p` in
> Proposition 12.15 (1), we obtain at least `rho'''/8` good molecules (each
> bottom end may be involved in two initial links).  This then leads to
>     `#good >= rho'''/8`,  `#{4} <= 200(C5*)^(-1) · rho'''`;
>     `rho''' >= (C7*)^(-10L) · rho`
> by the above arguments and Proposition 12.15 (1) and Definition 12.12.  This
> clearly implies (12.11).
>   Proof part 2.  Now assume `zD` exists, and `G <= (C3*)^(-1) · rho'''`, and
> there exist at least `B` weakly degenerate atoms and atom pairs in `V`.  By
> splitting into `|log e|^(C* B)` sub-cases (by decomposing `1` into the
> corresponding indicator functions), we may fix one choice of these atoms and
> pairs.  Then we apply Option 2 of Definition 12.14 and cut `M` into
> elementary molecules.  Clearly `#{33B} = #{44} = 0`, and
>     `#{4} <= 100(C5*)^(-1) · rho''' + G <= 2(C3*)^(-1) · rho'''`
> by Proposition 12.15 (2) and assumption on `G`.  Moreover, if we exclude the
> (at most `2(C3*)^(-1) · rho'''`) exceptional atoms in `V` that belong to
> `{4}` molecules, then each atom in `V` belongs to a `{3}` molecule.  In
> addition, if `n` is a weakly degenerate atom then `{n}` is a good molecule by
> Definition 9.4; if `{n, n'}` is a weakly degenerate pair, and `n` is cut
> before `n'`, then `{n'}` is also a good molecule by Definition 9.4.  In
> either case, the `B` weakly degenerate atoms and pairs lead to at least `B/4`
> good molecules, thus
>     `#good >= (4C2*)^(-1) · rho'''`,  `#{4} <= 2(C3*)^(-1) · rho'''`;
>     `rho''' >= (C8*)^(-1) · rho`,
> which implies (12.11)."

Printed page 151, the reduction paragraph that leads into Proposition 12.18:

> "We then apply Option 1 in Definition 12.14 and reduce to the molecule `MUD`
> that satisfies (3a)--(3c) of Proposition 12.15.  In particular the number of
> components of `MD` satisfies `#comp(MD) >= G` by (3b) of Proposition 12.15.
> Using also the upper bound on the contribution to `#{4}` of Option 1 in
> Definition 12.14 (proved in Proposition 12.15), we see that Proposition 9.7
> (i.e. (12.11)) now follows from the following"

## What this file proves

`Boltzmann.Molecule.Cutting.Prop1217` transcribes Definition 12.16, proves the
two gain steps of Proof part 2 and the arithmetic that both parts call "this
clearly implies (12.11)", and leaves Proposition 12.17 itself as the
definition-level predicates `proposition1217StatementInitialLink`,
`proposition1217StatementWeaklyDegenerate` and `proposition1217Statement`.
This file proves those three predicates from printed inputs carried as named
hypotheses.  Those predicates are weaker than the printed conclusion of
Proposition 9.7: they ask only for a complete cutting of `M` into elementary
molecules satisfying (12.11), and omit the printed "Clearly
`#{33B} = #{44} = 0`" that Proposition 9.7 needs in order to classify every
elementary molecule as good, normal or bad.  Those two extra conclusions are
supplied separately, for each proof part, by
`q1217_initialLink_reductionOne_conditions` and
`q1217_weakDegeneracy_reductionOne_conditions`.

The gain step of Proof part 1 -- "if `e` is initial linked to some `e'`, which
belongs to an elementary molecule that is either `X` or in `MU` and cut before
`X` or cut in Option 1 of Definition 12.14, then this `X` must be good
molecule due to Definition 9.4" -- is proved here as
`q1217_goodThree_of_initialLink`: the two readings of "either `X` or an
earlier molecule" are exactly the fifth and the sixth alternative of
Definition 9.4(3a).  The printed `{33A}` alternative of the same sentence is
the other disjunct of `q1217InitialLinkOutcome`; its goodness is *not*
assumed at the piece but derived from the printed Reduction 1 convention
"all `{33A}` molecules are good", carried once for the whole cutting as the
field `thirtyThreeA_good`.

Both parts lose a factor by a counting argument, and both counting arguments
are carried out on `Finset`s here, not asserted between free variables.  In
Proof part 1 the printed parenthesis "each bottom end may be involved in two
initial links" is the statement that the map sending a selected particle line
to the good molecule it produces has fibres of size at most two.  The printed
exceptions, "This `m` may belong to a `{4}` molecule but in at most
`(C5*)^(-1) · rho'''` cases", are an explicit `Finset` of particle lines whose
piece is a `{4}` molecule, and their number is *derived* from `#{4}` of the
same cutting, not assumed.  In Proof part 2 the printed "lead to at least
`B/4` good molecules" is realised as two halvings: the exceptional weak
degeneracies are discarded, and their number is again derived from `#{4}` of
the cutting, while the retained ones map onto good molecules with fibres of
size at most two.  A weakly degenerate *atom* cut as a `{4}` molecule is in
fact still good, by Definition 9.4(3e), and is treated as such here; what the
exclusion is needed for is a weakly degenerate *pair* whose second atom is cut
as a `{4}` molecule, since (9.50) has no time alternative.

## What is carried as a hypothesis, and what is not proved at all

Proposition 12.18 is not proved here; its obligation is supplied as a local hypothesis, not a global axiom: nothing in this
file discharges `proposition1217Prop1218Obligation`.  What this file adds to
the residual interface of `Prop1217.lean` is
`q1217_residual_complete_cutting`, which makes explicit that the cutting the
reduction produces really is a complete cutting of the whole molecule: every
atom of `M` is cut by one of its steps, the pieces of distinct steps are
disjoint, no step is repeated, and the number of steps is at most the number
of atoms, so the tally cannot be inflated by repeating one profitable piece;
and `q1217_residual_reductionOne_conditions`, which carries the other two
conclusions of Proposition 12.18, `#{44} = 0` and "each `{33B}` molecule is
good", along the composition with the cuttings of Option 1.

The following printed content of pages 149--151 is **not** established here.
Every item is either carried as a named hypothesis or absent; none of it is
proved in this module.

1. **Definition 12.14 is not in this module's import closure.**  `optionOne`
   is an arbitrary run of cuttings of `M` and the `tally` of Proof part 2 an
   arbitrary complete cutting of `M`; nothing in the Lean distinguishes
   "Option 1" from "Option 2".  The printed bounds that Proposition 12.15
   proves about them -- `optionOne_four`, `upTally_four`, `four_le` -- are
   carried as hypotheses, as are the printed `#{33B} = #{44} = 0`.
2. **UP is not used.**  Definition 12.1 is formalized in
   `Boltzmann.Molecule.Cutting.Up` as the legal-step relation `UpStep` with a
   termination proof, and that file is in this module's import closure, but no
   bridge from an execution of UP to a `proposition1217Tally` is built here.
   `upTally` is therefore an arbitrary complete cutting of what `optionOne`
   leaves behind, and the printed facts that depend on UP are carried or
   absent: `upTally_four` is a hypothesis, and the printed argument that the
   atom `m` cannot be cut as a `{2}` molecule ("it cannot be cut as `{2}`
   molecule in Definition 12.1 (1) ... and cannot be cut as `{2}` molecule in
   12.1 (3)") is not modelled.  Only its *conclusion* is available, as
   `q1217_not_pieceIsTwo_of_pieceIsThree` applied to the `{3}` alternative of
   `q1217InitialLinkOutcome`.
3. **"Note that `MU` is a forest by the proof of Proposition 12.15 (1)"** is
   not recorded anywhere: `q1217InitialLinkData` has no forest field, and the
   printed `{2}`-exclusion that uses it is absent (item 2).
4. **The printed `#good >= rho'''/8` of Proof part 1 is not reached
   exactly.**  The printed proof quotes `rho'''/4` for the particle lines of
   Proposition 12.15(1) *before* discarding the at most `(C5*)^(-1) · rho'''`
   lines whose atom `m` lands in a `{4}` molecule, and then reports
   `rho'''/8 = (rho'''/4)/2` as if nothing had been discarded; no positive
   number of exceptions can be absorbed into that.  What is proved here is the
   printed bound minus exactly the printed loss,
   `#good >= rho'''/8 - (C5*)^(-1) · rho'''`
   (`q1217_initialLink_goodCount`), with no condition on the constants beyond
   the ones the printed argument itself carries.  Consequently
   `q1217_statement_initialLink` fixes `C11*` through
   `(v/2)·(1/8 - (C5*)^(-1)) - d·200(C5*)^(-1)` rather than the printed
   `(v/2)·(1/8) - d·200(C5*)^(-1)`.
5. **The exclusion of Proof part 2 is stated at the printed atoms, but the
   number of weak degeneracies it destroys is not printed.**  The printed
   sentence bounds the exceptional *atoms* of `V` that belong to `{4}`
   molecules, and that bound is derived here from `#{4}` of the same cutting.
   How many weakly degenerate atoms and pairs one exceptional atom destroys is
   not printed; the field `excStep_fibre` assumes it is at most two.  The
   resulting constant condition is `8(C3*)^(-1) · rho''' <= (C2*)^(-1)·rho'''`
   rather than the `4(C3*)^(-1) · rho''' <= (C2*)^(-1) · rho'''` that a
   fibre of one would give.  The printed conclusions
   `#good >= (4C2*)^(-1) · rho'''` and `#{4} <= 2(C3*)^(-1) · rho'''` are
   unaffected.
6. **"By splitting into `|log e|^(C* B)` sub-cases ... we may fix one choice
   of these atoms and pairs"** is not modelled.  Proposition 9.7 bounds the
   number of sub-cases, so this is a live obligation, not bookkeeping.
7. **The objects of Proof part 2 are never located in `MD`.**  `V` and `G` are
   free parameters of the upstream statement, not the `definition1214LayerV`
   and `definition1214G` of `Boltzmann.Molecule.Cutting.UDMolecule` (which is
   not in this import closure), so the printed framing "gain from the weak
   degeneracy conditions at the `{3}` and `{4}` molecules in `MD`" is not
   expressed, and `G` names no count of anything.  In particular the printed
   `#comp(MD) >= G` of page 151 is quoted above but connected to nothing.
8. **"then each atom in `V` belongs to a `{3}` molecule"** is not proved.
   What is available is the shape of the piece that the *retained* witnesses
   describe: `q1217_weakDegeneracy_pieceIsThree_of_pair` and
   `q1217_weakDegeneracy_pieceShape_of_atom`.
9. **Three of the witnesses strengthen the printed hypotheses.**  The two
   weak degeneracy witnesses require the two degeneracy edges to be
   `PieceEndAt` of the piece that the cutting cuts off, which the printed
   proof leaves implicit.  `q1217InitialLinkWitness` likewise asks for more
   than the printed "`e` is initial linked to some `e'`": the piece must have
   degree three at `m`, it must have a fixed end, the bottom end `e` must be
   the edge of a free end of it, and the non-seriality provisos of Definition
   9.4(3a) must hold at an O-atom.  Every one of these is needed by Definition
   9.4(3a), so the strengthening is conservative, but it is a strengthening of
   the printed hypothesis.
10. **Neither `q1217InitialLinkData` nor `q1217WeakDegeneracyData` is shown
    inhabited.**  No molecule is built here for which either bundle holds with
    `rho''' > 0`, so the three statement theorems are not known to be
    non-vacuous.
11. **`cutAtom`, `step`, `excStep`, `pairFirst` and `pairSecond` are free
    choice functions.**  `bottomEnd` is no longer one of them: `bottomEnd_mem`
    makes it a bottom end of the molecule and `bottomEnd_line` makes it an end
    of the very line `p` it is chosen for, so distinct selected lines carry
    distinct bottom ends (`q1217_initialLink_bottomEnd_distinct`); which
    bottom end of `p` is chosen, when `p` has several, is still free.  Nothing
    forces `cutAtom p` to be the first atom cut in the maximal ov-segment
    containing that end -- only that it is an atom of the piece `step p` cuts
    off (`q1217_initialLink_cutAtom_mem`) -- and `excAtom w` is pinned to the
    weak degeneracy `w` and to `V` but not to the ov-adjacency that makes `w`
    a weak degeneracy.
12. **Proposition 12.18** is not proved here; its obligation remains an explicit local hypothesis: it enters only as the
    hypothesis `hobl` of `q1217_residual_complete_cutting` and
    `q1217_residual_reductionOne_conditions`.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

namespace RawIncidence

variable {M : RawIncidence}

/-! ## Counting inside a recorded cutting -/

/-- **A set of elements of a duplicate-free list is no larger than the number
of its elements that satisfy a predicate**, when all of them do.  This is the
elementary step behind every count below: the steps of a cutting are recorded
as a list, and `#good`, `#{4}`, `#{33B}` and `#{44}` are `List.countP` over
it. -/
theorem q1217_card_le_countP {α : Type*} [DecidableEq α] {l : List α}
    (hnd : l.Nodup) {p : α → Bool} {S : Finset α}
    (hmem : ∀ x ∈ S, x ∈ l) (hp : ∀ x ∈ S, p x = true) :
    S.card ≤ l.countP p := by
  have hsub : S ⊆ (l.filter p).toFinset := by
    intro x hx
    simp only [List.mem_toFinset, List.mem_filter]
    exact ⟨hmem x hx, hp x hx⟩
  calc S.card ≤ (l.filter p).toFinset.card := Finset.card_le_card hsub
    _ = (l.filter p).length := List.toFinset_card_of_nodup (hnd.filter p)
    _ = l.countP p := List.countP_eq_length_filter.symm

/-- **The counting argument that both parts of the proof of Proposition 12.17
perform.**  A family of objects is mapped into a duplicate-free list, each
object being sent to an element satisfying a predicate, and no element
receives more than `k` objects; then the number of objects is at most `k`
times the number of elements satisfying the predicate.

This is the printed "each bottom end may be involved in two initial links" of
Proof part 1 and the printed division by four of Proof part 2: a map whose
fibres are bounded, not an inequality between free variables. -/
theorem q1217_card_le_mul_countP {ι α : Type*} [DecidableEq α] {l : List α}
    (hnd : l.Nodup) {p : α → Bool} {E : Finset ι} {f : ι → α} {k : ℕ}
    (hmem : ∀ x ∈ E, f x ∈ l) (hp : ∀ x ∈ E, p (f x) = true)
    (hfib : ∀ a : α, (E.filter fun x => f x = a).card ≤ k) :
    E.card ≤ k * l.countP p := by
  have h1 : E.card ≤ k * (E.image f).card :=
    Finset.card_le_mul_card_image_of_maps_to
      (fun x hx => Finset.mem_image_of_mem f hx) k fun a _ => hfib a
  have h2 : (E.image f).card ≤ l.countP p := by
    refine q1217_card_le_countP hnd ?_ ?_
    · intro a ha
      obtain ⟨x, hx, hfx⟩ := Finset.mem_image.mp ha
      rw [← hfx]
      exact hmem x hx
    · intro a ha
      obtain ⟨x, hx, hfx⟩ := Finset.mem_image.mp ha
      rw [← hfx]
      exact hp x hx
  exact le_trans h1 (Nat.mul_le_mul (le_refl k) h2)

/-- **A set of good steps of a cutting is no larger than its `#good`.**  The
steps of a run are pairwise distinct by `proposition1217Run.steps_nodup`, so a
set of steps all of which cut off a good molecule injects into the steps that
the paper's `#good` counts. -/
theorem q1217_card_le_goodCount {R : M.proposition1217Run} {d : ℕ}
    {D : M.SplittingData d} {S : Finset (Finset M.Atom × Finset M.Atom)}
    (hmem : ∀ sa ∈ S, sa ∈ R.steps)
    (hgood : ∀ sa ∈ S, M.IsGoodPiece sa.1 sa.2 D) :
    S.card ≤ R.goodCount D := by
  refine q1217_card_le_countP R.steps_nodup hmem ?_
  intro sa hsa
  simp only [decide_eq_true_eq]
  exact hgood sa hsa

/-- **The bounded-fibre count against `#good`.**  A family of objects mapped
to steps of a cutting, each object being sent to a step that cuts off a good
molecule, with no step receiving more than `k` objects. -/
theorem q1217_card_le_mul_goodCount {ι : Type*} {R : M.proposition1217Run}
    {d : ℕ} {D : M.SplittingData d} {E : Finset ι}
    {f : ι → Finset M.Atom × Finset M.Atom} {k : ℕ}
    (hmem : ∀ x ∈ E, f x ∈ R.steps)
    (hgood : ∀ x ∈ E, M.IsGoodPiece (f x).1 (f x).2 D)
    (hfib : ∀ sa : Finset M.Atom × Finset M.Atom,
      (E.filter fun x => f x = sa).card ≤ k) :
    E.card ≤ k * R.goodCount D := by
  refine q1217_card_le_mul_countP R.steps_nodup hmem ?_ hfib
  intro x hx
  simp only [decide_eq_true_eq]
  exact hgood x hx

/-- **The bounded-fibre count against `#{4}`.**  This is how both parts of the
printed proof bound their exceptional sets: the exceptions are mapped to the
`{4}` molecules of the very cutting whose `#{4}` the paper has just bounded,
so the printed bound on the exceptions is a consequence of the printed bound
on `#{4}` rather than a second assumption. -/
theorem q1217_card_le_mul_fourCount {ι : Type*} {R : M.proposition1217Run}
    {E : Finset ι} {f : ι → Finset M.Atom × Finset M.Atom} {k : ℕ}
    (hmem : ∀ x ∈ E, f x ∈ R.steps)
    (hfour : ∀ x ∈ E, M.PieceIsFour (f x).1 (f x).2)
    (hfib : ∀ sa : Finset M.Atom × Finset M.Atom,
      (E.filter fun x => f x = sa).card ≤ k) :
    E.card ≤ k * R.fourCount := by
  refine q1217_card_le_mul_countP R.steps_nodup hmem ?_ hfib
  intro x hx
  simp only [decide_eq_true_eq]
  exact hfour x hx

/-- Discarding a set of exceptions costs at most its own size. -/
theorem q1217_card_le_sdiff_add {α : Type*} [DecidableEq α]
    (s exc : Finset α) :
    s.card ≤ (s \ exc).card + exc.card := by
  have hsplit : (s \ exc).card + (s ∩ exc).card = s.card :=
    Finset.card_sdiff_add_card_inter s exc
  have hinter : (s ∩ exc).card ≤ exc.card :=
    Finset.card_le_card Finset.inter_subset_right
  omega

/-- The fibres of a map over a subset are no larger than its fibres over the
whole set. -/
theorem q1217_fibre_card_le_of_subset {ι : Type*} [DecidableEq ι]
    {α : Type*} [DecidableEq α] {E F : Finset ι} (hsub : F ⊆ E) {f : ι → α}
    (a : α) :
    (F.filter fun x => f x = a).card ≤ (E.filter fun x => f x = a).card := by
  refine Finset.card_le_card ?_
  intro x hx
  rw [Finset.mem_filter] at hx ⊢
  exact ⟨hsub hx.1, hx.2⟩

/-! ## The two arithmetic halvings -/

/-- Halving: a quantity bounded by twice another is at most twice that other
after division by two.  This is the loss of Proof part 1. -/
theorem q1217_half_le_of_le_two_mul {x g : ℝ} (h : x ≤ 2 * g) : x / 2 ≤ g := by
  have h2 : x / 2 ≤ 2 * g / 2 := by gcongr
  calc x / 2 ≤ 2 * g / 2 := h2
    _ = g := by
        rw [mul_comm]
        exact mul_div_cancel_right₀ g (by norm_num)

/-- Halving twice: if a quantity `x` is at most `2 g + y` and `y` is at most
half of `x`, then `x / 4 <= g`.  This is the loss of both proof parts, where
`y` counts the printed exceptions. -/
theorem q1217_quarter_le_of_le_two_mul_add {x y g : ℝ} (hx : x ≤ 2 * g + y)
    (hy : 2 * y ≤ x) : x / 4 ≤ g := by
  have hyhalf : y ≤ x / 2 := by
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2), mul_comm]
    exact hy
  have h1 : x - y ≤ 2 * g := sub_le_iff_le_add.mpr hx
  have h2 : x / 2 ≤ x - y := by
    have h3 : x - x / 2 ≤ x - y := sub_le_sub_left hyhalf x
    rwa [sub_half] at h3
  have h4 : x / 2 ≤ 2 * g := le_trans h2 h1
  have h5 : x / 4 = x / 2 / 2 := by
    rw [div_div]
    norm_num
  rw [h5]
  exact q1217_half_le_of_le_two_mul h4

/-- **Halving with the loss kept visible**: `x <= 2 g + 2 y` gives
`x / 2 - y <= g`.  This is the halving of Proof part 1 with the printed
`{4}` exceptions subtracted from the printed bound instead of being absorbed
into a condition on the constants. -/
theorem q1217_half_sub_le_of_le_two_mul_add {x y g : ℝ}
    (h : x ≤ 2 * g + 2 * y) : x / 2 - y ≤ g := by
  have h1 : x - 2 * y ≤ 2 * g := sub_le_iff_le_add.mpr h
  have h2 : (x - 2 * y) / 2 ≤ g := q1217_half_le_of_le_two_mul h1
  have h3 : (x - 2 * y) / 2 = x / 2 - y := by
    have hy : (2 : ℝ) * y / 2 = y :=
      mul_div_cancel_left₀ y (by norm_num : (2 : ℝ) ≠ 0)
    rw [sub_div, hy]
  rwa [h3] at h2

/-! ## Two more arithmetic steps -/

/-- `100 c` plus `c` is at most `200 c`, for `c >= 0`: the step that turns the
printed `#{4} <= (C5*)^(-1) · rho'''` of the second cutting together with the
contribution of the first into the printed `#{4} <= 200(C5*)^(-1) · rho'''`. -/
theorem q1217_two_hundred_of_bounds {x y c : ℝ} (hc : 0 ≤ c)
    (hx : x ≤ 100 * c) (hy : y ≤ c) : x + y ≤ 200 * c := by
  have h1 : (1 : ℝ) * c ≤ 100 * c :=
    mul_le_mul_of_nonneg_right (by norm_num) hc
  rw [one_mul] at h1
  have h2 : x + y ≤ 100 * c + 100 * c := add_le_add hx (le_trans hy h1)
  have h3 : 100 * c + 100 * c = 200 * c := by
    rw [← add_mul]
    norm_num
  exact h2.trans_eq h3

/-- Two summands, each at most `c`, are together at most `2 c`: the step that
turns the printed `#{4} <= 100(C5*)^(-1) · rho''' + G` into the printed
`#{4} <= 2(C3*)^(-1) · rho'''`. -/
theorem q1217_two_mul_of_add_le {x a b c : ℝ} (hx : x ≤ a + b) (ha : a ≤ c)
    (hb : b ≤ c) : x ≤ 2 * c := by
  have h : a + b ≤ c + c := add_le_add ha hb
  exact le_trans hx (h.trans_eq (two_mul c).symm)

/-! ## Conditions of Reduction 1 along a composition of cuttings -/

/-- **`#{44} = 0` is inherited by a composition of cuttings.**  If no step of
the first run cuts off a `{44}` molecule and the cutting performed after it has
`#{44} = 0`, then the composed cutting has `#{44} = 0`. -/
theorem q1217_appendTally_fortyFourCount_eq_zero (R : M.proposition1217Run)
    (T : M.proposition1217Tally) (hmid : T.start = R.remaining)
    (hR : ∀ sa ∈ R.steps, ¬ M.PieceIsFortyFour sa.1 sa.2)
    (hT : T.fortyFourCount = 0) :
    (R.appendTally T hmid).fortyFourCount = 0 := by
  have hT' : ∀ sa ∈ T.steps, ¬ M.PieceIsFortyFour sa.1 sa.2 := by
    intro sa hsa
    have h := List.countP_eq_zero.mp hT sa hsa
    simpa using h
  show List.countP _ (R.steps ++ T.steps) = 0
  rw [List.countP_eq_zero]
  intro sa hsa
  simp only [decide_eq_true_eq]
  rcases List.mem_append.mp hsa with h | h
  · exact hR sa h
  · exact hT' sa h

/-- **`#{33B} = 0` is inherited by a composition of cuttings.** -/
theorem q1217_appendTally_thirtyThreeBCount_eq_zero (R : M.proposition1217Run)
    (T : M.proposition1217Tally) (hmid : T.start = R.remaining)
    (hR : ∀ sa ∈ R.steps, ¬ M.PieceIsThirtyThreeB sa.1 sa.2)
    (hT : T.thirtyThreeBCount = 0) :
    (R.appendTally T hmid).thirtyThreeBCount = 0 := by
  have hT' : ∀ sa ∈ T.steps, ¬ M.PieceIsThirtyThreeB sa.1 sa.2 := by
    intro sa hsa
    have h := List.countP_eq_zero.mp hT sa hsa
    simpa using h
  show List.countP _ (R.steps ++ T.steps) = 0
  rw [List.countP_eq_zero]
  intro sa hsa
  simp only [decide_eq_true_eq]
  rcases List.mem_append.mp hsa with h | h
  · exact hR sa h
  · exact hT' sa h

/-- **"each `{33B}` molecule is good" is inherited by a composition of
cuttings.** -/
theorem q1217_appendTally_thirtyThreeB_good (R : M.proposition1217Run)
    (T : M.proposition1217Tally) (hmid : T.start = R.remaining) {d : ℕ}
    {D : M.SplittingData d}
    (hR : ∀ sa ∈ R.steps, M.PieceIsThirtyThreeB sa.1 sa.2 →
      M.IsGoodPiece sa.1 sa.2 D)
    (hT : ∀ sa ∈ T.steps, M.PieceIsThirtyThreeB sa.1 sa.2 →
      M.IsGoodPiece sa.1 sa.2 D) :
    ∀ sa ∈ (R.appendTally T hmid).steps, M.PieceIsThirtyThreeB sa.1 sa.2 →
      M.IsGoodPiece sa.1 sa.2 D := by
  intro sa hsa hB
  rcases List.mem_append.mp hsa with h | h
  · exact hR sa h hB
  · exact hT sa h hB

/-! ## The gain step of Proof part 1: an initial link makes `X` good -/

/-- A free end of a piece is in particular an end of that piece. -/
theorem q1217_pieceEndAt_of_free {S A : Finset M.Atom} {n : M.Atom}
    {p : M.Port} (h : M.PieceFreeEndAt S A n p) : M.PieceEndAt S A n p := by
  refine ⟨h.1, ?_⟩
  rw [h.2]
  exact fun hc => EdgeForm.noConfusion hc

/-- **The printed hypothesis of the gain step of Proof part 1**, printed page
150:

> "Moreover, if `e` is initial linked to some `e'`, which belongs to an
> elementary molecule that is either `X` or in `MU` and cut before `X` or cut
> in Option 1 of Definition 12.14, then this `X` must be good molecule due to
> Definition 9.4."

`A` is the `{3}` molecule `X = {n}` of the printed alternative, `e` is the
bottom end of the particle line, which is a free end of `X` at `n`, and the
two alternatives are the two printed readings of "belongs to an elementary
molecule that is either `X` or ... cut before `X`": the partner `e'` is
another end of `X` itself, or it is a free end or bond of an already cut
molecule `Y <cut X`. -/
def q1217InitialLinkWitness (M : RawIncidence) {d : ℕ} (D : M.SplittingData d)
    (S A : Finset M.Atom) (n : M.Atom) (e : M.Edge) : Prop :=
  A = {n} ∧ M.pieceDegree S A n = 3 ∧
    ∃ p₁ p : M.Port, M.PieceFixedEndAt S A n p₁ ∧
      M.PieceFreeEndAt S A n p ∧ M.portEdge p = e ∧
      ((∃ pJ : M.Port, M.PieceEndAt S A n pJ ∧
          M.portEdge p ≠ M.portEdge pJ ∧
          (M.atomKind n = .O → ¬ M.SerialPortsAt p pJ) ∧
          D.initialLink e (M.portEdge pJ)) ∨
        ∃ n' : M.Atom, ∃ p' : M.Port, M.PriorFreeEndOrBond D A n' p' ∧
          (M.atomKind n = .O →
            ¬ M.SerialPortsAt p p₁ ∧ ¬ M.SerialPortsAt p' p₁) ∧
          D.initialLink e (M.portEdge p'))

/-- **The gain step of Proof part 1**, printed page 150:

> "if `e` is initial linked to some `e'`, which belongs to an elementary
> molecule that is either `X` or in `MU` and cut before `X` or cut in Option 1
> of Definition 12.14, then this `X` must be good molecule due to Definition
> 9.4."

The partner inside `X` is the fifth alternative of Definition 9.4(3a),
"`(ei, ej) in L`", and the partner in an earlier molecule is its sixth
alternative, "`(e, e') in L`". -/
theorem q1217_goodThree_of_initialLink {d : ℕ} {D : M.SplittingData d}
    {S A : Finset M.Atom} {n : M.Atom} {e : M.Edge}
    (h : M.q1217InitialLinkWitness D S A n e) : M.GoodThree S A D := by
  obtain ⟨hA, hdeg, p₁, p, hfix, hfree, hpe, hlink⟩ := h
  refine ⟨n, hA, hdeg, p₁, hfix, ?_⟩
  rcases hlink with ⟨pJ, hJ, hne, hser, hL⟩ | ⟨n', p', hprior, hser, hL⟩
  · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨p, pJ, q1217_pieceEndAt_of_free hfree, hJ, hne, hser, ?_⟩))))
    rw [hpe]
    exact hL
  · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      ⟨p, hfree, n', p', hprior, hser, ?_⟩))))
    rw [hpe]
    exact hL

/-- The gain step of Proof part 1, recorded as goodness of the piece. -/
theorem q1217_isGoodPiece_of_initialLink {d : ℕ} {D : M.SplittingData d}
    {S A : Finset M.Atom} {n : M.Atom} {e : M.Edge}
    (h : M.q1217InitialLinkWitness D S A n e) : M.IsGoodPiece S A D :=
  Or.inl (q1217_goodThree_of_initialLink h)

/-- **The two printed alternatives for the molecule containing `m`**, printed
page 150:

> "each such atom `m` defined above must belong to either a `{33A}` molecule
> (which can be treated as good, see Reduction 1) or a `{3}` molecule
> `X = {m}`.  Moreover, if `e` is initial linked to some `e'` ... then this
> `X` must be good molecule due to Definition 9.4."

The printed clause is "*this atom `m`* belongs to a `{33A}` molecule", so the
first disjunct records both halves of it: the piece is a `{33A}` molecule of
Definition 8.11, *and* the atom `n` named at the line is one of its atoms.
Goodness of that molecule is not recorded here; it is derived from the printed
Reduction 1 convention, carried once for the whole cutting.  The second
disjunct is the printed hypothesis of the gain step, where `A = {n}` already
pins the atom to the piece. -/
def q1217InitialLinkOutcome (M : RawIncidence) {d : ℕ} (D : M.SplittingData d)
    (S A : Finset M.Atom) (n : M.Atom) (e : M.Edge) : Prop :=
  (M.PieceIsThirtyThreeA S A ∧ n ∈ A) ∨
    M.q1217InitialLinkWitness D S A n e

/-- **Both printed alternatives produce a good molecule**, the `{33A}` one
through the Reduction 1 convention "all `{33A}` molecules are good", supplied
as the hypothesis `h33A`, and the `{3}` one through Definition 9.4(3a). -/
theorem q1217_isGoodPiece_of_outcome {d : ℕ} {D : M.SplittingData d}
    {S A : Finset M.Atom} {n : M.Atom} {e : M.Edge}
    (h33A : M.PieceIsThirtyThreeA S A → M.IsGoodPiece S A D)
    (h : M.q1217InitialLinkOutcome D S A n e) : M.IsGoodPiece S A D := by
  rcases h with h | h
  · exact h33A h.1
  · exact q1217_isGoodPiece_of_initialLink h

/-- **"each such atom `m` defined above must belong to"**, printed page 150:
the atom named at the particle line really is an atom of the piece that the
cutting cuts off, under either printed alternative. -/
theorem q1217_mem_of_outcome {d : ℕ} {D : M.SplittingData d}
    {S A : Finset M.Atom} {n : M.Atom} {e : M.Edge}
    (h : M.q1217InitialLinkOutcome D S A n e) : n ∈ A := by
  rcases h with h | h
  · exact h.2
  · rw [h.1]
    exact Finset.mem_singleton_self n

/-- The `{3}` alternative of `q1217InitialLinkOutcome` really cuts off a `{3}`
molecule in the sense of Definition 8.11(2). -/
theorem q1217_pieceIsThree_of_initialLink {d : ℕ} {D : M.SplittingData d}
    {S A : Finset M.Atom} {n : M.Atom} {e : M.Edge}
    (h : M.q1217InitialLinkWitness D S A n e) : M.PieceIsThree S A :=
  ⟨n, h.1, h.2.1⟩

/-- **"Moreover it cannot belong to a `{2}` molecule"**, printed page 150, as
a consequence of the shape the printed proof ends up with: a `{3}` molecule of
Definition 8.11(2) is not a `{2}` molecule of Definition 8.11(1).  The printed
*argument* for this, through Definition 12.1(1) and 12.1(3) and the forest
property of `MU`, is not modelled here; see the gap list in the module
header. -/
theorem q1217_not_pieceIsTwo_of_pieceIsThree {S A : Finset M.Atom}
    (h : M.PieceIsThree S A) : ¬ M.PieceIsTwo S A := by
  obtain ⟨n, hA, hdeg⟩ := h
  rintro ⟨m, hA', hm⟩
  have hnm : n = m := Finset.singleton_inj.mp (hA.symm.trans hA')
  have h2 : M.pieceDegree S A n = 2 := by
    rw [hnm]
    exact hm.1
  omega

/-- A `{3}` molecule of Definition 8.11(2) is not a `{4}` molecule of
Definition 8.11(3): the retained particle lines of Proof part 1 are exactly
those the printed proof did not lose to the `{4}` exceptions. -/
theorem q1217_not_pieceIsFour_of_pieceIsThree {S A : Finset M.Atom}
    (h : M.PieceIsThree S A) : ¬ M.PieceIsFour S A := by
  obtain ⟨n, hA, hdeg⟩ := h
  rintro ⟨m, hA', hm⟩
  have hnm : n = m := Finset.singleton_inj.mp (hA.symm.trans hA')
  have h4 : M.pieceDegree S A n = 4 := by
    rw [hnm]
    exact hm
  omega

/-! ## The gain steps of Proof part 2, on a piece named by the cutting -/

/-- **The printed hypothesis of the first gain step of Proof part 2**, printed
page 150:

> "if `n` is a weakly degenerate atom then `{n}` is a good molecule by
> Definition 9.4"

read at the piece that the cutting actually cuts off.  The printed proof first
excludes the atoms of `V` that belong to `{4}` molecules and then works with
`{3}` molecules only; both cases are recorded here, because Definition 9.4(3e)
covers the velocity condition of a `{4}` molecule as well, by (9.50).  That
the two degeneracy edges are ends of the cut piece is an unprinted
strengthening; see the gap list in the module header. -/
def q1217WeakAtomWitness (M : RawIncidence) {d : ℕ} (D : M.SplittingData d)
    (S A : Finset M.Atom) (n : M.Atom) : Prop :=
  A = {n} ∧ ∃ pI pJ : M.Port, M.PieceEndAt S A n pI ∧
    M.PieceEndAt S A n pJ ∧
    M.definition1216WeaklyDegenerateAtomVia D n (M.portEdge pI)
      (M.portEdge pJ) ∧
    ((M.pieceDegree S A n = 3 ∧ ∃ p₁ : M.Port, M.PieceFixedEndAt S A n p₁) ∨
      M.pieceDegree S A n = 4)

/-- **The first gain step of Proof part 2**, printed page 150:

> "if `n` is a weakly degenerate atom then `{n}` is a good molecule by
> Definition 9.4".

Both alternatives of `q1217WeakAtomWitness` are proved in
`Boltzmann.Molecule.Cutting.Prop1217`: the `{3}` case is
`definition1216_goodThree_of_weaklyDegenerateAtom` and the `{4}` case is
`definition1216_goodFour_of_weaklyDegenerateAtom`. -/
theorem q1217_isGoodPiece_of_weakAtom {d : ℕ} {D : M.SplittingData d}
    {S A : Finset M.Atom} {n : M.Atom}
    (h : M.q1217WeakAtomWitness D S A n) : M.IsGoodPiece S A D := by
  obtain ⟨hA, pI, pJ, hI, hJ, hvia, hcase⟩ := h
  subst hA
  rcases hcase with ⟨hdeg, p₁, hfix⟩ | hdeg
  · exact definition1216_isGoodPiece_of_weaklyDegenerateAtom hvia hdeg hfix
      hI hJ rfl rfl
  · exact Or.inr (Or.inr (Or.inr (Or.inr
      (definition1216_goodFour_of_weaklyDegenerateAtom hvia hdeg hI hJ rfl
        rfl))))

/-- The piece that a retained weakly degenerate atom produces is a `{3}` or a
`{4}` molecule.  The printed proof says `{3}` after its exclusion; the `{4}`
alternative is kept here because Definition 9.4(3e) makes it good as well. -/
theorem q1217_pieceShape_of_weakAtom {d : ℕ} {D : M.SplittingData d}
    {S A : Finset M.Atom} {n : M.Atom}
    (h : M.q1217WeakAtomWitness D S A n) :
    M.PieceIsThree S A ∨ M.PieceIsFour S A := by
  obtain ⟨hA, _, _, _, _, _, hcase⟩ := h
  rcases hcase with ⟨hdeg, -⟩ | hdeg
  · exact Or.inl ⟨n, hA, hdeg⟩
  · exact Or.inr ⟨n, hA, hdeg⟩

/-- **The printed hypothesis of the second gain step of Proof part 2**,
printed page 150:

> "if `{n, n'}` is a weakly degenerate pair, and `n` is cut before `n'`, then
> `{n'}` is also a good molecule by Definition 9.4"

read at the piece that the cutting actually cuts off.  "`n` is cut before
`n'`" is `PriorAtom`, the relation `<cut` of Definition 8.16. -/
def q1217WeakPairWitness (M : RawIncidence) {d : ℕ} (D : M.SplittingData d)
    (S A : Finset M.Atom) (n n' : M.Atom) : Prop :=
  M.definition1216WeaklyDegeneratePair D n n' ∧ M.PriorAtom D A n ∧
    A = {n'} ∧ M.pieceDegree S A n' = 3 ∧
    ∃ p₁ : M.Port, M.PieceFixedEndAt S A n' p₁

/-- **The second gain step of Proof part 2**, printed page 150:

> "if `{n, n'}` is a weakly degenerate pair, and `n` is cut before `n'`, then
> `{n'}` is also a good molecule by Definition 9.4".

This is `definition1216_isGoodPiece_of_weaklyDegeneratePair` of
`Boltzmann.Molecule.Cutting.Prop1217`. -/
theorem q1217_isGoodPiece_of_weakPair {d : ℕ} {D : M.SplittingData d}
    {S A : Finset M.Atom} {n n' : M.Atom}
    (h : M.q1217WeakPairWitness D S A n n') : M.IsGoodPiece S A D := by
  obtain ⟨hwd, hprior, hA, hdeg, p₁, hfix⟩ := h
  subst hA
  exact definition1216_isGoodPiece_of_weaklyDegeneratePair hwd hprior hdeg hfix

/-- The piece that a retained weakly degenerate pair produces is the `{3}`
molecule `{n'}` of the printed sentence. -/
theorem q1217_pieceIsThree_of_weakPair {d : ℕ} {D : M.SplittingData d}
    {S A : Finset M.Atom} {n n' : M.Atom}
    (h : M.q1217WeakPairWitness D S A n n') : M.PieceIsThree S A :=
  ⟨n', h.2.2.1, h.2.2.2.1⟩

/-! ## Proof part 1: the initial link case -/

/-- **The printed inputs of Proof part 1 of Proposition 12.17**, printed page
150.

The cutting is a run of cuttings of the whole molecule `M` followed by a
complete cutting of what it leaves behind.  The paper's first stage is Option
1 of Definition 12.14 and its second stage is the algorithm UP of Definition
12.1; neither is expressed here -- Definition 12.14 is not in this module's
import closure, and no bridge from an execution of UP to a
`proposition1217Tally` exists.  `optionOne` and `upTally` are therefore an
arbitrary run and an arbitrary complete cutting of its residue, and the
printed facts about them are carried as the fields `optionOne_four`,
`upTally_four`, `optionOne_noFortyFour`, `upTally_fortyFour`,
`optionOne_noThirtyThreeB` and `upTally_thirtyThreeB`.

The counting inputs are the printed ones.  `lines` is the full set of particle
lines of Proposition 12.15(1), carrying its printed bound `rho'''/4` *before*
any pruning; `exceptional` is the printed "This `m` may belong to a `{4}`
molecule" set, whose members are required to land on `{4}` steps of `upTally`,
so that the printed bound `(C5*)^(-1) · rho'''` on their number is derived
from `upTally_four` rather than assumed; and `outcome` gives, for every
remaining line, the printed dichotomy "`{33A}` molecule (which can be treated
as good) or `{3}` molecule `X = {m}` with an initial link".

Goodness of the `{3}` alternative is *derived*, not assumed:
`q1217_isGoodPiece_of_outcome` gets it from `outcome` through Definition
9.4(3a).  Goodness of the `{33A}` alternative is not derived; the single
field `thirtyThreeA_good` assumes it, and that field is the
printed Reduction 1 convention "under the assumption that all `{33A}`
molecules are good, which we will assume throughout the rest of the proof"
(printed page 135), which printed page 151 repeats for this very proof.  Every
retained particle line may invoke it, so a reader checking for circularity
should read `thirtyThreeA_good` as the one goodness input of Proof part 1.
Apart from that convention no field here asserts that a molecule is good, and
no field asserts a bound on `#good`, a bound on `#{4}` of the composed
cutting, or (12.11).

`lines` is tied to the molecule and not merely counted: `bottomEnd_mem` and
`bottomEnd_line` make the bottom end of a selected line a bottom end lying on
that line, so `q1217_initialLink_bottomEnd_distinct` gives distinct lines
distinct bottom ends.  `fibre` is the printed parenthesis "each bottom end may
be involved in two initial links": at most two of the selected particle lines
produce the same molecule. -/
structure q1217InitialLinkData (M : RawIncidence) {d : ℕ}
    (D : M.SplittingData d) (cFive rho3 : ℝ) where
  /-- The first stage of the printed cutting, "Option 1 in Definition 12.14",
  recorded as an arbitrary run of cuttings of `M`. -/
  optionOne : M.proposition1217Run
  /-- The first stage cuts the molecule `M` of Proposition 9.7. -/
  optionOne_start : optionOne.start = M.atomFinset
  /-- "We simply cut it into elementary molecules using UP": an arbitrary
  complete cutting of the molecule `MU` that the first stage leaves behind.
  Nothing here records that it is an execution of UP. -/
  upTally : M.proposition1217Tally
  /-- The second stage cuts exactly what the first stage leaves behind. -/
  upTally_start : upTally.start = optionOne.remaining
  /-- Proposition 12.15(1): the contribution of the first stage to `#{4}` is
  at most `100(C5*)^(-1) · rho'''`. -/
  optionOne_four : (optionOne.fourCount : ℝ) ≤ 100 * cFive⁻¹ * rho3
  /-- "`#{4} <= (C5*)^(-1) · rho'''` by Proposition 12.15 (the number of full
  components of `MU` equals that of `M~_zU` after Option 1 in Definition
  12.14, which is at most `(C5*)^(-1) · rho'''` by Proposition 12.13)." -/
  upTally_four : (upTally.fourCount : ℝ) ≤ cFive⁻¹ * rho3
  /-- "Clearly `#{44} = 0`", for the first stage. -/
  optionOne_noFortyFour :
    ∀ sa ∈ optionOne.steps, ¬ M.PieceIsFortyFour sa.1 sa.2
  /-- "Clearly `#{44} = 0`", for the second stage. -/
  upTally_fortyFour : upTally.fortyFourCount = 0
  /-- "Clearly `#{33B} = 0`", for the first stage. -/
  optionOne_noThirtyThreeB :
    ∀ sa ∈ optionOne.steps, ¬ M.PieceIsThirtyThreeB sa.1 sa.2
  /-- "Clearly `#{33B} = 0`", for the second stage. -/
  upTally_thirtyThreeB : upTally.thirtyThreeBCount = 0
  /-- "a `{33A}` molecule (which can be treated as good, see Reduction 1)":
  the Reduction 1 convention, carried once for the second stage. -/
  thirtyThreeA_good : ∀ sa ∈ upTally.steps,
    M.PieceIsThirtyThreeA sa.1 sa.2 → M.IsGoodPiece sa.1 sa.2 D
  /-- "the `>= rho'''/4` particle lines `p` in Proposition 12.15 (1)", before
  any pruning. -/
  lines : Finset M.Line
  /-- "from the `>= rho'''/4` particle lines `p` in Proposition 12.15 (1)". -/
  lines_card : rho3 / 4 ≤ (lines.card : ℝ)
  /-- "the corresponding bottom end `e`" of a particle line. -/
  bottomEnd : M.Line → M.Edge
  /-- The chosen edge is a bottom end of the molecule. -/
  bottomEnd_mem : ∀ p ∈ lines, bottomEnd p ∈ M.bottomEndEdges
  /-- The chosen edge lies on the very line it is chosen for.  When `p`
  carries several bottom ends, which one of them is chosen is still free. -/
  bottomEnd_line : ∀ p ∈ lines, M.lineOfEdge (bottomEnd p) = p
  /-- A choice of "the first atom `m` that is cut in this ov-segment".
  Nothing here forces it to be the printed atom. -/
  cutAtom : M.Line → M.Atom
  /-- A choice of the step of the second stage that cuts off the molecule
  containing `m`. -/
  step : M.Line → Finset M.Atom × Finset M.Atom
  /-- That step is a step of the second stage. -/
  step_mem : ∀ p ∈ lines, step p ∈ upTally.steps
  /-- "This `m` may belong to a `{4}` molecule but in at most
  `(C5*)^(-1) · rho'''` cases": the lines the printed proof loses. -/
  exceptional : Finset M.Line
  /-- The lost lines are among the selected ones. -/
  exceptional_subset : exceptional ⊆ lines
  /-- A lost line is lost because its molecule is a `{4}` molecule; this is
  what makes the printed count of the exceptions a consequence of the printed
  count of `#{4}`. -/
  exceptional_four : ∀ p ∈ exceptional, M.PieceIsFour (step p).1 (step p).2
  /-- "with at most `(C5*)^(-1) · rho'''` exceptions, each such atom `m`
  defined above must belong to either a `{33A}` molecule ... or a `{3}`
  molecule `X = {m}`.  Moreover, if `e` is initial linked to some `e'` ...". -/
  outcome : ∀ p ∈ lines \ exceptional,
    M.q1217InitialLinkOutcome D (step p).1 (step p).2 (cutAtom p) (bottomEnd p)
  /-- "each bottom end may be involved in two initial links": at most two
  selected particle lines produce the same molecule. -/
  fibre : ∀ sa : Finset M.Atom × Finset M.Atom,
    (lines.filter fun p => step p = sa).card ≤ 2

/-- The complete cutting of the whole molecule `M` that Proof part 1
produces: the first stage followed by the cutting of what it leaves
behind. -/
def q1217InitialLinkData.tally {d : ℕ} {D : M.SplittingData d}
    {cFive rho3 : ℝ} (data : M.q1217InitialLinkData D cFive rho3) :
    M.proposition1217Tally :=
  data.optionOne.appendTally data.upTally data.upTally_start

/-- The cutting of Proof part 1 cuts the whole molecule `M`. -/
theorem q1217_initialLink_tally_start {d : ℕ} {D : M.SplittingData d}
    {cFive rho3 : ℝ} (data : M.q1217InitialLinkData D cFive rho3) :
    data.tally.start = M.atomFinset := data.optionOne_start

/-- `#good` of the cutting of Proof part 1 splits into the two stages. -/
theorem q1217_initialLink_tally_goodCount {d : ℕ} {D : M.SplittingData d}
    {cFive rho3 : ℝ} (data : M.q1217InitialLinkData D cFive rho3) :
    data.tally.goodCount D =
      data.optionOne.goodCount D + data.upTally.goodCount D :=
  proposition1217_appendTally_goodCount data.optionOne data.upTally
    data.upTally_start D

/-- `#{4}` of the cutting of Proof part 1 splits into the two stages. -/
theorem q1217_initialLink_tally_fourCount {d : ℕ} {D : M.SplittingData d}
    {cFive rho3 : ℝ} (data : M.q1217InitialLinkData D cFive rho3) :
    data.tally.fourCount =
      data.optionOne.fourCount + data.upTally.fourCount :=
  proposition1217_appendTally_fourCount data.optionOne data.upTally
    data.upTally_start

/-- **"Clearly `#{44} = 0`"** for the cutting of Proof part 1. -/
theorem q1217_initialLink_fortyFourCount {d : ℕ} {D : M.SplittingData d}
    {cFive rho3 : ℝ} (data : M.q1217InitialLinkData D cFive rho3) :
    data.tally.fortyFourCount = 0 :=
  q1217_appendTally_fortyFourCount_eq_zero data.optionOne data.upTally
    data.upTally_start data.optionOne_noFortyFour data.upTally_fortyFour

/-- **"Clearly `#{33B} = 0`"** for the cutting of Proof part 1. -/
theorem q1217_initialLink_thirtyThreeBCount {d : ℕ} {D : M.SplittingData d}
    {cFive rho3 : ℝ} (data : M.q1217InitialLinkData D cFive rho3) :
    data.tally.thirtyThreeBCount = 0 :=
  q1217_appendTally_thirtyThreeBCount_eq_zero data.optionOne data.upTally
    data.upTally_start data.optionOne_noThirtyThreeB data.upTally_thirtyThreeB

/-- **The selected particle lines carry genuine bottom ends, one each**,
printed page 150:

> "Next, for each `p` as in Proposition 12.15 (1) and the corresponding bottom
> end `e`, consider the maximal ov-segment containing `e` in `MU`, and the
> first atom `m` that is cut in this ov-segment."

The bottom end chosen at a selected line is a bottom end of the molecule and
lies on that line, so the map from selected lines to bottom ends is injective
and the printed parenthesis "each bottom end may be involved in two initial
links" is about bottom ends of the selected lines. -/
theorem q1217_initialLink_bottomEnd_distinct {d : ℕ} {D : M.SplittingData d}
    {cFive rho3 : ℝ} (data : M.q1217InitialLinkData D cFive rho3) :
    (∀ p ∈ data.lines, data.bottomEnd p ∈ M.bottomEndEdges) ∧
      ∀ p ∈ data.lines, ∀ q ∈ data.lines,
        data.bottomEnd p = data.bottomEnd q → p = q := by
  refine ⟨data.bottomEnd_mem, ?_⟩
  intro p hp q hq h
  rw [← data.bottomEnd_line p hp, ← data.bottomEnd_line q hq, h]

/-- **"each such atom `m` defined above must belong to"**, printed page 150,
for the data of Proof part 1.  The atom named at a retained particle line is
an atom of the piece that the second stage cuts off there, under both printed
alternatives. -/
theorem q1217_initialLink_cutAtom_mem {d : ℕ} {D : M.SplittingData d}
    {cFive rho3 : ℝ} (data : M.q1217InitialLinkData D cFive rho3) :
    ∀ p ∈ data.lines \ data.exceptional,
      data.cutAtom p ∈ (data.step p).2 :=
  fun p hp => q1217_mem_of_outcome (data.outcome p hp)

/-- Each retained particle line produces a good molecule: the `{33A}`
alternative through the Reduction 1 convention, the `{3}` alternative through
Definition 9.4(3a). -/
theorem q1217_initialLink_retained_good {d : ℕ} {D : M.SplittingData d}
    {cFive rho3 : ℝ} (data : M.q1217InitialLinkData D cFive rho3) :
    ∀ p ∈ data.lines \ data.exceptional,
      M.IsGoodPiece (data.step p).1 (data.step p).2 D := by
  intro p hp
  refine q1217_isGoodPiece_of_outcome ?_ (data.outcome p hp)
  exact data.thirtyThreeA_good (data.step p)
    (data.step_mem p (Finset.mem_sdiff.mp hp).1)

/-- The retained particle lines are at most twice `#good` of the second
stage. -/
theorem q1217_initialLink_retained_card {d : ℕ} {D : M.SplittingData d}
    {cFive rho3 : ℝ} (data : M.q1217InitialLinkData D cFive rho3) :
    (data.lines \ data.exceptional).card ≤ 2 * data.upTally.goodCount D := by
  refine q1217_card_le_mul_goodCount ?_
    (q1217_initialLink_retained_good data) ?_
  · intro p hp
    exact data.step_mem p (Finset.mem_sdiff.mp hp).1
  · intro sa
    exact le_trans
      (q1217_fibre_card_le_of_subset Finset.sdiff_subset sa) (data.fibre sa)

/-- **"This `m` may belong to a `{4}` molecule but in at most
`(C5*)^(-1) · rho'''` cases"**, printed page 150, derived rather than
assumed: the lost lines land on `{4}` steps of the second stage with fibres of
size at most two, so their number is at most twice its `#{4}`. -/
theorem q1217_initialLink_exceptional_card {d : ℕ} {D : M.SplittingData d}
    {cFive rho3 : ℝ} (data : M.q1217InitialLinkData D cFive rho3) :
    data.exceptional.card ≤ 2 * data.upTally.fourCount := by
  refine q1217_card_le_mul_fourCount ?_ data.exceptional_four ?_
  · intro p hp
    exact data.step_mem p (data.exceptional_subset hp)
  · intro sa
    exact le_trans
      (q1217_fibre_card_le_of_subset data.exceptional_subset sa)
      (data.fibre sa)

/-- **The count of Proof part 1 before the constants are used**, printed page
150:

> "In summary, from the `>= rho'''/4` particle lines `p` in Proposition 12.15
> (1), we obtain at least `rho'''/8` good molecules (each bottom end may be
> involved in two initial links)."

The printed `rho'''/4` bounds the particle lines *before* the printed `{4}`
exceptions are removed, so what the printed argument yields is this
inequality, with the exceptional term present. -/
theorem q1217_initialLink_goodCount_bound {d : ℕ} {D : M.SplittingData d}
    {cFive rho3 : ℝ} (data : M.q1217InitialLinkData D cFive rho3) :
    rho3 / 4 ≤ 2 * (data.tally.goodCount D : ℝ) + 2 * (cFive⁻¹ * rho3) := by
  have hsplit : data.lines.card ≤
      (data.lines \ data.exceptional).card + data.exceptional.card :=
    q1217_card_le_sdiff_add data.lines data.exceptional
  have hR1 : (data.lines.card : ℝ) ≤
      ((data.lines \ data.exceptional).card : ℝ) +
        (data.exceptional.card : ℝ) := by
    exact_mod_cast hsplit
  have hgood : ((data.lines \ data.exceptional).card : ℝ) ≤
      2 * (data.upTally.goodCount D : ℝ) := by
    exact_mod_cast q1217_initialLink_retained_card data
  have hfourN : (data.exceptional.card : ℝ) ≤
      2 * (data.upTally.fourCount : ℝ) := by
    exact_mod_cast q1217_initialLink_exceptional_card data
  have hfour : (data.exceptional.card : ℝ) ≤ 2 * (cFive⁻¹ * rho3) :=
    le_trans hfourN
      (mul_le_mul_of_nonneg_left data.upTally_four (by norm_num))
  have htgN : data.upTally.goodCount D ≤ data.tally.goodCount D := by
    rw [q1217_initialLink_tally_goodCount]
    exact Nat.le_add_left _ _
  have htg : (data.upTally.goodCount D : ℝ) ≤
      (data.tally.goodCount D : ℝ) := by
    exact_mod_cast htgN
  calc rho3 / 4 ≤ (data.lines.card : ℝ) := data.lines_card
    _ ≤ ((data.lines \ data.exceptional).card : ℝ) +
          (data.exceptional.card : ℝ) := hR1
    _ ≤ 2 * (data.upTally.goodCount D : ℝ) + 2 * (cFive⁻¹ * rho3) :=
        add_le_add hgood hfour
    _ ≤ 2 * (data.tally.goodCount D : ℝ) + 2 * (cFive⁻¹ * rho3) :=
        add_le_add
          (mul_le_mul_of_nonneg_left htg (by norm_num : (0 : ℝ) ≤ 2))
          (le_refl _)

/-- **The count of Proof part 1**, printed page 150, with the printed
exceptions subtracted.

The printed text reports `#good >= rho'''/8`, that is `(rho'''/4)/2`, as if
the at most `(C5*)^(-1) · rho'''` lines lost to `{4}` molecules had not been
removed from the `rho'''/4` lines of Proposition 12.15(1); no positive number
of exceptions can be absorbed into that.  What follows from the printed inputs
is the printed bound less exactly the printed loss,
`#good >= rho'''/8 - (C5*)^(-1) · rho'''`, and no condition on the constants
is needed for it. -/
theorem q1217_initialLink_goodCount {d : ℕ} {D : M.SplittingData d}
    {cFive rho3 : ℝ} (data : M.q1217InitialLinkData D cFive rho3) :
    rho3 / 8 - cFive⁻¹ * rho3 ≤ (data.tally.goodCount D : ℝ) := by
  have hx := q1217_initialLink_goodCount_bound data
  have hq := q1217_half_sub_le_of_le_two_mul_add hx
  have hrw : rho3 / 4 / 2 = rho3 / 8 := by
    rw [div_div]
    norm_num
  rwa [hrw] at hq

/-- **The `#{4}` bound of Proof part 1**, printed page 150:
`#{4} <= 200(C5*)^(-1) · rho'''`, from the contribution
`100(C5*)^(-1) · rho'''` of the first stage and the contribution
`(C5*)^(-1) · rho'''` of the second. -/
theorem q1217_initialLink_fourCount {d : ℕ} {D : M.SplittingData d}
    {cFive rho3 : ℝ} (data : M.q1217InitialLinkData D cFive rho3)
    (hcFive : 0 < cFive) (hrho3 : 0 ≤ rho3) :
    (data.tally.fourCount : ℝ) ≤ 200 * cFive⁻¹ * rho3 := by
  have hc : 0 ≤ cFive⁻¹ * rho3 := mul_nonneg (inv_nonneg.mpr hcFive.le) hrho3
  have hx := data.optionOne_four
  rw [mul_assoc] at hx
  have hsum : (data.tally.fourCount : ℝ) =
      (data.optionOne.fourCount : ℝ) + (data.upTally.fourCount : ℝ) := by
    rw [q1217_initialLink_tally_fourCount, Nat.cast_add]
  rw [hsum, mul_assoc]
  exact q1217_two_hundred_of_bounds hc hx data.upTally_four

/-- **Proposition 12.17, first sentence**, printed page 150:

> "Suppose `M` satisfies the assumptions in Reduction 1, and we apply the layer
> selection process in Definition 12.12.  Then, Proposition 9.7 is true if `zD`
> is absent."

The printed inputs of Proof part 1 are supplied as a function of the three
hypotheses of that sentence, so that nothing is demanded of the case in which
`zD` exists.  They are the cutting of Proof part 1, the particle lines of
Proposition 12.15(1) with their initial links and their `{4}` exceptions, the
printed `#{4}` bounds, the density bound `rho''' >= (C7*)^(-10L) · rho` of
Definition 12.12, and conditions on the constants that fix `C11*`, which the
paper leaves to the convention of Definition 1.6(2).

The coefficient here is `1/8 - (C5*)^(-1)`, not the printed `1/8`: the
printed `{4}` exceptions are subtracted rather than ignored.  See
`q1217_initialLink_goodCount` and the gap list in the module header. -/
theorem q1217_statement_initialLink {d : ℕ} {D : M.SplittingData d}
    {reductionOne layerSelection zetaDAbsent : Prop}
    {cFive cSevenPow cEleven rho rho3 : ℝ}
    (data : reductionOne → layerSelection → zetaDAbsent →
      M.q1217InitialLinkData D cFive rho3)
    (hcFive : 0 < cFive) (hrho3 : 0 ≤ rho3)
    (hrho : cSevenPow * rho ≤ rho3)
    (hnet : 0 ≤ upsilon d / 2 * (1 / 8 - cFive⁻¹) -
      (d : ℝ) * (200 * cFive⁻¹))
    (hconst : cEleven⁻¹ * rho ≤
      (upsilon d / 2 * (1 / 8 - cFive⁻¹) - (d : ℝ) * (200 * cFive⁻¹)) *
        (cSevenPow * rho)) :
    M.proposition1217StatementInitialLink D reductionOne layerSelection
      zetaDAbsent cEleven rho := by
  intro h1 h2 h3
  have dat := data h1 h2 h3
  refine ⟨dat.tally, q1217_initialLink_tally_start dat, ?_⟩
  refine proposition1217_gain_of_bounds ?_
    (q1217_initialLink_fourCount dat hcFive hrho3) hrho hnet hconst
  rw [sub_mul, one_div_mul_eq_div]
  exact q1217_initialLink_goodCount dat

/-- **Proof part 1 with the two remaining conditions of Reduction 1.**
Proposition 9.7 asks that `M` be cut into elementary molecules that are good,
normal or bad, which needs the printed "Clearly `#{33B} = #{44} = 0`" as well
as (12.11).  The upstream predicate
`proposition1217StatementInitialLink` omits those two; this theorem supplies
them for the same cutting. -/
theorem q1217_initialLink_reductionOne_conditions {d : ℕ}
    {D : M.SplittingData d} {cFive cSevenPow cEleven rho rho3 : ℝ}
    (data : M.q1217InitialLinkData D cFive rho3) (hcFive : 0 < cFive)
    (hrho3 : 0 ≤ rho3) (hrho : cSevenPow * rho ≤ rho3)
    (hnet : 0 ≤ upsilon d / 2 * (1 / 8 - cFive⁻¹) -
      (d : ℝ) * (200 * cFive⁻¹))
    (hconst : cEleven⁻¹ * rho ≤
      (upsilon d / 2 * (1 / 8 - cFive⁻¹) - (d : ℝ) * (200 * cFive⁻¹)) *
        (cSevenPow * rho)) :
    ∃ T : M.proposition1217Tally, T.start = M.atomFinset ∧
      (∀ sa ∈ T.steps, M.PieceIsElementary sa.1 sa.2) ∧
      T.fortyFourCount = 0 ∧ T.thirtyThreeBCount = 0 ∧
      proposition1217Equation1211 d (T.goodCount D) T.fourCount cEleven
        rho := by
  refine ⟨data.tally, q1217_initialLink_tally_start data,
    data.tally.elementary, q1217_initialLink_fortyFourCount data,
    q1217_initialLink_thirtyThreeBCount data, ?_⟩
  refine proposition1217_gain_of_bounds ?_
    (q1217_initialLink_fourCount data hcFive hrho3) hrho hnet hconst
  rw [sub_mul, one_div_mul_eq_div]
  exact q1217_initialLink_goodCount data

/-! ## Proof part 2: the weakly degenerate case -/

/-- The weakly degenerate atoms and the weakly degenerate atom pairs of
Definition 12.16 inside `V`, gathered into one set: these are the objects that
Proposition 12.17 counts when it asks for "at least `B := (C2*)^(-1) · rho'''`
weakly degenerate atoms and atom pairs in `V`". -/
noncomputable def q1217WeakDegeneracyObjects (M : RawIncidence) {d : ℕ}
    (D : M.SplittingData d) (V : Finset M.Atom) :
    Finset (M.Atom ⊕ Finset M.Atom) :=
  (M.definition1216WeaklyDegenerateAtoms D V).disjSum
    (M.definition1216WeaklyDegeneratePairs D V)

/-- **The atoms a weak degeneracy of Definition 12.16 is a degeneracy of**:
the atom itself for a weakly degenerate atom, the two atoms of the pair for a
weakly degenerate pair.  The printed exclusion of Proof part 2 removes the
weak degeneracies *at* an exceptional atom, so this is what an exceptional
atom has to be an element of. -/
def q1217WeakObjectAtoms (M : RawIncidence) (w : M.Atom ⊕ Finset M.Atom) :
    Finset M.Atom :=
  Sum.elim (fun n => {n}) id w

/-- The number of these objects is exactly the count of Definition 12.16 that
Proposition 12.17 compares with `B`. -/
theorem q1217_weakDegeneracyObjects_card {d : ℕ} {D : M.SplittingData d}
    {V : Finset M.Atom} :
    (M.q1217WeakDegeneracyObjects D V).card =
      M.definition1216WeakDegeneracyCount D V :=
  Finset.card_disjSum _ _

/-- **The printed inputs of Proof part 2 of Proposition 12.17**, printed page
150.

"Then we apply Option 2 of Definition 12.14 and cut `M` into elementary
molecules" is `tally` together with `tally_start`: one complete cutting of the
whole molecule `M`.  Definition 12.14 is not in this module's import closure,
so `tally` is an arbitrary complete cutting and nothing distinguishes Option 2
from Option 1.  "`#{4} <= 100(C5*)^(-1) · rho''' + G` by Proposition 12.15
(2)" is `four_le`, and "Clearly `#{33B} = #{44} = 0`" is `tally_fortyFour`
together with `tally_thirtyThreeB`; both are printed conclusions of
Proposition 12.15(2), carried here.

"if we exclude the (at most `2(C3*)^(-1) · rho'''`) exceptional atoms in `V`
that belong to `{4}` molecules" is `exceptional`, whose members are weak
degeneracies of `V` each of which comes with an atom `excAtom w` of `V` whose
piece in this very cutting is a `{4}` molecule.  That atom is one of the atoms
of `w` itself (`excAtom_of`), so the exclusion removes weak degeneracies *at*
exceptional atoms and not an unrelated set of the same size;
`q1217_weakDegeneracy_exceptional_reason` collects the three conditions.  The
printed bound on their number is *derived* from `four_le` by
`q1217_weakDegeneracy_exceptional_card`, not assumed.  How many weak
degeneracies one exceptional atom destroys is not printed; `excStep_fibre`
assumes at most two.

A weakly degenerate *atom* cut as a `{4}` molecule is in fact still good, by
Definition 9.4(3e), and `q1217WeakAtomWitness` allows that case; the exclusion
is needed for a weakly degenerate *pair* whose second atom is cut as a `{4}`
molecule, because a `{4}` molecule has no fixed end and (9.50) has no time
alternative.

The two printed gain steps are the two witness fields, from which goodness is
*derived* by `q1217_isGoodPiece_of_weakAtom` and
`q1217_isGoodPiece_of_weakPair`: no field of this structure asserts that any
molecule is good, nor any bound on `#good`, nor (12.11).  `fibre` is the
counting half of the printed division by four: at most two of the retained
weak degeneracies produce the same good molecule. -/
structure q1217WeakDegeneracyData (M : RawIncidence) {d : ℕ}
    (D : M.SplittingData d) (V : Finset M.Atom) (G : ℕ)
    (cThree cFive rho3 : ℝ) where
  /-- "we apply Option 2 of Definition 12.14 and cut `M` into elementary
  molecules", recorded as an arbitrary complete cutting of `M`. -/
  tally : M.proposition1217Tally
  /-- The cutting cuts the whole molecule `M`. -/
  tally_start : tally.start = M.atomFinset
  /-- "`#{4} <= 100(C5*)^(-1) · rho''' + G` by Proposition 12.15 (2)". -/
  four_le : (tally.fourCount : ℝ) ≤ 100 * cFive⁻¹ * rho3 + (G : ℝ)
  /-- "Clearly `#{44} = 0`". -/
  tally_fortyFour : tally.fortyFourCount = 0
  /-- "Clearly `#{33B} = 0`". -/
  tally_thirtyThreeB : tally.thirtyThreeBCount = 0
  /-- The weak degeneracies destroyed by the printed exclusion "the
  exceptional atoms in `V` that belong to `{4}` molecules". -/
  exceptional : Finset (M.Atom ⊕ Finset M.Atom)
  /-- Only weak degeneracies of `V` are excluded. -/
  exceptional_subset : exceptional ⊆ M.q1217WeakDegeneracyObjects D V
  /-- The exceptional atom of `V` that destroys a given weak degeneracy. -/
  excAtom : M.Atom ⊕ Finset M.Atom → M.Atom
  /-- "exceptional atoms in `V`". -/
  excAtom_mem : ∀ w ∈ exceptional, excAtom w ∈ V
  /-- The exceptional atom is one of the atoms of the weak degeneracy it
  destroys, so that the printed exclusion removes the weak degeneracies *at*
  the exceptional atoms and not an unrelated set of the same size. -/
  excAtom_of : ∀ w ∈ exceptional, excAtom w ∈ M.q1217WeakObjectAtoms w
  /-- The step of the cutting that cuts off the exceptional atom. -/
  excStep : M.Atom ⊕ Finset M.Atom → Finset M.Atom × Finset M.Atom
  /-- That step is a step of the cutting. -/
  excStep_mem : ∀ w ∈ exceptional, excStep w ∈ tally.steps
  /-- "exceptional atoms in `V` that belong to `{4}` molecules": the piece cut
  off at the exceptional atom is that atom alone, with degree four. -/
  excStep_four : ∀ w ∈ exceptional, (excStep w).2 = {excAtom w} ∧
    M.pieceDegree (excStep w).1 (excStep w).2 (excAtom w) = 4
  /-- At most two weak degeneracies are destroyed by one exceptional atom.
  The paper does not say this; see the gap list in the module header. -/
  excStep_fibre : ∀ sa : Finset M.Atom × Finset M.Atom,
    (exceptional.filter fun w => excStep w = sa).card ≤ 2
  /-- The step of the cutting that cuts off the good molecule produced by a
  retained weak degeneracy. -/
  step : M.Atom ⊕ Finset M.Atom → Finset M.Atom × Finset M.Atom
  /-- That step is a step of the cutting. -/
  step_mem : ∀ w ∈ M.q1217WeakDegeneracyObjects D V \ exceptional,
    step w ∈ tally.steps
  /-- The atom `n` of a weakly degenerate pair `{n, n'}` that is cut first. -/
  pairFirst : Finset M.Atom → M.Atom
  /-- The atom `n'` of a weakly degenerate pair `{n, n'}` that is cut last. -/
  pairSecond : Finset M.Atom → M.Atom
  /-- The two named atoms of a pair are its two atoms. -/
  pair_mem : ∀ s : Finset M.Atom,
    Sum.inr s ∈ M.q1217WeakDegeneracyObjects D V \ exceptional →
      pairFirst s ∈ s ∧ pairSecond s ∈ s
  /-- "if `n` is a weakly degenerate atom then `{n}` is a good molecule by
  Definition 9.4": the printed hypothesis of that step, at the piece the
  cutting cuts off. -/
  atom_witness : ∀ n : M.Atom,
    Sum.inl n ∈ M.q1217WeakDegeneracyObjects D V \ exceptional →
      M.q1217WeakAtomWitness D (step (Sum.inl n)).1 (step (Sum.inl n)).2 n
  /-- "if `{n, n'}` is a weakly degenerate pair, and `n` is cut before `n'`,
  then `{n'}` is also a good molecule by Definition 9.4": the printed
  hypothesis of that step, at the piece the cutting cuts off. -/
  pair_witness : ∀ s : Finset M.Atom,
    Sum.inr s ∈ M.q1217WeakDegeneracyObjects D V \ exceptional →
      M.q1217WeakPairWitness D (step (Sum.inr s)).1 (step (Sum.inr s)).2
        (pairFirst s) (pairSecond s)
  /-- At most two retained weak degeneracies produce the same good molecule. -/
  fibre : ∀ sa : Finset M.Atom × Finset M.Atom,
    ((M.q1217WeakDegeneracyObjects D V \ exceptional).filter
      fun w => step w = sa).card ≤ 2

/-- **The two gain steps of Proof part 2**, printed page 150:

> "if `n` is a weakly degenerate atom then `{n}` is a good molecule by
> Definition 9.4; if `{n, n'}` is a weakly degenerate pair, and `n` is cut
> before `n'`, then `{n'}` is also a good molecule by Definition 9.4."

Every retained weak degeneracy produces a good molecule. -/
theorem q1217_weakDegeneracy_good {d : ℕ} {D : M.SplittingData d}
    {V : Finset M.Atom} {G : ℕ} {cThree cFive rho3 : ℝ}
    (data : M.q1217WeakDegeneracyData D V G cThree cFive rho3) :
    ∀ w ∈ M.q1217WeakDegeneracyObjects D V \ data.exceptional,
      M.IsGoodPiece (data.step w).1 (data.step w).2 D := by
  intro w hw
  cases w with
  | inl n => exact q1217_isGoodPiece_of_weakAtom (data.atom_witness n hw)
  | inr s => exact q1217_isGoodPiece_of_weakPair (data.pair_witness s hw)

/-- **The shape of the piece cut off at a retained weakly degenerate atom**:
it is a `{3}` or a `{4}` molecule, the `{4}` case being the one that
Definition 9.4(3e) still makes good.  The printed sentence at this point is
stronger -- "then each atom in `V` belongs to a `{3}` molecule", printed page
150 -- and is not proved here; see the gap list in the module header. -/
theorem q1217_weakDegeneracy_pieceShape_of_atom {d : ℕ}
    {D : M.SplittingData d} {V : Finset M.Atom} {G : ℕ}
    {cThree cFive rho3 : ℝ}
    (data : M.q1217WeakDegeneracyData D V G cThree cFive rho3) (n : M.Atom)
    (hn : Sum.inl n ∈ M.q1217WeakDegeneracyObjects D V \ data.exceptional) :
    M.PieceIsThree (data.step (Sum.inl n)).1 (data.step (Sum.inl n)).2 ∨
      M.PieceIsFour (data.step (Sum.inl n)).1 (data.step (Sum.inl n)).2 :=
  q1217_pieceShape_of_weakAtom (data.atom_witness n hn)

/-- The piece produced by a retained weakly degenerate pair is the `{3}`
molecule `{n'}` of the printed sentence. -/
theorem q1217_weakDegeneracy_pieceIsThree_of_pair {d : ℕ}
    {D : M.SplittingData d} {V : Finset M.Atom} {G : ℕ}
    {cThree cFive rho3 : ℝ}
    (data : M.q1217WeakDegeneracyData D V G cThree cFive rho3)
    (s : Finset M.Atom)
    (hs : Sum.inr s ∈ M.q1217WeakDegeneracyObjects D V \ data.exceptional) :
    M.PieceIsThree (data.step (Sum.inr s)).1 (data.step (Sum.inr s)).2 :=
  q1217_pieceIsThree_of_weakPair (data.pair_witness s hs)

/-- The two atoms named at a retained weakly degenerate pair are two distinct
atoms of that pair, the first cut before the second. -/
theorem q1217_weakDegeneracy_pair_atoms {d : ℕ} {D : M.SplittingData d}
    {V : Finset M.Atom} {G : ℕ} {cThree cFive rho3 : ℝ}
    (data : M.q1217WeakDegeneracyData D V G cThree cFive rho3)
    (s : Finset M.Atom)
    (hs : Sum.inr s ∈ M.q1217WeakDegeneracyObjects D V \ data.exceptional) :
    data.pairFirst s ∈ s ∧ data.pairSecond s ∈ s ∧
      data.pairFirst s ≠ data.pairSecond s :=
  ⟨(data.pair_mem s hs).1, (data.pair_mem s hs).2,
    (data.pair_witness s hs).1.1⟩

/-- The excluded weak degeneracies are at most twice the `#{4}` of the same
cutting: each of them is charged to a `{4}` molecule of that cutting, and each
`{4}` molecule carries at most two of them. -/
theorem q1217_weakDegeneracy_exceptional_le {d : ℕ} {D : M.SplittingData d}
    {V : Finset M.Atom} {G : ℕ} {cThree cFive rho3 : ℝ}
    (data : M.q1217WeakDegeneracyData D V G cThree cFive rho3) :
    data.exceptional.card ≤ 2 * data.tally.fourCount := by
  refine q1217_card_le_mul_fourCount data.excStep_mem ?_ data.excStep_fibre
  intro w hw
  exact ⟨data.excAtom w, (data.excStep_four w hw).1,
    (data.excStep_four w hw).2⟩

/-- **"if we exclude the ... exceptional atoms in `V` that belong to `{4}`
molecules"**, printed page 150, read at the excluded objects: each of them is
a weak degeneracy of `V`, and it is excluded because one of its own atoms is
an atom of `V` that this very cutting cuts off alone with degree four. -/
theorem q1217_weakDegeneracy_exceptional_reason {d : ℕ} {D : M.SplittingData d}
    {V : Finset M.Atom} {G : ℕ} {cThree cFive rho3 : ℝ}
    (data : M.q1217WeakDegeneracyData D V G cThree cFive rho3)
    (w : M.Atom ⊕ Finset M.Atom) (hw : w ∈ data.exceptional) :
    w ∈ M.q1217WeakDegeneracyObjects D V ∧
      data.excAtom w ∈ M.q1217WeakObjectAtoms w ∧ data.excAtom w ∈ V ∧
        M.PieceIsFour (data.excStep w).1 (data.excStep w).2 :=
  ⟨data.exceptional_subset hw, data.excAtom_of w hw, data.excAtom_mem w hw,
    data.excAtom w, (data.excStep_four w hw).1, (data.excStep_four w hw).2⟩

/-- **The `#{4}` bound of Proof part 2**, printed page 150:

> "`#{4} <= 100(C5*)^(-1) · rho''' + G <= 2(C3*)^(-1) · rho'''` by Proposition
> 12.15 (2) and assumption on `G`."

The second inequality uses the hypothesis `G <= (C3*)^(-1) · rho'''` of
Proposition 12.17 and the constant convention
`100(C5*)^(-1) · rho''' <= (C3*)^(-1) · rho'''` of Definition 1.6(2). -/
theorem q1217_weakDegeneracy_fourCount {d : ℕ} {D : M.SplittingData d}
    {V : Finset M.Atom} {G : ℕ} {cThree cFive rho3 : ℝ}
    (data : M.q1217WeakDegeneracyData D V G cThree cFive rho3)
    (hG : (G : ℝ) ≤ cThree⁻¹ * rho3)
    (h100 : 100 * cFive⁻¹ * rho3 ≤ cThree⁻¹ * rho3) :
    (data.tally.fourCount : ℝ) ≤ 2 * cThree⁻¹ * rho3 := by
  rw [mul_assoc]
  exact q1217_two_mul_of_add_le data.four_le h100 hG

/-- **"the (at most `2(C3*)^(-1) · rho'''`) exceptional atoms in `V` that
belong to `{4}` molecules"**, printed page 150, derived from the printed
`#{4}` bound of the same cutting rather than assumed.  The factor two on top
of the printed bound is `excStep_fibre`; see the gap list in the module
header. -/
theorem q1217_weakDegeneracy_exceptional_card {d : ℕ} {D : M.SplittingData d}
    {V : Finset M.Atom} {G : ℕ} {cThree cFive rho3 : ℝ}
    (data : M.q1217WeakDegeneracyData D V G cThree cFive rho3)
    (hG : (G : ℝ) ≤ cThree⁻¹ * rho3)
    (h100 : 100 * cFive⁻¹ * rho3 ≤ cThree⁻¹ * rho3) :
    (data.exceptional.card : ℝ) ≤ 4 * cThree⁻¹ * rho3 := by
  have hR : (data.exceptional.card : ℝ) ≤
      2 * (data.tally.fourCount : ℝ) := by
    exact_mod_cast q1217_weakDegeneracy_exceptional_le data
  have hmul : 2 * (data.tally.fourCount : ℝ) ≤ 2 * (2 * cThree⁻¹ * rho3) :=
    mul_le_mul_of_nonneg_left (q1217_weakDegeneracy_fourCount data hG h100)
      (by norm_num)
  have heq : (2 : ℝ) * (2 * cThree⁻¹ * rho3) = 4 * cThree⁻¹ * rho3 := by
    rw [← mul_assoc, ← mul_assoc]
    norm_num
  rw [← heq]
  exact le_trans hR hmul

/-- **The count of Proof part 2**, printed page 150:

> "In either case, the `B` weakly degenerate atoms and pairs lead to at least
> `B/4` good molecules, thus `#good >= (4C2*)^(-1) · rho'''`."

The printed division by four is performed here as two halvings.  The
exceptional weak degeneracies are discarded, and they cost a factor two
because their number is at most `4(C3*)^(-1) · rho'''` while
`B = (C2*)^(-1) · rho'''`, under the constant convention
`8(C3*)^(-1) · rho''' <= (C2*)^(-1) · rho'''` of Definition 1.6(2); and the
map sending a retained weak degeneracy to the good molecule it produces has
fibres of size at most two. -/
theorem q1217_weakDegeneracy_goodCount {d : ℕ} {D : M.SplittingData d}
    {V : Finset M.Atom} {G : ℕ} {cTwo cThree cFive rho3 : ℝ}
    (data : M.q1217WeakDegeneracyData D V G cThree cFive rho3)
    (hcount : cTwo⁻¹ * rho3 ≤ (M.definition1216WeakDegeneracyCount D V : ℝ))
    (hG : (G : ℝ) ≤ cThree⁻¹ * rho3)
    (h100 : 100 * cFive⁻¹ * rho3 ≤ cThree⁻¹ * rho3)
    (hconv : 8 * cThree⁻¹ * rho3 ≤ cTwo⁻¹ * rho3) :
    (4 * cTwo)⁻¹ * rho3 ≤ (data.tally.goodCount D : ℝ) := by
  have hfib : (M.q1217WeakDegeneracyObjects D V \ data.exceptional).card ≤
      2 * data.tally.goodCount D :=
    q1217_card_le_mul_goodCount data.step_mem (q1217_weakDegeneracy_good data)
      data.fibre
  have hsplit : (M.q1217WeakDegeneracyObjects D V).card ≤
      (M.q1217WeakDegeneracyObjects D V \ data.exceptional).card +
        data.exceptional.card :=
    q1217_card_le_sdiff_add (M.q1217WeakDegeneracyObjects D V) data.exceptional
  have hR1 : ((M.q1217WeakDegeneracyObjects D V).card : ℝ) ≤
      ((M.q1217WeakDegeneracyObjects D V \ data.exceptional).card : ℝ) +
        (data.exceptional.card : ℝ) := by
    exact_mod_cast hsplit
  have hR2 :
      ((M.q1217WeakDegeneracyObjects D V \ data.exceptional).card : ℝ) ≤
        2 * (data.tally.goodCount D : ℝ) := by
    exact_mod_cast hfib
  have hA : cTwo⁻¹ * rho3 ≤ ((M.q1217WeakDegeneracyObjects D V).card : ℝ) := by
    rw [q1217_weakDegeneracyObjects_card]
    exact hcount
  have hx : cTwo⁻¹ * rho3 ≤
      2 * (data.tally.goodCount D : ℝ) + 4 * cThree⁻¹ * rho3 :=
    le_trans hA
      (le_trans hR1
        (add_le_add hR2 (q1217_weakDegeneracy_exceptional_card data hG h100)))
  have hy : 2 * (4 * cThree⁻¹ * rho3) ≤ cTwo⁻¹ * rho3 := by
    have h : (2 : ℝ) * (4 * cThree⁻¹ * rho3) = 8 * cThree⁻¹ * rho3 := by
      rw [← mul_assoc, ← mul_assoc]
      norm_num
    rw [h]
    exact hconv
  have hq : cTwo⁻¹ * rho3 / 4 ≤ (data.tally.goodCount D : ℝ) :=
    q1217_quarter_le_of_le_two_mul_add hx hy
  have hrw : (4 * cTwo)⁻¹ * rho3 = cTwo⁻¹ * rho3 / 4 := by
    rw [mul_inv, mul_assoc, inv_mul_eq_div]
  rw [hrw]
  exact hq

/-- **Proposition 12.17, second sentence**, printed page 150:

> "Moreover, recall the definition of weak degeneracy in Definition 12.16.  If
> `G <= (C3*)^(-1) · rho'''` (with `G` defined in Proposition 12.15) and we
> make the restriction that there exist at least `B := (C2*)^(-1) · rho'''`
> weakly degenerate atoms and atom pairs in `V` (by inserting an indicator
> function `1_wea.deg`), then Proposition 9.7 is also true."

The printed inputs of Proof part 2 are supplied as a function of the five
hypotheses of that sentence, "Now assume `zD` exists, and
`G <= (C3*)^(-1) · rho'''`, and there exist at least `B` weakly degenerate
atoms and atom pairs in `V`", so that nothing is demanded of the case in which
`zD` is absent.  The remaining printed inputs are the density bound
`rho''' >= (C8*)^(-1) · rho` and the conditions on the constants, which the
paper leaves to the convention of Definition 1.6(2). -/
theorem q1217_statement_weaklyDegenerate {d : ℕ} {D : M.SplittingData d}
    {reductionOne layerSelection zetaDExists : Prop} {V : Finset M.Atom}
    {G : ℕ} {cTwo cThree cFive cEight cEleven rho rho3 : ℝ}
    (data : reductionOne → layerSelection → zetaDExists →
      (G : ℝ) ≤ cThree⁻¹ * rho3 →
      cTwo⁻¹ * rho3 ≤ (M.definition1216WeakDegeneracyCount D V : ℝ) →
        M.q1217WeakDegeneracyData D V G cThree cFive rho3)
    (hconv : 8 * cThree⁻¹ * rho3 ≤ cTwo⁻¹ * rho3)
    (h100 : 100 * cFive⁻¹ * rho3 ≤ cThree⁻¹ * rho3)
    (hrho : cEight⁻¹ * rho ≤ rho3)
    (hnet : 0 ≤ upsilon d / 2 * (4 * cTwo)⁻¹ - (d : ℝ) * (2 * cThree⁻¹))
    (hconst : cEleven⁻¹ * rho ≤
      (upsilon d / 2 * (4 * cTwo)⁻¹ - (d : ℝ) * (2 * cThree⁻¹)) *
        (cEight⁻¹ * rho)) :
    M.proposition1217StatementWeaklyDegenerate D reductionOne layerSelection
      zetaDExists V G cTwo cThree cEleven rho rho3 := by
  intro h1 h2 h3 hG hcount
  have dat := data h1 h2 h3 hG hcount
  refine ⟨dat.tally, dat.tally_start, ?_⟩
  exact proposition1217_partTwo_equation1211
    (q1217_weakDegeneracy_goodCount dat hcount hG h100 hconv)
    (q1217_weakDegeneracy_fourCount dat hG h100) hrho hnet hconst

/-- **Proof part 2 with the two remaining conditions of Reduction 1**, the
printed "Clearly `#{33B} = #{44} = 0`", which the upstream predicate
`proposition1217StatementWeaklyDegenerate` omits. -/
theorem q1217_weakDegeneracy_reductionOne_conditions {d : ℕ}
    {D : M.SplittingData d} {V : Finset M.Atom} {G : ℕ}
    {cTwo cThree cFive cEight cEleven rho rho3 : ℝ}
    (data : M.q1217WeakDegeneracyData D V G cThree cFive rho3)
    (hcount : cTwo⁻¹ * rho3 ≤ (M.definition1216WeakDegeneracyCount D V : ℝ))
    (hG : (G : ℝ) ≤ cThree⁻¹ * rho3)
    (h100 : 100 * cFive⁻¹ * rho3 ≤ cThree⁻¹ * rho3)
    (hconv : 8 * cThree⁻¹ * rho3 ≤ cTwo⁻¹ * rho3)
    (hrho : cEight⁻¹ * rho ≤ rho3)
    (hnet : 0 ≤ upsilon d / 2 * (4 * cTwo)⁻¹ - (d : ℝ) * (2 * cThree⁻¹))
    (hconst : cEleven⁻¹ * rho ≤
      (upsilon d / 2 * (4 * cTwo)⁻¹ - (d : ℝ) * (2 * cThree⁻¹)) *
        (cEight⁻¹ * rho)) :
    ∃ T : M.proposition1217Tally, T.start = M.atomFinset ∧
      (∀ sa ∈ T.steps, M.PieceIsElementary sa.1 sa.2) ∧
      T.fortyFourCount = 0 ∧ T.thirtyThreeBCount = 0 ∧
      proposition1217Equation1211 d (T.goodCount D) T.fourCount cEleven
        rho :=
  ⟨data.tally, data.tally_start, data.tally.elementary, data.tally_fortyFour,
    data.tally_thirtyThreeB,
    proposition1217_partTwo_equation1211
      (q1217_weakDegeneracy_goodCount data hcount hG h100 hconv)
      (q1217_weakDegeneracy_fourCount data hG h100) hrho hnet hconst⟩

/-! ## Proposition 12.17 -/

/-- **Proposition 12.17**, printed page 150, the conjunction of its two
sentences, proved from the printed inputs of its two proof parts.

The two proof parts describe disjoint situations, "if `zD` is absent" and "Now
assume `zD` exists", so each data bundle is demanded only under the hypotheses
of its own sentence.  The printed exclusivity of the two situations is *not*
recorded: `zetaDAbsent` and `zetaDExists` are unrelated free propositions here
and upstream, and nothing states that one is the negation of the other, so an
instantiation making both of them true does have to produce both cuttings of
the same molecule. -/
theorem q1217_statement {d : ℕ} {D : M.SplittingData d}
    {reductionOne layerSelection zetaDAbsent zetaDExists : Prop}
    {V : Finset M.Atom} {G : ℕ}
    {cTwo cThree cFive cSevenPow cEight cEleven rho rho3 : ℝ}
    (dataOne : reductionOne → layerSelection → zetaDAbsent →
      M.q1217InitialLinkData D cFive rho3)
    (dataTwo : reductionOne → layerSelection → zetaDExists →
      (G : ℝ) ≤ cThree⁻¹ * rho3 →
      cTwo⁻¹ * rho3 ≤ (M.definition1216WeakDegeneracyCount D V : ℝ) →
        M.q1217WeakDegeneracyData D V G cThree cFive rho3)
    (hcFive : 0 < cFive) (hrho3 : 0 ≤ rho3)
    (hrhoSeven : cSevenPow * rho ≤ rho3) (hrhoEight : cEight⁻¹ * rho ≤ rho3)
    (hconv : 8 * cThree⁻¹ * rho3 ≤ cTwo⁻¹ * rho3)
    (h100 : 100 * cFive⁻¹ * rho3 ≤ cThree⁻¹ * rho3)
    (hnetOne : 0 ≤ upsilon d / 2 * (1 / 8 - cFive⁻¹) -
      (d : ℝ) * (200 * cFive⁻¹))
    (hconstOne : cEleven⁻¹ * rho ≤
      (upsilon d / 2 * (1 / 8 - cFive⁻¹) - (d : ℝ) * (200 * cFive⁻¹)) *
        (cSevenPow * rho))
    (hnetTwo : 0 ≤ upsilon d / 2 * (4 * cTwo)⁻¹ - (d : ℝ) * (2 * cThree⁻¹))
    (hconstTwo : cEleven⁻¹ * rho ≤
      (upsilon d / 2 * (4 * cTwo)⁻¹ - (d : ℝ) * (2 * cThree⁻¹)) *
        (cEight⁻¹ * rho)) :
    M.proposition1217Statement D reductionOne layerSelection zetaDAbsent
      zetaDExists V G cTwo cThree cEleven rho rho3 :=
  ⟨q1217_statement_initialLink dataOne hcFive hrho3 hrhoSeven hnetOne
      hconstOne,
    q1217_statement_weaklyDegenerate dataTwo hconv h100 hrhoEight hnetTwo
      hconstTwo⟩


/-! ## The composed cutting really is a cutting of the whole molecule -/

/-- An atom of the molecule a run starts from that no step of the run cuts off
survives the whole run. -/
theorem q1217_mem_remaining_of_not_cut {a : M.Atom} :
    ∀ (steps : List (Finset M.Atom × Finset M.Atom)) (start : Finset M.Atom),
      a ∈ start → (∀ sa ∈ steps, a ∉ sa.2) →
        a ∈ M.proposition1217Remaining start steps := by
  intro steps
  induction steps with
  | nil =>
      intro start ha _
      exact ha
  | cons sa rest ih =>
      intro start ha hnot
      show a ∈ M.proposition1217Remaining (start \ sa.2) rest
      refine ih (start \ sa.2) ?_ ?_
      · exact Finset.mem_sdiff.mpr ⟨ha, hnot sa List.mem_cons_self⟩
      · exact fun x hx => hnot x (List.mem_cons_of_mem _ hx)

/-- **Every atom of the molecule a complete cutting cuts is cut by one of its
steps.**  A complete cutting leaves nothing behind, so no atom can escape all
of its steps. -/
theorem q1217_exists_step_of_mem (T : M.proposition1217Tally) {a : M.Atom}
    (ha : a ∈ T.start) : ∃ sa ∈ T.steps, a ∈ sa.2 := by
  by_contra hcon
  simp only [not_exists, not_and] at hcon
  have hrem := q1217_mem_remaining_of_not_cut T.steps T.start ha hcon
  rw [T.complete] at hrem
  simp at hrem

/-- **The pieces cut off by distinct steps of a run are disjoint.**  Each step
passes on exactly what it did not cut, so an atom cut off by one step is
absent from the atom set of every later step. -/
theorem q1217_steps_pairwise_disjoint :
    ∀ steps : List (Finset M.Atom × Finset M.Atom),
      (steps.IsChain fun s t => t.1 = s.1 \ s.2) →
        (∀ sa ∈ steps, sa.2 ⊆ sa.1) →
          steps.Pairwise fun s t => Disjoint s.2 t.2 := by
  intro steps
  induction steps with
  | nil =>
      intro _ _
      exact List.Pairwise.nil
  | cons sa rest ih =>
      intro hchain hsub
      obtain ⟨hlink, htail⟩ := List.isChain_cons.mp hchain
      have hsub' : ∀ x ∈ rest, x.2 ⊆ x.1 :=
        fun x hx => hsub x (List.mem_cons_of_mem _ hx)
      refine List.pairwise_cons.mpr ⟨?_, ih htail hsub'⟩
      intro sb hb
      have hstate : sb.1 ⊆ sa.1 \ sa.2 :=
        proposition1217_state_subset_of_mem htail hsub' hlink hb
      rw [Finset.disjoint_left]
      intro x hx hxb
      have hmem : x ∈ sa.1 \ sa.2 := hstate (hsub' sb hb hxb)
      exact (Finset.mem_sdiff.mp hmem).2 hx

/-- The pieces cut off by distinct steps of a run of cuttings are disjoint. -/
theorem q1217_run_pairwise_disjoint (R : M.proposition1217Run) :
    R.steps.Pairwise fun s t => Disjoint s.2 t.2 :=
  q1217_steps_pairwise_disjoint R.steps R.chain R.piece_subset

/-- **A run of cuttings has at most as many steps as the molecule it cuts has
atoms.**  Every step removes at least one atom from the surviving atom set, so
the record cannot be padded. -/
theorem q1217_steps_length_le :
    ∀ (steps : List (Finset M.Atom × Finset M.Atom))
      (start : Finset M.Atom),
      (steps.IsChain fun s t => t.1 = s.1 \ s.2) →
        (∀ sa ∈ steps, sa.2 ⊆ sa.1) → (∀ sa ∈ steps, sa.2.Nonempty) →
          (∀ sa ∈ steps.head?, sa.1 = start) → steps.length ≤ start.card := by
  intro steps
  induction steps with
  | nil =>
      intro start _ _ _ _
      exact Nat.zero_le _
  | cons sa rest ih =>
      intro start hchain hsub hne hhead
      obtain ⟨hlink, htail⟩ := List.isChain_cons.mp hchain
      have hstart : sa.1 = start := hhead sa (by simp)
      have hsub' : ∀ x ∈ rest, x.2 ⊆ x.1 :=
        fun x hx => hsub x (List.mem_cons_of_mem _ hx)
      have hne' : ∀ x ∈ rest, x.2.Nonempty :=
        fun x hx => hne x (List.mem_cons_of_mem _ hx)
      have hhead' : ∀ x ∈ rest.head?, x.1 = start \ sa.2 := by
        intro x hx
        rw [hlink x hx, hstart]
      have hrest : rest.length ≤ (start \ sa.2).card :=
        ih (start \ sa.2) htail hsub' hne' hhead'
      obtain ⟨y, hy⟩ := hne sa List.mem_cons_self
      have hystart : y ∈ start := by
        rw [← hstart]
        exact hsub sa List.mem_cons_self hy
      have hss : start \ sa.2 ⊂ start := by
        refine (Finset.ssubset_iff_of_subset Finset.sdiff_subset).mpr
          ⟨y, hystart, ?_⟩
        simp [Finset.mem_sdiff, hy]
      have hlt : (start \ sa.2).card < start.card := Finset.card_lt_card hss
      simp only [List.length_cons]
      omega

/-- A complete cutting has at most as many steps as the molecule it cuts has
atoms. -/
theorem q1217_tally_steps_length_le (T : M.proposition1217Tally) :
    T.steps.length ≤ T.start.card :=
  q1217_steps_length_le T.steps T.start T.chain T.piece_subset
    (fun sa hsa =>
      proposition1217_pieceIsElementary_nonempty (T.elementary sa hsa))
    T.head

/-- **The `#good` of a complete cutting is at most the number of atoms of the
molecule it cuts.**  Together with `q1217_steps_pairwise_disjoint` this is what
rules out inflating the tally by repeating one profitable piece. -/
theorem q1217_goodCount_le_card (T : M.proposition1217Tally) {d : ℕ}
    (D : M.SplittingData d) : T.goodCount D ≤ T.start.card :=
  le_trans List.countP_le_length (q1217_tally_steps_length_le T)

/-- The atoms of the molecule `M` number `M.atomCount`. -/
theorem q1217_atomFinset_card : M.atomFinset.card = M.atomCount := by
  rw [atomFinset, Finset.card_univ]
  exact Identity.card

/-- **The reduction of printed page 151, with its conclusion made explicit.**

> "Using also the upper bound on the contribution to `#{4}` of Option 1 in
> Definition 12.14 (proved in Proposition 12.15), we see that Proposition 9.7
> (i.e. (12.11)) now follows from the following"

`proposition1217_residual_equation1211` of
`Boltzmann.Molecule.Cutting.Prop1217` produces, from the residual left by
Option 1 and the obligation of Proposition 12.18, a complete cutting of the
whole molecule `M` satisfying (12.11).  This theorem says in addition exactly
in what sense that cutting is a complete cutting of the whole molecule: every
step cuts off an elementary molecule of Definition 8.11, every atom of `M` is
cut off by one of its steps, the pieces cut off by distinct steps are
disjoint, no step is repeated, and the number of steps -- hence also `#good`
-- is at most the number of atoms of `M`.  In particular the tally cannot be
discharged by repeating one good piece.

Proposition 12.18 itself is not proved here; its obligation remains an explicit local hypothesis: it enters only as
the hypothesis `hobl`, exactly as in `Prop1217.lean`. -/
theorem q1217_residual_complete_cutting {d : ℕ}
    {hbond : M.BondOrientationWellFormed}
    (R : M.proposition1217Residual d hbond) {cFour cEleven : ℝ}
    (hobl : M.proposition1217Prop1218Obligation d hbond cFour)
    (hnet : 0 ≤ cFour⁻¹ - (d : ℝ) * (100 * R.input.cFive⁻¹))
    (hconst : cEleven⁻¹ * R.input.rho ≤
      (cFour⁻¹ - (d : ℝ) * (100 * R.input.cFive⁻¹)) *
        (R.input.cEight⁻¹ * R.input.rho)) :
    ∃ T : M.proposition1217Tally, T.start = M.atomFinset ∧
      (∀ sa ∈ T.steps, M.PieceIsElementary sa.1 sa.2) ∧
      (∀ a : M.Atom, ∃ sa ∈ T.steps, a ∈ sa.2) ∧
      (T.steps.Pairwise fun s t => Disjoint s.2 t.2) ∧ T.steps.Nodup ∧
      T.steps.length ≤ M.atomCount ∧
      T.goodCount R.input.data ≤ M.atomCount ∧
      proposition1217Equation1211 d (T.goodCount R.input.data) T.fourCount
        cEleven R.input.rho := by
  obtain ⟨T, hstart, h1211⟩ :=
    proposition1217_residual_equation1211 R hobl hnet hconst
  refine ⟨T, hstart, T.elementary, ?_,
    q1217_run_pairwise_disjoint T.toproposition1217Run,
    proposition1217Run.steps_nodup T.toproposition1217Run, ?_, ?_, h1211⟩
  · intro a
    refine q1217_exists_step_of_mem T ?_
    rw [hstart, atomFinset]
    exact Finset.mem_univ a
  · rw [← q1217_atomFinset_card, ← hstart]
    exact q1217_tally_steps_length_le T
  · rw [← q1217_atomFinset_card, ← hstart]
    exact q1217_goodCount_le_card T R.input.data

/-- **The reduction of printed page 151, carrying the other two conditions of
Reduction 1.**

Proposition 12.18 concludes with three things: `#{44} = 0`, each `{33B}`
molecule good, and (12.26).  `proposition1217_residual_equation1211` of
`Boltzmann.Molecule.Cutting.Prop1217` uses only the third of them, so the
cutting it produces of the whole molecule is not shown to satisfy the first
two.  It does satisfy them as soon as the cuttings of Option 1 do, which is
what this theorem records: the composed cutting of the whole molecule `M` then
cuts `M` into elementary molecules with `#{44} = 0`, every `{33B}` molecule
good, and (12.11).

Proposition 12.18 is again not proved here; its obligation remains an explicit local hypothesis: it enters only as
the hypothesis `hobl`. -/
theorem q1217_residual_reductionOne_conditions {d : ℕ}
    {hbond : M.BondOrientationWellFormed}
    (R : M.proposition1217Residual d hbond) {cFour cEleven : ℝ}
    (hobl : M.proposition1217Prop1218Obligation d hbond cFour)
    (h44 : ∀ sa ∈ R.optionOne.steps, ¬ M.PieceIsFortyFour sa.1 sa.2)
    (h33 : ∀ sa ∈ R.optionOne.steps, M.PieceIsThirtyThreeB sa.1 sa.2 →
      M.IsGoodPiece sa.1 sa.2 R.input.data)
    (hnet : 0 ≤ cFour⁻¹ - (d : ℝ) * (100 * R.input.cFive⁻¹))
    (hconst : cEleven⁻¹ * R.input.rho ≤
      (cFour⁻¹ - (d : ℝ) * (100 * R.input.cFive⁻¹)) *
        (R.input.cEight⁻¹ * R.input.rho)) :
    ∃ T : M.proposition1217Tally, T.start = M.atomFinset ∧
      (∀ sa ∈ T.steps, M.PieceIsElementary sa.1 sa.2) ∧
      T.fortyFourCount = 0 ∧
      (∀ sa ∈ T.steps, M.PieceIsThirtyThreeB sa.1 sa.2 →
        M.IsGoodPiece sa.1 sa.2 R.input.data) ∧
      proposition1217Equation1211 d (T.goodCount R.input.data) T.fourCount
        cEleven R.input.rho := by
  obtain ⟨TUD, hstart, h44UD, h33UD, h1226⟩ := hobl R.input
  have hmid : TUD.start = R.optionOne.remaining := by
    rw [hstart, R.optionOne_remaining]
  refine ⟨R.optionOne.appendTally TUD hmid, ?_,
    (R.optionOne.appendTally TUD hmid).elementary,
    q1217_appendTally_fortyFourCount_eq_zero R.optionOne TUD hmid h44 h44UD,
    q1217_appendTally_thirtyThreeB_good R.optionOne TUD hmid h33 h33UD, ?_⟩
  · rw [proposition1217_appendTally_start]
    exact R.optionOne_start
  · have hgood : TUD.goodCount R.input.data ≤
        (R.optionOne.appendTally TUD hmid).goodCount R.input.data := by
      rw [proposition1217_appendTally_goodCount]
      exact Nat.le_add_left _ _
    have hfour : ((R.optionOne.appendTally TUD hmid).fourCount : ℝ) ≤
        (R.optionOne.fourCount : ℝ) + (TUD.fourCount : ℝ) := by
      rw [proposition1217_appendTally_fourCount, Nat.cast_add]
    exact proposition1217_equation1211_of_equation1226 hgood hfour
      R.optionOneFour_le h1226 R.input.rhoTriplePrime_lower hnet hconst


end RawIncidence

end Boltzmann.Molecule
