module

public import Boltzmann.Molecule.Cutting.Section15QuantitativeDownBad

/-!
# The particle-large branch of (3.7): `Λℓ < 2·|M| + s`

Locked source: arXiv:2408.07818v3, proof of Proposition 6.3 assuming
Proposition 15.1, printed page 178:

> "Let `M ∈ F^{trc.err}_{Λℓ}` and `r(M) = [s]` be fixed. We will assume
> `ρ(Mℓ) > Γ` in (3.7); otherwise `|Mℓ|p > Λℓ`, in which case we can argue
> similarly as below, and the powers of `τ^{Λℓ/10}` coming from time
> integration will provide enough gain, similar to the proof of (6.4)."

Definition 3.20(4), printed page 32:

> "Define `F^{trc.err}_{Λℓ}` to be the set of equivalence class `[M]` of
> labeled molecules `M` such that it has `ℓ` layers and satisfies (1a)–(1d)
> for `ℓ′ ≤ ℓ − 1`. Moreover the layer `Mℓ` is connected (apart from possible
> empty ends which are root particle lines) and has only C-atoms, and
> satisfies that `|Mℓ|p ≤ 3Λℓ`, and `ρ(Mℓ) ≤ 2Γ`; moreover, either
> `|Mℓ|p > Λℓ` or `ρ(Mℓ) > Γ`.   (3.7)"

## Carrier quantities

`Definition320TruncationTopClause`, the top clause of the actual carrier
`ExactIsFTruncationErrorRepresentative`, stores (3.7) with:

* `|Mℓ|p` as `(data.layers.linesOccurringAt data.layers.bounds.top).card`,
  the number of lines of `p(Mℓ)` (Definition 3.18).  This counts every line
  occurring in the top layer, including the lines with no atom there (the
  empty ends of `Mℓ`);
* `Λℓ` as `parameters.clusterCap parameters.ell`;
* `ρ(Mℓ)` as the integer `data.incidence.recollisionNumber h.bondOrientation
  (data.layers.atomsAt data.layers.bounds.top)`, that is
  `#bond − #atom + #comp` of the top atom set (Definition 3.13);
* `Γ` as `parameters.recollisionCap`.

## What is proved

* (a) `ExactIsFTruncationErrorRepresentative.topLayer_equation37`: (3.7) read
  off the carrier in exactly these quantities, and
  `clusterCap_lt_card_linesOccurringAt_top`: if not `Γ < ρ(Mℓ)` then
  `Λℓ < |p(Mℓ)|`.
* (b) `card_linesOccurringAt_le`, for every layer `k` of well-formed data:
  `|p(M_k)| ≤ 2·|M_k| + #(lines of p(M_k) with no atom in M_k)`.  Every
  atom, C or O, lies on exactly two particle lines (`card_linesAtAtom`), and
  every other line of `p(M_k)` meets an atom of `M_k`.  The carrier's
  "only C-atoms" condition is not needed for this.
* (c) `inducedEmptyLinesAt_top_eq_rootLinesAvoidingTop`: under the top
  clause, the atom-free lines of `Mℓ` are exactly the root lines with no atom
  in `Mℓ`, so there are `s − κ ≤ s` of them.
* (d) In the particle-large alternative, `Λℓ < 2·|Mℓ| + (s − κ)` and
  `Λℓ < 2·atomCount(M) + s`; that is, `M` has more than `(Λℓ − s)/2`
  atoms.

## Nonclaims

No time integration, `τ`-power gain, class sum or (6.4)-type estimate is
proved, and the particle-large branch of Proposition 6.3 is not closed.
This is not Proposition 6.3.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

namespace MoleculeData

variable (data : MoleculeData)

/-! ## (b) The particle count of a layer -/

/-- The lines occurring in layer `k` with no atom in `M_k`: the empty ends
of the layer molecule `M_k` (`IsInducedEmptyLineAt`). -/
noncomputable def inducedEmptyLinesAt (k : AtomLayer data.layers.bounds) :
    Finset data.incidence.Line := by
  classical
  exact (data.layers.linesOccurringAt k).filter fun line =>
    ¬ data.incidence.LineIntersectsAtomSet (data.layers.atomsAt k) line

theorem mem_inducedEmptyLinesAt (k : AtomLayer data.layers.bounds)
    (line : data.incidence.Line) :
    line ∈ data.inducedEmptyLinesAt k ↔ data.IsInducedEmptyLineAt k line := by
  classical
  unfold inducedEmptyLinesAt
  rw [Finset.mem_filter, data.isInducedEmptyLineAt_iff]

/-- A particle line through an atom is one of the two lines of that atom. -/
theorem mem_linesAtAtom_of_atomOnLine {atom : data.incidence.Atom}
    {line : data.incidence.Line} (hon : data.incidence.AtomOnLine atom line) :
    line ∈ data.incidence.linesAtAtom atom :=
  (Finset.mem_filter.mp ((data.incidence.mem_atomsOnLine line atom).mpr hon)).2

/-- **The particle count of a layer.**  `|p(M_k)| ≤ 2·|M_k| + #(lines of
p(M_k) with no atom in M_k)`: every atom lies on exactly two particle lines,
and every other line of `p(M_k)` meets an atom of `M_k`. -/
theorem card_linesOccurringAt_le (h : data.WellFormed) (k : AtomLayer data.layers.bounds) :
    (data.layers.linesOccurringAt k).card ≤
      2 * (data.layers.atomsAt k).card + (data.inducedEmptyLinesAt k).card := by
  classical
  have hsplit : ((data.layers.linesOccurringAt k).filter fun line =>
        data.incidence.LineIntersectsAtomSet (data.layers.atomsAt k) line).card +
      ((data.layers.linesOccurringAt k).filter fun line =>
        ¬ data.incidence.LineIntersectsAtomSet (data.layers.atomsAt k) line).card =
      (data.layers.linesOccurringAt k).card :=
    Finset.card_filter_add_card_filter_not _
  have hmeet : ((data.layers.linesOccurringAt k).filter fun line =>
      data.incidence.LineIntersectsAtomSet (data.layers.atomsAt k) line).card ≤
        2 * (data.layers.atomsAt k).card := by
    calc ((data.layers.linesOccurringAt k).filter fun line =>
          data.incidence.LineIntersectsAtomSet (data.layers.atomsAt k) line).card
        ≤ ((data.layers.atomsAt k).biUnion data.incidence.linesAtAtom).card := by
          apply Finset.card_le_card
          intro line hline
          obtain ⟨atom, hatom, hon⟩ := (Finset.mem_filter.mp hline).2
          exact Finset.mem_biUnion.mpr ⟨atom, hatom, data.mem_linesAtAtom_of_atomOnLine hon⟩
      _ ≤ ∑ atom ∈ data.layers.atomsAt k, (data.incidence.linesAtAtom atom).card :=
          Finset.card_biUnion_le
      _ = ∑ _atom ∈ data.layers.atomsAt k, 2 :=
          Finset.sum_congr rfl fun atom _ => data.incidence.card_linesAtAtom
            h.linePathWellFormed h.atomsHaveTwoTopPorts h.atomsHaveTwoBottomPorts atom
      _ = 2 * (data.layers.atomsAt k).card := by
          rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have hempty : ((data.layers.linesOccurringAt k).filter fun line =>
      ¬ data.incidence.LineIntersectsAtomSet (data.layers.atomsAt k) line).card =
        (data.inducedEmptyLinesAt k).card :=
    rfl
  omega

/-- A layer has at most `atomCount` atoms. -/
theorem card_atomsAt_le_atomCount (k : AtomLayer data.layers.bounds) :
    (data.layers.atomsAt k).card ≤ data.incidence.atomCount :=
  calc (data.layers.atomsAt k).card ≤ data.incidence.atomFinset.card :=
        Finset.card_le_card (Finset.filter_subset _ _)
    _ = data.incidence.atomCount := data.incidence.atomNumber_eq_atomCount

/-! ## (c) The atom-free lines of the top layer -/

/-- A root line occurs in the top layer. -/
theorem lineOccursAt_top_of_isRootLine {line : data.incidence.Line}
    (hroot : data.layers.IsRootLine line) :
    data.layers.LineOccursAt line data.layers.bounds.top :=
  data.layers.lineCrossesAt_imp_lineOccursAt
    ((data.layers.lineCrossesAt_top_iff_isRootLine line).mpr hroot)

/-- **The atom-free lines of `Mℓ` are the root lines with no atom in `Mℓ`.**
One inclusion is the top clause; the other holds because root lines occur in
the top layer. -/
theorem inducedEmptyLinesAt_top_eq_rootLinesAvoidingTop
    (htop : ∀ line : data.incidence.Line,
      data.IsInducedEmptyLineAt data.layers.bounds.top line → data.layers.IsRootLine line) :
    data.inducedEmptyLinesAt data.layers.bounds.top = data.rootLinesAvoidingTop := by
  ext line
  rw [data.mem_inducedEmptyLinesAt, data.mem_rootLinesAvoidingTop,
    data.isInducedEmptyLineAt_iff]
  constructor
  · rintro ⟨hocc, hnot⟩
    exact ⟨htop line ((data.isInducedEmptyLineAt_iff _ _).mpr ⟨hocc, hnot⟩), hnot⟩
  · rintro ⟨hroot, hnot⟩
    exact ⟨(data.layers.mem_linesOccurringAt _ _).mpr
      (data.lineOccursAt_top_of_isRootLine hroot), hnot⟩

/-- Under the top clause there are at most `s` atom-free lines in `Mℓ`. -/
theorem card_inducedEmptyLinesAt_top_le_rootLineNumber
    (htop : ∀ line : data.incidence.Line,
      data.IsInducedEmptyLineAt data.layers.bounds.top line → data.layers.IsRootLine line) :
    (data.inducedEmptyLinesAt data.layers.bounds.top).card ≤ data.layers.rootLineNumber := by
  rw [data.inducedEmptyLinesAt_top_eq_rootLinesAvoidingTop htop]
  have hsum := data.card_rootLinesAvoidingTop_add_card_rootLinesMeetingTop
  omega

/-! ## (a) and (d) on the actual carrier -/

/-- **(3.7) as stored in the carrier.**  `|p(Mℓ)| ≤ 3Λℓ`, `ρ(Mℓ) ≤ 2Γ`, and
`|p(Mℓ)| > Λℓ` or `ρ(Mℓ) > Γ`, in the exact carrier quantities. -/
theorem ExactIsFTruncationErrorRepresentative.topLayer_equation37
    {parameters : Definition320Parameters} {M : LabeledMolecule}
    (hF : ExactIsFTruncationErrorRepresentative parameters M) :
    (M.data.layers.linesOccurringAt M.data.layers.bounds.top).card ≤
        3 * parameters.clusterCap parameters.ell ∧
      M.data.incidence.recollisionNumber M.wellFormed.bondOrientation
          (M.data.layers.atomsAt M.data.layers.bounds.top) ≤
        ((2 * parameters.recollisionCap : ℕ) : ℤ) ∧
      (parameters.clusterCap parameters.ell <
          (M.data.layers.linesOccurringAt M.data.layers.bounds.top).card ∨
        (parameters.recollisionCap : ℤ) <
          M.data.incidence.recollisionNumber M.wellFormed.bondOrientation
            (M.data.layers.atomsAt M.data.layers.bounds.top)) := by
  obtain ⟨_, _, _, _, _, _, _, _, htopClause⟩ := hF
  exact ⟨htopClause.2.2.1, htopClause.2.2.2.1, htopClause.2.2.2.2⟩

/-- **The particle-large alternative.**  If not `Γ < ρ(Mℓ)`, then
`Λℓ < |p(Mℓ)|`. -/
theorem ExactIsFTruncationErrorRepresentative.clusterCap_lt_card_linesOccurringAt_top
    {parameters : Definition320Parameters} {M : LabeledMolecule}
    (hF : ExactIsFTruncationErrorRepresentative parameters M)
    (hsmall : ¬ (parameters.recollisionCap : ℤ) <
      M.data.incidence.recollisionNumber M.wellFormed.bondOrientation
        (M.data.layers.atomsAt M.data.layers.bounds.top)) :
    parameters.clusterCap parameters.ell <
      (M.data.layers.linesOccurringAt M.data.layers.bounds.top).card :=
  hF.topLayer_equation37.2.2.resolve_right hsmall

/-- **(d), sharp form.**  In the particle-large alternative,
`Λℓ < 2·|Mℓ| + (s − κ)`. -/
theorem ExactIsFTruncationErrorRepresentative.clusterCap_lt_two_mul_card_atomsAt_top_add_card_rootLinesAvoidingTop
    {parameters : Definition320Parameters} {M : LabeledMolecule}
    (hF : ExactIsFTruncationErrorRepresentative parameters M)
    (hsmall : ¬ (parameters.recollisionCap : ℤ) <
      M.data.incidence.recollisionNumber M.wellFormed.bondOrientation
        (M.data.layers.atomsAt M.data.layers.bounds.top)) :
    parameters.clusterCap parameters.ell <
      2 * (M.data.layers.atomsAt M.data.layers.bounds.top).card +
        M.data.rootLinesAvoidingTop.card := by
  have hlarge := hF.clusterCap_lt_card_linesOccurringAt_top hsmall
  have hcount := M.data.card_linesOccurringAt_le M.wellFormed M.data.layers.bounds.top
  obtain ⟨_, _, _, _, _, _, _, _, htopClause⟩ := hF
  rw [M.data.inducedEmptyLinesAt_top_eq_rootLinesAvoidingTop htopClause.1.2] at hcount
  omega

/-- **(d).**  In the particle-large alternative, `Λℓ < 2·atomCount(M) + s`:
the class has more than `(Λℓ − s)/2` atoms. -/
theorem ExactIsFTruncationErrorRepresentative.clusterCap_lt_two_mul_atomCount_add_rootLineNumber
    {parameters : Definition320Parameters} {M : LabeledMolecule}
    (hF : ExactIsFTruncationErrorRepresentative parameters M)
    (hsmall : ¬ (parameters.recollisionCap : ℤ) <
      M.data.incidence.recollisionNumber M.wellFormed.bondOrientation
        (M.data.layers.atomsAt M.data.layers.bounds.top)) :
    parameters.clusterCap parameters.ell <
      2 * M.data.incidence.atomCount + M.data.layers.rootLineNumber := by
  have hsharp :=
    hF.clusterCap_lt_two_mul_card_atomsAt_top_add_card_rootLinesAvoidingTop hsmall
  have hatoms := M.data.card_atomsAt_le_atomCount M.data.layers.bounds.top
  have hsum := M.data.card_rootLinesAvoidingTop_add_card_rootLinesMeetingTop
  omega

end MoleculeData

end Boltzmann.Molecule
