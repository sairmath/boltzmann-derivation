module

public import Boltzmann.Molecule.Section14FixedTopSpineFlat
public import Boltzmann.Molecule.Section14FixedTopSpineOfTally
public import Boltzmann.Molecule.Cutting.Elementary

/-!
# The leaf certificates of the tally sided spine (node B5, statement for B4)

Locked arXiv:2408.07818v3, Section 14.3 Point 5 (printed pp. 176--177),
Definition 8.11 and Proposition 9.1 (the one-atom `{2}` and `{3}` integrals).

The terminals of the sided spine of a certified complete cutting
(`sidedSpine_of_tally`) are one-atom leaves. The per-piece (14.28) bound
integrates each with the single-atom leaf factories of node B5r, which need
the leaf's shape and its one-sided (or pinned) native law:

* `ThreeLeaf spine t`: the terminal is a whole `{3}` (one fixed end) whose fixed
  end lies on a side, integrated by the one-sided native law of that side;
* `TwoLeaf spine t`: the terminal is a whole `{2}` (two fixed ends), either with
  both fixed ends on one side and the one-sided native law, or pinned (a fixed
  top end and a fixed bottom end) with `pinnedOKernel`.

`TallyLeafStatement`: in the sided spine of a certified complete cutting of a
regular molecule without empty edges whose fixed ends are top ends, the atom of
a `{3}` step is a `ThreeLeaf`, the atom of a `{2}` step is a `TwoLeaf`, and the
two atoms of a `{33A}` step, in their peel order, are a `ThreeLeaf` then a
`TwoLeaf`.

Only definitions and the statement; the proof is a separate obligation.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.Section14ChoiceTwoClassBolRate

open Classical
open Boltzmann.Molecule ActualProfileCutTree ActualCutTreeFinalComponentOrder ActualTerminalAtomPartition
open ActualNativeFreeSpine MixedFixedRootComposition MixedFixedRootCompositionTopFixed
open Section14FixedTopCutStepLaw

noncomputable section

section Kinds

variable {data : MoleculeData} {wf : data.WellFormed} {tree : CutTree data wf}

/-- A one-atom whole-`{3}` leaf, integrated by the one-sided native law of the
side of its fixed end. -/
def ThreeLeaf (spine : SidedSpine tree) (t : TerminalComponent tree) : Prop :=
  (terminalData tree t).incidence.PieceIsThree Finset.univ Finset.univ ∧
    ∃ side : Side, FixedEndsOnSide (terminalData tree t) side ∧
      ∀ (d : ℕ) (epsilon : ℝ), sidedSpineTerminalKernel spine d epsilon t =
        fixedSideKernel (terminalData tree t) (terminalWellFormed tree t)
          (canonicalFamily (terminalWellFormed tree t)) side d epsilon

/-- A one-atom whole-`{2}` leaf: one-sided with its one-sided native law, or
pinned (a fixed top end and a fixed bottom end) with the pinned O law. -/
def TwoLeaf (spine : SidedSpine tree) (t : TerminalComponent tree) : Prop :=
  (terminalData tree t).incidence.PieceIsTwo Finset.univ Finset.univ ∧
    ((∃ side : Side, FixedEndsOnSide (terminalData tree t) side ∧
        ∀ (d : ℕ) (epsilon : ℝ), sidedSpineTerminalKernel spine d epsilon t =
          fixedSideKernel (terminalData tree t) (terminalWellFormed tree t)
            (canonicalFamily (terminalWellFormed tree t)) side d epsilon) ∨
      ((∃ edge : (terminalData tree t).incidence.Edge,
          edge ∈ (terminalData tree t).incidence.fixedEndEdges ∧
            (terminalData tree t).incidence.IsTopEnd edge) ∧
        (∃ edge : (terminalData tree t).incidence.Edge,
          edge ∈ (terminalData tree t).incidence.fixedEndEdges ∧
            (terminalData tree t).incidence.IsBottomEnd edge) ∧
        ∀ (d : ℕ) (epsilon : ℝ), sidedSpineTerminalKernel spine d epsilon t =
          pinnedOKernel (terminalData tree t) (terminalWellFormed tree t) d epsilon))

end Kinds

/-- **The leaf certificates of a tally spine.** In the sided spine of a
certified complete cutting (started at `univ`, every step `{2}`, `{3}` or
`{33A}`) of a regular molecule without empty edges whose fixed ends are top
ends: the atom of a `{3}` step is a `ThreeLeaf`, the atom of a `{2}` step is a
`TwoLeaf`, and the two atoms of a `{33A}` step, in their peel order
`stepAtoms`, are a `ThreeLeaf` then a `TwoLeaf`. -/
def TallyLeafStatement : Prop :=
  ∀ {data : MoleculeData} (wf : data.WellFormed) (tally : data.incidence.proposition1217Tally)
    (start : tally.start = Finset.univ)
    (peel : ∀ entry ∈ tally.steps, data.incidence.Section14FixedTopPeelStep entry.1 entry.2),
    (∀ edge : data.incidence.Edge, data.incidence.edgeForm edge ≠ .emptyEnd) →
    FixedEndsAreTop data → data.incidence.IsRegular →
    (∀ entry ∈ tally.steps, data.incidence.PieceIsTwo entry.1 entry.2 ∨
      data.incidence.PieceIsThree entry.1 entry.2 ∨ data.incidence.PieceIsThirtyThreeA entry.1 entry.2) →
    ∀ entry ∈ tally.steps,
      (data.incidence.PieceIsThree entry.1 entry.2 → ∀ a ∈ entry.2,
        ThreeLeaf (sidedSpine_of_tally tally start peel wf).2
          (terminalOfOriginalAtom (sidedSpine_of_tally tally start peel wf).1 a)) ∧
      (data.incidence.PieceIsTwo entry.1 entry.2 → ∀ a ∈ entry.2,
        TwoLeaf (sidedSpine_of_tally tally start peel wf).2
          (terminalOfOriginalAtom (sidedSpine_of_tally tally start peel wf).1 a)) ∧
      (data.incidence.PieceIsThirtyThreeA entry.1 entry.2 → ∃ first second : data.incidence.Atom,
        stepAtoms data.incidence entry.1 entry.2 = [first, second] ∧
        ThreeLeaf (sidedSpine_of_tally tally start peel wf).2
          (terminalOfOriginalAtom (sidedSpine_of_tally tally start peel wf).1 first) ∧
        TwoLeaf (sidedSpine_of_tally tally start peel wf).2
          (terminalOfOriginalAtom (sidedSpine_of_tally tally start peel wf).1 second))

end

end Boltzmann.Estimates.Section14ChoiceTwoClassBolRate
