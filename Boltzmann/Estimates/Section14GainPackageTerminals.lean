module

public import Boltzmann.Molecule.Section14GainPackage
public import Boltzmann.Estimates.Prop1217ActualTallyTerminalShapes
public import Boltzmann.Estimates.Prop1217ActualTallyTerminalOrder

/-!
# Terminal shapes and order of a Section 14.3 gain package

Locked arXiv:2408.07818v3, Section 14.3 Point 5 (printed pp. 176--177) and
Definition 8.16 (the cutting order `≺cut`).

The cut spine of the complete tally of a `Section14GainPackage`
(`q1217ActualNativeCutSpine data wf (tally.steps.map Prod.snd)`) has only
elementary or empty terminal components, and atoms recorded in earlier tally
steps lie in strictly earlier terminal components. Both facts are read from
the package's tally by the existing generic tally lemmas; they are the
terminal-level inputs of the ordered native integration of (14.28).
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Section14GainPackage
open Classical RawIncidence HardSphere ActualCutTreeFinalComponentOrder
open ActualTerminalAtomPartition
noncomputable section

variable {data : MoleculeData} {d : ℕ} {epsilon : ℝ}
  {support : Set (Definition94Variables d data.incidence)} {I : Type} [Fintype I]
  (pkg : Section14GainPackage data epsilon support I)

/-- Every terminal component of the package's cut spine is elementary or
empty. -/
theorem terminal_shapes (wf : data.WellFormed) (regular : data.incidence.IsRegular) :
    let tree := q1217ActualNativeCutSpine data wf (pkg.tally.steps.map Prod.snd)
    ∀ terminal : TerminalComponent tree,
      (terminalData tree terminal).incidence.PieceIsElementary Finset.univ Finset.univ ∨
        (terminalData tree terminal).incidence.atomCount = 0 := by
  intro tree terminal
  have allowed : ∀ entry ∈ pkg.tally.steps, data.incidence.PieceIsTwo entry.1 entry.2 ∨
      data.incidence.PieceIsThree entry.1 entry.2 ∨ data.incidence.PieceIsFour entry.1 entry.2 ∨
      data.incidence.PieceIsThirtyThreeA entry.1 entry.2 := by
    intro entry occurs
    rcases pkg.shapes entry occurs with two | three | pair
    · exact Or.inl two
    · exact Or.inr (Or.inl three)
    · exact Or.inr (Or.inr (Or.inr pair))
  have shape := q1217_actual_tally_terminal_shapes data wf regular pkg.tally pkg.start allowed terminal
  rcases shape with empty | two | three | four | pair
  · right
    have card := congrArg Finset.card empty
    simpa only [Finset.card_univ, Finset.card_empty, RawIncidence.Atom, Identity.card] using card
  · exact Or.inl (Or.inl two)
  · exact Or.inl (Or.inr (Or.inl three))
  · exact Or.inl (Or.inr (Or.inr (Or.inl four)))
  · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inl pair.1))))

/-- Atoms recorded in earlier tally steps lie in strictly earlier terminal
components of the package's cut spine. -/
theorem terminal_order (wf : data.WellFormed) :
    let tree := q1217ActualNativeCutSpine data wf (pkg.tally.steps.map Prod.snd)
    ∀ (i j : ℕ) (sa sb : Finset data.incidence.Atom × Finset data.incidence.Atom),
      pkg.tally.steps[i]? = some sa → pkg.tally.steps[j]? = some sb → i < j →
      ∀ (a b : data.incidence.Atom), a ∈ sa.2 → b ∈ sb.2 →
        terminalEquivFin tree (terminalOfOriginalAtom tree a) <
          terminalEquivFin tree (terminalOfOriginalAtom tree b) := by
  intro tree i j sa sb first second before a b inA inB
  exact q1217_actual_tally_native_terminal_order data wf pkg.tally i j sa sb first second before a b inA inB

end
end Boltzmann.Molecule.Section14GainPackage
