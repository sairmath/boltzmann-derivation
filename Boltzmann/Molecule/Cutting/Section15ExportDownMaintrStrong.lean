module

public import Boltzmann.Molecule.Cutting.Section15ExportDownDecoding
public import Boltzmann.Molecule.Cutting.Section15MaintrCore
public import Boltzmann.Molecule.Cutting.ToyGreedy

/-!
# Section 15 DOWN exports: the full (9.23) gaps of the non-upper MAINTR macros

Locked arXiv:2408.07818v3: Definition 15.9 Option 2 and Proposition 15.10(2)
(printed pp. 184–185: after Definition 15.9(2) the set `A` "contains no weakly
degenerate atoms or atom pairs", so "all {33B} molecules are good"); the lower
gaps (9.23) of Proposition 9.3(2) (printed pp. 78–82).

* `Section15MaintrCoreStep.section15Export_nonupper_atoms`: a non-upper MAINTR
  core action acts inside `S ∩ A` (a repair) or on at most one atom (a single).
* `section15Export_macro_strong`: every actual macro output of a state selection
  of `X` is strong (`Section15ExportStrongB`) on a support inside the weak cell,
  when `X` lies in the unmarked base or has at most one atom, given the existing
  one-pair goodness of its `{33}` outputs. The cut list is arbitrary.

Nonclaims: no tree, block or count is constructed here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

noncomputable section
attribute [local instance] Classical.propDecidable

/-- **A non-upper core action acts inside the base or on at most one atom.** -/
theorem Section15MaintrCoreStep.section15Export_nonupper_atoms {M : RawIncidence}
    {A U S T : Finset M.Atom} {op : ToyMainAction M}
    (step : M.Section15MaintrCoreStep A U S op T) (notUpper : ∀ n p, op ≠ .upperPair n p) :
    op.atoms ⊆ S ∩ A ∨ op.atoms.card ≤ 1 := by
  cases step with
  | upperSingle => exact Or.inr (by simp [ToyMainAction.atoms])
  | upperPair => exact (notUpper _ _ rfl).elim
  | repair _ legal => exact Or.inl legal.atoms_subset
  | finalSingle => exact Or.inr (by simp [ToyMainAction.atoms])

/-- **The full (9.23) gaps of the macro outputs of a base selection.** Every
actual macro output of the state selection of `X`, with any inner cuts, is
strong on a support inside the weak cell, if `X` lies in the unmarked base or
has at most one atom and its `{33}` outputs are good on their read support. -/
theorem section15Export_macro_strong {M : RawIncidence} {layers : LayerData M} {d : ℕ}
    {S : Finset M.Atom} {current : MoleculeData}
    {stateMap : (M.toyRefinementPiece S S).ToyCutIncidenceMap current.incidence}
    (reader : M.Section15MaintrWeakReader layers d S current stateMap) (wf : current.WellFormed)
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (orientation : M.BondOrientationWellFormed) {A : Finset M.Atom} {epsilon : ℝ}
    {profile : M.Section15WeakTest orientation A → Bool}
    {support : Set (Definition73AllEdgeRealAssociatedVariables d M)}
    (contained : support ⊆ M.section15WeakCell orientation d epsilon profile)
    (X : Finset M.Atom)
    (base : X ⊆ A \ M.section15WeakMarks orientation profile ∨ X.card ≤ 1)
    (cuts : List (Finset current.incidence.Atom))
    (good : ∀ output ∈ (current.toyCutMacroExecutionReaders wf
        (M.toyCutStateSelection S stateMap X) cuts M d reader.read).1,
      output.1.incidence.PieceIsThirtyThree Finset.univ Finset.univ →
        output.1.incidence.ToyGoodThirtyThree output.1.layers d epsilon
          (output.2 '' support) Finset.univ Finset.univ) :
    ∀ output ∈ (current.toyCutMacroExecutionReaders wf
        (M.toyCutStateSelection S stateMap X) cuts M d reader.read).1,
      M.Section15ExportStrongB d epsilon support output := by
  intro output member
  obtain ⟨D⟩ := section15ExportState_macro_decoding reader wf X cuts output member
  rcases base with inside | small
  · exact section15ExportStrongB_of_decoding D path acyclic orientation inside contained
      fun shape => good output member shape.1
  · rintro ⟨⟨m, n, different, -⟩, -⟩
    exact (different (D.atomOf_injective
      (Finset.card_le_one.mp small _ (D.atomOf_mem m) _ (D.atomOf_mem n)))).elim

end

end Boltzmann.Molecule.RawIncidence
