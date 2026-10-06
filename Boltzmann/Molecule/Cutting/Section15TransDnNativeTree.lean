module

public import Boltzmann.Molecule.Cutting.Section15TransDnNativeTerminal
public import Boltzmann.Molecule.Cutting.Section15RepairedATraceContinuation

/-!
# Repaired central TRANSDN followed by its genuine terminal tree

Source: Definition 15.5, Proposition 15.6 and the nonprimitive repair in
Lemma 12.6. Original records are extracted from the actual central run.
Their repairs preserve the entire fixed molecule/reader pair, at which
the unchanged terminal UP/DOWN execution is grafted. The resulting tree
has the exact free-before-fixed leaf order. Fullness, NoTwo, common-cell
support and original parent-time order are displayed prerequisites.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MoleculeData
noncomputable section
open Classical RawIncidence

/-- The terminal tree is constructed from the same actual central result,
not supplied as an arbitrary continuation. -/
def section15TransDn_native_terminalTree (source : MoleculeData)
    (wf : source.WellFormed) (allC : source.IsCMolecule) (d : ℕ)
    {A Q : Finset source.incidence.Atom} (w : source.incidence.Section15TransversalWitness A)
    {fin : source.incidence.Section15TransState}
    {steps : List (source.incidence.Section15TransState × Finset source.incidence.Atom)}
    (run : source.incidence.Section15TransDnRun A Q
      source.incidence.section15InitialTransState steps fin) :
    let first := source.section15TransDn_initial_actual_replay wf allC run
    Section15NativeCutTree source.incidence d
      ⟨first.remainder, (run.nativeReader allC wf (source.section15MaintrWeakInitialReader d)).read⟩ :=
  let first := source.section15TransDn_initial_actual_replay wf allC run
  source.incidence.section15NativeMacroFinishTree allC fin.remaining first.remainder
    first.remainderWellFormed first.stateMap [(w.plus, .up)] .down source.incidence d
    (run.nativeReader allC wf (source.section15MaintrWeakInitialReader d)).read

private theorem cast_leaves {source : RawIncidence} {d : ℕ}
    {first second : ToyCutReadOutput source d} (equal : first = second)
    (tree : Section15NativeCutTree source d first) :
    (equal ▸ tree).leaves = tree.leaves := by
  subst second
  rfl

/-- The actual original central trace is repaired and joined to the actual
terminal macro tree. Its returned later leaves are not a caller input. -/
theorem section15TransDn_exists_repaired_native_tree (source : MoleculeData)
    (wf : source.WellFormed) (allC : source.IsCMolecule) (full : source.incidence.IsFull)
    (noTwo : source.incidence.NoTwoOvSegments)
    (orientation : source.incidence.BondOrientationWellFormed)
    (wholeConnected : (source.incidence.bondSimpleGraph Finset.univ).Preconnected)
    (profile : source.incidence.Section15CombinedProfile orientation)
    (notPrimitive : ¬ source.Section15StrongProfileHasPrimitive wf orientation profile.1)
    (d : ℕ) (epsilon : ℝ)
    (support : Set (Definition73AllEdgeRealAssociatedVariables d source.incidence))
    (contained : support ⊆ source.incidence.section15CombinedCell orientation d epsilon profile)
    (ordered : ∀ z ∈ support, ∀ a b, source.incidence.Parent a b → z.2 b ≤ z.2 a)
    {A : Finset source.incidence.Atom} (w : source.incidence.Section15TransversalWitness A)
    (attached : ∀ a : source.incidence.AtomIn w.plus, ∃ b : source.incidence.AtomIn w.plus,
      ∃ c ∈ A, source.incidence.SameBondComponentWithin w.plus a b ∧ source.incidence.Parent b.1 c)
    (nonempty : A.Nonempty)
    {fin : source.incidence.Section15TransState}
    {steps : List (source.incidence.Section15TransState × Finset source.incidence.Atom)}
    (run : source.incidence.Section15TransDnPrefixRun orientation A
      source.incidence.section15InitialTransState steps fin)
    (exhausted : A ∩ fin.remaining = ∅) :
    ∃ (blocks : List (List (ToyCutReadOutput source.incidence d)))
      (tree : Section15NativeCutTree source.incidence d ⟨source, id⟩),
      source.incidence.Section15RepairedABlocks d epsilon support []
        (source.incidence.section15TransOriginalRecords steps) blocks ∧
      tree.leaves = blocks.flatten ++
        (source.section15TransDn_native_terminalTree wf allC d w run).leaves ∧
      (∀ leaf ∈ (source.section15TransDn_native_terminalTree wf allC d w run).leaves,
        (leaf.1.incidence.PieceIsElementary Finset.univ Finset.univ ∧
          ¬ leaf.1.incidence.PieceIsFour Finset.univ Finset.univ ∧
          ¬ leaf.1.incidence.PieceIsThirtyThreeB Finset.univ Finset.univ ∧
          ¬ leaf.1.incidence.PieceIsFortyFour Finset.univ Finset.univ) ∨
        IsEmpty leaf.1.incidence.MoleculeComponent) := by
  let M := source.incidence
  let first := source.section15TransDn_initial_actual_replay wf allC run
  let initialReader := source.section15MaintrWeakInitialReader d
  let terminal : Section15NativeCutTree M d
      ⟨first.remainder, (run.nativeReader allC wf initialReader).read⟩ :=
    source.section15TransDn_native_terminalTree wf allC d w run
  have endpoint := run.original_endpoint_eq_nativeReader allC wf initialReader
  change M.section15TraceFixedEndpoint source.layers d allC Finset.univ
      (M.section15TransOriginalRecords steps) source wf M.toyCutInitialStateMap initialReader =
    ⟨first.remainder, (run.nativeReader allC wf initialReader).read⟩ at endpoint
  let continuation := endpoint.symm ▸ terminal
  have continued : continuation.leaves = terminal.leaves := cast_leaves endpoint.symm terminal
  let extraction := source.section15TransDn_originalExtraction wf allC run
  have original := source.section15TransDn_originalExtraction_spec wf allC full noTwo orientation w run
  obtain ⟨blocks, tree, repaired, _, leaves⟩ :=
    source.section15CombinedCell_repair_original_trace_continue wf allC full orientation
      profile notPrimitive d epsilon support contained ordered extraction.trace original.2
      (M.section15_native_prior_time_cover_initial d) wf M.toyCutInitialStateMap
      initialReader continuation
  refine ⟨blocks, tree, repaired, leaves.trans (congrArg (blocks.flatten ++ ·) continued), ?_⟩
  obtain ⟨_, inv⟩ := run.fixedInvariant wf.linePathWellFormed wf.parentAcyclic allC
    wf.atomsHaveTwoTopPorts wf.atomsHaveTwoBottomPorts orientation
    (section15Trans_initial_fixedInvariant w full)
  have changed : fin.remaining ≠ M.section15InitialTransState.remaining := by
    intro equal
    have empty : A = ∅ := by
      simpa only [equal, section15InitialTransState, Finset.inter_univ] using exhausted
    exact nonempty.ne_empty empty
  exact M.section15TransDn_native_terminal_leaves wf.linePathWellFormed wf.parentAcyclic allC
    wf.atomsHaveTwoTopPorts wf.atomsHaveTwoBottomPorts orientation wholeConnected w attached
    nonempty exhausted inv.noTopPlus inv.noBottomMinus first.remainder first.remainderWellFormed
    first.stateMap (run.actual_replay_remainder_noTwo allC source wf M.toyCutInitialStateMap noTwo)
    (run.section15Residual_replay_noEmpty allC source wf M.toyCutInitialStateMap changed) d
    (run.nativeReader allC wf initialReader).read

end
end Boltzmann.Molecule.MoleculeData
