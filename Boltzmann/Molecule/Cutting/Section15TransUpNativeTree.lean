module

public import Boltzmann.Molecule.Cutting.Section15TransUpNativeTerminal
public import Boltzmann.Molecule.Cutting.Section15RepairedATraceContinuation

/-!
# Repaired central TRANSUP followed by its genuine terminal tree

Source: Definition 15.5, Proposition 15.6 and the nonprimitive repair in
Lemma 12.6. Original records are extracted from the actual central run.
Their repairs preserve the entire fixed molecule/reader pair, at which
the unchanged terminal DOWN/UP execution is grafted. The resulting tree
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
def section15TransUp_native_terminalTree (source : MoleculeData)
    (wf : source.WellFormed) (allC : source.IsCMolecule) (d : ℕ)
    {A Q : Finset source.incidence.Atom} (w : source.incidence.Section15TransversalWitness A)
    {fin : source.incidence.toyReverse.Section15TransState}
    {steps : List (source.incidence.toyReverse.Section15TransState × Finset source.incidence.Atom)}
    (run : source.incidence.toyReverse.Section15TransDnRun A Q
      source.incidence.toyReverse.section15InitialTransState steps fin) :
    let first := source.incidence.section15TransUp_actual_replay allC run source wf source.incidence.toyCutInitialStateMap
    Section15NativeCutTree source.incidence d
      ⟨first.remainder, (source.incidence.section15TransUp_nativeReader allC run wf (source.section15MaintrWeakInitialReader d)).read⟩ :=
  let first := source.incidence.section15TransUp_actual_replay allC run source wf source.incidence.toyCutInitialStateMap
  source.incidence.section15NativeMacroFinishTree allC fin.remaining first.remainder
    first.remainderWellFormed first.stateMap [(w.minus, .down)] .up source.incidence d
    (source.incidence.section15TransUp_nativeReader allC run wf (source.section15MaintrWeakInitialReader d)).read

private theorem cast_leaves {source : RawIncidence} {d : ℕ}
    {first second : ToyCutReadOutput source d} (equal : first = second)
    (tree : Section15NativeCutTree source d first) :
    (equal ▸ tree).leaves = tree.leaves := by
  subst second
  rfl

/-- The actual original central trace is repaired and joined to the actual
terminal macro tree. Its returned later leaves are not a caller input. -/
theorem section15TransUp_exists_repaired_native_tree (source : MoleculeData)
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
    (attached : ∀ a : source.incidence.AtomIn w.minus, ∃ b : source.incidence.AtomIn w.minus,
      ∃ c ∈ A, source.incidence.SameBondComponentWithin w.minus a b ∧ source.incidence.Parent c b.1)
    (nonempty : A.Nonempty)
    {fin : source.incidence.toyReverse.Section15TransState}
    {steps : List (source.incidence.toyReverse.Section15TransState × Finset source.incidence.Atom)}
    (run : source.incidence.Section15TransUpPrefixRun orientation A
      source.incidence.toyReverse.section15InitialTransState steps fin)
    (exhausted : A ∩ fin.remaining = ∅) :
    ∃ (blocks : List (List (ToyCutReadOutput source.incidence d)))
      (tree : Section15NativeCutTree source.incidence d ⟨source, id⟩),
      source.incidence.Section15RepairedABlocks d epsilon support []
        (source.incidence.toyReverse.section15TransOriginalRecords steps) blocks ∧
      tree.leaves = blocks.flatten ++
        (source.section15TransUp_native_terminalTree wf allC d w run).leaves ∧
      (∀ leaf ∈ (source.section15TransUp_native_terminalTree wf allC d w run).leaves,
        (leaf.1.incidence.PieceIsElementary Finset.univ Finset.univ ∧
          ¬ leaf.1.incidence.PieceIsFour Finset.univ Finset.univ ∧
          ¬ leaf.1.incidence.PieceIsThirtyThreeB Finset.univ Finset.univ ∧
          ¬ leaf.1.incidence.PieceIsFortyFour Finset.univ Finset.univ) ∨
        IsEmpty leaf.1.incidence.MoleculeComponent) := by
  let M := source.incidence
  let first := source.incidence.section15TransUp_actual_replay allC run source wf source.incidence.toyCutInitialStateMap
  let initialReader := source.section15MaintrWeakInitialReader d
  let terminal : Section15NativeCutTree M d
      ⟨first.remainder, (source.incidence.section15TransUp_nativeReader allC run wf initialReader).read⟩ :=
    source.section15TransUp_native_terminalTree wf allC d w run
  have endpoint := source.incidence.section15TransUp_original_endpoint_eq_nativeReader allC run wf initialReader
  change M.section15TraceFixedEndpoint source.layers d allC Finset.univ
      (M.toyReverse.section15TransOriginalRecords steps) source wf M.toyCutInitialStateMap initialReader =
    ⟨first.remainder, (source.incidence.section15TransUp_nativeReader allC run wf initialReader).read⟩ at endpoint
  let continuation := endpoint.symm ▸ terminal
  have continued : continuation.leaves = terminal.leaves := cast_leaves endpoint.symm terminal
  let extraction := source.section15TransUp_native_originalExtraction wf allC run
  have original := source.section15TransUp_native_originalExtraction_spec wf allC full noTwo orientation w run
  obtain ⟨blocks, tree, repaired, _, leaves⟩ :=
    source.section15CombinedCell_repair_original_trace_continue wf allC full orientation
      profile notPrimitive d epsilon support contained ordered extraction.trace original.2
      (M.section15_native_prior_time_cover_initial d) wf M.toyCutInitialStateMap
      initialReader continuation
  refine ⟨blocks, tree, repaired, leaves.trans (congrArg (blocks.flatten ++ ·) continued), ?_⟩
  have reverseRun : M.toyReverse.Section15TransDnPrefixRun (M.toyReverse_bondOrientation orientation)
      A M.toyReverse.section15InitialTransState steps fin := by
    simpa only [Section15TransDnPrefixRun, M.section15Reverse_XPlusZero orientation A] using run
  obtain ⟨_, inv⟩ := reverseRun.fixedInvariant
    (M.toyReverse_linePath wf.linePathWellFormed) (M.toyReverse_parentAcyclic wf.parentAcyclic)
    allC (M.toyReverse_twoTopPorts wf.atomsHaveTwoBottomPorts)
    (M.toyReverse_twoBottomPorts wf.atomsHaveTwoTopPorts) (M.toyReverse_bondOrientation orientation)
    (section15Trans_initial_fixedInvariant w.toyReverse full)
  have noBottom := (M.toyReverse_noCTopFixedEndIn allC _ _).mp inv.noTopPlus
  have noTop := (M.toyReverse_noCBottomFixedEndIn allC _ _).mp inv.noBottomMinus
  have changed : fin.remaining ≠ M.toyReverse.section15InitialTransState.remaining := by
    intro equal
    have empty : A = ∅ := by
      simpa only [equal, section15InitialTransState, Finset.inter_univ] using exhausted
    exact nonempty.ne_empty empty
  exact M.section15TransUp_native_terminal_leaves wf.linePathWellFormed wf.parentAcyclic allC
    wf.atomsHaveTwoTopPorts wf.atomsHaveTwoBottomPorts orientation wholeConnected w attached
    nonempty exhausted noTop noBottom first.remainder first.remainderWellFormed
    first.stateMap (M.section15TransUpRun_actual_replay_remainder_noTwo allC run source wf M.toyCutInitialStateMap noTwo)
    (M.section15Residual_up_replay_noEmpty allC run source wf M.toyCutInitialStateMap changed) d
    (source.incidence.section15TransUp_nativeReader allC run wf initialReader).read

end
end Boltzmann.Molecule.MoleculeData
