module

public import Boltzmann.Molecule.Cutting.Section15MaintrSelectiveDnStep
public import Boltzmann.Molecule.Cutting.Section15MaintrSelectiveDnEndpoint
public import Boltzmann.Molecule.Cutting.Section15MaintrSelectiveA
public import Boltzmann.Molecule.Cutting.Section15MaintrSelectiveCountDn
public import Boltzmann.Molecule.Cutting.Section15MaintrTimeCoverageMacro

/-!
# Construct one selective MAINTRDN block on original data

Source: Lemma 12.6 and dual Proposition 15.10(2). The cross pair alone
may receive an altered internal free refinement. All other original
macros stay literal. Each counted original action supplies a genuine
same-reader good witness, with the actual preceding output prefix.
Elementarity, exclusions and time coverage are derived from cuts; no
final inventory, native connectedness or global gain is assumed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MoleculeData
noncomputable section
open Classical RawIncidence

theorem section15CombinedCell_selective_dn_block (source : MoleculeData)
    (sourceWF : source.WellFormed) (allC : source.IsCMolecule)
    (full : source.incidence.IsFull) (noTwo : source.incidence.NoTwoOvSegments)
    (orientation : source.incidence.BondOrientationWellFormed)
    (profile : source.incidence.Section15CombinedProfile orientation)
    (notPrimitive : ¬ source.Section15StrongProfileHasPrimitive sourceWF orientation profile.1)
    (d : ℕ) (epsilon : ℝ)
    (support : Set (Definition73AllEdgeRealAssociatedVariables d source.incidence))
    (contained : support ⊆ source.incidence.section15CombinedCell orientation d epsilon profile)
    (ordered : ∀ z ∈ support, ∀ a b, source.incidence.Parent a b → z.2 b ≤ z.2 a)
    {A S T : Finset source.incidence.Atom}
    (w : source.incidence.Section15TransversalWitness A)
    {op : ToyMainAction source.incidence.toyReverse}
    (step : source.incidence.toyReverse.Section15MaintrUpCoreStep
      (source.incidence.toyReverse_bondOrientation orientation) A S op T)
    (seedGone : Disjoint S (source.incidence.toyReverse.section15XPlusZero
      (source.incidence.toyReverse_bondOrientation orientation) A))
    (noTop : source.incidence.toyReverse.NoCTopFixedEndIn S
      (S ∩ source.incidence.toyReverse.section15XPlus
        (source.incidence.toyReverse_bondOrientation orientation) A))
    (unmarked : S ∩ A ⊆ A \ source.incidence.section15WeakMarks orientation
      (profile.2 ∘ source.incidence.section15WeakTestInclusion orientation (Finset.subset_univ A)))
    {prior : List (ToyCutReadOutput source.incidence d)}
    (cover : source.incidence.Section15NativePriorTimeCover d prior S)
    {current : MoleculeData} (wf : current.WellFormed)
    (stateMap : (source.incidence.toyRefinementPiece S S).ToyCutIncidenceMap current.incidence)
    (reader : source.incidence.Section15MaintrWeakReader source.layers d S current stateMap) :
    ∃ cuts : List (Finset source.incidence.Atom),
      let actualOp := source.incidence.section15UnreverseAction op
      let emitted := (current.toyCutMacroExecutionReaders wf
        (source.incidence.toyCutStateSelection S stateMap actualOp.atoms)
        (cuts.map (source.incidence.toyCutStateSelection S stateMap))
        source.incidence d reader.read).1
      emitted ≠ [] ∧ emitted.length ≤ 2 ∧
      (∀ output ∈ emitted,
        output.1.incidence.PieceIsElementary Finset.univ Finset.univ ∧
        ¬ output.1.incidence.PieceIsFour Finset.univ Finset.univ ∧
        ¬ output.1.incidence.PieceIsFortyFour Finset.univ Finset.univ) ∧
      (∀ output ∈ emitted, output.1.incidence.PieceIsThirtyThree Finset.univ Finset.univ →
        output.1.incidence.ToyGoodThirtyThree output.1.layers d epsilon
          (output.2 '' support) Finset.univ Finset.univ) ∧
      (actualOp.isPairOrGreedy = true → ∃ before output after,
        emitted = before ++ output :: after ∧
        source.incidence.Section15SelectiveRawGood d epsilon support (prior ++ before) output) ∧
      source.incidence.Section15NativePriorTimeCover d (prior ++ emitted) T := by
  let M := source.incidence
  obtain ⟨cuts, upper, unchanged⟩ := source.section15CombinedCell_selective_dn_step
    sourceWF allC full noTwo orientation profile notPrimitive d epsilon support contained ordered
    w step seedGone noTop unmarked cover wf stateMap reader
  refine ⟨cuts, ?_⟩
  by_cases isUpper : ∃ n p, op = .upperPair n p
  · obtain ⟨_, _, good, nextCover⟩ := upper isUpper
    refine ⟨good.length.1, good.length.2, ?_, good.selective_pairs, fun _ => good.selective_witness, ?_⟩
    · intro output member
      exact ⟨(good.elementary_noFour output member).1,
        (good.elementary_noFour output member).2, (good.no_exceptional output member).2⟩
    · simpa only [step.remaining_eq, source.incidence.section15UnreverseAction_atoms] using nextCover
  · have notUpper : ∀ n p, op ≠ .upperPair n p := fun n p equal => isUpper ⟨n, p, equal⟩
    obtain ⟨equal, good⟩ := unchanged notUpper
    subst cuts
    refine ⟨section15MaintrSelective_macro_nonempty S current wf stateMap
        (M.section15UnreverseAction op) d reader.read,
      section15MaintrSelective_macro_length_le_two S current wf stateMap
        (M.section15UnreverseAction op) d reader.read, ?_, good, ?_, ?_⟩
    · exact section15MaintrDnCoreStep_selective_actual_elementary_noFour_noFortyFour
        sourceWF.linePathWellFormed sourceWF.parentAcyclic allC noTwo sourceWF.atomsHaveTwoTopPorts
        sourceWF.atomsHaveTwoBottomPorts orientation w step seedGone noTop current wf stateMap d reader.read
    · intro counted
      rw [section15MaintrSelectiveDn_isPairOrGreedy] at counted
      obtain ⟨output, member, shape⟩ := section15MaintrDnCoreStep_selective_actual_exists_thirtyThree
        sourceWF.linePathWellFormed sourceWF.parentAcyclic allC noTwo sourceWF.atomsHaveTwoTopPorts
        sourceWF.atomsHaveTwoBottomPorts orientation w step seedGone noTop current wf stateMap d reader.read counted
      obtain ⟨before, after, equal⟩ := List.mem_iff_append.mp member
      exact ⟨before, output, after, equal, Or.inl (good output member shape)⟩
    · exact section15MaintrDnCoreStep_actual_prior_time_cover sourceWF.linePathWellFormed
        sourceWF.parentAcyclic allC noTwo sourceWF.atomsHaveTwoTopPorts
        sourceWF.atomsHaveTwoBottomPorts orientation w current wf stateMap d reader.read reader.port
        step seedGone noTop cover

end
end Boltzmann.Molecule.MoleculeData
