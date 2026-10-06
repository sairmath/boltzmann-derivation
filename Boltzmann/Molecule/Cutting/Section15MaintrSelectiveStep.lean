module

public import Boltzmann.Molecule.Cutting.Section15MaintrNonupperGoodness
public import Boltzmann.Molecule.Cutting.Section15CombinedARepairBlock
public import Boltzmann.Molecule.Cutting.Section15MaintrWeakGoodnessPrefixReader

/-!
# Selective actual upper-pair repair on one original combined cell

Source: Lemma 12.6 and Proposition 15.10(2). A genuine MAINTRUP core
upper pair is repaired by the already constructed zero-or-one inner cut.
Every other action keeps its EXACT original refinement and original
readers; all its thirty-three outputs are genuinely good A or B. One
full original weak profile is restricted to the selected base, so no
new per-output splitting or independently chosen support is introduced.

This is a local execution step, not the final pair-count injection or
Proposition 15.1. The actual preceding-time coverage is consumed and
preserved by the repaired branch. Unchanged-macro coverage and recursion
are separate constructions, not assumed here as final count premises.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MoleculeData
noncomputable section
open Classical RawIncidence

theorem section15CombinedCell_selective_up_step (source : MoleculeData)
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
    {op : ToyMainAction source.incidence}
    (step : source.incidence.Section15MaintrUpCoreStep orientation A S op T)
    (seedGone : Disjoint S (source.incidence.section15XPlusZero orientation A))
    (noTop : source.incidence.NoCTopFixedEndIn S
      (S ∩ source.incidence.section15XPlus orientation A))
    (unmarked : S ∩ A ⊆ A \ source.incidence.section15WeakMarks orientation
      (profile.2 ∘ source.incidence.section15WeakTestInclusion orientation (Finset.subset_univ A)))
    {prior : List (ToyCutReadOutput source.incidence d)}
    (cover : source.incidence.Section15NativePriorTimeCover d prior S)
    {current : MoleculeData} (wf : current.WellFormed)
    (stateMap : (source.incidence.toyRefinementPiece S S).ToyCutIncidenceMap current.incidence)
    (reader : source.incidence.Section15MaintrWeakReader source.layers d S current stateMap) :
    ∃ cuts : List (Finset source.incidence.Atom),
      let emitted := (current.toyCutMacroExecutionReaders wf
        (source.incidence.toyCutStateSelection S stateMap op.atoms)
        (cuts.map (source.incidence.toyCutStateSelection S stateMap))
        source.incidence d reader.read).1
      ((∃ n p, op = .upperPair n p) →
        cuts.length ≤ 1 ∧ (∀ cut ∈ cuts, cut ⊆ op.atoms) ∧
          source.incidence.Section15ARepairBlockGood d epsilon support prior emitted ∧
          source.incidence.Section15NativePriorTimeCover d (prior ++ emitted) (S \ op.atoms)) ∧
      ((∀ n p, op ≠ .upperPair n p) →
        cuts = op.refinement.dropLast ∧
          ∀ output ∈ emitted,
            output.1.incidence.PieceIsThirtyThree Finset.univ Finset.univ →
              output.1.incidence.ToyGoodThirtyThree output.1.layers d epsilon
                (output.2 '' support) Finset.univ Finset.univ) := by
  let M := source.incidence
  by_cases upper : ∃ n p, op = .upperPair n p
  · obtain ⟨n, p, rfl⟩ := upper
    have shape := step.upperPair_thirtyThreeA sourceWF.linePathWellFormed sourceWF.parentAcyclic
      allC noTwo sourceWF.atomsHaveTwoTopPorts sourceWF.atomsHaveTwoBottomPorts
      orientation w seedGone noTop
    have inside : ({n, p} : Finset M.Atom) ⊆ S :=
      step.atoms_subset.trans Finset.inter_subset_left
    obtain ⟨cuts, bounded, included, good, nextCover⟩ :=
      source.section15CombinedCell_exists_actual_A_block sourceWF allC full orientation profile
        notPrimitive d epsilon support contained ordered cover wf stateMap reader.read reader.port
        reader.layer inside shape
    exact ⟨cuts, (fun _ => ⟨bounded, included, good, nextCover⟩),
      fun impossible => (impossible n p rfl).elim⟩
  · refine ⟨op.refinement.dropLast, fun impossible => (upper impossible).elim, ?_⟩
    intro notUpper
    refine ⟨rfl, ?_⟩
    have good := step.actual_weak_goodThirtyThree_of_not_upperPair
      sourceWF.linePathWellFormed sourceWF.parentAcyclic allC sourceWF.atomsHaveTwoTopPorts
      sourceWF.atomsHaveTwoBottomPorts orientation notUpper current wf stateMap source.layers d
      reader.read reader.port reader.layer epsilon
      (profile.2 ∘ M.section15WeakTestInclusion orientation (Finset.subset_univ A)) unmarked
    have cell := M.section15WeakCell_subset_restrict orientation (Finset.subset_univ A)
      d epsilon profile.2
    have restricted : support ⊆ M.section15WeakCell orientation d epsilon
        (profile.2 ∘ M.section15WeakTestInclusion orientation (Finset.subset_univ A)) :=
      fun _ member => cell (contained member).2
    intro output member shape
    exact (good output member shape).restrict (Set.image_mono restricted)

end
end Boltzmann.Molecule.MoleculeData
