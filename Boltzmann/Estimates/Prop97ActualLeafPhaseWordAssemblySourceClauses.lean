module

public import Boltzmann.Estimates.Prop97QualifiedInterface
public import Boltzmann.Estimates.Prop97ActualCutStagedLegality
public import Boltzmann.Estimates.Prop97WordRealization
public import Boltzmann.Estimates.Prop97ActualLeafPhaseWordAssembly

/-!
# Assemble actual leaf phases on the same original word

The original cells of the old word form one certified finite pre-split.
Each such branch keeps its actual deletion prefix and runs its supplied
actual program from that prefix's whole target. The staged-phase entry is
a projection through normalization of this same program constructor. The new original
cell is the old cell intersected with the same stage reader's phase cell.

The leaf count is the actual dependent sum. This assembly supplies no
goodness, gain estimate, source-measure bound or successful case budget.
Its phases are produced by the actual free sparse refinement.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Proposition97Qualified

open Classical MeasureTheory Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open ActualProfileCutTree ActualProfileCutTree.P818
open Boltzmann.Molecule.RawIncidence.OperationTree.P818
open scoped BigOperators

noncomputable section
attribute [local instance] Classical.propDecidable Classical.decEq

variable {source : InitialGainMolecule} {family : Family} {d : ℕ} {epsilon : ℝ}

private def originalLeafSplit (input : QualifiedSourceInput source family d epsilon)
    (word : Word source d) :
    OperationTree source.molecule.data.incidence
      (Definition73RealAssociatedVariables d source.molecule.data.incidence) :=
  .split (Fintype.card (Leaf word))
    (fun code => originalCell input word ((Fintype.equivFin (Leaf word)).symm code))
    (fun _ => .leaf)

private def originalLeafSplitEquiv (input : QualifiedSourceInput source family d epsilon)
    (word : Word source d) : (originalLeafSplit input word).Branch ≃ Leaf word where
  toFun branch := match branch with
    | .split code .leaf => (Fintype.equivFin (Leaf word)).symm code
  invFun leaf := .split (Fintype.equivFin (Leaf word) leaf) .leaf
  left_inv branch := by
    cases branch with
    | split code rest =>
        cases rest
        change (OperationTree.Branch.split
          ((Fintype.equivFin (Leaf word)) ((Fintype.equivFin (Leaf word)).symm code))
          OperationTree.Branch.leaf : (originalLeafSplit input word).Branch) =
          (OperationTree.Branch.split code OperationTree.Branch.leaf :
            (originalLeafSplit input word).Branch)
        rw [Equiv.apply_symm_apply]
  right_inv leaf := (Fintype.equivFin (Leaf word)).symm_apply_apply leaf

private theorem originalLeafSplit_certified
    (input : QualifiedSourceInput source family d epsilon) (word : Word source d) :
    SplitCertified (originalLeafSplit input word) := by
  refine ⟨?_, ?_, fun _ => True.intro⟩
  · intro state
    obtain ⟨leaf, member, unique⟩ := originalCell_existsUnique input word state
    refine ⟨Fintype.equivFin (Leaf word) leaf, ?_, ?_⟩
    · simpa only [Equiv.symm_apply_apply] using member
    · intro other inOther
      apply (Fintype.equivFin (Leaf word)).symm.injective
      exact (unique _ inOther).trans
        ((Fintype.equivFin (Leaf word)).symm_apply_apply leaf).symm
  · intro code
    exact measurableSet_originalCell input word ((Fintype.equivFin (Leaf word)).symm code)

private theorem originalLeafSplit_cells
    (input : QualifiedSourceInput source family d epsilon) (word : Word source d)
    (branch : (originalLeafSplit input word).Branch) :
    OperationTree.P818.Branch.cells branch =
      originalCell input word (originalLeafSplitEquiv input word branch) := by
  cases branch with
  | split code rest =>
      cases rest
      exact Set.inter_univ _

/-- Keep the same original source, actual prefix and complete clocks, and
execute each supplied staged phase on that prefix's whole target. -/
def leafProgramWord (input : QualifiedSourceInput source family d epsilon)
    (word : Word source d)
    (programs : ∀ leaf : Leaf word, OperationTree (word.target leaf.1).incidence
      (Definition73RealAssociatedVariables d (word.target leaf.1).incidence))
    (certified : ∀ leaf, SplitCertified (programs leaf)) :
    Word source d where
  preSplit := originalLeafSplit input word
  preSplit_noCut := fun _ => True.intro
  preSplit_certified := originalLeafSplit_certified input word
  target branch := word.target (originalLeafSplitEquiv input word branch).1
  trace branch := word.trace (originalLeafSplitEquiv input word branch).1
  tree branch := programs (originalLeafSplitEquiv input word branch)
  tree_certified branch := certified (originalLeafSplitEquiv input word branch)


/-- The new original splitting branches are exactly the old whole-word leaves. -/
def leafProgramWordBranchEquiv (input : QualifiedSourceInput source family d epsilon)
    (word : Word source d)
    (programs : ∀ leaf : Leaf word, OperationTree (word.target leaf.1).incidence
      (Definition73RealAssociatedVariables d (word.target leaf.1).incidence))
    (certified : ∀ leaf, SplitCertified (programs leaf)) :
    (leafProgramWord input word programs certified).preSplit.Branch ≃ Leaf word :=
  originalLeafSplitEquiv input word


/-! The shared structural readers apply to the literal actual programs.
They make no legality, classification or numerical-gain assumption. -/

theorem leaf_program_word_original_cell
    (input : QualifiedSourceInput source family d epsilon) (word : Word source d)
    (programs : ∀ leaf : Leaf word, OperationTree (word.target leaf.1).incidence
      (Definition73RealAssociatedVariables d (word.target leaf.1).incidence))
    (certified : ∀ leaf, SplitCertified (programs leaf))
    (leaf : Leaf (leafProgramWord input word programs certified)) :
    originalCell input (leafProgramWord input word programs certified) leaf =
      originalCell input word (leafProgramWordBranchEquiv input word programs certified leaf.1) ∩
        stageMap (word.trace (leafProgramWordBranchEquiv input word programs certified leaf.1).1)
          input.full ⁻¹' OperationTree.P818.Branch.cells leaf.2 := by
  exact congrArg (fun cell => cell ∩
    stageMap (word.trace (leafProgramWordBranchEquiv input word programs certified leaf.1).1)
      input.full ⁻¹' OperationTree.P818.Branch.cells leaf.2)
    (originalLeafSplit_cells input word leaf.1)

theorem leaf_program_word_source_restriction
    (input : QualifiedSourceInput source family d epsilon) (word : Word source d)
    (programs : ∀ leaf : Leaf word, OperationTree (word.target leaf.1).incidence
      (Definition73RealAssociatedVariables d (word.target leaf.1).incidence))
    (certified : ∀ leaf, SplitCertified (programs leaf))
    (leaf : Leaf (leafProgramWord input word programs certified)) :
    (goodnessContext input (leafProgramWord input word programs certified) leaf).restriction =
      (goodnessContext input word (leafProgramWordBranchEquiv input word programs certified leaf.1)).restriction ∩
        (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv
          ((word.trace (leafProgramWordBranchEquiv input word programs certified leaf.1).1).target_isFull
            input.full)).symm ⁻¹' OperationTree.P818.Branch.cells leaf.2 := by
  let old := leafProgramWordBranchEquiv input word programs certified leaf.1
  let chart := definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv (d := d)
    ((word.trace old.1).target_isFull input.full)
  let stage := stageMap (d := d) (word.trace old.1) input.full
  ext state
  change state ∈ chart '' (stage '' (input.support ∩
      originalCell input (leafProgramWord input word programs certified) leaf)) ↔
    state ∈ chart '' (stage '' (input.support ∩ originalCell input word old)) ∧
      chart.symm state ∈ OperationTree.P818.Branch.cells leaf.2
  constructor
  · rintro ⟨current, ⟨original, ⟨support, member⟩, rfl⟩, rfl⟩
    rw [leaf_program_word_original_cell] at member
    refine ⟨⟨stage original, ⟨original, ⟨support, member.1⟩, rfl⟩, rfl⟩, ?_⟩
    rw [chart.symm_apply_apply]
    (convert member.2 using 1; rfl)
  · rintro ⟨⟨current, ⟨original, ⟨support, member⟩, rfl⟩, rfl⟩, phaseCell⟩
    refine ⟨stage original, ⟨original, ⟨support, ?_⟩, rfl⟩, rfl⟩
    rw [leaf_program_word_original_cell]
    refine ⟨member, ?_⟩
    rw [chart.symm_apply_apply] at phaseCell
    (convert phaseCell using 1; rfl)

theorem leaf_program_word_card (input : QualifiedSourceInput source family d epsilon)
    (word : Word source d)
    (programs : ∀ leaf : Leaf word, OperationTree (word.target leaf.1).incidence
      (Definition73RealAssociatedVariables d (word.target leaf.1).incidence))
    (certified : ∀ leaf, SplitCertified (programs leaf)) :
    Fintype.card (Leaf (leafProgramWord input word programs certified)) =
      ∑ leaf : Leaf word, (programs leaf).subCases := by
  rw [Fintype.card_sigma]
  exact Fintype.sum_equiv (leafProgramWordBranchEquiv input word programs certified)
    (fun branch => Fintype.card ((leafProgramWord input word programs certified).tree branch).Branch)
    (fun leaf => (programs leaf).subCases)
    (fun branch => OperationTree.P818.card_branch _)





end
end Boltzmann.HardSphere.Proposition97Qualified
