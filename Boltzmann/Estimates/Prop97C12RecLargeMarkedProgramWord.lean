module

public import Boltzmann.Estimates.Prop97C12RecLargeFrameWord
public import Boltzmann.Estimates.Prop1217ActualTallyOperationSourceClauses

/-!
# Install the same actual Case B original run into its frame Word

Literal recorded cuts and remainder of the actual selected original run.

The actual selected marked producer constructs T and its decoded original
run P together on the same N. Consume that P once: retain the frame's
original source, target and deletion prefix and install its literal cuts.
The remaining original component stays in the output and arbitrary support
restrictions stay unchanged. The original PLUS input keeps its original
gain scalar; the inherited gain is the existing prefix transport.

This consumer proves neither profile ownership, classification, numerical
gain payment nor a successful Proposition 9.7 Output. A subsequent actual
consumer retains the selected T alongside this P and its actual readback.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Proposition97Qualified

open Classical MeasureTheory Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open Boltzmann.Molecule.RawIncidence.OperationTree.P818
open Boltzmann.Molecule.ActualProfileCutTree.P818
open scoped BigOperators

noncomputable section
attribute [local instance] Classical.propDecidable Classical.decEq

/-- Install the SAME original run in the SAME actual prefix frame. No
selector, new gain factor or additional splitting is introduced. -/
def c12RecLargeMarkedProgramWord (source : InitialGainMolecule) (d : ℕ)
    (N : LabeledMolecule) (trace : ODeletionPrefix source.molecule.data N.data)
    (P : N.data.incidence.proposition1217Run) : Word source d :=
  { c12RecLargeFrameWord source d N trace with
    tree := fun _ => OperationTree.ofCuts N.data.incidence
      (Definition73RealAssociatedVariables d N.data.incidence) (P.steps.map Prod.snd) 0
    tree_certified := fun _ => splitCertified_of_isCuttingSequence _
      (OperationTree.ofCuts_isCuttingSequence _ _ _ _) }

private theorem markedProgramWord_card (source : InitialGainMolecule) (d : ℕ)
    (N : LabeledMolecule) (trace : ODeletionPrefix source.molecule.data N.data)
    (P : N.data.incidence.proposition1217Run) :
    Fintype.card (Leaf (c12RecLargeMarkedProgramWord source d N trace P)) = 1 := by
  rw [Proposition97Blueprint.card_leaf_eq_sum]
  calc
    _ = ∑ _first : (c12RecLargeMarkedProgramWord source d N trace P).preSplit.Branch,
        (1 : ℕ) := by
      apply Finset.sum_congr rfl
      intro first _belongs
      rw [card_branch]
      exact OperationTree.subCases_eq_one_of_isCuttingSequence _
        (OperationTree.ofCuts_isCuttingSequence _ _ _ _)
    _ = 1 := by
      rw [Finset.sum_const, Finset.card_univ, card_branch]
      rfl

private theorem markedProgramWord_run (source : InitialGainMolecule) (d : ℕ)
    (N : LabeledMolecule) (trace : ODeletionPrefix source.molecule.data N.data)
    (P : N.data.incidence.proposition1217Run) (start : P.start = Finset.univ)
    (leaf : Leaf (c12RecLargeMarkedProgramWord source d N trace P))
    (restriction : Set (Definition73RealAssociatedVariables d N.data.incidence)) :
    let state : OperationTree.State N.data.incidence
        (Definition73RealAssociatedVariables d N.data.incidence) :=
      ⟨CutMolecule.optional (CutComponent.remainderOf N.data.incidence Finset.univ), restriction⟩
    leaf.2.Legal state ∧
      leaf.2.run state =
        ⟨P.steps.map (fun sa => (CutComponent.remainderOf N.data.incidence sa.1).piece sa.2) ++
          CutMolecule.optional (CutComponent.remainderOf N.data.incidence P.remaining),
          restriction⟩ := by
  let V := Definition73RealAssociatedVariables d N.data.incidence
  let tree := OperationTree.ofCuts N.data.incidence V (P.steps.map Prod.snd) 0
  let canonical := OperationTree.branchOfCuts N.data.incidence V (P.steps.map Prod.snd) 0
  have cutting : tree.IsCuttingSequence := OperationTree.ofCuts_isCuttingSequence _ _ _ _
  have branchSame : leaf.2 = canonical :=
    (eq_cuttingBranch tree cutting leaf.2).trans
      (eq_cuttingBranch tree cutting canonical).symm
  obtain ⟨_cutting, _oneCase, legal, same⟩ :=
    q1217_actual_run_operation V P restriction
  rw [start] at legal same
  change leaf.2.Legal
      ⟨CutMolecule.optional (CutComponent.remainderOf N.data.incidence Finset.univ), restriction⟩ ∧
    leaf.2.run
      ⟨CutMolecule.optional (CutComponent.remainderOf N.data.incidence Finset.univ), restriction⟩ = _
  rw [branchSame]
  exact ⟨legal, same⟩

private theorem markedProgramWord_cell (source : InitialGainMolecule) (d : ℕ)
    (N : LabeledMolecule) (trace : ODeletionPrefix source.molecule.data N.data)
    (P : N.data.incidence.proposition1217Run) {family : Family} {epsilon : ℝ}
    (input : QualifiedSourceInput source family d epsilon)
    (leaf : Leaf (c12RecLargeMarkedProgramWord source d N trace P)) :
    originalCell input (c12RecLargeMarkedProgramWord source d N trace P) leaf = Set.univ := by
  let V := Definition73RealAssociatedVariables d N.data.incidence
  let tree := OperationTree.ofCuts N.data.incidence V (P.steps.map Prod.snd) 0
  have cutting : tree.IsCuttingSequence := OperationTree.ofCuts_isCuttingSequence _ _ _ _
  have before : OperationTree.P818.Branch.cells leaf.1 = Set.univ := by
    cases leaf.1
    rfl
  have after : OperationTree.P818.Branch.cells leaf.2 = Set.univ := by
    rw [eq_cuttingBranch tree cutting leaf.2]
    exact cells_cuttingBranch tree cutting
  change OperationTree.P818.Branch.cells leaf.1 ∩
      stageMap trace input.full ⁻¹' OperationTree.P818.Branch.cells leaf.2 = Set.univ
  dsimp only [c12RecLargeMarkedProgramWord, c12RecLargeFrameWord] at before after ⊢
  rw [before, after]
  simp only [Set.preimage_univ, Set.inter_univ]

/-- The SAME selected P gives one literal legal Word. Its actual target,
prefix and inherited gain are retained, every arbitrary restriction is
unchanged, and its optional original complement remains in the output.
`start` is the selected original producer's structural field. No profile,
owner, rate, output budget or support measurability is a premise. -/
theorem c12_recLarge_marked_program_word_readback
    (source : InitialGainMolecule) (d : ℕ) (N : LabeledMolecule)
    (trace : ODeletionPrefix source.molecule.data N.data)
    (P : N.data.incidence.proposition1217Run) (start : P.start = Finset.univ) :
    let word := c12RecLargeMarkedProgramWord source d N trace P
    Fintype.card (Leaf word) = 1 ∧
    ∀ leaf : Leaf word,
      word.target leaf.1 = N.data ∧ word.trace leaf.1 = trace ∧
      inheritedGain word leaf = q1218ActualInitialGain trace source.gain ∧
      outputMolecule word leaf =
        P.steps.map (fun sa => (CutComponent.remainderOf N.data.incidence sa.1).piece sa.2) ++
          CutMolecule.optional (CutComponent.remainderOf N.data.incidence P.remaining) ∧
      (∀ restriction : Set (Definition73RealAssociatedVariables d N.data.incidence),
        let state : OperationTree.State N.data.incidence
            (Definition73RealAssociatedVariables d N.data.incidence) :=
          ⟨CutMolecule.optional (CutComponent.remainderOf N.data.incidence Finset.univ), restriction⟩
        leaf.2.Legal state ∧
          leaf.2.run state =
            ⟨P.steps.map (fun sa => (CutComponent.remainderOf N.data.incidence sa.1).piece sa.2) ++
              CutMolecule.optional (CutComponent.remainderOf N.data.incidence P.remaining),
              restriction⟩) ∧
      (∀ {family : Family} {epsilon : ℝ}
          (input : QualifiedSourceInput source family d epsilon),
        originalCell input word leaf = Set.univ ∧
          input.support ∩ originalCell input word leaf = input.support) := by
  intro word
  refine ⟨markedProgramWord_card source d N trace P, ?_⟩
  intro leaf
  refine ⟨rfl, rfl, rfl, ?_, ?_, ?_⟩
  · have actual := markedProgramWord_run source d N trace P start leaf Set.univ
    exact congrArg OperationTree.State.molecule actual.2
  · intro restriction
    exact markedProgramWord_run source d N trace P start leaf restriction
  · intro family epsilon input
    have cell := markedProgramWord_cell source d N trace P input leaf
    refine ⟨cell, ?_⟩
    rw [cell, Set.inter_univ]

end

end Boltzmann.HardSphere.Proposition97Qualified
