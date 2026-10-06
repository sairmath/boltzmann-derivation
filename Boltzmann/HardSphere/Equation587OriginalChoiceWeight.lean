module

public import Boltzmann.HardSphere.Equation587OriginalChoiceCoordinates
public import Boltzmann.HardSphere.Section5GeometricSourceAEPropagation

/-!
# Actual mixed source-step transport for original recursive choices

Use the same complete molecule isomorphism and the actual current/previous
label correspondences of the recursive source map. The joint prior remains
an arbitrary complete function, and one output conull set covers all such
priors and one-particle factors.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Equation587OriginalChoiceWeight
open Classical Boltzmann.Molecule MeasureTheory
open Equation587OriginalClassSections Equation587OriginalRootRelabeling
open Equation587OriginalChoiceNaturality Equation587OriginalChoiceCoordinates
noncomputable section

variable {caps : Definition57Parameters} {layer : ℕ} {roots targetRoots : Finset ℕ}
  (first : RepresentativeSection caps layer roots) (second : RepresentativeSection caps layer targetRoots)
  (names : {label : ℕ // label ∈ roots} ≃ {label : ℕ // label ∈ targetRoots})
  (choice : Choice first)


private def physicalIso : PhysicalLabeledMoleculeIso (((first.choose choice.1).1).postcomposeLabels (choicePermutation first second names choice)) ((second.choose (rootChoiceEquiv first second names choice).1).1) where
  dataIso := choiceDataIso first second names choice
  label_map line := (choicePermutation_label first second names choice line).symm

private theorem renamed_included : ((choiceLiteralEquiv second (rootChoiceEquiv first second names choice)).2.1) ⊆ (((first.choose choice.1).1).postcomposeLabels (choicePermutation first second names choice)).labels.labelSet := by
  have included := (choiceLiteralEquiv second (rootChoiceEquiv first second names choice)).2.2.1
  exact (physicalIso first second names choice).labelSet_eq ▸ included

private theorem renamed_roots : (((first.choose choice.1).1).postcomposeLabels (choicePermutation first second names choice)).labels.rootLabelSet (((first.choose choice.1).1).postcomposeLabels (choicePermutation first second names choice)).data.layers = targetRoots :=
  (physicalIso first second names choice).rootLabelSet_eq.symm.trans
    (definition57ExactFAtRoot_rootLabelSet_eq (second.choose (rootChoiceEquiv first second names choice).1))

private theorem selectedLines : (((first.choose choice.1).1).postcomposeLabels (choicePermutation first second names choice)).labels.linesLabeledBy ((choiceLiteralEquiv second (rootChoiceEquiv first second names choice)).2.1) = ((first.choose choice.1).1).labels.linesLabeledBy ((choiceLiteralEquiv first choice).2.1) := by
  have membership (label : ℕ) : (choicePermutation first second names choice) label ∈ ((choiceLiteralEquiv second (rootChoiceEquiv first second names choice)).2.1) ↔ label ∈ ((choiceLiteralEquiv first choice).2.1) := by
    constructor
    · intro belongs
      have imageMem : (choicePermutation first second names choice) label ∈ ((choiceLiteralEquiv first choice).2.1).image (choicePermutation first second names choice) :=
        Eq.mp (congrArg (fun previous : Finset ℕ => (choicePermutation first second names choice) label ∈ previous)
          (choicePreviousImage first second names choice).symm) belongs
      obtain ⟨old, oldMem, equal⟩ := Finset.mem_image.mp imageMem
      exact (choicePermutation first second names choice).injective equal ▸ oldMem
    · intro belongs
      exact Eq.mp (congrArg (fun previous : Finset ℕ => (choicePermutation first second names choice) label ∈ previous)
        (choicePreviousImage first second names choice)) (Finset.mem_image.mpr ⟨label, belongs, rfl⟩)
  apply Finset.ext
  intro line
  exact ((((first.choose choice.1).1).postcomposeLabels (choicePermutation first second names choice)).labels.mem_linesLabeledBy ((choiceLiteralEquiv second (rootChoiceEquiv first second names choice)).2.1) line).trans
    ((membership (((first.choose choice.1).1).labels line)).trans (((first.choose choice.1).1).labels.mem_linesLabeledBy ((choiceLiteralEquiv first choice).2.1) line).symm)

private theorem previous_read {d : ℕ} (phases : LabelConfiguration d ((choiceLiteralEquiv second (rootChoiceEquiv first second names choice)).2.1)) :
    Section5MarkedCoordinateRelabeling.previousConfiguration ((first.choose choice.1).1) (((first.choose choice.1).1).postcomposeLabels (choicePermutation first second names choice)).labels ((choiceLiteralEquiv first choice).2.1) ((choiceLiteralEquiv second (rootChoiceEquiv first second names choice)).2.1)
        (choiceLiteralEquiv first choice).2.2.1 (renamed_included first second names choice)
        (selectedLines first second names choice) phases = pullback (choicePreviousEquiv first second names choice) phases := by
  funext label
  apply congrArg phases
  apply Subtype.ext
  change (choicePermutation first second names choice) (((first.choose choice.1).1).labels
    (((((first.choose choice.1).1).labels.linesLabeledByEquiv ((choiceLiteralEquiv first choice).2.1) (choiceLiteralEquiv first choice).2.2.1).symm label).1)) =
      (choicePermutation first second names choice) label.1
  exact congrArg (choicePermutation first second names choice)
    (((first.choose choice.1).1).labels.linesLabeledByEquiv_symm_label ((choiceLiteralEquiv first choice).2.1) (choiceLiteralEquiv first choice).2.2.1 label)

private theorem root_read {d : ℕ} (phases : LabelConfiguration d targetRoots) :
    rootConfigurationFromLabels ((first.choose choice.1).1) (definition57ExactFAtRoot_rootLabelSet_eq (first.choose choice.1))
        (pullback names phases) =
      rootConfigurationFromLabels (((first.choose choice.1).1).postcomposeLabels (choicePermutation first second names choice)) (renamed_roots first second names choice) phases := by
  funext line
  apply congrArg phases
  apply Subtype.ext
  have belongs : ((first.choose choice.1).1).labels line.1 ∈ roots :=
    Eq.mp (congrArg (fun carrier : Finset ℕ => ((first.choose choice.1).1).labels line.1 ∈ carrier)
      (definition57ExactFAtRoot_rootLabelSet_eq (first.choose choice.1)))
      ((((first.choose choice.1).1).labels.mem_rootLabelSet ((first.choose choice.1).1).data.layers _).mpr ⟨line.1, line.2, rfl⟩)
  let label : {label : ℕ // label ∈ roots} := ⟨((first.choose choice.1).1).labels line.1, belongs⟩
  change (names label).1 = (choicePermutation first second names choice) label.1
  exact (rootPermutation_apply names label).symm.trans
    (choicePermutation_rootLabel first second names choice line.1 line.2).symm

private theorem step_relabel (deleted : AllODeletedCMolecule ((first.choose choice.1).1).data)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
    (factor : PhasePoint d → ℝ) (prior : LabelConfiguration d ((choiceLiteralEquiv first choice).2.1) → ℝ)
    (phases : LabelConfiguration d targetRoots) :
    Section5GeometricMixedSourceWeight.sourceStep (((first.choose choice.1).1).postcomposeLabels (choicePermutation first second names choice)) deleted ((choiceLiteralEquiv second (rootChoiceEquiv first second names choice)).2.1) targetRoots
        (renamed_included first second names choice) (renamed_roots first second names choice)
        hd positive tau factor (prior ∘ pullback (choicePreviousEquiv first second names choice)) phases =
      Section5GeometricMixedSourceWeight.sourceStep ((first.choose choice.1).1) deleted ((choiceLiteralEquiv first choice).2.1) roots
        (choiceLiteralEquiv first choice).2.2.1 (definition57ExactFAtRoot_rootLabelSet_eq (first.choose choice.1))
        hd positive tau factor prior (pullback names phases) := by
  have input := Section5MarkedCoordinateRelabeling.sourceInput_relabel ((first.choose choice.1).1) (((first.choose choice.1).1).postcomposeLabels (choicePermutation first second names choice)).labels ((choiceLiteralEquiv first choice).2.1) ((choiceLiteralEquiv second (rootChoiceEquiv first second names choice)).2.1)
    (choiceLiteralEquiv first choice).2.2.1 (renamed_included first second names choice)
    (selectedLines first second names choice) factor prior
  have priorEq : (prior ∘ Section5MarkedCoordinateRelabeling.previousConfiguration ((first.choose choice.1).1) (((first.choose choice.1).1).postcomposeLabels (choicePermutation first second names choice)).labels ((choiceLiteralEquiv first choice).2.1) ((choiceLiteralEquiv second (rootChoiceEquiv first second names choice)).2.1)
      (choiceLiteralEquiv first choice).2.2.1 (renamed_included first second names choice)
      (selectedLines first second names choice)) = prior ∘ pullback (choicePreviousEquiv first second names choice) := by
    funext previous
    exact congrArg prior (previous_read first second names choice previous)
  have inputEq := (congrArg
    (Section5GeometricCSourceWeight.sourceInput (((first.choose choice.1).1).postcomposeLabels (choicePermutation first second names choice)) ((choiceLiteralEquiv second (rootChoiceEquiv first second names choice)).2.1) (renamed_included first second names choice) factor)
      priorEq).symm.trans input
  unfold Section5GeometricMixedSourceWeight.sourceStep
  rw [inputEq, root_read first second names choice phases]
  rfl

/-- Actual original mixed source-step naturality. ONE target-root conull
set covers ALL complete prior functions and one-particle factors. Both
actual deletion choices, original nonroot volume and epsilon factor remain. -/
theorem ae_sourceStep
    (sourceDeleted : AllODeletedCMolecule ((first.choose choice.1).1).data)
    (targetDeleted : AllODeletedCMolecule ((second.choose (rootChoiceEquiv first second names choice).1).1).data)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth) :
    ∀ᵐ phases : LabelConfiguration d targetRoots ∂volume,
      ∀ (factor : PhasePoint d → ℝ) (prior : LabelConfiguration d ((choiceLiteralEquiv first choice).2.1) → ℝ),
        Section5GeometricMixedSourceWeight.sourceStep ((second.choose (rootChoiceEquiv first second names choice).1).1) targetDeleted ((choiceLiteralEquiv second (rootChoiceEquiv first second names choice)).2.1) targetRoots
            (choiceLiteralEquiv second (rootChoiceEquiv first second names choice)).2.2.1
            (definition57ExactFAtRoot_rootLabelSet_eq (second.choose (rootChoiceEquiv first second names choice).1))
            hd positive tau factor (prior ∘ pullback (choicePreviousEquiv first second names choice)) phases =
          Section5GeometricMixedSourceWeight.sourceStep ((first.choose choice.1).1) sourceDeleted ((choiceLiteralEquiv first choice).2.1) roots
            (choiceLiteralEquiv first choice).2.2.1
            (definition57ExactFAtRoot_rootLabelSet_eq (first.choose choice.1))
            hd positive tau factor prior (pullback names phases) := by
  filter_upwards [Section5GeometricMixedSourceWeight.ae_sourceStep_physicalIso
    (physicalIso first second names choice) sourceDeleted targetDeleted ((choiceLiteralEquiv second (rootChoiceEquiv first second names choice)).2.1) targetRoots
    (renamed_included first second names choice) (choiceLiteralEquiv second (rootChoiceEquiv first second names choice)).2.2.1
    (renamed_roots first second names choice) (definition57ExactFAtRoot_rootLabelSet_eq (second.choose (rootChoiceEquiv first second names choice).1))
    hd positive tau] with phases equal
  intro factor prior
  exact (equal factor (prior ∘ pullback (choicePreviousEquiv first second names choice))).symm.trans
    (step_relabel first second names choice sourceDeleted hd positive tau factor prior phases)

end
end Boltzmann.HardSphere.Equation587OriginalChoiceWeight
