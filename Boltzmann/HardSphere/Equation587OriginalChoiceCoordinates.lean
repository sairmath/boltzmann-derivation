module

public import Boltzmann.HardSphere.Equation587OriginalChoiceNaturality
public import Boltzmann.HardSphere.Section5MarkedCoordinateRelabeling

/-!
# Actual boundary coordinates of recursive original source-choice changes

The full physical-label permutation constructed from the chosen molecule
isomorphism restricts to the specified current-root correspondence. The
incoming correspondence is the same physical map on the selected lines.
These coordinates retain the original product volumes.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Equation587OriginalChoiceCoordinates
open Classical Boltzmann.Molecule MeasureTheory
open Equation587OriginalClassSections Equation587OriginalRootRelabeling
open Equation587OriginalChoiceNaturality
noncomputable section

private def dataIsoOfEq {source target : MoleculeData} (same : source = target) :
    MoleculeDataIso source target := by
  cases same
  exact MoleculeDataIso.refl source

private theorem cast_rootLabel {caps : Definition57Parameters} {layer : ℕ} {roots : Finset ℕ}
    (selector : RepresentativeSection caps layer roots)
    {first second : Definition511FAtRoot caps layer roots} (same : first = second)
    (sigma : Equiv.Perm ℕ) {target : LabeledMolecule}
    (iso : LabeledMoleculeIso ((selector.choose second).1.postcomposeLabels sigma) target)
    (line : (selector.choose first).1.data.incidence.Line)
    (root : (selector.choose first).1.data.layers.IsRootLine line) :
    target.labels (((dataIsoOfEq (congrArg (fun c => (selector.choose c).1.data) same)).trans iso.dataIso).incidenceIso.lineEquiv line) =
      sigma ((selector.choose first).1.labels line) := by
  cases same
  exact iso.rootLabel_map line root

variable {caps : Definition57Parameters} {layer : ℕ} {roots targetRoots : Finset ℕ}
  (first : RepresentativeSection caps layer roots) (second : RepresentativeSection caps layer targetRoots)
  (names : {label : ℕ // label ∈ roots} ≃ {label : ℕ // label ∈ targetRoots})
  (choice : Choice first)

/-- The complete chosen molecule map agrees with the specified current
root-label correspondence; the dependent class casts do not change labels. -/
theorem choice_rootLabel (line : (first.choose choice.1).1.data.incidence.Line)
    (root : (first.choose choice.1).1.data.layers.IsRootLine line) :
    (second.choose (rootChoiceEquiv first second names choice).1).1.labels
        ((choiceDataIso first second names choice).incidenceIso.lineEquiv line) =
      rootPermutation names ((first.choose choice.1).1.labels line) :=
  cast_rootLabel first ((rootClassEquiv names).symm_apply_apply choice.1).symm (rootPermutation names)
    (sectionPieceIso (relabeledSection first (rootPermutation names) (rootPermutation_image names))
      second (rootClassEquiv names choice.1)) line root

/-- The full physical-label permutation has exactly the required action
on each actual current-root line. -/
theorem choicePermutation_rootLabel (line : (first.choose choice.1).1.data.incidence.Line)
    (root : (first.choose choice.1).1.data.layers.IsRootLine line) :
    choicePermutation first second names choice ((first.choose choice.1).1.labels line) =
      rootPermutation names ((first.choose choice.1).1.labels line) :=
  (choicePermutation_label first second names choice line).trans
    (choice_rootLabel first second names choice line root)

/-- Pull back the actual phase coordinates along a specified label bijection. -/
def pullback {oldRoot newRoot : Finset ℕ}
    (labels : {label : ℕ // label ∈ oldRoot} ≃ {label : ℕ // label ∈ newRoot})
    {d : ℕ} (phases : LabelConfiguration d newRoot) : LabelConfiguration d oldRoot :=
  phases ∘ labels

/-- Every such finite-label coordinate change preserves the original
product volume, with its actual labels rather than a cardinality cast. -/
theorem pullback_preserving {oldRoot newRoot : Finset ℕ}
    (labels : {label : ℕ // label ∈ oldRoot} ≃ {label : ℕ // label ∈ newRoot}) (d : ℕ) :
    MeasurePreserving (pullback labels (d := d)) volume volume := by
  let chart := MeasurableEquiv.piCongrLeft (fun _ : {label : ℕ // label ∈ oldRoot} => PhasePoint d) labels.symm
  have preserving : MeasurePreserving chart volume volume :=
    volume_measurePreserving_piCongrLeft (fun _ : {label : ℕ // label ∈ oldRoot} => PhasePoint d) labels.symm
  convert preserving using 1
  funext phases label
  have read := MeasurableEquiv.piCongrLeft_apply_apply
    (β := fun _ : {label : ℕ // label ∈ oldRoot} => PhasePoint d) labels.symm phases (labels label)
  rw [Equiv.symm_apply_apply] at read
  exact read.symm

end
end Boltzmann.HardSphere.Equation587OriginalChoiceCoordinates
