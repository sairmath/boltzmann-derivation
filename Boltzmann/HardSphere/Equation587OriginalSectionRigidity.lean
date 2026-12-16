module

public import Boltzmann.HardSphere.Equation587OriginalClassSections
public import Boltzmann.HardSphere.Proposition512Equation537Definition511TailResidualFaithfulnessProved

/-!
# Original regular representative sections have no hidden line action

Use the existing complete-component rigidity theorem, with the regular
Definition-5.7 rooted-component clause. A root-label isomorphism between
two representatives chosen by the SAME original quotient section fixes
every particle label. No normalization, quotient by glued outputs or
assumption about an automorphism group is added.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Equation587OriginalSectionRigidity
open Boltzmann.Molecule Equation587OriginalClassSections
noncomputable section

/-- The original regular rooted-component clause gives line rigidity by
the already proved propagation across complete components. -/
theorem regular_line_fixed {caps : Definition57Parameters} {layer : ℕ} {roots : Finset ℕ}
    (representative : Definition57ExactFAtRoot caps layer roots)
    (iso : LabeledMoleculeIso representative.1 representative.1)
    (line : representative.1.data.incidence.Line) :
    iso.dataIso.incidenceIso.lineEquiv line = line := by
  obtain ⟨root, isRoot, sameComponent⟩ :=
    representative.2.1.2.2.2.1 (definition57ExactComponentOfLine representative.1 line)
  exact fixedLineActionPropagatesAcrossExactComponent representative.1 iso.dataIso root line
    (representative.1.labels.injective (iso.rootLabel_map root isRoot)) sameComponent

/-- Two values of the same original quotient section that are root-label
isomorphic have the same class, and their isomorphism preserves ALL labels. -/
theorem chosen_labels_fixed {caps : Definition57Parameters} {layer : ℕ} {roots : Finset ℕ}
    (selector : RepresentativeSection caps layer roots)
    (first second : Definition511FAtRoot caps layer roots)
    (iso : LabeledMoleculeIso (selector.choose first).1 (selector.choose second).1) :
    first = second ∧ ∀ line,
      (selector.choose second).1.labels (iso.dataIso.incidenceIso.lineEquiv line) =
        (selector.choose first).1.labels line := by
  have equalClasses : definition511FAtRootClass caps layer roots (selector.choose first) =
      definition511FAtRootClass caps layer roots (selector.choose second) := Quotient.sound ⟨iso⟩
  have same : first = second := (selector.class_choose first).symm.trans
    (equalClasses.trans (selector.class_choose second))
  subst second
  exact ⟨rfl, fun line => congrArg (selector.choose first).1.labels
    (regular_line_fixed (selector.choose first) iso line)⟩

/-- Even when the incoming root-set parameters differ syntactically, a
root-label isomorphism derives their equality before applying section
rigidity. The conclusion preserves the original numerical line labels. -/
theorem chosen_labels_fixed_across_roots
    {caps : Definition57Parameters} {layer : ℕ}
    (selectors : ∀ roots, RepresentativeSection caps layer roots)
    {firstRoots secondRoots : Finset ℕ}
    (first : Definition511FAtRoot caps layer firstRoots)
    (second : Definition511FAtRoot caps layer secondRoots)
    (iso : LabeledMoleculeIso ((selectors firstRoots).choose first).1
      ((selectors secondRoots).choose second).1) :
    ∀ line, ((selectors secondRoots).choose second).1.labels
      (iso.dataIso.incidenceIso.lineEquiv line) =
        ((selectors firstRoots).choose first).1.labels line := by
  have same : firstRoots = secondRoots :=
    (definition57ExactFAtRoot_rootLabelSet_eq ((selectors firstRoots).choose first)).symm.trans
      ((rootLabelSet_eq_of_labeledMoleculeIso iso).trans
        (definition57ExactFAtRoot_rootLabelSet_eq ((selectors secondRoots).choose second)))
  subst secondRoots
  exact (chosen_labels_fixed (selectors firstRoots) first second iso).2

end
end Boltzmann.HardSphere.Equation587OriginalSectionRigidity
