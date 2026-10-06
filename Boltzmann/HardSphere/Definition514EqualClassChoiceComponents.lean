module

public import Boltzmann.HardSphere.Definition514MarkedComponentInverseAssembly
public import Boltzmann.HardSphere.Definition514InputProductFactorization

/-!
# Actual component isomorphisms extracted from equal forward class choices

Definition 3.3, printed pp. 26--27, preserves the complete molecule structure
and root labels. The decomposition preceding (5.58) and the independent
classes in (5.61), printed pp. 52--53, keep the retained marking and index
single components by their literal original root labels.

Equality in the existing forward-choice carrier gives an identity-valued
bijection of the discarded root labels. Quotient exactness supplies an
actual marked isomorphism of the retained representatives and actual
isomorphisms of the normalized single representatives. The latter are
unnormalized using the derived equality of the original root labels, not by
identifying the normalized label `1` with either original label.

The resulting family consists of isomorphisms of the original canonical
parts, including their linewise previous-label marking. No ambient
isomorphism, all-label preservation, or initial-link coverage is assumed or
concluded. In particular, global gluing still needs its separate original
initial-link coverage hypotheses; quotient equality does not supply them.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule
open Definition514MarkedExactFAtRootIso

noncomputable section

variable {parameters : Definition57Parameters} {ell : ℕ} {Q : Finset ℕ}

private def equalChoiceDiscardedLabelEquiv
    (first second : Definition514Equation561IndependentClassChoice parameters ell Q)
    (equal : first = second) :
    {label : ℕ // label ∈ Q \ first.retainedRootLabels} ≃
      {label : ℕ // label ∈ Q \ second.retainedRootLabels} where
  toFun label := ⟨label.1, by
    have roots := congrArg
      (fun choice : Definition514Equation561IndependentClassChoice parameters ell Q =>
        choice.retainedRootLabels) equal
    rw [← roots]
    exact label.2⟩
  invFun label := ⟨label.1, by
    have roots := congrArg
      (fun choice : Definition514Equation561IndependentClassChoice parameters ell Q =>
        choice.retainedRootLabels) equal
    rw [roots]
    exact label.2⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext rfl

private theorem equalChoice_singleClasses
    {first second : Definition514Equation561IndependentClassChoice parameters ell Q}
    (equal : first = second)
    (firstIndex : {label : ℕ // label ∈ Q \ first.retainedRootLabels})
    (secondIndex : {label : ℕ // label ∈ Q \ second.retainedRootLabels})
    (sameLabel : firstIndex.1 = secondIndex.1) :
    first.singleClasses firstIndex = second.singleClasses secondIndex := by
  cases equal
  have indices : firstIndex = secondIndex := Subtype.ext sameLabel
  rw [indices]

variable (source target : Definition514MarkedExactFAtRoot parameters ell Q)
    (equal : definition514Equation561ForwardClassChoice source =
      definition514Equation561ForwardClassChoice target)

/-- The actual single-root carriers correspond by the same literal label,
with complement membership derived from equality of the retained root sets. -/
def definition514EqualForwardClassChoiceSingleRootEquiv :
    Definition514SingleRoot source.molecule source.previousLabels ≃
      Definition514SingleRoot target.molecule target.previousLabels :=
  (definition514Equation561ForwardDiscardedRootEquiv source).trans
    ((equalChoiceDiscardedLabelEquiv
      (definition514Equation561ForwardClassChoice source)
      (definition514Equation561ForwardClassChoice target) equal).trans
        (definition514Equation561ForwardDiscardedRootEquiv target).symm)

/-- The single-root equivalence preserves the original natural root label,
not merely the normalized one-root label. -/
theorem definition514EqualForwardClassChoiceSingleRootEquiv_label
    (root : Definition514SingleRoot source.molecule source.previousLabels) :
    target.molecule.1.labels
        (definition514EqualForwardClassChoiceSingleRootEquiv source target equal root).1 =
      source.molecule.1.labels root.1 := by
  let label := equalChoiceDiscardedLabelEquiv
    (definition514Equation561ForwardClassChoice source)
    (definition514Equation561ForwardClassChoice target) equal
    (definition514Equation561ForwardDiscardedRootEquiv source root)
  exact congrArg Subtype.val
    ((definition514Equation561ForwardDiscardedRootEquiv target).apply_symm_apply label)

/-- The retained slot stays retained, and every actual single slot is sent
to the actual single slot with the same original root label. -/
def definition514EqualForwardClassChoiceComponentEquiv :
    Option (Definition514SingleRoot source.molecule source.previousLabels) ≃
      Option (Definition514SingleRoot target.molecule target.previousLabels) :=
  Equiv.optionCongr
    (definition514EqualForwardClassChoiceSingleRootEquiv source target equal)

private def equalChoiceRetainedIso :
    Definition514AnyRootMarkedExactFIso
      (canonicalRetainedAnyRootMarkedExactF source)
      (canonicalRetainedAnyRootMarkedExactF target) := by
  have classes :
      definition514AnyRootMarkedExactFClass parameters ell
          (canonicalRetainedAnyRootMarkedExactF source) =
        definition514AnyRootMarkedExactFClass parameters ell
          (canonicalRetainedAnyRootMarkedExactF target) :=
    congrArg
      (fun choice : Definition514Equation561IndependentClassChoice parameters ell Q =>
        choice.retainedClass) equal
  exact Classical.choice (Quotient.exact classes)

private def equalChoiceNormalizedSingleIso
    (root : Definition514SingleRoot source.molecule source.previousLabels) :
    LabeledMoleculeIso
      (definition514NormalizedSingleComponent source.molecule source.previousLabels root)
      (definition514NormalizedSingleComponent target.molecule target.previousLabels
        (definition514EqualForwardClassChoiceSingleRootEquiv source target equal root)) := by
  have sameLabel :
      (definition514Equation561ForwardDiscardedRootEquiv source root).1 =
        (definition514Equation561ForwardDiscardedRootEquiv target
          (definition514EqualForwardClassChoiceSingleRootEquiv source target equal root)).1 :=
    (definition514EqualForwardClassChoiceSingleRootEquiv_label source target equal root).symm
  have classes := equalChoice_singleClasses equal
    (definition514Equation561ForwardDiscardedRootEquiv source root)
    (definition514Equation561ForwardDiscardedRootEquiv target
      (definition514EqualForwardClassChoiceSingleRootEquiv source target equal root)) sameLabel
  rw [definition514Equation561ForwardClassChoice_singleClass,
    definition514Equation561ForwardClassChoice_singleClass] at classes
  exact Classical.choice ((definition511FClass_eq_iff parameters ell 1
    (definition514NormalizedSingleComponentExactT source.molecule source.previousLabels root)
    (definition514NormalizedSingleComponentExactT target.molecule target.previousLabels
      (definition514EqualForwardClassChoiceSingleRootEquiv source target equal root))).mp classes)

/-- Equality of the actual forward choices yields full local molecule
isomorphisms of the original retained and inherited-label single parts. -/
def definition514EqualForwardClassChoiceComponentIso
    (part : Option (Definition514SingleRoot source.molecule source.previousLabels)) :
    LabeledMoleculeIso
      (definition514ComponentPart source.molecule source.previousLabels part)
      (definition514ComponentPart target.molecule target.previousLabels
        (definition514EqualForwardClassChoiceComponentEquiv source target equal part)) := by
  cases part with
  | none => exact (equalChoiceRetainedIso source target equal).moleculeIso
  | some root =>
    let iso := equalChoiceNormalizedSingleIso source target equal root
    refine { dataIso := iso.dataIso, rootLabel_map := ?_ }
    intro line hroot
    have normalized := iso.rootLabel_map line hroot
    change
      Equiv.swap
          (target.molecule.1.labels
            (definition514EqualForwardClassChoiceSingleRootEquiv source target equal root).1) 1
          ((definition514SingleComponent target.molecule target.previousLabels
            (definition514EqualForwardClassChoiceSingleRootEquiv source target equal root)).labels
              (iso.dataIso.incidenceIso.lineEquiv line)) =
        Equiv.swap (source.molecule.1.labels root.1) 1
          ((definition514SingleComponent source.molecule source.previousLabels root).labels line)
      at normalized
    rw [definition514EqualForwardClassChoiceSingleRootEquiv_label source target equal root]
      at normalized
    exact (Equiv.swap (source.molecule.1.labels root.1) 1).injective normalized

/-- The very same chosen local isomorphisms preserve the actual original
previous-label marking. On single parts both membership assertions are
false by the genuine discarded-component characterization. -/
theorem definition514EqualForwardClassChoiceComponentIso_previous_mem
    (part : Option (Definition514SingleRoot source.molecule source.previousLabels))
    (line : (definition514ComponentPart source.molecule source.previousLabels part
      ).data.incidence.Line) :
    (definition514ComponentPart target.molecule target.previousLabels
        (definition514EqualForwardClassChoiceComponentEquiv source target equal part)).labels
          ((definition514EqualForwardClassChoiceComponentIso source target equal part
            ).dataIso.incidenceIso.lineEquiv line) ∈ target.previousLabels ↔
      (definition514ComponentPart source.molecule source.previousLabels part).labels line ∈
        source.previousLabels := by
  cases part with
  | none => exact (equalChoiceRetainedIso source target equal).previous_mem_map line
  | some root =>
    have sourceAbsent := definition514SingleComponent_label_not_mem_previous
      source.molecule source.previousLabels root line
    have targetAbsent := definition514SingleComponent_label_not_mem_previous
      target.molecule target.previousLabels
      (definition514EqualForwardClassChoiceSingleRootEquiv source target equal root)
      ((definition514EqualForwardClassChoiceComponentIso source target equal (some root)
        ).dataIso.incidenceIso.lineEquiv line)
    exact ⟨fun member => (targetAbsent member).elim,
      fun member => (sourceAbsent member).elim⟩

end

end Boltzmann.HardSphere
