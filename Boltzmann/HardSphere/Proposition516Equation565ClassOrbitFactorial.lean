module

public import Boltzmann.HardSphere.Remark513Definition511Average
public import Boltzmann.Molecule.Remark513NormalizedOrbit

/-!
# Per-class orbit factor in equations (5.65)--(5.66)

The label regrouping in Proposition 5.16 replaces a sum over all normalized
label assignments of one fixed molecule carrier by the corresponding
Definition-5.11 class average multiplied by the factorial number of non-root
assignments.  The repository already constructs both sides and proves the
quotient descent of the average.  This file joins those exact interfaces.

The result is valid for every physically invariant raw term and every exact
regular Definition-5.7 representative.  It is the per-class identity used
in both (5.65) and (5.66).  It does not yet enumerate disjoint allocations
of an ambient non-root label set among components, multiply the identities
over a component family, or prove (5.61).
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule
open scoped BigOperators

noncomputable section

/-- The sum over the exact normalized fixed-carrier labeling family is the
non-root factorial times the descended Definition-5.11 class average.  This
is the precise per-class factorial extraction in (5.65)--(5.66). -/
theorem proposition516Equation565_normalizedLabelingFamily_sum_eq_factorial_mul_classAverage
    (parameters : Definition57Parameters) (ell s : ℕ)
    (rawTerm : LabeledMolecule → ℝ)
    (rawInvariant : Remark513PhysicalInvariant rawTerm)
    (M : Definition57ExactF parameters ell s) :
    (∑ labels : Remark513FixedCarrierLabelingFamily
        (definition57ExactFRemark513NormalizedRepresentative
          parameters ell s M).1,
      rawTerm (labels.toLabeledMolecule
        (definition57ExactFRemark513NormalizedRepresentative
          parameters ell s M).1)) =
      (M.1.data.layers.nonrootLineNumber.factorial : ℝ) *
        definition511FRemark513Average parameters ell s rawTerm rawInvariant
          (definition511FClass parameters ell s M) := by
  rw [definition511FRemark513Average_class]
  rw [← remark513FixedCarrierOrbitSum_eq_sum_labelingFamily]
  rw [← remark513FixedCarrierOrbitAverage_mul_factorial]
  simp only [definition57ExactFRemark513NormalizedRepresentative_data]
  ring

/-- Equivalent particle-count form of the factorial, using the literal root
set `[s]` carried by the exact Definition-5.7 representative. -/
theorem proposition516Equation565_normalizedLabelingFamily_sum_eq_particleSubRootFactorial_mul_classAverage
    (parameters : Definition57Parameters) (ell s : ℕ)
    (rawTerm : LabeledMolecule → ℝ)
    (rawInvariant : Remark513PhysicalInvariant rawTerm)
    (M : Definition57ExactF parameters ell s) :
    (∑ labels : Remark513FixedCarrierLabelingFamily
        (definition57ExactFRemark513NormalizedRepresentative
          parameters ell s M).1,
      rawTerm (labels.toLabeledMolecule
        (definition57ExactFRemark513NormalizedRepresentative
          parameters ell s M).1)) =
      ((M.1.data.incidence.particleLineNumber - s).factorial : ℝ) *
        definition511FRemark513Average parameters ell s rawTerm rawInvariant
          (definition511FClass parameters ell s M) := by
  rw [← nonrootLineNumber_eq_particleLineNumber_sub_of_rootLabelSet_eq_Icc
    M.1 s (definition57ExactF_rootLabelSet_eq_Icc parameters ell s M)]
  exact
    proposition516Equation565_normalizedLabelingFamily_sum_eq_factorial_mul_classAverage
      parameters ell s rawTerm rawInvariant M

/-- The same per-class identity computed on any explicitly normalized exact
representative isomorphic to the input.  The isomorphism is the required
implementation bridge; no representative equality is inferred from quotient
equality. -/
theorem proposition516Equation565_labelingFamily_sum_eq_factorial_mul_classAverage_of_normalizedIso
    (parameters : Definition57Parameters) (ell s : ℕ)
    (rawTerm : LabeledMolecule → ℝ)
    (rawInvariant : Remark513PhysicalInvariant rawTerm)
    (M normalized : Definition57ExactF parameters ell s)
    (iso : LabeledMoleculeIso M.1 normalized.1)
    (normalizedLabels : Remark513NormalizedLabelSet normalized.1) :
    (∑ labels : Remark513FixedCarrierLabelingFamily normalized.1,
      rawTerm (labels.toLabeledMolecule normalized.1)) =
      (normalized.1.data.layers.nonrootLineNumber.factorial : ℝ) *
        definition511FRemark513Average parameters ell s rawTerm rawInvariant
          (definition511FClass parameters ell s M) := by
  rw [definition511FRemark513Average_class_eq_of_normalized_iso
    parameters ell s rawTerm rawInvariant M normalized iso normalizedLabels]
  rw [← remark513FixedCarrierOrbitSum_eq_sum_labelingFamily]
  rw [← remark513FixedCarrierOrbitAverage_mul_factorial]
  ring

/-- Particle-count form for an arbitrary normalized isomorphic
representative.  Its root interval is retained explicitly when rewriting the
intrinsic non-root count as `|M|_p - s`. -/
theorem proposition516Equation565_labelingFamily_sum_eq_particleSubRootFactorial_mul_classAverage_of_normalizedIso
    (parameters : Definition57Parameters) (ell s : ℕ)
    (rawTerm : LabeledMolecule → ℝ)
    (rawInvariant : Remark513PhysicalInvariant rawTerm)
    (M normalized : Definition57ExactF parameters ell s)
    (iso : LabeledMoleculeIso M.1 normalized.1)
    (normalizedLabels : Remark513NormalizedLabelSet normalized.1) :
    (∑ labels : Remark513FixedCarrierLabelingFamily normalized.1,
      rawTerm (labels.toLabeledMolecule normalized.1)) =
      ((normalized.1.data.incidence.particleLineNumber - s).factorial : ℝ) *
        definition511FRemark513Average parameters ell s rawTerm rawInvariant
          (definition511FClass parameters ell s M) := by
  rw [← nonrootLineNumber_eq_particleLineNumber_sub_of_rootLabelSet_eq_Icc
    normalized.1 s
      (definition57ExactF_rootLabelSet_eq_Icc parameters ell s normalized)]
  exact
    proposition516Equation565_labelingFamily_sum_eq_factorial_mul_classAverage_of_normalizedIso
      parameters ell s rawTerm rawInvariant M normalized iso normalizedLabels

/-- Multiplying the per-class identities over any finite exact component
family separates all factorial orbit sizes from all descended class averages.
This is the product operation applied to (5.65)--(5.66), before the distinct
multinomial allocation count is inserted. -/
theorem proposition516Equations565To566_componentClassOrbitProduct
    {Component : Type*} [Fintype Component]
    (parameters : Definition57Parameters) (ell : ℕ)
    (rootCount : Component → ℕ)
    (rawTerm : Component → LabeledMolecule → ℝ)
    (rawInvariant : ∀ component,
      Remark513PhysicalInvariant (rawTerm component))
    (M : ∀ component,
      Definition57ExactF parameters ell (rootCount component)) :
    (∏ component,
      ∑ labels : Remark513FixedCarrierLabelingFamily
          (definition57ExactFRemark513NormalizedRepresentative parameters ell
            (rootCount component) (M component)).1,
        rawTerm component
          (labels.toLabeledMolecule
            (definition57ExactFRemark513NormalizedRepresentative parameters ell
              (rootCount component) (M component)).1)) =
      (∏ component,
          ((M component).1.data.layers.nonrootLineNumber.factorial : ℝ)) *
        ∏ component,
          definition511FRemark513Average parameters ell (rootCount component)
            (rawTerm component) (rawInvariant component)
            (definition511FClass parameters ell (rootCount component)
              (M component)) := by
  calc
    (∏ component,
      ∑ labels : Remark513FixedCarrierLabelingFamily
          (definition57ExactFRemark513NormalizedRepresentative parameters ell
            (rootCount component) (M component)).1,
        rawTerm component
          (labels.toLabeledMolecule
            (definition57ExactFRemark513NormalizedRepresentative parameters ell
              (rootCount component) (M component)).1)) =
      ∏ component,
        (((M component).1.data.layers.nonrootLineNumber.factorial : ℝ) *
          definition511FRemark513Average parameters ell (rootCount component)
            (rawTerm component) (rawInvariant component)
            (definition511FClass parameters ell (rootCount component)
              (M component))) := by
                apply Finset.prod_congr rfl
                intro component _
                exact
                  proposition516Equation565_normalizedLabelingFamily_sum_eq_factorial_mul_classAverage
                    parameters ell (rootCount component) (rawTerm component)
                      (rawInvariant component) (M component)
    _ = (∏ component,
          ((M component).1.data.layers.nonrootLineNumber.factorial : ℝ)) *
        ∏ component,
          definition511FRemark513Average parameters ell (rootCount component)
            (rawTerm component) (rawInvariant component)
            (definition511FClass parameters ell (rootCount component)
              (M component)) := by
      exact Finset.prod_mul_distrib

end

end Boltzmann.HardSphere
