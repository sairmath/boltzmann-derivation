module

public import Boltzmann.HardSphere.Remark513Definition511Average

/-!
# Pointwise Remark 5.13 averages on Definition 5.11 classes

The scalar construction in `Remark513Definition511Average` applies to a
family of raw terms by fixing the external parameter and averaging the
resulting real-valued term.  This file records that functional lifting for an
arbitrary parameter type.  It also gives the representative computation laws
and expands the orbit sum with the exact printed denominator
`(|M|_p - s)!`.

This is only a pointwise lifting of the already verified scalar average.  It
does not assert the concrete covariance required by equation (5.32), and it
does not define the outer sum or integral in equation (5.34).
-/

@[expose] public section

namespace Boltzmann.HardSphere

open Boltzmann.Molecule
open scoped BigOperators

noncomputable section

universe u

/-! ## Pointwise physical invariance -/

/-- A parameterized raw term is physically invariant pointwise when every
fixed parameter gives a physically invariant real-valued raw term. -/
def Remark513PointwisePhysicalInvariant {α : Type u}
    (rawTerm : LabeledMolecule → α → ℝ) : Prop :=
  ∀ parameter, Remark513PhysicalInvariant (fun M ↦ rawTerm M parameter)

/-! ## Pointwise averages on the two Definition 5.11 quotients -/

/-- Apply the regular Definition-5.11 Remark-5.13 average at every value of
an arbitrary external parameter. -/
def definition511FRemark513PointwiseAverage {α : Type u}
    (parameters : Definition57Parameters) (ell s : ℕ)
    (rawTerm : LabeledMolecule → α → ℝ)
    (rawInvariant : Remark513PointwisePhysicalInvariant rawTerm) :
    Definition511F parameters ell s → α → ℝ :=
  fun quotientClass parameter ↦
    definition511FRemark513Average parameters ell s
      (fun M ↦ rawTerm M parameter) (rawInvariant parameter) quotientClass

/-- Apply the error Definition-5.11 Remark-5.13 average at every value of an
arbitrary external parameter. -/
def definition511FErrorRemark513PointwiseAverage {α : Type u}
    (parameters : Definition57Parameters) (ell s : ℕ)
    (rawTerm : LabeledMolecule → α → ℝ)
    (rawInvariant : Remark513PointwisePhysicalInvariant rawTerm) :
    Definition511FError parameters ell s → α → ℝ :=
  fun quotientClass parameter ↦
    definition511FErrorRemark513Average parameters ell s
      (fun M ↦ rawTerm M parameter) (rawInvariant parameter) quotientClass

/-! ## Representative and exact permutation-sum formulas -/

/-- The pointwise regular quotient average computes on a representative by
the scalar fixed-carrier orbit average at the chosen parameter. -/
@[simp] theorem definition511FRemark513PointwiseAverage_class {α : Type u}
    (parameters : Definition57Parameters) (ell s : ℕ)
    (rawTerm : LabeledMolecule → α → ℝ)
    (rawInvariant : Remark513PointwisePhysicalInvariant rawTerm)
    (M : Definition57ExactF parameters ell s) (parameter : α) :
    definition511FRemark513PointwiseAverage parameters ell s
        rawTerm rawInvariant (definition511FClass parameters ell s M)
        parameter =
      remark513FixedCarrierOrbitAverage
        (definition57ExactFRemark513NormalizedRepresentative
          parameters ell s M).1
        (fun N ↦ rawTerm N parameter) :=
  rfl

/-- The analogous representative computation law for the error quotient. -/
@[simp] theorem definition511FErrorRemark513PointwiseAverage_class
    {α : Type u}
    (parameters : Definition57Parameters) (ell s : ℕ)
    (rawTerm : LabeledMolecule → α → ℝ)
    (rawInvariant : Remark513PointwisePhysicalInvariant rawTerm)
    (M : Definition57ExactFError parameters ell s) (parameter : α) :
    definition511FErrorRemark513PointwiseAverage parameters ell s
        rawTerm rawInvariant (definition511FErrorClass parameters ell s M)
        parameter =
      remark513FixedCarrierOrbitAverage
        (definition57ExactFErrorRemark513NormalizedRepresentative
          parameters ell s M).1
        (fun N ↦ rawTerm N parameter) :=
  rfl

/-- The pointwise regular value is the explicit non-root permutation sum
divided by the paper denominator `(|M|_p - s)!`. -/
theorem
    definition511FRemark513PointwiseAverage_class_eq_permutation_sum_div_factorial
    {α : Type u}
    (parameters : Definition57Parameters) (ell s : ℕ)
    (rawTerm : LabeledMolecule → α → ℝ)
    (rawInvariant : Remark513PointwisePhysicalInvariant rawTerm)
    (M : Definition57ExactF parameters ell s) (parameter : α) :
    definition511FRemark513PointwiseAverage parameters ell s
        rawTerm rawInvariant (definition511FClass parameters ell s M)
        parameter =
      (∑ permutation : NonrootLinePermutation
          (definition57ExactFRemark513NormalizedRepresentative
            parameters ell s M).1,
        rawTerm
          ((definition57ExactFRemark513NormalizedRepresentative
            parameters ell s M).1.relabelByNonrootPermutation permutation)
          parameter) /
        ((M.1.data.incidence.particleLineNumber - s).factorial : ℝ) := by
  change definition511FRemark513Average parameters ell s
      (fun N ↦ rawTerm N parameter) (rawInvariant parameter)
      (definition511FClass parameters ell s M) = _
  rw [definition511FRemark513Average_class_eq_sum_div_factorial]
  rfl

/-- The pointwise error value is the explicit non-root permutation sum
divided by the same paper denominator `(|M|_p - s)!`. -/
theorem
    definition511FErrorRemark513PointwiseAverage_class_eq_permutation_sum_div_factorial
    {α : Type u}
    (parameters : Definition57Parameters) (ell s : ℕ)
    (rawTerm : LabeledMolecule → α → ℝ)
    (rawInvariant : Remark513PointwisePhysicalInvariant rawTerm)
    (M : Definition57ExactFError parameters ell s) (parameter : α) :
    definition511FErrorRemark513PointwiseAverage parameters ell s
        rawTerm rawInvariant (definition511FErrorClass parameters ell s M)
        parameter =
      (∑ permutation : NonrootLinePermutation
          (definition57ExactFErrorRemark513NormalizedRepresentative
            parameters ell s M).1,
        rawTerm
          ((definition57ExactFErrorRemark513NormalizedRepresentative
            parameters ell s M).1.relabelByNonrootPermutation permutation)
          parameter) /
        ((M.1.data.incidence.particleLineNumber - s).factorial : ℝ) := by
  change definition511FErrorRemark513Average parameters ell s
      (fun N ↦ rawTerm N parameter) (rawInvariant parameter)
      (definition511FErrorClass parameters ell s M) = _
  rw [definition511FErrorRemark513Average_class_eq_sum_div_factorial]
  rfl

end

end Boltzmann.HardSphere
