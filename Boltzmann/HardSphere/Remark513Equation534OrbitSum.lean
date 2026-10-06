module

public import Boltzmann.HardSphere.Remark513Definition511PointwiseAverage

/-!
# Remark 5.13 outer orbit sums

Equation (5.34) interprets a sum over Definition-5.11 equivalence classes by
first restricting every class to the complete one-based physical-label set
and then averaging over the permutations of its non-root labels.  The exact
Lean index for that interpretation is a dependent pair consisting of a
quotient class and a non-root permutation of one chosen normalized
representative of that class.

This file constructs that dependent orbit index for both the regular and
error families.  It proves the classwise factorial formula and the outer
sum identity obtained by flattening the dependent sum.  Summability of the
outer real series is explicit: finiteness of the complete Definition-5.11
quotient families has not yet been constructed.

The dependent orbit index serves as a paper-facing abstract enumeration after
choosing one carrier per structural isomorphism class.  No claim is made that
it is equivalent to the raw Lean subtype of every normalized representative,
which would also count different internal carrier encodings of isomorphic
molecule data.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open Boltzmann.Molecule
open scoped BigOperators

noncomputable section

universe u

/-! ## Chosen normalized representatives -/

/-- A canonical-choice normalized representative of a regular
Definition-5.11 class.  The choice of the initial representative is
irrelevant to the descended average. -/
noncomputable def definition511FRemark513ChosenNormalizedRepresentative
    (parameters : Definition57Parameters) (ell s : ℕ)
    (moleculeClass : Definition511F parameters ell s) :
    Definition57ExactF parameters ell s :=
  definition57ExactFRemark513NormalizedRepresentative parameters ell s
    (Quotient.out moleculeClass)

/-- The analogous chosen normalized representative of an error class. -/
noncomputable def definition511FErrorRemark513ChosenNormalizedRepresentative
    (parameters : Definition57Parameters) (ell s : ℕ)
    (moleculeClass : Definition511FError parameters ell s) :
    Definition57ExactFError parameters ell s :=
  definition57ExactFErrorRemark513NormalizedRepresentative parameters ell s
    (Quotient.out moleculeClass)

/-- The chosen normalized regular representative denotes its source class. -/
@[simp] theorem definition511FClass_chosenNormalizedRepresentative
    (parameters : Definition57Parameters) (ell s : ℕ)
    (moleculeClass : Definition511F parameters ell s) :
    definition511FClass parameters ell s
        (definition511FRemark513ChosenNormalizedRepresentative
          parameters ell s moleculeClass) =
      moleculeClass := by
  unfold definition511FRemark513ChosenNormalizedRepresentative
  rw [definition511FClass_normalizedRepresentative]
  exact Quotient.out_eq moleculeClass

/-- The chosen normalized error representative denotes its source class. -/
@[simp] theorem definition511FErrorClass_chosenNormalizedRepresentative
    (parameters : Definition57Parameters) (ell s : ℕ)
    (moleculeClass : Definition511FError parameters ell s) :
    definition511FErrorClass parameters ell s
        (definition511FErrorRemark513ChosenNormalizedRepresentative
          parameters ell s moleculeClass) =
      moleculeClass := by
  unfold definition511FErrorRemark513ChosenNormalizedRepresentative
  rw [definition511FErrorClass_normalizedRepresentative]
  exact Quotient.out_eq moleculeClass

/-! ## The dependent orbit indices -/

/-- The regular equation-(5.34) index: a quotient class together with one
root-fixing permutation of its chosen normalized representative. -/
abbrev Definition511FRemark513OrbitIndex
    (parameters : Definition57Parameters) (ell s : ℕ) :=
  (moleculeClass : Definition511F parameters ell s) ×
    NonrootLinePermutation
      (definition511FRemark513ChosenNormalizedRepresentative
        parameters ell s moleculeClass).1

/-- The corresponding dependent orbit index for error classes. -/
abbrev Definition511FErrorRemark513OrbitIndex
    (parameters : Definition57Parameters) (ell s : ℕ) :=
  (moleculeClass : Definition511FError parameters ell s) ×
    NonrootLinePermutation
      (definition511FErrorRemark513ChosenNormalizedRepresentative
        parameters ell s moleculeClass).1

/-- One regular summand on the flattened equation-(5.34) orbit index. -/
def definition511FRemark513OrbitTerm {α : Type u}
    (parameters : Definition57Parameters) (ell s : ℕ)
    (rawTerm : LabeledMolecule → α → ℝ) (parameter : α)
    (index : Definition511FRemark513OrbitIndex parameters ell s) : ℝ :=
  rawTerm
      ((definition511FRemark513ChosenNormalizedRepresentative
          parameters ell s index.1).1.relabelByNonrootPermutation index.2)
      parameter /
    (Nat.factorial
      ((Quotient.out index.1).1.data.incidence.particleLineNumber - s) : ℝ)

/-- One error summand on the flattened equation-(5.34) orbit index. -/
def definition511FErrorRemark513OrbitTerm {α : Type u}
    (parameters : Definition57Parameters) (ell s : ℕ)
    (rawTerm : LabeledMolecule → α → ℝ) (parameter : α)
    (index : Definition511FErrorRemark513OrbitIndex parameters ell s) : ℝ :=
  rawTerm
      ((definition511FErrorRemark513ChosenNormalizedRepresentative
          parameters ell s index.1).1.relabelByNonrootPermutation index.2)
      parameter /
    (Nat.factorial
      ((Quotient.out index.1).1.data.incidence.particleLineNumber - s) : ℝ)

/-! ## Classwise formulas -/

/-- Every regular class average is the finite sum over its fiber of the
dependent orbit index, with the factorial denominator in each summand. -/
theorem definition511FRemark513PointwiseAverage_eq_orbitFiberSum
    {α : Type u}
    (parameters : Definition57Parameters) (ell s : ℕ)
    (rawTerm : LabeledMolecule → α → ℝ)
    (rawInvariant : Remark513PointwisePhysicalInvariant rawTerm)
    (moleculeClass : Definition511F parameters ell s) (parameter : α) :
    definition511FRemark513PointwiseAverage parameters ell s
        rawTerm rawInvariant moleculeClass parameter =
      ∑ permutation : NonrootLinePermutation
          (definition511FRemark513ChosenNormalizedRepresentative
            parameters ell s moleculeClass).1,
        definition511FRemark513OrbitTerm parameters ell s rawTerm parameter
          ⟨moleculeClass, permutation⟩ := by
  have invariantAt : Remark513PhysicalInvariant
      (fun M => rawTerm M parameter) := rawInvariant parameter
  change definition511FRemark513Average parameters ell s
      (fun M => rawTerm M parameter) invariantAt moleculeClass = _
  calc
    _ = definition511FRemark513Average parameters ell s
        (fun M => rawTerm M parameter) invariantAt
        (definition511FClass parameters ell s (Quotient.out moleculeClass)) := by
      exact congrArg
        (definition511FRemark513Average parameters ell s
          (fun M => rawTerm M parameter) invariantAt)
        (Quotient.out_eq moleculeClass).symm
    _ = _ := by
      change definition511FRemark513Average parameters ell s
          (fun M => rawTerm M parameter) invariantAt
          (definition511FClass parameters ell s (Quotient.out moleculeClass)) =
        ∑ permutation : NonrootLinePermutation
            (definition57ExactFRemark513NormalizedRepresentative parameters ell s
              (Quotient.out moleculeClass)).1,
          rawTerm
              (LabeledMolecule.relabelByNonrootPermutation
                (definition57ExactFRemark513NormalizedRepresentative
                  parameters ell s (Quotient.out moleculeClass)).1
                permutation) parameter /
            (Nat.factorial
              ((Quotient.out moleculeClass).1.data.incidence.particleLineNumber - s) : ℝ)
      exact definition511FRemark513Average_class_eq_sum_term_div_factorial
        parameters ell s (fun M => rawTerm M parameter) invariantAt
          (Quotient.out moleculeClass)

/-- Every error class average has the analogous finite orbit-fiber sum. -/
theorem definition511FErrorRemark513PointwiseAverage_eq_orbitFiberSum
    {α : Type u}
    (parameters : Definition57Parameters) (ell s : ℕ)
    (rawTerm : LabeledMolecule → α → ℝ)
    (rawInvariant : Remark513PointwisePhysicalInvariant rawTerm)
    (moleculeClass : Definition511FError parameters ell s) (parameter : α) :
    definition511FErrorRemark513PointwiseAverage parameters ell s
        rawTerm rawInvariant moleculeClass parameter =
      ∑ permutation : NonrootLinePermutation
          (definition511FErrorRemark513ChosenNormalizedRepresentative
            parameters ell s moleculeClass).1,
        definition511FErrorRemark513OrbitTerm parameters ell s rawTerm parameter
          ⟨moleculeClass, permutation⟩ := by
  have invariantAt : Remark513PhysicalInvariant
      (fun M => rawTerm M parameter) := rawInvariant parameter
  change definition511FErrorRemark513Average parameters ell s
      (fun M => rawTerm M parameter) invariantAt moleculeClass = _
  calc
    _ = definition511FErrorRemark513Average parameters ell s
        (fun M => rawTerm M parameter) invariantAt
        (definition511FErrorClass parameters ell s (Quotient.out moleculeClass)) := by
      exact congrArg
        (definition511FErrorRemark513Average parameters ell s
          (fun M => rawTerm M parameter) invariantAt)
        (Quotient.out_eq moleculeClass).symm
    _ = _ := by
      change definition511FErrorRemark513Average parameters ell s
          (fun M => rawTerm M parameter) invariantAt
          (definition511FErrorClass parameters ell s (Quotient.out moleculeClass)) =
        ∑ permutation : NonrootLinePermutation
            (definition57ExactFErrorRemark513NormalizedRepresentative
              parameters ell s (Quotient.out moleculeClass)).1,
          rawTerm
              (LabeledMolecule.relabelByNonrootPermutation
                (definition57ExactFErrorRemark513NormalizedRepresentative
                  parameters ell s (Quotient.out moleculeClass)).1
                permutation) parameter /
            (Nat.factorial
              ((Quotient.out moleculeClass).1.data.incidence.particleLineNumber - s) : ℝ)
      exact definition511FErrorRemark513Average_class_eq_sum_term_div_factorial
        parameters ell s (fun M => rawTerm M parameter) invariantAt
          (Quotient.out moleculeClass)

/-! ## Flattened outer sums -/

/-- Exact regular equation-(5.34) interpretation on the dependent orbit
index.  The explicit summability premise is the remaining analytic/finiteness
boundary for the outer class family. -/
theorem definition511FRemark513Equation534_orbitSum
    {α : Type u}
    (parameters : Definition57Parameters) (ell s : ℕ)
    (rawTerm : LabeledMolecule → α → ℝ)
    (rawInvariant : Remark513PointwisePhysicalInvariant rawTerm)
    (parameter : α)
    (summable : Summable
      (definition511FRemark513OrbitTerm parameters ell s rawTerm parameter)) :
    (∑' moleculeClass : Definition511F parameters ell s,
      definition511FRemark513PointwiseAverage parameters ell s
        rawTerm rawInvariant moleculeClass parameter) =
      ∑' index : Definition511FRemark513OrbitIndex parameters ell s,
        definition511FRemark513OrbitTerm parameters ell s rawTerm parameter
          index := by
  calc
    _ = ∑' moleculeClass : Definition511F parameters ell s,
        ∑' permutation : NonrootLinePermutation
            (definition511FRemark513ChosenNormalizedRepresentative
              parameters ell s moleculeClass).1,
          definition511FRemark513OrbitTerm parameters ell s rawTerm parameter
            ⟨moleculeClass, permutation⟩ := by
      apply tsum_congr
      intro moleculeClass
      rw [definition511FRemark513PointwiseAverage_eq_orbitFiberSum,
        tsum_fintype]
    _ = _ := summable.tsum_sigma.symm

/-- Exact error-family analogue of the flattened equation-(5.34) sum. -/
theorem definition511FErrorRemark513Equation534_orbitSum
    {α : Type u}
    (parameters : Definition57Parameters) (ell s : ℕ)
    (rawTerm : LabeledMolecule → α → ℝ)
    (rawInvariant : Remark513PointwisePhysicalInvariant rawTerm)
    (parameter : α)
    (summable : Summable
      (definition511FErrorRemark513OrbitTerm
        parameters ell s rawTerm parameter)) :
    (∑' moleculeClass : Definition511FError parameters ell s,
      definition511FErrorRemark513PointwiseAverage parameters ell s
        rawTerm rawInvariant moleculeClass parameter) =
      ∑' index : Definition511FErrorRemark513OrbitIndex parameters ell s,
        definition511FErrorRemark513OrbitTerm
          parameters ell s rawTerm parameter index := by
  calc
    _ = ∑' moleculeClass : Definition511FError parameters ell s,
        ∑' permutation : NonrootLinePermutation
            (definition511FErrorRemark513ChosenNormalizedRepresentative
              parameters ell s moleculeClass).1,
          definition511FErrorRemark513OrbitTerm
            parameters ell s rawTerm parameter
              ⟨moleculeClass, permutation⟩ := by
      apply tsum_congr
      intro moleculeClass
      rw [definition511FErrorRemark513PointwiseAverage_eq_orbitFiberSum,
        tsum_fintype]
    _ = _ := summable.tsum_sigma.symm

end

end Boltzmann.HardSphere
