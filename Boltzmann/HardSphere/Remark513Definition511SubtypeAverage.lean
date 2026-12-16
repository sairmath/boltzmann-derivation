module

public import Boltzmann.HardSphere.ExactPenrosePhysicalIsoTransport
public import Boltzmann.HardSphere.Remark513Definition511PointwiseAverage

/-!
# Subtype-valued Remark 5.13 averages

Concrete paper terms generally require the structural hypotheses carried by
an exact Definition-5.7 representative.  They therefore have a natural domain
`Definition57ExactF` or `Definition57ExactFError`, rather than every arbitrary
`LabeledMolecule`.

This file extends such a term by zero outside its exact representative
predicate and proves that physical invariance on the subtype supplies the
global physical-invariance hypothesis used by the existing Remark-5.13 orbit
average.  The resulting Definition-5.11 class functions retain exact finite
permutation formulas in which every term is evaluated on an exact
representative subtype.

No concrete equation-(5.32) term, integrability oracle, or outer equation-
(5.34) summability is supplied here.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open Boltzmann.Molecule
open scoped BigOperators

noncomputable section

universe u

/-! ## Exact representatives under fixed-carrier non-root relabeling -/

/-- A root-fixing non-root permutation leaves the complete root-label finset
unchanged. -/
theorem rootLabelSet_relabelByNonrootPermutation
    (M : LabeledMolecule) (permutation : NonrootLinePermutation M) :
    (M.relabelByNonrootPermutation permutation).labels.rootLabelSet
        (M.relabelByNonrootPermutation permutation).data.layers =
      M.labels.rootLabelSet M.data.layers := by
  ext label
  simp only [LineLabeling.mem_rootLabelSet]
  constructor
  · rintro ⟨line, root, same⟩
    refine ⟨line, root, ?_⟩
    exact (M.relabelByNonrootPermutation_rootLabel
      permutation line root).symm.trans same
  · rintro ⟨line, root, same⟩
    refine ⟨line, root, ?_⟩
    exact (M.relabelByNonrootPermutation_rootLabel
      permutation line root).trans same

/-- Install a root-fixing non-root relabeling on an exact regular
Definition-5.7 representative. -/
def definition57ExactFRelabelByNonrootPermutation
    (parameters : Definition57Parameters) (ell s : ℕ)
    (M : Definition57ExactF parameters ell s)
    (permutation : NonrootLinePermutation M.1) :
    Definition57ExactF parameters ell s := by
  refine ⟨M.1.relabelByNonrootPermutation permutation, ?_⟩
  rcases M.2 with
    ⟨⟨layerPositive, singleLayer, rootLabels, componentsContainRoot,
      clustersWithinBounds, clusterForest⟩, componentCap⟩
  exact ⟨⟨layerPositive, singleLayer,
    (rootLabelSet_relabelByNonrootPermutation M.1 permutation).trans rootLabels,
    componentsContainRoot, clustersWithinBounds, clusterForest⟩, componentCap⟩

/-- Install a root-fixing non-root relabeling on an exact error
Definition-5.7 representative. -/
def definition57ExactFErrorRelabelByNonrootPermutation
    (parameters : Definition57Parameters) (ell s : ℕ)
    (M : Definition57ExactFError parameters ell s)
    (permutation : NonrootLinePermutation M.1) :
    Definition57ExactFError parameters ell s := by
  refine ⟨M.1.relabelByNonrootPermutation permutation, ?_⟩
  rcases M.2 with
    ⟨⟨layerPositive, singleLayer, rootLabels, componentsContainRoot,
      clustersWithinBounds, clusterForest⟩, componentCap, saturatedComponent⟩
  exact ⟨⟨layerPositive, singleLayer,
    (rootLabelSet_relabelByNonrootPermutation M.1 permutation).trans rootLabels,
    componentsContainRoot, clustersWithinBounds, clusterForest⟩,
    componentCap, saturatedComponent⟩

@[simp]
theorem definition57ExactFRelabelByNonrootPermutation_coe
    (parameters : Definition57Parameters) (ell s : ℕ)
    (M : Definition57ExactF parameters ell s)
    (permutation : NonrootLinePermutation M.1) :
    (definition57ExactFRelabelByNonrootPermutation
      parameters ell s M permutation).1 =
      M.1.relabelByNonrootPermutation permutation :=
  rfl

@[simp]
theorem definition57ExactFErrorRelabelByNonrootPermutation_coe
    (parameters : Definition57Parameters) (ell s : ℕ)
    (M : Definition57ExactFError parameters ell s)
    (permutation : NonrootLinePermutation M.1) :
    (definition57ExactFErrorRelabelByNonrootPermutation
      parameters ell s M permutation).1 =
      M.1.relabelByNonrootPermutation permutation :=
  rfl

/-! ## Physical invariance on the exact subtypes -/

/-- Pointwise physical invariance of a parameterized term whose natural
domain is the exact regular representative subtype. -/
def Definition57ExactFPointwisePhysicalInvariant {α : Type u}
    {parameters : Definition57Parameters} {ell s : ℕ}
    (rawTerm : Definition57ExactF parameters ell s → α → ℝ) : Prop :=
  ∀ parameter (source target : Definition57ExactF parameters ell s),
    PhysicalLabeledMoleculeIso source.1 target.1 →
      rawTerm source parameter = rawTerm target parameter

/-- The analogous physical-invariance condition on exact error
representatives. -/
def Definition57ExactFErrorPointwisePhysicalInvariant {α : Type u}
    {parameters : Definition57Parameters} {ell s : ℕ}
    (rawTerm : Definition57ExactFError parameters ell s → α → ℝ) : Prop :=
  ∀ parameter (source target : Definition57ExactFError parameters ell s),
    PhysicalLabeledMoleculeIso source.1 target.1 →
      rawTerm source parameter = rawTerm target parameter

/-! ## Zero extensions to all labeled molecules -/

/-- Extend a regular subtype term by zero away from the exact regular
representative predicate. -/
noncomputable def definition57ExactFRemark513ExtendedPointwiseTerm
    {α : Type u} (parameters : Definition57Parameters) (ell s : ℕ)
    (rawTerm : Definition57ExactF parameters ell s → α → ℝ) :
    LabeledMolecule → α → ℝ := by
  classical
  exact fun M parameter =>
    if representative : Definition57ExactIsFRepresentative parameters ell s M
    then rawTerm ⟨M, representative⟩ parameter
    else 0

/-- Extend an error subtype term by zero away from the exact error predicate. -/
noncomputable def definition57ExactFErrorRemark513ExtendedPointwiseTerm
    {α : Type u} (parameters : Definition57Parameters) (ell s : ℕ)
    (rawTerm : Definition57ExactFError parameters ell s → α → ℝ) :
    LabeledMolecule → α → ℝ := by
  classical
  exact fun M parameter =>
    if representative :
      Definition57ExactIsFErrorRepresentative parameters ell s M
    then rawTerm ⟨M, representative⟩ parameter
    else 0

/-- Physical invariance on exact regular representatives makes the zero
extension physically invariant on all labeled molecules. -/
theorem definition57ExactFRemark513ExtendedPointwiseTerm_physicalInvariant
    {α : Type u} (parameters : Definition57Parameters) (ell s : ℕ)
    (rawTerm : Definition57ExactF parameters ell s → α → ℝ)
    (rawInvariant : Definition57ExactFPointwisePhysicalInvariant rawTerm) :
    Remark513PointwisePhysicalInvariant
      (definition57ExactFRemark513ExtendedPointwiseTerm
        parameters ell s rawTerm) := by
  intro parameter source target iso
  have predicateIff := iso.exactIsFRepresentative_iff parameters ell s
  by_cases sourceRepresentative :
      Definition57ExactIsFRepresentative parameters ell s source
  · have targetRepresentative :
        Definition57ExactIsFRepresentative parameters ell s target :=
      predicateIff.mpr sourceRepresentative
    simpa only [definition57ExactFRemark513ExtendedPointwiseTerm,
      dite_eq_left sourceRepresentative, dite_eq_left targetRepresentative] using
      rawInvariant parameter ⟨source, sourceRepresentative⟩
        ⟨target, targetRepresentative⟩ iso
  · have targetNotRepresentative :
        ¬ Definition57ExactIsFRepresentative parameters ell s target := by
      intro targetRepresentative
      exact sourceRepresentative (predicateIff.mp targetRepresentative)
    simp only [definition57ExactFRemark513ExtendedPointwiseTerm,
      dite_eq_right sourceRepresentative, dite_eq_right targetNotRepresentative]

/-- The corresponding zero-extension theorem for exact error
representatives. -/
theorem
    definition57ExactFErrorRemark513ExtendedPointwiseTerm_physicalInvariant
    {α : Type u} (parameters : Definition57Parameters) (ell s : ℕ)
    (rawTerm : Definition57ExactFError parameters ell s → α → ℝ)
    (rawInvariant : Definition57ExactFErrorPointwisePhysicalInvariant rawTerm) :
    Remark513PointwisePhysicalInvariant
      (definition57ExactFErrorRemark513ExtendedPointwiseTerm
        parameters ell s rawTerm) := by
  intro parameter source target iso
  have predicateIff := iso.exactIsFErrorRepresentative_iff parameters ell s
  by_cases sourceRepresentative :
      Definition57ExactIsFErrorRepresentative parameters ell s source
  · have targetRepresentative :
        Definition57ExactIsFErrorRepresentative parameters ell s target :=
      predicateIff.mpr sourceRepresentative
    simpa only [definition57ExactFErrorRemark513ExtendedPointwiseTerm,
      dite_eq_left sourceRepresentative, dite_eq_left targetRepresentative] using
      rawInvariant parameter ⟨source, sourceRepresentative⟩
        ⟨target, targetRepresentative⟩ iso
  · have targetNotRepresentative :
        ¬ Definition57ExactIsFErrorRepresentative parameters ell s target := by
      intro targetRepresentative
      exact sourceRepresentative (predicateIff.mp targetRepresentative)
    simp only [definition57ExactFErrorRemark513ExtendedPointwiseTerm,
      dite_eq_right sourceRepresentative, dite_eq_right targetNotRepresentative]

/-! ## Definition-5.11 subtype averages -/

/-- The pointwise Remark-5.13 average of a term defined only on exact regular
representatives. -/
def definition511FRemark513SubtypePointwiseAverage
    {α : Type u} (parameters : Definition57Parameters) (ell s : ℕ)
    (rawTerm : Definition57ExactF parameters ell s → α → ℝ)
    (rawInvariant : Definition57ExactFPointwisePhysicalInvariant rawTerm) :
    Definition511F parameters ell s → α → ℝ :=
  definition511FRemark513PointwiseAverage parameters ell s
    (definition57ExactFRemark513ExtendedPointwiseTerm
      parameters ell s rawTerm)
    (definition57ExactFRemark513ExtendedPointwiseTerm_physicalInvariant
      parameters ell s rawTerm rawInvariant)

/-- The pointwise Remark-5.13 average of a term defined only on exact error
representatives. -/
def definition511FErrorRemark513SubtypePointwiseAverage
    {α : Type u} (parameters : Definition57Parameters) (ell s : ℕ)
    (rawTerm : Definition57ExactFError parameters ell s → α → ℝ)
    (rawInvariant : Definition57ExactFErrorPointwisePhysicalInvariant rawTerm) :
    Definition511FError parameters ell s → α → ℝ :=
  definition511FErrorRemark513PointwiseAverage parameters ell s
    (definition57ExactFErrorRemark513ExtendedPointwiseTerm
      parameters ell s rawTerm)
    (definition57ExactFErrorRemark513ExtendedPointwiseTerm_physicalInvariant
      parameters ell s rawTerm rawInvariant)

/-! ## Exact representative formulas -/

/-- The regular subtype average is the exact normalized non-root permutation
sum with every summand remaining inside `Definition57ExactF`. -/
theorem
    definition511FRemark513SubtypePointwiseAverage_class_eq_permutation_sum_div_factorial
    {α : Type u} (parameters : Definition57Parameters) (ell s : ℕ)
    (rawTerm : Definition57ExactF parameters ell s → α → ℝ)
    (rawInvariant : Definition57ExactFPointwisePhysicalInvariant rawTerm)
    (M : Definition57ExactF parameters ell s) (parameter : α) :
    definition511FRemark513SubtypePointwiseAverage parameters ell s
        rawTerm rawInvariant (definition511FClass parameters ell s M)
        parameter =
      (∑ permutation : NonrootLinePermutation
          (definition57ExactFRemark513NormalizedRepresentative
            parameters ell s M).1,
        rawTerm
          (definition57ExactFRelabelByNonrootPermutation parameters ell s
            (definition57ExactFRemark513NormalizedRepresentative
              parameters ell s M) permutation)
          parameter) /
        ((M.1.data.incidence.particleLineNumber - s).factorial : ℝ) := by
  unfold definition511FRemark513SubtypePointwiseAverage
  rw [definition511FRemark513PointwiseAverage_class_eq_permutation_sum_div_factorial]
  apply congrArg (fun value : ℝ => value /
    ((M.1.data.incidence.particleLineNumber - s).factorial : ℝ))
  apply Finset.sum_congr rfl
  intro permutation _
  let normalized := definition57ExactFRemark513NormalizedRepresentative
    parameters ell s M
  let relabeled := definition57ExactFRelabelByNonrootPermutation
    parameters ell s normalized permutation
  change definition57ExactFRemark513ExtendedPointwiseTerm parameters ell s
      rawTerm relabeled.1 parameter = rawTerm relabeled parameter
  simp only [definition57ExactFRemark513ExtendedPointwiseTerm,
    dite_eq_left relabeled.2]

/-- The analogous exact permutation formula for the error subtype. -/
theorem
    definition511FErrorRemark513SubtypePointwiseAverage_class_eq_permutation_sum_div_factorial
    {α : Type u} (parameters : Definition57Parameters) (ell s : ℕ)
    (rawTerm : Definition57ExactFError parameters ell s → α → ℝ)
    (rawInvariant : Definition57ExactFErrorPointwisePhysicalInvariant rawTerm)
    (M : Definition57ExactFError parameters ell s) (parameter : α) :
    definition511FErrorRemark513SubtypePointwiseAverage parameters ell s
        rawTerm rawInvariant (definition511FErrorClass parameters ell s M)
        parameter =
      (∑ permutation : NonrootLinePermutation
          (definition57ExactFErrorRemark513NormalizedRepresentative
            parameters ell s M).1,
        rawTerm
          (definition57ExactFErrorRelabelByNonrootPermutation parameters ell s
            (definition57ExactFErrorRemark513NormalizedRepresentative
              parameters ell s M) permutation)
          parameter) /
        ((M.1.data.incidence.particleLineNumber - s).factorial : ℝ) := by
  unfold definition511FErrorRemark513SubtypePointwiseAverage
  rw [definition511FErrorRemark513PointwiseAverage_class_eq_permutation_sum_div_factorial]
  apply congrArg (fun value : ℝ => value /
    ((M.1.data.incidence.particleLineNumber - s).factorial : ℝ))
  apply Finset.sum_congr rfl
  intro permutation _
  let normalized := definition57ExactFErrorRemark513NormalizedRepresentative
    parameters ell s M
  let relabeled := definition57ExactFErrorRelabelByNonrootPermutation
    parameters ell s normalized permutation
  change definition57ExactFErrorRemark513ExtendedPointwiseTerm
      parameters ell s rawTerm relabeled.1 parameter =
    rawTerm relabeled parameter
  simp only [definition57ExactFErrorRemark513ExtendedPointwiseTerm,
    dite_eq_left relabeled.2]

end

end Boltzmann.HardSphere
