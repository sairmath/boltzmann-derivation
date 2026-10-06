module

public import Boltzmann.HardSphere.PenroseClasses
public import Boltzmann.Molecule.Remark513Normalization
public import Boltzmann.Molecule.Remark513OrbitTransport

/-!
# The Remark 5.13 average on Definition 5.11 classes

Remark 5.13 first replaces a Definition-5.7 representative by one whose
complete particle-label set is the one-based interval
`[1, |M|_p]`.  It then averages the raw term over all permutations of the
non-root labels.  This file carries out both steps on the exact regular and
error representative sets and descends the resulting real value to the
Definition-5.11 quotients.

The descent assumes the sufficient hypothesis
`Remark513PhysicalInvariant rawTerm`.  The
proof uses the Definition-3.3 isomorphisms from each representative to its
normalized representative and the normalized-orbit transport theorem.  No
covariance claim is made here for a concrete transport operator, and no
outer sum from equation (5.34) is defined.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open Boltzmann.Molecule
open scoped BigOperators

noncomputable section

/-! ## Normalization inside the exact representative subtypes -/

/-- The root-label equation carried by every exact regular Definition-5.7
representative. -/
theorem definition57ExactF_rootLabelSet_eq_Icc
    (parameters : Definition57Parameters) (ell s : ℕ)
    (M : Definition57ExactF parameters ell s) :
    M.1.labels.rootLabelSet M.1.data.layers = Finset.Icc 1 s :=
  M.2.1.2.2.1

/-- The root-label equation carried by every exact error Definition-5.7
representative. -/
theorem definition57ExactFError_rootLabelSet_eq_Icc
    (parameters : Definition57Parameters) (ell s : ℕ)
    (M : Definition57ExactFError parameters ell s) :
    M.1.labels.rootLabelSet M.1.data.layers = Finset.Icc 1 s :=
  M.2.1.2.2.1

/-- Normalize the non-root labels of an exact regular representative.  The
underlying molecule data is unchanged, so all Definition-5.7 structural and
cardinality conditions remain literally the same. -/
def definition57ExactFRemark513NormalizedRepresentative
    (parameters : Definition57Parameters) (ell s : ℕ)
    (M : Definition57ExactF parameters ell s) :
    Definition57ExactF parameters ell s := by
  let hroot := definition57ExactF_rootLabelSet_eq_Icc parameters ell s M
  refine ⟨remark513NormalizedRepresentative M.1 s hroot, ?_⟩
  rcases M.2 with ⟨⟨hell, hsingle, _hroot, hcomponents, hclusters,
    hforest⟩, hcomponentCap⟩
  exact ⟨⟨hell, hsingle,
    remark513NormalizedRepresentative_rootLabelSet M.1 s hroot,
    hcomponents, hclusters, hforest⟩, hcomponentCap⟩

/-- Normalize the non-root labels of an exact error representative. -/
def definition57ExactFErrorRemark513NormalizedRepresentative
    (parameters : Definition57Parameters) (ell s : ℕ)
    (M : Definition57ExactFError parameters ell s) :
    Definition57ExactFError parameters ell s := by
  let hroot := definition57ExactFError_rootLabelSet_eq_Icc parameters ell s M
  refine ⟨remark513NormalizedRepresentative M.1 s hroot, ?_⟩
  rcases M.2 with ⟨⟨hell, hsingle, _hroot, hcomponents, hclusters,
    hforest⟩, hcomponentCap, hsaturated⟩
  exact ⟨⟨hell, hsingle,
    remark513NormalizedRepresentative_rootLabelSet M.1 s hroot,
    hcomponents, hclusters, hforest⟩, hcomponentCap, hsaturated⟩

@[simp] theorem definition57ExactFRemark513NormalizedRepresentative_data
    (parameters : Definition57Parameters) (ell s : ℕ)
    (M : Definition57ExactF parameters ell s) :
    (definition57ExactFRemark513NormalizedRepresentative
      parameters ell s M).1.data = M.1.data :=
  rfl

@[simp] theorem definition57ExactFErrorRemark513NormalizedRepresentative_data
    (parameters : Definition57Parameters) (ell s : ℕ)
    (M : Definition57ExactFError parameters ell s) :
    (definition57ExactFErrorRemark513NormalizedRepresentative
      parameters ell s M).1.data = M.1.data :=
  rfl

@[simp] theorem definition57ExactFRemark513NormalizedRepresentative_isNormalized
    (parameters : Definition57Parameters) (ell s : ℕ)
    (M : Definition57ExactF parameters ell s) :
    Remark513NormalizedLabelSet
      (definition57ExactFRemark513NormalizedRepresentative
        parameters ell s M).1 :=
  remark513NormalizedRepresentative_isNormalized M.1 s
    (definition57ExactF_rootLabelSet_eq_Icc parameters ell s M)

@[simp] theorem
    definition57ExactFErrorRemark513NormalizedRepresentative_isNormalized
    (parameters : Definition57Parameters) (ell s : ℕ)
    (M : Definition57ExactFError parameters ell s) :
    Remark513NormalizedLabelSet
      (definition57ExactFErrorRemark513NormalizedRepresentative
        parameters ell s M).1 :=
  remark513NormalizedRepresentative_isNormalized M.1 s
    (definition57ExactFError_rootLabelSet_eq_Icc parameters ell s M)

/-- The Definition-3.3 isomorphism from a regular representative to its
normalized representative. -/
def definition57ExactFRemark513NormalizationIso
    (parameters : Definition57Parameters) (ell s : ℕ)
    (M : Definition57ExactF parameters ell s) :
    LabeledMoleculeIso M.1
      (definition57ExactFRemark513NormalizedRepresentative
        parameters ell s M).1 :=
  remark513NormalizedRepresentativeIso M.1 s
    (definition57ExactF_rootLabelSet_eq_Icc parameters ell s M)

/-- The Definition-3.3 isomorphism from an error representative to its
normalized representative. -/
def definition57ExactFErrorRemark513NormalizationIso
    (parameters : Definition57Parameters) (ell s : ℕ)
    (M : Definition57ExactFError parameters ell s) :
    LabeledMoleculeIso M.1
      (definition57ExactFErrorRemark513NormalizedRepresentative
        parameters ell s M).1 :=
  remark513NormalizedRepresentativeIso M.1 s
    (definition57ExactFError_rootLabelSet_eq_Icc parameters ell s M)

/-- Normalization does not change the regular Definition-5.11 class. -/
@[simp] theorem definition511FClass_normalizedRepresentative
    (parameters : Definition57Parameters) (ell s : ℕ)
    (M : Definition57ExactF parameters ell s) :
    definition511FClass parameters ell s
        (definition57ExactFRemark513NormalizedRepresentative
          parameters ell s M) =
      definition511FClass parameters ell s M := by
  rw [definition511FClass_eq_iff]
  exact ⟨(definition57ExactFRemark513NormalizationIso
    parameters ell s M).symm⟩

/-- Normalization does not change the error Definition-5.11 class. -/
@[simp] theorem definition511FErrorClass_normalizedRepresentative
    (parameters : Definition57Parameters) (ell s : ℕ)
    (M : Definition57ExactFError parameters ell s) :
    definition511FErrorClass parameters ell s
        (definition57ExactFErrorRemark513NormalizedRepresentative
          parameters ell s M) =
      definition511FErrorClass parameters ell s M := by
  rw [definition511FErrorClass_eq_iff]
  exact ⟨(definition57ExactFErrorRemark513NormalizationIso
    parameters ell s M).symm⟩

/-! ## Descent of the average to Definition 5.11 -/

/-- The normalized Remark-5.13 average as a real-valued function on regular
Definition-5.11 classes. -/
def definition511FRemark513Average
    (parameters : Definition57Parameters) (ell s : ℕ)
    (rawTerm : LabeledMolecule → ℝ)
    (rawInvariant : Remark513PhysicalInvariant rawTerm) :
    Definition511F parameters ell s → ℝ :=
  Quotient.lift
    (fun M ↦ remark513FixedCarrierOrbitAverage
      (definition57ExactFRemark513NormalizedRepresentative
        parameters ell s M).1 rawTerm)
    (by
      intro first second hequivalent
      obtain ⟨iso⟩ := hequivalent
      let normalizedIso : LabeledMoleculeIso
          (definition57ExactFRemark513NormalizedRepresentative
            parameters ell s first).1
          (definition57ExactFRemark513NormalizedRepresentative
            parameters ell s second).1 :=
        (definition57ExactFRemark513NormalizationIso
            parameters ell s first).symm.trans
          (iso.trans
            (definition57ExactFRemark513NormalizationIso
              parameters ell s second))
      exact remark513FixedCarrierOrbitAverage_eq_of_normalized_iso
        normalizedIso
        (definition57ExactFRemark513NormalizedRepresentative_isNormalized
          parameters ell s first)
        (definition57ExactFRemark513NormalizedRepresentative_isNormalized
          parameters ell s second)
        rawTerm rawInvariant)

/-- The normalized Remark-5.13 average as a real-valued function on error
Definition-5.11 classes. -/
def definition511FErrorRemark513Average
    (parameters : Definition57Parameters) (ell s : ℕ)
    (rawTerm : LabeledMolecule → ℝ)
    (rawInvariant : Remark513PhysicalInvariant rawTerm) :
    Definition511FError parameters ell s → ℝ :=
  Quotient.lift
    (fun M ↦ remark513FixedCarrierOrbitAverage
      (definition57ExactFErrorRemark513NormalizedRepresentative
        parameters ell s M).1 rawTerm)
    (by
      intro first second hequivalent
      obtain ⟨iso⟩ := hequivalent
      let normalizedIso : LabeledMoleculeIso
          (definition57ExactFErrorRemark513NormalizedRepresentative
            parameters ell s first).1
          (definition57ExactFErrorRemark513NormalizedRepresentative
            parameters ell s second).1 :=
        (definition57ExactFErrorRemark513NormalizationIso
            parameters ell s first).symm.trans
          (iso.trans
            (definition57ExactFErrorRemark513NormalizationIso
              parameters ell s second))
      exact remark513FixedCarrierOrbitAverage_eq_of_normalized_iso
        normalizedIso
        (definition57ExactFErrorRemark513NormalizedRepresentative_isNormalized
          parameters ell s first)
        (definition57ExactFErrorRemark513NormalizedRepresentative_isNormalized
          parameters ell s second)
        rawTerm rawInvariant)

/-! ## Representative formulas and the printed factorial denominator -/

@[simp] theorem definition511FRemark513Average_class
    (parameters : Definition57Parameters) (ell s : ℕ)
    (rawTerm : LabeledMolecule → ℝ)
    (rawInvariant : Remark513PhysicalInvariant rawTerm)
    (M : Definition57ExactF parameters ell s) :
    definition511FRemark513Average parameters ell s rawTerm rawInvariant
        (definition511FClass parameters ell s M) =
      remark513FixedCarrierOrbitAverage
        (definition57ExactFRemark513NormalizedRepresentative
          parameters ell s M).1 rawTerm :=
  rfl

@[simp] theorem definition511FErrorRemark513Average_class
    (parameters : Definition57Parameters) (ell s : ℕ)
    (rawTerm : LabeledMolecule → ℝ)
    (rawInvariant : Remark513PhysicalInvariant rawTerm)
    (M : Definition57ExactFError parameters ell s) :
    definition511FErrorRemark513Average parameters ell s rawTerm rawInvariant
        (definition511FErrorClass parameters ell s M) =
      remark513FixedCarrierOrbitAverage
        (definition57ExactFErrorRemark513NormalizedRepresentative
          parameters ell s M).1 rawTerm :=
  rfl

/-- Any normalized regular representative Definition-3.3 isomorphic to the
input representative computes the same quotient average.  Thus the
canonical increasing normalization used in the definition is not a
mathematical choice in the resulting value. -/
theorem definition511FRemark513Average_class_eq_of_normalized_iso
    (parameters : Definition57Parameters) (ell s : ℕ)
    (rawTerm : LabeledMolecule → ℝ)
    (rawInvariant : Remark513PhysicalInvariant rawTerm)
    (M normalized : Definition57ExactF parameters ell s)
    (iso : LabeledMoleculeIso M.1 normalized.1)
    (normalizedLabels : Remark513NormalizedLabelSet normalized.1) :
    definition511FRemark513Average parameters ell s rawTerm rawInvariant
        (definition511FClass parameters ell s M) =
      remark513FixedCarrierOrbitAverage normalized.1 rawTerm := by
  rw [definition511FRemark513Average_class]
  exact remark513FixedCarrierOrbitAverage_eq_of_normalized_iso
    ((definition57ExactFRemark513NormalizationIso
        parameters ell s M).symm.trans iso)
    (definition57ExactFRemark513NormalizedRepresentative_isNormalized
      parameters ell s M)
    normalizedLabels rawTerm rawInvariant

/-- The regular quotient average may be computed using any normalized
representative of the same Definition-5.11 class. -/
theorem definition511FRemark513Average_class_eq_of_normalized_same_class
    (parameters : Definition57Parameters) (ell s : ℕ)
    (rawTerm : LabeledMolecule → ℝ)
    (rawInvariant : Remark513PhysicalInvariant rawTerm)
    (M normalized : Definition57ExactF parameters ell s)
    (sameClass : definition511FClass parameters ell s M =
      definition511FClass parameters ell s normalized)
    (normalizedLabels : Remark513NormalizedLabelSet normalized.1) :
    definition511FRemark513Average parameters ell s rawTerm rawInvariant
        (definition511FClass parameters ell s M) =
      remark513FixedCarrierOrbitAverage normalized.1 rawTerm := by
  obtain ⟨iso⟩ :=
    (definition511FClass_eq_iff parameters ell s M normalized).mp sameClass
  exact definition511FRemark513Average_class_eq_of_normalized_iso
    parameters ell s rawTerm rawInvariant M normalized iso normalizedLabels

/-- Any normalized error representative Definition-3.3 isomorphic to the
input representative computes the same quotient average. -/
theorem definition511FErrorRemark513Average_class_eq_of_normalized_iso
    (parameters : Definition57Parameters) (ell s : ℕ)
    (rawTerm : LabeledMolecule → ℝ)
    (rawInvariant : Remark513PhysicalInvariant rawTerm)
    (M normalized : Definition57ExactFError parameters ell s)
    (iso : LabeledMoleculeIso M.1 normalized.1)
    (normalizedLabels : Remark513NormalizedLabelSet normalized.1) :
    definition511FErrorRemark513Average
        parameters ell s rawTerm rawInvariant
        (definition511FErrorClass parameters ell s M) =
      remark513FixedCarrierOrbitAverage normalized.1 rawTerm := by
  rw [definition511FErrorRemark513Average_class]
  exact remark513FixedCarrierOrbitAverage_eq_of_normalized_iso
    ((definition57ExactFErrorRemark513NormalizationIso
        parameters ell s M).symm.trans iso)
    (definition57ExactFErrorRemark513NormalizedRepresentative_isNormalized
      parameters ell s M)
    normalizedLabels rawTerm rawInvariant

/-- The error quotient average may be computed using any normalized
representative of the same Definition-5.11 class. -/
theorem
    definition511FErrorRemark513Average_class_eq_of_normalized_same_class
    (parameters : Definition57Parameters) (ell s : ℕ)
    (rawTerm : LabeledMolecule → ℝ)
    (rawInvariant : Remark513PhysicalInvariant rawTerm)
    (M normalized : Definition57ExactFError parameters ell s)
    (sameClass : definition511FErrorClass parameters ell s M =
      definition511FErrorClass parameters ell s normalized)
    (normalizedLabels : Remark513NormalizedLabelSet normalized.1) :
    definition511FErrorRemark513Average
        parameters ell s rawTerm rawInvariant
        (definition511FErrorClass parameters ell s M) =
      remark513FixedCarrierOrbitAverage normalized.1 rawTerm := by
  obtain ⟨iso⟩ :=
    (definition511FErrorClass_eq_iff
      parameters ell s M normalized).mp sameClass
  exact definition511FErrorRemark513Average_class_eq_of_normalized_iso
    parameters ell s rawTerm rawInvariant M normalized iso normalizedLabels

/-- The regular class average has exactly the printed denominator
`(|M|_p - s)!`. -/
theorem definition511FRemark513Average_class_eq_sum_div_factorial
    (parameters : Definition57Parameters) (ell s : ℕ)
    (rawTerm : LabeledMolecule → ℝ)
    (rawInvariant : Remark513PhysicalInvariant rawTerm)
    (M : Definition57ExactF parameters ell s) :
    definition511FRemark513Average parameters ell s rawTerm rawInvariant
        (definition511FClass parameters ell s M) =
      remark513FixedCarrierOrbitSum
          (definition57ExactFRemark513NormalizedRepresentative
            parameters ell s M).1 rawTerm /
        ((M.1.data.incidence.particleLineNumber - s).factorial : ℝ) := by
  rw [definition511FRemark513Average_class]
  exact remark513FixedCarrierOrbitAverage_eq_paperDenominator
    (definition57ExactFRemark513NormalizedRepresentative
      parameters ell s M).1 rawTerm s
    (remark513NormalizedRepresentative_rootLabelSet M.1 s
      (definition57ExactF_rootLabelSet_eq_Icc parameters ell s M))

/-- The error class average has exactly the printed denominator
`(|M|_p - s)!`. -/
theorem definition511FErrorRemark513Average_class_eq_sum_div_factorial
    (parameters : Definition57Parameters) (ell s : ℕ)
    (rawTerm : LabeledMolecule → ℝ)
    (rawInvariant : Remark513PhysicalInvariant rawTerm)
    (M : Definition57ExactFError parameters ell s) :
    definition511FErrorRemark513Average
        parameters ell s rawTerm rawInvariant
        (definition511FErrorClass parameters ell s M) =
      remark513FixedCarrierOrbitSum
          (definition57ExactFErrorRemark513NormalizedRepresentative
            parameters ell s M).1 rawTerm /
        ((M.1.data.incidence.particleLineNumber - s).factorial : ℝ) := by
  rw [definition511FErrorRemark513Average_class]
  exact remark513FixedCarrierOrbitAverage_eq_paperDenominator
    (definition57ExactFErrorRemark513NormalizedRepresentative
      parameters ell s M).1 rawTerm s
    (remark513NormalizedRepresentative_rootLabelSet M.1 s
      (definition57ExactFError_rootLabelSet_eq_Icc parameters ell s M))

/-- The regular class formula with the denominator placed in every summand,
as in the finite average displayed in equation (5.34). -/
theorem definition511FRemark513Average_class_eq_sum_term_div_factorial
    (parameters : Definition57Parameters) (ell s : ℕ)
    (rawTerm : LabeledMolecule → ℝ)
    (rawInvariant : Remark513PhysicalInvariant rawTerm)
    (M : Definition57ExactF parameters ell s) :
    definition511FRemark513Average parameters ell s rawTerm rawInvariant
        (definition511FClass parameters ell s M) =
      ∑ permutation : NonrootLinePermutation
          (definition57ExactFRemark513NormalizedRepresentative
            parameters ell s M).1,
        rawTerm
            ((definition57ExactFRemark513NormalizedRepresentative
              parameters ell s M).1.relabelByNonrootPermutation
                permutation) /
          ((M.1.data.incidence.particleLineNumber - s).factorial : ℝ) := by
  rw [definition511FRemark513Average_class,
    remark513FixedCarrierOrbitAverage_eq_sum_term_div_factorial,
    nonrootLineNumber_eq_particleLineNumber_sub_of_rootLabelSet_eq_Icc
      (definition57ExactFRemark513NormalizedRepresentative
        parameters ell s M).1 s
      (remark513NormalizedRepresentative_rootLabelSet M.1 s
        (definition57ExactF_rootLabelSet_eq_Icc parameters ell s M))]
  apply Finset.sum_congr rfl
  intro permutation _
  rw [show
    (definition57ExactFRemark513NormalizedRepresentative
        parameters ell s M).1.data.incidence.particleLineNumber =
      M.1.data.incidence.particleLineNumber from
    congrArg (fun data : MoleculeData ↦ data.incidence.particleLineNumber)
      (definition57ExactFRemark513NormalizedRepresentative_data
        parameters ell s M)]

/-- The error class formula with the denominator placed in every summand. -/
theorem definition511FErrorRemark513Average_class_eq_sum_term_div_factorial
    (parameters : Definition57Parameters) (ell s : ℕ)
    (rawTerm : LabeledMolecule → ℝ)
    (rawInvariant : Remark513PhysicalInvariant rawTerm)
    (M : Definition57ExactFError parameters ell s) :
    definition511FErrorRemark513Average
        parameters ell s rawTerm rawInvariant
        (definition511FErrorClass parameters ell s M) =
      ∑ permutation : NonrootLinePermutation
          (definition57ExactFErrorRemark513NormalizedRepresentative
            parameters ell s M).1,
        rawTerm
            ((definition57ExactFErrorRemark513NormalizedRepresentative
              parameters ell s M).1.relabelByNonrootPermutation
                permutation) /
          ((M.1.data.incidence.particleLineNumber - s).factorial : ℝ) := by
  rw [definition511FErrorRemark513Average_class,
    remark513FixedCarrierOrbitAverage_eq_sum_term_div_factorial,
    nonrootLineNumber_eq_particleLineNumber_sub_of_rootLabelSet_eq_Icc
      (definition57ExactFErrorRemark513NormalizedRepresentative
        parameters ell s M).1 s
      (remark513NormalizedRepresentative_rootLabelSet M.1 s
        (definition57ExactFError_rootLabelSet_eq_Icc parameters ell s M))]
  apply Finset.sum_congr rfl
  intro permutation _
  rw [show
    (definition57ExactFErrorRemark513NormalizedRepresentative
        parameters ell s M).1.data.incidence.particleLineNumber =
      M.1.data.incidence.particleLineNumber from
    congrArg (fun data : MoleculeData ↦ data.incidence.particleLineNumber)
      (definition57ExactFErrorRemark513NormalizedRepresentative_data
        parameters ell s M)]

end

end Boltzmann.HardSphere
