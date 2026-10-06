module

public import Boltzmann.HardSphere.Remark513Definition511SubtypeAverage

/-!
# Direct Definition-5.11 descent for invariant subtype terms

Remark 5.13 distinguishes two situations.  A representative term which is
not constant under Definition-3.3 equivalence must be normalized and averaged
over the non-root label orbit.  A term which is already invariant under the
full Definition-3.3 relation descends directly to the quotient; its orbit
average then collapses to that descended value.

This file formalizes the second situation for parameterized terms whose
natural domain is one of the exact Definition-5.7 representative subtypes.
The invariance hypothesis uses `LabeledMoleculeIso`, which preserves the full
molecule data and every root label but may rename non-root labels.  This is
strictly the equivalence relation used by Definition 5.11, rather than the
stronger all-label-preserving physical isomorphism used by the generic
Remark-5.13 average.

No equation-(5.32) operator, realization family, integrability theorem, or
outer class sum is supplied here.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open Boltzmann.Molecule

noncomputable section

universe u

/-! ## Invariance under the Definition-3.3 relation -/

/-- Pointwise invariance of an exact regular subtype term under the complete
Definition-3.3 representative isomorphism. -/
def Definition57ExactFPointwiseLabeledInvariant {α : Type u}
    {parameters : Definition57Parameters} {ell s : ℕ}
    (rawTerm : Definition57ExactF parameters ell s → α → ℝ) : Prop :=
  ∀ parameter (source target : Definition57ExactF parameters ell s),
    LabeledMoleculeIso source.1 target.1 →
      rawTerm source parameter = rawTerm target parameter

/-- The analogous Definition-3.3 invariance condition for exact error
representatives. -/
def Definition57ExactFErrorPointwiseLabeledInvariant {α : Type u}
    {parameters : Definition57Parameters} {ell s : ℕ}
    (rawTerm : Definition57ExactFError parameters ell s → α → ℝ) : Prop :=
  ∀ parameter (source target : Definition57ExactFError parameters ell s),
    LabeledMoleculeIso source.1 target.1 →
      rawTerm source parameter = rawTerm target parameter

/-- Definition-3.3 invariance implies the stronger-isomorphism premise used
by the regular Remark-5.13 subtype average. -/
theorem Definition57ExactFPointwiseLabeledInvariant.physicalInvariant
    {α : Type u} {parameters : Definition57Parameters} {ell s : ℕ}
    {rawTerm : Definition57ExactF parameters ell s → α → ℝ}
    (invariant : Definition57ExactFPointwiseLabeledInvariant rawTerm) :
    Definition57ExactFPointwisePhysicalInvariant rawTerm := by
  intro parameter source target iso
  exact invariant parameter source target iso.toLabeledMoleculeIso

/-- The corresponding implication for exact error representatives. -/
theorem Definition57ExactFErrorPointwiseLabeledInvariant.physicalInvariant
    {α : Type u} {parameters : Definition57Parameters} {ell s : ℕ}
    {rawTerm : Definition57ExactFError parameters ell s → α → ℝ}
    (invariant : Definition57ExactFErrorPointwiseLabeledInvariant rawTerm) :
    Definition57ExactFErrorPointwisePhysicalInvariant rawTerm := by
  intro parameter source target iso
  exact invariant parameter source target iso.toLabeledMoleculeIso

@[simp]
theorem definition57ExactFRemark513ExtendedPointwiseTerm_coe
    {α : Type u} (parameters : Definition57Parameters) (ell s : ℕ)
    (rawTerm : Definition57ExactF parameters ell s → α → ℝ)
    (M : Definition57ExactF parameters ell s) (parameter : α) :
    definition57ExactFRemark513ExtendedPointwiseTerm parameters ell s rawTerm
        M.1 parameter = rawTerm M parameter := by
  simp only [definition57ExactFRemark513ExtendedPointwiseTerm,
    dite_eq_left M.2]

@[simp]
theorem definition57ExactFErrorRemark513ExtendedPointwiseTerm_coe
    {α : Type u} (parameters : Definition57Parameters) (ell s : ℕ)
    (rawTerm : Definition57ExactFError parameters ell s → α → ℝ)
    (M : Definition57ExactFError parameters ell s) (parameter : α) :
    definition57ExactFErrorRemark513ExtendedPointwiseTerm parameters ell s
        rawTerm M.1 parameter = rawTerm M parameter := by
  simp only [definition57ExactFErrorRemark513ExtendedPointwiseTerm,
    dite_eq_left M.2]

/-! ## Direct quotient lifts -/

/-- Direct pointwise descent of an invariant exact regular term to its
Definition-5.11 quotient. -/
noncomputable def definition511FSubtypePointwiseInvariantLift
    {α : Type u} (parameters : Definition57Parameters) (ell s : ℕ)
    (rawTerm : Definition57ExactF parameters ell s → α → ℝ)
    (invariant : Definition57ExactFPointwiseLabeledInvariant rawTerm) :
    Definition511F parameters ell s → α → ℝ :=
  Quotient.lift rawTerm (by
    intro source target equivalent
    funext parameter
    obtain ⟨iso⟩ := equivalent
    exact invariant parameter source target iso)

/-- Direct pointwise descent of an invariant exact error term to its
Definition-5.11 quotient. -/
noncomputable def definition511FErrorSubtypePointwiseInvariantLift
    {α : Type u} (parameters : Definition57Parameters) (ell s : ℕ)
    (rawTerm : Definition57ExactFError parameters ell s → α → ℝ)
    (invariant : Definition57ExactFErrorPointwiseLabeledInvariant rawTerm) :
    Definition511FError parameters ell s → α → ℝ :=
  Quotient.lift rawTerm (by
    intro source target equivalent
    funext parameter
    obtain ⟨iso⟩ := equivalent
    exact invariant parameter source target iso)

@[simp]
theorem definition511FSubtypePointwiseInvariantLift_class
    {α : Type u} (parameters : Definition57Parameters) (ell s : ℕ)
    (rawTerm : Definition57ExactF parameters ell s → α → ℝ)
    (invariant : Definition57ExactFPointwiseLabeledInvariant rawTerm)
    (M : Definition57ExactF parameters ell s) (parameter : α) :
    definition511FSubtypePointwiseInvariantLift parameters ell s rawTerm
        invariant (definition511FClass parameters ell s M) parameter =
      rawTerm M parameter :=
  rfl

@[simp]
theorem definition511FErrorSubtypePointwiseInvariantLift_class
    {α : Type u} (parameters : Definition57Parameters) (ell s : ℕ)
    (rawTerm : Definition57ExactFError parameters ell s → α → ℝ)
    (invariant : Definition57ExactFErrorPointwiseLabeledInvariant rawTerm)
    (M : Definition57ExactFError parameters ell s) (parameter : α) :
    definition511FErrorSubtypePointwiseInvariantLift parameters ell s rawTerm
        invariant (definition511FErrorClass parameters ell s M) parameter =
      rawTerm M parameter :=
  rfl

/-! ## Collapse of the Remark-5.13 averages -/

/-- For a Definition-3.3 invariant regular term, the normalized orbit average
is exactly its direct quotient lift. -/
theorem definition511FRemark513SubtypePointwiseAverage_eq_invariantLift
    {α : Type u} (parameters : Definition57Parameters) (ell s : ℕ)
    (rawTerm : Definition57ExactF parameters ell s → α → ℝ)
    (invariant : Definition57ExactFPointwiseLabeledInvariant rawTerm) :
    definition511FRemark513SubtypePointwiseAverage parameters ell s rawTerm
        invariant.physicalInvariant =
      definition511FSubtypePointwiseInvariantLift parameters ell s rawTerm
        invariant := by
  funext moleculeClass parameter
  refine Quotient.inductionOn moleculeClass ?_
  intro M
  let normalized := definition57ExactFRemark513NormalizedRepresentative
    parameters ell s M
  change remark513FixedCarrierOrbitAverage normalized.1
      (fun N ↦ definition57ExactFRemark513ExtendedPointwiseTerm
        parameters ell s rawTerm N parameter) = rawTerm M parameter
  calc
    remark513FixedCarrierOrbitAverage normalized.1
        (fun N ↦ definition57ExactFRemark513ExtendedPointwiseTerm
          parameters ell s rawTerm N parameter) =
        definition57ExactFRemark513ExtendedPointwiseTerm parameters ell s
          rawTerm normalized.1 parameter := by
      apply remark513FixedCarrierOrbitAverage_eq_of_invariant
      intro permutation
      let relabeled := definition57ExactFRelabelByNonrootPermutation
        parameters ell s normalized permutation
      change definition57ExactFRemark513ExtendedPointwiseTerm parameters ell s
          rawTerm relabeled.1 parameter =
        definition57ExactFRemark513ExtendedPointwiseTerm parameters ell s
          rawTerm normalized.1 parameter
      rw [definition57ExactFRemark513ExtendedPointwiseTerm_coe,
        definition57ExactFRemark513ExtendedPointwiseTerm_coe]
      exact (invariant parameter normalized relabeled
        (normalized.1.relabelByNonrootPermutationIso permutation)).symm
    _ = rawTerm normalized parameter := by
      simp only [definition57ExactFRemark513ExtendedPointwiseTerm,
        dite_eq_left normalized.2]
    _ = rawTerm M parameter :=
      (invariant parameter M normalized
        (definition57ExactFRemark513NormalizationIso
          parameters ell s M)).symm

/-- For a Definition-3.3 invariant error term, the normalized orbit average
likewise collapses to the direct quotient lift. -/
theorem definition511FErrorRemark513SubtypePointwiseAverage_eq_invariantLift
    {α : Type u} (parameters : Definition57Parameters) (ell s : ℕ)
    (rawTerm : Definition57ExactFError parameters ell s → α → ℝ)
    (invariant : Definition57ExactFErrorPointwiseLabeledInvariant rawTerm) :
    definition511FErrorRemark513SubtypePointwiseAverage parameters ell s
        rawTerm invariant.physicalInvariant =
      definition511FErrorSubtypePointwiseInvariantLift parameters ell s
        rawTerm invariant := by
  funext moleculeClass parameter
  refine Quotient.inductionOn moleculeClass ?_
  intro M
  let normalized := definition57ExactFErrorRemark513NormalizedRepresentative
    parameters ell s M
  change remark513FixedCarrierOrbitAverage normalized.1
      (fun N ↦ definition57ExactFErrorRemark513ExtendedPointwiseTerm
        parameters ell s rawTerm N parameter) = rawTerm M parameter
  calc
    remark513FixedCarrierOrbitAverage normalized.1
        (fun N ↦ definition57ExactFErrorRemark513ExtendedPointwiseTerm
          parameters ell s rawTerm N parameter) =
        definition57ExactFErrorRemark513ExtendedPointwiseTerm parameters ell s
          rawTerm normalized.1 parameter := by
      apply remark513FixedCarrierOrbitAverage_eq_of_invariant
      intro permutation
      let relabeled := definition57ExactFErrorRelabelByNonrootPermutation
        parameters ell s normalized permutation
      change definition57ExactFErrorRemark513ExtendedPointwiseTerm
          parameters ell s rawTerm relabeled.1 parameter =
        definition57ExactFErrorRemark513ExtendedPointwiseTerm
          parameters ell s rawTerm normalized.1 parameter
      rw [definition57ExactFErrorRemark513ExtendedPointwiseTerm_coe,
        definition57ExactFErrorRemark513ExtendedPointwiseTerm_coe]
      exact (invariant parameter normalized relabeled
        (normalized.1.relabelByNonrootPermutationIso permutation)).symm
    _ = rawTerm normalized parameter := by
      simp only [definition57ExactFErrorRemark513ExtendedPointwiseTerm,
        dite_eq_left normalized.2]
    _ = rawTerm M parameter :=
      (invariant parameter M normalized
        (definition57ExactFErrorRemark513NormalizationIso
          parameters ell s M)).symm

end

end Boltzmann.HardSphere
