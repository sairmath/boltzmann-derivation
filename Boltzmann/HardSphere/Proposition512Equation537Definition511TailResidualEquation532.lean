import Boltzmann.HardSphere.Proposition512Equation537Definition511TailResidualNormalization
import Boltzmann.HardSphere.Remark513Equation534PhysicalDefinition511

/-!
# Equation (5.32) on residual tail-placement fibers

The strict physical residual fibers after equation (5.37) remember the
placement of a fixed set of nonroot physical labels.  The physical covariance
proved for equation (5.32) makes its signed integrated term well-defined on
these strict quotient fibers.  It does not make the term constant when the
nonroot labels are permuted: Remark 5.13 explicitly warns that the signed
Penrose term is the exceptional nonconstant representative term.

This file therefore keeps the finite placement multiplicity.  First, a
pointwise physically invariant term on exact representatives is descended to
the strict retained quotient and then to each residual tail-placement fiber.
For a normalized anchor, its finite `permutationSum` is exactly the
Definition-5.11 Remark-5.13 orbit numerator.  Specializing the invariant term
to the physical-coordinate equation-(5.32) construction gives the precise
regular and exact-error bridges

`Definition-5.11 value = residual permutation sum / (|M|_p - s)!`.

If the residual placement map is faithful, the numerator can additionally be
written as the actual residual-fiber `tsum`.  Without faithfulness, the
permutation sum remains the correct object because it retains the multiplicity
of strict classes in the fixed-carrier orbit.  No `TermConstant` instance,
raw signed-term constancy, chart-compatibility existence, integrability, or
summability outside these finite fibers is asserted.

The exact-error specialization below concerns the signed auxiliary
equation-(5.32) term already constructed on physical Definition-5.11 error
classes.  It is not the paper's upper error term, which uses the absolute
operator and has a separate Definition-5.11 development.
-/

namespace Boltzmann.HardSphere

open Boltzmann.Molecule
open scoped BigOperators

noncomputable section

universe u

/-! ## Physically invariant terms on strict retained classes -/

/-- Descend a pointwise physically invariant regular exact-representative
term to the strict physical retained quotient. -/
noncomputable def definition537PhysicalRegularRetainedPointwiseTerm
    {α : Type u} {N ell s : ℕ} {parameters : Definition57Parameters}
    (rawTerm : Definition57ExactF parameters ell s → α → ℝ)
    (rawInvariant : Definition57ExactFPointwisePhysicalInvariant rawTerm)
    (parameter : α) :
    Definition510Equation517PhysicalRegularRetainedClass
      N ell s parameters → ℝ :=
  fun retainedClass ↦
    Quotient.lift
      (fun retained ↦
        rawTerm
          (definition510Equation517PhysicalRegularRetainedToExactF retained)
          parameter)
      (by
        intro first second equivalent
        obtain ⟨iso⟩ := equivalent
        exact rawInvariant parameter
          (definition510Equation517PhysicalRegularRetainedToExactF first)
          (definition510Equation517PhysicalRegularRetainedToExactF second)
          iso)
      (definition510Equation517PhysicalRegularRetainedClassRepresentativeEquiv
        N ell s parameters retainedClass)

/-- Descend a pointwise physically invariant exact-error term to the strict
physical retained quotient. -/
noncomputable def definition537PhysicalErrorRetainedPointwiseTerm
    {α : Type u} {N ell s : ℕ} {parameters : Definition57Parameters}
    (rawTerm : Definition57ExactFError parameters ell s → α → ℝ)
    (rawInvariant : Definition57ExactFErrorPointwisePhysicalInvariant rawTerm)
    (parameter : α) :
    Definition510Equation517PhysicalErrorRetainedClass
      N ell s parameters → ℝ :=
  fun retainedClass ↦
    Quotient.lift
      (fun retained ↦
        rawTerm
          (definition510Equation517PhysicalErrorRetainedToExactFError retained)
          parameter)
      (by
        intro first second equivalent
        obtain ⟨iso⟩ := equivalent
        exact rawInvariant parameter
          (definition510Equation517PhysicalErrorRetainedToExactFError first)
          (definition510Equation517PhysicalErrorRetainedToExactFError second)
          iso)
      (definition510Equation517PhysicalErrorRetainedClassRepresentativeEquiv
        N ell s parameters retainedClass)

@[simp]
theorem definition537PhysicalRegularRetainedPointwiseTerm_mk
    {α : Type u} {N ell s : ℕ} {parameters : Definition57Parameters}
    (rawTerm : Definition57ExactF parameters ell s → α → ℝ)
    (rawInvariant : Definition57ExactFPointwisePhysicalInvariant rawTerm)
    (parameter : α)
    (retained : Definition510Equation517PhysicalRetainedRepresentative
      N ell s parameters)
    (regular : Definition57PhysicalExactIsFRepresentative
      parameters ell s retained.1) :
    definition537PhysicalRegularRetainedPointwiseTerm rawTerm rawInvariant
        parameter
        ⟨definition510Equation517PhysicalRetainedClass retained, regular⟩ =
      rawTerm ⟨retained.1, regular.1⟩ parameter :=
  rfl

@[simp]
theorem definition537PhysicalErrorRetainedPointwiseTerm_mk
    {α : Type u} {N ell s : ℕ} {parameters : Definition57Parameters}
    (rawTerm : Definition57ExactFError parameters ell s → α → ℝ)
    (rawInvariant : Definition57ExactFErrorPointwisePhysicalInvariant rawTerm)
    (parameter : α)
    (retained : Definition510Equation517PhysicalRetainedRepresentative
      N ell s parameters)
    (error : Definition57PhysicalExactIsFErrorRepresentative
      parameters ell s retained.1) :
    definition537PhysicalErrorRetainedPointwiseTerm rawTerm rawInvariant
        parameter
        ⟨definition510Equation517PhysicalRetainedClass retained, error⟩ =
      rawTerm ⟨retained.1, error.1⟩ parameter :=
  rfl

/-! ## Restriction to residual tail-placement fibers -/

/-- The residual regular term induced by a physically invariant exact term. -/
noncomputable def definition537PhysicalRegularTailPlacementPointwiseTerm
    {α : Type u} {parameters : Definition57Parameters} {ell s n : ℕ}
    {definition511Class : Definition511F parameters ell s}
    {subset : Definition537PhysicalRegularAdmissibleTailSubset n
      definition511Class}
    (rawTerm : Definition57ExactF parameters ell s → α → ℝ)
    (rawInvariant : Definition57ExactFPointwisePhysicalInvariant rawTerm)
    (parameter : α) :
    Definition537PhysicalRegularTailPlacementFiber subset → ℝ :=
  fun residual ↦
    definition537PhysicalRegularRetainedPointwiseTerm rawTerm rawInvariant
      parameter residual.1.1

/-- The residual exact-error term induced by a physically invariant exact
error term. -/
noncomputable def definition537PhysicalErrorTailPlacementPointwiseTerm
    {α : Type u} {parameters : Definition57Parameters} {ell s n : ℕ}
    {definition511Class : Definition511FError parameters ell s}
    {subset : Definition537PhysicalErrorAdmissibleTailSubset n
      definition511Class}
    (rawTerm : Definition57ExactFError parameters ell s → α → ℝ)
    (rawInvariant : Definition57ExactFErrorPointwisePhysicalInvariant rawTerm)
    (parameter : α) :
    Definition537PhysicalErrorTailPlacementFiber subset → ℝ :=
  fun residual ↦
    definition537PhysicalErrorRetainedPointwiseTerm rawTerm rawInvariant
      parameter residual.1.1

/-! ## Exact evaluation on anchored placement orbits -/

theorem definition537PhysicalRegularTailPlacementPointwiseTerm_permutationToFiber
    {α : Type u} {parameters : Definition57Parameters} {ell s n : ℕ}
    {definition511Class : Definition511F parameters ell s}
    {subset : Definition537PhysicalRegularAdmissibleTailSubset n
      definition511Class}
    (rawTerm : Definition57ExactF parameters ell s → α → ℝ)
    (rawInvariant : Definition57ExactFPointwisePhysicalInvariant rawTerm)
    (parameter : α)
    (anchor : Definition537PhysicalRegularTailPlacementAnchor
      definition511Class subset)
    (permutation : NonrootLinePermutation anchor.representative.1) :
    definition537PhysicalRegularTailPlacementPointwiseTerm
        rawTerm rawInvariant parameter
        (anchor.permutationToFiber permutation) =
      rawTerm
        ⟨(anchor.relabeledRepresentative permutation).1,
          (anchor.relabeledRepresentative_regular permutation).1⟩
        parameter := by
  rfl

theorem definition537PhysicalErrorTailPlacementPointwiseTerm_permutationToFiber
    {α : Type u} {parameters : Definition57Parameters} {ell s n : ℕ}
    {definition511Class : Definition511FError parameters ell s}
    {subset : Definition537PhysicalErrorAdmissibleTailSubset n
      definition511Class}
    (rawTerm : Definition57ExactFError parameters ell s → α → ℝ)
    (rawInvariant : Definition57ExactFErrorPointwisePhysicalInvariant rawTerm)
    (parameter : α)
    (anchor : Definition537PhysicalErrorTailPlacementAnchor
      definition511Class subset)
    (permutation : NonrootLinePermutation anchor.representative.1) :
    definition537PhysicalErrorTailPlacementPointwiseTerm
        rawTerm rawInvariant parameter
        (anchor.permutationToFiber permutation) =
      rawTerm
        ⟨(anchor.relabeledRepresentative permutation).1,
          (anchor.relabeledRepresentative_error permutation).1⟩
        parameter := by
  rfl

/-- The regular residual permutation sum is literally the fixed-carrier raw
representative sum, with physical covariance used only for quotient descent. -/
theorem definition537PhysicalRegular_permutationSum_eq_rawTerm_sum
    {α : Type u} {parameters : Definition57Parameters} {ell s n : ℕ}
    {definition511Class : Definition511F parameters ell s}
    {subset : Definition537PhysicalRegularAdmissibleTailSubset n
      definition511Class}
    (rawTerm : Definition57ExactF parameters ell s → α → ℝ)
    (rawInvariant : Definition57ExactFPointwisePhysicalInvariant rawTerm)
    (parameter : α)
    (anchor : Definition537PhysicalRegularTailPlacementAnchor
      definition511Class subset) :
    anchor.permutationSum
        (definition537PhysicalRegularTailPlacementPointwiseTerm
          rawTerm rawInvariant parameter) =
      ∑ permutation : NonrootLinePermutation anchor.representative.1,
        rawTerm
          ⟨(anchor.relabeledRepresentative permutation).1,
            (anchor.relabeledRepresentative_regular permutation).1⟩
          parameter := by
  apply Finset.sum_congr rfl
  intro permutation _
  exact definition537PhysicalRegularTailPlacementPointwiseTerm_permutationToFiber
    rawTerm rawInvariant parameter anchor permutation

/-- The analogous exact fixed-carrier formula for the error residual sum. -/
theorem definition537PhysicalError_permutationSum_eq_rawTerm_sum
    {α : Type u} {parameters : Definition57Parameters} {ell s n : ℕ}
    {definition511Class : Definition511FError parameters ell s}
    {subset : Definition537PhysicalErrorAdmissibleTailSubset n
      definition511Class}
    (rawTerm : Definition57ExactFError parameters ell s → α → ℝ)
    (rawInvariant : Definition57ExactFErrorPointwisePhysicalInvariant rawTerm)
    (parameter : α)
    (anchor : Definition537PhysicalErrorTailPlacementAnchor
      definition511Class subset) :
    anchor.permutationSum
        (definition537PhysicalErrorTailPlacementPointwiseTerm
          rawTerm rawInvariant parameter) =
      ∑ permutation : NonrootLinePermutation anchor.representative.1,
        rawTerm
          ⟨(anchor.relabeledRepresentative permutation).1,
            (anchor.relabeledRepresentative_error permutation).1⟩
          parameter := by
  apply Finset.sum_congr rfl
  intro permutation _
  exact definition537PhysicalErrorTailPlacementPointwiseTerm_permutationToFiber
    rawTerm rawInvariant parameter anchor permutation

/-! ## Definition-5.11 averages computed on normalized residual anchors -/

/-- A normalized regular residual anchor computes the Definition-5.11
Remark-5.13 average.  The numerator is the multiplicity-sensitive residual
permutation sum; no constancy of the representative term is used. -/
theorem
    definition511FRemark513SubtypePointwiseAverage_eq_residualPermutationSum_div_factorial
    {α : Type u} {parameters : Definition57Parameters} {ell s n : ℕ}
    {definition511Class : Definition511F parameters ell s}
    {subset : Definition537PhysicalRegularAdmissibleTailSubset n
      definition511Class}
    (rawTerm : Definition57ExactF parameters ell s → α → ℝ)
    (rawInvariant : Definition57ExactFPointwisePhysicalInvariant rawTerm)
    (parameter : α)
    (anchor : Definition537PhysicalRegularTailPlacementAnchor
      definition511Class subset)
    (normalized : Remark513NormalizedLabelSet anchor.representative.1) :
    definition511FRemark513SubtypePointwiseAverage parameters ell s
        rawTerm rawInvariant definition511Class parameter =
      anchor.permutationSum
          (definition537PhysicalRegularTailPlacementPointwiseTerm
            rawTerm rawInvariant parameter) /
        ((definition537Definition511FParticleCount definition511Class - s).factorial : ℝ) := by
  let anchorExact : Definition57ExactF parameters ell s :=
    ⟨anchor.representative.1, anchor.regular.1⟩
  have anchorClass_eq :
      definition511FClass parameters ell s anchorExact =
        definition511Class := by
    simpa only [anchorExact,
      definition510Equation517PhysicalRegularRetainedClassToDefinition511F_mk]
      using anchor.definition511_eq
  calc
    definition511FRemark513SubtypePointwiseAverage parameters ell s
        rawTerm rawInvariant definition511Class parameter =
      definition511FRemark513SubtypePointwiseAverage parameters ell s
        rawTerm rawInvariant
        (definition511FClass parameters ell s anchorExact) parameter :=
      congrArg
        (fun moleculeClass ↦
          definition511FRemark513SubtypePointwiseAverage parameters ell s
            rawTerm rawInvariant moleculeClass parameter)
        anchorClass_eq.symm
    _ = anchor.permutationSum
          (definition537PhysicalRegularTailPlacementPointwiseTerm
            rawTerm rawInvariant parameter) /
        ((definition537Definition511FParticleCount
            definition511Class - s).factorial : ℝ) := by
      unfold definition511FRemark513SubtypePointwiseAverage
      unfold definition511FRemark513PointwiseAverage
      calc
        definition511FRemark513Average parameters ell s
            (fun M ↦
              definition57ExactFRemark513ExtendedPointwiseTerm
                parameters ell s rawTerm M parameter)
            ((definition57ExactFRemark513ExtendedPointwiseTerm_physicalInvariant
              parameters ell s rawTerm rawInvariant) parameter)
            (definition511FClass parameters ell s anchorExact) =
          remark513FixedCarrierOrbitAverage anchor.representative.1
            (fun M ↦
              definition57ExactFRemark513ExtendedPointwiseTerm
                parameters ell s rawTerm M parameter) := by
          exact definition511FRemark513Average_class_eq_of_normalized_iso
            parameters ell s
            (fun M ↦
              definition57ExactFRemark513ExtendedPointwiseTerm
                parameters ell s rawTerm M parameter)
            ((definition57ExactFRemark513ExtendedPointwiseTerm_physicalInvariant
              parameters ell s rawTerm rawInvariant) parameter)
            anchorExact anchorExact (LabeledMoleculeIso.refl anchorExact.1)
            normalized
        _ = anchor.permutationSum
              (definition537PhysicalRegularTailPlacementPointwiseTerm
                rawTerm rawInvariant parameter) /
            ((definition537Definition511FParticleCount
                definition511Class - s).factorial : ℝ) := by
          rw [remark513FixedCarrierOrbitAverage,
            anchor.nonrootLineNumber_eq_definition511ParticleCount_sub]
          apply congrArg (fun value : ℝ ↦ value /
            ((definition537Definition511FParticleCount
                definition511Class - s).factorial : ℝ))
          rw [remark513FixedCarrierOrbitSum,
            definition537PhysicalRegular_permutationSum_eq_rawTerm_sum]
          apply Finset.sum_congr rfl
          intro permutation _
          let relabeled : Definition57ExactF parameters ell s :=
            ⟨(anchor.relabeledRepresentative permutation).1,
              (anchor.relabeledRepresentative_regular permutation).1⟩
          change definition57ExactFRemark513ExtendedPointwiseTerm
              parameters ell s rawTerm relabeled.1 parameter =
            rawTerm relabeled parameter
          simp only [definition57ExactFRemark513ExtendedPointwiseTerm,
            dif_pos relabeled.2]

/-- A normalized exact-error residual anchor gives the analogous exact
Definition-5.11 orbit-average formula. -/
theorem
    definition511FErrorRemark513SubtypePointwiseAverage_eq_residualPermutationSum_div_factorial
    {α : Type u} {parameters : Definition57Parameters} {ell s n : ℕ}
    {definition511Class : Definition511FError parameters ell s}
    {subset : Definition537PhysicalErrorAdmissibleTailSubset n
      definition511Class}
    (rawTerm : Definition57ExactFError parameters ell s → α → ℝ)
    (rawInvariant : Definition57ExactFErrorPointwisePhysicalInvariant rawTerm)
    (parameter : α)
    (anchor : Definition537PhysicalErrorTailPlacementAnchor
      definition511Class subset)
    (normalized : Remark513NormalizedLabelSet anchor.representative.1) :
    definition511FErrorRemark513SubtypePointwiseAverage parameters ell s
        rawTerm rawInvariant definition511Class parameter =
      anchor.permutationSum
          (definition537PhysicalErrorTailPlacementPointwiseTerm
            rawTerm rawInvariant parameter) /
        ((definition537Definition511FErrorParticleCount
          definition511Class - s).factorial : ℝ) := by
  let anchorExact : Definition57ExactFError parameters ell s :=
    ⟨anchor.representative.1, anchor.error.1⟩
  have anchorClass_eq :
      definition511FErrorClass parameters ell s anchorExact =
        definition511Class := by
    simpa only [anchorExact,
      definition510Equation517PhysicalErrorRetainedClassToDefinition511FError_mk]
      using anchor.definition511_eq
  calc
    definition511FErrorRemark513SubtypePointwiseAverage parameters ell s
        rawTerm rawInvariant definition511Class parameter =
      definition511FErrorRemark513SubtypePointwiseAverage parameters ell s
        rawTerm rawInvariant
        (definition511FErrorClass parameters ell s anchorExact) parameter :=
      congrArg
        (fun moleculeClass ↦
          definition511FErrorRemark513SubtypePointwiseAverage
            parameters ell s rawTerm rawInvariant moleculeClass parameter)
        anchorClass_eq.symm
    _ = anchor.permutationSum
          (definition537PhysicalErrorTailPlacementPointwiseTerm
            rawTerm rawInvariant parameter) /
        ((definition537Definition511FErrorParticleCount
            definition511Class - s).factorial : ℝ) := by
      unfold definition511FErrorRemark513SubtypePointwiseAverage
      unfold definition511FErrorRemark513PointwiseAverage
      calc
        definition511FErrorRemark513Average parameters ell s
            (fun M ↦
              definition57ExactFErrorRemark513ExtendedPointwiseTerm
                parameters ell s rawTerm M parameter)
            ((definition57ExactFErrorRemark513ExtendedPointwiseTerm_physicalInvariant
              parameters ell s rawTerm rawInvariant) parameter)
            (definition511FErrorClass parameters ell s anchorExact) =
          remark513FixedCarrierOrbitAverage anchor.representative.1
            (fun M ↦
              definition57ExactFErrorRemark513ExtendedPointwiseTerm
                parameters ell s rawTerm M parameter) := by
          exact definition511FErrorRemark513Average_class_eq_of_normalized_iso
            parameters ell s
            (fun M ↦
              definition57ExactFErrorRemark513ExtendedPointwiseTerm
                parameters ell s rawTerm M parameter)
            ((definition57ExactFErrorRemark513ExtendedPointwiseTerm_physicalInvariant
              parameters ell s rawTerm rawInvariant) parameter)
            anchorExact anchorExact (LabeledMoleculeIso.refl anchorExact.1)
            normalized
        _ = anchor.permutationSum
              (definition537PhysicalErrorTailPlacementPointwiseTerm
                rawTerm rawInvariant parameter) /
            ((definition537Definition511FErrorParticleCount
                definition511Class - s).factorial : ℝ) := by
          rw [remark513FixedCarrierOrbitAverage,
            anchor.nonrootLineNumber_eq_definition511ParticleCount_sub]
          apply congrArg (fun value : ℝ ↦ value /
            ((definition537Definition511FErrorParticleCount
                definition511Class - s).factorial : ℝ))
          rw [remark513FixedCarrierOrbitSum,
            definition537PhysicalError_permutationSum_eq_rawTerm_sum]
          apply Finset.sum_congr rfl
          intro permutation _
          let relabeled : Definition57ExactFError parameters ell s :=
            ⟨(anchor.relabeledRepresentative permutation).1,
              (anchor.relabeledRepresentative_error permutation).1⟩
          change definition57ExactFErrorRemark513ExtendedPointwiseTerm
              parameters ell s rawTerm relabeled.1 parameter =
            rawTerm relabeled parameter
          simp only [definition57ExactFErrorRemark513ExtendedPointwiseTerm,
            dif_pos relabeled.2]

/-- Under the already isolated placement-faithfulness boundary, the regular
Definition-5.11 average can be written using the actual residual-fiber
`tsum`, without a representative-term constancy hypothesis. -/
theorem
    definition511FRemark513SubtypePointwiseAverage_eq_residualTsum_div_factorial
    {α : Type u} {parameters : Definition57Parameters} {ell s n : ℕ}
    {definition511Class : Definition511F parameters ell s}
    {subset : Definition537PhysicalRegularAdmissibleTailSubset n
      definition511Class}
    (rawTerm : Definition57ExactF parameters ell s → α → ℝ)
    (rawInvariant : Definition57ExactFPointwisePhysicalInvariant rawTerm)
    (parameter : α)
    (anchor : Definition537PhysicalRegularTailPlacementAnchor
      definition511Class subset)
    (normalized : Remark513NormalizedLabelSet anchor.representative.1)
    (faithful : anchor.Faithful) :
    definition511FRemark513SubtypePointwiseAverage parameters ell s
        rawTerm rawInvariant definition511Class parameter =
      (∑' residual : Definition537PhysicalRegularTailPlacementFiber subset,
          definition537PhysicalRegularTailPlacementPointwiseTerm
            rawTerm rawInvariant parameter residual) /
        ((definition537Definition511FParticleCount
          definition511Class - s).factorial : ℝ) := by
  rw [definition511FRemark513SubtypePointwiseAverage_eq_residualPermutationSum_div_factorial
    rawTerm rawInvariant parameter anchor normalized,
    ← anchor.tsum_eq_permutationSum faithful
      (definition537PhysicalRegularTailPlacementPointwiseTerm
        rawTerm rawInvariant parameter)]

/-- The corresponding faithful residual-`tsum` formula for exact errors. -/
theorem
    definition511FErrorRemark513SubtypePointwiseAverage_eq_residualTsum_div_factorial
    {α : Type u} {parameters : Definition57Parameters} {ell s n : ℕ}
    {definition511Class : Definition511FError parameters ell s}
    {subset : Definition537PhysicalErrorAdmissibleTailSubset n
      definition511Class}
    (rawTerm : Definition57ExactFError parameters ell s → α → ℝ)
    (rawInvariant : Definition57ExactFErrorPointwisePhysicalInvariant rawTerm)
    (parameter : α)
    (anchor : Definition537PhysicalErrorTailPlacementAnchor
      definition511Class subset)
    (normalized : Remark513NormalizedLabelSet anchor.representative.1)
    (faithful : anchor.Faithful) :
    definition511FErrorRemark513SubtypePointwiseAverage parameters ell s
        rawTerm rawInvariant definition511Class parameter =
      (∑' residual : Definition537PhysicalErrorTailPlacementFiber subset,
          definition537PhysicalErrorTailPlacementPointwiseTerm
            rawTerm rawInvariant parameter residual) /
        ((definition537Definition511FErrorParticleCount
          definition511Class - s).factorial : ℝ) := by
  rw [definition511FErrorRemark513SubtypePointwiseAverage_eq_residualPermutationSum_div_factorial
    rawTerm rawInvariant parameter anchor normalized,
    ← anchor.tsum_eq_permutationSum faithful
      (definition537PhysicalErrorTailPlacementPointwiseTerm
        rawTerm rawInvariant parameter)]

/-! ## Physical-coordinate equation-(5.32) specialization -/

/-- The signed physical-coordinate equation-(5.32) term on one regular
residual tail-placement fiber.  All chart, density, operator, and integration
hypotheses used to make this strict-quotient function well-defined remain
visible arguments. -/
noncomputable def definition537PhysicalRegularEquation532ResidualTerm
    {d ell s n : ℕ} (parameters : Definition57Parameters)
    {definition511Class : Definition511F parameters ell s}
    {subset : Definition537PhysicalRegularAdmissibleTailSubset n
      definition511Class}
    {penrose : Definition57CarrierExactPenroseFamily d ell}
    (equation515 : Definition57Equation515CarrierExact d ell penrose)
    (epsilon : ℝ) (tau : PositiveLayerWidth)
    (density : Definition57RealDensityEvolution d)
    (densityInvariant :
      Definition57RealDensityMoleculeDataIsoInvariant density)
    (compatibleFamily :
      Definition57ExactFEquation532PhysicalChartCompatibleFamily
        parameters ell s)
    (integrableFamily :
      Definition57ExactFEquation532PhysicalSignedIntegrableFamily
        parameters s penrose tau density)
    (z : PaperConfiguration d s) :
    Definition537PhysicalRegularTailPlacementFiber subset → ℝ :=
  definition537PhysicalRegularTailPlacementPointwiseTerm
    (definition57ExactFEquation532PhysicalSignedRawTerm parameters s
      penrose epsilon tau density integrableFamily)
    (definition57ExactFEquation532PhysicalSignedRawTerm_physicalInvariant
      parameters s equation515 epsilon tau density densityInvariant
      compatibleFamily integrableFamily)
    z

/-- The exact-error counterpart of the residual signed equation-(5.32)
term. -/
noncomputable def definition537PhysicalErrorEquation532ResidualTerm
    {d ell s n : ℕ} (parameters : Definition57Parameters)
    {definition511Class : Definition511FError parameters ell s}
    {subset : Definition537PhysicalErrorAdmissibleTailSubset n
      definition511Class}
    {penrose : Definition57CarrierExactPenroseFamily d ell}
    (equation515 : Definition57Equation515CarrierExact d ell penrose)
    (epsilon : ℝ) (tau : PositiveLayerWidth)
    (density : Definition57RealDensityEvolution d)
    (densityInvariant :
      Definition57RealDensityMoleculeDataIsoInvariant density)
    (compatibleFamily :
      Definition57ExactFErrorEquation532PhysicalChartCompatibleFamily
        parameters ell s)
    (integrableFamily :
      Definition57ExactFErrorEquation532PhysicalSignedIntegrableFamily
        parameters s penrose tau density)
    (z : PaperConfiguration d s) :
    Definition537PhysicalErrorTailPlacementFiber subset → ℝ :=
  definition537PhysicalErrorTailPlacementPointwiseTerm
    (definition57ExactFErrorEquation532PhysicalSignedRawTerm parameters s
      penrose epsilon tau density integrableFamily)
    (definition57ExactFErrorEquation532PhysicalSignedRawTerm_physicalInvariant
      parameters s equation515 epsilon tau density densityInvariant
      compatibleFamily integrableFamily)
    z

/-- On an anchored placement, the residual regular term is exactly the raw
signed integrated equation-(5.32) term of the corresponding relabeled
representative.  This is an evaluation formula, not a constancy statement. -/
theorem definition537PhysicalRegularEquation532ResidualTerm_permutationToFiber
    {d ell s n : ℕ} (parameters : Definition57Parameters)
    {definition511Class : Definition511F parameters ell s}
    {subset : Definition537PhysicalRegularAdmissibleTailSubset n
      definition511Class}
    {penrose : Definition57CarrierExactPenroseFamily d ell}
    (equation515 : Definition57Equation515CarrierExact d ell penrose)
    (epsilon : ℝ) (tau : PositiveLayerWidth)
    (density : Definition57RealDensityEvolution d)
    (densityInvariant :
      Definition57RealDensityMoleculeDataIsoInvariant density)
    (compatibleFamily :
      Definition57ExactFEquation532PhysicalChartCompatibleFamily
        parameters ell s)
    (integrableFamily :
      Definition57ExactFEquation532PhysicalSignedIntegrableFamily
        parameters s penrose tau density)
    (z : PaperConfiguration d s)
    (anchor : Definition537PhysicalRegularTailPlacementAnchor
      definition511Class subset)
    (permutation : NonrootLinePermutation anchor.representative.1) :
    definition537PhysicalRegularEquation532ResidualTerm parameters
        equation515 epsilon tau density densityInvariant compatibleFamily
        integrableFamily z (anchor.permutationToFiber permutation) =
      definition57ExactFEquation532PhysicalSignedRawTerm parameters s
        penrose epsilon tau density integrableFamily
        ⟨(anchor.relabeledRepresentative permutation).1,
          (anchor.relabeledRepresentative_regular permutation).1⟩ z := by
  rfl

/-- Exact evaluation of the error residual term on its anchored placement
map. -/
theorem definition537PhysicalErrorEquation532ResidualTerm_permutationToFiber
    {d ell s n : ℕ} (parameters : Definition57Parameters)
    {definition511Class : Definition511FError parameters ell s}
    {subset : Definition537PhysicalErrorAdmissibleTailSubset n
      definition511Class}
    {penrose : Definition57CarrierExactPenroseFamily d ell}
    (equation515 : Definition57Equation515CarrierExact d ell penrose)
    (epsilon : ℝ) (tau : PositiveLayerWidth)
    (density : Definition57RealDensityEvolution d)
    (densityInvariant :
      Definition57RealDensityMoleculeDataIsoInvariant density)
    (compatibleFamily :
      Definition57ExactFErrorEquation532PhysicalChartCompatibleFamily
        parameters ell s)
    (integrableFamily :
      Definition57ExactFErrorEquation532PhysicalSignedIntegrableFamily
        parameters s penrose tau density)
    (z : PaperConfiguration d s)
    (anchor : Definition537PhysicalErrorTailPlacementAnchor
      definition511Class subset)
    (permutation : NonrootLinePermutation anchor.representative.1) :
    definition537PhysicalErrorEquation532ResidualTerm parameters
        equation515 epsilon tau density densityInvariant compatibleFamily
        integrableFamily z (anchor.permutationToFiber permutation) =
      definition57ExactFErrorEquation532PhysicalSignedRawTerm parameters s
        penrose epsilon tau density integrableFamily
        ⟨(anchor.relabeledRepresentative permutation).1,
          (anchor.relabeledRepresentative_error permutation).1⟩ z := by
  rfl

/-- The regular physical Definition-5.11 equation-(5.32) value used in
equation (5.34) is exactly the normalized residual placement sum divided by
the paper factorial. -/
theorem
    definition511FEquation532PhysicalSignedTerm_eq_residualPermutationSum_div_factorial
    {d ell s n : ℕ} (parameters : Definition57Parameters)
    {definition511Class : Definition511F parameters ell s}
    {subset : Definition537PhysicalRegularAdmissibleTailSubset n
      definition511Class}
    {penrose : Definition57CarrierExactPenroseFamily d ell}
    (equation515 : Definition57Equation515CarrierExact d ell penrose)
    (epsilon : ℝ) (tau : PositiveLayerWidth)
    (density : Definition57RealDensityEvolution d)
    (densityInvariant :
      Definition57RealDensityMoleculeDataIsoInvariant density)
    (compatibleFamily :
      Definition57ExactFEquation532PhysicalChartCompatibleFamily
        parameters ell s)
    (integrableFamily :
      Definition57ExactFEquation532PhysicalSignedIntegrableFamily
        parameters s penrose tau density)
    (z : PaperConfiguration d s)
    (anchor : Definition537PhysicalRegularTailPlacementAnchor
      definition511Class subset)
    (normalized : Remark513NormalizedLabelSet anchor.representative.1) :
    definition511FEquation532PhysicalSignedTerm parameters s equation515
        epsilon tau density densityInvariant compatibleFamily integrableFamily
        definition511Class z =
      anchor.permutationSum
          (definition537PhysicalRegularEquation532ResidualTerm parameters
            equation515 epsilon tau density densityInvariant compatibleFamily
            integrableFamily z) /
        ((definition537Definition511FParticleCount
          definition511Class - s).factorial : ℝ) := by
  exact
    definition511FRemark513SubtypePointwiseAverage_eq_residualPermutationSum_div_factorial
      (definition57ExactFEquation532PhysicalSignedRawTerm parameters s
        penrose epsilon tau density integrableFamily)
      (definition57ExactFEquation532PhysicalSignedRawTerm_physicalInvariant
        parameters s equation515 epsilon tau density densityInvariant
        compatibleFamily integrableFamily)
      z anchor normalized

/-- The same exact residual orbit formula for the physical error
Definition-5.11 term. -/
theorem
    definition511FErrorEquation532PhysicalSignedTerm_eq_residualPermutationSum_div_factorial
    {d ell s n : ℕ} (parameters : Definition57Parameters)
    {definition511Class : Definition511FError parameters ell s}
    {subset : Definition537PhysicalErrorAdmissibleTailSubset n
      definition511Class}
    {penrose : Definition57CarrierExactPenroseFamily d ell}
    (equation515 : Definition57Equation515CarrierExact d ell penrose)
    (epsilon : ℝ) (tau : PositiveLayerWidth)
    (density : Definition57RealDensityEvolution d)
    (densityInvariant :
      Definition57RealDensityMoleculeDataIsoInvariant density)
    (compatibleFamily :
      Definition57ExactFErrorEquation532PhysicalChartCompatibleFamily
        parameters ell s)
    (integrableFamily :
      Definition57ExactFErrorEquation532PhysicalSignedIntegrableFamily
        parameters s penrose tau density)
    (z : PaperConfiguration d s)
    (anchor : Definition537PhysicalErrorTailPlacementAnchor
      definition511Class subset)
    (normalized : Remark513NormalizedLabelSet anchor.representative.1) :
    definition511FErrorEquation532PhysicalSignedTerm parameters s equation515
        epsilon tau density densityInvariant compatibleFamily integrableFamily
        definition511Class z =
      anchor.permutationSum
          (definition537PhysicalErrorEquation532ResidualTerm parameters
            equation515 epsilon tau density densityInvariant compatibleFamily
            integrableFamily z) /
        ((definition537Definition511FErrorParticleCount
          definition511Class - s).factorial : ℝ) := by
  exact
    definition511FErrorRemark513SubtypePointwiseAverage_eq_residualPermutationSum_div_factorial
      (definition57ExactFErrorEquation532PhysicalSignedRawTerm parameters s
        penrose epsilon tau density integrableFamily)
      (definition57ExactFErrorEquation532PhysicalSignedRawTerm_physicalInvariant
        parameters s equation515 epsilon tau density densityInvariant
        compatibleFamily integrableFamily)
      z anchor normalized

/-- With placement faithfulness added, the regular equation-(5.32) class
value is the actual residual-fiber `tsum` divided by the paper factorial. -/
theorem
    definition511FEquation532PhysicalSignedTerm_eq_residualTsum_div_factorial
    {d ell s n : ℕ} (parameters : Definition57Parameters)
    {definition511Class : Definition511F parameters ell s}
    {subset : Definition537PhysicalRegularAdmissibleTailSubset n
      definition511Class}
    {penrose : Definition57CarrierExactPenroseFamily d ell}
    (equation515 : Definition57Equation515CarrierExact d ell penrose)
    (epsilon : ℝ) (tau : PositiveLayerWidth)
    (density : Definition57RealDensityEvolution d)
    (densityInvariant :
      Definition57RealDensityMoleculeDataIsoInvariant density)
    (compatibleFamily :
      Definition57ExactFEquation532PhysicalChartCompatibleFamily
        parameters ell s)
    (integrableFamily :
      Definition57ExactFEquation532PhysicalSignedIntegrableFamily
        parameters s penrose tau density)
    (z : PaperConfiguration d s)
    (anchor : Definition537PhysicalRegularTailPlacementAnchor
      definition511Class subset)
    (normalized : Remark513NormalizedLabelSet anchor.representative.1)
    (faithful : anchor.Faithful) :
    definition511FEquation532PhysicalSignedTerm parameters s equation515
        epsilon tau density densityInvariant compatibleFamily integrableFamily
        definition511Class z =
      (∑' residual : Definition537PhysicalRegularTailPlacementFiber subset,
          definition537PhysicalRegularEquation532ResidualTerm parameters
            equation515 epsilon tau density densityInvariant compatibleFamily
            integrableFamily z residual) /
        ((definition537Definition511FParticleCount
          definition511Class - s).factorial : ℝ) := by
  exact
    definition511FRemark513SubtypePointwiseAverage_eq_residualTsum_div_factorial
      (definition57ExactFEquation532PhysicalSignedRawTerm parameters s
        penrose epsilon tau density integrableFamily)
      (definition57ExactFEquation532PhysicalSignedRawTerm_physicalInvariant
        parameters s equation515 epsilon tau density densityInvariant
        compatibleFamily integrableFamily)
      z anchor normalized faithful

/-- The faithful actual-residual-`tsum` formula for the physical error
equation-(5.32) term. -/
theorem
    definition511FErrorEquation532PhysicalSignedTerm_eq_residualTsum_div_factorial
    {d ell s n : ℕ} (parameters : Definition57Parameters)
    {definition511Class : Definition511FError parameters ell s}
    {subset : Definition537PhysicalErrorAdmissibleTailSubset n
      definition511Class}
    {penrose : Definition57CarrierExactPenroseFamily d ell}
    (equation515 : Definition57Equation515CarrierExact d ell penrose)
    (epsilon : ℝ) (tau : PositiveLayerWidth)
    (density : Definition57RealDensityEvolution d)
    (densityInvariant :
      Definition57RealDensityMoleculeDataIsoInvariant density)
    (compatibleFamily :
      Definition57ExactFErrorEquation532PhysicalChartCompatibleFamily
        parameters ell s)
    (integrableFamily :
      Definition57ExactFErrorEquation532PhysicalSignedIntegrableFamily
        parameters s penrose tau density)
    (z : PaperConfiguration d s)
    (anchor : Definition537PhysicalErrorTailPlacementAnchor
      definition511Class subset)
    (normalized : Remark513NormalizedLabelSet anchor.representative.1)
    (faithful : anchor.Faithful) :
    definition511FErrorEquation532PhysicalSignedTerm parameters s equation515
        epsilon tau density densityInvariant compatibleFamily integrableFamily
        definition511Class z =
      (∑' residual : Definition537PhysicalErrorTailPlacementFiber subset,
          definition537PhysicalErrorEquation532ResidualTerm parameters
            equation515 epsilon tau density densityInvariant compatibleFamily
            integrableFamily z residual) /
        ((definition537Definition511FErrorParticleCount
          definition511Class - s).factorial : ℝ) := by
  exact
    definition511FErrorRemark513SubtypePointwiseAverage_eq_residualTsum_div_factorial
      (definition57ExactFErrorEquation532PhysicalSignedRawTerm parameters s
        penrose epsilon tau density integrableFamily)
      (definition57ExactFErrorEquation532PhysicalSignedRawTerm_physicalInvariant
        parameters s equation515 epsilon tau density densityInvariant
        compatibleFamily integrableFamily)
      z anchor normalized faithful

end

end Boltzmann.HardSphere
