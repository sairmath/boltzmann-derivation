module

public import Boltzmann.HardSphere.Proposition512Equation537Definition511TailResidualNormalization
public import Boltzmann.HardSphere.Remark513Equation532UpperDefinition511

/-!
# The equation-(5.32) upper term on residual tail-placement fibers

The upper error term in equation (5.32) is invariant under the complete
Definition-3.3 equivalence relation.  The existing construction consequently
descends it directly to `Definition511FError`, without the normalized
nonroot-label average required by the signed Penrose term.

This file pulls that direct class function back to every strict physical
residual tail-placement fiber over the fixed class.  The pullback ignores the
strict label placement, so it is genuinely constant on the root-fixing
permutation family.  The finite placement sum therefore equals the printed
factorial times the direct upper class value without a faithfulness premise.
Only the further replacement of that multiplicity-sensitive placement sum by
the actual strict residual-fiber `tsum` requires the explicit `Faithful`
hypothesis from the residual normalization layer.

All concrete upper-realization, realization-naturality, density-covariance,
final-integrability, epsilon, and layer-width inputs remain visible.  This
module does not identify the upper term with the signed error term, prove the
Proposition-5.12 recurrence-error inequality, or assert factorial cardinality
of a nonfaithful strict residual fiber.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open Boltzmann.Molecule
open scoped BigOperators

noncomputable section

/-! ## Direct upper term on a residual placement fiber -/

/-- Pull the direct Definition-5.11 upper error-class term back to one strict
physical residual tail-placement fiber.  By construction it depends only on
the fixed coarse class, not on the residual placement. -/
noncomputable def definition537PhysicalErrorEquation532UpperResidualTerm
    {d ell s n : ℕ} (parameters : Definition57Parameters)
    {definition511Class : Definition511FError parameters ell s}
    {subset : Definition537PhysicalErrorAdmissibleTailSubset n
      definition511Class}
    (epsilon : ℝ) (tau : PositiveLayerWidth)
    (realizations : Definition57ExactFErrorEquation532UpperRealizationFamily
      d ell parameters s epsilon tau)
    (naturality : Definition57ExactFErrorEquation532UpperNaturalityFamily
      d ell parameters s realizations)
    (density : Definition57RealDensityEvolution d)
    (densityInvariant :
      Definition57RealDensityMoleculeDataIsoInvariant density)
    (integrableFamily :
      Definition57ExactFErrorEquation532UpperIntegrableFamily
        d ell parameters s realizations density)
    (z : PaperConfiguration d s) :
    Definition537PhysicalErrorTailPlacementFiber subset → ℝ :=
  fun _residual ↦
    definition511FErrorEquation532UpperTerm parameters s realizations
      naturality density densityInvariant integrableFamily
      definition511Class z

@[simp]
theorem definition537PhysicalErrorEquation532UpperResidualTerm_apply
    {d ell s n : ℕ} (parameters : Definition57Parameters)
    {definition511Class : Definition511FError parameters ell s}
    {subset : Definition537PhysicalErrorAdmissibleTailSubset n
      definition511Class}
    (epsilon : ℝ) (tau : PositiveLayerWidth)
    (realizations : Definition57ExactFErrorEquation532UpperRealizationFamily
      d ell parameters s epsilon tau)
    (naturality : Definition57ExactFErrorEquation532UpperNaturalityFamily
      d ell parameters s realizations)
    (density : Definition57RealDensityEvolution d)
    (densityInvariant :
      Definition57RealDensityMoleculeDataIsoInvariant density)
    (integrableFamily :
      Definition57ExactFErrorEquation532UpperIntegrableFamily
        d ell parameters s realizations density)
    (z : PaperConfiguration d s)
    (residual : Definition537PhysicalErrorTailPlacementFiber subset) :
    definition537PhysicalErrorEquation532UpperResidualTerm parameters
        epsilon tau realizations naturality density densityInvariant
        integrableFamily z residual =
      definition511FErrorEquation532UpperTerm parameters s realizations
        naturality density densityInvariant integrableFamily
        definition511Class z :=
  rfl

/-! ## Genuine placement constancy -/

/-- The direct upper class term is constant on every root-fixing nonroot
placement family.  This is the concrete `TermConstant` premise that is false
for the raw signed Penrose term. -/
theorem definition537PhysicalErrorEquation532UpperResidualTerm_termConstant
    {d ell s n : ℕ} (parameters : Definition57Parameters)
    {definition511Class : Definition511FError parameters ell s}
    {subset : Definition537PhysicalErrorAdmissibleTailSubset n
      definition511Class}
    (epsilon : ℝ) (tau : PositiveLayerWidth)
    (realizations : Definition57ExactFErrorEquation532UpperRealizationFamily
      d ell parameters s epsilon tau)
    (naturality : Definition57ExactFErrorEquation532UpperNaturalityFamily
      d ell parameters s realizations)
    (density : Definition57RealDensityEvolution d)
    (densityInvariant :
      Definition57RealDensityMoleculeDataIsoInvariant density)
    (integrableFamily :
      Definition57ExactFErrorEquation532UpperIntegrableFamily
        d ell parameters s realizations density)
    (z : PaperConfiguration d s)
    (anchor : Definition537PhysicalErrorTailPlacementAnchor
      definition511Class subset) :
    anchor.TermConstant
      (definition537PhysicalErrorEquation532UpperResidualTerm parameters
        epsilon tau realizations naturality density densityInvariant
        integrableFamily z) := by
  intro _permutation
  rfl

/-! ## Direct-lift and normalized-average computation laws -/

/-- Evaluation on an anchored placement is the literal upper raw term of
the corresponding relabeled exact representative.  Naturality is contained
in the direct Definition-5.11 lift used on the left. -/
theorem
    definition537PhysicalErrorEquation532UpperResidualTerm_permutationToFiber
    {d ell s n : ℕ} (parameters : Definition57Parameters)
    {definition511Class : Definition511FError parameters ell s}
    {subset : Definition537PhysicalErrorAdmissibleTailSubset n
      definition511Class}
    (epsilon : ℝ) (tau : PositiveLayerWidth)
    (realizations : Definition57ExactFErrorEquation532UpperRealizationFamily
      d ell parameters s epsilon tau)
    (naturality : Definition57ExactFErrorEquation532UpperNaturalityFamily
      d ell parameters s realizations)
    (density : Definition57RealDensityEvolution d)
    (densityInvariant :
      Definition57RealDensityMoleculeDataIsoInvariant density)
    (integrableFamily :
      Definition57ExactFErrorEquation532UpperIntegrableFamily
        d ell parameters s realizations density)
    (z : PaperConfiguration d s)
    (anchor : Definition537PhysicalErrorTailPlacementAnchor
      definition511Class subset)
    (permutation : NonrootLinePermutation anchor.representative.1) :
    definition537PhysicalErrorEquation532UpperResidualTerm parameters
        epsilon tau realizations naturality density densityInvariant
        integrableFamily z (anchor.permutationToFiber permutation) =
      definition57ExactFErrorEquation532UpperRawTerm parameters s
        realizations density integrableFamily
        ⟨(anchor.relabeledRepresentative permutation).1,
          (anchor.relabeledRepresentative_error permutation).1⟩ z := by
  let relabeled : Definition57ExactFError parameters ell s :=
    ⟨(anchor.relabeledRepresentative permutation).1,
      (anchor.relabeledRepresentative_error permutation).1⟩
  let anchored : Definition57ExactFError parameters ell s :=
    ⟨anchor.representative.1, anchor.error.1⟩
  have relabeledClass_eq :
      definition511FErrorClass parameters ell s relabeled =
        definition511Class := by
    calc
      definition511FErrorClass parameters ell s relabeled =
          definition511FErrorClass parameters ell s anchored := by
        apply (definition511FErrorClass_eq_iff parameters ell s _ _).2
        exact ⟨(anchor.representative.1
          |>.relabelByNonrootPermutationIso permutation).symm⟩
      _ = definition511Class := by
        simpa only [anchored,
          definition510Equation517PhysicalErrorRetainedClassToDefinition511FError_mk]
          using anchor.definition511_eq
  change definition511FErrorEquation532UpperTerm parameters s realizations
      naturality density densityInvariant integrableFamily
      definition511Class z =
    definition57ExactFErrorEquation532UpperRawTerm parameters s
      realizations density integrableFamily relabeled z
  rw [← relabeledClass_eq,
    definition511FErrorEquation532UpperTerm_class]

/-- The normalized Remark-5.13 average of the invariant upper raw term is
the same constant residual value.  This is the existing normalized-average
to direct-lift identity evaluated over the fixed residual class. -/
theorem
    definition511FErrorEquation532UpperRemark513Average_eq_residualTerm
    {d ell s n : ℕ} (parameters : Definition57Parameters)
    {definition511Class : Definition511FError parameters ell s}
    {subset : Definition537PhysicalErrorAdmissibleTailSubset n
      definition511Class}
    (epsilon : ℝ) (tau : PositiveLayerWidth)
    (realizations : Definition57ExactFErrorEquation532UpperRealizationFamily
      d ell parameters s epsilon tau)
    (naturality : Definition57ExactFErrorEquation532UpperNaturalityFamily
      d ell parameters s realizations)
    (density : Definition57RealDensityEvolution d)
    (densityInvariant :
      Definition57RealDensityMoleculeDataIsoInvariant density)
    (integrableFamily :
      Definition57ExactFErrorEquation532UpperIntegrableFamily
        d ell parameters s realizations density)
    (z : PaperConfiguration d s)
    (residual : Definition537PhysicalErrorTailPlacementFiber subset) :
    definition511FErrorRemark513SubtypePointwiseAverage parameters ell s
        (definition57ExactFErrorEquation532UpperRawTerm parameters s
          realizations density integrableFamily)
        (definition57ExactFErrorEquation532UpperRawTerm_labeledInvariant
          parameters s realizations naturality density densityInvariant
          integrableFamily).physicalInvariant
        definition511Class z =
      definition537PhysicalErrorEquation532UpperResidualTerm parameters
        epsilon tau realizations naturality density densityInvariant
        integrableFamily z residual := by
  change definition511FErrorRemark513SubtypePointwiseAverage parameters ell s
      (definition57ExactFErrorEquation532UpperRawTerm parameters s
        realizations density integrableFamily)
      (definition57ExactFErrorEquation532UpperRawTerm_labeledInvariant
        parameters s realizations naturality density densityInvariant
        integrableFamily).physicalInvariant
      definition511Class z =
    definition511FErrorEquation532UpperTerm parameters s realizations
      naturality density densityInvariant integrableFamily
      definition511Class z
  exact congrFun
    (congrFun
      (definition511FErrorEquation532UpperRemark513Average_eq_directTerm
        parameters s realizations naturality density densityInvariant
        integrableFamily)
      definition511Class)
    z

/-- Positivity of epsilon makes every residual upper value nonnegative. -/
theorem definition537PhysicalErrorEquation532UpperResidualTerm_nonneg
    {d ell s n : ℕ} (parameters : Definition57Parameters)
    {definition511Class : Definition511FError parameters ell s}
    {subset : Definition537PhysicalErrorAdmissibleTailSubset n
      definition511Class}
    (epsilon : ℝ) (tau : PositiveLayerWidth)
    (realizations : Definition57ExactFErrorEquation532UpperRealizationFamily
      d ell parameters s epsilon tau)
    (naturality : Definition57ExactFErrorEquation532UpperNaturalityFamily
      d ell parameters s realizations)
    (density : Definition57RealDensityEvolution d)
    (densityInvariant :
      Definition57RealDensityMoleculeDataIsoInvariant density)
    (integrableFamily :
      Definition57ExactFErrorEquation532UpperIntegrableFamily
        d ell parameters s realizations density)
    (hepsilon : 0 < epsilon)
    (z : PaperConfiguration d s)
    (residual : Definition537PhysicalErrorTailPlacementFiber subset) :
    0 ≤ definition537PhysicalErrorEquation532UpperResidualTerm parameters
      epsilon tau realizations naturality density densityInvariant
      integrableFamily z residual := by
  exact definition511FErrorEquation532UpperTerm_nonneg parameters s
    realizations naturality density densityInvariant integrableFamily
    hepsilon definition511Class z

/-! ## Factorial placement sum and faithful residual sum -/

/-- Unconditionally in the strict-quotient kernel, the finite placement sum
of the upper term is the printed factorial times its direct Definition-5.11
class value.  This counts placements with their fixed-carrier multiplicity. -/
theorem
    definition537PhysicalErrorEquation532Upper_permutationSum_eq_factorial_mul
    {d ell s n : ℕ} (parameters : Definition57Parameters)
    {definition511Class : Definition511FError parameters ell s}
    {subset : Definition537PhysicalErrorAdmissibleTailSubset n
      definition511Class}
    (epsilon : ℝ) (tau : PositiveLayerWidth)
    (realizations : Definition57ExactFErrorEquation532UpperRealizationFamily
      d ell parameters s epsilon tau)
    (naturality : Definition57ExactFErrorEquation532UpperNaturalityFamily
      d ell parameters s realizations)
    (density : Definition57RealDensityEvolution d)
    (densityInvariant :
      Definition57RealDensityMoleculeDataIsoInvariant density)
    (integrableFamily :
      Definition57ExactFErrorEquation532UpperIntegrableFamily
        d ell parameters s realizations density)
    (z : PaperConfiguration d s)
    (anchor : Definition537PhysicalErrorTailPlacementAnchor
      definition511Class subset) :
    anchor.permutationSum
        (definition537PhysicalErrorEquation532UpperResidualTerm parameters
          epsilon tau realizations naturality density densityInvariant
          integrableFamily z) =
      ((definition537Definition511FErrorParticleCount
        definition511Class - s).factorial : ℝ) *
        definition511FErrorEquation532UpperTerm parameters s realizations
          naturality density densityInvariant integrableFamily
          definition511Class z := by
  exact anchor.permutationSum_eq_factorial_mul
    (definition537PhysicalErrorEquation532UpperResidualTerm parameters
      epsilon tau realizations naturality density densityInvariant
      integrableFamily z)
    (definition537PhysicalErrorEquation532UpperResidualTerm_termConstant
      parameters epsilon tau realizations naturality density densityInvariant
      integrableFamily z anchor)

/-- Under explicit placement faithfulness, the actual strict residual-fiber
`tsum` has the same factorial collapse.  No cardinality statement is made
without this hypothesis. -/
theorem
    definition537PhysicalErrorEquation532Upper_tsum_eq_factorial_mul
    {d ell s n : ℕ} (parameters : Definition57Parameters)
    {definition511Class : Definition511FError parameters ell s}
    {subset : Definition537PhysicalErrorAdmissibleTailSubset n
      definition511Class}
    (epsilon : ℝ) (tau : PositiveLayerWidth)
    (realizations : Definition57ExactFErrorEquation532UpperRealizationFamily
      d ell parameters s epsilon tau)
    (naturality : Definition57ExactFErrorEquation532UpperNaturalityFamily
      d ell parameters s realizations)
    (density : Definition57RealDensityEvolution d)
    (densityInvariant :
      Definition57RealDensityMoleculeDataIsoInvariant density)
    (integrableFamily :
      Definition57ExactFErrorEquation532UpperIntegrableFamily
        d ell parameters s realizations density)
    (z : PaperConfiguration d s)
    (anchor : Definition537PhysicalErrorTailPlacementAnchor
      definition511Class subset)
    (faithful : anchor.Faithful) :
    (∑' residual : Definition537PhysicalErrorTailPlacementFiber subset,
        definition537PhysicalErrorEquation532UpperResidualTerm parameters
          epsilon tau realizations naturality density densityInvariant
          integrableFamily z residual) =
      ((definition537Definition511FErrorParticleCount
        definition511Class - s).factorial : ℝ) *
        definition511FErrorEquation532UpperTerm parameters s realizations
          naturality density densityInvariant integrableFamily
          definition511Class z := by
  exact anchor.tsum_eq_factorial_mul faithful
    (definition537PhysicalErrorEquation532UpperResidualTerm parameters
      epsilon tau realizations naturality density densityInvariant
      integrableFamily z)
    (definition537PhysicalErrorEquation532UpperResidualTerm_termConstant
      parameters epsilon tau realizations naturality density densityInvariant
      integrableFamily z anchor)

end

end Boltzmann.HardSphere
