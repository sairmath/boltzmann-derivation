module

public import Boltzmann.HardSphere.Remark513Equation532UpperDefinition511

/-!
# Outer upper-class summability criteria for equation (5.32)

The unsigned equation-(5.32) term is nonnegative on the paper's physical
domain `0 < epsilon`.  This file isolates the exact remaining analytic input
for its outer Definition-5.11 error-class sum.  At a fixed paper root `z`,
summability follows from any summable class majorant and is equivalent to the
existence of such a majorant.  Uniform pointwise summability has the exact
quantifier order `forall z, exists majorant`; one common source-independent
summable envelope is a stronger sufficient condition.

No declaration here inhabits an outer class envelope.  In particular,
`Definition48CorrelationAnalyticBoundary.error_series_summable` concerns the
different grand-canonical particle-tail `n`-series from Definition 4.8; it
does not supply summability over `Definition511FError` classes.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open Boltzmann.Molecule

noncomputable section

/-- A summable outer class majorant implies the fixed-source upper
summability domain. -/
theorem definition511FErrorEquation532UpperSummable_of_summableMajorant
    {d ell : ℕ} (parameters : Definition57Parameters) (s : ℕ)
    {epsilon : ℝ} {tau : PositiveLayerWidth}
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
    (majorant : Definition511FError parameters ell s → ℝ)
    (majorantSummable : Summable majorant)
    (upper_le_majorant : ∀ moleculeClass,
      definition511FErrorEquation532UpperTerm parameters s realizations
          naturality density densityInvariant integrableFamily moleculeClass z ≤
        majorant moleculeClass) :
    Definition511FErrorEquation532UpperSummable parameters s realizations
      naturality density densityInvariant integrableFamily z := by
  apply majorantSummable.of_norm_bounded
  intro moleculeClass
  rw [Real.norm_eq_abs, abs_of_nonneg]
  · exact upper_le_majorant moleculeClass
  · exact definition511FErrorEquation532UpperTerm_nonneg parameters s
      realizations naturality density densityInvariant integrableFamily
        hepsilon moleculeClass z

/-- For positive `epsilon`, fixed-source upper summability is exactly the
existence of a summable outer class majorant. -/
theorem definition511FErrorEquation532UpperSummable_iff_exists_majorant
    {d ell : ℕ} (parameters : Definition57Parameters) (s : ℕ)
    {epsilon : ℝ} {tau : PositiveLayerWidth}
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
    (z : PaperConfiguration d s) :
    Definition511FErrorEquation532UpperSummable parameters s realizations
        naturality density densityInvariant integrableFamily z ↔
      ∃ majorant : Definition511FError parameters ell s → ℝ,
        Summable majorant ∧
          ∀ moleculeClass,
            definition511FErrorEquation532UpperTerm parameters s realizations
                naturality density densityInvariant integrableFamily
                  moleculeClass z ≤
              majorant moleculeClass := by
  constructor
  · intro upperSummable
    refine ⟨fun moleculeClass ↦
      definition511FErrorEquation532UpperTerm parameters s realizations
        naturality density densityInvariant integrableFamily moleculeClass z,
      upperSummable, ?_⟩
    intro moleculeClass
    exact le_rfl
  · rintro ⟨majorant, majorantSummable, upper_le_majorant⟩
    exact definition511FErrorEquation532UpperSummable_of_summableMajorant
      parameters s realizations naturality density densityInvariant
        integrableFamily hepsilon z majorant majorantSummable
          upper_le_majorant

/-- Uniform pointwise upper summability is exactly a `forall-exists` family
of summable outer class majorants.  Each majorant may depend on `z`. -/
theorem
    definition511FErrorEquation532UpperSummable_all_iff_forall_exists_majorant
    {d ell : ℕ} (parameters : Definition57Parameters) (s : ℕ)
    {epsilon : ℝ} {tau : PositiveLayerWidth}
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
    (hepsilon : 0 < epsilon) :
    (∀ z : PaperConfiguration d s,
        Definition511FErrorEquation532UpperSummable parameters s realizations
          naturality density densityInvariant integrableFamily z) ↔
      ∀ z : PaperConfiguration d s,
        ∃ majorant : Definition511FError parameters ell s → ℝ,
          Summable majorant ∧
            ∀ moleculeClass,
              definition511FErrorEquation532UpperTerm parameters s
                  realizations naturality density densityInvariant
                    integrableFamily moleculeClass z ≤
                majorant moleculeClass := by
  constructor
  · intro upperSummable z
    exact
      (definition511FErrorEquation532UpperSummable_iff_exists_majorant
        parameters s realizations naturality density densityInvariant
          integrableFamily hepsilon z).mp (upperSummable z)
  · intro majorants z
    exact
      (definition511FErrorEquation532UpperSummable_iff_exists_majorant
        parameters s realizations naturality density densityInvariant
          integrableFamily hepsilon z).mpr (majorants z)

/-- One common summable outer class envelope is sufficient for uniform
fixed-source summability. -/
theorem definition511FErrorEquation532UpperSummable_all_of_commonMajorant
    {d ell : ℕ} (parameters : Definition57Parameters) (s : ℕ)
    {epsilon : ℝ} {tau : PositiveLayerWidth}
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
    (majorant : Definition511FError parameters ell s → ℝ)
    (majorantSummable : Summable majorant)
    (upper_le_majorant : ∀ z moleculeClass,
      definition511FErrorEquation532UpperTerm parameters s realizations
          naturality density densityInvariant integrableFamily moleculeClass z ≤
        majorant moleculeClass) :
    ∀ z : PaperConfiguration d s,
      Definition511FErrorEquation532UpperSummable parameters s realizations
        naturality density densityInvariant integrableFamily z := by
  intro z
  exact definition511FErrorEquation532UpperSummable_of_summableMajorant
    parameters s realizations naturality density densityInvariant
      integrableFamily hepsilon z majorant majorantSummable
        (upper_le_majorant z)

end

end Boltzmann.HardSphere
