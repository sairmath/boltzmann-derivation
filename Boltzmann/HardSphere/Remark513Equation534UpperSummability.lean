module

public import Boltzmann.HardSphere.Remark513Equation534UpperDefinition511

/-!
# Summability equivalence for the upper equation-(5.34) orbit

The unsigned equation-(5.32) error term is nonnegative and invariant under
Definition-3.3 equivalence.  Every Remark-5.13 permutation fiber is finite,
and its factorial-weighted sum is exactly the direct upper term on the
corresponding Definition-5.11 error class.  Consequently, summability of the
paper's direct outer error-class series implies genuine summability of the
flattened dependent orbit used to dominate the actual equation-(5.17) error.

This removes any need to assume quotient finiteness merely to pass between
the two equation-(5.34) presentations.  It does not prove analytic
summability of the outer class series itself.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open Boltzmann.Molecule
open scoped BigOperators

noncomputable section

/-! ## Nonnegativity and finite fibers -/

/-- Every factorial-weighted term of the unsigned error orbit is
nonnegative. -/
theorem definition511FErrorEquation532UpperOrbitTerm_nonneg
    {d ell : ℕ} (parameters : Definition57Parameters) (s : ℕ)
    {epsilon : ℝ} {tau : PositiveLayerWidth}
    (realizations : Definition57ExactFErrorEquation532UpperRealizationFamily
      d ell parameters s epsilon tau)
    (density : Definition57RealDensityEvolution d)
    (integrableFamily :
      Definition57ExactFErrorEquation532UpperIntegrableFamily
        d ell parameters s realizations density)
    (hepsilon : 0 < epsilon)
    (z : PaperConfiguration d s)
    (index : Definition511FErrorRemark513OrbitIndex parameters ell s) :
    0 ≤ definition511FErrorEquation532UpperOrbitTerm parameters s
      realizations density integrableFamily z index := by
  let chosen := definition511FErrorRemark513ChosenNormalizedRepresentative
    parameters ell s index.1
  let relabeled := definition57ExactFErrorRelabelByNonrootPermutation
    parameters ell s chosen index.2
  change 0 ≤
    definition57ExactFErrorRemark513ExtendedPointwiseTerm parameters ell s
        (definition57ExactFErrorEquation532UpperRawTerm parameters s
          realizations density integrableFamily)
        relabeled.1 z /
      (Nat.factorial
        ((Quotient.out index.1).1.data.incidence.particleLineNumber - s) : ℝ)
  rw [definition57ExactFErrorRemark513ExtendedPointwiseTerm_coe]
  exact div_nonneg
    (definition57ExactFErrorEquation532UpperRawTerm_nonneg parameters s
      realizations density integrableFamily hepsilon relabeled z)
    (Nat.cast_nonneg _)

/-- The `tsum` over one finite permutation fiber is exactly the direct upper
equation-(5.32) value of that Definition-5.11 error class. -/
theorem definition511FErrorEquation532UpperOrbitFiberTsum_eq_upperTerm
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
    (z : PaperConfiguration d s)
    (moleculeClass : Definition511FError parameters ell s) :
    (∑' permutation : NonrootLinePermutation
        (definition511FErrorRemark513ChosenNormalizedRepresentative
          parameters ell s moleculeClass).1,
      definition511FErrorEquation532UpperOrbitTerm parameters s
        realizations density integrableFamily z
          ⟨moleculeClass, permutation⟩) =
      definition511FErrorEquation532UpperTerm parameters s realizations
        naturality density densityInvariant integrableFamily
          moleculeClass z := by
  let rawTerm := definition57ExactFErrorEquation532UpperRawTerm parameters s
    realizations density integrableFamily
  let extended := definition57ExactFErrorRemark513ExtendedPointwiseTerm
    parameters ell s rawTerm
  let invariant :=
    (definition57ExactFErrorEquation532UpperRawTerm_labeledInvariant
      parameters s realizations naturality density densityInvariant
        integrableFamily).physicalInvariant
  calc
    (∑' permutation : NonrootLinePermutation
        (definition511FErrorRemark513ChosenNormalizedRepresentative
          parameters ell s moleculeClass).1,
      definition511FErrorEquation532UpperOrbitTerm parameters s
        realizations density integrableFamily z
          ⟨moleculeClass, permutation⟩) =
        ∑ permutation : NonrootLinePermutation
            (definition511FErrorRemark513ChosenNormalizedRepresentative
              parameters ell s moleculeClass).1,
          definition511FErrorEquation532UpperOrbitTerm parameters s
            realizations density integrableFamily z
              ⟨moleculeClass, permutation⟩ := by
        rw [tsum_fintype]
    _ = definition511FErrorRemark513PointwiseAverage parameters ell s
          extended
          (definition57ExactFErrorRemark513ExtendedPointwiseTerm_physicalInvariant
            parameters ell s rawTerm invariant)
          moleculeClass z :=
      (definition511FErrorRemark513PointwiseAverage_eq_orbitFiberSum
        parameters ell s extended
        (definition57ExactFErrorRemark513ExtendedPointwiseTerm_physicalInvariant
          parameters ell s rawTerm invariant)
        moleculeClass z).symm
    _ = definition511FErrorRemark513SubtypePointwiseAverage parameters ell s
          rawTerm invariant moleculeClass z := rfl
    _ = definition511FErrorEquation532UpperTerm parameters s realizations
          naturality density densityInvariant integrableFamily
            moleculeClass z := by
      exact congrFun
        (congrFun
          (definition511FErrorEquation532UpperRemark513Average_eq_directTerm
            parameters s realizations naturality density densityInvariant
              integrableFamily)
          moleculeClass)
        z

/-! ## From the direct class series to the flattened orbit -/

/-- Summability of the direct nonnegative Definition-5.11 upper class series
implies genuine summability of its complete dependent Remark-5.13 orbit.

The proof uses no finiteness assumption on the outer quotient: every inner
permutation fiber is finite, and the outer series of fiber sums is exactly the
assumed class series. -/
theorem definition511FErrorEquation532UpperOrbitTerm_summable_of_upperSummable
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
    (upperSummable : Definition511FErrorEquation532UpperSummable parameters s
      realizations naturality density densityInvariant integrableFamily z) :
    Summable
      (definition511FErrorEquation532UpperOrbitTerm parameters s realizations
        density integrableFamily z) := by
  rw [summable_sigma_of_nonneg]
  · constructor
    · intro moleculeClass
      exact Summable.of_finite
    · exact upperSummable.congr fun moleculeClass ↦
        (definition511FErrorEquation532UpperOrbitFiberTsum_eq_upperTerm
          parameters s realizations naturality density densityInvariant
            integrableFamily z moleculeClass).symm
  · exact fun index ↦
      definition511FErrorEquation532UpperOrbitTerm_nonneg parameters s
        realizations density integrableFamily hepsilon z index

/-- For the nonnegative unsigned equation-(5.32) family, the flattened orbit
is summable exactly when the direct Definition-5.11 error-class series is
summable. -/
theorem definition511FErrorEquation532UpperOrbitTerm_summable_iff_upperSummable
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
    Summable
        (definition511FErrorEquation532UpperOrbitTerm parameters s
          realizations density integrableFamily z) ↔
      Definition511FErrorEquation532UpperSummable parameters s realizations
        naturality density densityInvariant integrableFamily z := by
  constructor
  · intro orbitSummable
    have outerSummable : Summable fun moleculeClass :
        Definition511FError parameters ell s ↦
        ∑' permutation : NonrootLinePermutation
            (definition511FErrorRemark513ChosenNormalizedRepresentative
              parameters ell s moleculeClass).1,
          definition511FErrorEquation532UpperOrbitTerm parameters s
            realizations density integrableFamily z
              ⟨moleculeClass, permutation⟩ :=
      ((summable_sigma_of_nonneg fun index ↦
        definition511FErrorEquation532UpperOrbitTerm_nonneg parameters s
          realizations density integrableFamily hepsilon z index).mp
            orbitSummable).2
    exact outerSummable.congr fun moleculeClass ↦
      definition511FErrorEquation532UpperOrbitFiberTsum_eq_upperTerm
        parameters s realizations naturality density densityInvariant
          integrableFamily z moleculeClass
  · exact definition511FErrorEquation532UpperOrbitTerm_summable_of_upperSummable
      parameters s realizations naturality density densityInvariant
        integrableFamily hepsilon z

end

end Boltzmann.HardSphere
