module

public import Boltzmann.HardSphere.Proposition512Equation537Definition511TailFibers
public import Boltzmann.HardSphere.Remark513Equation532UpperDefinition511

/-!
# Particle-count graded envelope for the equation-(5.32) upper class sum

The outer upper sum in equation (5.33) is indexed by the complete
`Definition511FError` quotient.  Remark 5.13 supplies a finite nonroot-label
permutation fiber inside each quotient class, but it does not make the outer
quotient finite.  The current library also has no `Countable` or `Finite`
instance for that quotient or for its fixed-particle-count fibers.

This module therefore partitions the quotient by its intrinsic particle-line
count without imposing any cardinality assumption.  For positive `epsilon`,
nonnegativity gives an exact sigma-fiber summability criterion.  The second
theorem gives the weakest direct graded-envelope route used here: a bound on
every finite subsum in each count fiber both constructs that fiber's genuine
sum and bounds it, while summability of the count envelope closes the outer
series.  It never reads a nonsummable `tsum` as a class sum.

No envelope is constructed here.  In particular,
`Definition48CorrelationAnalyticBoundary.error_series_summable` concerns the
different signed grand-canonical particle-tail series from Definition 4.8.
There is currently no exact reindexing and termwise comparison from that
series to these unsigned equation-(5.32) class fibers.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open Boltzmann.Molecule

noncomputable section

/-- Exact disintegration of the nonnegative outer upper-class summability
domain by intrinsic particle-line count.

Both fixed-count fiber summability and summability of the sequence of genuine
fiber sums are retained.  No finiteness or countability of either the outer
quotient or a fixed-count fiber is assumed. -/
theorem
    definition511FErrorEquation532UpperSummable_iff_particleCountFibers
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
      (∀ p : ℕ, Summable (fun moleculeClass :
          {moleculeClass : Definition511FError parameters ell s //
            definition537Definition511FErrorParticleCount moleculeClass = p} ↦
        definition511FErrorEquation532UpperTerm parameters s realizations
          naturality density densityInvariant integrableFamily
            moleculeClass.1 z)) ∧
      Summable (fun p : ℕ ↦
        ∑' moleculeClass :
            {moleculeClass : Definition511FError parameters ell s //
              definition537Definition511FErrorParticleCount moleculeClass = p},
          definition511FErrorEquation532UpperTerm parameters s realizations
            naturality density densityInvariant integrableFamily
              moleculeClass.1 z) := by
  let particleCount : Definition511FError parameters ell s → ℕ :=
    definition537Definition511FErrorParticleCount
  let upperTerm : Definition511FError parameters ell s → ℝ :=
    fun moleculeClass ↦
      definition511FErrorEquation532UpperTerm parameters s realizations
        naturality density densityInvariant integrableFamily moleculeClass z
  let reindex := Equiv.sigmaFiberEquiv particleCount
  have gradedNonnegative : ∀ index :
      Σ p : ℕ, {moleculeClass : Definition511FError parameters ell s //
        particleCount moleculeClass = p},
      0 ≤ upperTerm (reindex index) := by
    intro index
    exact definition511FErrorEquation532UpperTerm_nonneg parameters s
      realizations naturality density densityInvariant integrableFamily
        hepsilon (reindex index) z
  constructor
  · intro upperSummable
    have gradedSummable : Summable (upperTerm ∘ reindex) :=
      reindex.summable_iff.mpr upperSummable
    have split :=
      (summable_sigma_of_nonneg gradedNonnegative).mp gradedSummable
    simpa only [particleCount, upperTerm, reindex, Function.comp_apply,
      Equiv.sigmaFiberEquiv_apply] using split
  · intro split
    have split' :
        (∀ p : ℕ, Summable fun moleculeClass :
          {moleculeClass : Definition511FError parameters ell s //
            particleCount moleculeClass = p} ↦
            upperTerm (reindex ⟨p, moleculeClass⟩)) ∧
        Summable (fun p : ℕ ↦
          ∑' moleculeClass :
              {moleculeClass : Definition511FError parameters ell s //
                particleCount moleculeClass = p},
            upperTerm (reindex ⟨p, moleculeClass⟩)) := by
      simpa only [particleCount, upperTerm, reindex, Function.comp_apply,
        Equiv.sigmaFiberEquiv_apply] using split
    have gradedSummable : Summable (upperTerm ∘ reindex) :=
      (summable_sigma_of_nonneg gradedNonnegative).mpr split'
    exact reindex.summable_iff.mp gradedSummable

/-- A summable envelope for all finite upper-class subsums in each intrinsic
particle-count fiber implies the complete outer equation-(5.32) upper
summability domain.

The finite-subsum formulation is meaningful without a countability or
finiteness instance.  Nonnegativity turns each bound into genuine fiber
summability and a bound on its `tsum`; the summable envelope then controls the
outer count series. -/
theorem
    definition511FErrorEquation532UpperSummable_of_particleCountGradedEnvelope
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
    (envelope : ℕ → ℝ)
    (envelopeSummable : Summable envelope)
    (fiberFiniteSum_le_envelope : ∀ (p : ℕ)
      (classes : Finset
        {moleculeClass : Definition511FError parameters ell s //
          definition537Definition511FErrorParticleCount moleculeClass = p}),
      (∑ moleculeClass ∈ classes,
        definition511FErrorEquation532UpperTerm parameters s realizations
          naturality density densityInvariant integrableFamily
            moleculeClass.1 z) ≤ envelope p) :
    Definition511FErrorEquation532UpperSummable parameters s realizations
      naturality density densityInvariant integrableFamily z := by
  let fiberTerm := fun (p : ℕ)
      (moleculeClass :
        {moleculeClass : Definition511FError parameters ell s //
          definition537Definition511FErrorParticleCount moleculeClass = p}) ↦
    definition511FErrorEquation532UpperTerm parameters s realizations
      naturality density densityInvariant integrableFamily
        moleculeClass.1 z
  have fiberNonnegative : ∀ (p : ℕ) (moleculeClass),
      0 ≤ fiberTerm p moleculeClass := by
    intro p moleculeClass
    exact definition511FErrorEquation532UpperTerm_nonneg parameters s
      realizations naturality density densityInvariant integrableFamily
        hepsilon moleculeClass.1 z
  have fiberSummable : ∀ p : ℕ, Summable (fiberTerm p) := by
    intro p
    exact summable_of_sum_le (fiberNonnegative p)
      (fiberFiniteSum_le_envelope p)
  have fiberTsum_le : ∀ p : ℕ,
      (∑' moleculeClass, fiberTerm p moleculeClass) ≤ envelope p := by
    intro p
    exact Real.tsum_le_of_sum_le (fiberNonnegative p)
      (fiberFiniteSum_le_envelope p)
  apply
    (definition511FErrorEquation532UpperSummable_iff_particleCountFibers
      parameters s realizations naturality density densityInvariant
        integrableFamily hepsilon z).mpr
  refine ⟨fiberSummable, ?_⟩
  exact Summable.of_nonneg_of_le
    (fun p ↦ tsum_nonneg (fiberNonnegative p)) fiberTsum_le
      envelopeSummable

end

end Boltzmann.HardSphere
