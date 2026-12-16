module

public import Boltzmann.HardSphere.Remark513Equation532Definition511
public import Boltzmann.HardSphere.Remark513Equation534OrbitSum

/-!
# Concrete equation-(5.34) orbit sums

This file specializes the abstract Remark-5.13 dependent orbit sum to the
canonical-coordinate signed equation-(5.32) terms on the regular and error
Definition-5.11 families.

The raw term is first extended by zero away from its exact Definition-5.7
representative subtype.  Its physical invariance is supplied by carrier-exact
equation (5.15), finite-coordinate covariance of the density, and the explicit
canonical-chart integrability family.  The existing equation-(5.34) theorem
then flattens the outer class sum and the finite normalized-label orbit into a
single dependent `tsum`.

Summability of that concrete real family remains an explicit premise.  No
comparison with the normalized physical `j |-> j - 1` chart, construction of
the integrability family, or analytic estimate implying summability is made
here.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open Boltzmann.Molecule
open scoped BigOperators

noncomputable section

/-! ## Concrete dependent-orbit summands -/

/-- One regular canonical-coordinate equation-(5.32) summand on the flattened
equation-(5.34) dependent orbit index. -/
noncomputable def definition511FEquation532CanonicalOrbitTerm
    {d ell : ℕ} (parameters : Definition57Parameters) (s : ℕ)
    (penrose : Definition57CarrierExactPenroseFamily d ell)
    (epsilon : ℝ) (tau : PositiveLayerWidth)
    (density : Definition57RealDensityEvolution d)
    (integrableFamily :
      Definition57ExactFEquation532CanonicalSignedIntegrableFamily
        parameters s penrose tau density)
    (z : PaperConfiguration d s) :
    Definition511FRemark513OrbitIndex parameters ell s → ℝ :=
  definition511FRemark513OrbitTerm parameters ell s
    (definition57ExactFRemark513ExtendedPointwiseTerm parameters ell s
      (definition57ExactFEquation532CanonicalSignedRawTerm parameters s
        penrose epsilon tau density integrableFamily)) z

/-- The analogous error-family summand. -/
noncomputable def definition511FErrorEquation532CanonicalOrbitTerm
    {d ell : ℕ} (parameters : Definition57Parameters) (s : ℕ)
    (penrose : Definition57CarrierExactPenroseFamily d ell)
    (epsilon : ℝ) (tau : PositiveLayerWidth)
    (density : Definition57RealDensityEvolution d)
    (integrableFamily :
      Definition57ExactFErrorEquation532CanonicalSignedIntegrableFamily
        parameters s penrose tau density)
    (z : PaperConfiguration d s) :
    Definition511FErrorRemark513OrbitIndex parameters ell s → ℝ :=
  definition511FErrorRemark513OrbitTerm parameters ell s
    (definition57ExactFErrorRemark513ExtendedPointwiseTerm parameters ell s
      (definition57ExactFErrorEquation532CanonicalSignedRawTerm parameters s
        penrose epsilon tau density integrableFamily)) z

/-! ## Concrete outer sums -/

/-- Equation (5.34) for the regular canonical-coordinate signed family,
conditional only on the displayed structural, covariance, integrability, and
outer summability hypotheses. -/
theorem definition511FEquation532CanonicalSignedTerm_equation534_orbitSum
    {d ell : ℕ} (parameters : Definition57Parameters) (s : ℕ)
    {penrose : Definition57CarrierExactPenroseFamily d ell}
    (equation515 : Definition57Equation515CarrierExact d ell penrose)
    (epsilon : ℝ) (tau : PositiveLayerWidth)
    (density : Definition57RealDensityEvolution d)
    (densityInvariant :
      Definition57RealDensityMoleculeDataIsoInvariant density)
    (integrableFamily :
      Definition57ExactFEquation532CanonicalSignedIntegrableFamily
        parameters s penrose tau density)
    (z : PaperConfiguration d s)
    (summable : Summable
      (definition511FEquation532CanonicalOrbitTerm parameters s penrose
        epsilon tau density integrableFamily z)) :
    (∑' moleculeClass : Definition511F parameters ell s,
      definition511FEquation532CanonicalSignedTerm parameters s equation515
        epsilon tau density densityInvariant integrableFamily
        moleculeClass z) =
      ∑' index : Definition511FRemark513OrbitIndex parameters ell s,
        definition511FEquation532CanonicalOrbitTerm parameters s penrose
          epsilon tau density integrableFamily z index := by
  unfold definition511FEquation532CanonicalSignedTerm
  unfold definition511FRemark513SubtypePointwiseAverage
  unfold definition511FEquation532CanonicalOrbitTerm
  exact definition511FRemark513Equation534_orbitSum parameters ell s
    (definition57ExactFRemark513ExtendedPointwiseTerm parameters ell s
      (definition57ExactFEquation532CanonicalSignedRawTerm parameters s
        penrose epsilon tau density integrableFamily))
    (definition57ExactFRemark513ExtendedPointwiseTerm_physicalInvariant
      parameters ell s
      (definition57ExactFEquation532CanonicalSignedRawTerm parameters s
        penrose epsilon tau density integrableFamily)
      (definition57ExactFEquation532CanonicalSignedRawTerm_physicalInvariant
        parameters s equation515 epsilon tau density densityInvariant
          integrableFamily))
    z summable

/-- Equation (5.34) for the error canonical-coordinate signed family under
the analogous explicit summability premise. -/
theorem definition511FErrorEquation532CanonicalSignedTerm_equation534_orbitSum
    {d ell : ℕ} (parameters : Definition57Parameters) (s : ℕ)
    {penrose : Definition57CarrierExactPenroseFamily d ell}
    (equation515 : Definition57Equation515CarrierExact d ell penrose)
    (epsilon : ℝ) (tau : PositiveLayerWidth)
    (density : Definition57RealDensityEvolution d)
    (densityInvariant :
      Definition57RealDensityMoleculeDataIsoInvariant density)
    (integrableFamily :
      Definition57ExactFErrorEquation532CanonicalSignedIntegrableFamily
        parameters s penrose tau density)
    (z : PaperConfiguration d s)
    (summable : Summable
      (definition511FErrorEquation532CanonicalOrbitTerm parameters s penrose
        epsilon tau density integrableFamily z)) :
    (∑' moleculeClass : Definition511FError parameters ell s,
      definition511FErrorEquation532CanonicalSignedTerm parameters s
        equation515 epsilon tau density densityInvariant integrableFamily
        moleculeClass z) =
      ∑' index : Definition511FErrorRemark513OrbitIndex parameters ell s,
        definition511FErrorEquation532CanonicalOrbitTerm parameters s penrose
          epsilon tau density integrableFamily z index := by
  unfold definition511FErrorEquation532CanonicalSignedTerm
  unfold definition511FErrorRemark513SubtypePointwiseAverage
  unfold definition511FErrorEquation532CanonicalOrbitTerm
  exact definition511FErrorRemark513Equation534_orbitSum parameters ell s
    (definition57ExactFErrorRemark513ExtendedPointwiseTerm parameters ell s
      (definition57ExactFErrorEquation532CanonicalSignedRawTerm parameters s
        penrose epsilon tau density integrableFamily))
    (definition57ExactFErrorRemark513ExtendedPointwiseTerm_physicalInvariant
      parameters ell s
      (definition57ExactFErrorEquation532CanonicalSignedRawTerm parameters s
        penrose epsilon tau density integrableFamily)
      (definition57ExactFErrorEquation532CanonicalSignedRawTerm_physicalInvariant
        parameters s equation515 epsilon tau density densityInvariant
          integrableFamily))
    z summable

/-! ## Finite-class corollaries -/

/-- If the regular Definition-5.11 class carrier is finite, the concrete
dependent orbit family is automatically summable and no separate analytic
summability argument is needed for this purely combinatorial outer sum. -/
theorem
    definition511FEquation532CanonicalSignedTerm_equation534_orbitSum_of_finite
    {d ell : ℕ} (parameters : Definition57Parameters) (s : ℕ)
    {penrose : Definition57CarrierExactPenroseFamily d ell}
    (equation515 : Definition57Equation515CarrierExact d ell penrose)
    (epsilon : ℝ) (tau : PositiveLayerWidth)
    (density : Definition57RealDensityEvolution d)
    (densityInvariant :
      Definition57RealDensityMoleculeDataIsoInvariant density)
    (integrableFamily :
      Definition57ExactFEquation532CanonicalSignedIntegrableFamily
        parameters s penrose tau density)
    (z : PaperConfiguration d s)
    [Finite (Definition511F parameters ell s)] :
    (∑' moleculeClass : Definition511F parameters ell s,
      definition511FEquation532CanonicalSignedTerm parameters s equation515
        epsilon tau density densityInvariant integrableFamily
        moleculeClass z) =
      ∑' index : Definition511FRemark513OrbitIndex parameters ell s,
        definition511FEquation532CanonicalOrbitTerm parameters s penrose
          epsilon tau density integrableFamily z index := by
  apply definition511FEquation532CanonicalSignedTerm_equation534_orbitSum
    parameters s equation515 epsilon tau density densityInvariant
      integrableFamily z
  exact Summable.of_finite

/-- The analogous automatic summability result when the error
Definition-5.11 class carrier is finite. -/
theorem
    definition511FErrorEquation532CanonicalSignedTerm_equation534_orbitSum_of_finite
    {d ell : ℕ} (parameters : Definition57Parameters) (s : ℕ)
    {penrose : Definition57CarrierExactPenroseFamily d ell}
    (equation515 : Definition57Equation515CarrierExact d ell penrose)
    (epsilon : ℝ) (tau : PositiveLayerWidth)
    (density : Definition57RealDensityEvolution d)
    (densityInvariant :
      Definition57RealDensityMoleculeDataIsoInvariant density)
    (integrableFamily :
      Definition57ExactFErrorEquation532CanonicalSignedIntegrableFamily
        parameters s penrose tau density)
    (z : PaperConfiguration d s)
    [Finite (Definition511FError parameters ell s)] :
    (∑' moleculeClass : Definition511FError parameters ell s,
      definition511FErrorEquation532CanonicalSignedTerm parameters s
        equation515 epsilon tau density densityInvariant integrableFamily
        moleculeClass z) =
      ∑' index : Definition511FErrorRemark513OrbitIndex parameters ell s,
        definition511FErrorEquation532CanonicalOrbitTerm parameters s penrose
          epsilon tau density integrableFamily z index := by
  apply definition511FErrorEquation532CanonicalSignedTerm_equation534_orbitSum
    parameters s equation515 epsilon tau density densityInvariant
      integrableFamily z
  exact Summable.of_finite

end

end Boltzmann.HardSphere
