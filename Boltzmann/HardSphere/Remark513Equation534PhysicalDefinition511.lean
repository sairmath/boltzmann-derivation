import Boltzmann.HardSphere.Remark513Equation532PhysicalDefinition511
import Boltzmann.HardSphere.Remark513Equation534OrbitSum

/-!
# Physical-coordinate equation-(5.34) orbit sums

This file specializes the abstract Remark-5.13 dependent orbit sum to the
literal physical-coordinate equation-(5.32) terms on the regular and error
Definition-5.11 families.

The raw term uses the paper chart `j |-> j - 1` on normalized exact
representatives and is zero otherwise.  Its descent therefore retains the
explicit physical-chart compatibility families, normalized-representative
integrability families, carrier-exact equation (5.15), and density covariance
assumptions from the physical Definition-5.11 construction.  The existing
equation-(5.34) theorem then flattens the outer class sum and each finite
normalized-label orbit into one dependent `tsum`.

Summability of the displayed real family remains an explicit premise.  The
finite-class corollaries remove that premise only when the corresponding
Definition-5.11 class carrier is supplied as finite.  No existence theorem for
chart compatibility, integrability, finiteness, or analytic summability is
asserted here.
-/

namespace Boltzmann.HardSphere

open Boltzmann.Molecule
open scoped BigOperators

noncomputable section

/-! ## Concrete physical-coordinate orbit summands -/

/-- One regular physical-coordinate equation-(5.32) summand on the flattened
equation-(5.34) dependent orbit index. -/
noncomputable def definition511FEquation532PhysicalOrbitTerm
    {d ell : ℕ} (parameters : Definition57Parameters) (s : ℕ)
    (penrose : Definition57CarrierExactPenroseFamily d ell)
    (epsilon : ℝ) (tau : PositiveLayerWidth)
    (density : Definition57RealDensityEvolution d)
    (integrableFamily :
      Definition57ExactFEquation532PhysicalSignedIntegrableFamily
        parameters s penrose tau density)
    (z : PaperConfiguration d s) :
    Definition511FRemark513OrbitIndex parameters ell s → ℝ :=
  definition511FRemark513OrbitTerm parameters ell s
    (definition57ExactFRemark513ExtendedPointwiseTerm parameters ell s
      (definition57ExactFEquation532PhysicalSignedRawTerm parameters s
        penrose epsilon tau density integrableFamily)) z

/-- The analogous error-family physical-coordinate summand. -/
noncomputable def definition511FErrorEquation532PhysicalOrbitTerm
    {d ell : ℕ} (parameters : Definition57Parameters) (s : ℕ)
    (penrose : Definition57CarrierExactPenroseFamily d ell)
    (epsilon : ℝ) (tau : PositiveLayerWidth)
    (density : Definition57RealDensityEvolution d)
    (integrableFamily :
      Definition57ExactFErrorEquation532PhysicalSignedIntegrableFamily
        parameters s penrose tau density)
    (z : PaperConfiguration d s) :
    Definition511FErrorRemark513OrbitIndex parameters ell s → ℝ :=
  definition511FErrorRemark513OrbitTerm parameters ell s
    (definition57ExactFErrorRemark513ExtendedPointwiseTerm parameters ell s
      (definition57ExactFErrorEquation532PhysicalSignedRawTerm parameters s
        penrose epsilon tau density integrableFamily)) z

/-! ## Concrete physical-coordinate outer sums -/

/-- Equation (5.34) for the regular physical-coordinate signed family under
the displayed compatibility, integrability, covariance, and summability
hypotheses. -/
theorem definition511FEquation532PhysicalSignedTerm_equation534_orbitSum
    {d ell : ℕ} (parameters : Definition57Parameters) (s : ℕ)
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
    (summable : Summable
      (definition511FEquation532PhysicalOrbitTerm parameters s penrose
        epsilon tau density integrableFamily z)) :
    (∑' moleculeClass : Definition511F parameters ell s,
      definition511FEquation532PhysicalSignedTerm parameters s equation515
        epsilon tau density densityInvariant compatibleFamily integrableFamily
        moleculeClass z) =
      ∑' index : Definition511FRemark513OrbitIndex parameters ell s,
        definition511FEquation532PhysicalOrbitTerm parameters s penrose
          epsilon tau density integrableFamily z index := by
  unfold definition511FEquation532PhysicalSignedTerm
  unfold definition511FRemark513SubtypePointwiseAverage
  unfold definition511FEquation532PhysicalOrbitTerm
  exact definition511FRemark513Equation534_orbitSum parameters ell s
    (definition57ExactFRemark513ExtendedPointwiseTerm parameters ell s
      (definition57ExactFEquation532PhysicalSignedRawTerm parameters s
        penrose epsilon tau density integrableFamily))
    (definition57ExactFRemark513ExtendedPointwiseTerm_physicalInvariant
      parameters ell s
      (definition57ExactFEquation532PhysicalSignedRawTerm parameters s
        penrose epsilon tau density integrableFamily)
      (definition57ExactFEquation532PhysicalSignedRawTerm_physicalInvariant
        parameters s equation515 epsilon tau density densityInvariant
          compatibleFamily integrableFamily))
    z summable

/-- Equation (5.34) for the error physical-coordinate signed family under the
analogous explicit assumptions. -/
theorem definition511FErrorEquation532PhysicalSignedTerm_equation534_orbitSum
    {d ell : ℕ} (parameters : Definition57Parameters) (s : ℕ)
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
    (summable : Summable
      (definition511FErrorEquation532PhysicalOrbitTerm parameters s penrose
        epsilon tau density integrableFamily z)) :
    (∑' moleculeClass : Definition511FError parameters ell s,
      definition511FErrorEquation532PhysicalSignedTerm parameters s
        equation515 epsilon tau density densityInvariant compatibleFamily
        integrableFamily moleculeClass z) =
      ∑' index : Definition511FErrorRemark513OrbitIndex parameters ell s,
        definition511FErrorEquation532PhysicalOrbitTerm parameters s penrose
          epsilon tau density integrableFamily z index := by
  unfold definition511FErrorEquation532PhysicalSignedTerm
  unfold definition511FErrorRemark513SubtypePointwiseAverage
  unfold definition511FErrorEquation532PhysicalOrbitTerm
  exact definition511FErrorRemark513Equation534_orbitSum parameters ell s
    (definition57ExactFErrorRemark513ExtendedPointwiseTerm parameters ell s
      (definition57ExactFErrorEquation532PhysicalSignedRawTerm parameters s
        penrose epsilon tau density integrableFamily))
    (definition57ExactFErrorRemark513ExtendedPointwiseTerm_physicalInvariant
      parameters ell s
      (definition57ExactFErrorEquation532PhysicalSignedRawTerm parameters s
        penrose epsilon tau density integrableFamily)
      (definition57ExactFErrorEquation532PhysicalSignedRawTerm_physicalInvariant
        parameters s equation515 epsilon tau density densityInvariant
          compatibleFamily integrableFamily))
    z summable

/-! ## Finite-class corollaries -/

/-- Finiteness of the regular Definition-5.11 class carrier makes the
physical-coordinate dependent orbit family automatically summable. -/
theorem
    definition511FEquation532PhysicalSignedTerm_equation534_orbitSum_of_finite
    {d ell : ℕ} (parameters : Definition57Parameters) (s : ℕ)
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
    [Finite (Definition511F parameters ell s)] :
    (∑' moleculeClass : Definition511F parameters ell s,
      definition511FEquation532PhysicalSignedTerm parameters s equation515
        epsilon tau density densityInvariant compatibleFamily integrableFamily
        moleculeClass z) =
      ∑' index : Definition511FRemark513OrbitIndex parameters ell s,
        definition511FEquation532PhysicalOrbitTerm parameters s penrose
          epsilon tau density integrableFamily z index := by
  apply definition511FEquation532PhysicalSignedTerm_equation534_orbitSum
    parameters s equation515 epsilon tau density densityInvariant
      compatibleFamily integrableFamily z
  exact Summable.of_finite

/-- Finiteness of the error Definition-5.11 class carrier gives the analogous
automatic summability result. -/
theorem
    definition511FErrorEquation532PhysicalSignedTerm_equation534_orbitSum_of_finite
    {d ell : ℕ} (parameters : Definition57Parameters) (s : ℕ)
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
    [Finite (Definition511FError parameters ell s)] :
    (∑' moleculeClass : Definition511FError parameters ell s,
      definition511FErrorEquation532PhysicalSignedTerm parameters s
        equation515 epsilon tau density densityInvariant compatibleFamily
        integrableFamily moleculeClass z) =
      ∑' index : Definition511FErrorRemark513OrbitIndex parameters ell s,
        definition511FErrorEquation532PhysicalOrbitTerm parameters s penrose
          epsilon tau density integrableFamily z index := by
  apply definition511FErrorEquation532PhysicalSignedTerm_equation534_orbitSum
    parameters s equation515 epsilon tau density densityInvariant
      compatibleFamily integrableFamily z
  exact Summable.of_finite

end

end Boltzmann.HardSphere
