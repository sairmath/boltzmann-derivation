module

public import Boltzmann.HardSphere.Remark513Equation532UpperDefinition511
public import Boltzmann.HardSphere.Remark513Equation534OrbitSum

/-!
# Equation-(5.34) consistency for the upper error term

The upper equation-(5.32) term descends directly to
`Definition511FError` because it is invariant under the complete
Definition-3.3 relation.  If one nevertheless expands each class through the
generic Remark-5.13 normalized orbit construction, the orbit average
collapses to that direct class value.  The abstract equation-(5.34) theorem
then flattens the outer class sum and these factorial-weighted orbit fibers
into a single dependent `tsum`.

This is a consistency expansion, not the definition of the upper term.  The
realization naturality, density covariance, final-integral convergence, and
outer summability hypotheses all remain explicit.  No Proposition-5.12 error
decomposition or error inequality is asserted.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open Boltzmann.Molecule
open scoped BigOperators

noncomputable section

/-! ## The dependent upper orbit family -/

/-- One factorial-weighted upper equation-(5.32) summand on the flattened
error-class orbit index. -/
noncomputable def definition511FErrorEquation532UpperOrbitTerm
    {d ell : ℕ} (parameters : Definition57Parameters) (s : ℕ)
    {epsilon : ℝ} {tau : PositiveLayerWidth}
    (realizations : Definition57ExactFErrorEquation532UpperRealizationFamily
      d ell parameters s epsilon tau)
    (density : Definition57RealDensityEvolution d)
    (integrableFamily :
      Definition57ExactFErrorEquation532UpperIntegrableFamily
        d ell parameters s realizations density)
    (z : PaperConfiguration d s) :
    Definition511FErrorRemark513OrbitIndex parameters ell s → ℝ :=
  definition511FErrorRemark513OrbitTerm parameters ell s
    (definition57ExactFErrorRemark513ExtendedPointwiseTerm parameters ell s
      (definition57ExactFErrorEquation532UpperRawTerm parameters s
        realizations density integrableFamily)) z

/-! ## Direct class sum versus factorial orbit expansion -/

/-- The direct upper error-class sum equals its equation-(5.34) dependent
orbit expansion under explicit outer summability. -/
theorem definition511FErrorEquation532UpperTerm_equation534_orbitSum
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
    (summable : Summable
      (definition511FErrorEquation532UpperOrbitTerm parameters s
        realizations density integrableFamily z)) :
    (∑' moleculeClass : Definition511FError parameters ell s,
      definition511FErrorEquation532UpperTerm parameters s realizations
        naturality density densityInvariant integrableFamily
        moleculeClass z) =
      ∑' index : Definition511FErrorRemark513OrbitIndex parameters ell s,
        definition511FErrorEquation532UpperOrbitTerm parameters s
          realizations density integrableFamily z index := by
  rw [← definition511FErrorEquation532UpperRemark513Average_eq_directTerm
    parameters s realizations naturality density densityInvariant
      integrableFamily]
  unfold definition511FErrorRemark513SubtypePointwiseAverage
  unfold definition511FErrorEquation532UpperOrbitTerm
  exact definition511FErrorRemark513Equation534_orbitSum parameters ell s
    (definition57ExactFErrorRemark513ExtendedPointwiseTerm parameters ell s
      (definition57ExactFErrorEquation532UpperRawTerm parameters s
        realizations density integrableFamily))
    (definition57ExactFErrorRemark513ExtendedPointwiseTerm_physicalInvariant
      parameters ell s
      (definition57ExactFErrorEquation532UpperRawTerm parameters s
        realizations density integrableFamily)
      (definition57ExactFErrorEquation532UpperRawTerm_labeledInvariant
        parameters s realizations naturality density densityInvariant
          integrableFamily).physicalInvariant)
    z summable

/-- Finiteness of the Definition-5.11 error quotient is sufficient for the
dependent upper orbit family to be summable.  No such finiteness theorem is
constructed here. -/
theorem
    definition511FErrorEquation532UpperTerm_equation534_orbitSum_of_finite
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
    [Finite (Definition511FError parameters ell s)] :
    (∑' moleculeClass : Definition511FError parameters ell s,
      definition511FErrorEquation532UpperTerm parameters s realizations
        naturality density densityInvariant integrableFamily
        moleculeClass z) =
      ∑' index : Definition511FErrorRemark513OrbitIndex parameters ell s,
        definition511FErrorEquation532UpperOrbitTerm parameters s
          realizations density integrableFamily z index := by
  apply definition511FErrorEquation532UpperTerm_equation534_orbitSum
    parameters s realizations naturality density densityInvariant
      integrableFamily z
  exact Summable.of_finite

end

end Boltzmann.HardSphere
