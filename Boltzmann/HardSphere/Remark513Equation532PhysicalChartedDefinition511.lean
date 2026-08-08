import Boltzmann.HardSphere.Remark513Definition511SubtypeAverage
import Boltzmann.HardSphere.Remark513Equation532ChartedCovariance
import Boltzmann.HardSphere.Remark513Equation532Definition511
import Boltzmann.HardSphere.Remark513Equation534OrbitSum

/-!
# Chart-correct physical equation (5.32) on regular Definition-5.11 classes

This file descends the chart-conjugated equation-(5.32) term to the regular
Definition-5.11 quotient.  On a normalized exact representative, its selected
line chart is the paper's physical chart `j |-> j - 1`; on a non-normalized
exact representative, the raw term is zero.  Conjugating the carrier-exact
Penrose operator into the selected chart makes physical invariance follow
from carrier-exact equation (5.15) and ordinary finite-coordinate symmetry
of the real density.  No raw-index chart-compatibility family is required.

The resulting class term is the exact Remark-5.13 subtype average.  Its
representative formula has the paper's non-root permutation sum and factorial
denominator, and its flattened outer sum gives equation (5.34) under an
explicit summability premise.

The equation-(5.39) source spine now applies the same chart-conjugated
operator to its normalized retained marginal, and the post-`L1` endpoint is
identified directly with the orbit term defined here.  No equality with the
older un-conjugated physical term is asserted or required.
-/

namespace Boltzmann.HardSphere

open Boltzmann.Molecule
open scoped BigOperators

noncomputable section

/-! ## Integrability on normalized exact representatives -/

/-- Charted signed integrability in the physical chart `j |-> j - 1` for
every normalized exact regular representative.  Nothing is required on the
non-normalized branch, where the raw term below is zero. -/
def Definition57ExactFEquation532PhysicalChartedSignedIntegrableFamily
    {d ell : ℕ} (parameters : Definition57Parameters) (s : ℕ)
    (penrose : Definition57CarrierExactPenroseFamily d ell)
    (tau : PositiveLayerWidth)
    (density : Definition57RealDensityEvolution d) : Prop :=
  ∀ (M : Definition57ExactF parameters ell s)
    (normalized : Remark513NormalizedLabelSet M.1),
    Definition57Equation532PhysicalChartedSignedIntegrable penrose
      (definition57ExactFToOneLayerMolecule parameters ell s M)
      normalized tau density

/-! ## Normalized-branch raw term -/

/-- The chart-correct physical equation-(5.32) term on an exact regular
representative.  It is the literal charted paper-coordinate term on the
normalized branch and zero otherwise. -/
noncomputable def definition57ExactFEquation532PhysicalChartedSignedRawTerm
    {d ell : ℕ} (parameters : Definition57Parameters) (s : ℕ)
    (penrose : Definition57CarrierExactPenroseFamily d ell)
    (epsilon : ℝ) (tau : PositiveLayerWidth)
    (density : Definition57RealDensityEvolution d)
    (integrableFamily :
      Definition57ExactFEquation532PhysicalChartedSignedIntegrableFamily
        parameters s penrose tau density) :
    Definition57ExactF parameters ell s → PaperConfiguration d s → ℝ := by
  classical
  exact fun M z ↦
    if normalized : Remark513NormalizedLabelSet M.1 then
      definition57Equation532PhysicalChartedPaperSignedTerm penrose
        (definition57ExactFToOneLayerMolecule parameters ell s M) s
        normalized
        (definition57ExactFToOneLayerMolecule_rootLabelSet_eq_Icc
          parameters ell s M)
        epsilon tau density (integrableFamily M normalized) z
    else 0

/-- On a normalized exact representative, the raw term is the literal
physical-charted paper-coordinate equation-(5.32) term. -/
theorem
    definition57ExactFEquation532PhysicalChartedSignedRawTerm_eq_of_normalized
    {d ell : ℕ} (parameters : Definition57Parameters) (s : ℕ)
    (penrose : Definition57CarrierExactPenroseFamily d ell)
    (epsilon : ℝ) (tau : PositiveLayerWidth)
    (density : Definition57RealDensityEvolution d)
    (integrableFamily :
      Definition57ExactFEquation532PhysicalChartedSignedIntegrableFamily
        parameters s penrose tau density)
    (M : Definition57ExactF parameters ell s)
    (normalized : Remark513NormalizedLabelSet M.1)
    (z : PaperConfiguration d s) :
    definition57ExactFEquation532PhysicalChartedSignedRawTerm parameters s
        penrose epsilon tau density integrableFamily M z =
      definition57Equation532PhysicalChartedPaperSignedTerm penrose
        (definition57ExactFToOneLayerMolecule parameters ell s M) s
        normalized
        (definition57ExactFToOneLayerMolecule_rootLabelSet_eq_Icc
          parameters ell s M)
        epsilon tau density (integrableFamily M normalized) z := by
  classical
  unfold definition57ExactFEquation532PhysicalChartedSignedRawTerm
  rw [dif_pos normalized]

/-- On a non-normalized exact representative, the raw term is zero. -/
theorem definition57ExactFEquation532PhysicalChartedSignedRawTerm_eq_zero
    {d ell : ℕ} (parameters : Definition57Parameters) (s : ℕ)
    (penrose : Definition57CarrierExactPenroseFamily d ell)
    (epsilon : ℝ) (tau : PositiveLayerWidth)
    (density : Definition57RealDensityEvolution d)
    (integrableFamily :
      Definition57ExactFEquation532PhysicalChartedSignedIntegrableFamily
        parameters s penrose tau density)
    (M : Definition57ExactF parameters ell s)
    (notNormalized : ¬ Remark513NormalizedLabelSet M.1)
    (z : PaperConfiguration d s) :
    definition57ExactFEquation532PhysicalChartedSignedRawTerm parameters s
        penrose epsilon tau density integrableFamily M z = 0 := by
  classical
  unfold definition57ExactFEquation532PhysicalChartedSignedRawTerm
  rw [dif_neg notNormalized]

/-! ## Physical invariance -/

/-- Normalization of the complete physical label set is invariant in both
directions under a physical labeled-molecule isomorphism. -/
theorem remark513NormalizedLabelSet_chartedPhysicalIso_iff
    {source target : LabeledMolecule}
    (iso : PhysicalLabeledMoleculeIso source target) :
    Remark513NormalizedLabelSet target ↔
      Remark513NormalizedLabelSet source := by
  unfold Remark513NormalizedLabelSet
  rw [iso.labelSet_eq, iso.dataIso.particleLineNumber_eq]

/-- The normalized-branch charted raw term is physically invariant.  The
positive branch is transported by chart-conjugated equation (5.15) and
finite-coordinate density symmetry; the zero branch follows from invariance
of the normalization predicate. -/
theorem
    definition57ExactFEquation532PhysicalChartedSignedRawTerm_physicalInvariant
    {d ell : ℕ} (parameters : Definition57Parameters) (s : ℕ)
    {penrose : Definition57CarrierExactPenroseFamily d ell}
    (equation515 : Definition57Equation515CarrierExact d ell penrose)
    (epsilon : ℝ) (tau : PositiveLayerWidth)
    (density : Definition57RealDensityEvolution d)
    (densityInvariant : Definition57RealDensityFinEquivInvariant density)
    (integrableFamily :
      Definition57ExactFEquation532PhysicalChartedSignedIntegrableFamily
        parameters s penrose tau density) :
    Definition57ExactFPointwisePhysicalInvariant
      (definition57ExactFEquation532PhysicalChartedSignedRawTerm
        parameters s penrose epsilon tau density integrableFamily) := by
  intro z source target iso
  have normalizedIff : Remark513NormalizedLabelSet target.1 ↔
      Remark513NormalizedLabelSet source.1 :=
    remark513NormalizedLabelSet_chartedPhysicalIso_iff iso
  by_cases sourceNormalized : Remark513NormalizedLabelSet source.1
  · have targetNormalized : Remark513NormalizedLabelSet target.1 :=
      normalizedIff.mpr sourceNormalized
    have covariance :=
      definition57Equation532PhysicalChartedPaperSignedTerm_physicalIso
        equation515
        (definition57ExactFToOneLayerMolecule parameters ell s source)
        (definition57ExactFToOneLayerMolecule parameters ell s target)
        iso s sourceNormalized targetNormalized
        (definition57ExactFToOneLayerMolecule_rootLabelSet_eq_Icc
          parameters ell s source)
        (definition57ExactFToOneLayerMolecule_rootLabelSet_eq_Icc
          parameters ell s target)
        epsilon tau density densityInvariant
        (integrableFamily source sourceNormalized) z
    rw [
      definition57ExactFEquation532PhysicalChartedSignedRawTerm_eq_of_normalized
        parameters s penrose epsilon tau density integrableFamily source
        sourceNormalized z,
      definition57ExactFEquation532PhysicalChartedSignedRawTerm_eq_of_normalized
        parameters s penrose epsilon tau density integrableFamily target
        targetNormalized z]
    exact covariance.symm
  · have targetNotNormalized :
        ¬ Remark513NormalizedLabelSet target.1 := by
      intro targetNormalized
      exact sourceNormalized (normalizedIff.mp targetNormalized)
    rw [definition57ExactFEquation532PhysicalChartedSignedRawTerm_eq_zero
      parameters s penrose epsilon tau density integrableFamily source
      sourceNormalized z,
      definition57ExactFEquation532PhysicalChartedSignedRawTerm_eq_zero
        parameters s penrose epsilon tau density integrableFamily target
        targetNotNormalized z]

/-! ## Definition-5.11 descent and exact representative formula -/

/-- The chart-correct physical equation-(5.32) term on regular
Definition-5.11 quotient classes. -/
noncomputable def definition511FEquation532PhysicalChartedSignedTerm
    {d ell : ℕ} (parameters : Definition57Parameters) (s : ℕ)
    {penrose : Definition57CarrierExactPenroseFamily d ell}
    (equation515 : Definition57Equation515CarrierExact d ell penrose)
    (epsilon : ℝ) (tau : PositiveLayerWidth)
    (density : Definition57RealDensityEvolution d)
    (densityInvariant : Definition57RealDensityFinEquivInvariant density)
    (integrableFamily :
      Definition57ExactFEquation532PhysicalChartedSignedIntegrableFamily
        parameters s penrose tau density) :
    Definition511F parameters ell s → PaperConfiguration d s → ℝ :=
  definition511FRemark513SubtypePointwiseAverage parameters ell s
    (definition57ExactFEquation532PhysicalChartedSignedRawTerm
      parameters s penrose epsilon tau density integrableFamily)
    (definition57ExactFEquation532PhysicalChartedSignedRawTerm_physicalInvariant
      parameters s equation515 epsilon tau density densityInvariant
        integrableFamily)

/-- On an exact representative, the descended charted term is precisely the
normalized non-root permutation sum with the paper's factorial denominator. -/
theorem
    definition511FEquation532PhysicalChartedSignedTerm_class_eq_permutation_sum_div_factorial
    {d ell : ℕ} (parameters : Definition57Parameters) (s : ℕ)
    {penrose : Definition57CarrierExactPenroseFamily d ell}
    (equation515 : Definition57Equation515CarrierExact d ell penrose)
    (epsilon : ℝ) (tau : PositiveLayerWidth)
    (density : Definition57RealDensityEvolution d)
    (densityInvariant : Definition57RealDensityFinEquivInvariant density)
    (integrableFamily :
      Definition57ExactFEquation532PhysicalChartedSignedIntegrableFamily
        parameters s penrose tau density)
    (M : Definition57ExactF parameters ell s)
    (z : PaperConfiguration d s) :
    definition511FEquation532PhysicalChartedSignedTerm parameters s
        equation515 epsilon tau density densityInvariant integrableFamily
        (definition511FClass parameters ell s M) z =
      (∑ permutation : NonrootLinePermutation
          (definition57ExactFRemark513NormalizedRepresentative
            parameters ell s M).1,
        definition57ExactFEquation532PhysicalChartedSignedRawTerm
          parameters s penrose epsilon tau density integrableFamily
          (definition57ExactFRelabelByNonrootPermutation parameters ell s
            (definition57ExactFRemark513NormalizedRepresentative
              parameters ell s M) permutation)
          z) /
        ((M.1.data.incidence.particleLineNumber - s).factorial : ℝ) := by
  exact
    definition511FRemark513SubtypePointwiseAverage_class_eq_permutation_sum_div_factorial
      parameters ell s
      (definition57ExactFEquation532PhysicalChartedSignedRawTerm
        parameters s penrose epsilon tau density integrableFamily)
      (definition57ExactFEquation532PhysicalChartedSignedRawTerm_physicalInvariant
        parameters s equation515 epsilon tau density densityInvariant
          integrableFamily)
      M z

/-! ## Flattened equation-(5.34) orbit sum -/

/-- One chart-correct equation-(5.32) summand on the flattened regular
Remark-5.13 dependent orbit index. -/
noncomputable def definition511FEquation532PhysicalChartedOrbitTerm
    {d ell : ℕ} (parameters : Definition57Parameters) (s : ℕ)
    (penrose : Definition57CarrierExactPenroseFamily d ell)
    (epsilon : ℝ) (tau : PositiveLayerWidth)
    (density : Definition57RealDensityEvolution d)
    (integrableFamily :
      Definition57ExactFEquation532PhysicalChartedSignedIntegrableFamily
        parameters s penrose tau density)
    (z : PaperConfiguration d s) :
    Definition511FRemark513OrbitIndex parameters ell s → ℝ :=
  definition511FRemark513OrbitTerm parameters ell s
    (definition57ExactFRemark513ExtendedPointwiseTerm parameters ell s
      (definition57ExactFEquation532PhysicalChartedSignedRawTerm parameters s
        penrose epsilon tau density integrableFamily)) z

/-- Equation (5.34) for the chart-correct regular family.  Summability of
the displayed dependent orbit family is the explicit outer analytic
boundary. -/
theorem
    definition511FEquation532PhysicalChartedSignedTerm_equation534_orbitSum
    {d ell : ℕ} (parameters : Definition57Parameters) (s : ℕ)
    {penrose : Definition57CarrierExactPenroseFamily d ell}
    (equation515 : Definition57Equation515CarrierExact d ell penrose)
    (epsilon : ℝ) (tau : PositiveLayerWidth)
    (density : Definition57RealDensityEvolution d)
    (densityInvariant : Definition57RealDensityFinEquivInvariant density)
    (integrableFamily :
      Definition57ExactFEquation532PhysicalChartedSignedIntegrableFamily
        parameters s penrose tau density)
    (z : PaperConfiguration d s)
    (summable : Summable
      (definition511FEquation532PhysicalChartedOrbitTerm parameters s penrose
        epsilon tau density integrableFamily z)) :
    (∑' moleculeClass : Definition511F parameters ell s,
      definition511FEquation532PhysicalChartedSignedTerm parameters s
        equation515 epsilon tau density densityInvariant integrableFamily
        moleculeClass z) =
      ∑' index : Definition511FRemark513OrbitIndex parameters ell s,
        definition511FEquation532PhysicalChartedOrbitTerm parameters s
          penrose epsilon tau density integrableFamily z index := by
  unfold definition511FEquation532PhysicalChartedSignedTerm
  unfold definition511FRemark513SubtypePointwiseAverage
  unfold definition511FEquation532PhysicalChartedOrbitTerm
  exact definition511FRemark513Equation534_orbitSum parameters ell s
    (definition57ExactFRemark513ExtendedPointwiseTerm parameters ell s
      (definition57ExactFEquation532PhysicalChartedSignedRawTerm parameters s
        penrose epsilon tau density integrableFamily))
    (definition57ExactFRemark513ExtendedPointwiseTerm_physicalInvariant
      parameters ell s
      (definition57ExactFEquation532PhysicalChartedSignedRawTerm parameters s
        penrose epsilon tau density integrableFamily)
      (definition57ExactFEquation532PhysicalChartedSignedRawTerm_physicalInvariant
        parameters s equation515 epsilon tau density densityInvariant
          integrableFamily))
    z summable

end

end Boltzmann.HardSphere
