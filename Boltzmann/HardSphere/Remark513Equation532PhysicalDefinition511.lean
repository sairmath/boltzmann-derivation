import Boltzmann.HardSphere.Remark513Definition511SubtypeAverage
import Boltzmann.HardSphere.Remark513Equation532CompatibleCovariance
import Boltzmann.HardSphere.Remark513Equation532Definition511

/-!
# Physical-coordinate equation (5.32) on Definition-5.11 classes

This file gives a conditional Definition-5.11 descent of the literal
normalized physical-coordinate equation-(5.32) term.  On a representative
whose complete physical label set is `[1, |M|_p]`, the line carrying physical
label `j` is placed in finite coordinate `j - 1`.  The root argument is the
paper configuration on `[1, s]`.  On a non-normalized representative the raw
term is defined to be zero.

A physical labeled-molecule isomorphism preserves the complete label set and
the particle-line number, so normalization is invariant in both directions.
On the normalized branch, covariance requires an explicit hypothesis saying
that the two physical charts are compatible with the supplied molecule-data
isomorphism.  Carrier-exact equation (5.15) and density covariance then
transport the signed integral.  Proof irrelevance identifies the transported
integrability certificate with the certificate selected by the target-side
integrability family.

Regular and error integrability families are required only on normalized
exact representatives.  The chart-compatibility families, integrability
families, carrier-exact equation (5.15), and density covariance all remain
explicit inputs.  This file does not construct any of those inputs, prove
summability, or assert equation (5.34).
-/

namespace Boltzmann.HardSphere

open Boltzmann.Molecule
open scoped BigOperators

noncomputable section

/-! ## Invariance of the normalized physical label set -/

/-- The literal normalization `p(M) = [1, |M|_p]` is invariant in both
directions under every physical-label-preserving molecule isomorphism. -/
theorem remark513NormalizedLabelSet_physicalIso_iff
    {source target : LabeledMolecule}
    (iso : PhysicalLabeledMoleculeIso source target) :
    Remark513NormalizedLabelSet target ↔
      Remark513NormalizedLabelSet source := by
  unfold Remark513NormalizedLabelSet
  rw [iso.labelSet_eq, iso.dataIso.particleLineNumber_eq]

/-! ## Explicit physical-chart compatibility families -/

/-- Every physical isomorphism between normalized exact regular
representatives is compatible with their literal `j |-> j - 1` charts.  This
is an explicit structural hypothesis, not an automatically generated
certificate. -/
def Definition57ExactFEquation532PhysicalChartCompatibleFamily
    (parameters : Definition57Parameters) (ell s : ℕ) : Prop :=
  ∀ (source target : Definition57ExactF parameters ell s)
    (iso : PhysicalLabeledMoleculeIso source.1 target.1)
    (sourceNormalized : Remark513NormalizedLabelSet source.1)
    (targetNormalized : Remark513NormalizedLabelSet target.1),
    iso.dataIso.NormalizedLineLabelingCompatible
      (remark513PhysicalNormalizedLineLabeling
        source.1 sourceNormalized)
      (remark513PhysicalNormalizedLineLabeling
        target.1 targetNormalized)

/-- The analogous physical-chart compatibility family on normalized exact
error representatives. -/
def Definition57ExactFErrorEquation532PhysicalChartCompatibleFamily
    (parameters : Definition57Parameters) (ell s : ℕ) : Prop :=
  ∀ (source target : Definition57ExactFError parameters ell s)
    (iso : PhysicalLabeledMoleculeIso source.1 target.1)
    (sourceNormalized : Remark513NormalizedLabelSet source.1)
    (targetNormalized : Remark513NormalizedLabelSet target.1),
    iso.dataIso.NormalizedLineLabelingCompatible
      (remark513PhysicalNormalizedLineLabeling
        source.1 sourceNormalized)
      (remark513PhysicalNormalizedLineLabeling
        target.1 targetNormalized)

/-! ## Integrability only on normalized exact representatives -/

/-- Signed integrability in the literal physical chart for every normalized
exact regular representative.  No certificate is requested for a
non-normalized representative. -/
def Definition57ExactFEquation532PhysicalSignedIntegrableFamily
    {d ell : ℕ} (parameters : Definition57Parameters) (s : ℕ)
    (penrose : Definition57CarrierExactPenroseFamily d ell)
    (tau : PositiveLayerWidth)
    (density : Definition57RealDensityEvolution d) : Prop :=
  ∀ (M : Definition57ExactF parameters ell s)
    (normalized : Remark513NormalizedLabelSet M.1),
    Definition57Equation532SignedIntegrable penrose
      (definition57ExactFToOneLayerMolecule parameters ell s M)
      tau density
      (remark513PhysicalNormalizedLineLabeling M.1 normalized)

/-- Signed integrability in the literal physical chart for every normalized
exact error representative. -/
def Definition57ExactFErrorEquation532PhysicalSignedIntegrableFamily
    {d ell : ℕ} (parameters : Definition57Parameters) (s : ℕ)
    (penrose : Definition57CarrierExactPenroseFamily d ell)
    (tau : PositiveLayerWidth)
    (density : Definition57RealDensityEvolution d) : Prop :=
  ∀ (M : Definition57ExactFError parameters ell s)
    (normalized : Remark513NormalizedLabelSet M.1),
    Definition57Equation532SignedIntegrable penrose
      (definition57ExactFErrorToOneLayerMolecule parameters ell s M)
      tau density
      (remark513PhysicalNormalizedLineLabeling M.1 normalized)

/-! ## Normalized-branch raw equation-(5.32) terms -/

/-- The regular physical-coordinate equation-(5.32) raw term.  It is the
literal paper-coordinate term on a normalized representative and zero on a
non-normalized representative. -/
noncomputable def definition57ExactFEquation532PhysicalSignedRawTerm
    {d ell : ℕ} (parameters : Definition57Parameters) (s : ℕ)
    (penrose : Definition57CarrierExactPenroseFamily d ell)
    (epsilon : ℝ) (tau : PositiveLayerWidth)
    (density : Definition57RealDensityEvolution d)
    (integrableFamily :
      Definition57ExactFEquation532PhysicalSignedIntegrableFamily
        parameters s penrose tau density) :
    Definition57ExactF parameters ell s → PaperConfiguration d s → ℝ := by
  classical
  exact fun M z ↦
    if normalized : Remark513NormalizedLabelSet M.1 then
      definition57Equation532PaperSignedTerm penrose
        (definition57ExactFToOneLayerMolecule parameters ell s M) s
        normalized
        (definition57ExactFToOneLayerMolecule_rootLabelSet_eq_Icc
          parameters ell s M)
        epsilon tau density (integrableFamily M normalized) z
    else 0

/-- The error-family physical-coordinate raw term, with the same normalized
branch and zero extension. -/
noncomputable def definition57ExactFErrorEquation532PhysicalSignedRawTerm
    {d ell : ℕ} (parameters : Definition57Parameters) (s : ℕ)
    (penrose : Definition57CarrierExactPenroseFamily d ell)
    (epsilon : ℝ) (tau : PositiveLayerWidth)
    (density : Definition57RealDensityEvolution d)
    (integrableFamily :
      Definition57ExactFErrorEquation532PhysicalSignedIntegrableFamily
        parameters s penrose tau density) :
    Definition57ExactFError parameters ell s →
      PaperConfiguration d s → ℝ := by
  classical
  exact fun M z ↦
    if normalized : Remark513NormalizedLabelSet M.1 then
      definition57Equation532PaperSignedTerm penrose
        (definition57ExactFErrorToOneLayerMolecule parameters ell s M) s
        normalized
        (definition57ExactFErrorToOneLayerMolecule_rootLabelSet_eq_Icc
          parameters ell s M)
        epsilon tau density (integrableFamily M normalized) z
    else 0

/-- On a normalized regular representative, the dependent raw term unfolds
to the literal physical-coordinate paper term. -/
theorem definition57ExactFEquation532PhysicalSignedRawTerm_eq_of_normalized
    {d ell : ℕ} (parameters : Definition57Parameters) (s : ℕ)
    (penrose : Definition57CarrierExactPenroseFamily d ell)
    (epsilon : ℝ) (tau : PositiveLayerWidth)
    (density : Definition57RealDensityEvolution d)
    (integrableFamily :
      Definition57ExactFEquation532PhysicalSignedIntegrableFamily
        parameters s penrose tau density)
    (M : Definition57ExactF parameters ell s)
    (normalized : Remark513NormalizedLabelSet M.1)
    (z : PaperConfiguration d s) :
    definition57ExactFEquation532PhysicalSignedRawTerm parameters s penrose
        epsilon tau density integrableFamily M z =
      definition57Equation532PaperSignedTerm penrose
        (definition57ExactFToOneLayerMolecule parameters ell s M) s
        normalized
        (definition57ExactFToOneLayerMolecule_rootLabelSet_eq_Icc
          parameters ell s M)
        epsilon tau density (integrableFamily M normalized) z := by
  classical
  unfold definition57ExactFEquation532PhysicalSignedRawTerm
  rw [dif_pos normalized]

/-- On a non-normalized regular representative, the dependent raw term is
zero. -/
theorem definition57ExactFEquation532PhysicalSignedRawTerm_eq_zero
    {d ell : ℕ} (parameters : Definition57Parameters) (s : ℕ)
    (penrose : Definition57CarrierExactPenroseFamily d ell)
    (epsilon : ℝ) (tau : PositiveLayerWidth)
    (density : Definition57RealDensityEvolution d)
    (integrableFamily :
      Definition57ExactFEquation532PhysicalSignedIntegrableFamily
        parameters s penrose tau density)
    (M : Definition57ExactF parameters ell s)
    (notNormalized : ¬ Remark513NormalizedLabelSet M.1)
    (z : PaperConfiguration d s) :
    definition57ExactFEquation532PhysicalSignedRawTerm parameters s penrose
        epsilon tau density integrableFamily M z = 0 := by
  classical
  unfold definition57ExactFEquation532PhysicalSignedRawTerm
  rw [dif_neg notNormalized]

/-- On a normalized error representative, the dependent raw term unfolds to
the literal physical-coordinate paper term. -/
theorem
    definition57ExactFErrorEquation532PhysicalSignedRawTerm_eq_of_normalized
    {d ell : ℕ} (parameters : Definition57Parameters) (s : ℕ)
    (penrose : Definition57CarrierExactPenroseFamily d ell)
    (epsilon : ℝ) (tau : PositiveLayerWidth)
    (density : Definition57RealDensityEvolution d)
    (integrableFamily :
      Definition57ExactFErrorEquation532PhysicalSignedIntegrableFamily
        parameters s penrose tau density)
    (M : Definition57ExactFError parameters ell s)
    (normalized : Remark513NormalizedLabelSet M.1)
    (z : PaperConfiguration d s) :
    definition57ExactFErrorEquation532PhysicalSignedRawTerm parameters s
        penrose epsilon tau density integrableFamily M z =
      definition57Equation532PaperSignedTerm penrose
        (definition57ExactFErrorToOneLayerMolecule parameters ell s M) s
        normalized
        (definition57ExactFErrorToOneLayerMolecule_rootLabelSet_eq_Icc
          parameters ell s M)
        epsilon tau density (integrableFamily M normalized) z := by
  classical
  unfold definition57ExactFErrorEquation532PhysicalSignedRawTerm
  rw [dif_pos normalized]

/-- On a non-normalized error representative, the dependent raw term is
zero. -/
theorem definition57ExactFErrorEquation532PhysicalSignedRawTerm_eq_zero
    {d ell : ℕ} (parameters : Definition57Parameters) (s : ℕ)
    (penrose : Definition57CarrierExactPenroseFamily d ell)
    (epsilon : ℝ) (tau : PositiveLayerWidth)
    (density : Definition57RealDensityEvolution d)
    (integrableFamily :
      Definition57ExactFErrorEquation532PhysicalSignedIntegrableFamily
        parameters s penrose tau density)
    (M : Definition57ExactFError parameters ell s)
    (notNormalized : ¬ Remark513NormalizedLabelSet M.1)
    (z : PaperConfiguration d s) :
    definition57ExactFErrorEquation532PhysicalSignedRawTerm parameters s
        penrose epsilon tau density integrableFamily M z = 0 := by
  classical
  unfold definition57ExactFErrorEquation532PhysicalSignedRawTerm
  rw [dif_neg notNormalized]

/-! ## Physical invariance of the raw terms -/

/-- The regular normalized-branch raw term is pointwise physically
invariant.  The positive branch uses compatible-chart covariance; the
negative branch uses invariance of the normalization predicate. -/
theorem
    definition57ExactFEquation532PhysicalSignedRawTerm_physicalInvariant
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
        parameters s penrose tau density) :
    Definition57ExactFPointwisePhysicalInvariant
      (definition57ExactFEquation532PhysicalSignedRawTerm
        parameters s penrose epsilon tau density integrableFamily) := by
  intro z source target iso
  have normalizedIff : Remark513NormalizedLabelSet target.1 ↔
      Remark513NormalizedLabelSet source.1 :=
    remark513NormalizedLabelSet_physicalIso_iff iso
  by_cases sourceNormalized : Remark513NormalizedLabelSet source.1
  · have targetNormalized : Remark513NormalizedLabelSet target.1 :=
      normalizedIff.mpr sourceNormalized
    have covariance :=
      definition57Equation532PaperSignedTerm_physicalIso_of_compatible
        equation515
        (definition57ExactFToOneLayerMolecule parameters ell s source)
        (definition57ExactFToOneLayerMolecule parameters ell s target)
        iso s sourceNormalized targetNormalized
        (definition57ExactFToOneLayerMolecule_rootLabelSet_eq_Icc
          parameters ell s source)
        (definition57ExactFToOneLayerMolecule_rootLabelSet_eq_Icc
          parameters ell s target)
        (compatibleFamily source target iso
          sourceNormalized targetNormalized)
        epsilon tau density densityInvariant
        (integrableFamily source sourceNormalized) z
    rw [definition57ExactFEquation532PhysicalSignedRawTerm_eq_of_normalized
      parameters s penrose epsilon tau density integrableFamily source
      sourceNormalized z,
      definition57ExactFEquation532PhysicalSignedRawTerm_eq_of_normalized
        parameters s penrose epsilon tau density integrableFamily target
        targetNormalized z]
    exact covariance.symm
  · have targetNotNormalized :
        ¬ Remark513NormalizedLabelSet target.1 := by
      intro targetNormalized
      exact sourceNormalized (normalizedIff.mp targetNormalized)
    rw [definition57ExactFEquation532PhysicalSignedRawTerm_eq_zero
      parameters s penrose epsilon tau density integrableFamily source
      sourceNormalized z,
      definition57ExactFEquation532PhysicalSignedRawTerm_eq_zero
        parameters s penrose epsilon tau density integrableFamily target
        targetNotNormalized z]

/-- The analogous pointwise physical invariance theorem for exact error
representatives. -/
theorem
    definition57ExactFErrorEquation532PhysicalSignedRawTerm_physicalInvariant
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
        parameters s penrose tau density) :
    Definition57ExactFErrorPointwisePhysicalInvariant
      (definition57ExactFErrorEquation532PhysicalSignedRawTerm
        parameters s penrose epsilon tau density integrableFamily) := by
  intro z source target iso
  have normalizedIff : Remark513NormalizedLabelSet target.1 ↔
      Remark513NormalizedLabelSet source.1 :=
    remark513NormalizedLabelSet_physicalIso_iff iso
  by_cases sourceNormalized : Remark513NormalizedLabelSet source.1
  · have targetNormalized : Remark513NormalizedLabelSet target.1 :=
      normalizedIff.mpr sourceNormalized
    have covariance :=
      definition57Equation532PaperSignedTerm_physicalIso_of_compatible
        equation515
        (definition57ExactFErrorToOneLayerMolecule parameters ell s source)
        (definition57ExactFErrorToOneLayerMolecule parameters ell s target)
        iso s sourceNormalized targetNormalized
        (definition57ExactFErrorToOneLayerMolecule_rootLabelSet_eq_Icc
          parameters ell s source)
        (definition57ExactFErrorToOneLayerMolecule_rootLabelSet_eq_Icc
          parameters ell s target)
        (compatibleFamily source target iso
          sourceNormalized targetNormalized)
        epsilon tau density densityInvariant
        (integrableFamily source sourceNormalized) z
    rw [
      definition57ExactFErrorEquation532PhysicalSignedRawTerm_eq_of_normalized
        parameters s penrose epsilon tau density integrableFamily source
        sourceNormalized z,
      definition57ExactFErrorEquation532PhysicalSignedRawTerm_eq_of_normalized
        parameters s penrose epsilon tau density integrableFamily target
        targetNormalized z]
    exact covariance.symm
  · have targetNotNormalized :
        ¬ Remark513NormalizedLabelSet target.1 := by
      intro targetNormalized
      exact sourceNormalized (normalizedIff.mp targetNormalized)
    rw [definition57ExactFErrorEquation532PhysicalSignedRawTerm_eq_zero
      parameters s penrose epsilon tau density integrableFamily source
      sourceNormalized z,
      definition57ExactFErrorEquation532PhysicalSignedRawTerm_eq_zero
        parameters s penrose epsilon tau density integrableFamily target
        targetNotNormalized z]

/-! ## Conditional Definition-5.11 descent -/

/-- The literal physical-coordinate signed equation-(5.32) term on regular
Definition-5.11 classes. -/
noncomputable def definition511FEquation532PhysicalSignedTerm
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
        parameters s penrose tau density) :
    Definition511F parameters ell s → PaperConfiguration d s → ℝ :=
  definition511FRemark513SubtypePointwiseAverage parameters ell s
    (definition57ExactFEquation532PhysicalSignedRawTerm
      parameters s penrose epsilon tau density integrableFamily)
    (definition57ExactFEquation532PhysicalSignedRawTerm_physicalInvariant
      parameters s equation515 epsilon tau density densityInvariant
        compatibleFamily integrableFamily)

/-- The literal physical-coordinate signed equation-(5.32) term on error
Definition-5.11 classes. -/
noncomputable def definition511FErrorEquation532PhysicalSignedTerm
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
        parameters s penrose tau density) :
    Definition511FError parameters ell s → PaperConfiguration d s → ℝ :=
  definition511FErrorRemark513SubtypePointwiseAverage parameters ell s
    (definition57ExactFErrorEquation532PhysicalSignedRawTerm
      parameters s penrose epsilon tau density integrableFamily)
    (definition57ExactFErrorEquation532PhysicalSignedRawTerm_physicalInvariant
      parameters s equation515 epsilon tau density densityInvariant
        compatibleFamily integrableFamily)

/-! ## Exact representative permutation formulas -/

/-- On a regular exact representative, the descended physical-coordinate
term is the normalized non-root permutation sum with the paper's factorial
denominator. -/
theorem
    definition511FEquation532PhysicalSignedTerm_class_eq_permutation_sum_div_factorial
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
    (M : Definition57ExactF parameters ell s)
    (z : PaperConfiguration d s) :
    definition511FEquation532PhysicalSignedTerm parameters s equation515
        epsilon tau density densityInvariant compatibleFamily integrableFamily
        (definition511FClass parameters ell s M) z =
      (∑ permutation : NonrootLinePermutation
          (definition57ExactFRemark513NormalizedRepresentative
            parameters ell s M).1,
        definition57ExactFEquation532PhysicalSignedRawTerm
          parameters s penrose epsilon tau density integrableFamily
          (definition57ExactFRelabelByNonrootPermutation parameters ell s
            (definition57ExactFRemark513NormalizedRepresentative
              parameters ell s M) permutation)
          z) /
        ((M.1.data.incidence.particleLineNumber - s).factorial : ℝ) := by
  exact
    definition511FRemark513SubtypePointwiseAverage_class_eq_permutation_sum_div_factorial
      parameters ell s
      (definition57ExactFEquation532PhysicalSignedRawTerm
        parameters s penrose epsilon tau density integrableFamily)
      (definition57ExactFEquation532PhysicalSignedRawTerm_physicalInvariant
        parameters s equation515 epsilon tau density densityInvariant
          compatibleFamily integrableFamily)
      M z

/-- On an error exact representative, the descended physical-coordinate
term has the analogous exact permutation formula. -/
theorem
    definition511FErrorEquation532PhysicalSignedTerm_class_eq_permutation_sum_div_factorial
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
    (M : Definition57ExactFError parameters ell s)
    (z : PaperConfiguration d s) :
    definition511FErrorEquation532PhysicalSignedTerm parameters s equation515
        epsilon tau density densityInvariant compatibleFamily integrableFamily
        (definition511FErrorClass parameters ell s M) z =
      (∑ permutation : NonrootLinePermutation
          (definition57ExactFErrorRemark513NormalizedRepresentative
            parameters ell s M).1,
        definition57ExactFErrorEquation532PhysicalSignedRawTerm
          parameters s penrose epsilon tau density integrableFamily
          (definition57ExactFErrorRelabelByNonrootPermutation
            parameters ell s
            (definition57ExactFErrorRemark513NormalizedRepresentative
              parameters ell s M) permutation)
          z) /
        ((M.1.data.incidence.particleLineNumber - s).factorial : ℝ) := by
  exact
    definition511FErrorRemark513SubtypePointwiseAverage_class_eq_permutation_sum_div_factorial
      parameters ell s
      (definition57ExactFErrorEquation532PhysicalSignedRawTerm
        parameters s penrose epsilon tau density integrableFamily)
      (definition57ExactFErrorEquation532PhysicalSignedRawTerm_physicalInvariant
        parameters s equation515 epsilon tau density densityInvariant
          compatibleFamily integrableFamily)
      M z

end

end Boltzmann.HardSphere
