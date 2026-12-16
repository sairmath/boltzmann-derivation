module

public import Boltzmann.HardSphere.Remark513Definition511SubtypeAverage
public import Boltzmann.HardSphere.Remark513Equation515NormalizedPhysicalBoundary
public import Boltzmann.HardSphere.Remark513Equation532ChartedCovariance
public import Boltzmann.HardSphere.Remark513Equation532Definition511
public import Boltzmann.HardSphere.Remark513Equation534OrbitSum

/-!
# Chart-correct physical equation (5.32) on regular Definition-5.11 classes

This file descends the chart-conjugated equation-(5.32) term to the regular
Definition-5.11 quotient.  On a normalized exact representative, its selected
line chart is the paper's physical chart `j |-> j - 1`; on a non-normalized
exact representative, the raw term is zero.  Conjugating the carrier-exact
Penrose operator into the selected chart makes physical invariance follow
from equation (5.15) only on normalized exact regular representatives related
by a physical labeled-molecule isomorphism, together with ordinary
finite-coordinate symmetry of the real density.  No raw-index
chart-compatibility family is required.  The stronger global carrier-exact
equation projects to this recurrence-local boundary.

The resulting class term is the exact Remark-5.13 subtype average.  Its
representative formula has the paper's non-root permutation sum and factorial
denominator, and its flattened outer sum gives equation (5.34) under an
explicit summability premise.

The equation-(5.39) source spine now applies the same chart-conjugated
operator to its normalized retained marginal, and the post-`L1` endpoint is
identified directly with the orbit term defined here.  No equality with the
older un-conjugated physical term is asserted or required.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open Boltzmann.Molecule
open MeasureTheory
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
  rw [dite_eq_left normalized]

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
  rw [dite_eq_right notNormalized]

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

/-! ## Recurrence-local charted covariance -/

/-- Pointwise charted equation-(5.32) covariance on the normalized exact
regular representatives used by the Definition-5.11 descent.

Only source normalization enters the equation-(5.15) premise.  The selected
source and target charts are supplied separately, so no target-normalization
premise is needed by this chart-generic statement. -/
theorem definition57ExactFEquation532ChartedSignedIntegrand_physicalIso
    {d ell : ℕ} (parameters : Definition57Parameters) (s : ℕ)
    {penrose : Definition57CarrierExactPenroseFamily d ell}
    (equation515 : Definition57ExactFNormalizedPhysicalEquation515
      parameters s penrose)
    (source target : Definition57ExactF parameters ell s)
    (sourceNormalized : Remark513NormalizedLabelSet source.1)
    (iso : PhysicalLabeledMoleculeIso source.1 target.1)
    (sourceLabels : NormalizedLineLabeling source.1.data.incidence)
    (targetLabels : NormalizedLineLabeling target.1.data.incidence)
    (tau : PositiveLayerWidth)
    (density : Definition57RealDensityEvolution d)
    (densityInvariant : Definition57RealDensityFinEquivInvariant density)
    (root : MoleculeRootConfiguration d target.1.data)
    (nonroot : MoleculeNonrootConfiguration d target.1.data) :
    definition57ChartedPenroseOperator penrose
        (definition57ExactFToOneLayerMolecule parameters ell s target)
        targetLabels
        (definition57Equation532Input density
          (definition57ExactFToOneLayerMolecule parameters ell s target) tau)
        (assembleMoleculeConfiguration targetLabels (root, nonroot)) =
      definition57ChartedPenroseOperator penrose
        (definition57ExactFToOneLayerMolecule parameters ell s source)
        sourceLabels
        (definition57Equation532Input density
          (definition57ExactFToOneLayerMolecule parameters ell s source) tau)
        (assembleMoleculeConfiguration sourceLabels
          (iso.dataIso.rootConfigurationMeasurableEquiv d root,
            iso.dataIso.nonrootConfigurationMeasurableEquiv d nonroot)) := by
  let sourceM :=
    definition57ExactFToOneLayerMolecule parameters ell s source
  let targetM :=
    definition57ExactFToOneLayerMolecule parameters ell s target
  change PhysicalLabeledMoleculeIso sourceM.molecule targetM.molecule at iso
  change NormalizedLineLabeling sourceM.molecule.data.incidence at sourceLabels
  change NormalizedLineLabeling targetM.molecule.data.incidence at targetLabels
  change MoleculeRootConfiguration d targetM.molecule.data at root
  change MoleculeNonrootConfiguration d targetM.molecule.data at nonroot
  let chartTransport :=
    iso.dataIso.normalizedLineConfigurationEquiv d sourceLabels targetLabels
  have operatorCovariance :=
    definition57ChartedPenroseOperator_equation515_of_pair sourceM targetM
      (PhysicalLabeledMoleculeIso.toDefinition57OrderPreservingNonrootRelabeling
        iso)
      (equation515 source target sourceNormalized iso)
      sourceLabels targetLabels
  have pointwiseCovariance := congrArg
    (fun operator : Definition57LinearOperator
        (Boltzmann.Configuration d source.1.data.incidence.lineCount) ↦
      operator (definition57Equation532Input density sourceM tau)
        (chartTransport
          (assembleMoleculeConfiguration targetLabels (root, nonroot))))
    operatorCovariance
  have densityPullback :
      definition57PullbackFunction chartTransport
          (definition57Equation532Input density sourceM tau) =
        definition57Equation532Input density targetM tau :=
    definition57Equation532Input_pullback_normalizedLineConfigurationEquiv
      density densityInvariant sourceM targetM iso.dataIso sourceLabels
      targetLabels tau
  change
    definition57ChartedPenroseOperator penrose targetM targetLabels
        (definition57PullbackFunction chartTransport
          (definition57Equation532Input density sourceM tau))
        (chartTransport.symm
          (chartTransport
            (assembleMoleculeConfiguration targetLabels (root, nonroot)))) =
      definition57ChartedPenroseOperator penrose sourceM sourceLabels
        (definition57Equation532Input density sourceM tau)
        (chartTransport
          (assembleMoleculeConfiguration targetLabels (root, nonroot)))
    at pointwiseCovariance
  rw [Equiv.symm_apply_apply, densityPullback,
    iso.dataIso.normalizedLineConfigurationEquiv_assemble d sourceLabels
      targetLabels root nonroot]
    at pointwiseCovariance
  exact pointwiseCovariance

/-- Source integrability transports to the target selected chart using only
the recurrence-local covariance equality for this exact regular pair. -/
theorem definition57ExactFEquation532ChartedSignedIntegrable_physicalIso
    {d ell : ℕ} (parameters : Definition57Parameters) (s : ℕ)
    {penrose : Definition57CarrierExactPenroseFamily d ell}
    (equation515 : Definition57ExactFNormalizedPhysicalEquation515
      parameters s penrose)
    (source target : Definition57ExactF parameters ell s)
    (sourceNormalized : Remark513NormalizedLabelSet source.1)
    (iso : PhysicalLabeledMoleculeIso source.1 target.1)
    (sourceLabels : NormalizedLineLabeling source.1.data.incidence)
    (targetLabels : NormalizedLineLabeling target.1.data.incidence)
    (tau : PositiveLayerWidth)
    (density : Definition57RealDensityEvolution d)
    (densityInvariant : Definition57RealDensityFinEquivInvariant density)
    (sourceIntegrable : Definition57Equation532ChartedSignedIntegrable
      penrose
      (definition57ExactFToOneLayerMolecule parameters ell s source)
      tau density sourceLabels) :
    Definition57Equation532ChartedSignedIntegrable penrose
      (definition57ExactFToOneLayerMolecule parameters ell s target)
      tau density targetLabels := by
  let sourceM :=
    definition57ExactFToOneLayerMolecule parameters ell s source
  let targetM :=
    definition57ExactFToOneLayerMolecule parameters ell s target
  change PhysicalLabeledMoleculeIso sourceM.molecule targetM.molecule at iso
  change NormalizedLineLabeling sourceM.molecule.data.incidence at sourceLabels
  change NormalizedLineLabeling targetM.molecule.data.incidence at targetLabels
  change Definition57Equation532ChartedSignedIntegrable
    penrose sourceM tau density sourceLabels at sourceIntegrable
  change Definition57Equation532ChartedSignedIntegrable
    penrose targetM tau density targetLabels
  intro root
  let sourceRoot :=
    iso.dataIso.rootConfigurationMeasurableEquiv d root
  let sourceIntegrand :
      MoleculeNonrootConfiguration d sourceM.molecule.data → ℝ :=
    fun nonroot ↦
      definition57ChartedPenroseOperator penrose sourceM sourceLabels
        (definition57Equation532Input density sourceM tau)
        (assembleMoleculeConfiguration sourceLabels
          (sourceRoot, nonroot))
  have transportedIntegrable : Integrable
      (fun nonroot : MoleculeNonrootConfiguration d targetM.molecule.data ↦
        sourceIntegrand
          (iso.dataIso.nonrootConfigurationMeasurableEquiv d nonroot)) :=
    (iso.dataIso.integrable_comp_nonrootConfigurationMeasurableEquiv_iff
      d sourceIntegrand).2 (sourceIntegrable sourceRoot)
  have integrandEquality :
      (fun nonroot : MoleculeNonrootConfiguration d targetM.molecule.data ↦
        definition57ChartedPenroseOperator penrose targetM targetLabels
          (definition57Equation532Input density targetM tau)
          (assembleMoleculeConfiguration targetLabels (root, nonroot))) =
      (fun nonroot : MoleculeNonrootConfiguration d targetM.molecule.data ↦
        sourceIntegrand
          (iso.dataIso.nonrootConfigurationMeasurableEquiv d nonroot)) := by
    funext nonroot
    exact definition57ExactFEquation532ChartedSignedIntegrand_physicalIso
      parameters s equation515 source target sourceNormalized iso
      sourceLabels targetLabels tau density densityInvariant root nonroot
  rw [integrandEquality]
  exact transportedIntegrable

/-- The complete charted signed integral is covariant under the restricted
operator premise used by the regular recurrence descent. -/
theorem definition57ExactFEquation532ChartedSignedTerm_physicalIso
    {d ell : ℕ} (parameters : Definition57Parameters) (s : ℕ)
    {penrose : Definition57CarrierExactPenroseFamily d ell}
    (equation515 : Definition57ExactFNormalizedPhysicalEquation515
      parameters s penrose)
    (source target : Definition57ExactF parameters ell s)
    (sourceNormalized : Remark513NormalizedLabelSet source.1)
    (iso : PhysicalLabeledMoleculeIso source.1 target.1)
    (sourceLabels : NormalizedLineLabeling source.1.data.incidence)
    (targetLabels : NormalizedLineLabeling target.1.data.incidence)
    (epsilon : ℝ) (tau : PositiveLayerWidth)
    (density : Definition57RealDensityEvolution d)
    (densityInvariant : Definition57RealDensityFinEquivInvariant density)
    (sourceIntegrable : Definition57Equation532ChartedSignedIntegrable
      penrose
      (definition57ExactFToOneLayerMolecule parameters ell s source)
      tau density sourceLabels)
    (root : MoleculeRootConfiguration d target.1.data) :
    definition57Equation532ChartedSignedTerm penrose
        (definition57ExactFToOneLayerMolecule parameters ell s target)
        epsilon tau density targetLabels
        (definition57ExactFEquation532ChartedSignedIntegrable_physicalIso
          parameters s equation515 source target sourceNormalized iso
          sourceLabels targetLabels tau density densityInvariant
          sourceIntegrable)
        root =
      definition57Equation532ChartedSignedTerm penrose
        (definition57ExactFToOneLayerMolecule parameters ell s source)
        epsilon tau density sourceLabels sourceIntegrable
        (iso.dataIso.rootConfigurationMeasurableEquiv d root) := by
  let sourceM :=
    definition57ExactFToOneLayerMolecule parameters ell s source
  let targetM :=
    definition57ExactFToOneLayerMolecule parameters ell s target
  change PhysicalLabeledMoleculeIso sourceM.molecule targetM.molecule at iso
  change NormalizedLineLabeling sourceM.molecule.data.incidence at sourceLabels
  change NormalizedLineLabeling targetM.molecule.data.incidence at targetLabels
  change MoleculeRootConfiguration d targetM.molecule.data at root
  change Definition57Equation532ChartedSignedIntegrable
    penrose sourceM tau density sourceLabels at sourceIntegrable
  unfold definition57Equation532ChartedSignedTerm
  rw [associatedIntegralEpsilonFactor_eq_of_moleculeDataIso
    iso.dataIso epsilon]
  let sourceRoot :=
    iso.dataIso.rootConfigurationMeasurableEquiv d root
  let sourceIntegrand :
      MoleculeNonrootConfiguration d sourceM.molecule.data → ℝ :=
    fun nonroot ↦
      definition57ChartedPenroseOperator penrose sourceM sourceLabels
        (definition57Equation532Input density sourceM tau)
        (assembleMoleculeConfiguration sourceLabels
          (sourceRoot, nonroot))
  have integrandEquality :
      (fun nonroot : MoleculeNonrootConfiguration d targetM.molecule.data ↦
        definition57ChartedPenroseOperator penrose targetM targetLabels
          (definition57Equation532Input density targetM tau)
          (assembleMoleculeConfiguration targetLabels (root, nonroot))) =
      (fun nonroot : MoleculeNonrootConfiguration d targetM.molecule.data ↦
        sourceIntegrand
          (iso.dataIso.nonrootConfigurationMeasurableEquiv d nonroot)) := by
    funext nonroot
    exact definition57ExactFEquation532ChartedSignedIntegrand_physicalIso
      parameters s equation515 source target sourceNormalized iso
      sourceLabels targetLabels tau density densityInvariant root nonroot
  rw [integrandEquality,
    iso.dataIso.integral_comp_nonrootConfigurationMeasurableEquiv]
  simp only [sourceM, sourceRoot, sourceIntegrand]
  rfl

/-- Paper-coordinate covariance on normalized exact regular representatives.
Target normalization is an input only for constructing its selected physical
chart; it is derived from source normalization by the caller below. -/
theorem
    definition57ExactFEquation532PhysicalChartedPaperSignedTerm_physicalIso
    {d ell : ℕ} (parameters : Definition57Parameters) (s : ℕ)
    {penrose : Definition57CarrierExactPenroseFamily d ell}
    (equation515 : Definition57ExactFNormalizedPhysicalEquation515
      parameters s penrose)
    (source target : Definition57ExactF parameters ell s)
    (sourceNormalized : Remark513NormalizedLabelSet source.1)
    (targetNormalized : Remark513NormalizedLabelSet target.1)
    (iso : PhysicalLabeledMoleculeIso source.1 target.1)
    (epsilon : ℝ) (tau : PositiveLayerWidth)
    (density : Definition57RealDensityEvolution d)
    (densityInvariant : Definition57RealDensityFinEquivInvariant density)
    (sourceIntegrable :
      Definition57Equation532PhysicalChartedSignedIntegrable penrose
        (definition57ExactFToOneLayerMolecule parameters ell s source)
        sourceNormalized tau density)
    (z : PaperConfiguration d s) :
    definition57Equation532PhysicalChartedPaperSignedTerm penrose
        (definition57ExactFToOneLayerMolecule parameters ell s target) s
        targetNormalized
        (definition57ExactFToOneLayerMolecule_rootLabelSet_eq_Icc
          parameters ell s target)
        epsilon tau density
        (definition57ExactFEquation532ChartedSignedIntegrable_physicalIso
          parameters s equation515 source target sourceNormalized iso
          (remark513PhysicalNormalizedLineLabeling source.1 sourceNormalized)
          (remark513PhysicalNormalizedLineLabeling target.1 targetNormalized)
          tau density densityInvariant sourceIntegrable)
        z =
      definition57Equation532PhysicalChartedPaperSignedTerm penrose
        (definition57ExactFToOneLayerMolecule parameters ell s source) s
        sourceNormalized
        (definition57ExactFToOneLayerMolecule_rootLabelSet_eq_Icc
          parameters ell s source)
        epsilon tau density sourceIntegrable z := by
  let sourceM :=
    definition57ExactFToOneLayerMolecule parameters ell s source
  let targetM :=
    definition57ExactFToOneLayerMolecule parameters ell s target
  let oneIso : PhysicalLabeledMoleculeIso
      sourceM.molecule targetM.molecule := iso
  let sourceRootLabels :
      sourceM.molecule.labels.rootLabelSet sourceM.molecule.data.layers =
        Finset.Icc 1 s :=
    definition57ExactFToOneLayerMolecule_rootLabelSet_eq_Icc
      parameters ell s source
  let targetRootLabels :
      targetM.molecule.labels.rootLabelSet targetM.molecule.data.layers =
        Finset.Icc 1 s :=
    definition57ExactFToOneLayerMolecule_rootLabelSet_eq_Icc
      parameters ell s target
  have rootNatural := remark513PaperConfigurationToMoleculeRoot_physicalIso
    oneIso s sourceRootLabels targetRootLabels z
  have covariance :=
    definition57ExactFEquation532ChartedSignedTerm_physicalIso
      parameters s equation515 source target sourceNormalized oneIso
      (remark513PhysicalNormalizedLineLabeling sourceM.molecule
        sourceNormalized)
      (remark513PhysicalNormalizedLineLabeling targetM.molecule
        targetNormalized)
      epsilon tau density densityInvariant sourceIntegrable
      (remark513PaperConfigurationToMoleculeRoot targetM.molecule s
        targetRootLabels z)
  have sourceRootNaturality := congrArg
    (fun root : MoleculeRootConfiguration d sourceM.molecule.data ↦
      definition57Equation532ChartedSignedTerm penrose sourceM
        epsilon tau density
        (remark513PhysicalNormalizedLineLabeling sourceM.molecule
          sourceNormalized)
        sourceIntegrable root)
    rootNatural
  have covarianceAtPaperRoot := covariance.trans sourceRootNaturality
  simpa only [definition57Equation532PhysicalChartedPaperSignedTerm,
    sourceM, targetM, sourceRootLabels, targetRootLabels] using
      covarianceAtPaperRoot

/-- The normalized-branch charted raw term is physically invariant.  The
positive branch is transported by chart-conjugated equation (5.15) and
finite-coordinate density symmetry; the zero branch follows from invariance
of the normalization predicate. -/
theorem
    definition57ExactFEquation532PhysicalChartedSignedRawTerm_physicalInvariant
    {d ell : ℕ} (parameters : Definition57Parameters) (s : ℕ)
    {penrose : Definition57CarrierExactPenroseFamily d ell}
    (equation515 : Definition57ExactFNormalizedPhysicalEquation515
      parameters s penrose)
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
      definition57ExactFEquation532PhysicalChartedPaperSignedTerm_physicalIso
        parameters s equation515 source target sourceNormalized
        targetNormalized iso epsilon tau density densityInvariant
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
    (equation515 : Definition57ExactFNormalizedPhysicalEquation515
      parameters s penrose)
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
    (equation515 : Definition57ExactFNormalizedPhysicalEquation515
      parameters s penrose)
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
    (equation515 : Definition57ExactFNormalizedPhysicalEquation515
      parameters s penrose)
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
