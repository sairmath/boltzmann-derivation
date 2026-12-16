module

public import Boltzmann.HardSphere.Proposition512Equation536PhysicalActualErrorPaperRootMajorant
public import Boltzmann.HardSphere.Proposition512Equation538IntegralTsum

/-!
# Zero-extended normalized tails for physical actual error

This module carries the support-aware paper-root actual-error majorant to the
normalized non-root tail used after equation (5.38).  It never turns
normalization and absence of links into realized paper-root support, and it
does not construct a full complementary flow, equation (5.6), positivity of
an independently supplied block, or orbit coverage.

The analytic boundary has exactly three fields: genuine discarded-tail
integrability for the actual operator and its zero-extended majorant, strong
measurability of the normalized actual terms, and an L1 boundary for the
normalized zero-extended majorant terms.  Product-norm summability and the
integral--series interchange for the actual terms are derived.
-/

@[expose] public section
namespace Boltzmann.HardSphere

open Boltzmann.Molecule
open MeasureTheory
open scoped BigOperators

set_option maxHeartbeats 1000000
set_option maxRecDepth 10000

noncomputable section

private noncomputable instance moleculeNonrootVolume_sigmaFinite_local
    {d : ℕ} {moleculeData : MoleculeData} :
    SigmaFinite
      (volume : Measure (MoleculeNonrootConfiguration d moleculeData)) := by
  change SigmaFinite (Measure.pi
    (fun _ : NonrootLine moleculeData.layers ↦
      (volume : Measure (Boltzmann.PhasePoint d))))
  exact Measure.pi.sigmaFinite
    (fun _ : NonrootLine moleculeData.layers ↦
      (volume : Measure (Boltzmann.PhasePoint d)))

/-! ## Direct source and zero-extended majorant tails -/

/-- The unchanged concrete source actual-error tail marginal. -/
private def definition538Equation517PhysicalActualErrorPaperRootSourceTailMarginal
    {d s : ℕ} {parameters : Definition48Parameters}
    {data : Definition48GrandCanonicalDynamics d parameters}
    {i : Fin parameters.L}
    {family :
      Definition512CurrentLayerGrandCanonicalPartialRealization data i}
    (sources : Definition536Equation517PhysicalAmbientSourceFamily
      (s := s) data i family)
    (M : Definition57ExactFError
      (parameters.definition57ParametersAt i) (i.1 + 1) s)
    (support : Definition538Equation517ActualErrorPhysicalSupport M)
    (k : ℕ) :
    Definition57Function
      (Boltzmann.Configuration d M.1.data.incidence.lineCount) :=
  definition517ActualErrorTailMarginal
    ((sources (M.1.data.incidence.lineCount + k)
      (definition536Equation517PhysicalActualError_rootCount_le_ambient
        M k)).physicalRetainedActualErrorOperator
      (definition536Equation517PhysicalActualErrorRetainedClass
        M support.1 support.2 k))
    (definition536PreviousSignedSectorDensity data i
      (M.1.data.incidence.lineCount + k))

/-- The support-only majorant tail marginal, canonically zero off realized
paper-root support. -/
private def
    definition538Equation517PhysicalActualErrorPaperRootZeroExtendedMajorantTailMarginal
    {d s : ℕ} {parameters : Definition48Parameters}
    {data : Definition48GrandCanonicalDynamics d parameters}
    {i : Fin parameters.L}
    {family :
      Definition512CurrentLayerGrandCanonicalPartialRealization data i}
    (sources : Definition536Equation517PhysicalAmbientSourceFamily
      (s := s) data i family)
    (unsignedBlocks :
      Definition536Equation517PhysicalActualErrorUnsignedBlockFamily
        (s := s) data i)
    (majorants :
      Definition536Equation517PhysicalActualErrorPaperRootMajorantBoundaryFamily
        sources unsignedBlocks)
    (M : Definition57ExactFError
      (parameters.definition57ParametersAt i) (i.1 + 1) s)
    (support : Definition538Equation517ActualErrorPhysicalSupport M)
    (k : ℕ) :
    Definition57Function
      (Boltzmann.Configuration d M.1.data.incidence.lineCount) :=
  definition517PhysicalMajorantTailMarginal
    (definition536Equation517PhysicalActualErrorPaperRootZeroExtendedMajorant
      sources unsignedBlocks majorants M support k)
    (definition536PreviousSignedSectorDensity data i
      (M.1.data.incidence.lineCount + k))

/-- The exact reciprocal-factorial actual tail term. -/
private def
    definition538Equation517PhysicalActualErrorPaperRootFactorialTailTerm
    {d s : ℕ} {parameters : Definition48Parameters}
    {data : Definition48GrandCanonicalDynamics d parameters}
    {i : Fin parameters.L}
    {family :
      Definition512CurrentLayerGrandCanonicalPartialRealization data i}
    (sources : Definition536Equation517PhysicalAmbientSourceFamily
      (s := s) data i family)
    (M : Definition57ExactFError
      (parameters.definition57ParametersAt i) (i.1 + 1) s)
    (support : Definition538Equation517ActualErrorPhysicalSupport M)
    (k : ℕ)
    (configuration : Boltzmann.Configuration d
      M.1.data.incidence.lineCount) : ℝ :=
  ((k.factorial : ℝ)⁻¹) *
    definition538Equation517PhysicalActualErrorPaperRootSourceTailMarginal
      sources M support k configuration

/-- The exact reciprocal-factorial zero-extended majorant tail term. -/
private def
    definition538Equation517PhysicalActualErrorPaperRootZeroExtendedMajorantFactorialTailTerm
    {d s : ℕ} {parameters : Definition48Parameters}
    {data : Definition48GrandCanonicalDynamics d parameters}
    {i : Fin parameters.L}
    {family :
      Definition512CurrentLayerGrandCanonicalPartialRealization data i}
    (sources : Definition536Equation517PhysicalAmbientSourceFamily
      (s := s) data i family)
    (unsignedBlocks :
      Definition536Equation517PhysicalActualErrorUnsignedBlockFamily
        (s := s) data i)
    (majorants :
      Definition536Equation517PhysicalActualErrorPaperRootMajorantBoundaryFamily
        sources unsignedBlocks)
    (M : Definition57ExactFError
      (parameters.definition57ParametersAt i) (i.1 + 1) s)
    (support : Definition538Equation517ActualErrorPhysicalSupport M)
    (k : ℕ)
    (configuration : Boltzmann.Configuration d
      M.1.data.incidence.lineCount) : ℝ :=
  ((k.factorial : ℝ)⁻¹) *
    definition538Equation517PhysicalActualErrorPaperRootZeroExtendedMajorantTailMarginal
      sources unsignedBlocks majorants M support k configuration

/-- The fixed-tail source term is dominated by the zero-extended majorant.
This holds whether or not the particular source/tail lies in the realized
range. -/
private theorem
    definition538Equation517PhysicalActualErrorPaperRootFactorialTailTerm_norm_le_zeroExtendedMajorant
    {d s : ℕ} {parameters : Definition48Parameters}
    {data : Definition48GrandCanonicalDynamics d parameters}
    {i : Fin parameters.L}
    {family :
      Definition512CurrentLayerGrandCanonicalPartialRealization data i}
    (sources : Definition536Equation517PhysicalAmbientSourceFamily
      (s := s) data i family)
    (unsignedBlocks :
      Definition536Equation517PhysicalActualErrorUnsignedBlockFamily
        (s := s) data i)
    (majorants :
      Definition536Equation517PhysicalActualErrorPaperRootMajorantBoundaryFamily
        sources unsignedBlocks)
    (M : Definition57ExactFError
      (parameters.definition57ParametersAt i) (i.1 + 1) s)
    (support : Definition538Equation517ActualErrorPhysicalSupport M)
    (k : ℕ)
    (integrability :
      Definition538Equation517PhysicalActualErrorPaperRootZeroExtendedTailIntegralBoundary
        sources unsignedBlocks majorants M support k)
    (configuration : Boltzmann.Configuration d
      M.1.data.incidence.lineCount) :
    ‖definition538Equation517PhysicalActualErrorPaperRootFactorialTailTerm
        sources M support k configuration‖ ≤
      definition538Equation517PhysicalActualErrorPaperRootZeroExtendedMajorantFactorialTailTerm
        sources unsignedBlocks majorants M support k configuration := by
  have marginalBound :=
    definition538Equation517PhysicalActualErrorPaperRootTailMarginal_abs_le_zeroExtendedMajorant
      sources unsignedBlocks majorants M support k integrability configuration
  have weightNonnegative : 0 ≤ ((k.factorial : ℝ)⁻¹) := by
    positivity
  unfold
    definition538Equation517PhysicalActualErrorPaperRootFactorialTailTerm
  unfold
    definition538Equation517PhysicalActualErrorPaperRootZeroExtendedMajorantFactorialTailTerm
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg weightNonnegative]
  exact mul_le_mul_of_nonneg_left marginalBound weightNonnegative

/-! ## Normalized non-root terms -/

/-- Restrict the direct source term to the normalized non-root chart above a
fixed root configuration. -/
def
    definition538Equation517PhysicalActualErrorPaperRootFactorialTailNonrootTerm
    {d s : ℕ} {parameters : Definition48Parameters}
    {data : Definition48GrandCanonicalDynamics d parameters}
    {i : Fin parameters.L}
    {family :
      Definition512CurrentLayerGrandCanonicalPartialRealization data i}
    (sources : Definition536Equation517PhysicalAmbientSourceFamily
      (s := s) data i family)
    (M : Definition57ExactFError
      (parameters.definition57ParametersAt i) (i.1 + 1) s)
    (support : Definition538Equation517ActualErrorPhysicalSupport M)
    (root : MoleculeRootConfiguration d M.1.data)
    (k : ℕ) : MoleculeNonrootConfiguration d M.1.data → ℝ :=
  fun nonroot ↦
    definition538Equation517PhysicalActualErrorPaperRootFactorialTailTerm
      sources M support k
      (assembleMoleculeConfiguration
        (remark513PhysicalNormalizedLineLabeling M.1 support.1)
        (root, nonroot))

/-- Restrict the zero-extended majorant term to the same normalized chart. -/
def
    definition538Equation517PhysicalActualErrorPaperRootZeroExtendedMajorantFactorialTailNonrootTerm
    {d s : ℕ} {parameters : Definition48Parameters}
    {data : Definition48GrandCanonicalDynamics d parameters}
    {i : Fin parameters.L}
    {family :
      Definition512CurrentLayerGrandCanonicalPartialRealization data i}
    (sources : Definition536Equation517PhysicalAmbientSourceFamily
      (s := s) data i family)
    (unsignedBlocks :
      Definition536Equation517PhysicalActualErrorUnsignedBlockFamily
        (s := s) data i)
    (majorants :
      Definition536Equation517PhysicalActualErrorPaperRootMajorantBoundaryFamily
        sources unsignedBlocks)
    (M : Definition57ExactFError
      (parameters.definition57ParametersAt i) (i.1 + 1) s)
    (support : Definition538Equation517ActualErrorPhysicalSupport M)
    (root : MoleculeRootConfiguration d M.1.data)
    (k : ℕ) : MoleculeNonrootConfiguration d M.1.data → ℝ :=
  fun nonroot ↦
    definition538Equation517PhysicalActualErrorPaperRootZeroExtendedMajorantFactorialTailTerm
      sources unsignedBlocks majorants M support k
      (assembleMoleculeConfiguration
        (remark513PhysicalNormalizedLineLabeling M.1 support.1)
        (root, nonroot))

/-! ## Minimal normalized-tail analytic boundary -/

/-- The exact analytic data needed to derive the actual normalized-tail `L1`
boundary from the zero-extended paper-root majorant.  No realized-support or
full-flow family is a field. -/
structure
    Definition538Equation517PhysicalActualErrorPaperRootZeroExtendedNormalizedTailBoundary
    {d s : ℕ} {parameters : Definition48Parameters}
    {data : Definition48GrandCanonicalDynamics d parameters}
    {i : Fin parameters.L}
    {family :
      Definition512CurrentLayerGrandCanonicalPartialRealization data i}
    (sources : Definition536Equation517PhysicalAmbientSourceFamily
      (s := s) data i family)
    (unsignedBlocks :
      Definition536Equation517PhysicalActualErrorUnsignedBlockFamily
        (s := s) data i)
    (majorants :
      Definition536Equation517PhysicalActualErrorPaperRootMajorantBoundaryFamily
        sources unsignedBlocks) : Prop where
  /-- Genuine integration over the discarded `k`-particle tail. -/
  tail_integrable : ∀
      (M : Definition57ExactFError
        (parameters.definition57ParametersAt i) (i.1 + 1) s)
      (support : Definition538Equation517ActualErrorPhysicalSupport M)
      (k : ℕ),
    Definition538Equation517PhysicalActualErrorPaperRootZeroExtendedTailIntegralBoundary
      sources unsignedBlocks majorants M support k
  /-- Measurability of the actual normalized non-root terms. -/
  actual_nonroot_aestronglyMeasurable : ∀
      (M : Definition57ExactFError
        (parameters.definition57ParametersAt i) (i.1 + 1) s)
      (support : Definition538Equation517ActualErrorPhysicalSupport M)
      (root : MoleculeRootConfiguration d M.1.data)
      (k : ℕ),
    AEStronglyMeasurable
      (definition538Equation517PhysicalActualErrorPaperRootFactorialTailNonrootTerm
        sources M support root k) volume
  /-- Product-norm summability and term integrability for the normalized
  zero-extended majorant family. -/
  majorant_nonroot_l1 : ∀
      (M : Definition57ExactFError
        (parameters.definition57ParametersAt i) (i.1 + 1) s)
      (support : Definition538Equation517ActualErrorPhysicalSupport M)
      (root : MoleculeRootConfiguration d M.1.data),
    Definition538IntegralTsumBoundary volume
      (definition538Equation517PhysicalActualErrorPaperRootZeroExtendedMajorantFactorialTailNonrootTerm
        sources unsignedBlocks majorants M support root)

namespace
    Definition538Equation517PhysicalActualErrorPaperRootZeroExtendedNormalizedTailBoundary

variable {d s : ℕ} {parameters : Definition48Parameters}
  {data : Definition48GrandCanonicalDynamics d parameters}
  {i : Fin parameters.L}
  {family :
    Definition512CurrentLayerGrandCanonicalPartialRealization data i}
  {sources : Definition536Equation517PhysicalAmbientSourceFamily
    (s := s) data i family}
  {unsignedBlocks :
    Definition536Equation517PhysicalActualErrorUnsignedBlockFamily
      (s := s) data i}
  {majorants :
    Definition536Equation517PhysicalActualErrorPaperRootMajorantBoundaryFamily
      sources unsignedBlocks}

/-- Pointwise normalized-tail domination. -/
theorem actual_nonroot_norm_le_majorant
    (boundary :
      Definition538Equation517PhysicalActualErrorPaperRootZeroExtendedNormalizedTailBoundary
        sources unsignedBlocks majorants)
    (M : Definition57ExactFError
      (parameters.definition57ParametersAt i) (i.1 + 1) s)
    (support : Definition538Equation517ActualErrorPhysicalSupport M)
    (root : MoleculeRootConfiguration d M.1.data)
    (k : ℕ)
    (nonroot : MoleculeNonrootConfiguration d M.1.data) :
    ‖definition538Equation517PhysicalActualErrorPaperRootFactorialTailNonrootTerm
        sources M support root k nonroot‖ ≤
      definition538Equation517PhysicalActualErrorPaperRootZeroExtendedMajorantFactorialTailNonrootTerm
        sources unsignedBlocks majorants M support root k nonroot := by
  exact
    definition538Equation517PhysicalActualErrorPaperRootFactorialTailTerm_norm_le_zeroExtendedMajorant
      sources unsignedBlocks majorants M support k
        (boundary.tail_integrable M support k)
        (assembleMoleculeConfiguration
          (remark513PhysicalNormalizedLineLabeling M.1 support.1)
          (root, nonroot))

/-- The zero-extended normalized majorant is nonnegative wherever the genuine
tail integrals are supplied. -/
private theorem majorant_nonroot_nonnegative
    (boundary :
      Definition538Equation517PhysicalActualErrorPaperRootZeroExtendedNormalizedTailBoundary
        sources unsignedBlocks majorants)
    (M : Definition57ExactFError
      (parameters.definition57ParametersAt i) (i.1 + 1) s)
    (support : Definition538Equation517ActualErrorPhysicalSupport M)
    (root : MoleculeRootConfiguration d M.1.data)
    (k : ℕ)
    (nonroot : MoleculeNonrootConfiguration d M.1.data) :
    0 ≤
      definition538Equation517PhysicalActualErrorPaperRootZeroExtendedMajorantFactorialTailNonrootTerm
        sources unsignedBlocks majorants M support root k nonroot :=
  (norm_nonneg _).trans
    (boundary.actual_nonroot_norm_le_majorant M support root k nonroot)

/-- Every actual normalized non-root term is integrable by domination. -/
private theorem actual_nonroot_integrable
    (boundary :
      Definition538Equation517PhysicalActualErrorPaperRootZeroExtendedNormalizedTailBoundary
        sources unsignedBlocks majorants)
    (M : Definition57ExactFError
      (parameters.definition57ParametersAt i) (i.1 + 1) s)
    (support : Definition538Equation517ActualErrorPhysicalSupport M)
    (root : MoleculeRootConfiguration d M.1.data)
    (k : ℕ) :
    Integrable
      (definition538Equation517PhysicalActualErrorPaperRootFactorialTailNonrootTerm
        sources M support root k) volume := by
  apply (boundary.majorant_nonroot_l1 M support root).term_integrable k |>.mono
    (boundary.actual_nonroot_aestronglyMeasurable M support root k)
  filter_upwards [] with nonroot
  have bound :=
    boundary.actual_nonroot_norm_le_majorant M support root k nonroot
  rw [← Real.norm_of_nonneg
    (boundary.majorant_nonroot_nonnegative M support root k nonroot)] at bound
  exact bound

/-- The integrated actual norm is bounded by the integrated zero-extended
majorant norm at every tail count. -/
private theorem integral_actual_nonroot_norm_le_majorant_norm
    (boundary :
      Definition538Equation517PhysicalActualErrorPaperRootZeroExtendedNormalizedTailBoundary
        sources unsignedBlocks majorants)
    (M : Definition57ExactFError
      (parameters.definition57ParametersAt i) (i.1 + 1) s)
    (support : Definition538Equation517ActualErrorPhysicalSupport M)
    (root : MoleculeRootConfiguration d M.1.data)
    (k : ℕ) :
    (∫ nonroot,
      ‖definition538Equation517PhysicalActualErrorPaperRootFactorialTailNonrootTerm
        sources M support root k nonroot‖ ∂volume) ≤
      ∫ nonroot,
        ‖definition538Equation517PhysicalActualErrorPaperRootZeroExtendedMajorantFactorialTailNonrootTerm
          sources unsignedBlocks majorants M support root k nonroot‖
        ∂volume := by
  apply integral_mono
    (boundary.actual_nonroot_integrable M support root k).norm
    ((boundary.majorant_nonroot_l1 M support root).term_integrable k).norm
  intro nonroot
  have bound :=
    boundary.actual_nonroot_norm_le_majorant M support root k nonroot
  change
    ‖definition538Equation517PhysicalActualErrorPaperRootFactorialTailNonrootTerm
        sources M support root k nonroot‖ ≤
      ‖definition538Equation517PhysicalActualErrorPaperRootZeroExtendedMajorantFactorialTailNonrootTerm
        sources unsignedBlocks majorants M support root k nonroot‖
  calc
    ‖definition538Equation517PhysicalActualErrorPaperRootFactorialTailNonrootTerm
        sources M support root k nonroot‖ ≤
      definition538Equation517PhysicalActualErrorPaperRootZeroExtendedMajorantFactorialTailNonrootTerm
        sources unsignedBlocks majorants M support root k nonroot := bound
    _ =
      ‖definition538Equation517PhysicalActualErrorPaperRootZeroExtendedMajorantFactorialTailNonrootTerm
        sources unsignedBlocks majorants M support root k nonroot‖ :=
      (Real.norm_of_nonneg
        (boundary.majorant_nonroot_nonnegative M support root k nonroot)).symm

/-- Product-norm summability of the actual normalized-tail family is derived,
not stored. -/
theorem actual_nonroot_integral_norm_summable
    (boundary :
      Definition538Equation517PhysicalActualErrorPaperRootZeroExtendedNormalizedTailBoundary
        sources unsignedBlocks majorants)
    (M : Definition57ExactFError
      (parameters.definition57ParametersAt i) (i.1 + 1) s)
    (support : Definition538Equation517ActualErrorPhysicalSupport M)
    (root : MoleculeRootConfiguration d M.1.data) :
    Summable fun k : ℕ ↦
      ∫ nonroot,
        ‖definition538Equation517PhysicalActualErrorPaperRootFactorialTailNonrootTerm
          sources M support root k nonroot‖ ∂volume := by
  exact
    (boundary.majorant_nonroot_l1 M support root).integral_norm_summable.of_norm_bounded
      fun k ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
        exact boundary.integral_actual_nonroot_norm_le_majorant_norm
          M support root k

/-- The complete actual normalized-tail `L1` boundary. -/
theorem toActualNonrootIntegralTsumBoundary
    (boundary :
      Definition538Equation517PhysicalActualErrorPaperRootZeroExtendedNormalizedTailBoundary
        sources unsignedBlocks majorants)
    (M : Definition57ExactFError
      (parameters.definition57ParametersAt i) (i.1 + 1) s)
    (support : Definition538Equation517ActualErrorPhysicalSupport M)
    (root : MoleculeRootConfiguration d M.1.data) :
    Definition538IntegralTsumBoundary volume
      (definition538Equation517PhysicalActualErrorPaperRootFactorialTailNonrootTerm
        sources M support root) where
  term_integrable := boundary.actual_nonroot_integrable M support root
  integral_norm_summable :=
    boundary.actual_nonroot_integral_norm_summable M support root

/-- The resulting normalized actual series is integrable and may be
interchanged with the non-root integral. -/
theorem integral_tsum_actual_nonroot_eq_tsum_integral
    (boundary :
      Definition538Equation517PhysicalActualErrorPaperRootZeroExtendedNormalizedTailBoundary
        sources unsignedBlocks majorants)
    (M : Definition57ExactFError
      (parameters.definition57ParametersAt i) (i.1 + 1) s)
    (support : Definition538Equation517ActualErrorPhysicalSupport M)
    (root : MoleculeRootConfiguration d M.1.data) :
    (∫ nonroot,
      ∑' k : ℕ,
        definition538Equation517PhysicalActualErrorPaperRootFactorialTailNonrootTerm
          sources M support root k nonroot ∂volume) =
      ∑' k : ℕ,
        ∫ nonroot,
          definition538Equation517PhysicalActualErrorPaperRootFactorialTailNonrootTerm
            sources M support root k nonroot ∂volume :=
  (boundary.toActualNonrootIntegralTsumBoundary M support root).integral_tsum_eq_tsum_integral

end
    Definition538Equation517PhysicalActualErrorPaperRootZeroExtendedNormalizedTailBoundary

end

end Boltzmann.HardSphere
