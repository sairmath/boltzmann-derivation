module

public import Boltzmann.Molecule.Definition73FullRegularRadonCharacterization
public import Boltzmann.Molecule.Definition75ChronologicalTimeSector

/-!
# Local compact-test characterization on the original strict source domain

Locked source: arXiv:2408.07818v3, COMPLETE Definition 7.3, Remark 7.4,
Proposition 7.5 proof and Remarks 7.6--7.7, printed pages 64--67.
The source domain is exactly the inverse image of the existing real D under
the original full-real carrier's time projection. Every strict layer band
and every strict immediate-parent inequality is retained. Openness follows
from the existing source-domain theorem, not from a modified domain.

The existing full regular associated measure is characterized LOCALLY by
the actual original-Lebesgue-volume residual / printed-flux approximants:
only continuous compact tests whose complete support is inside that open
domain are used. Their limits determine precisely the restriction of the
measure. A locally finite candidate may differ outside the domain, including
on its boundary. The supplied fixed nonnegative compact unit-integral profile
makes the characterization nonvacuous; the actual known limits are used.

The private argument localizes the compact-bump proof of regular-measure
uniqueness, retaining local finiteness. No candidate regularity, boundary
nullity, new L1 assumption, oracle, measure normalization or replacement
coordinate measure is introduced. Candidate regularity is derived from the
unchanged finite-dimensional topology.

There is no multiplication of the approximants by a discontinuous indicator,
no interchange of a cutoff exhaustion with their limit, and no physical
prescribed-dynamics identification in (7.10). The existing exact conditional
restriction and literal equation-(7.8) formulas are not redefined here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Classical MeasureTheory Set Filter TopologicalSpace
open scoped Topology CompactlySupported ENNReal

noncomputable section

private theorem compact_measure_le_of_integral_le_supported
    {X : Type*} [TopologicalSpace X] [T2Space X] [MeasurableSpace X]
    [BorelSpace X] [LocallyCompactSpace X]
    {mu nu : Measure X} [nu.OuterRegular]
    [IsFiniteMeasureOnCompacts mu] [IsFiniteMeasureOnCompacts nu]
    {U : Set X} (hU : IsOpen U)
    (hintegrals : ∀ f : C_c(X, ℝ), tsupport f ⊆ U →
      (∫ x, f x ∂mu) ≤ ∫ x, f x ∂nu)
    {K : Set X} (hK : IsCompact K) (hKU : K ⊆ U) :
    mu K ≤ nu K := by
  refine ENNReal.le_of_forall_pos_le_add fun eta heta hnu => ?_
  have hnuK : nu K ≠ ⊤ := hnu.ne
  have hmuK : mu K ≠ ⊤ := hK.measure_lt_top.ne
  obtain ⟨V, hKV, hV, hVmeasure⟩ :
      ∃ V ⊇ K, IsOpen V ∧ nu V ≤ nu K + eta :=
    exists_isOpen_le_add K nu (ne_of_gt (ENNReal.coe_lt_coe.mpr heta))
  suffices mu.real K ≤ nu.real K + eta by
    rwa [← ENNReal.toReal_le_toReal, ENNReal.toReal_add, ENNReal.coe_toReal]
    all_goals finiteness
  have hVfinite : nu V < ⊤ := hVmeasure.trans_lt (by finiteness)
  obtain ⟨f, hfK, hfSupport, hfRange⟩ :
      ∃ f : C_c(X, ℝ), EqOn (⇑f) 1 K ∧ tsupport f ⊆ V ∩ U ∧
        ∀ x, f x ∈ Icc 0 1 := by
    obtain ⟨f, hfK, hfCompact, hfSupport, hfRange⟩ :=
      exists_continuousMap_one_of_isCompact_subset_isOpen
        hK (hV.inter hU) (subset_inter hKV hKU)
    exact ⟨⟨f, hasCompactSupport_def.mpr hfCompact⟩, hfK, hfSupport, hfRange⟩
  have hfV (x : X) : f x ≤ V.indicator 1 x := by
    by_cases hx : x ∈ tsupport f
    · simp [(hfSupport hx).1, (hfRange x).2]
    · simp [image_eq_zero_of_notMem_tsupport hx, Set.indicator_nonneg]
  have hfKIndicator (x : X) : K.indicator 1 x ≤ f x := by
    by_cases hx : x ∈ K
    · simp [hx, hfK hx]
    · simp [hx, (hfRange x).1]
  calc
    mu.real K = ∫ x, K.indicator 1 x ∂mu :=
      (integral_indicator_one hK.measurableSet).symm
    _ ≤ ∫ x, f x ∂mu := by
      refine integral_mono ?_ f.integrable hfKIndicator
      exact (continuousOn_const.integrableOn_compact hK).integrable_indicator
        hK.measurableSet
    _ ≤ ∫ x, f x ∂nu := hintegrals f (hfSupport.trans inter_subset_right)
    _ ≤ ∫ x, V.indicator 1 x ∂nu := by
      refine integral_mono f.integrable ?_ hfV
      exact IntegrableOn.integrable_indicator integrableOn_const hV.measurableSet
    _ ≤ (nu K).toReal + ↑eta := by
      rwa [integral_indicator_one hV.measurableSet, measureReal_def,
        ← ENNReal.coe_toReal, ← ENNReal.toReal_add, ENNReal.toReal_le_toReal]
      all_goals finiteness

private theorem restrict_eq_of_integral_eq_supported
    {X : Type*} [TopologicalSpace X] [T2Space X] [MeasurableSpace X]
    [BorelSpace X] [LocallyCompactSpace X]
    [PseudoMetrizableSpace X] [SigmaCompactSpace X]
    {mu nu : Measure X} [mu.Regular] [nu.Regular]
    {U : Set X} (hU : IsOpen U)
    (hintegrals : ∀ f : C_c(X, ℝ), tsupport f ⊆ U →
      (∫ x, f x ∂mu) = ∫ x, f x ∂nu) :
    mu.restrict U = nu.restrict U := by
  letI : IsLocallyFiniteMeasure mu := inferInstance
  letI : IsLocallyFiniteMeasure nu := inferInstance
  letI : (mu.restrict U).Regular :=
    Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure _
  letI : (nu.restrict U).Regular :=
    Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure _
  apply Measure.OuterRegular.ext_isOpen
  intro V hV
  simp only [Measure.restrict_apply hV.measurableSet]
  rw [(hV.inter hU).measure_eq_iSup_isCompact mu,
    (hV.inter hU).measure_eq_iSup_isCompact nu]
  refine iSup_congr fun K => iSup_congr fun hKsubset => iSup_congr fun hK => ?_
  apply le_antisymm
  · exact compact_measure_le_of_integral_le_supported hU
      (fun f hf => (hintegrals f hf).le) hK (hKsubset.trans inter_subset_right)
  · exact compact_measure_le_of_integral_le_supported hU
      (fun f hf => (hintegrals f hf).ge) hK (hKsubset.trans inter_subset_right)

variable {M : RawIncidence} {d : ℕ}

/-- Equality with the existing regular measure ON the whole strict source
domain is equivalent to the actual original-volume compact-test limits
supported inside that domain. No conclusion about boundary mass or an
indicator-weighted approximating limit is asserted. -/
theorem definition73FullRegularAssociatedMeasure_restrict_realAssociated_eq_iff_compactResidualLimits
    (schedule : M.Definition73AtomLinearization) (hfull : M.IsFull)
    (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (layers : LayerData M) (tau : PositiveLayerWidth)
    (hd : 0 < d) {epsilon : ℝ} (hepsilon : 0 < epsilon)
    (profile : (M.Atom → Definition73LocalPhaseTimeOutput d) → ℝ)
    (hprofile : ∀ residual, 0 ≤ profile residual)
    (hprofileCompact : HasCompactSupport profile)
    (hprofileOne : ∫ residual, profile residual ∂(Measure.pi fun _ : M.Atom =>
      (volume : Measure (Definition73LocalPhaseTimeOutput d))) = 1)
    (candidate : Measure (Definition73RealAssociatedVariables d M))
    [IsLocallyFiniteMeasure candidate] :
    candidate.restrict
        ((Prod.snd : Definition73RealAssociatedVariables d M →
          Definition73RealAtomTimes M) ⁻¹' definition73RealAssociatedTimeDomain layers tau) =
      (schedule.definition73FullRegularAssociatedMeasure
        hfull hpath presentations epsilon).restrict
          (Prod.snd ⁻¹' definition73RealAssociatedTimeDomain layers tau) ↔
    ∀ (Q : Definition73RealAssociatedVariables d M → ℝ),
      Continuous Q → HasCompactSupport Q →
      tsupport Q ⊆ Prod.snd ⁻¹' definition73RealAssociatedTimeDomain layers tau →
      Tendsto (fun scale : ℝ =>
        ∫ input : Definition73RealAssociatedVariables d M,
          let history := definition73AtomOutputHistoryMeasurableEquiv hpath presentations
            (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv hfull input)
          (scale ^ Module.finrank ℝ (M.Atom → Definition73LocalPhaseTimeOutput d) *
            profile (scale • definition73FixedBottomLiteralPrintedResidual
              hpath presentations epsilon history.1 history.2)) *
            (definition73FixedBottomPrintedFluxProduct
              hpath presentations epsilon history.1 history.2).toReal * Q input
          ∂definition73RealAssociatedLebesgueVolume d M)
        atTop (𝓝 (∫ input, Q input ∂candidate)) := by
  classical
  let mu := schedule.definition73FullRegularAssociatedMeasure
    (d := d) hfull hpath presentations epsilon
  let U : Set (Definition73RealAssociatedVariables d M) :=
    Prod.snd ⁻¹' definition73RealAssociatedTimeDomain layers tau
  letI : BorelSpace (Definition73RealAssociatedVariables d M) := by
    change BorelSpace ((Definition73StarEdge M → PhasePoint d) × (M.Atom → ℝ))
    infer_instance
  letI : LocallyCompactSpace (Definition73RealAssociatedVariables d M) := by
    change LocallyCompactSpace
      ((Definition73StarEdge M → PhasePoint d) × (M.Atom → ℝ))
    infer_instance
  letI : PseudoMetrizableSpace (Definition73RealAssociatedVariables d M) := by
    change PseudoMetrizableSpace
      ((Definition73StarEdge M → PhasePoint d) × (M.Atom → ℝ))
    infer_instance
  letI : SigmaCompactSpace (Definition73RealAssociatedVariables d M) := by
    change SigmaCompactSpace
      ((Definition73StarEdge M → PhasePoint d) × (M.Atom → ℝ))
    infer_instance
  letI : candidate.Regular :=
    Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure candidate
  letI : mu.Regular := regular_definition73FullRegularAssociatedMeasure
    (d := d) schedule hfull hpath presentations epsilon
  have hU : IsOpen U :=
    (isOpen_definition73RealAssociatedTimeDomain layers tau).preimage continuous_snd
  change candidate.restrict U = mu.restrict U ↔ _
  constructor
  · intro same Q hQ hcompact hsupport
    have outside : ∀ input, input ∉ U → Q input = 0 := by
      intro input hnot
      exact image_eq_zero_of_notMem_tsupport (fun hmem => hnot (hsupport hmem))
    have sameIntegral : (∫ input, Q input ∂mu) = ∫ input, Q input ∂candidate := by
      calc
        _ = ∫ input in U, Q input ∂mu :=
          (setIntegral_eq_integral_of_forall_compl_eq_zero outside).symm
        _ = ∫ input in U, Q input ∂candidate :=
          congrArg (fun measure : Measure (Definition73RealAssociatedVariables d M) =>
            ∫ input, Q input ∂measure) same.symm
        _ = _ := setIntegral_eq_integral_of_forall_compl_eq_zero outside
    rw [← sameIntegral]
    exact tendsto_integral_definition73FullRealLiteralResidual_printedFlux_compact
      schedule hfull hpath presentations hd hepsilon Q hQ hcompact
      profile hprofile hprofileCompact hprofileOne
  · intro hlimits
    apply restrict_eq_of_integral_eq_supported hU
    intro Q hsupport
    exact tendsto_nhds_unique
      (hlimits Q Q.continuous Q.hasCompactSupport hsupport)
      (tendsto_integral_definition73FullRealLiteralResidual_printedFlux_compact
        schedule hfull hpath presentations hd hepsilon Q Q.continuous Q.hasCompactSupport
        profile hprofile hprofileCompact hprofileOne)

end

end Boltzmann.Molecule
