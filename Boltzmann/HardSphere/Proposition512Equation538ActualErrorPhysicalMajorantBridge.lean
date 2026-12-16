module

public import Boltzmann.HardSphere.Proposition512Equation538ActualErrorPostL1BoundaryConstructor
public import Boltzmann.HardSphere.Proposition512Equation538ComplementFlowL1
public import Boltzmann.HardSphere.Proposition512Equation538UnsignedOperatorIntegral
public import Boltzmann.HardSphere.Proposition512SubsetConfigurationMeasure

/-!
# The physical fixed-tail majorant bridge in equation (5.38)

For a normalized no-link exact-error molecule with `p` particle lines, its
literal labels are `[1,p]`.  Hence the equation-(5.17) complementary subset
inside the shifted ambient carrier `[p+k]` is exactly the last `k` labels.
This file constructs the resulting retained and tail coordinate charts and
proves that they preserve the exact finite-product phase volume.

The only cross-carrier operator premise identifies the local full-carrier
unsigned block with the retained-coordinate lift of the equation-(5.32)
unsigned realization, pointwise at a fixed tail.  The associated prescribed
flow is additionally required to be injective on the indicator-one support;
this is the paper-facing dynamical condition which makes integration through
the unsigned operator a one-active-preimage calculation.

Under those two physical conditions, positivity of the preceding signed
density removes the absolute value, Proposition 4.5(4) removes the
complementary flow at each retained configuration, and the exact coordinate
charts identify the remaining integral with the equation-(5.35) tail
integral.  The resulting equality has exactly one reciprocal `k!` on both
sides.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open Boltzmann.Molecule
open MeasureTheory

noncomputable section

set_option maxHeartbeats 1000000
set_option maxRecDepth 10000

/-! ## Exact normalized retained and tail labels -/

/-- The complementary retained labels of a normalized molecule are exactly
the first `p` zero-based coordinates. -/
def definition538Equation517NormalizedRetainedLabelEquiv
    {parameters : Definition57Parameters} {ell s k : ℕ}
    (M : Definition57ExactFError parameters ell s)
    (normalized : Remark513NormalizedLabelSet M.1) :
    Definition51ComplementLabel
        (definition510Equation517ComplementParticleSubset
          (M.1.data.incidence.lineCount + k) M.1) ≃
      Fin M.1.data.incidence.lineCount where
  toFun label := by
    have inLabelSet : label.1.1 ∈ M.1.labels.labelSet := by
      by_contra notMem
      exact label.2
        ((mem_definition510Equation517ComplementParticleSubset_iff
          M.1 label.1).mpr notMem)
    rw [normalized] at inLabelSet
    have bounds := Finset.mem_Icc.mp inLabelSet
    rw [M.1.data.incidence.particleLineNumber_eq_lineCount] at bounds
    exact ⟨label.1.1 - 1, by omega⟩
  invFun index := by
    let label : Definition46ParticleLabel
        (M.1.data.incidence.lineCount + k) :=
      ⟨index.1 + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
    refine ⟨label, ?_⟩
    intro complementMem
    have notLabelSet :=
      (mem_definition510Equation517ComplementParticleSubset_iff
        M.1 label).mp complementMem
    apply notLabelSet
    rw [normalized,
      M.1.data.incidence.particleLineNumber_eq_lineCount]
    change index.1 + 1 ∈ Finset.Icc 1 M.1.data.incidence.lineCount
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  left_inv label := by
    apply Subtype.ext
    apply Subtype.ext
    have inLabelSet : label.1.1 ∈ M.1.labels.labelSet := by
      by_contra notMem
      exact label.2
        ((mem_definition510Equation517ComplementParticleSubset_iff
          M.1 label.1).mpr notMem)
    rw [normalized] at inLabelSet
    have bounds := Finset.mem_Icc.mp inLabelSet
    simp only
    omega
  right_inv index := by
    apply Fin.ext
    simp only
    omega

/-- The selected complementary-flow labels of a normalized molecule are
exactly the final `k` zero-based coordinates. -/
def definition538Equation517NormalizedTailLabelEquiv
    {parameters : Definition57Parameters} {ell s k : ℕ}
    (M : Definition57ExactFError parameters ell s)
    (normalized : Remark513NormalizedLabelSet M.1) :
    Definition51SubsetLabel
        (definition510Equation517ComplementParticleSubset
          (M.1.data.incidence.lineCount + k) M.1) ≃
      Fin k where
  toFun label := by
    have notLabelSet :=
      (mem_definition510Equation517ComplementParticleSubset_iff
        M.1 label.1).mp label.2
    have ambientBounds := Finset.mem_Icc.mp label.1.2
    have afterRetained : M.1.data.incidence.lineCount < label.1.1 := by
      by_contra notAfter
      apply notLabelSet
      rw [normalized,
        M.1.data.incidence.particleLineNumber_eq_lineCount]
      exact Finset.mem_Icc.mpr ⟨ambientBounds.1, by omega⟩
    exact ⟨label.1.1 - (M.1.data.incidence.lineCount + 1), by omega⟩
  invFun index := by
    let label : Definition46ParticleLabel
        (M.1.data.incidence.lineCount + k) :=
      ⟨M.1.data.incidence.lineCount + 1 + index.1,
        Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
    refine ⟨label, ?_⟩
    apply
      (mem_definition510Equation517ComplementParticleSubset_iff
        M.1 label).mpr
    rw [normalized,
      M.1.data.incidence.particleLineNumber_eq_lineCount]
    intro intervalMem
    change M.1.data.incidence.lineCount + 1 + index.1 ∈
      Finset.Icc 1 M.1.data.incidence.lineCount at intervalMem
    have bounds := Finset.mem_Icc.mp intervalMem
    omega
  left_inv label := by
    apply Subtype.ext
    apply Subtype.ext
    have notLabelSet :=
      (mem_definition510Equation517ComplementParticleSubset_iff
        M.1 label.1).mp label.2
    have ambientBounds := Finset.mem_Icc.mp label.1.2
    have afterRetained : M.1.data.incidence.lineCount < label.1.1 := by
      by_contra notAfter
      apply notLabelSet
      rw [normalized,
        M.1.data.incidence.particleLineNumber_eq_lineCount]
      exact Finset.mem_Icc.mpr ⟨ambientBounds.1, by omega⟩
    simp only
    omega
  right_inv index := by
    apply Fin.ext
    simp only
    omega

@[simp]
theorem definition538Equation517NormalizedRetainedLabelEquiv_symm_value
    {parameters : Definition57Parameters} {ell s k : ℕ}
    (M : Definition57ExactFError parameters ell s)
    (normalized : Remark513NormalizedLabelSet M.1)
    (index : Fin M.1.data.incidence.lineCount) :
    ((definition538Equation517NormalizedRetainedLabelEquiv
      (k := k) M normalized).symm index).1.1 = index.1 + 1 :=
  rfl

@[simp]
theorem definition538Equation517NormalizedTailLabelEquiv_symm_value
    {parameters : Definition57Parameters} {ell s k : ℕ}
    (M : Definition57ExactFError parameters ell s)
    (normalized : Remark513NormalizedLabelSet M.1)
    (index : Fin k) :
    ((definition538Equation517NormalizedTailLabelEquiv
      M normalized).symm index).1.1 =
      M.1.data.incidence.lineCount + 1 + index.1 :=
  rfl

/-! ## Exact normalized configuration charts -/

/-- Reindex the retained physical labels by `Fin p`. -/
def definition538Equation517NormalizedRetainedConfigurationMeasurableEquiv
    (d : ℕ) {parameters : Definition57Parameters} {ell s k : ℕ}
    (M : Definition57ExactFError parameters ell s)
    (normalized : Remark513NormalizedLabelSet M.1) :
    Definition51ComplementConfiguration d
        (definition510Equation517ComplementParticleSubset
          (M.1.data.incidence.lineCount + k) M.1) ≃ᵐ
      Boltzmann.Configuration d M.1.data.incidence.lineCount :=
  MeasurableEquiv.piCongrLeft
    (fun _ : Fin M.1.data.incidence.lineCount ↦ Boltzmann.PhasePoint d)
    (definition538Equation517NormalizedRetainedLabelEquiv M normalized)

/-- Reindex the selected complementary-flow labels by the standard `Fin k`
tail carrier. -/
def definition538Equation517NormalizedTailConfigurationMeasurableEquiv
    (d : ℕ) {parameters : Definition57Parameters} {ell s k : ℕ}
    (M : Definition57ExactFError parameters ell s)
    (normalized : Remark513NormalizedLabelSet M.1) :
    Definition51PartialConfiguration d
        (definition510Equation517ComplementParticleSubset
          (M.1.data.incidence.lineCount + k) M.1) ≃ᵐ
      Boltzmann.Configuration d k :=
  MeasurableEquiv.piCongrLeft
    (fun _ : Fin k ↦ Boltzmann.PhasePoint d)
    (definition538Equation517NormalizedTailLabelEquiv M normalized)

@[simp]
theorem
    definition538Equation517NormalizedRetainedConfigurationMeasurableEquiv_apply
    {d : ℕ} {parameters : Definition57Parameters} {ell s k : ℕ}
    (M : Definition57ExactFError parameters ell s)
    (normalized : Remark513NormalizedLabelSet M.1)
    (configuration : Definition51ComplementConfiguration d
      (definition510Equation517ComplementParticleSubset
        (M.1.data.incidence.lineCount + k) M.1))
    (index : Fin M.1.data.incidence.lineCount) :
    definition538Equation517NormalizedRetainedConfigurationMeasurableEquiv
        d M normalized configuration index =
      configuration
        ((definition538Equation517NormalizedRetainedLabelEquiv
          (k := k) M normalized).symm index) := by
  simp [definition538Equation517NormalizedRetainedConfigurationMeasurableEquiv,
    MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply]

@[simp]
theorem
    definition538Equation517NormalizedTailConfigurationMeasurableEquiv_apply
    {d : ℕ} {parameters : Definition57Parameters} {ell s k : ℕ}
    (M : Definition57ExactFError parameters ell s)
    (normalized : Remark513NormalizedLabelSet M.1)
    (configuration : Definition51PartialConfiguration d
      (definition510Equation517ComplementParticleSubset
        (M.1.data.incidence.lineCount + k) M.1))
    (index : Fin k) :
    definition538Equation517NormalizedTailConfigurationMeasurableEquiv
        d M normalized configuration index =
      configuration
        ((definition538Equation517NormalizedTailLabelEquiv
          M normalized).symm index) := by
  simp [definition538Equation517NormalizedTailConfigurationMeasurableEquiv,
    MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply]

/-- The retained normalized coordinate chart preserves phase volume. -/
theorem
    measurePreserving_definition538Equation517NormalizedRetainedConfigurationMeasurableEquiv
    (d : ℕ) {parameters : Definition57Parameters} {ell s k : ℕ}
    (M : Definition57ExactFError parameters ell s)
    (normalized : Remark513NormalizedLabelSet M.1) :
    MeasurePreserving
      (definition538Equation517NormalizedRetainedConfigurationMeasurableEquiv
        d (k := k) M normalized) :=
  MeasureTheory.volume_measurePreserving_piCongrLeft
    (fun _ : Fin M.1.data.incidence.lineCount ↦
      Boltzmann.PhasePoint d)
    (definition538Equation517NormalizedRetainedLabelEquiv M normalized)

/-- The normalized tail coordinate chart preserves phase volume. -/
theorem
    measurePreserving_definition538Equation517NormalizedTailConfigurationMeasurableEquiv
    (d : ℕ) {parameters : Definition57Parameters} {ell s k : ℕ}
    (M : Definition57ExactFError parameters ell s)
    (normalized : Remark513NormalizedLabelSet M.1) :
    MeasurePreserving
      (definition538Equation517NormalizedTailConfigurationMeasurableEquiv
        d (k := k) M normalized) :=
  MeasureTheory.volume_measurePreserving_piCongrLeft
    (fun _ : Fin k ↦ Boltzmann.PhasePoint d)
    (definition538Equation517NormalizedTailLabelEquiv M normalized)

/-- Merging the literal selected and retained physical coordinates and then
passing to zero-based full coordinates is exactly retained-tail append. -/
theorem definition538Equation517NormalizedMerge_eq_appendConfiguration
    {d : ℕ} {parameters : Definition57Parameters} {ell s k : ℕ}
    (M : Definition57ExactFError parameters ell s)
    (normalized : Remark513NormalizedLabelSet M.1)
    (selected : Definition51PartialConfiguration d
      (definition510Equation517ComplementParticleSubset
        (M.1.data.incidence.lineCount + k) M.1))
    (retained : Definition51ComplementConfiguration d
      (definition510Equation517ComplementParticleSubset
        (M.1.data.incidence.lineCount + k) M.1)) :
    definition51FullConfigurationEquiv d
        (M.1.data.incidence.lineCount + k)
        (definition51MergeConfiguration
          (definition510Equation517ComplementParticleSubset
            (M.1.data.incidence.lineCount + k) M.1)
          selected retained) =
      Boltzmann.Statistical.appendConfiguration
        (definition538Equation517NormalizedRetainedConfigurationMeasurableEquiv
          d M normalized retained)
        (definition538Equation517NormalizedTailConfigurationMeasurableEquiv
          d M normalized selected) := by
  funext index
  refine Fin.addCases (m := M.1.data.incidence.lineCount) (n := k)
      (fun retainedIndex ↦ ?_)
      (fun tailIndex ↦ ?_) index
  · let fullLabel :=
      (definition46ParticleLabelEquivFin
        (M.1.data.incidence.lineCount + k)).symm
        (Fin.castAdd k retainedIndex)
    let retainedLabel :=
      (definition538Equation517NormalizedRetainedLabelEquiv
        (k := k) M normalized).symm retainedIndex
    have labels_eq : fullLabel = retainedLabel.1 := by
      apply Subtype.ext
      rfl
    have not_selected : fullLabel ∉
        definition510Equation517ComplementParticleSubset
          (M.1.data.incidence.lineCount + k) M.1 := by
      rw [labels_eq]
      exact retainedLabel.2
    rw [definition51FullConfigurationEquiv_apply,
      Boltzmann.Statistical.appendConfiguration_castAdd,
      definition51MergeConfiguration_apply_not_mem _ _ _ _ not_selected,
      definition538Equation517NormalizedRetainedConfigurationMeasurableEquiv_apply]
    apply congrArg retained
    apply Subtype.ext
    exact labels_eq
  · let fullLabel :=
      (definition46ParticleLabelEquivFin
        (M.1.data.incidence.lineCount + k)).symm
        (Fin.natAdd M.1.data.incidence.lineCount tailIndex)
    let tailLabel :=
      (definition538Equation517NormalizedTailLabelEquiv
        (k := k) M normalized).symm tailIndex
    have labels_eq : fullLabel = tailLabel.1 := by
      apply Subtype.ext
      calc
        fullLabel.1 =
            M.1.data.incidence.lineCount + tailIndex.1 + 1 := rfl
        _ = M.1.data.incidence.lineCount + 1 + tailIndex.1 := by omega
        _ = tailLabel.1.1 := by
          symm
          exact
            definition538Equation517NormalizedTailLabelEquiv_symm_value
              M normalized tailIndex
    have selected_mem : fullLabel ∈
        definition510Equation517ComplementParticleSubset
          (M.1.data.incidence.lineCount + k) M.1 := by
      rw [labels_eq]
      exact tailLabel.2
    rw [definition51FullConfigurationEquiv_apply,
      Boltzmann.Statistical.appendConfiguration_natAdd,
      definition51MergeConfiguration_apply_mem _ _ _ _ selected_mem,
      definition538Equation517NormalizedTailConfigurationMeasurableEquiv_apply]
    apply congrArg selected
    apply Subtype.ext
    exact labels_eq

/-! ## The physical operator interface -/

/-- The exact pointwise retained-coordinate lift relating the local
equation-(5.17) unsigned block to the equation-(5.32) unsigned realization.
The tail coordinate is fixed while the retained input coordinate varies. -/
def Definition538Equation517UnsignedBlockIsRetainedLift
    {d s : ℕ} {parameters : Definition48Parameters}
    {data : Definition48GrandCanonicalDynamics d parameters}
    {i : Fin parameters.L}
    {family :
      Definition512CurrentLayerGrandCanonicalPartialRealization data i}
    {M : Definition57ExactFError
      (parameters.definition57ParametersAt i) (i.1 + 1) s}
    {k : ℕ}
    (sector : Definition538Equation517ActualErrorSector
      data i family M k)
    (realization : Definition57AssociatedTransportRealization d (i.1 + 1)
      (definition57ExactFErrorToOneLayerMolecule
        (parameters.definition57ParametersAt i) (i.1 + 1) s M)
      parameters.epsilon parameters.positiveLayerWidth) : Prop :=
  ∀ (f : Definition57Function
      (Definition51FullConfiguration d
        (M.1.data.incidence.lineCount + k)))
    (retained tail),
    sector.unsignedBlock f
        (definition538Equation517ActualErrorAmbientConfiguration sector
          retained tail) =
      realization.unsignedOperator
        (fun retainedPrime ↦
          f (definition538Equation517ActualErrorAmbientConfiguration sector
            retainedPrime tail))
        retained

/-- The two physical conditions needed for the fixed-tail bridge.  Support
injectivity is a dynamical property of the equation-(5.32) prescribed flow;
the lift identity is the sole comparison between the equation-(5.17) and
equation-(5.32) operators. -/
structure Definition538Equation517ActualErrorPhysicalMajorantBridgeBoundary
    {d s : ℕ} {parameters : Definition48Parameters}
    (data : Definition48GrandCanonicalDynamics d parameters)
    (i : Fin parameters.L)
    (family :
      Definition512CurrentLayerGrandCanonicalPartialRealization data i)
    (sectors : Definition538Equation517PhysicalActualErrorSectorFamily
      (s := s) data i family)
    (realizations :
      Definition57ExactFErrorEquation532UpperRealizationFamily
        d (i.1 + 1) (parameters.definition57ParametersAt i) s
        parameters.epsilon parameters.positiveLayerWidth) : Prop where
  supportInjectiveAtTau : ∀
      (M : Definition57ExactFError
        (parameters.definition57ParametersAt i) (i.1 + 1) s)
      (_support : Definition538Equation517ActualErrorPhysicalSupport M),
    (realizations M).supportInjectiveAtTau
  unsignedBlock_isRetainedLift : ∀
      (M : Definition57ExactFError
        (parameters.definition57ParametersAt i) (i.1 + 1) s)
      (support : Definition538Equation517ActualErrorPhysicalSupport M)
      (k : ℕ),
    Definition538Equation517UnsignedBlockIsRetainedLift
      (sectors M support k) (realizations M)

/-! ## Removing the complementary flow on one normalized tail -/

/-- At every retained coordinate, the normalized `k`-tail integral of the
complementary flow applied to the absolute preceding density is exactly the
unflowed signed tail integral.  Positivity removes the absolute value, while
the selected-coordinate integral is transported through the exact `Fin k`
chart above. -/
theorem
    definition538Equation517ComplementFlow_normalizedTailIntegral_eq
    {d s : ℕ} {parameters : Definition48Parameters}
    (data : Definition48GrandCanonicalDynamics d parameters)
    (compatibility : Definition48GrandCanonicalPositiveSignedCompatibility
      data)
    (realBoundary : Definition48Equation535RealCorrelationBoundary data)
    (i : Fin parameters.L)
    (family :
      Definition512CurrentLayerGrandCanonicalPartialRealization data i)
    (M : Definition57ExactFError
      (parameters.definition57ParametersAt i) (i.1 + 1) s)
    (support : Definition538Equation517ActualErrorPhysicalSupport M)
    (k : ℕ)
    (sector : Definition538Equation517ActualErrorSector
      data i family M k)
    (retainedConfiguration : Boltzmann.Configuration d
      M.1.data.incidence.lineCount) :
    (∫ tail : Boltzmann.Configuration d k,
      definition510Equation517ComplementFlowLinearOperator
          (family.truncated (M.1.data.incidence.lineCount + k))
          M.1 parameters.tau sector.complementFlowSummable
          (fun full ↦
            |definition536PreviousSignedSectorDensity data i
              (M.1.data.incidence.lineCount + k) full|)
          (definition538Equation517ActualErrorAmbientConfiguration sector
            retainedConfiguration tail) ∂volume) =
      ∫ tail : Boltzmann.Configuration d k,
        definition536PreviousSignedSectorDensity data i
          (M.1.data.incidence.lineCount + k)
          (definition538Equation517ActualErrorAmbientConfiguration sector
            retainedConfiguration tail) ∂volume := by
  let N := M.1.data.incidence.lineCount + k
  let lambda := definition510Equation517ComplementParticleSubset N M.1
  let density : Definition51FullConfiguration d N → ℝ :=
    definition536PreviousSignedSectorDensity data i N
  let absoluteDensity : Definition51FullConfiguration d N → ℝ :=
    fun full ↦ |density full|
  let tailChart :=
    definition538Equation517NormalizedTailConfigurationMeasurableEquiv
      d (k := k) M support.1
  let retainedChart :=
    definition538Equation517NormalizedRetainedConfigurationMeasurableEquiv
      d (k := k) M support.1
  let physicalRetained := retainedChart.symm retainedConfiguration
  let flowed : Definition51FullConfiguration d N → ℝ :=
    definition55FlowOperator
      (definition510Equation517ComplementFlowMap
        (family.truncated N) M.1 parameters.tau)
      absoluteDensity (sector.complementFlowSummable absoluteDensity)

  have density_nonnegative : ∀ full : Definition51FullConfiguration d N,
      0 ≤ density full := by
    intro full
    exact (compatibility.sectorCompatibility N).truncatedSigned_nonnegative
      (definition48PreviousLayerOfFin i)
      (definition51FullConfigurationEquiv d N full)

  have absoluteDensity_eq : absoluteDensity = density := by
    funext full
    exact abs_of_nonneg (density_nonnegative full)

  have merge_eq_ambient : ∀ selected :
      Definition51PartialConfiguration d lambda,
      definition51MergeConfiguration lambda selected physicalRetained =
        definition538Equation517ActualErrorAmbientConfiguration sector
          retainedConfiguration (tailChart selected) := by
    intro selected
    apply (definition51FullConfigurationEquiv d N).injective
    rw [definition538Equation517NormalizedMerge_eq_appendConfiguration
      M support.1 selected physicalRetained]
    change Boltzmann.Statistical.appendConfiguration
        (retainedChart physicalRetained) (tailChart selected) = _
    rw [show retainedChart physicalRetained = retainedConfiguration from
      retainedChart.apply_symm_apply retainedConfiguration]
    exact
      definition51FullConfigurationEquiv_definition538Equation517ActualErrorAmbientConfiguration
        sector retainedConfiguration (tailChart selected) |>.symm

  have density_tail_integrable : Integrable
      (fun tail : Boltzmann.Configuration d k ↦
        density
          (definition538Equation517ActualErrorAmbientConfiguration sector
            retainedConfiguration tail)) := by
    simpa only [density, N, definition536PreviousSignedSectorDensity_apply,
      definition51FullConfigurationEquiv_definition538Equation517ActualErrorAmbientConfiguration]
      using realBoundary.tailIntegrable
        (definition48PreviousLayerOfFin i)
        M.1.data.incidence.lineCount retainedConfiguration k

  have slice_integrable : Integrable
      (definition538SelectedSlice lambda absoluteDensity physicalRetained) := by
    have composed : Integrable
        (fun selected : Definition51PartialConfiguration d lambda ↦
          density
            (definition538Equation517ActualErrorAmbientConfiguration sector
              retainedConfiguration (tailChart selected))) := by
      exact
        (measurePreserving_definition538Equation517NormalizedTailConfigurationMeasurableEquiv
          d M support.1).integrable_comp_emb tailChart.measurableEmbedding
          |>.2 density_tail_integrable
    apply composed.congr
    filter_upwards with selected
    symm
    change absoluteDensity
        (definition51MergeConfiguration lambda selected physicalRetained) =
      density
        (definition538Equation517ActualErrorAmbientConfiguration sector
          retainedConfiguration (tailChart selected))
    rw [absoluteDensity_eq, merge_eq_ambient]

  have selected_integral_eq :=
    definition538_equation517ComplementFlow_fixedRetainedIntegral_eq
      data i (family.truncated N) (family.compatibility N) M.1
      absoluteDensity (sector.complementFlowSummable absoluteDensity)
      physicalRetained slice_integrable

  have tail_integral_eq_selected : ∀
      (g : Definition51FullConfiguration d N → ℝ),
      (∫ tail : Boltzmann.Configuration d k,
          g (definition538Equation517ActualErrorAmbientConfiguration sector
            retainedConfiguration tail) ∂volume) =
        ∫ selected : Definition51PartialConfiguration d lambda,
          g (definition51MergeConfiguration lambda selected physicalRetained)
            ∂volume := by
    intro g
    symm
    calc
      (∫ selected : Definition51PartialConfiguration d lambda,
          g (definition51MergeConfiguration lambda selected physicalRetained)
            ∂volume) =
          ∫ selected : Definition51PartialConfiguration d lambda,
            g (definition538Equation517ActualErrorAmbientConfiguration sector
              retainedConfiguration (tailChart selected)) ∂volume := by
        apply integral_congr_ae
        filter_upwards with selected
        rw [merge_eq_ambient]
      _ = ∫ tail : Boltzmann.Configuration d k,
          g (definition538Equation517ActualErrorAmbientConfiguration sector
            retainedConfiguration tail) ∂volume :=
        (measurePreserving_definition538Equation517NormalizedTailConfigurationMeasurableEquiv
          d M support.1).integral_comp'
          (fun tail ↦
            g (definition538Equation517ActualErrorAmbientConfiguration sector
              retainedConfiguration tail))

  change (∫ tail : Boltzmann.Configuration d k,
      flowed (definition538Equation517ActualErrorAmbientConfiguration sector
        retainedConfiguration tail) ∂volume) = _
  rw [tail_integral_eq_selected flowed]
  change (∫ selected : Definition51PartialConfiguration d lambda,
      definition55FlowOperator
        (definition510Equation517ComplementFlowMap
          (family.truncated N) M.1 parameters.tau)
        absoluteDensity (sector.complementFlowSummable absoluteDensity)
        (definition51MergeConfiguration lambda selected physicalRetained)
        ∂volume) = _
  rw [selected_integral_eq]
  rw [absoluteDensity_eq]
  exact (tail_integral_eq_selected density).symm

/-! ## The fixed-tail equation-(5.17)--equation-(5.32) equality -/

namespace Definition538Equation517ActualErrorPhysicalMajorantBridgeBoundary

variable {d s : ℕ} {parameters : Definition48Parameters}
  {data : Definition48GrandCanonicalDynamics d parameters}
  {i : Fin parameters.L}
  {family :
    Definition512CurrentLayerGrandCanonicalPartialRealization data i}
  {sectors : Definition538Equation517PhysicalActualErrorSectorFamily
    (s := s) data i family}
  {realizations :
    Definition57ExactFErrorEquation532UpperRealizationFamily
      d (i.1 + 1) (parameters.definition57ParametersAt i) s
      parameters.epsilon parameters.positiveLayerWidth}

/-- The fixed-tail physical majorant is exactly the equation-(5.32)
unsigned operator applied to the corresponding equation-(5.35) factorial
tail term.  There is one and only one reciprocal `k!`: it is moved through
the real-linear unsigned operator after the tail integral has been
identified. -/
theorem fixedTailMajorant_eq_unsignedPreviousFactorialTail
    (bridge :
      Definition538Equation517ActualErrorPhysicalMajorantBridgeBoundary
        data i family sectors realizations)
    (compatibility : Definition48GrandCanonicalPositiveSignedCompatibility
      data)
    (realBoundary : Definition48Equation535RealCorrelationBoundary data)
    (M : Definition57ExactFError
      (parameters.definition57ParametersAt i) (i.1 + 1) s)
    (support : Definition538Equation517ActualErrorPhysicalSupport M)
    (k : ℕ)
    (configuration : Boltzmann.Configuration d
      M.1.data.incidence.lineCount) :
    definition538Equation517PhysicalMajorantFactorialTailTerm
        sectors M support k configuration =
      (realizations M).unsignedOperator
        (definition538Equation535PreviousFactorialTailTerm data i
          M.1.data.incidence.lineCount k)
        configuration := by
  let sector := sectors M support k
  let density : Definition51FullConfiguration d
      (M.1.data.incidence.lineCount + k) → ℝ :=
    definition536PreviousSignedSectorDensity data i
      (M.1.data.incidence.lineCount + k)
  let flowed : Definition51FullConfiguration d
      (M.1.data.incidence.lineCount + k) → ℝ :=
    definition510Equation517ComplementFlowLinearOperator
      (family.truncated (M.1.data.incidence.lineCount + k))
      M.1 parameters.tau sector.complementFlowSummable
      (fun full ↦ |density full|)
  let tailIntegral : Boltzmann.Configuration d
      M.1.data.incidence.lineCount → ℝ :=
    fun retained ↦
      ∫ tail : Boltzmann.Configuration d k,
        density
          (definition538Equation517ActualErrorAmbientConfiguration sector
            retained tail) ∂volume

  have majorantTail_eq_unsigned :
      definition538Equation517PhysicalMajorantTailMarginal sector
          configuration =
        (realizations M).unsignedOperator tailIntegral configuration := by
    change (∫ tail : Boltzmann.Configuration d k,
        sector.unsignedBlock flowed
          (definition538Equation517ActualErrorAmbientConfiguration sector
            configuration tail) ∂volume) = _
    calc
      (∫ tail : Boltzmann.Configuration d k,
          sector.unsignedBlock flowed
            (definition538Equation517ActualErrorAmbientConfiguration sector
              configuration tail) ∂volume) =
          ∫ tail : Boltzmann.Configuration d k,
            (realizations M).unsignedOperator
              (fun retained ↦
                flowed
                  (definition538Equation517ActualErrorAmbientConfiguration
                    sector retained tail)) configuration ∂volume := by
        apply integral_congr_ae
        filter_upwards with tail
        exact bridge.unsignedBlock_isRetainedLift M support k
          flowed configuration tail
      _ = (realizations M).unsignedOperator
          (fun retained ↦
            ∫ tail : Boltzmann.Configuration d k,
              flowed
                (definition538Equation517ActualErrorAmbientConfiguration
                  sector retained tail) ∂volume) configuration :=
        (realizations M).integral_unsignedOperator_eq_unsignedOperator_integral_of_supportInjective
          (bridge.supportInjectiveAtTau M support) volume
          (fun retained tail ↦
            flowed
              (definition538Equation517ActualErrorAmbientConfiguration
                sector retained tail)) configuration
      _ = (realizations M).unsignedOperator tailIntegral configuration := by
        apply congrArg
          (fun f ↦ (realizations M).unsignedOperator f configuration)
        funext retained
        exact
          definition538Equation517ComplementFlow_normalizedTailIntegral_eq
            data compatibility realBoundary i family M support k sector
              retained

  rw [definition538Equation517PhysicalMajorantFactorialTailTerm,
    majorantTail_eq_unsigned]
  calc
    ((k.factorial : ℝ)⁻¹ *
        (realizations M).unsignedOperator tailIntegral configuration) =
        (realizations M).unsignedOperator
          ((k.factorial : ℝ)⁻¹ • tailIntegral) configuration := by
      change ((k.factorial : ℝ)⁻¹ •
          (realizations M).unsignedOperator tailIntegral) configuration = _
      exact (congrFun
        ((realizations M).unsignedOperator.map_smul
          ((k.factorial : ℝ)⁻¹) tailIntegral) configuration).symm
    _ = (realizations M).unsignedOperator
        (definition538Equation535PreviousFactorialTailTerm data i
          M.1.data.incidence.lineCount k) configuration := by
      apply congrArg
        (fun f ↦ (realizations M).unsignedOperator f configuration)
      funext retained
      simp only [Pi.smul_apply, smul_eq_mul]
      unfold definition538Equation535PreviousFactorialTailTerm
      unfold definition48TruncatedSignedCorrelationSummand
      unfold definition48TruncatedSignedCorrelationTailIntegral
      change ((k.factorial : ℝ)⁻¹ * tailIntegral retained) =
        definition48InverseFactorialReal k *
          ∫ zTail : Boltzmann.Configuration d k,
            definition48TruncatedSignedSectorDensity
              (data.sector (M.1.data.incidence.lineCount + k))
              (data.initial (M.1.data.incidence.lineCount + k))
              (definition48PreviousLayerOfFin i)
              (Boltzmann.Statistical.appendConfiguration retained zTail)
              ∂volume
      rw [definition48InverseFactorialReal_eq]
      congr 1

/-- Construct the existing fine-grained post-`L1` boundary from the
physical majorant bridge and the independent chart, tail-integrability, and
non-root integral--series inputs.  In particular, its fixed-tail field is a
theorem and is not supplied as an additional cross-carrier premise. -/
theorem toActualErrorPostL1ConstructorBoundary
    (bridge :
      Definition538Equation517ActualErrorPhysicalMajorantBridgeBoundary
        data i family sectors realizations)
    (compatibility : Definition48GrandCanonicalPositiveSignedCompatibility
      data)
    (realBoundary : Definition48Equation535RealCorrelationBoundary data)
    (realization_chart : ∀
      (M : Definition57ExactFError
        (parameters.definition57ParametersAt i) (i.1 + 1) s)
      (support : Definition538Equation517ActualErrorPhysicalSupport M),
      (realizations M).flow.dynamics.labels =
        remark513PhysicalNormalizedLineLabeling M.1 support.1)
    (tail_integrable : ∀
      (M : Definition57ExactFError
        (parameters.definition57ParametersAt i) (i.1 + 1) s)
      (support : Definition538Equation517ActualErrorPhysicalSupport M) k,
      Definition538Equation517ActualErrorTailIntegralBoundary
        (sectors M support k))
    (nonroot_integral_tsum : ∀
      (M : Definition57ExactFError
        (parameters.definition57ParametersAt i) (i.1 + 1) s)
      (support : Definition538Equation517ActualErrorPhysicalSupport M)
      (root : MoleculeRootConfiguration d M.1.data),
      Definition538IntegralTsumBoundary volume
        (definition538Equation517ActualErrorFactorialTailNonrootTerm
          sectors M support root)) :
    Definition538Equation517ActualErrorPostL1ConstructorBoundary
      data i family sectors realizations where
  realization_chart := realization_chart
  tail_integrable := tail_integrable
  fixedTailMajorant_eq_unsignedPreviousFactorialTail := by
    intro M support k configuration
    exact bridge.fixedTailMajorant_eq_unsignedPreviousFactorialTail
      compatibility realBoundary M support k configuration
  nonroot_integral_tsum := nonroot_integral_tsum

end Definition538Equation517ActualErrorPhysicalMajorantBridgeBoundary

end

end Boltzmann.HardSphere
