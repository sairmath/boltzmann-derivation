module

public import Boltzmann.HardSphere.OriginalFlow
public import Boltzmann.Statistical.Correlation

/-!
# Statistical evolution under the original hard-sphere flow

This file formalizes equations (1.9)-(1.10) on the explicit regular domain
from Proposition 1.2.  A sector density is first restricted to
`D_N^epsilon \ Z`, transported by the inverse flow as in equation (1.5), and
then extended by zero to the ambient labeled configuration space.  The zero
extension is only a representative: no pointwise assertion is made on the
exceptional set `Z`.

The coefficient `1/N!` remains outside the density.  It enters only through
`originalRegularSectorMeasure` and the existing ambient `sectorMeasure`.
-/

@[expose] public section

namespace Boltzmann.Statistical

open MeasureTheory
open scoped ENNReal NNReal

noncomputable section

/-! ## Restriction and zero extension -/

/-- Restrict an ambient labeled sector density to the literal regular domain
`D_N^epsilon \ Z`. -/
def restrictToOriginalRegular {d N : ℕ} {ε B : ℝ}
    (h : HardSphere.OriginalHardSphereFlowCertificate d N ε B)
    (W : ConfigurationDensity d N) :
    HardSphere.OriginalRegularConfiguration d N ε h.exceptional → ℝ≥0∞ :=
  fun z => W z

/-- Extend a regular-domain density by zero to ambient labeled phase space.
Its values on the exceptional set and outside the non-overlap domain are a
chosen representative, not additional hard-sphere dynamics. -/
def extendFromOriginalRegular {d N : ℕ} {ε B : ℝ}
    (h : HardSphere.OriginalHardSphereFlowCertificate d N ε B)
    (w : HardSphere.OriginalRegularConfiguration d N ε h.exceptional → ℝ≥0∞) :
    ConfigurationDensity d N :=
  Function.extend Subtype.val w (fun _ => 0)

@[simp]
theorem extendFromOriginalRegular_apply_mem {d N : ℕ} {ε B : ℝ}
    (h : HardSphere.OriginalHardSphereFlowCertificate d N ε B)
    (w : HardSphere.OriginalRegularConfiguration d N ε h.exceptional → ℝ≥0∞)
    {z : Boltzmann.Configuration d N}
    (hz : z ∈ HardSphere.originalRegularSet d N ε h.exceptional) :
    extendFromOriginalRegular h w z = w ⟨z, hz⟩ := by
  exact Function.extend_val_apply hz

@[simp]
theorem extendFromOriginalRegular_apply_coe {d N : ℕ} {ε B : ℝ}
    (h : HardSphere.OriginalHardSphereFlowCertificate d N ε B)
    (w : HardSphere.OriginalRegularConfiguration d N ε h.exceptional → ℝ≥0∞)
    (z : HardSphere.OriginalRegularConfiguration d N ε h.exceptional) :
    extendFromOriginalRegular h w z = w z := by
  exact Function.extend_val_apply z.property

@[simp]
theorem extendFromOriginalRegular_apply_not_mem {d N : ℕ} {ε B : ℝ}
    (h : HardSphere.OriginalHardSphereFlowCertificate d N ε B)
    (w : HardSphere.OriginalRegularConfiguration d N ε h.exceptional → ℝ≥0∞)
    {z : Boltzmann.Configuration d N}
    (hz : z ∉ HardSphere.originalRegularSet d N ε h.exceptional) :
    extendFromOriginalRegular h w z = 0 := by
  exact Function.extend_val_apply' hz

@[simp]
theorem restrictToOriginalRegular_extendFromOriginalRegular
    {d N : ℕ} {ε B : ℝ}
    (h : HardSphere.OriginalHardSphereFlowCertificate d N ε B)
    (w : HardSphere.OriginalRegularConfiguration d N ε h.exceptional → ℝ≥0∞) :
    restrictToOriginalRegular h (extendFromOriginalRegular h w) = w := by
  funext z
  exact extendFromOriginalRegular_apply_coe h w z

theorem measurable_restrictToOriginalRegular {d N : ℕ} {ε B : ℝ}
    (h : HardSphere.OriginalHardSphereFlowCertificate d N ε B)
    {W : ConfigurationDensity d N} (hW : Measurable W) :
    Measurable (restrictToOriginalRegular h W) :=
  hW.comp measurable_subtype_coe

theorem measurable_extendFromOriginalRegular {d N : ℕ} {ε B : ℝ}
    (h : HardSphere.OriginalHardSphereFlowCertificate d N ε B)
    {w : HardSphere.OriginalRegularConfiguration d N ε h.exceptional → ℝ≥0∞}
    (hw : Measurable w) : Measurable (extendFromOriginalRegular h w) := by
  exact
    (MeasurableEmbedding.subtype_coe
      (HardSphere.measurableSet_originalRegularSet h.exceptional_closed)).measurable_extend
        hw measurable_const

/-- A zero-extended regular density is supported on the non-overlap domain. -/
theorem supportedOnNonoverlap_extendFromOriginalRegular
    {d N : ℕ} {ε B : ℝ}
    (h : HardSphere.OriginalHardSphereFlowCertificate d N ε B)
    (w : HardSphere.OriginalRegularConfiguration d N ε h.exceptional → ℝ≥0∞) :
    SupportedOnNonoverlap ε (extendFromOriginalRegular h w) := by
  intro z hz
  apply extendFromOriginalRegular_apply_not_mem h w
  intro hzRegular
  exact hz hzRegular.1

/-- Restriction followed by zero extension agrees almost everywhere with an
ambient density supported on `D_N^epsilon`.  It is deliberately not asserted
pointwise on the exceptional set. -/
theorem extend_restrictToOriginalRegular_ae_eq {d N : ℕ} {ε B : ℝ}
    (h : HardSphere.OriginalHardSphereFlowCertificate d N ε B)
    {W : ConfigurationDensity d N} (hW : SupportedOnNonoverlap ε W) :
    extendFromOriginalRegular h (restrictToOriginalRegular h W) =ᵐ[volume] W := by
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp h.exceptional_null] with z hzZ
  by_cases hzD : Boltzmann.Nonoverlap ε z
  · have hzRegular :
        z ∈ HardSphere.originalRegularSet d N ε h.exceptional :=
      ⟨hzD, hzZ⟩
    rw [extendFromOriginalRegular_apply_mem h _ hzRegular]
    rfl
  · have hzNotRegular :
        z ∉ HardSphere.originalRegularSet d N ε h.exceptional := by
      intro hz
      exact hzD hz.1
    rw [extendFromOriginalRegular_apply_not_mem h _ hzNotRegular, hW z hzD]

/-! ## Regular and ambient evolved sector densities -/

/-- Equation (1.10) before ambient zero extension: inverse-pullback of the
restricted initial density by the regular hard-sphere flow. -/
def originalEvolvedRegularSectorDensity {d N : ℕ} {ε B : ℝ}
    (h : HardSphere.OriginalHardSphereFlowCertificate d N ε B)
    (t : ℝ≥0) (W : ConfigurationDensity d N) :
    HardSphere.OriginalRegularConfiguration d N ε h.exceptional → ℝ≥0∞ :=
  h.flowOperator t (restrictToOriginalRegular h W)

/-- An ambient representative of equation (1.10), obtained by canonical zero
extension from the regular domain. -/
def originalEvolvedSectorDensity {d N : ℕ} {ε B : ℝ}
    (h : HardSphere.OriginalHardSphereFlowCertificate d N ε B)
    (t : ℝ≥0) (W : ConfigurationDensity d N) : ConfigurationDensity d N :=
  extendFromOriginalRegular h (originalEvolvedRegularSectorDensity h t W)

/-- The literal regular-domain pointwise formula (1.10). -/
@[simp]
theorem originalEvolvedSectorDensity_apply_regular
    {d N : ℕ} {ε B : ℝ}
    (h : HardSphere.OriginalHardSphereFlowCertificate d N ε B)
    (t : ℝ≥0) (W : ConfigurationDensity d N)
    (z : HardSphere.OriginalRegularConfiguration d N ε h.exceptional) :
    originalEvolvedSectorDensity h t W z = W ((h.flow t).symm z) := by
  simp [originalEvolvedSectorDensity, originalEvolvedRegularSectorDensity,
    restrictToOriginalRegular]

theorem measurable_originalEvolvedRegularSectorDensity
    {d N : ℕ} {ε B : ℝ}
    (h : HardSphere.OriginalHardSphereFlowCertificate d N ε B)
    (t : ℝ≥0) {W : ConfigurationDensity d N} (hW : Measurable W) :
    Measurable (originalEvolvedRegularSectorDensity h t W) :=
  h.measurable_flowOperator t (measurable_restrictToOriginalRegular h hW)

theorem measurable_originalEvolvedSectorDensity
    {d N : ℕ} {ε B : ℝ}
    (h : HardSphere.OriginalHardSphereFlowCertificate d N ε B)
    (t : ℝ≥0) {W : ConfigurationDensity d N} (hW : Measurable W) :
    Measurable (originalEvolvedSectorDensity h t W) :=
  measurable_extendFromOriginalRegular h
    (measurable_originalEvolvedRegularSectorDensity h t hW)

theorem supportedOnNonoverlap_originalEvolvedSectorDensity
    {d N : ℕ} {ε B : ℝ}
    (h : HardSphere.OriginalHardSphereFlowCertificate d N ε B)
    (t : ℝ≥0) (W : ConfigurationDensity d N) :
    SupportedOnNonoverlap ε (originalEvolvedSectorDensity h t W) :=
  supportedOnNonoverlap_extendFromOriginalRegular h _

@[simp]
theorem originalEvolvedRegularSectorDensity_zero
    {d N : ℕ} {ε B : ℝ}
    (h : HardSphere.OriginalHardSphereFlowCertificate d N ε B)
    (W : ConfigurationDensity d N) :
    originalEvolvedRegularSectorDensity h 0 W =
      restrictToOriginalRegular h W := by
  simp [originalEvolvedRegularSectorDensity]

@[simp]
theorem originalEvolvedSectorDensity_zero
    {d N : ℕ} {ε B : ℝ}
    (h : HardSphere.OriginalHardSphereFlowCertificate d N ε B)
    (W : ConfigurationDensity d N) :
    originalEvolvedSectorDensity h 0 W =
      extendFromOriginalRegular h (restrictToOriginalRegular h W) := by
  simp [originalEvolvedSectorDensity]

/-- At time zero the ambient representative recovers the initial density only
almost everywhere, because it is zero on the exceptional set. -/
theorem originalEvolvedSectorDensity_zero_ae
    {d N : ℕ} {ε B : ℝ}
    (h : HardSphere.OriginalHardSphereFlowCertificate d N ε B)
    {W : ConfigurationDensity d N} (hW : SupportedOnNonoverlap ε W) :
    originalEvolvedSectorDensity h 0 W =ᵐ[volume] W := by
  rw [originalEvolvedSectorDensity_zero]
  exact extend_restrictToOriginalRegular_ae_eq h hW

theorem originalEvolvedRegularSectorDensity_add
    {d N : ℕ} {ε B : ℝ}
    (h : HardSphere.OriginalHardSphereFlowCertificate d N ε B)
    (t s : ℝ≥0) (W : ConfigurationDensity d N) :
    originalEvolvedRegularSectorDensity h (t + s) W =
      h.flowOperator t (originalEvolvedRegularSectorDensity h s W) := by
  exact h.flowOperator_add t s (restrictToOriginalRegular h W)

/-- The ambient zero-extended representatives inherit the exact semigroup
law.  At time zero this semigroup acts as projection to the regular domain,
not as pointwise identity on the exceptional set. -/
theorem originalEvolvedSectorDensity_add
    {d N : ℕ} {ε B : ℝ}
    (h : HardSphere.OriginalHardSphereFlowCertificate d N ε B)
    (t s : ℝ≥0) (W : ConfigurationDensity d N) :
    originalEvolvedSectorDensity h (t + s) W =
      originalEvolvedSectorDensity h t
        (originalEvolvedSectorDensity h s W) := by
  unfold originalEvolvedSectorDensity originalEvolvedRegularSectorDensity
  rw [h.flowOperator_add]
  simp

/-! ## Independence of the regular-flow certificate -/

/-- Two original hard-sphere certificates select the same ambient flow from
every initial configuration outside both exceptional sets.  The conclusion
is independent of the collision bounds: both selected paths solve Definition
1.1 from the same initial datum, so either certificate's trajectory-uniqueness
field identifies them. -/
theorem originalRegularFlowToAmbient_certificate_independent
    {d N : ℕ} {ε B₁ B₂ : ℝ}
    (h₁ : HardSphere.OriginalHardSphereFlowCertificate d N ε B₁)
    (h₂ : HardSphere.OriginalHardSphereFlowCertificate d N ε B₂)
    (t : ℝ≥0) {z : Boltzmann.Configuration d N}
    (hz₁ : z ∈ HardSphere.originalRegularSet d N ε h₁.exceptional)
    (hz₂ : z ∈ HardSphere.originalRegularSet d N ε h₂.exceptional) :
    (h₁.flow t ⟨z, hz₁⟩ : Boltzmann.Configuration d N) =
      (h₂.flow t ⟨z, hz₂⟩ : Boltzmann.Configuration d N) := by
  let z₁ : HardSphere.OriginalRegularConfiguration d N ε h₁.exceptional :=
    ⟨z, hz₁⟩
  let z₂ : HardSphere.OriginalRegularConfiguration d N ε h₂.exceptional :=
    ⟨z, hz₂⟩
  have htrajectory₂ :
      HardSphere.OriginalHardSphereTrajectory ε
        (z₁ : Boltzmann.Configuration d N)
        (HardSphere.regularFlowTrajectory h₂.flow z₂) := by
    simpa [z₁, z₂] using h₂.trajectory_is_original z₂
  have htrajectory_eq := h₁.trajectory_unique z₁
    (HardSphere.regularFlowTrajectory h₂.flow z₂) htrajectory₂
  change HardSphere.regularFlowTrajectory h₁.flow z₁ t =
    HardSphere.regularFlowTrajectory h₂.flow z₂ t
  exact (congrFun htrajectory_eq t).symm

/-- The ambient zero-extended density representative is independent almost
everywhere of the chosen original hard-sphere certificate.  No measurability
or support hypothesis on `W` is needed: the only discarded sets are the two
null exceptional sets and a measure-preserving inverse-flow preimage of one
of them. -/
theorem originalEvolvedSectorDensity_certificate_independent
    {d N : ℕ} {ε B₁ B₂ : ℝ}
    (h₁ : HardSphere.OriginalHardSphereFlowCertificate d N ε B₁)
    (h₂ : HardSphere.OriginalHardSphereFlowCertificate d N ε B₂)
    (t : ℝ≥0) (W : ConfigurationDensity d N) :
    originalEvolvedSectorDensity h₁ t W =ᵐ[volume]
      originalEvolvedSectorDensity h₂ t W := by
  let μ₁ := HardSphere.originalRegularMeasure d N ε h₁.exceptional
  have hcoe_quasi : MeasureTheory.QuasiMeasurePreserving
      ((↑) : HardSphere.OriginalRegularConfiguration d N ε h₁.exceptional →
        Boltzmann.Configuration d N) μ₁ volume := by
    constructor
    · exact measurable_subtype_coe
    · rw [HardSphere.map_originalRegularMeasure_subtypeVal
        h₁.exceptional_closed]
      exact Measure.absolutelyContinuous_restrict
  have hnot_exceptional₂ : ∀ᵐ
      (z : HardSphere.OriginalRegularConfiguration d N ε h₁.exceptional) ∂μ₁,
      (z : Boltzmann.Configuration d N) ∉ h₂.exceptional :=
    hcoe_quasi.ae
      (measure_eq_zero_iff_ae_notMem.mp h₂.exceptional_null)
  have hinverse_not_exceptional₂ : ∀ᵐ
      (z : HardSphere.OriginalRegularConfiguration d N ε h₁.exceptional) ∂μ₁,
      ((h₁.flow t).symm z : Boltzmann.Configuration d N) ∉
        h₂.exceptional :=
    (h₁.measurePreserving_flow_symm t).quasiMeasurePreserving.ae
      hnot_exceptional₂
  have hsubtype : ∀ᵐ
      (z₁ : HardSphere.OriginalRegularConfiguration d N ε h₁.exceptional) ∂μ₁,
      originalEvolvedSectorDensity h₁ t W
          (z₁ : Boltzmann.Configuration d N) =
        originalEvolvedSectorDensity h₂ t W
          (z₁ : Boltzmann.Configuration d N) := by
    filter_upwards [hnot_exceptional₂, hinverse_not_exceptional₂] with
      z₁ hz₁_not hz₁_inverse_not
    let z₂ : HardSphere.OriginalRegularConfiguration d N ε h₂.exceptional :=
      ⟨(z₁ : Boltzmann.Configuration d N), z₁.property.1, hz₁_not⟩
    let y₁ := (h₁.flow t).symm z₁
    let y₂ : HardSphere.OriginalRegularConfiguration d N ε h₂.exceptional :=
      ⟨(y₁ : Boltzmann.Configuration d N), y₁.property.1,
        hz₁_inverse_not⟩
    have hforward :
        (h₁.flow t y₁ : Boltzmann.Configuration d N) =
          (h₂.flow t y₂ : Boltzmann.Configuration d N) :=
      originalRegularFlowToAmbient_certificate_independent h₁ h₂ t
        y₁.property y₂.property
    have hforward₂ : h₂.flow t y₂ = z₂ := by
      apply Subtype.ext
      calc
        (h₂.flow t y₂ : Boltzmann.Configuration d N) =
            (h₁.flow t y₁ : Boltzmann.Configuration d N) := hforward.symm
        _ = (z₁ : Boltzmann.Configuration d N) :=
          congrArg Subtype.val ((h₁.flow t).apply_symm_apply z₁)
        _ = (z₂ : Boltzmann.Configuration d N) := rfl
    have hinverse₂ : (h₂.flow t).symm z₂ = y₂ := by
      apply (h₂.flow t).injective
      rw [(h₂.flow t).apply_symm_apply, hforward₂]
    rw [originalEvolvedSectorDensity_apply_regular h₁ t W z₁,
      originalEvolvedSectorDensity_apply_regular h₂ t W z₂,
      hinverse₂]
  have hnonoverlap :
      originalEvolvedSectorDensity h₁ t W =ᵐ[
          volume.restrict (Boltzmann.nonoverlapSet d N ε)]
        originalEvolvedSectorDensity h₂ t W := by
    rw [← HardSphere.map_originalRegularMeasure_subtypeVal_eq_nonoverlapSet
      h₁.exceptional_closed h₁.exceptional_null]
    exact
      (MeasurableEmbedding.subtype_coe
        (HardSphere.measurableSet_originalRegularSet
          h₁.exceptional_closed)).ae_map_iff.mpr hsubtype
  have houtside :
      originalEvolvedSectorDensity h₁ t W =ᵐ[
          volume.restrict (Boltzmann.nonoverlapSet d N ε)ᶜ]
        originalEvolvedSectorDensity h₂ t W := by
    apply ae_restrict_of_forall_mem
      (Boltzmann.measurableSet_nonoverlapSet d N ε).compl
    intro z hz
    have hz_not : ¬ Boltzmann.Nonoverlap ε z := by
      simpa [Boltzmann.nonoverlapSet] using hz
    rw [supportedOnNonoverlap_originalEvolvedSectorDensity h₁ t W z hz_not,
      supportedOnNonoverlap_originalEvolvedSectorDensity h₂ t W z hz_not]
  exact ae_of_ae_restrict_of_ae_restrict_compl
    (Boltzmann.nonoverlapSet d N ε) hnonoverlap houtside

/-! ## Sector measures and exact transport -/

/-- The regular-domain sector law.  The paper's coefficient `1/N!` is applied
to the measure here and is not inserted into the density. -/
def originalRegularSectorMeasure {d N : ℕ} {ε B : ℝ}
    (h : HardSphere.OriginalHardSphereFlowCertificate d N ε B)
    (w : HardSphere.OriginalRegularConfiguration d N ε h.exceptional → ℝ≥0∞) :
    Measure (HardSphere.OriginalRegularConfiguration d N ε h.exceptional) :=
  inverseFactorial N •
    ((HardSphere.originalRegularMeasure d N ε h.exceptional).withDensity w)

/-- The ambient sector law represented by the evolved zero-extended density. -/
def originalEvolvedSectorMeasure {d N : ℕ} {ε B : ℝ}
    (h : HardSphere.OriginalHardSphereFlowCertificate d N ε B)
    (t : ℝ≥0) (W : ConfigurationDensity d N) :
    Measure (Boltzmann.Configuration d N) :=
  sectorMeasure (originalEvolvedSectorDensity h t W)

/-- The exact evolved sector law is independent of the chosen original
hard-sphere certificate, including its collision bound and exceptional set. -/
theorem originalEvolvedSectorMeasure_certificate_independent
    {d N : ℕ} {ε B₁ B₂ : ℝ}
    (h₁ : HardSphere.OriginalHardSphereFlowCertificate d N ε B₁)
    (h₂ : HardSphere.OriginalHardSphereFlowCertificate d N ε B₂)
    (t : ℝ≥0) (W : ConfigurationDensity d N) :
    originalEvolvedSectorMeasure h₁ t W =
      originalEvolvedSectorMeasure h₂ t W := by
  unfold originalEvolvedSectorMeasure sectorMeasure
  congr 1
  exact withDensity_congr_ae
    (originalEvolvedSectorDensity_certificate_independent h₁ h₂ t W)

/-- Transporting a regular sector measure by `H_N(t)` gives the sector
measure whose density is the inverse pullback from equation (1.10). -/
theorem map_originalRegularSectorMeasure_flow
    {d N : ℕ} {ε B : ℝ}
    (h : HardSphere.OriginalHardSphereFlowCertificate d N ε B)
    (t : ℝ≥0)
    {w : HardSphere.OriginalRegularConfiguration d N ε h.exceptional → ℝ≥0∞}
    (hw : Measurable w) :
    Measure.map (h.flow t) (originalRegularSectorMeasure h w) =
      originalRegularSectorMeasure h (h.flowOperator t w) := by
  rw [originalRegularSectorMeasure, Measure.map_smul _ (h.flow t).measurable.aemeasurable]
  congr 1
  apply Measure.ext
  intro A hA
  rw [Measure.map_apply (h.flow t).measurable hA,
    withDensity_apply _ (hA.preimage (h.flow t).measurable),
    withDensity_apply _ hA]
  have htransport :=
    (h.measurePreserving_flow t).setLIntegral_comp_preimage hA
      (h.measurable_flowOperator t hw)
  simpa [HardSphere.OriginalHardSphereFlowCertificate.flowOperator_apply]
    using htransport

/-- Pushing a regular sector density to ambient configuration space gives
the sector measure of its canonical zero extension. -/
theorem map_originalRegularSectorMeasure_subtypeVal
    {d N : ℕ} {ε B : ℝ}
    (h : HardSphere.OriginalHardSphereFlowCertificate d N ε B)
    (w : HardSphere.OriginalRegularConfiguration d N ε h.exceptional → ℝ≥0∞) :
    Measure.map
        ((↑) : HardSphere.OriginalRegularConfiguration d N ε h.exceptional →
          Boltzmann.Configuration d N)
        (originalRegularSectorMeasure h w) =
      sectorMeasure (extendFromOriginalRegular h w) := by
  rw [originalRegularSectorMeasure, sectorMeasure,
    Measure.map_smul _ measurable_subtype_coe.aemeasurable]
  congr 1
  apply Measure.ext
  intro A hA
  rw [Measure.map_apply measurable_subtype_coe hA,
    withDensity_apply _ (measurable_subtype_coe hA), withDensity_apply _ hA]
  calc
    (∫⁻ z in
        ((↑) : HardSphere.OriginalRegularConfiguration d N ε h.exceptional →
          Boltzmann.Configuration d N) ⁻¹' A,
        w z ∂(HardSphere.originalRegularMeasure d N ε h.exceptional)) =
        ∫⁻ z in
          ((↑) : HardSphere.OriginalRegularConfiguration d N ε h.exceptional →
            Boltzmann.Configuration d N) ⁻¹' A,
          extendFromOriginalRegular h w
            (z : Boltzmann.Configuration d N)
            ∂(HardSphere.originalRegularMeasure d N ε h.exceptional) := by
      apply setLIntegral_congr_fun (measurable_subtype_coe hA)
      intro z _hzA
      exact (extendFromOriginalRegular_apply_coe h w z).symm
    _ = ∫⁻ z in
          HardSphere.originalRegularSet d N ε h.exceptional ∩ A,
          extendFromOriginalRegular h w z ∂volume := by
      rw [HardSphere.originalRegularMeasure,
        setLIntegral_subtype
          (HardSphere.measurableSet_originalRegularSet h.exceptional_closed),
        Subtype.image_preimage_coe]
    _ = ∫⁻ z in A, extendFromOriginalRegular h w z ∂volume := by
      rw [← setLIntegral_indicator
        (HardSphere.measurableSet_originalRegularSet h.exceptional_closed)]
      apply setLIntegral_congr_fun hA
      intro z _hzA
      by_cases hz : z ∈ HardSphere.originalRegularSet d N ε h.exceptional
      · simp [hz]
      · rw [Set.indicator_of_notMem hz,
          extendFromOriginalRegular_apply_not_mem h w hz]

/-- If an ambient density is supported on `D_N^epsilon`, removing the null
exceptional set and pushing the restricted law back to ambient space changes
neither the sector measure nor its external `1/N!` coefficient. -/
theorem map_regularRestriction_eq_sectorMeasure
    {d N : ℕ} {ε B : ℝ}
    (h : HardSphere.OriginalHardSphereFlowCertificate d N ε B)
    {W : ConfigurationDensity d N} (hWs : SupportedOnNonoverlap ε W) :
    Measure.map
        ((↑) : HardSphere.OriginalRegularConfiguration d N ε h.exceptional →
          Boltzmann.Configuration d N)
        (originalRegularSectorMeasure h (restrictToOriginalRegular h W)) =
      sectorMeasure W := by
  rw [map_originalRegularSectorMeasure_subtypeVal h
    (restrictToOriginalRegular h W), sectorMeasure]
  congr 1
  exact withDensity_congr_ae (extend_restrictToOriginalRegular_ae_eq h hWs)

/-- The regular flow followed by subtype inclusion, i.e. the actual ambient
configuration `z_N(t)` for a regular initial state. -/
def originalRegularFlowToAmbient {d N : ℕ} {ε B : ℝ}
    (h : HardSphere.OriginalHardSphereFlowCertificate d N ε B)
    (t : ℝ≥0) :
    HardSphere.OriginalRegularConfiguration d N ε h.exceptional →
      Boltzmann.Configuration d N :=
  fun z => h.flow t z

theorem measurable_originalRegularFlowToAmbient
    {d N : ℕ} {ε B : ℝ}
    (h : HardSphere.OriginalHardSphereFlowCertificate d N ε B)
    (t : ℝ≥0) : Measurable (originalRegularFlowToAmbient h t) :=
  measurable_subtype_coe.comp (h.flow t).measurable

/-- Exact measure-level form of equations (1.9)-(1.10): the density law at
time `t` is the pushforward of the regular initial sector law by `H_N(t)`.
No totalized flow on `Z` is introduced. -/
theorem originalEvolvedSectorMeasure_eq_map
    {d N : ℕ} {ε B : ℝ}
    (h : HardSphere.OriginalHardSphereFlowCertificate d N ε B)
    (t : ℝ≥0) {W : ConfigurationDensity d N} (hW : Measurable W) :
    originalEvolvedSectorMeasure h t W =
      Measure.map (originalRegularFlowToAmbient h t)
        (originalRegularSectorMeasure h (restrictToOriginalRegular h W)) := by
  rw [originalEvolvedSectorMeasure, originalEvolvedSectorDensity,
    ← map_originalRegularSectorMeasure_subtypeVal h
      (originalEvolvedRegularSectorDensity h t W),
    originalEvolvedRegularSectorDensity,
    ← map_originalRegularSectorMeasure_flow h t
      (measurable_restrictToOriginalRegular h hW),
    Measure.map_map measurable_subtype_coe (h.flow t).measurable]
  rfl

/-- Equation (1.9) on a measurable ambient event.  When `A` is a subset of
`D_N^epsilon`, this is the paper's displayed sector-probability formula. -/
theorem originalEvolvedSectorMeasure_apply
    {d N : ℕ} {ε B : ℝ}
    (h : HardSphere.OriginalHardSphereFlowCertificate d N ε B)
    (t : ℝ≥0) {W : ConfigurationDensity d N} (hW : Measurable W)
    {A : Set (Boltzmann.Configuration d N)} (hA : MeasurableSet A) :
    originalEvolvedSectorMeasure h t W A =
      inverseFactorial N *
        ∫⁻ z in (originalRegularFlowToAmbient h t) ⁻¹' A,
          W z ∂(HardSphere.originalRegularMeasure d N ε h.exceptional) := by
  rw [originalEvolvedSectorMeasure_eq_map h t hW,
    Measure.map_apply (measurable_originalRegularFlowToAmbient h t) hA,
    originalRegularSectorMeasure, Measure.smul_apply, smul_eq_mul,
    withDensity_apply _
      (hA.preimage (measurable_originalRegularFlowToAmbient h t))]
  rfl

/-- At time zero the evolved ambient sector law is exactly the initial sector
law, even though their chosen density representatives need agree only almost
everywhere. -/
theorem originalEvolvedSectorMeasure_zero
    {d N : ℕ} {ε B : ℝ}
    (h : HardSphere.OriginalHardSphereFlowCertificate d N ε B)
    {W : ConfigurationDensity d N} (hWs : SupportedOnNonoverlap ε W) :
    originalEvolvedSectorMeasure h 0 W = sectorMeasure W := by
  rw [originalEvolvedSectorMeasure, originalEvolvedSectorDensity_zero,
    ← map_originalRegularSectorMeasure_subtypeVal h
      (restrictToOriginalRegular h W)]
  exact map_regularRestriction_eq_sectorMeasure h hWs

/-- Hard-sphere evolution preserves the mass of every measurable sector
density supported on the non-overlap domain. -/
theorem originalEvolvedSectorMeasure_univ
    {d N : ℕ} {ε B : ℝ}
    (h : HardSphere.OriginalHardSphereFlowCertificate d N ε B)
    (t : ℝ≥0) {W : ConfigurationDensity d N} (hWm : Measurable W)
    (hWs : SupportedOnNonoverlap ε W) :
    originalEvolvedSectorMeasure h t W Set.univ = sectorMeasure W Set.univ := by
  rw [originalEvolvedSectorMeasure_eq_map h t hWm,
    Measure.map_apply (measurable_originalRegularFlowToAmbient h t)
      MeasurableSet.univ, Set.preimage_univ]
  have hmeasure := map_regularRestriction_eq_sectorMeasure h hWs
  have huniv := congrArg (fun μ : Measure (Boltzmann.Configuration d N) =>
    μ Set.univ) hmeasure
  simpa [Measure.map_apply measurable_subtype_coe MeasurableSet.univ] using huniv

/-! ## Definition 1.3 grand-canonical evolution -/

/-- The particle-number-indexed density evolution from Definition 1.3(3).
For each sector `N`, the initial density from equation (1.7) is transported by
the corresponding regular hard-sphere certificate.  Positive sectors use the
external regularity input, while the vacuum uses the internally constructed
identity certificate. -/
def originalGrandCanonicalEvolution {d : ℕ} {ε : ℝ}
    (R : HardSphere.OriginalHardSphereRegularityInput)
    (hd : 2 ≤ d) (hε : 0 < ε)
    (f₀ : OneParticleProbabilityDensity d) : SectorDensityEvolution d :=
  fun N t =>
    originalEvolvedSectorDensity (R.sectorCertificate d N ε hd hε) t
      (initialSectorDensity ε f₀)

@[simp]
theorem originalGrandCanonicalEvolution_apply {d : ℕ} {ε : ℝ}
    (R : HardSphere.OriginalHardSphereRegularityInput)
    (hd : 2 ≤ d) (hε : 0 < ε)
    (f₀ : OneParticleProbabilityDensity d) (N : ℕ) (t : ℝ≥0) :
    originalGrandCanonicalEvolution R hd hε f₀ N t =
      originalEvolvedSectorDensity (R.sectorCertificate d N ε hd hε) t
        (initialSectorDensity ε f₀) :=
  rfl

/-- Different witnesses of the external original-flow regularity result
produce almost-everywhere equal grand-canonical density representatives in
every particle-number sector. -/
theorem originalGrandCanonicalEvolution_certificate_independent
    {d : ℕ} {ε : ℝ}
    (R₁ R₂ : HardSphere.OriginalHardSphereRegularityInput)
    (hd : 2 ≤ d) (hε : 0 < ε)
    (f₀ : OneParticleProbabilityDensity d) (N : ℕ) (t : ℝ≥0) :
    originalGrandCanonicalEvolution R₁ hd hε f₀ N t =ᵐ[volume]
      originalGrandCanonicalEvolution R₂ hd hε f₀ N t :=
  originalEvolvedSectorDensity_certificate_independent
    (R₁.sectorCertificate d N ε hd hε)
    (R₂.sectorCertificate d N ε hd hε) t
    (initialSectorDensity ε f₀)

/-- Every evolved grand-canonical sector density is measurable. -/
theorem measurable_originalGrandCanonicalEvolution
    {d : ℕ} {ε : ℝ}
    (R : HardSphere.OriginalHardSphereRegularityInput)
    (hd : 2 ≤ d) (hε : 0 < ε)
    (f₀ : OneParticleProbabilityDensity d) (N : ℕ) (t : ℝ≥0) :
    Measurable (originalGrandCanonicalEvolution R hd hε f₀ N t) :=
  measurable_originalEvolvedSectorDensity
    (R.sectorCertificate d N ε hd hε) t
    (measurable_initialSectorDensity f₀.measurable_toFun)

/-- Every evolved grand-canonical sector density remains supported on the
paper's non-overlap domain. -/
theorem supportedOnNonoverlap_originalGrandCanonicalEvolution
    {d : ℕ} {ε : ℝ}
    (R : HardSphere.OriginalHardSphereRegularityInput)
    (hd : 2 ≤ d) (hε : 0 < ε)
    (f₀ : OneParticleProbabilityDensity d) (N : ℕ) (t : ℝ≥0) :
    SupportedOnNonoverlap ε
      (originalGrandCanonicalEvolution R hd hε f₀ N t) :=
  supportedOnNonoverlap_originalEvolvedSectorDensity
    (R.sectorCertificate d N ε hd hε) t _

/-- The equation-(1.9) measure in each evolved particle-number sector.  Its
`1/N!` coefficient is supplied solely by `sectorMeasure`. -/
def originalGrandCanonicalSectorMeasure {d : ℕ} {ε : ℝ}
    (R : HardSphere.OriginalHardSphereRegularityInput)
    (hd : 2 ≤ d) (hε : 0 < ε)
    (f₀ : OneParticleProbabilityDensity d) (N : ℕ) (t : ℝ≥0) :
    Measure (Boltzmann.Configuration d N) :=
  sectorMeasure (originalGrandCanonicalEvolution R hd hε f₀ N t)

/-- The grand-canonical sector measure is exactly the ambient measure built
from the sector-level hard-sphere evolution. -/
theorem originalGrandCanonicalSectorMeasure_eq {d : ℕ} {ε : ℝ}
    (R : HardSphere.OriginalHardSphereRegularityInput)
    (hd : 2 ≤ d) (hε : 0 < ε)
    (f₀ : OneParticleProbabilityDensity d) (N : ℕ) (t : ℝ≥0) :
    originalGrandCanonicalSectorMeasure R hd hε f₀ N t =
      originalEvolvedSectorMeasure (R.sectorCertificate d N ε hd hε) t
        (initialSectorDensity ε f₀) :=
  rfl

/-- The grand-canonical law in each fixed particle-number sector is exactly
independent of the witness chosen for the external regularity theorem. -/
theorem originalGrandCanonicalSectorMeasure_certificate_independent
    {d : ℕ} {ε : ℝ}
    (R₁ R₂ : HardSphere.OriginalHardSphereRegularityInput)
    (hd : 2 ≤ d) (hε : 0 < ε)
    (f₀ : OneParticleProbabilityDensity d) (N : ℕ) (t : ℝ≥0) :
    originalGrandCanonicalSectorMeasure R₁ hd hε f₀ N t =
      originalGrandCanonicalSectorMeasure R₂ hd hε f₀ N t :=
  originalEvolvedSectorMeasure_certificate_independent
    (R₁.sectorCertificate d N ε hd hε)
    (R₂.sectorCertificate d N ε hd hε) t
    (initialSectorDensity ε f₀)

/-- Each particle-number sector has the same mass at time `t` as its initial
sector law from equations (1.6)-(1.7). -/
theorem originalGrandCanonicalSectorMeasure_univ
    {d : ℕ} {ε : ℝ}
    (R : HardSphere.OriginalHardSphereRegularityInput)
    (hd : 2 ≤ d) (hε : 0 < ε)
    (f₀ : OneParticleProbabilityDensity d) (N : ℕ) (t : ℝ≥0) :
    originalGrandCanonicalSectorMeasure R hd hε f₀ N t Set.univ =
      initialSectorMeasure (N := N) ε f₀ Set.univ := by
  rw [originalGrandCanonicalSectorMeasure_eq]
  simpa [initialSectorMeasure] using
    originalEvolvedSectorMeasure_univ
      (R.sectorCertificate d N ε hd hε) t
      (measurable_initialSectorDensity f₀.measurable_toFun)
      (supportedOnNonoverlap_initialSectorDensity ε f₀)

/-- Total mass of the evolved grand-canonical law, summed over all
particle-number sectors. -/
def totalEvolvedGrandCanonicalMass {d : ℕ} {ε : ℝ}
    (R : HardSphere.OriginalHardSphereRegularityInput)
    (hd : 2 ≤ d) (hε : 0 < ε)
    (f₀ : OneParticleProbabilityDensity d) (t : ℝ≥0) : ℝ≥0∞ :=
  ∑' N : ℕ,
    originalGrandCanonicalSectorMeasure R hd hε f₀ N t Set.univ

/-- In particular, the total evolved grand-canonical mass is independent of
the selected regularity witness. -/
theorem totalEvolvedGrandCanonicalMass_certificate_independent
    {d : ℕ} {ε : ℝ}
    (R₁ R₂ : HardSphere.OriginalHardSphereRegularityInput)
    (hd : 2 ≤ d) (hε : 0 < ε)
    (f₀ : OneParticleProbabilityDensity d) (t : ℝ≥0) :
    totalEvolvedGrandCanonicalMass R₁ hd hε f₀ t =
      totalEvolvedGrandCanonicalMass R₂ hd hε f₀ t := by
  unfold totalEvolvedGrandCanonicalMass
  congr 1
  funext N
  exact congrArg (fun μ : Measure (Boltzmann.Configuration d N) => μ Set.univ)
    (originalGrandCanonicalSectorMeasure_certificate_independent
      R₁ R₂ hd hε f₀ N t)

/-- Hard-sphere evolution preserves the total grand-canonical mass exactly. -/
theorem totalEvolvedGrandCanonicalMass_eq_initial
    {d : ℕ} {ε : ℝ}
    (R : HardSphere.OriginalHardSphereRegularityInput)
    (hd : 2 ≤ d) (hε : 0 < ε)
    (f₀ : OneParticleProbabilityDensity d) (t : ℝ≥0) :
    totalEvolvedGrandCanonicalMass R hd hε f₀ t =
      totalInitialGrandCanonicalMass d ε f₀ := by
  unfold totalEvolvedGrandCanonicalMass totalInitialGrandCanonicalMass
  congr 1
  funext N
  exact originalGrandCanonicalSectorMeasure_univ R hd hε f₀ N t

/-- The evolved grand-canonical law is a probability law at every
nonnegative time. -/
theorem totalEvolvedGrandCanonicalMass_eq_one
    {d : ℕ} {ε : ℝ}
    (R : HardSphere.OriginalHardSphereRegularityInput)
    (hd : 2 ≤ d) (hε : 0 < ε)
    (f₀ : OneParticleProbabilityDensity d) (t : ℝ≥0) :
    totalEvolvedGrandCanonicalMass R hd hε f₀ t = 1 := by
  rw [totalEvolvedGrandCanonicalMass_eq_initial]
  exact totalInitialGrandCanonicalMass_eq_one hε f₀

end

end Boltzmann.Statistical
