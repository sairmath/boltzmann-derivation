module

public import Boltzmann.HardSphere.ModifiedDynamicsAEPiecewiseLiouville
public import Boltzmann.HardSphere.ContactBoundaryNull
public import Boltzmann.HardSphere.TruncatedCorrelationAEEquation49

/-!
# Equation (4.9) from the paper's support hypothesis

Locked source: arXiv:2408.07818v3, equation (4.9), printed page 36;
Proposition 4.5(2) and (4), printed page 35; equation (1.7), printed page 6;
Appendix A, printed page 187.

Equation (4.9) was proved for an initial law supported in the agreement
domain, which is the paper's domain minus the contact boundary and the two
exceptional sets.  Equation (1.7) supplies only support in the paper's
domain.

The two differ by a null set, and both transports only see their input almost
everywhere.  On the E-side that is the Liouville decomposition of Appendix A:
on each piece the flow is a volume-preserving bijection and on the exceptional
null set it is the identity, so the flow carries null sets to null sets.  On
the original side it is the measure preservation of the hard-sphere flow.

With both congruences, support in the paper's domain suffices.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open MeasureTheory
open scoped NNReal ENNReal

noncomputable section

namespace ModifiedDynamicsAERealization

variable {d N : ℕ} {epsilon : ℝ} {Pro : ModifiedGoverningProperty d N epsilon}
  {realization : ModifiedDynamicsAERealization epsilon Pro} {t : ℝ≥0}

namespace PiecewiseMeasurePreservingFlow

variable (P : realization.PiecewiseMeasurePreservingFlow t)

include P in
/-- **The nonnegative fiber sum only sees the input almost everywhere.**  A
Liouville decomposition sends null sets to null sets: on each piece the flow
is a volume-preserving bijection, and on the exceptional null set it is the
identity. -/
theorem flowOperatorENNReal_congr_ae
    {f g : Boltzmann.Configuration d N → ℝ≥0∞} (h : f =ᵐ[volume] g) :
    realization.flowOperatorENNReal t f =ᵐ[volume]
      realization.flowOperatorENNReal t g := by
  classical
  obtain ⟨S, hsubset, hmeasurable, hnull⟩ :=
    exists_measurable_superset_of_null (MeasureTheory.ae_iff.1 h)
  set bad : Set (Boltzmann.Configuration d N) :=
    realization.exceptional ∪ ⋃ i : P.Index, (P.map i).symm ⁻¹' S with hbad
  have hbadnull : volume bad = 0 := by
    refine measure_union_null realization.exceptional_null ?_
    refine measure_iUnion_null fun i => ?_
    have hpreserving : MeasurePreserving ((P.map i).symm)
        (volume : Measure (Boltzmann.Configuration d N)) volume :=
      (P.map_measurePreserving i).symm (P.map i)
    rw [hpreserving.measure_preimage hmeasurable.nullMeasurableSet]
    exact hnull
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp hbadnull] with z hz
  · refine tsum_congr fun z0 => ?_
    have hflow : realization.flowMap t z0.1 = z :=
      (ModifiedDynamicsAERealization.mem_preimageSet_iff).1 z0.2
    have hnotexc : z0.1 ∉ realization.exceptional := by
      intro hmem
      refine hz (Or.inl ?_)
      have hzeq : z0.1 = z := (realization.flowMap_of_mem t hmem).symm.trans hflow
      exact hzeq ▸ hmem
    obtain ⟨i, hi⟩ := P.piece_cover z0.1 hnotexc
    have hmap : (P.map i) z0.1 = z :=
      (P.flowMap_eq i z0.1 hi).symm.trans hflow
    have hnotS : z0.1 ∉ S := by
      intro hmemS
      apply hz
      refine Or.inr (Set.mem_iUnion.2 ⟨i, ?_⟩)
      show (P.map i).symm z ∈ S
      rw [← hmap, MeasurableEquiv.symm_apply_apply]
      exact hmemS
    by_contra hne
    exact hnotS (hsubset hne)

end PiecewiseMeasurePreservingFlow

end ModifiedDynamicsAERealization

end

end Boltzmann.HardSphere

namespace Boltzmann.Statistical

open MeasureTheory
open scoped NNReal ENNReal

/-- **The equation-(1.10) evolution only sees its input almost everywhere.**
The hard-sphere flow preserves the regular measure, so it carries null sets to
null sets. -/
theorem originalEvolvedSectorDensity_congr_ae {d N : ℕ} {epsilon bound : ℝ}
    (original : HardSphere.OriginalHardSphereFlowCertificate d N epsilon bound)
    (t : ℝ≥0) {W W' : ConfigurationDensity d N} (hW : W =ᵐ[volume] W') :
    originalEvolvedSectorDensity original t W =ᵐ[volume]
      originalEvolvedSectorDensity original t W' := by
  classical
  obtain ⟨S, hsubset, hmeasurable, hnull⟩ :=
    exists_measurable_superset_of_null (MeasureTheory.ae_iff.1 hW)
  have hregular : MeasurableSet
      (HardSphere.originalRegularSet d N epsilon original.exceptional) :=
    HardSphere.measurableSet_originalRegularSet original.exceptional_closed
  have hembedding : MeasurableEmbedding
      (Subtype.val :
        HardSphere.OriginalRegularConfiguration d N epsilon original.exceptional →
          Boltzmann.Configuration d N) :=
    MeasurableEmbedding.subtype_coe hregular
  set A : Set (HardSphere.OriginalRegularConfiguration d N epsilon original.exceptional) :=
    (original.flow t).symm ⁻¹' (Subtype.val ⁻¹' S) with hA
  have hpreimage : HardSphere.originalRegularMeasure d N epsilon original.exceptional
      (Subtype.val ⁻¹' S) = 0 := by
    show (Measure.comap Subtype.val volume) (Subtype.val ⁻¹' S) = 0
    rw [hembedding.comap_apply volume (Subtype.val ⁻¹' S)]
    exact measure_mono_null (Set.image_preimage_subset _ _) hnull
  have hAnull : HardSphere.originalRegularMeasure d N epsilon original.exceptional A = 0 := by
    have hpreserving : MeasurePreserving ((original.flow t).symm)
        (HardSphere.originalRegularMeasure d N epsilon original.exceptional)
        (HardSphere.originalRegularMeasure d N epsilon original.exceptional) :=
      (original.measurePreserving_flow t).symm (original.flow t)
    rw [hA, hpreserving.measure_preimage
      (hmeasurable.preimage measurable_subtype_coe).nullMeasurableSet]
    exact hpreimage
  have hbadnull : volume (Subtype.val '' A) = 0 := by
    rw [← hembedding.comap_apply volume A]
    exact hAnull
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp hbadnull] with z hz
  by_cases hzregular :
      z ∈ HardSphere.originalRegularSet d N epsilon original.exceptional
  · rw [originalEvolvedSectorDensity_apply_regular original t W ⟨z, hzregular⟩,
      originalEvolvedSectorDensity_apply_regular original t W' ⟨z, hzregular⟩]
    by_contra hne
    exact hz ⟨⟨z, hzregular⟩, hsubset hne, rfl⟩
  · rw [show originalEvolvedSectorDensity original t W z = 0 from
      extendFromOriginalRegular_apply_not_mem original _ hzregular,
      show originalEvolvedSectorDensity original t W' z = 0 from
      extendFromOriginalRegular_apply_not_mem original _ hzregular]

end Boltzmann.Statistical

namespace Boltzmann.HardSphere

open MeasureTheory Statistical
open scoped NNReal ENNReal

noncomputable section

namespace Definition48SectorAEDynamics

variable {d N : ℕ} {parameters : Definition48Parameters}

/-- **Equation (4.9) under the paper's support hypothesis (1.7).**  The
initial law is supported in the paper's domain; the agreement domain differs
from it by a null set, and both transports only see their input almost
everywhere. -/
theorem equation49_of_supportedOnNonoverlap
    (dynamics : Definition48SectorAEDynamics d N parameters)
    {originalBound : ℝ}
    (original : OriginalHardSphereFlowCertificate d N parameters.epsilon originalBound)
    (initial : Definition48InitialSectorDensity d N)
    (finite : dynamics.extended.FiniteCollisionHistories)
    (data : dynamics.extended.SemigroupData)
    (liouville : ∀ t : ℝ≥0, dynamics.extended.PiecewiseMeasurePreservingFlow t)
    (hsupport : SupportedOnNonoverlap parameters.epsilon initial.positive) :
    dynamics.Equation49 original initial := by
  classical
  set W : Statistical.ConfigurationDensity d N := initial.positive with hW
  set W' : Statistical.ConfigurationDensity d N :=
    fun z => if z ∈ dynamics.extended.agreementDomain original then W z else 0 with hW'
  have hsupported :
      dynamics.extended.SupportedInAgreementDomainENNReal original W' := by
    intro z hz
    simp [hW', hz]
  have hae : W =ᵐ[volume] W' := by
    filter_upwards [dynamics.extended.ae_mem_agreementDomain original
        (ne_of_gt parameters.epsilon_positive),
      measure_eq_zero_iff_ae_notMem.mp original.exceptional_null] with z hz hexceptional
    by_cases hmem : z ∈ dynamics.extended.agreementDomain original
    · simp [hW', hmem]
    · have hzero : W z = 0 := by
        by_contra hne
        exact hmem (hz ⟨by
          by_contra hoverlap
          exact hne (hsupport z hoverlap), hexceptional⟩)
      simp [hW', hmem, hzero]
  refine ⟨?_, data.flowOperatorENNReal_natCast_mul parameters.tau parameters.L W⟩
  have horiginal : Statistical.originalEvolvedSectorDensity original
      parameters.finalTime W =ᵐ[volume]
      Statistical.originalEvolvedSectorDensity original parameters.finalTime W' :=
    Statistical.originalEvolvedSectorDensity_congr_ae original parameters.finalTime hae
  have hextended : dynamics.extended.flowOperatorENNReal parameters.finalTime W' =ᵐ[volume]
      dynamics.extended.flowOperatorENNReal parameters.finalTime W :=
    ((liouville parameters.finalTime).flowOperatorENNReal_congr_ae hae).symm
  refine horiginal.trans (Filter.EventuallyEq.trans ?_ hextended)
  exact Filter.Eventually.of_forall fun z =>
    (dynamics.extended.flowOperatorENNReal_eq_originalEvolvedSectorDensity original
      finite hsupported parameters.finalTime z).symm

/-- **Equation (4.9) from the Appendix-A inputs and (1.7).**  Every premise is
supplied: Proposition 4.5(5) and (3) by the extended certificates, and the
page-187 decomposition by the Liouville input. -/
theorem equation49_ofAppendixA_ofNonoverlap
    (extendedInput : AppendixAExtendedInput d N parameters.epsilon)
    (truncation : ∀ ell : Definition48PositiveLayerIndex parameters.L,
      SemanticallyCertifiedDefinition43TruncationContext d N parameters.epsilon
        parameters.tau (parameters.Lambda ell) parameters.Gamma)
    (truncatedInput : ∀ ell : Definition48PositiveLayerIndex parameters.L,
      AppendixATruncatedInput Definition43ClusterSizeReading.particleLineCount
        (truncation ell).toDefinition43TruncationContext)
    {originalBound : ℝ}
    (original : OriginalHardSphereFlowCertificate d N parameters.epsilon originalBound)
    (initial : Definition48InitialSectorDensity d N)
    (hsupport : SupportedOnNonoverlap parameters.epsilon initial.positive) :
    (Definition48SectorAEDynamics.ofAppendixA extendedInput truncation
      truncatedInput).Equation49 original initial :=
  equation49_of_supportedOnNonoverlap _ original initial
    extendedInput.certificates.finiteCollisionHistories
    extendedInput.certificates.semigroupData extendedInput.liouville hsupport

end Definition48SectorAEDynamics

end

end Boltzmann.HardSphere
