module

public import Boltzmann.Molecule.BareModifiedFiniteHistoryNullImage
public import Boltzmann.Molecule.PhysicalCollisionWordIncidence
public import Boltzmann.HardSphere.TruncatedCorrelationAEEquation49Support

/-!
# E-only equation (4.9) from actual finite histories and support (1.7)

Source: arXiv:2408.07818v3, (1.7), (1.10), Proposition 4.5(2),(3),(5),
and (4.9), printed pp.6,8,35--36.

The input-AE congruence of literal modified-flow fiber sums follows from
the already proved forward-null property of finite actual collision words.
It does NOT require the separate Appendix-A Liouville decomposition.

The E-only source statement of (4.9) is then proved on guarded E
realizations without any T realization, history reduction oracle, or
Definition48SectorAEDynamics package. The Appendix-A certificate corollary
uses the EXISTING semigroupData theorem: certificate time shift is proved,
and uniqueness/forward invariance are the explicit external Alexander
certificate fields. No semigroup or operator conclusion is a new axiom.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.ModifiedDynamicsAERealization

open Boltzmann.Molecule MeasureTheory Set
open scoped NNReal ENNReal
noncomputable section

variable {d N : ℕ} {epsilon : ℝ} {Pro : ModifiedGoverningProperty d N epsilon}
  (realization : ModifiedDynamicsAERealization epsilon Pro)
  (dimensionPositive : 0 < d) (diameterPositive : 0 < epsilon)
  (query : ℝ≥0)
  (finiteHistory : ∀ initial (outside : initial ∉ realization.exceptional),
    (collisionTimesUpTo epsilon (realization.certificate initial outside).trajectory query).Finite)

include dimensionPositive diameterPositive finiteHistory

/-- Equality almost everywhere of inputs gives equality almost everywhere
of their literal physical fiber sums, by excluding the ACTUAL null image
of the input disagreement set. No convergence or Liouville premise. -/
theorem section4_rawFiberSum_congr_ae_of_finiteCollisions
    {E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    {density other : Configuration d N → E} (agree : density =ᵐ[volume] other) :
    ∀ᵐ output : Configuration d N ∂volume,
      (∑' initial : realization.Preimage query output, density initial.1) =
        ∑' initial : realization.Preimage query output, other initial.1 := by
  let raw := physicalCollisionWordRawIncidence
    ([] : List {pair : Fin N × Fin N // pair.1 ≠ pair.2})
  let bad : Set (Configuration d N) := {initial | density initial ≠ other initial}
  have badNull : volume bad = 0 := MeasureTheory.ae_iff.mp agree
  have imageNull := realization.volume_flowMap_image_eq_zero_of_finiteCollisions
    (M := raw) dimensionPositive diameterPositive query finiteHistory bad badNull
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp imageNull] with output outside
  apply tsum_congr
  intro initial
  by_contra different
  apply outside
  exact ⟨initial.1, different, initial.2⟩

/-- Actual nonnegative transports only see input AE classes under finite
selected histories; this is derived from collision words, not assumed. -/
theorem section4_flowOperatorENNReal_congr_ae_of_finiteCollisions
    {density other : Configuration d N → ℝ≥0∞} (agree : density =ᵐ[volume] other) :
    realization.flowOperatorENNReal query density =ᵐ[volume]
      realization.flowOperatorENNReal query other :=
  realization.section4_rawFiberSum_congr_ae_of_finiteCollisions
    dimensionPositive diameterPositive query finiteHistory agree

/-- The signed/general actual operators have the same input-AE
congruence, with their genuine existing summability witnesses displayed. -/
theorem section4_flowOperator_congr_ae_of_finiteCollisions
    {E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    {density other : Configuration d N → E} (agree : density =ᵐ[volume] other)
    (densitySummable : realization.FiberSummable query density)
    (otherSummable : realization.FiberSummable query other) :
    realization.flowOperator query density densitySummable =ᵐ[volume]
      realization.flowOperator query other otherSummable :=
  realization.section4_rawFiberSum_congr_ae_of_finiteCollisions
    dimensionPositive diameterPositive query finiteHistory agree

end
end Boltzmann.HardSphere.ModifiedDynamicsAERealization

namespace Boltzmann.HardSphere.ExtendedDynamicsAERealization

open MeasureTheory Statistical
open scoped NNReal ENNReal
noncomputable section

variable {d N : ℕ} {epsilon bound : ℝ}
  (extended : ExtendedDynamicsAERealization d N epsilon)
  (dimensionPositive : 0 < d) (diameterPositive : 0 < epsilon)
  (original : OriginalHardSphereFlowCertificate d N epsilon bound)
  (finite : extended.FiniteCollisionHistories)

include dimensionPositive diameterPositive finite

/-- The original evolution (1.10) equals the actual E-transport under
exactly the nonoverlap support (1.7), modulo an OUTPUT null set. No T data,
reduction oracle or Liouville decomposition occurs in the hypotheses. -/
theorem section4_originalDensity_eq_extended_of_supportedOnNonoverlap
    (density : ConfigurationDensity d N)
    (supported : SupportedOnNonoverlap epsilon density) (query : ℝ≥0) :
    originalEvolvedSectorDensity original query density =ᵐ[volume]
      extended.flowOperatorENNReal query density := by
  classical
  let restricted : ConfigurationDensity d N :=
    fun initial => if initial ∈ extended.agreementDomain original then density initial else 0
  have restrictedSupported : extended.SupportedInAgreementDomainENNReal original restricted := by
    intro initial outside
    simp only [restricted, ite_eq_right outside]
  have agree : density =ᵐ[volume] restricted := by
    filter_upwards [extended.ae_mem_agreementDomain original (ne_of_gt diameterPositive),
      measure_eq_zero_iff_ae_notMem.mp original.exceptional_null]
      with initial good outsideOriginal
    by_cases member : initial ∈ extended.agreementDomain original
    · simp only [restricted, ite_eq_left member]
    · have valueZero : density initial = 0 := by
        by_contra nonzero
        apply member
        apply good
        exact ⟨by
          by_contra overlap
          exact nonzero (supported initial overlap), outsideOriginal⟩
      simp only [restricted, ite_eq_right member, valueZero]
  have originalAgree := Statistical.originalEvolvedSectorDensity_congr_ae original query agree
  have extendedAgree := extended.section4_flowOperatorENNReal_congr_ae_of_finiteCollisions
    dimensionPositive diameterPositive query (fun initial outside => finite initial outside query) agree
  have middle : originalEvolvedSectorDensity original query restricted =ᵐ[volume]
      extended.flowOperatorENNReal query restricted :=
    Filter.Eventually.of_forall fun output =>
      (extended.flowOperatorENNReal_eq_originalEvolvedSectorDensity
        original finite restrictedSupported query output).symm
  exact originalAgree.trans (middle.trans extendedAgree.symm)

/-- Original (4.9), with its actual original/E density equality and exact
L-fold one-step E transport, stated without the unrelated T/oracle record. -/
theorem section4_equation49_of_supportedOnNonoverlap
    (data : extended.SemigroupData) (tau : ℝ≥0) (layers : ℕ)
    (density : ConfigurationDensity d N)
    (supported : SupportedOnNonoverlap epsilon density) :
    (originalEvolvedSectorDensity original ((layers : ℝ≥0) * tau) density =ᵐ[volume]
      extended.flowOperatorENNReal ((layers : ℝ≥0) * tau) density) ∧
    extended.flowOperatorENNReal ((layers : ℝ≥0) * tau) density =
      definition48IterateOperator (extended.flowOperatorENNReal tau) layers density :=
  ⟨extended.section4_originalDensity_eq_extended_of_supportedOnNonoverlap
    dimensionPositive diameterPositive original finite density supported _,
    data.flowOperatorENNReal_natCast_mul tau layers density⟩

end
end Boltzmann.HardSphere.ExtendedDynamicsAERealization

namespace Boltzmann.HardSphere.AppendixAExtendedCertificates

open MeasureTheory Statistical
open scoped NNReal ENNReal
noncomputable section

/-- Equation (4.9) from only the existing Alexander E certificates and
the paper's (1.7) support. Semigroup data are derived by certificate shift,
uniqueness and invariant good sets, not assumed as the desired conclusion.
The separate Liouville piece decomposition is not needed here. -/
theorem section4_equation49_of_supportedOnNonoverlap
    {d N : ℕ} {epsilon bound : ℝ}
    (certificates : AppendixAExtendedCertificates d N epsilon)
    (dimensionPositive : 0 < d) (diameterPositive : 0 < epsilon)
    (original : OriginalHardSphereFlowCertificate d N epsilon bound)
    (tau : ℝ≥0) (layers : ℕ)
    (density : ConfigurationDensity d N)
    (supported : SupportedOnNonoverlap epsilon density) :
    (originalEvolvedSectorDensity original ((layers : ℝ≥0) * tau) density =ᵐ[volume]
      certificates.realization.flowOperatorENNReal ((layers : ℝ≥0) * tau) density) ∧
    certificates.realization.flowOperatorENNReal ((layers : ℝ≥0) * tau) density =
      definition48IterateOperator (certificates.realization.flowOperatorENNReal tau) layers density :=
  ExtendedDynamicsAERealization.section4_equation49_of_supportedOnNonoverlap
    certificates.realization dimensionPositive diameterPositive original
    certificates.finiteCollisionHistories certificates.semigroupData tau layers density supported

end
end Boltzmann.HardSphere.AppendixAExtendedCertificates

