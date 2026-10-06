module

public import Boltzmann.HardSphere.TruncatedCorrelationAEEquation413
public import Boltzmann.HardSphere.ModifiedDynamicsAESemigroup
public import Boltzmann.HardSphere.ExtendedDynamicsAEOriginalAgreement
public import Boltzmann.HardSphere.Proposition45AppendixAInputs

/-!
# Equation (4.9): the initial law transported to the final time

Locked source: arXiv:2408.07818v3, equation (4.9) and the paragraph before
it, printed page 36; Proposition 4.5(2), (3) and (5), printed page 35;
equations (1.7) and (1.10), printed pages 6 and 8.

The paper derives (4.9) from two parts of Proposition 4.5.  The semigroup
property (3) gives `S^E_N(t_fin) = (S^E_N(tau))^L`, since `t_fin = L tau`.
Part (2) gives `S_N(t_fin) W_{0,N} = S^E_N(t_fin) W_{0,N}`, because `W_{0,N}`
is supported in `D_N` by (1.7).

Both parts are available on the almost-everywhere records.  The transport law
of (4.3) was proved for real inputs under finite fibers; on nonnegative
densities no fiber finiteness is needed, because the extended-nonnegative
fiber sum always converges, so this file proves it there from the semigroup
data alone and iterates it.  The comparison with the original dynamics was
proved for real inputs supported in the agreement domain; this file proves
the same statement for nonnegative densities.

Equation (4.9) then follows, and its two premises are exactly what the
Appendix-A extended certificates carry.

The support premise is the agreement domain, which is the paper's `D_N` minus
the contact boundary and the two exceptional sets.  The passage from `D_N`
support to agreement-domain support is not made here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open MeasureTheory Statistical
open scoped NNReal ENNReal BigOperators

noncomputable section

namespace ModifiedDynamicsAERealization

variable {d N : ℕ} {epsilon : ℝ} {Pro : ModifiedGoverningProperty d N epsilon}
  {realization : ModifiedDynamicsAERealization epsilon Pro}

namespace SemigroupData

variable (data : realization.SemigroupData)

include data in
/-- **The E-transport law of (4.3) on nonnegative densities.**  No fiber
finiteness is needed: the extended-nonnegative fiber sum always converges. -/
theorem flowOperatorENNReal_add (t s : ℝ≥0)
    (f : Boltzmann.Configuration d N → ℝ≥0∞) (z : Boltzmann.Configuration d N) :
    realization.flowOperatorENNReal (t + s) f z =
      realization.flowOperatorENNReal t (realization.flowOperatorENNReal s f) z := by
  show (∑' z0 : realization.Preimage (t + s) z, f z0.1) = _
  calc (∑' z0 : realization.Preimage (t + s) z, f z0.1)
      = ∑' p : Σ z1 : realization.Preimage t z, realization.Preimage s z1.1,
          f p.2.1 :=
        (data.preimageSigmaEquiv t s z).tsum_eq (fun p => f p.2.1)
    _ = ∑' z1 : realization.Preimage t z, ∑' z0 : realization.Preimage s z1.1, f z0.1 :=
        ENNReal.tsum_sigma' _

/-- At time zero the fiber above `z` is the single point `z`. -/
theorem flowOperatorENNReal_zero (realization : ModifiedDynamicsAERealization epsilon Pro)
    (f : Boltzmann.Configuration d N → ℝ≥0∞) :
    realization.flowOperatorENNReal 0 f = f := by
  funext z
  show (∑' z0 : realization.Preimage 0 z, f z0.1) = f z
  have hz : realization.flowMap 0 z = z := realization.flowMap_zero z
  refine (tsum_eq_single (⟨z, hz⟩ : realization.Preimage 0 z) ?_).trans rfl
  intro other hne
  have hother : realization.flowMap 0 other.1 = z :=
    (ModifiedDynamicsAERealization.mem_preimageSet_iff).1 other.2
  exact absurd (Subtype.ext ((realization.flowMap_zero other.1).symm.trans hother)) hne

include data in
/-- Iterating the transport of one step: `S(n tau) = S(tau)^n`. -/
theorem flowOperatorENNReal_natCast_mul (tau : ℝ≥0) (n : ℕ)
    (f : Boltzmann.Configuration d N → ℝ≥0∞) :
    realization.flowOperatorENNReal ((n : ℝ≥0) * tau) f =
      definition48IterateOperator (realization.flowOperatorENNReal tau) n f := by
  induction n generalizing f with
  | zero => simpa using flowOperatorENNReal_zero realization f
  | succ n ih =>
      funext z
      have hstep : ((n + 1 : ℕ) : ℝ≥0) * tau = tau + (n : ℝ≥0) * tau := by
        push_cast
        ring
      rw [hstep, data.flowOperatorENNReal_add tau ((n : ℝ≥0) * tau) f z, ih f]
      rfl

end SemigroupData

end ModifiedDynamicsAERealization

namespace ExtendedDynamicsAERealization

variable {d N : ℕ} {epsilon bound : ℝ}
  (realization : ExtendedDynamicsAERealization d N epsilon)
  (original : OriginalHardSphereFlowCertificate d N epsilon bound)

/-- Nonnegative densities supported in the agreement domain. -/
def SupportedInAgreementDomainENNReal (f : Boltzmann.Configuration d N → ℝ≥0∞) : Prop :=
  ∀ z0, z0 ∉ realization.agreementDomain original → f z0 = 0

/-- **The transport half of Proposition 4.5(2) on nonnegative densities.**
For an input supported in the agreement domain the extended-nonnegative fiber
sum of (3.4) is the equation-(1.10) original evolution. -/
theorem flowOperatorENNReal_eq_originalEvolvedSectorDensity
    (finite : realization.FiniteCollisionHistories)
    {f : Boltzmann.Configuration d N → ℝ≥0∞}
    (hf : realization.SupportedInAgreementDomainENNReal original f) (t : ℝ≥0)
    (z : Boltzmann.Configuration d N) :
    realization.flowOperatorENNReal t f z =
      Statistical.originalEvolvedSectorDensity original t f z := by
  show (∑' z0 : realization.Preimage t z, f z0.1) = _
  by_cases hz : z ∈ originalRegularSet d N epsilon original.exceptional
  · rw [show Statistical.originalEvolvedSectorDensity original t f z =
        f (originalPreimage original t ⟨z, hz⟩) from
      Statistical.originalEvolvedSectorDensity_apply_regular original t f ⟨z, hz⟩]
    by_cases hmem : originalPreimage original t ⟨z, hz⟩ ∈
        realization.agreementDomain original
    · have hpre : realization.flowMap t (originalPreimage original t ⟨z, hz⟩) = z :=
        realization.flowMap_originalPreimage original finite t ⟨z, hz⟩ hmem
      have hb : ∀ other : realization.Preimage t z,
          other ≠ (⟨originalPreimage original t ⟨z, hz⟩, hpre⟩ :
            realization.Preimage t z) → f other.1 = 0 := by
        intro other hne
        by_contra hvalue
        apply hne
        apply Subtype.ext
        have hother : other.1 ∈ realization.agreementDomain original := by
          by_contra hnot
          exact hvalue (hf _ hnot)
        exact realization.eq_originalPreimage_of_mem original finite t ⟨z, hz⟩ hother
          ((ModifiedDynamicsAERealization.mem_preimageSet_iff).1 other.2)
      rw [tsum_eq_single (⟨originalPreimage original t ⟨z, hz⟩, hpre⟩ :
        realization.Preimage t z) hb]
    · have hzero : ∀ z0 : realization.Preimage t z, f z0.1 = 0 := by
        intro z0
        by_contra hvalue
        have hz0mem : z0.1 ∈ realization.agreementDomain original := by
          by_contra hnot
          exact hvalue (hf _ hnot)
        exact hmem (realization.eq_originalPreimage_of_mem original finite t ⟨z, hz⟩ hz0mem
          ((ModifiedDynamicsAERealization.mem_preimageSet_iff).1 z0.2) ▸ hz0mem)
      rw [tsum_congr hzero, tsum_zero]
      exact (hf _ hmem).symm
  · rw [show Statistical.originalEvolvedSectorDensity original t f z = 0 from
      Statistical.extendFromOriginalRegular_apply_not_mem original _ hz]
    refine (tsum_congr fun z0 => ?_).trans tsum_zero
    exact hf _ (realization.notMem_agreementDomain_of_flowMap_eq original finite t hz
      ((ModifiedDynamicsAERealization.mem_preimageSet_iff).1 z0.2))

end ExtendedDynamicsAERealization

namespace Definition48SectorAEDynamics

variable {d N : ℕ} {parameters : Definition48Parameters}

/-- **Equation (4.9).**  The initial law is supported in the agreement domain,
so its original evolution to the final time is the E-transport there, and the
E-transport to the final time is the `L`-fold iterate of the one-step
E-transport. -/
theorem equation49_of_supported
    (dynamics : Definition48SectorAEDynamics d N parameters)
    {originalBound : ℝ}
    (original : OriginalHardSphereFlowCertificate d N parameters.epsilon originalBound)
    (initial : Definition48InitialSectorDensity d N)
    (finite : dynamics.extended.FiniteCollisionHistories)
    (data : dynamics.extended.SemigroupData)
    (hsupp : dynamics.extended.SupportedInAgreementDomainENNReal original
      initial.positive) :
    dynamics.Equation49 original initial := by
  refine ⟨Filter.Eventually.of_forall fun z => ?_, ?_⟩
  · exact (dynamics.extended.flowOperatorENNReal_eq_originalEvolvedSectorDensity
      original finite hsupp parameters.finalTime z).symm
  · exact data.flowOperatorENNReal_natCast_mul parameters.tau parameters.L initial.positive

/-- **Equation (4.9) from the Appendix-A inputs.**  Both premises of the
previous theorem are supplied by the extended certificates: Proposition 4.5(5)
gives the finite collision histories and Proposition 4.5(3) the semigroup
data. -/
theorem equation49_ofAppendixA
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
    (hsupp : extendedInput.certificates.realization.SupportedInAgreementDomainENNReal
      original initial.positive) :
    (Definition48SectorAEDynamics.ofAppendixA extendedInput truncation
      truncatedInput).Equation49 original initial :=
  equation49_of_supported _ original initial
    extendedInput.certificates.finiteCollisionHistories
    extendedInput.certificates.semigroupData hsupp

end Definition48SectorAEDynamics

end

end Boltzmann.HardSphere
