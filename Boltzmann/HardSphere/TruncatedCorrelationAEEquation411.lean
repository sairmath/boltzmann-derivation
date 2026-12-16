module

public import Boltzmann.HardSphere.TruncatedCorrelationAE

/-!
# Proposition 4.7 and equations (4.10)-(4.12) on almost-everywhere realizations

Locked source: arXiv:2408.07818v3, Proposition 4.7 and equations (4.7)-(4.8),
printed page 36; Section 4.3, equations (4.10)-(4.12) and (4.14)-(4.15),
printed pages 37-38.

This continues the restatement of Section 4 on the repaired carrier.  The
supported-input flow-operator identity and equation (4.7) are derived from
the almost-everywhere Proposition-4.7 claim exactly as in the total case:
both fiber sums are rewritten as ambient sums, on the truncated domain the
fiber indicators agree by flow coincidence, and off it both summands vanish.
Equations (4.10)-(4.12) and (4.14)-(4.15) are then stated on
`Definition48SectorAEDynamics`, and the almost-everywhere claim implies the
equation-(4.11) claim for every layer, conditional on the same error-domain
integrability the total version carries.

Not claimed: no realization is constructed, and Propositions 4.5 and 4.7 are
not proved.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open MeasureTheory ModifiedDynamicsAERealization
open scoped NNReal ENNReal

noncomputable section

/-! ## Support and restriction on the repaired context -/

namespace Definition46AEContext

variable {d N : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}

/-- `f` vanishes off the truncated domain. -/
def SupportedInTruncatedDomain
    (context : Definition46AEContext d N epsilon tau Lambda Gamma)
    {E : Type*} [Zero E] (f : Boltzmann.Configuration d N → E) : Prop :=
  ∀ z0 : Boltzmann.Configuration d N, z0 ∉ context.truncatedDomain → f z0 = 0

/-- Multiplication by `1_{D_N^(Lambda,Gamma)}`. -/
noncomputable def truncatedDomainRestriction
    (context : Definition46AEContext d N epsilon tau Lambda Gamma)
    {E : Type*} [Zero E] (f : Boltzmann.Configuration d N → E) :
    Boltzmann.Configuration d N → E :=
  context.truncatedDomain.indicator f

theorem truncatedDomainRestriction_supported
    (context : Definition46AEContext d N epsilon tau Lambda Gamma)
    {E : Type*} [Zero E] (f : Boltzmann.Configuration d N → E) :
    context.SupportedInTruncatedDomain (context.truncatedDomainRestriction f) :=
  fun _ hnotMem => Set.indicator_of_notMem hnotMem f

/-- Multiplication by `1_{E_N^(Lambda,Gamma)}`. -/
noncomputable def errorDomainRestriction
    (context : Definition46AEContext d N epsilon tau Lambda Gamma)
    (f : Boltzmann.Configuration d N → ℝ) : Boltzmann.Configuration d N → ℝ :=
  context.errorDomain.indicator f

/-- The pointwise density form of equation (4.10): `1_D f + 1_E f = f`. -/
theorem domain_partition
    (context : Definition46AEContext d N epsilon tau Lambda Gamma)
    (f : Boltzmann.Configuration d N → ℝ) (z : Boltzmann.Configuration d N) :
    context.truncatedDomainRestriction f z + context.errorDomainRestriction f z = f z := by
  classical
  by_cases h : z ∈ context.truncatedDomain
  · have herror : z ∉ context.errorDomain := by simpa [errorDomain] using h
    simp [truncatedDomainRestriction, errorDomainRestriction, h, herror]
  · have herror : z ∈ context.errorDomain := by simpa [errorDomain] using h
    simp [truncatedDomainRestriction, errorDomainRestriction, h, herror]

end Definition46AEContext

/-! ## Proposition 4.7's flow-operator consequences -/

section Proposition47

variable {d N : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
  (context : Definition46AEContext d N epsilon tau Lambda Gamma)
  (truncatedRealization : Definition43TruncatedDynamicsAERealization
    .particleLineCount context.truncation.toDefinition43TruncationContext)

/-- Proposition 4.7's supported-input flow-operator identity on the repaired
carriers. -/
theorem proposition47AE_flowOperator_eq_of_supported
    (claim : Proposition47AEClaim context truncatedRealization)
    (t : ℝ≥0) (ht : t ∈ Set.Icc 0 tau)
    {E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    (f : Boltzmann.Configuration d N → E)
    (supported : context.SupportedInTruncatedDomain f)
    (truncatedSummable : truncatedRealization.FiberSummable t f)
    (extendedSummable : context.extendedRealization.FiberSummable t f) :
    truncatedRealization.flowOperator t f truncatedSummable =
      context.extendedRealization.flowOperator t f extendedSummable := by
  funext z
  rw [flowOperator_eq_tsum, flowOperator_eq_tsum, tsum_subtype, tsum_subtype]
  apply tsum_congr
  intro z0
  by_cases hdomain : z0 ∈ context.truncatedDomain
  · have hflow := claim z0 hdomain t ht
    by_cases htruncated : truncatedRealization.flowMap t z0 = z
    · have hextended : context.extendedRealization.flowMap t z0 = z := by
        rw [← hflow]
        exact htruncated
      have htruncatedMem : z0 ∈ truncatedRealization.preimageSet t z := htruncated
      have hextendedMem : z0 ∈ context.extendedRealization.preimageSet t z := hextended
      rw [Set.indicator_of_mem htruncatedMem, Set.indicator_of_mem hextendedMem]
    · have hextended : context.extendedRealization.flowMap t z0 ≠ z := by
        intro heq
        apply htruncated
        rw [hflow]
        exact heq
      have htruncatedMem : z0 ∉ truncatedRealization.preimageSet t z := htruncated
      have hextendedMem : z0 ∉ context.extendedRealization.preimageSet t z := hextended
      rw [Set.indicator_of_notMem htruncatedMem, Set.indicator_of_notMem hextendedMem]
  · have hf : f z0 = 0 := supported z0 hdomain
    by_cases htruncated : truncatedRealization.flowMap t z0 = z
    · have htruncatedMem : z0 ∈ truncatedRealization.preimageSet t z := htruncated
      rw [Set.indicator_of_mem htruncatedMem, hf]
      by_cases hextended : context.extendedRealization.flowMap t z0 = z
      · have hextendedMem : z0 ∈ context.extendedRealization.preimageSet t z := hextended
        rw [Set.indicator_of_mem hextendedMem, hf]
      · have hextendedMem : z0 ∉ context.extendedRealization.preimageSet t z := hextended
        rw [Set.indicator_of_notMem hextendedMem]
    · have htruncatedMem : z0 ∉ truncatedRealization.preimageSet t z := htruncated
      rw [Set.indicator_of_notMem htruncatedMem]
      by_cases hextended : context.extendedRealization.flowMap t z0 = z
      · have hextendedMem : z0 ∈ context.extendedRealization.preimageSet t z := hextended
        rw [Set.indicator_of_mem hextendedMem, hf]
      · have hextendedMem : z0 ∉ context.extendedRealization.preimageSet t z := hextended
        rw [Set.indicator_of_notMem hextendedMem]

/-- Equation (4.7) on the repaired carriers. -/
theorem proposition47AE_equation47
    (claim : Proposition47AEClaim context truncatedRealization)
    (t : ℝ≥0) (ht : t ∈ Set.Icc 0 tau)
    {E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    (f : Boltzmann.Configuration d N → E)
    (truncatedSummable : truncatedRealization.FiberSummable t
      (context.truncatedDomainRestriction f))
    (extendedSummable : context.extendedRealization.FiberSummable t
      (context.truncatedDomainRestriction f)) :
    truncatedRealization.flowOperator t (context.truncatedDomainRestriction f)
        truncatedSummable =
      context.extendedRealization.flowOperator t (context.truncatedDomainRestriction f)
        extendedSummable :=
  proposition47AE_flowOperator_eq_of_supported context truncatedRealization claim t ht
    (context.truncatedDomainRestriction f) (context.truncatedDomainRestriction_supported f)
    truncatedSummable extendedSummable

end Proposition47

/-! ## Equations (4.14)-(4.15) and (4.10)-(4.12) on the repaired sector dynamics -/

namespace Definition48SectorAEDynamics

variable {d N : ℕ} {parameters : Definition48Parameters}

/-- Equation (4.14), in its canonical nonnegative form. -/
def truncatedPositiveSectorDensity (dynamics : Definition48SectorAEDynamics d N parameters)
    (initial : Definition48InitialSectorDensity d N)
    (ell : Definition48LayerIndex parameters.L) : Statistical.ConfigurationDensity d N :=
  definition48ApplyOrderedLayers dynamics.truncatedPositiveTransport ell initial.positive

/-- The integrable signed realization of the ordered product in (4.14). -/
def truncatedSignedSectorDensity (dynamics : Definition48SectorAEDynamics d N parameters)
    (initial : Definition48InitialSectorDensity d N)
    (ell : Definition48LayerIndex parameters.L) : Definition48IntegrableSectorDensity d N :=
  definition48ApplyOrderedLayers dynamics.truncatedTransport ell initial.signed

/-- Equation (4.15): the final truncated density is the layer-`L` density. -/
def truncatedPositiveFinalSectorDensity
    (dynamics : Definition48SectorAEDynamics d N parameters)
    (initial : Definition48InitialSectorDensity d N) : Statistical.ConfigurationDensity d N :=
  dynamics.truncatedPositiveSectorDensity initial parameters.terminalLayer

/-- Every power of the E-transport is additive on integrable signed
densities. -/
theorem iterateExtendedTransport_add (dynamics : Definition48SectorAEDynamics d N parameters)
    (n : ℕ) (first second : Definition48IntegrableSectorDensity d N) :
    definition48IterateOperator dynamics.extendedTransport n
        (definition48DensityAdd first second) =
      definition48DensityAdd
        (definition48IterateOperator dynamics.extendedTransport n first)
        (definition48IterateOperator dynamics.extendedTransport n second) := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [definition48IterateOperator_succ]
      rw [ih]
      exact definition48AEModifiedTransport_add dynamics.extended
        dynamics.extended_preserves_integral parameters.tau
        (definition48IterateOperator dynamics.extendedTransport n first)
        (definition48IterateOperator dynamics.extendedTransport n second)

/-- Multiplication by the layer error-domain indicator. -/
def errorDomainRestriction (dynamics : Definition48SectorAEDynamics d N parameters)
    (ell : Definition48PositiveLayerIndex parameters.L)
    (density : Boltzmann.Configuration d N → ℝ) : Boltzmann.Configuration d N → ℝ :=
  (dynamics.domainContext ell).errorDomainRestriction density

/-- Integrability of one error-domain restriction, an explicit analytic
input as in the total version. -/
structure ErrorRestrictionIntegrability (dynamics : Definition48SectorAEDynamics d N parameters)
    (ell : Definition48PositiveLayerIndex parameters.L)
    (density : Definition48IntegrableSectorDensity d N) : Prop where
  integrable : Integrable (dynamics.errorDomainRestriction ell density)

/-- The error-domain restriction as an integrable signed density. -/
def errorRestrictedDensity (dynamics : Definition48SectorAEDynamics d N parameters)
    (ell : Definition48PositiveLayerIndex parameters.L)
    (density : Definition48IntegrableSectorDensity d N)
    (analytic : dynamics.ErrorRestrictionIntegrability ell density) :
    Definition48IntegrableSectorDensity d N where
  toFun := dynamics.errorDomainRestriction ell density
  integrable := analytic.integrable

/-- The complementary truncated-domain restriction is integrable. -/
def truncatedRestrictedDensity (dynamics : Definition48SectorAEDynamics d N parameters)
    (ell : Definition48PositiveLayerIndex parameters.L)
    (density : Definition48IntegrableSectorDensity d N)
    (analytic : dynamics.ErrorRestrictionIntegrability ell density) :
    Definition48IntegrableSectorDensity d N where
  toFun := (dynamics.domainContext ell).truncatedDomainRestriction density
  integrable := by
    have hsub : Integrable (fun z => density z -
        (dynamics.domainContext ell).errorDomainRestriction density z) :=
      density.integrable.sub analytic.integrable
    apply hsub.congr
    filter_upwards [] with z
    linarith [(dynamics.domainContext ell).domain_partition density z]

/-- Equation (4.12): `S_(ell,N)^err(tau) = (S_N^E(tau) - S_N^ell(tau)) o 1_(E_N^ell)`. -/
def errorTransport (dynamics : Definition48SectorAEDynamics d N parameters)
    (ell : Definition48PositiveLayerIndex parameters.L)
    (density : Definition48IntegrableSectorDensity d N)
    (analytic : dynamics.ErrorRestrictionIntegrability ell density) :
    Definition48IntegrableSectorDensity d N :=
  let restricted := dynamics.errorRestrictedDensity ell density analytic
  definition48DensitySub (dynamics.extendedTransport restricted)
    (dynamics.truncatedTransport ell restricted)

/-- Equation (4.11) as a claim for one layer. -/
def Equation411Claim (dynamics : Definition48SectorAEDynamics d N parameters)
    (ell : Definition48PositiveLayerIndex parameters.L) : Prop :=
  ∀ (density : Definition48IntegrableSectorDensity d N)
    (analytic : dynamics.ErrorRestrictionIntegrability ell density),
    dynamics.extendedTransport density =
      definition48DensityAdd (dynamics.truncatedTransport ell density)
        (dynamics.errorTransport ell density analytic)

/-- **Proposition 4.7 implies equation (4.11)** for one layer on the
repaired carriers, conditional on the error-domain integrability. -/
theorem equation411Claim_of_proposition47AE
    (dynamics : Definition48SectorAEDynamics d N parameters)
    (ell : Definition48PositiveLayerIndex parameters.L)
    (comparison : Proposition47AEClaim (dynamics.domainContext ell) (dynamics.truncated ell)) :
    dynamics.Equation411Claim ell := by
  intro density analytic
  let errorRestricted := dynamics.errorRestrictedDensity ell density analytic
  let truncatedRestricted := dynamics.truncatedRestrictedDensity ell density analytic
  have hpartition : definition48DensityAdd truncatedRestricted errorRestricted = density := by
    apply Definition48IntegrableSectorDensity.ext
    intro z
    exact (dynamics.domainContext ell).domain_partition density z
  have hextendedAdd :
      dynamics.extendedTransport (definition48DensityAdd truncatedRestricted errorRestricted) =
        definition48DensityAdd (dynamics.extendedTransport truncatedRestricted)
          (dynamics.extendedTransport errorRestricted) :=
    definition48AEModifiedTransport_add dynamics.extended
      dynamics.extended_preserves_integral parameters.tau truncatedRestricted errorRestricted
  have htruncatedAdd :
      dynamics.truncatedTransport ell
          (definition48DensityAdd truncatedRestricted errorRestricted) =
        definition48DensityAdd (dynamics.truncatedTransport ell truncatedRestricted)
          (dynamics.truncatedTransport ell errorRestricted) :=
    definition48AEModifiedTransport_add (dynamics.truncated ell)
      (dynamics.truncated_preserves_integral ell) parameters.tau truncatedRestricted
      errorRestricted
  let truncatedWitness := dynamics.truncated_preserves_integral ell parameters.tau
    truncatedRestricted.toFun truncatedRestricted.integrable
  let extendedWitness := dynamics.extended_preserves_integral parameters.tau
    truncatedRestricted.toFun truncatedRestricted.integrable
  have hrestrictedFunctions := proposition47AE_equation47 (dynamics.domainContext ell)
    (dynamics.truncated ell) comparison parameters.tau ⟨bot_le, le_rfl⟩ density.toFun
    truncatedWitness.fiberSummable extendedWitness.fiberSummable
  have hrestricted :
      dynamics.truncatedTransport ell truncatedRestricted =
        dynamics.extendedTransport truncatedRestricted := by
    apply Definition48IntegrableSectorDensity.ext
    intro z
    exact congrFun hrestrictedFunctions z
  calc
    dynamics.extendedTransport density =
        dynamics.extendedTransport (definition48DensityAdd truncatedRestricted errorRestricted) := by
      rw [hpartition]
    _ = definition48DensityAdd (dynamics.extendedTransport truncatedRestricted)
          (dynamics.extendedTransport errorRestricted) := hextendedAdd
    _ = definition48DensityAdd (dynamics.truncatedTransport ell truncatedRestricted)
          (dynamics.extendedTransport errorRestricted) := by
      rw [hrestricted]
    _ = definition48DensityAdd
          (definition48DensityAdd (dynamics.truncatedTransport ell truncatedRestricted)
            (dynamics.truncatedTransport ell errorRestricted))
          (definition48DensitySub (dynamics.extendedTransport errorRestricted)
            (dynamics.truncatedTransport ell errorRestricted)) := by
      apply Definition48IntegrableSectorDensity.ext
      intro z
      simp only [definition48DensityAdd_apply, definition48DensitySub_apply]
      ring
    _ = definition48DensityAdd
          (dynamics.truncatedTransport ell
            (definition48DensityAdd truncatedRestricted errorRestricted))
          (dynamics.errorTransport ell density analytic) := by
      rw [htruncatedAdd]
      rfl
    _ = definition48DensityAdd (dynamics.truncatedTransport ell density)
          (dynamics.errorTransport ell density analytic) := by
      rw [hpartition]

end Definition48SectorAEDynamics

end

end Boltzmann.HardSphere
