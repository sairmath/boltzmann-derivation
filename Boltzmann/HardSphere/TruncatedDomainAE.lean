module

public import Boltzmann.HardSphere.TruncatedCorrelation
public import Boltzmann.HardSphere.ModifiedDynamicsAEFlow

/-!
# Definitions 4.6 and 4.8 on almost-everywhere realizations

Locked source: arXiv:2408.07818v3, Definition 4.1, printed page 34;
Proposition 4.5(1), printed page 35; Definition 4.6 and equations
(4.5)-(4.6), Proposition 4.7, printed pages 35-36; Definition 4.8 and
Section 4.3, printed pages 37-39.

Proposition 4.5(1) provides the E- and T-dynamics for almost every initial
configuration.  `Definition46Context` and `Definition48SectorDynamics` store
total realizations, which select a certificate at every initial
configuration; for the E-dynamics that type is provably empty
(`not_nonempty_extendedDynamicsRealization_twoParticles_unitDiameter`), so
every statement conditional on those records is vacuous there.

This file restates the two records, and the definitions Section 4 builds on
them, over the repaired almost-everywhere carrier
`ModifiedDynamicsAERealization`.  The E-history and the selected reduction
are defined off the null exceptional set; the truncated domain of equation
(4.5) consists of good initial configurations whose selected reduction
admits a cluster partition; the error domain is its complement, so it
contains the exceptional set.  The Section-4.3 transports use the fiber sums
of `ModifiedDynamicsAEFlow.lean`.

Every total record embeds by `ofTotal`, and on that embedding the domains,
the Proposition-4.7 claim and the transports agree literally with the
present ones.  So the restated chain contains the current one.

Not claimed: no realization is constructed, Proposition 4.5 and 4.7 are not
proved, and the remaining Section-4.3 theorems, which currently consume the
total records, are not yet re-derived on the repaired records.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open MeasureTheory ModifiedDynamicsAERealization
open scoped NNReal ENNReal

noncomputable section

/-! ## The repaired realization carriers -/

/-- Definition 4.1's E-dynamics as an almost-everywhere realization. -/
abbrev ExtendedDynamicsAERealization (d N : ℕ) (epsilon : ℝ) :=
  ModifiedDynamicsAERealization epsilon (extendedGoverningProperty d N epsilon)

/-- Definition 4.3's selected T-dynamics as an almost-everywhere realization. -/
abbrev Definition43TruncatedDynamicsAERealization
    {d N : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
    (reading : Definition43ClusterSizeReading)
    (context : Definition43TruncationContext d N epsilon tau Lambda Gamma) :=
  ModifiedDynamicsAERealization epsilon (definition43GoverningProperty reading context)

/-! ## Definition 4.6 -/

/-- Definition 4.6's inputs with an almost-everywhere E-realization. -/
structure Definition46AEContext
    (d N : ℕ) (epsilon : ℝ) (tau : ℝ≥0) (Lambda Gamma : ℕ) where
  truncation : SemanticallyCertifiedDefinition43TruncationContext
    d N epsilon tau Lambda Gamma
  extendedRealization : ExtendedDynamicsAERealization d N epsilon

/-- A total context is an almost-everywhere context with empty exceptional
set. -/
def Definition46Context.toAE
    {d N : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
    (context : Definition46Context d N epsilon tau Lambda Gamma) :
    Definition46AEContext d N epsilon tau Lambda Gamma where
  truncation := context.truncation
  extendedRealization := ofTotal context.extendedRealization

namespace Definition46AEContext

variable {d N : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}

/-- The initial configurations at which the E-realization is certified. -/
abbrev Good (context : Definition46AEContext d N epsilon tau Lambda Gamma)
    (z0 : Boltzmann.Configuration d N) : Prop :=
  z0 ∉ context.extendedRealization.exceptional

/-- Almost every initial configuration is good. -/
theorem ae_good (context : Definition46AEContext d N epsilon tau Lambda Gamma) :
    ∀ᵐ z0 : Boltzmann.Configuration d N ∂volume, context.Good z0 :=
  measure_eq_zero_iff_ae_notMem.mp context.extendedRealization.exceptional_null

/-- The admissible E-history on `[0, tau]` from a good initial
configuration. -/
def extendedHistory (context : Definition46AEContext d N epsilon tau Lambda Gamma)
    (z0 : Boltzmann.Configuration d N) (h : context.Good z0) :
    AdmissibleHistory d N epsilon tau :=
  (context.extendedRealization.certificate z0 h).history tau

/-- The selected C-molecule reduction of that history. -/
def extendedReductionView (context : Definition46AEContext d N epsilon tau Lambda Gamma)
    (z0 : Boltzmann.Configuration d N) (h : context.Good z0) :
    Definition43CMoleculePrefixView N :=
  context.truncation.toDefinition43TruncationContext.reductionOracle.selected
    tau (context.extendedHistory z0 h)

/-- Equation (4.5) on the repaired carrier: a good initial configuration
whose selected reduction admits a cluster partition. -/
def TruncatedDomainMembership
    (context : Definition46AEContext d N epsilon tau Lambda Gamma)
    (z0 : Boltzmann.Configuration d N) : Prop :=
  ∃ h : context.Good z0,
    Nonempty (Definition46ClusterPartitionWitness Lambda Gamma
      (context.extendedReductionView z0 h))

/-- The truncated domain `D_N^(Lambda,Gamma)` of equation (4.5). -/
def truncatedDomain (context : Definition46AEContext d N epsilon tau Lambda Gamma) :
    Set (Boltzmann.Configuration d N) :=
  {z0 | context.TruncatedDomainMembership z0}

/-- The error domain `E_N^(Lambda,Gamma)` of equation (4.6). -/
def errorDomain (context : Definition46AEContext d N epsilon tau Lambda Gamma) :
    Set (Boltzmann.Configuration d N) :=
  (context.truncatedDomain)ᶜ

/-- The truncated domain contains only good initial configurations; the
exceptional null set lies in the error domain. -/
theorem good_of_mem_truncatedDomain
    (context : Definition46AEContext d N epsilon tau Lambda Gamma)
    {z0 : Boltzmann.Configuration d N} (hmem : z0 ∈ context.truncatedDomain) :
    context.Good z0 :=
  hmem.1

theorem exceptional_subset_errorDomain
    (context : Definition46AEContext d N epsilon tau Lambda Gamma) :
    context.extendedRealization.exceptional ⊆ context.errorDomain :=
  fun _ hz0 hmem => (context.good_of_mem_truncatedDomain hmem) hz0

/-- The truncated-domain indicator `1_{D_N^(Lambda,Gamma)}`. -/
noncomputable def truncatedDomainIndicator
    (context : Definition46AEContext d N epsilon tau Lambda Gamma)
    (z0 : Boltzmann.Configuration d N) : ℝ := by
  classical
  exact if z0 ∈ context.truncatedDomain then 1 else 0

end Definition46AEContext

/-! ## Agreement with the total context -/

section TotalAgreement

variable {d N : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
  (context : Definition46Context d N epsilon tau Lambda Gamma)

theorem Definition46Context.toAE_good (z0 : Boltzmann.Configuration d N) :
    context.toAE.Good z0 :=
  Set.notMem_empty z0

theorem Definition46Context.toAE_extendedHistory (z0 : Boltzmann.Configuration d N)
    (h : context.toAE.Good z0) :
    context.toAE.extendedHistory z0 h = definition46ExtendedHistory context z0 :=
  rfl

theorem Definition46Context.toAE_extendedReductionView
    (z0 : Boltzmann.Configuration d N) (h : context.toAE.Good z0) :
    context.toAE.extendedReductionView z0 h =
      definition46ExtendedReductionView context z0 :=
  rfl

/-- On a total context the repaired truncated-domain membership is the
present one. -/
theorem Definition46Context.toAE_truncatedDomainMembership_iff
    (z0 : Boltzmann.Configuration d N) :
    context.toAE.TruncatedDomainMembership z0 ↔
      Definition46TruncatedDomainMembership context z0 := by
  constructor
  · rintro ⟨_, hwitness⟩
    exact hwitness
  · intro hwitness
    exact ⟨context.toAE_good z0, hwitness⟩

theorem Definition46Context.toAE_truncatedDomain :
    context.toAE.truncatedDomain = definition46TruncatedDomain context :=
  Set.ext fun z0 => context.toAE_truncatedDomainMembership_iff z0

theorem Definition46Context.toAE_errorDomain :
    context.toAE.errorDomain = definition46ErrorDomain context := by
  unfold Definition46AEContext.errorDomain definition46ErrorDomain
  rw [context.toAE_truncatedDomain]

end TotalAgreement

/-! ## Proposition 4.7 on the repaired carriers -/

/-- The dynamical content of Proposition 4.7 with both realizations
almost-everywhere: on the truncated domain and for every `t ∈ [0, tau]`, the
T- and E-flow maps agree. -/
def Proposition47AEClaim
    {d N : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
    (context : Definition46AEContext d N epsilon tau Lambda Gamma)
    (truncatedRealization : Definition43TruncatedDynamicsAERealization
      .particleLineCount context.truncation.toDefinition43TruncationContext) : Prop :=
  ∀ z0 : Boltzmann.Configuration d N, z0 ∈ context.truncatedDomain →
    ∀ t : ℝ≥0, t ∈ Set.Icc 0 tau →
      truncatedRealization.flowMap t z0 = context.extendedRealization.flowMap t z0

/-- On total data the repaired claim is the present one. -/
theorem proposition47AEClaim_toAE_iff
    {d N : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
    (context : Definition46Context d N epsilon tau Lambda Gamma)
    (truncatedRealization : Definition43TruncatedDynamicsRealization
      .particleLineCount context.truncation.toDefinition43TruncationContext) :
    Proposition47AEClaim context.toAE (ofTotal truncatedRealization) ↔
      Proposition47Claim context truncatedRealization := by
  unfold Proposition47AEClaim Proposition47Claim
  rw [context.toAE_truncatedDomain]
  refine forall_congr' fun z0 => imp_congr_right fun _ => forall_congr' fun t =>
    imp_congr_right fun _ => ?_
  change (ofTotal truncatedRealization).flowMap t z0 =
      (ofTotal context.extendedRealization).flowMap t z0 ↔ _
  rw [ofTotal_flowMap, ofTotal_flowMap]
  rfl

/-! ## Definition 4.8 -/

/-- The Section-4.3 transport on integrable densities, from an
almost-everywhere realization and its `L^1` preservation. -/
def definition48AEModifiedTransport
    {d N : ℕ} {epsilon : ℝ} {Pro : ModifiedGoverningProperty d N epsilon}
    (realization : ModifiedDynamicsAERealization epsilon Pro)
    (preservesIntegral : realization.PreservesL1Integral)
    (t : ℝ≥0) (density : Definition48IntegrableSectorDensity d N) :
    Definition48IntegrableSectorDensity d N :=
  let witness := preservesIntegral t density.toFun density.integrable
  { toFun := realization.flowOperator t density.toFun witness.fiberSummable
    integrable := witness.transportedIntegrable }

@[simp]
theorem definition48AEModifiedTransport_apply
    {d N : ℕ} {epsilon : ℝ} {Pro : ModifiedGoverningProperty d N epsilon}
    (realization : ModifiedDynamicsAERealization epsilon Pro)
    (preservesIntegral : realization.PreservesL1Integral)
    (t : ℝ≥0) (density : Definition48IntegrableSectorDensity d N)
    (z : Boltzmann.Configuration d N) :
    definition48AEModifiedTransport realization preservesIntegral t density z =
      realization.flowOperator t density.toFun
        (preservesIntegral t density.toFun density.integrable).fiberSummable z :=
  rfl

/-- On a total realization the repaired transport is the present one. -/
theorem definition48AEModifiedTransport_ofTotal
    {d N : ℕ} {epsilon : ℝ} {Pro : ModifiedGoverningProperty d N epsilon}
    (realization : ModifiedDynamicsRealization epsilon Pro)
    (preservesIntegral : ModifiedFlowPreservesL1Integral realization)
    (t : ℝ≥0) (density : Definition48IntegrableSectorDensity d N) :
    definition48AEModifiedTransport (ofTotal realization)
        ((ofTotal_preservesL1Integral_iff realization).2 preservesIntegral) t density =
      definition48ModifiedTransport realization preservesIntegral t density := by
  apply Definition48IntegrableSectorDensity.ext
  intro z
  rw [definition48AEModifiedTransport_apply, definition48ModifiedTransport_apply]
  exact ofTotal_flowOperator realization t density.toFun _ _ z

/-- Section 4.3's dynamics for one particle-number sector, with
almost-everywhere realizations. -/
structure Definition48SectorAEDynamics
    (d N : ℕ) (parameters : Definition48Parameters) where
  extended : ExtendedDynamicsAERealization d N parameters.epsilon
  truncation : ∀ ell : Definition48PositiveLayerIndex parameters.L,
    SemanticallyCertifiedDefinition43TruncationContext
      d N parameters.epsilon parameters.tau (parameters.Lambda ell) parameters.Gamma
  truncated : ∀ ell : Definition48PositiveLayerIndex parameters.L,
    Definition43TruncatedDynamicsAERealization .particleLineCount
      (truncation ell).toDefinition43TruncationContext
  extended_preserves_integral : extended.PreservesL1Integral
  truncated_preserves_integral :
    ∀ ell : Definition48PositiveLayerIndex parameters.L,
      (truncated ell).PreservesL1Integral

/-- Total sector dynamics embed into the repaired record. -/
def Definition48SectorDynamics.toAE
    {d N : ℕ} {parameters : Definition48Parameters}
    (dynamics : Definition48SectorDynamics d N parameters) :
    Definition48SectorAEDynamics d N parameters where
  extended := ofTotal dynamics.extended
  truncation := dynamics.truncation
  truncated ell := ofTotal (dynamics.truncated ell)
  extended_preserves_integral :=
    (ofTotal_preservesL1Integral_iff dynamics.extended).2
      dynamics.extended_preserves_integral
  truncated_preserves_integral ell :=
    (ofTotal_preservesL1Integral_iff (dynamics.truncated ell)).2
      (dynamics.truncated_preserves_integral ell)

namespace Definition48SectorAEDynamics

variable {d N : ℕ} {parameters : Definition48Parameters}

/-- The Definition-4.6 context of layer `ell`. -/
def domainContext (dynamics : Definition48SectorAEDynamics d N parameters)
    (ell : Definition48PositiveLayerIndex parameters.L) :
    Definition46AEContext d N parameters.epsilon parameters.tau
      (parameters.Lambda ell) parameters.Gamma where
  truncation := dynamics.truncation ell
  extendedRealization := dynamics.extended

/-- `S_N^E(tau)` on integrable signed densities. -/
def extendedTransport (dynamics : Definition48SectorAEDynamics d N parameters)
    (density : Definition48IntegrableSectorDensity d N) :
    Definition48IntegrableSectorDensity d N :=
  definition48AEModifiedTransport dynamics.extended
    dynamics.extended_preserves_integral parameters.tau density

/-- `S_N^ell(tau)` on integrable signed densities. -/
def truncatedTransport (dynamics : Definition48SectorAEDynamics d N parameters)
    (ell : Definition48PositiveLayerIndex parameters.L)
    (density : Definition48IntegrableSectorDensity d N) :
    Definition48IntegrableSectorDensity d N :=
  definition48AEModifiedTransport (dynamics.truncated ell)
    (dynamics.truncated_preserves_integral ell) parameters.tau density

/-- `S_N^E(tau)` on a nonnegative extended-real density. -/
def extendedPositiveTransport (dynamics : Definition48SectorAEDynamics d N parameters)
    (density : Statistical.ConfigurationDensity d N) :
    Statistical.ConfigurationDensity d N :=
  dynamics.extended.flowOperatorENNReal parameters.tau density

/-- `S_N^ell(tau)` on a nonnegative extended-real density. -/
def truncatedPositiveTransport (dynamics : Definition48SectorAEDynamics d N parameters)
    (ell : Definition48PositiveLayerIndex parameters.L)
    (density : Statistical.ConfigurationDensity d N) :
    Statistical.ConfigurationDensity d N :=
  (dynamics.truncated ell).flowOperatorENNReal parameters.tau density

end Definition48SectorAEDynamics

/-- On total sector dynamics every repaired transport is the present one. -/
theorem Definition48SectorDynamics.toAE_extendedTransport
    {d N : ℕ} {parameters : Definition48Parameters}
    (dynamics : Definition48SectorDynamics d N parameters)
    (density : Definition48IntegrableSectorDensity d N) :
    dynamics.toAE.extendedTransport density = dynamics.extendedTransport density :=
  definition48AEModifiedTransport_ofTotal dynamics.extended
    dynamics.extended_preserves_integral parameters.tau density

theorem Definition48SectorDynamics.toAE_truncatedTransport
    {d N : ℕ} {parameters : Definition48Parameters}
    (dynamics : Definition48SectorDynamics d N parameters)
    (ell : Definition48PositiveLayerIndex parameters.L)
    (density : Definition48IntegrableSectorDensity d N) :
    dynamics.toAE.truncatedTransport ell density =
      dynamics.truncatedTransport ell density :=
  definition48AEModifiedTransport_ofTotal (dynamics.truncated ell)
    (dynamics.truncated_preserves_integral ell) parameters.tau density

theorem Definition48SectorDynamics.toAE_extendedPositiveTransport
    {d N : ℕ} {parameters : Definition48Parameters}
    (dynamics : Definition48SectorDynamics d N parameters)
    (density : Statistical.ConfigurationDensity d N) :
    dynamics.toAE.extendedPositiveTransport density =
      dynamics.extendedPositiveTransport density :=
  funext fun z => ofTotal_flowOperatorENNReal dynamics.extended parameters.tau density z

theorem Definition48SectorDynamics.toAE_truncatedPositiveTransport
    {d N : ℕ} {parameters : Definition48Parameters}
    (dynamics : Definition48SectorDynamics d N parameters)
    (ell : Definition48PositiveLayerIndex parameters.L)
    (density : Statistical.ConfigurationDensity d N) :
    dynamics.toAE.truncatedPositiveTransport ell density =
      dynamics.truncatedPositiveTransport ell density :=
  funext fun z =>
    ofTotal_flowOperatorENNReal (dynamics.truncated ell) parameters.tau density z

end

end Boltzmann.HardSphere
