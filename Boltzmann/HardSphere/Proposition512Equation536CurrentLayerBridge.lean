module

public import Boltzmann.HardSphere.ClusterExpansion
public import Boltzmann.HardSphere.Proposition512Equation533Parameters

/-!
# The current-layer transport bridge toward equation (5.36)

Equation (5.35) uses the zero-based `Configuration d N` transport supplied
by Section 4, whereas the equation-(5.17) expansion uses the literal
one-based `Definition51FullConfiguration d N` carrier of Section 5.  This
file proves the exact fiber and signed flow-operator conjugacy needed to
move between those two presentations.

The existing predicate `Definition51AgreesWithGivenFullDynamics` is used
without strengthening it: equality of the conjugated point maps induces an
equivalence of every displayed flow fiber, transfers the explicit
summability witness supplied by Proposition 4.5(4), and identifies the two
fiber sums.  Compatibility on every particle subset is recorded
separately because it is needed later for the complement-flow integral in
equation (5.38); no such integral or Fubini statement is proved here.

Consequently, the final theorem below is a carrier-exact bridge from the
current Section-4 truncated transport to the full Section-5 truncated flow
operator.  It is one input to equation (5.36), not equation (5.36) itself.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open scoped NNReal

noncomputable section

/-! ## Conjugate flow fibers -/

/-- The exact equivalence between fibers of two point maps conjugated by a
carrier equivalence. -/
def definition512FlowPreimageEquiv
    {X Y : Type*} (carrier : X ≃ Y)
    (sourceFlow : X → X) (targetFlow : Y → Y)
    (flow_conjugacy : ∀ input, carrier (sourceFlow input) =
      targetFlow (carrier input)) (output : X) :
    Definition55FlowPreimage sourceFlow output ≃
      Definition55FlowPreimage targetFlow (carrier output) where
  toFun input := ⟨carrier input.1, by
    change targetFlow (carrier input.1) = carrier output
    rw [← flow_conjugacy input.1]
    exact congrArg carrier input.2⟩
  invFun input := ⟨carrier.symm input.1, by
    change sourceFlow (carrier.symm input.1) = output
    apply carrier.injective
    calc
      carrier (sourceFlow (carrier.symm input.1)) =
          targetFlow (carrier (carrier.symm input.1)) :=
        flow_conjugacy (carrier.symm input.1)
      _ = targetFlow input.1 := by rw [carrier.apply_symm_apply]
      _ = carrier output := input.2⟩
  left_inv input := by
    apply Subtype.ext
    simp
  right_inv input := by
    apply Subtype.ext
    simp

@[simp]
theorem definition512FlowPreimageEquiv_apply_val
    {X Y : Type*} (carrier : X ≃ Y)
    (sourceFlow : X → X) (targetFlow : Y → Y)
    (flow_conjugacy : ∀ input, carrier (sourceFlow input) =
      targetFlow (carrier input)) (output : X)
    (input : Definition55FlowPreimage sourceFlow output) :
    (definition512FlowPreimageEquiv carrier sourceFlow targetFlow
      flow_conjugacy output input).1 = carrier input.1 :=
  rfl

@[simp]
theorem definition512FlowPreimageEquiv_symm_val
    {X Y : Type*} (carrier : X ≃ Y)
    (sourceFlow : X → X) (targetFlow : Y → Y)
    (flow_conjugacy : ∀ input, carrier (sourceFlow input) =
      targetFlow (carrier input)) (output : X)
    (input : Definition55FlowPreimage targetFlow (carrier output)) :
    ((definition512FlowPreimageEquiv carrier sourceFlow targetFlow
      flow_conjugacy output).symm input).1 = carrier.symm input.1 :=
  rfl

/-- Fiber summability on the target carrier transfers to the conjugate
fiber series on the source carrier. -/
theorem definition512FlowFiberSummable_of_conjugacy
    {X Y : Type*} (carrier : X ≃ Y)
    (sourceFlow : X → X) (targetFlow : Y → Y)
    (flow_conjugacy : ∀ input, carrier (sourceFlow input) =
      targetFlow (carrier input)) (density : Y → ℝ)
    (targetSummable : Definition55FlowFiberSummable targetFlow density) :
    Definition55FlowFiberSummable sourceFlow (density ∘ carrier) := by
  intro output
  let reindex := definition512FlowPreimageEquiv carrier sourceFlow
    targetFlow flow_conjugacy output
  have summableTarget := targetSummable (carrier output)
  have summableSource := reindex.summable_iff.mpr summableTarget
  simpa [reindex, Function.comp_def] using summableSource

/-- Conjugate signed fiber-sum operators agree after evaluating outputs
through the carrier equivalence. -/
theorem definition512FlowOperator_conjugacy
    {X Y : Type*} (carrier : X ≃ Y)
    (sourceFlow : X → X) (targetFlow : Y → Y)
    (flow_conjugacy : ∀ input, carrier (sourceFlow input) =
      targetFlow (carrier input)) (density : Y → ℝ)
    (targetSummable : Definition55FlowFiberSummable targetFlow density) :
    definition55FlowOperator sourceFlow (density ∘ carrier)
        (definition512FlowFiberSummable_of_conjugacy carrier sourceFlow
          targetFlow flow_conjugacy density targetSummable) =
      fun output => definition55FlowOperator targetFlow density
        targetSummable (carrier output) := by
  funext output
  rw [definition55FlowOperator_eq_tsum,
    definition55FlowOperator_eq_tsum]
  exact (definition512FlowPreimageEquiv carrier sourceFlow targetFlow
    flow_conjugacy output).tsum_eq (fun input => density input.1)

/-! ## Current-layer compatibility -/

/-- Compatibility of one selected partial flow with the current Section-4
truncated sector flow after the canonical selected-label reindexing. -/
def Definition512SubsetFlowAgreesWithCurrentSector
    {d N : ℕ} {parameters : Definition48Parameters}
    (data : Definition48GrandCanonicalDynamics d parameters)
    (i : Fin parameters.L)
    {rule : Definition51ModifiedEvolutionRule d N parameters.epsilon}
    (truncated : Definition53TruncatedPartialDynamicsRealization
      d N parameters.epsilon parameters.tau
      (parameters.Lambda (definition48PositiveLayerOfFin i))
      parameters.Gamma rule)
    (lambda : Definition51ParticleSubset N) : Prop :=
  ∀ (time : ℝ≥0) (initial : Definition51PartialConfiguration d lambda),
    definition51SubsetConfigurationEquiv d lambda
        (definition51PartialFlowMap truncated.partialDynamics lambda time
          initial) =
      modifiedFlowMap
        ((data.sector (Fintype.card (Definition51SubsetLabel lambda))).truncated
          (definition48PositiveLayerOfFin i)) time
        (definition51SubsetConfigurationEquiv d lambda initial)

/-- The dynamical compatibility required to use one Definition-5.3 partial
family in the current layer of the Section-4 grand-canonical dynamics.

The full-flow field drives the full-operator conjugacy proved in this file.
The particle-subset field is intentionally retained as a separate obligation for
the later complement-coordinate `L1` collapse in equation (5.38). -/
structure Definition512CurrentLayerPartialSectorCompatibility
    {d N : ℕ} {parameters : Definition48Parameters}
    (data : Definition48GrandCanonicalDynamics d parameters)
    (i : Fin parameters.L)
    {rule : Definition51ModifiedEvolutionRule d N parameters.epsilon}
    (truncated : Definition53TruncatedPartialDynamicsRealization
      d N parameters.epsilon parameters.tau
      (parameters.Lambda (definition48PositiveLayerOfFin i))
      parameters.Gamma rule) : Prop where
  full_agrees : Definition51AgreesWithGivenFullDynamics
    truncated.partialDynamics
    ((data.sector N).truncated (definition48PositiveLayerOfFin i))
  subset_agrees : ∀ lambda,
    Definition512SubsetFlowAgreesWithCurrentSector data i truncated lambda

/-! ## The exact Section-4/Section-5 operator bridge -/

/-- Proposition 4.5(4)'s current-layer summability witness, transported to
the literal one-based full configuration through full-flow compatibility. -/
theorem definition512_currentLayerTruncatedFullFlowFiberSummable
    {d N : ℕ} {parameters : Definition48Parameters}
    (data : Definition48GrandCanonicalDynamics d parameters)
    (i : Fin parameters.L)
    {rule : Definition51ModifiedEvolutionRule d N parameters.epsilon}
    (truncated : Definition53TruncatedPartialDynamicsRealization
      d N parameters.epsilon parameters.tau
      (parameters.Lambda (definition48PositiveLayerOfFin i))
      parameters.Gamma rule)
    (compatibility : Definition512CurrentLayerPartialSectorCompatibility
      data i truncated)
    (density : Definition48IntegrableSectorDensity d N) :
    Definition55FlowFiberSummable
      (definition56TruncatedFullFlowMap truncated parameters.tau)
      (density ∘ definition51FullConfigurationEquiv d N) := by
  let realization :=
    (data.sector N).truncated (definition48PositiveLayerOfFin i)
  have targetSummable : Definition55FlowFiberSummable
      (modifiedFlowMap realization parameters.tau) density := by
    change ModifiedFlowFiberSummable realization parameters.tau density
    exact ((data.sector N).truncated_preserves_integral
      (definition48PositiveLayerOfFin i) parameters.tau density
      density.integrable).fiberSummable
  exact definition512FlowFiberSummable_of_conjugacy
    (definition51FullConfigurationEquiv d N)
    (definition56TruncatedFullFlowMap truncated parameters.tau)
    (modifiedFlowMap realization parameters.tau)
    (compatibility.full_agrees parameters.tau) density targetSummable

/-- The Section-5 full truncated flow operator is exactly the current
Section-4 truncated transport after the one-based/zero-based relabeling.

This proves the transport substitution needed before applying equation
(5.17) to each summand of equation (5.35).  It does not perform that
equation-(5.17) expansion or any subsequent integral-series interchange. -/
theorem definition512_truncatedFullFlowOperator_eq_currentLayerTransport
    {d N : ℕ} {parameters : Definition48Parameters}
    (data : Definition48GrandCanonicalDynamics d parameters)
    (i : Fin parameters.L)
    {rule : Definition51ModifiedEvolutionRule d N parameters.epsilon}
    (truncated : Definition53TruncatedPartialDynamicsRealization
      d N parameters.epsilon parameters.tau
      (parameters.Lambda (definition48PositiveLayerOfFin i))
      parameters.Gamma rule)
    (compatibility : Definition512CurrentLayerPartialSectorCompatibility
      data i truncated)
    (density : Definition48IntegrableSectorDensity d N) :
    definition56TruncatedFullFlowOperator truncated parameters.tau
        (density ∘ definition51FullConfigurationEquiv d N)
        (definition512_currentLayerTruncatedFullFlowFiberSummable data i
          truncated compatibility density) =
      fun output =>
        (data.sector N).truncatedTransport
          (definition48PositiveLayerOfFin i) density
          (definition51FullConfigurationEquiv d N output) := by
  let realization :=
    (data.sector N).truncated (definition48PositiveLayerOfFin i)
  have targetSummable : Definition55FlowFiberSummable
      (modifiedFlowMap realization parameters.tau) density := by
    change ModifiedFlowFiberSummable realization parameters.tau density
    exact ((data.sector N).truncated_preserves_integral
      (definition48PositiveLayerOfFin i) parameters.tau density
      density.integrable).fiberSummable
  change definition55FlowOperator
      (definition56TruncatedFullFlowMap truncated parameters.tau)
      (density ∘ definition51FullConfigurationEquiv d N)
      (definition512_currentLayerTruncatedFullFlowFiberSummable data i
        truncated compatibility density) =
    fun output => definition55FlowOperator
      (modifiedFlowMap realization parameters.tau) density targetSummable
      (definition51FullConfigurationEquiv d N output)
  exact
    definition512FlowOperator_conjugacy
      (definition51FullConfigurationEquiv d N)
      (definition56TruncatedFullFlowMap truncated parameters.tau)
      (modifiedFlowMap realization parameters.tau)
      (compatibility.full_agrees parameters.tau) density targetSummable

/-! ## Selected partial-flow operators -/

/-- Proposition 4.5(4)'s sector summability witness, transported to the
selected-label carrier of one Definition-5.1 partial flow. -/
theorem definition512_currentLayerPartialFlowFiberSummable
    {d N : ℕ} {parameters : Definition48Parameters}
    (data : Definition48GrandCanonicalDynamics d parameters)
    (i : Fin parameters.L)
    {rule : Definition51ModifiedEvolutionRule d N parameters.epsilon}
    (truncated : Definition53TruncatedPartialDynamicsRealization
      d N parameters.epsilon parameters.tau
      (parameters.Lambda (definition48PositiveLayerOfFin i))
      parameters.Gamma rule)
    (compatibility : Definition512CurrentLayerPartialSectorCompatibility
      data i truncated)
    (lambda : Definition51ParticleSubset N)
    (density : Definition48IntegrableSectorDensity d
      (Fintype.card (Definition51SubsetLabel lambda))) :
    Definition51PartialFlowFiberSummable truncated.partialDynamics lambda
      parameters.tau
      (density ∘ definition51SubsetConfigurationEquiv d lambda) := by
  let realization :=
    (data.sector (Fintype.card (Definition51SubsetLabel lambda))).truncated
      (definition48PositiveLayerOfFin i)
  have targetSummable : Definition55FlowFiberSummable
      (modifiedFlowMap realization parameters.tau) density := by
    change ModifiedFlowFiberSummable realization parameters.tau density
    exact ((data.sector
      (Fintype.card (Definition51SubsetLabel lambda))).truncated_preserves_integral
        (definition48PositiveLayerOfFin i) parameters.tau density
        density.integrable).fiberSummable
  change Definition55FlowFiberSummable
    (definition51PartialFlowMap truncated.partialDynamics lambda
      parameters.tau)
    (density ∘ definition51SubsetConfigurationEquiv d lambda)
  exact definition512FlowFiberSummable_of_conjugacy
    (definition51SubsetConfigurationEquiv d lambda)
    (definition51PartialFlowMap truncated.partialDynamics lambda
      parameters.tau)
    (modifiedFlowMap realization parameters.tau)
    (compatibility.subset_agrees lambda parameters.tau) density
    targetSummable

/-- A selected Definition-5.1 partial-flow operator is exactly the current
Section-4 truncated transport in the sector having that selected
cardinality, after canonical coordinate reindexing. -/
theorem definition512_partialFlowOperator_eq_currentLayerTransport
    {d N : ℕ} {parameters : Definition48Parameters}
    (data : Definition48GrandCanonicalDynamics d parameters)
    (i : Fin parameters.L)
    {rule : Definition51ModifiedEvolutionRule d N parameters.epsilon}
    (truncated : Definition53TruncatedPartialDynamicsRealization
      d N parameters.epsilon parameters.tau
      (parameters.Lambda (definition48PositiveLayerOfFin i))
      parameters.Gamma rule)
    (compatibility : Definition512CurrentLayerPartialSectorCompatibility
      data i truncated)
    (lambda : Definition51ParticleSubset N)
    (density : Definition48IntegrableSectorDensity d
      (Fintype.card (Definition51SubsetLabel lambda))) :
    definition51PartialFlowOperator truncated.partialDynamics lambda
        parameters.tau
        (density ∘ definition51SubsetConfigurationEquiv d lambda)
        (definition512_currentLayerPartialFlowFiberSummable data i truncated
          compatibility lambda density) =
      fun output =>
        (data.sector
          (Fintype.card (Definition51SubsetLabel lambda))).truncatedTransport
          (definition48PositiveLayerOfFin i) density
          (definition51SubsetConfigurationEquiv d lambda output) := by
  let realization :=
    (data.sector (Fintype.card (Definition51SubsetLabel lambda))).truncated
      (definition48PositiveLayerOfFin i)
  have targetSummable : Definition55FlowFiberSummable
      (modifiedFlowMap realization parameters.tau) density := by
    change ModifiedFlowFiberSummable realization parameters.tau density
    exact ((data.sector
      (Fintype.card (Definition51SubsetLabel lambda))).truncated_preserves_integral
        (definition48PositiveLayerOfFin i) parameters.tau density
        density.integrable).fiberSummable
  change definition55FlowOperator
      (definition51PartialFlowMap truncated.partialDynamics lambda
        parameters.tau)
      (density ∘ definition51SubsetConfigurationEquiv d lambda)
      (definition512_currentLayerPartialFlowFiberSummable data i truncated
        compatibility lambda density) =
    fun output => definition55FlowOperator
      (modifiedFlowMap realization parameters.tau) density targetSummable
      (definition51SubsetConfigurationEquiv d lambda output)
  exact definition512FlowOperator_conjugacy
    (definition51SubsetConfigurationEquiv d lambda)
    (definition51PartialFlowMap truncated.partialDynamics lambda
      parameters.tau)
    (modifiedFlowMap realization parameters.tau)
    (compatibility.subset_agrees lambda parameters.tau) density
    targetSummable

end

end Boltzmann.HardSphere
