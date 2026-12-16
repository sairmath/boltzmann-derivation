module

public import Boltzmann.HardSphere.Section5PhysicalComponentPresentation
public import Boltzmann.HardSphere.Section5PhysicalPenroseAllowedNaturality

/-!
# Actual interaction-factor naturality for equation (5.25)

Source: Definition 5.3, (5.25)--(5.29), arXiv:2408.07818v3.
Unlike an arbitrary-data operator covariance hypothesis, the same-physical-
label comparison here acts on the SAME partial trajectories and the SAME
selected governing rule. Complete component realization comparison proves
the two original component events and both actual overlap edges match.
Remark 3.9's proved witness independence compares the independently selected
interaction contexts. Both local fields of the old AL-factor boundary are
therefore theorems; created-core dynamics remain a separate boundary.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere
open Boltzmann.Molecule
noncomputable section

namespace Definition510Equation527InteractionBoundary

variable {d N ell k₁ k₂ Lambda Gamma : ℕ} {epsilon : ℝ} {tau : NNReal}
  {rule : Definition51ModifiedEvolutionRule d N epsilon}
  {truncated : Definition53TruncatedPartialDynamicsRealization
    d N epsilon tau Lambda Gamma rule}
  {predicate₁ predicate₂ : Definition55ComponentRealizationPredicate N ell}
  {base₁ base₂ : Definition55FullOneLayerCMolecule N ell}
  (first : Definition510Equation527InteractionBoundary (k := k₁) truncated predicate₁ base₁)
  (second : Definition510Equation527InteractionBoundary (k := k₂) truncated predicate₂ base₂)
  (iso : PhysicalLabeledMoleculeIso
    (definition510BaseLabeledMolecule base₁) (definition510BaseLabeledMolecule base₂))
  (overlap : Definition510PossibleOverlap base₁) (overlap' : Definition510PossibleOverlap base₂)
  (firstEdgeMap : iso.dataIso.incidenceIso.edgeEquiv overlap.firstEdge = overlap'.firstEdge)
  (secondEdgeMap : iso.dataIso.incidenceIso.edgeEquiv overlap.secondEdge = overlap'.secondEdge)

include iso firstEdgeMap secondEdgeMap in
/-- Actual total interaction events are independent of the supplied
complete physical component presentations, including OFF-support states. -/
theorem section5_interactionEvent_iff (z0 : Definition51FullConfiguration d N) :
    first.interactionEvent overlap z0 ↔ second.interactionEvent overlap' z0 := by
  classical
  have firstEvent : first.firstComponentEvent overlap z0 ↔
      second.firstComponentEvent overlap' z0 :=
    first.section5_componentEvent_iff second iso _ _ firstEdgeMap z0
  have secondEvent : first.secondComponentEvent overlap z0 ↔
      second.secondComponentEvent overlap' z0 :=
    first.section5_componentEvent_iff second iso _ _ secondEdgeMap z0
  by_cases firstGood : first.firstComponentEvent overlap z0
  · have firstGood' := firstEvent.mp firstGood
    by_cases secondGood : first.secondComponentEvent overlap z0
    · have secondGood' := secondEvent.mp secondGood
      let data₁ := first.section5_componentDataIso second iso _ _ firstEdgeMap
      let data₂ := first.section5_componentDataIso second iso _ _ secondEdgeMap
      have labels₁ := first.section5_componentLabel_map second iso _ _ firstEdgeMap
      have labels₂ := first.section5_componentLabel_map second iso _ _ secondEdgeMap
      have set₁ := section5ParticleSet_eq_of_labelMap data₁ labels₁
      have set₂ := section5ParticleSet_eq_of_labelMap data₂ labels₂
      let context := first.interactionContext z0 overlap firstGood secondGood
      let targetContext := second.interactionContext z0 overlap' firstGood' secondGood'
      let transported := definition57FixedInteractionContext_isoMap
        data₁ set₁ labels₁ data₂ set₂ labels₂ z0 context
      have natural := definition53EdgeInteraction_isoMap_iff_sameLabels
        data₁ set₁ labels₁ data₂ set₂ labels₂ z0 context
        (first.realizedEdge overlap.firstEdge) (first.realizedEdge overlap.secondEdge)
      have firstEdge : data₁.incidenceIso.edgeEquiv (first.realizedEdge overlap.firstEdge) =
          second.realizedEdge overlap'.firstEdge :=
        first.section5_realizedEdge_map second iso _ _ firstEdgeMap
      have secondEdge : data₂.incidenceIso.edgeEquiv (first.realizedEdge overlap.secondEdge) =
          second.realizedEdge overlap'.secondEdge :=
        first.section5_realizedEdge_map second iso _ _ secondEdgeMap
      rw [firstEdge, secondEdge] at natural
      have independent := definition57FixedInteractionContext_edgeInteraction_iff
        transported targetContext (second.realizedEdge overlap'.firstEdge)
          (second.realizedEdge overlap'.secondEdge)
      rw [interactionEvent, interactionEvent, dite_eq_left firstGood, dite_eq_left firstGood',
        dite_eq_left secondGood, dite_eq_left secondGood']
      exact natural.symm.trans independent
    · have secondBad' : ¬ second.secondComponentEvent overlap' z0 := fun h => secondGood (secondEvent.mpr h)
      simp only [interactionEvent, dite_eq_left firstGood, dite_eq_left firstGood',
        dite_eq_right secondGood, dite_eq_right secondBad']
  · have firstBad' : ¬ second.firstComponentEvent overlap' z0 := fun h => firstGood (firstEvent.mpr h)
    simp only [interactionEvent, dite_eq_right firstGood, dite_eq_right firstBad']

include iso firstEdgeMap secondEdgeMap in
/-- The actual zero-one noninteraction factor agrees for ALL initial
configurations, not merely on simultaneous event support. -/
theorem section5_noninteractionFactor_eq (z0 : Definition51FullConfiguration d N) :
    first.noninteractionFactor overlap z0 = second.noninteractionFactor overlap' z0 := by
  rw [← first.one_sub_interactionIndicator_eq_noninteractionFactor overlap z0,
    ← second.one_sub_interactionIndicator_eq_noninteractionFactor overlap' z0]
  have events := first.section5_interactionEvent_iff second iso overlap overlap'
    firstEdgeMap secondEdgeMap z0
  unfold interactionIndicator Boltzmann.Combinatorics.penroseEventIndicator
  rw [propext events]

end Definition510Equation527InteractionBoundary

/-- Both original local physical AL-factor boundary fields are derived
from the actual source isomorphism and complete interaction realizations.
No local equality or whole-product equality is assumed. -/
theorem section5Equation525PhysicalAllowedFactorNaturality_proved
    {d N ell s : ℕ} {epsilon : ℝ} {tau : NNReal}
    {parameters : Definition57Parameters} {s_le_N : s ≤ N}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    (truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau parameters.Lambda parameters.Gamma rule)
    (two : 2 ≤ parameters.Lambda)
    (boundaries : (source : Definition510Equation525PhysicalSourceRepresentative
      N ell s parameters s_le_N) → Definition510Equation525PhysicalSourceAllowedBoundary truncated source) :
    Definition510Equation525PhysicalAllowedFactorNaturality truncated two boundaries := by
  apply section5Equation525AllowedFactorNaturalityOfFactorEq truncated two boundaries
  intro first second iso overlap _allowed z0
  exact (boundaries first).interaction.section5_noninteractionFactor_eq
    (boundaries second).interaction iso.baseIso overlap (iso.overlapEquiv overlap)
    (iso.firstEdge_map overlap) (iso.secondEdge_map overlap) z0

end
end Boltzmann.HardSphere
