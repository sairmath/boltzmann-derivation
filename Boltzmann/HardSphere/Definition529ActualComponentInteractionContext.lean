module

public import Boltzmann.HardSphere.Definition529ActualComponentAllowedPrimeFactor
public import Boltzmann.HardSphere.Definition529ActualComponentClusterEvent

/-!
# Genuine interaction contexts for the actual owner-local potential pair

For an ORIGINAL AL-prime index, the constructed actual owner-local pair
has a full fixed interaction context whenever BOTH of its complete local
cluster events hold. Each event transports through the actual full
reconstruction isomorphism to the corresponding original cluster. The
supplied original retained boundary then constructs its original context;
inverse same-label isomorphisms transport that context back to the actual
local pair.

The result includes disjoint supports, both complete reduction witnesses
(including no unexpected precollisions), and composed-trajectory
admissibility. It uses the SAME truncated dynamics and ambient initial
configuration. No interaction event, context-existence hypothesis, factor
alignment, or independent associated transport is assumed.

The original AL-prime index and full retained boundary remain explicit.
This does not construct a separately prescribed component flow, a complete
local equation-(5.29) boundary, or an operator factorization.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule

noncomputable section

namespace Definition510Equation529RetainedBoundary

variable {N ell s d : ℕ}
    {base : Definition55FullOneLayerCMolecule N ell} {s_le_N : s ≤ N}
    {Lambda : ℕ} {two_le_Lambda : 2 ≤ Lambda} {Gamma : ℕ}
    {F : Definition510SelectionForest base s_le_N Lambda}
    {epsilon : ℝ} {tau : PositiveLayerWidth}
    (realization : Definition510Equation529RetainedBoundary (d := d)
      base s_le_N Lambda two_le_Lambda Gamma F epsilon tau)
    (Hprev : Finset ℕ)
    (index : Definition510AllowedPrimeIndex base s_le_N Lambda two_le_Lambda F)

local notation "Part" => realization.allowedPrimeComponentPart Hprev index
local notation "Pair" => realization.retainedActualComponentAllowedPrimePair Hprev index
local notation "Boundary" => realization.retainedActualComponentCarrierBoundary Hprev Part
local notation "First" => Definition57ExactClusterReconstructionFamily.molecule
  (Definition57ExactEquation510CarrierBoundary.clusters Boundary)
  (Sigma.fst (Definition510RetainedPotentialPairRealization.first Pair))
local notation "Second" => Definition57ExactClusterReconstructionFamily.molecule
  (Definition57ExactEquation510CarrierBoundary.clusters Boundary)
  (Sigma.fst (Definition510RetainedPotentialPairRealization.second Pair))

/-- BOTH actual local cluster events construct a complete genuine context
for the actual local pair, without assuming that its edges interact. -/
def retainedActualComponentAllowedPrimeInteractionContext
    (z0 : Definition51FullConfiguration d N)
    (firstEvent : Definition53TruncatedMoleculeEvent realization.truncated First z0)
    (secondEvent : Definition53TruncatedMoleculeEvent realization.truncated Second z0) :
    Definition57FixedInteractionContext realization.truncated First Second z0 := by
  obtain ⟨firstEndpoint, secondEndpoint⟩ :=
    realization.retainedActualComponentAllowedPrimePair_endpoints Hprev index
  have firstOwner :
      (realization.retainedActualComponentClusterEquiv Hprev Part (Pair).first.1).1 =
        (realization.allowedPrimePair index).first.1 :=
    congrArg (fun endpoint : Definition57ExactClusterEdge realization.retained =>
      endpoint.1) firstEndpoint
  have secondOwner :
      (realization.retainedActualComponentClusterEquiv Hprev Part (Pair).second.1).1 =
        (realization.allowedPrimePair index).second.1 :=
    congrArg (fun endpoint : Definition57ExactClusterEdge realization.retained =>
      endpoint.1) secondEndpoint
  have originalFirstEvent : realization.allowedPrimeFirstClusterEvent index z0 := by
    have transported :=
      (realization.retainedActualComponentCluster_truncatedMoleculeEvent_iff
        Hprev Part (Pair).first.1 z0).mp firstEvent
    rw [firstOwner] at transported
    exact transported
  have originalSecondEvent : realization.allowedPrimeSecondClusterEvent index z0 := by
    have transported :=
      (realization.retainedActualComponentCluster_truncatedMoleculeEvent_iff
        Hprev Part (Pair).second.1 z0).mp secondEvent
    rw [secondOwner] at transported
    exact transported
  let originalFirst := realization.equation510Boundary.clusters.molecule
    (realization.retainedActualComponentClusterEquiv Hprev Part (Pair).first.1).1
  let originalSecond := realization.equation510Boundary.clusters.molecule
    (realization.retainedActualComponentClusterEquiv Hprev Part (Pair).second.1).1
  have originalContext : Definition57FixedInteractionContext realization.truncated
      originalFirst originalSecond z0 := by
    change Definition57FixedInteractionContext realization.truncated
      (realization.equation510Boundary.clusters.molecule
        (realization.retainedActualComponentClusterEquiv Hprev Part (Pair).first.1).1)
      (realization.equation510Boundary.clusters.molecule
        (realization.retainedActualComponentClusterEquiv Hprev Part (Pair).second.1).1) z0
    rw [firstOwner, secondOwner]
    exact realization.interactionContext z0 index originalFirstEvent originalSecondEvent
  let firstIso := realization.retainedActualComponentReconstructionDataIso
    Hprev Part (Pair).first.1
  let secondIso := realization.retainedActualComponentReconstructionDataIso
    Hprev Part (Pair).second.1
  have firstInverseLabels : ∀ line : originalFirst.data.incidence.Line,
      ((First).lineLabelEquiv (firstIso.symm.incidenceIso.lineEquiv line)).1 =
        (originalFirst.lineLabelEquiv line).1 := by
    intro line
    have label := realization.retainedActualComponentReconstructionDataIso_particleLabel
      Hprev Part (Pair).first.1 (firstIso.incidenceIso.lineEquiv.symm line)
    change ((First).lineLabelEquiv (firstIso.incidenceIso.lineEquiv.symm line)).1 =
      (originalFirst.lineLabelEquiv
        (firstIso.incidenceIso.lineEquiv (firstIso.incidenceIso.lineEquiv.symm line))).1 at label
    rw [Equiv.apply_symm_apply] at label
    exact label
  have secondInverseLabels : ∀ line : originalSecond.data.incidence.Line,
      ((Second).lineLabelEquiv (secondIso.symm.incidenceIso.lineEquiv line)).1 =
        (originalSecond.lineLabelEquiv line).1 := by
    intro line
    have label := realization.retainedActualComponentReconstructionDataIso_particleLabel
      Hprev Part (Pair).second.1 (secondIso.incidenceIso.lineEquiv.symm line)
    change ((Second).lineLabelEquiv (secondIso.incidenceIso.lineEquiv.symm line)).1 =
      (originalSecond.lineLabelEquiv
        (secondIso.incidenceIso.lineEquiv (secondIso.incidenceIso.lineEquiv.symm line))).1 at label
    rw [Equiv.apply_symm_apply] at label
    exact label
  exact definition57FixedInteractionContext_isoMap
    firstIso.symm
    (realization.retainedActualComponentCluster_particleSet_eq Hprev Part (Pair).first.1)
    firstInverseLabels secondIso.symm
    (realization.retainedActualComponentCluster_particleSet_eq Hprev Part (Pair).second.1)
    secondInverseLabels z0 originalContext

/-- A complete context exists EXACTLY on the two complete actual local
cluster events. Its existence does not require the edge-interaction event. -/
theorem retainedActualComponentAllowedPrimeInteractionContext_nonempty_iff
    (z0 : Definition51FullConfiguration d N) :
    Nonempty (Definition57FixedInteractionContext realization.truncated First Second z0) ↔
      Definition53TruncatedMoleculeEvent realization.truncated First z0 ∧
        Definition53TruncatedMoleculeEvent realization.truncated Second z0 := by
  constructor
  · rintro ⟨context⟩
    exact ⟨⟨context.firstReduction⟩, ⟨context.secondReduction⟩⟩
  · rintro ⟨firstEvent, secondEvent⟩
    exact ⟨realization.retainedActualComponentAllowedPrimeInteractionContext
      Hprev index z0 firstEvent secondEvent⟩

end Definition510Equation529RetainedBoundary

end

end Boltzmann.HardSphere
