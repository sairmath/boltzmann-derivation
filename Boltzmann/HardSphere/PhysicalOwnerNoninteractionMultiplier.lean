module

public import Boltzmann.HardSphere.PhysicalOwnerAllowedPrimePair
public import Boltzmann.HardSphere.PhysicalOwnerAllowedPrimeFactorProduct

/-!
# Actual fixed-part physical owner noninteraction multipliers

The local factor is DEFINED directly as one minus the indicator of genuine
interaction-context existence for `physicalOwnerAllowedPrimePair`, on the
FIXED requested actual retained component and its full reconstruction
family. Its index belongs to the independently recomputed physical local
AL-prime. It is not defined by renaming an original ambient factor.

The proved WHOLE dependent-pair equality transports that scalar expression
to the genuine actual component factor of its original owner-fiber index.
The existing factor theorem then proves equality with the original ambient
factor, including the neutral value one off either full cluster event.
The reindexed genuine product theorem gives the COMPLETE original
multiplier as the product of these actual fixed-part local multipliers.

All contexts use the SAME truncated dynamics and unchanged full ambient
configuration. Empty fibers contribute one. No context-existence, factor
alignment, source-map injectivity, or associated-flow hypothesis is added.
The existing full physical split link remains explicit. No local retained
boundary, local associated transport, or complete operator identity is
constructed, and the base C-restriction is not equated with its O-joined
retained component.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule Boltzmann.Combinatorics Classical
open scoped BigOperators

noncomputable section

namespace Definition510Equation529PhysicalRegularSplitRetainedBoundaryLink

variable {N ell s d : ℕ} {parameters : Definition57Parameters}
    {s_le_N : s ≤ N} {epsilon : ℝ} {tau : PositiveLayerWidth}
    {split : Definition510Equation525526PhysicalSplitBoundary N ell s parameters s_le_N}
    {regular : Definition57PhysicalExactIsFRepresentative parameters ell s
      split.realization.retainedWithExternalRoots}
    (link : Definition510Equation529PhysicalRegularSplitRetainedBoundaryLink
      (d := d) split regular epsilon tau)
    (Hprev : Finset ℕ)

local notation "OwnerPart" =>
  Option (Definition514SingleRoot link.realization.retainedExactFAtRoot Hprev)

/-- The actual fixed-part factor: complement of genuine interaction-context
existence for the full reconstructed local pair at unchanged ambient input. -/
def physicalOwnerNoninteractionFactor
    (part : OwnerPart)
    (index : {pair : Definition510LabeledPossibleOverlap
        (link.physicalOwnerBaseMolecule Hprev part) //
      pair ∈ link.physicalOwnerAllowedPrime Hprev part})
    (z0 : Definition51FullConfiguration d N) : ℝ :=
  let pair := link.physicalOwnerAllowedPrimePair Hprev part index
  let clusters :=
    (link.realization.retainedActualComponentCarrierBoundary Hprev part).clusters
  1 - penroseEventIndicator
    (∃ context : Definition57FixedInteractionContext link.realization.truncated
      (clusters.molecule pair.first.1) (clusters.molecule pair.second.1) z0,
      Definition53EdgeInteraction context.toDefinition53InteractionContext
        pair.firstEdge pair.secondEdge)

/-- Pointwise equality to the original ambient factor follows from the
WHOLE-pair equality and the proved genuine scalar factor theorem, not from
source-edge identity or a separately assumed factor-alignment predicate. -/
theorem physicalOwnerNoninteractionFactor_eq_original
    (part : OwnerPart)
    (index : {pair : Definition510LabeledPossibleOverlap
        (link.physicalOwnerBaseMolecule Hprev part) //
      pair ∈ link.physicalOwnerAllowedPrime Hprev part})
    (z0 : Definition51FullConfiguration d N) :
    link.physicalOwnerNoninteractionFactor Hprev part index z0 =
      link.realization.retainedAllowedPrimeAmbientFactor
        (link.physicalOwnerAllowedPrimeIndexEquiv Hprev part index).1 z0 := by
  let value (entry :
      Σ ownerPart : OwnerPart,
        Definition510RetainedPotentialPairRealization
          (definition514ActualComponentOneLayerMolecule
            link.realization.retainedExactFAtRoot Hprev ownerPart)
          (link.realization.retainedActualComponentCarrierBoundary Hprev ownerPart).clusters) :
      ℝ :=
    1 - penroseEventIndicator
      (∃ context : Definition57FixedInteractionContext link.realization.truncated
        ((link.realization.retainedActualComponentCarrierBoundary Hprev entry.1
          ).clusters.molecule entry.2.first.1)
        ((link.realization.retainedActualComponentCarrierBoundary Hprev entry.1
          ).clusters.molecule entry.2.second.1) z0,
        Definition53EdgeInteraction context.toDefinition53InteractionContext
          entry.2.firstEdge entry.2.secondEdge)
  let original := (link.physicalOwnerAllowedPrimeIndexEquiv Hprev part index).1
  change value ⟨part, link.physicalOwnerAllowedPrimePair Hprev part index⟩ =
    link.realization.allowedPrimeNoninteractionFactor original z0
  have pairValue := congrArg value (link.physicalOwnerAllowedPrimePair_sigma_eq Hprev part index)
  exact pairValue.trans
    (link.realization.retainedActualComponentAllowedPrime_noninteractionFactor_eq
      Hprev original z0).symm

/-- Off either full local cluster event the actual factor is exactly one;
no separate convention or context-existence premise is imposed. -/
theorem physicalOwnerNoninteractionFactor_eq_one_of_not_events
    (part : OwnerPart)
    (index : {pair : Definition510LabeledPossibleOverlap
        (link.physicalOwnerBaseMolecule Hprev part) //
      pair ∈ link.physicalOwnerAllowedPrime Hprev part})
    (z0 : Definition51FullConfiguration d N)
    (notEvents : ¬ Definition53TruncatedMoleculeEvent link.realization.truncated
        ((link.realization.retainedActualComponentCarrierBoundary Hprev part).clusters.molecule
          (link.physicalOwnerAllowedPrimePair Hprev part index).first.1) z0 ∨
      ¬ Definition53TruncatedMoleculeEvent link.realization.truncated
        ((link.realization.retainedActualComponentCarrierBoundary Hprev part).clusters.molecule
          (link.physicalOwnerAllowedPrimePair Hprev part index).second.1) z0) :
    link.physicalOwnerNoninteractionFactor Hprev part index z0 = 1 := by
  have absent : ¬ (∃ context : Definition57FixedInteractionContext
      link.realization.truncated
        ((link.realization.retainedActualComponentCarrierBoundary Hprev part).clusters.molecule
          (link.physicalOwnerAllowedPrimePair Hprev part index).first.1)
        ((link.realization.retainedActualComponentCarrierBoundary Hprev part).clusters.molecule
          (link.physicalOwnerAllowedPrimePair Hprev part index).second.1) z0,
      Definition53EdgeInteraction context.toDefinition53InteractionContext
        (link.physicalOwnerAllowedPrimePair Hprev part index).firstEdge
        (link.physicalOwnerAllowedPrimePair Hprev part index).secondEdge) := by
    rintro ⟨context, _⟩
    rcases notEvents with firstAbsent | secondAbsent
    · exact firstAbsent ⟨context.firstReduction⟩
    · exact secondAbsent ⟨context.secondReduction⟩
  simp only [physicalOwnerNoninteractionFactor, penroseEventIndicator, ite_eq_right absent, sub_zero]
/-- Product of the actual fixed-part factors over the independently
computed physical local AL-prime carrier. Empty carriers give one. -/
def physicalOwnerNoninteractionMultiplier (part : OwnerPart)
    (z0 : Definition51FullConfiguration d N) : ℝ := by
  letI : Fintype {pair : Definition510LabeledPossibleOverlap
      (link.physicalOwnerBaseMolecule Hprev part) //
    pair ∈ link.physicalOwnerAllowedPrime Hprev part} := Fintype.ofFinite _
  exact ∏ index : {pair : Definition510LabeledPossibleOverlap
      (link.physicalOwnerBaseMolecule Hprev part) //
    pair ∈ link.physicalOwnerAllowedPrime Hprev part},
    link.physicalOwnerNoninteractionFactor Hprev part index z0

/-- The COMPLETE original multiplier is the outer product of the actual
fixed-part physical local multipliers, at the SAME full ambient input. -/
theorem allowedPrimeNoninteractionMultiplier_eq_physicalOwnerMultiplierProduct
    (z0 : Definition51FullConfiguration d N) :
    link.realization.allowedPrimeNoninteractionMultiplier z0 =
      ∏ part : OwnerPart, link.physicalOwnerNoninteractionMultiplier Hprev part z0 := by
  rw [link.allowedPrimeNoninteractionMultiplier_eq_physicalOwnerFactorProduct Hprev z0]
  apply Finset.prod_congr rfl
  intro part _
  unfold physicalOwnerNoninteractionMultiplier
  letI : Fintype {pair : Definition510LabeledPossibleOverlap
      (link.physicalOwnerBaseMolecule Hprev part) //
    pair ∈ link.physicalOwnerAllowedPrime Hprev part} := Fintype.ofFinite _
  apply Finset.prod_congr rfl
  intro index _
  let original := (link.physicalOwnerAllowedPrimeIndexEquiv Hprev part index).1
  exact (link.realization.retainedActualComponentAllowedPrime_noninteractionFactor_eq
    Hprev original z0).symm.trans
      (link.physicalOwnerNoninteractionFactor_eq_original Hprev part index z0).symm

end Definition510Equation529PhysicalRegularSplitRetainedBoundaryLink

end

end Boltzmann.HardSphere
