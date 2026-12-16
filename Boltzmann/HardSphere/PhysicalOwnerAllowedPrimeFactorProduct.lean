module

public import Boltzmann.HardSphere.PhysicalOwnerAllowedPrimeIndexEquiv
public import Boltzmann.HardSphere.Definition529ActualComponentAllowedPrimeFactorProduct

/-!
# Genuine owner-local factors indexed by recomputed physical AL-prime

The local index set is the independently recomputed physical AL-prime of
the canonical ORIGINAL-base restriction to the exact retained owner region.
Its constructed selection forest and its own chosen forbidden regime are
the ones already used by `physicalOwnerAllowedPrime`. The proved index
equivalence maps this entire carrier onto the original actual owner fiber.

Reindexing the existing genuine component-factor theorem therefore gives
the complete original multiplier as a product over these local index sets.
Every factor still states existence of a genuine interaction context for
the actual reconstructed Definition-5.14 owner pair, with the SAME
truncated dynamics and unchanged full ambient configuration. It includes
the neutral value one off either cluster event, and empty fibers contribute
one. No new factor-alignment, context-existence, or support premise enters.

The canonical base C-restriction is not identified with the O-joined owner
molecule. The existing full physical split link remains explicit, and its
factor-locality field is unused. No local equation-(5.29) boundary, local
associated transport, prescribed flow, or operator identity is constructed.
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

local notation "Base" => definition510Equation525PhysicalUnderlyingBase (Sigma.fst split.source)
local notation "Forest" => Sigma.fst (Sigma.snd split.source)
local notation "OriginalIndex" =>
  Definition510AllowedPrimeIndex Base s_le_N parameters.Lambda split.two_le_Lambda Forest
local notation "OwnerPart" =>
  Option (Definition514SingleRoot link.realization.retainedExactFAtRoot Hprev)

/-- The COMPLETE original multiplier is a product of genuine actual
owner-local interaction complements over independently recomputed physical
local AL-prime indices. The index equivalence preserves each literal
original raw pair; the dynamics, ambient input, and actual factors are unchanged. -/
theorem allowedPrimeNoninteractionMultiplier_eq_physicalOwnerFactorProduct
    (z0 : Definition51FullConfiguration d N) :
    link.realization.allowedPrimeNoninteractionMultiplier z0 =
      ∏ part : OwnerPart,
        letI : Fintype {pair : Definition510LabeledPossibleOverlap
            (link.physicalOwnerBaseMolecule Hprev part) //
          pair ∈ link.physicalOwnerAllowedPrime Hprev part} := Fintype.ofFinite _
        ∏ index : {pair : Definition510LabeledPossibleOverlap
            (link.physicalOwnerBaseMolecule Hprev part) //
          pair ∈ link.physicalOwnerAllowedPrime Hprev part},
          let original := (link.physicalOwnerAllowedPrimeIndexEquiv Hprev part index).1
          let pair := link.realization.retainedActualComponentAllowedPrimePair Hprev original
          let boundary := link.realization.retainedActualComponentCarrierBoundary Hprev
            (link.realization.allowedPrimeComponentPart Hprev original)
          1 - penroseEventIndicator
            (∃ context : Definition57FixedInteractionContext link.realization.truncated
              (boundary.clusters.molecule pair.first.1)
              (boundary.clusters.molecule pair.second.1) z0,
              Definition53EdgeInteraction context.toDefinition53InteractionContext
                pair.firstEdge pair.secondEdge) := by
  rw [link.realization.allowedPrimeNoninteractionMultiplier_eq_actualComponentFactorProduct
    Hprev z0]
  apply Finset.prod_congr rfl
  intro part _
  letI : Fintype {pair : Definition510LabeledPossibleOverlap
      (link.physicalOwnerBaseMolecule Hprev part) //
    pair ∈ link.physicalOwnerAllowedPrime Hprev part} := Fintype.ofFinite _
  exact ((link.physicalOwnerAllowedPrimeIndexEquiv Hprev part).prod_comp
    (fun index : {index : OriginalIndex //
        link.realization.allowedPrimeComponentPart Hprev index = part} =>
      let pair := link.realization.retainedActualComponentAllowedPrimePair Hprev index.1
      let boundary := link.realization.retainedActualComponentCarrierBoundary Hprev
        (link.realization.allowedPrimeComponentPart Hprev index.1)
      1 - penroseEventIndicator
        (∃ context : Definition57FixedInteractionContext link.realization.truncated
          (boundary.clusters.molecule pair.first.1)
          (boundary.clusters.molecule pair.second.1) z0,
          Definition53EdgeInteraction context.toDefinition53InteractionContext
            pair.firstEdge pair.secondEdge))).symm

end Definition510Equation529PhysicalRegularSplitRetainedBoundaryLink

end

end Boltzmann.HardSphere
