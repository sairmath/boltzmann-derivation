module

public import Boltzmann.HardSphere.PhysicalOwnerAllowedPrimePair
public import Boltzmann.HardSphere.Definition529ActualComponentInteractionContext

/-!
# Genuine contexts for independently computed physical owner AL-prime

Each index belongs to the independently recomputed physical local AL-prime.
Its actual potential pair lives on the FIXED requested retained component
and the same complete cluster reconstruction family. The proved equality
of WHOLE dependent potential-pair structures identifies this pair with the
existing actual component pair of the corresponding original owner index.

Transporting the existing two-full-events context constructor along that
equality constructs a genuine fixed interaction context for the fixed pair.
It retains disjoint supports, both complete reduction witnesses, and the
composed-trajectory admissibility at the SAME truncated dynamics and full
ambient initial configuration. No edge-interaction event is required.

No pair identity is inferred from source-edge laws; no source-map
injectivity, new alignment, or context-existence premise is used. The
existing full physical split link stays explicit. This is one actual
context field, not a new local retained boundary, associated transport,
prescribed flow, or operator factorization.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule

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
    (part : Option (Definition514SingleRoot link.realization.retainedExactFAtRoot Hprev))
    (index : {pair : Definition510LabeledPossibleOverlap
        (link.physicalOwnerBaseMolecule Hprev part) //
      pair ∈ link.physicalOwnerAllowedPrime Hprev part})

local notation "Pair" => link.physicalOwnerAllowedPrimePair Hprev part index
local notation "Boundary" => link.realization.retainedActualComponentCarrierBoundary Hprev part
local notation "First" => Definition57ExactClusterReconstructionFamily.molecule
  (Definition57ExactEquation510CarrierBoundary.clusters Boundary)
  (Sigma.fst (Definition510RetainedPotentialPairRealization.first Pair))
local notation "Second" => Definition57ExactClusterReconstructionFamily.molecule
  (Definition57ExactEquation510CarrierBoundary.clusters Boundary)
  (Sigma.fst (Definition510RetainedPotentialPairRealization.second Pair))

/-- Two COMPLETE actual local cluster events construct a genuine context
for the fixed actual pair of the independently computed local AL-prime index. -/
def physicalOwnerAllowedPrimeInteractionContext
    (z0 : Definition51FullConfiguration d N)
    (firstEvent : Definition53TruncatedMoleculeEvent link.realization.truncated First z0)
    (secondEvent : Definition53TruncatedMoleculeEvent link.realization.truncated Second z0) :
    Definition57FixedInteractionContext link.realization.truncated First Second z0 := by
  let buildContext (entry :
      Σ ownerPart : Option
          (Definition514SingleRoot link.realization.retainedExactFAtRoot Hprev),
        Definition510RetainedPotentialPairRealization
          (definition514ActualComponentOneLayerMolecule
            link.realization.retainedExactFAtRoot Hprev ownerPart)
          (link.realization.retainedActualComponentCarrierBoundary Hprev ownerPart).clusters) :
      Type :=
    Definition53TruncatedMoleculeEvent link.realization.truncated
        ((link.realization.retainedActualComponentCarrierBoundary Hprev entry.1
          ).clusters.molecule entry.2.first.1) z0 →
      Definition53TruncatedMoleculeEvent link.realization.truncated
        ((link.realization.retainedActualComponentCarrierBoundary Hprev entry.1
          ).clusters.molecule entry.2.second.1) z0 →
      Definition57FixedInteractionContext link.realization.truncated
        ((link.realization.retainedActualComponentCarrierBoundary Hprev entry.1
          ).clusters.molecule entry.2.first.1)
        ((link.realization.retainedActualComponentCarrierBoundary Hprev entry.1
          ).clusters.molecule entry.2.second.1) z0
  let original := (link.physicalOwnerAllowedPrimeIndexEquiv Hprev part index).1
  have atOriginal : buildContext
      ⟨link.realization.allowedPrimeComponentPart Hprev original,
        link.realization.retainedActualComponentAllowedPrimePair Hprev original⟩ :=
    link.realization.retainedActualComponentAllowedPrimeInteractionContext Hprev original z0
  have wholePair := link.physicalOwnerAllowedPrimePair_sigma_eq Hprev part index
  exact (Eq.mp (congrArg buildContext wholePair.symm) atOriginal) firstEvent secondEvent

/-- A genuine context exists exactly when BOTH full cluster events hold;
this does not require that the displayed raw edges interact. -/
theorem physicalOwnerAllowedPrimeInteractionContext_nonempty_iff
    (z0 : Definition51FullConfiguration d N) :
    Nonempty (Definition57FixedInteractionContext link.realization.truncated First Second z0) ↔
      Definition53TruncatedMoleculeEvent link.realization.truncated First z0 ∧
        Definition53TruncatedMoleculeEvent link.realization.truncated Second z0 := by
  constructor
  · rintro ⟨context⟩
    exact ⟨⟨context.firstReduction⟩, ⟨context.secondReduction⟩⟩
  · rintro ⟨firstEvent, secondEvent⟩
    exact ⟨link.physicalOwnerAllowedPrimeInteractionContext Hprev part index z0
      firstEvent secondEvent⟩

end Definition510Equation529PhysicalRegularSplitRetainedBoundaryLink

end

end Boltzmann.HardSphere
