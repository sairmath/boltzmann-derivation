module

public import Boltzmann.HardSphere.Section5RetainedAllowedNaturality
public import Boltzmann.HardSphere.Section5CanonicalOwnedPhysical
public import Boltzmann.HardSphere.Section5RetainedBaseActualFactors

/-!
# Actual retained AL-prime multiplier is intrinsic

Transport every potential interaction factor through the retained C-base's
physical isomorphism and reindex the complete proved AL-prime carrier.
The actual product uses no discarded-presentation alignment premise.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.HardSphere.Section5ActualAE.Topological
open Classical Boltzmann.Molecule
open scoped NNReal BigOperators
noncomputable section

variable {N ell s : ℕ} {parameters : Definition57Parameters} {s_le_N : s ≤ N}
  {first second : Definition510Equation525526PhysicalSplitBoundary N ell s parameters s_le_N}
  (iso : PhysicalLabeledMoleculeIso (retainedCanonicalOneLayer first).molecule
    (retainedCanonicalOneLayer second).molecule)
  {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
  (tau : ℝ≥0) (initial : Definition51FullConfiguration d N)

/-- Each actual local noninteraction factor is intrinsic to its physical
terminal pair, including its neutral off-support value. -/
theorem retainedPhysicalNoninteractionFactor_physical
    (overlap : Definition510LabeledPossibleOverlap (retainedPhysicalBase first)) :
    retainedPhysicalNoninteractionFactor first hd positive tau initial overlap =
      retainedPhysicalNoninteractionFactor second hd positive tau initial
        (physicalLabeledOverlapEquiv (retainedBasePhysicalIso iso) overlap) := by
  let firstBounds := restrictedActual_labelBounds (originalCBaseOneLayer (retainedBaseOriginal first))
    (retainedBaseRegion first)
    (definition510CreationTrace_labelBounds (originalCBaseOneLayer (retainedBaseOriginal first))
      (originalCBaseEmptyTrace (retainedBaseOriginal first)))
  let secondBounds := restrictedActual_labelBounds (originalCBaseOneLayer (retainedBaseOriginal second))
    (retainedBaseRegion second)
    (definition510CreationTrace_labelBounds (originalCBaseOneLayer (retainedBaseOriginal second))
      (originalCBaseEmptyTrace (retainedBaseOriginal second)))
  have compare := canonicalPhysical_ownedPairInteraction_iff
    (first := retainedCBaseOneLayer first) (second := retainedCBaseOneLayer second)
    (retainedCBaseDeletion first) (retainedCBaseDeletion second) firstBounds secondBounds
    (retainedBasePhysicalIso iso) hd positive parameters.Lambda parameters.Gamma tau initial
    (definition57ExactClusterEdgeOfRawEdge (retainedCBaseOneLayer first) overlap.1.1.1)
    (definition57ExactClusterEdgeOfRawEdge (retainedCBaseOneLayer first) overlap.1.1.2)
  rw [definition57ExactClusterEdgeEquiv_ofRawEdge, definition57ExactClusterEdgeEquiv_ofRawEdge] at compare
  exact congrArg (fun event => 1 - definition57PropositionIndicator event) (propext compare)

include iso in
/-- The full independently recomputed local AL-prime multiplier agrees
pointwise whenever the retained physical molecules agree. -/
theorem retainedPhysicalAllowedMultiplier_physical
    (firstSmall : (definition510RootedTruncatedPenroseData (retainedBaseOriginal first) s_le_N).AllRootComponentsSmall
      parameters.Lambda first.source.2.1.1)
    (secondSmall : (definition510RootedTruncatedPenroseData (retainedBaseOriginal second) s_le_N).AllRootComponentsSmall
      parameters.Lambda second.source.2.1.1) :
    retainedPhysicalAllowedMultiplier first hd positive tau initial firstSmall =
      retainedPhysicalAllowedMultiplier second hd positive tau initial secondSmall := by
  unfold retainedPhysicalAllowedMultiplier
  rw [← retainedPhysicalAllowedPrime_physical_map iso firstSmall secondSmall, Finset.prod_map]
  apply Finset.prod_congr rfl
  intro overlap _
  exact retainedPhysicalNoninteractionFactor_physical iso hd positive tau initial overlap

end
end Boltzmann.HardSphere.Section5ActualAE.Topological
