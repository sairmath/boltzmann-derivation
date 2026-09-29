import Boltzmann.HardSphere.Section5CanonicalOwnedInteractions
import Boltzmann.HardSphere.Section5RetainedBaseAllowedPrime

/-!
# Actual AL-prime factors computed inside the retained C-base

Each local possible pair uses the retained base's own reconstructed component
reductions and original raw edges. The actual restriction theorem identifies
it with the original physical factor. Recomputed local AL-prime then supplies
the entire original multiplier, without any discarded component data.
-/
set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.HardSphere.Section5ActualAE.Topological
open Classical Boltzmann.Molecule Boltzmann.Molecule.ComponentRestrictionConstruction
open scoped NNReal BigOperators
noncomputable section

variable {N ell : ℕ} (base : Definition55FullOneLayerCMolecule N ell)

/-- The original C-base in the existing one-layer labeled carrier. -/
def originalCBaseOneLayer : Definition57OneLayerMolecule ell where
  molecule := definition510BaseLabeledMolecule base
  layer_positive := base.1.layer_positive
  lowestLayer_eq := base.1.lowestLayer_eq
  highestLayer_eq := base.1.highestLayer_eq

private def emptyBaseSchedule : Definition510OverlapSchedule base ∅ := ⟨[], List.nodup_nil, rfl⟩

/-- The empty actual creation trace, used only to read original component edges. -/
def originalCBaseEmptyTrace :
    Definition510CreationTrace base ∅ (emptyBaseSchedule base) (originalCBaseOneLayer base).molecule := ⟨.nil, .nil⟩

variable {s : ℕ} {parameters : Definition57Parameters} {s_le_N : s ≤ N}
  (split : Definition510Equation525526PhysicalSplitBoundary N ell s parameters s_le_N)

/-- The actual retained C-base with its unchanged original layer. -/
abbrev retainedCBaseOneLayer := restrictedActualOneLayer (originalCBaseOneLayer (retainedBaseOriginal split))
  (retainedBaseRegion split)

/-- Its genuine complete all-O deletion is the empty deletion of a C-molecule. -/
def retainedCBaseDeletion : AllODeletedCMolecule (retainedCBaseOneLayer split).molecule.data :=
  ⟨(retainedCBaseOneLayer split).molecule.data,
    AllODeletion.done _ (retainedCBaseOneLayer split).molecule.wellFormed
      ((retainedBaseRestriction split).target_isCMolecule (retainedBaseOriginal split).1.isCMolecule)⟩

/-- Every local actual component uses its independently constructed canonical carrier. -/
abbrev retainedCBaseBoundary := restrictedActualLocalBoundary
  (originalCBaseOneLayer (retainedBaseOriginal split)) (retainedBaseRegion split) (retainedCBaseDeletion split)
  (definition510CreationTrace_labelBounds (originalCBaseOneLayer (retainedBaseOriginal split))
    (originalCBaseEmptyTrace (retainedBaseOriginal split)))

variable {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
  (tau : ℝ≥0) (initial : Definition51FullConfiguration d N)

/-- Actual local noninteraction on the two literal retained C-base raw edges. -/
def retainedPhysicalNoninteractionFactor
    (overlap : Definition510LabeledPossibleOverlap (retainedPhysicalBase split)) : ℝ :=
  1 - definition57PropositionIndicator
    (edgeBundleInteraction hd positive parameters.Lambda parameters.Gamma tau initial
      (canonicalOwnedEdgeBundle (retainedCBaseOneLayer split) (retainedCBaseBoundary split)
        (definition57ExactClusterEdgeOfRawEdge (retainedCBaseOneLayer split) overlap.1.1.1))
      (canonicalOwnedEdgeBundle (retainedCBaseOneLayer split) (retainedCBaseBoundary split)
        (definition57ExactClusterEdgeOfRawEdge (retainedCBaseOneLayer split) overlap.1.1.2)))

/-- The local factor is the original physical factor on every input,
including off-event configurations where the noninteraction extension is neutral. -/
theorem retainedPhysicalNoninteractionFactor_eq_original
    (overlap : Definition510LabeledPossibleOverlap (retainedPhysicalBase split)) :
    retainedPhysicalNoninteractionFactor split hd positive tau initial overlap =
      possibleOverlapNoninteractionFactor (retainedBaseOriginal split) hd positive
        parameters.Lambda parameters.Gamma tau (retainedPhysicalPairEmbedding split overlap) initial := by
  let M := originalCBaseOneLayer (retainedBaseOriginal split)
  let trace := originalCBaseEmptyTrace (retainedBaseOriginal split)
  let localM := retainedCBaseOneLayer split
  let original := retainedPhysicalPairEmbedding split overlap
  have compare := restrictedActualOwnedPairInteraction_iff M hd positive parameters.Lambda parameters.Gamma tau initial
    (retainedBaseRegion split) trace.allODeletedCMolecule (retainedCBaseDeletion split)
    (definition510CreationTrace_labelBounds M trace)
    (definition57ExactClusterEdgeOfRawEdge localM overlap.1.1.1)
    (definition57ExactClusterEdgeOfRawEdge localM overlap.1.1.2)
  dsimp only at compare
  rw [definition57ExactClusterEdgeEmbeddingSelectedSource_ofRawEdge,
    definition57ExactClusterEdgeEmbeddingSelectedSource_ofRawEdge] at compare
  erw [canonicalOwnedEdgeBundle_creationTrace M (retainedBaseOriginal split) trace,
    canonicalOwnedEdgeBundle_creationTrace M (retainedBaseOriginal split) trace,
    creationTrace_clusterEdgeBase_raw, creationTrace_clusterEdgeBase_raw] at compare
  change _ ↔ edgeBundleInteraction hd positive parameters.Lambda parameters.Gamma tau initial
    ⟨componentMolecule (retainedBaseOriginal split) original.firstEdge,
      componentEdge (retainedBaseOriginal split) original.firstEdge⟩
    ⟨componentMolecule (retainedBaseOriginal split) original.secondEdge,
      componentEdge (retainedBaseOriginal split) original.secondEdge⟩ at compare
  have read : edgeBundleInteraction hd positive parameters.Lambda parameters.Gamma tau initial
      ⟨componentMolecule (retainedBaseOriginal split) original.firstEdge,
        componentEdge (retainedBaseOriginal split) original.firstEdge⟩
      ⟨componentMolecule (retainedBaseOriginal split) original.secondEdge,
        componentEdge (retainedBaseOriginal split) original.secondEdge⟩ ↔
      PossibleOverlapInteraction (retainedBaseOriginal split) hd positive parameters.Lambda parameters.Gamma
        tau original initial := by
    constructor
    · rintro ⟨_, active⟩
      exact active
    · intro active
      exact ⟨(possibleOverlapMolecules (retainedBaseOriginal split) original).particleSets_disjoint, active⟩
  exact congrArg (fun event => 1 - definition57PropositionIndicator event) (propext (compare.trans read))

variable (small : (definition510RootedTruncatedPenroseData (retainedBaseOriginal split) s_le_N).AllRootComponentsSmall
  parameters.Lambda split.source.2.1.1)

/-- The complete multiplier recomputed from the retained C-base, its own
actual physical forest, and its own actual local interaction factors. -/
def retainedPhysicalAllowedMultiplier : ℝ :=
  ∏ overlap ∈ retainedPhysicalAllowedPrime split small,
    retainedPhysicalNoninteractionFactor split hd positive tau initial overlap

/-- The entire original AL-prime multiplier is intrinsically computed
inside the retained C-base, pointwise and with no omitted pair. -/
theorem retainedPhysicalAllowedMultiplier_eq_original :
    retainedPhysicalAllowedMultiplier split hd positive tau initial small =
      ∏ overlap ∈ definition510PenroseAllowedPrime (retainedBaseOriginal split) s_le_N
        parameters.Lambda split.two_le_Lambda split.source.2.1,
        possibleOverlapNoninteractionFactor (retainedBaseOriginal split) hd positive
          parameters.Lambda parameters.Gamma tau overlap initial := by
  rw [← retainedPhysicalAllowedPrime_map split small, Finset.prod_map]
  unfold retainedPhysicalAllowedMultiplier
  apply Finset.prod_congr rfl
  intro overlap _
  exact retainedPhysicalNoninteractionFactor_eq_original split hd positive tau initial overlap

end
end Boltzmann.HardSphere.Section5ActualAE.Topological
