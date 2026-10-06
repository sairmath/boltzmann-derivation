module

public import Boltzmann.HardSphere.Section5CanonicalOwnedInteractions
public import Boltzmann.HardSphere.Section5RetainedBaseAllowedPrime

/-!
# Actual AL-prime factors computed inside the retained C-base

Each local possible pair uses the retained base's own reconstructed component
reductions and original raw edges. The actual restriction theorem identifies
it with the original physical factor. Recomputed local AL-prime then supplies
the entire original multiplier, without any discarded component data.
-/

@[expose] public section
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

section GeneralRegion

variable (selected : Finset base.1.data.incidence.MoleculeComponent)

/-- The actual retained C-base with its unchanged original layer. -/
abbrev restrictedCBaseOneLayer := restrictedActualOneLayer (originalCBaseOneLayer base)
  selected

/-- Its genuine complete all-O deletion is the empty deletion of a C-molecule. -/
def restrictedCBaseDeletion : AllODeletedCMolecule (restrictedCBaseOneLayer base selected).molecule.data :=
  ⟨(restrictedCBaseOneLayer base selected).molecule.data,
    AllODeletion.done _ (restrictedCBaseOneLayer base selected).molecule.wellFormed
      ((canonicalComponentRestrictionRealization (definition510BaseLabeledMolecule base).wellFormed selected).target_isCMolecule base.1.isCMolecule)⟩

/-- Every local actual component uses its independently constructed canonical carrier. -/
abbrev restrictedCBaseBoundary := restrictedActualLocalBoundary
  (originalCBaseOneLayer base) selected (restrictedCBaseDeletion base selected)
  (definition510CreationTrace_labelBounds (originalCBaseOneLayer base)
    (originalCBaseEmptyTrace base))

/-- The original raw-edge decoder of the selected physical C-base. -/
def restrictedCBasePairEmbedding :
    Definition510LabeledPossibleOverlap (restrictedCBaseOneLayer base selected).molecule ↪
      Definition510PossibleOverlap base :=
  (definition510RestrictionPossibleOverlapEquivInduced
    (canonicalComponentRestrictionRealization (definition510BaseLabeledMolecule base).wellFormed selected)
    (componentRestrictionLabeling_naming (definition510BaseLabeledMolecule base) selected)).toEmbedding.trans
      (Function.Embedding.subtype fun overlap : Definition510PossibleOverlap base =>
        ∀ component ∈ (definition510PossibleOverlapGraph base).endpoints overlap, component ∈ selected)

variable (Lambda Gamma : ℕ)

variable {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
  (tau : ℝ≥0) (initial : Definition51FullConfiguration d N)

/-- Actual local noninteraction on the two literal retained C-base raw edges. -/
def restrictedCBaseNoninteractionFactor
    (overlap : Definition510LabeledPossibleOverlap (restrictedCBaseOneLayer base selected).molecule) : ℝ :=
  1 - definition57PropositionIndicator
    (edgeBundleInteraction hd positive Lambda Gamma tau initial
      (canonicalOwnedEdgeBundle (restrictedCBaseOneLayer base selected) (restrictedCBaseBoundary base selected)
        (definition57ExactClusterEdgeOfRawEdge (restrictedCBaseOneLayer base selected) overlap.1.1.1))
      (canonicalOwnedEdgeBundle (restrictedCBaseOneLayer base selected) (restrictedCBaseBoundary base selected)
        (definition57ExactClusterEdgeOfRawEdge (restrictedCBaseOneLayer base selected) overlap.1.1.2)))

/-- The local factor is the original physical factor on every input,
including off-event configurations where the noninteraction extension is neutral. -/
theorem restrictedCBaseNoninteractionFactor_eq_original
    (overlap : Definition510LabeledPossibleOverlap (restrictedCBaseOneLayer base selected).molecule) :
    restrictedCBaseNoninteractionFactor base selected Lambda Gamma hd positive tau initial overlap =
      possibleOverlapNoninteractionFactor base hd positive
        Lambda Gamma tau (restrictedCBasePairEmbedding base selected overlap) initial := by
  let M := originalCBaseOneLayer base
  let trace := originalCBaseEmptyTrace base
  let localM := restrictedCBaseOneLayer base selected
  let original := restrictedCBasePairEmbedding base selected overlap
  have compare := restrictedActualOwnedPairInteraction_iff M hd positive Lambda Gamma tau initial
    selected trace.allODeletedCMolecule (restrictedCBaseDeletion base selected)
    (definition510CreationTrace_labelBounds M trace)
    (definition57ExactClusterEdgeOfRawEdge localM overlap.1.1.1)
    (definition57ExactClusterEdgeOfRawEdge localM overlap.1.1.2)
  dsimp only at compare
  rw [definition57ExactClusterEdgeEmbeddingSelectedSource_ofRawEdge,
    definition57ExactClusterEdgeEmbeddingSelectedSource_ofRawEdge] at compare
  erw [canonicalOwnedEdgeBundle_creationTrace M base trace,
    canonicalOwnedEdgeBundle_creationTrace M base trace,
    creationTrace_clusterEdgeBase_raw, creationTrace_clusterEdgeBase_raw] at compare
  change _ ↔ edgeBundleInteraction hd positive Lambda Gamma tau initial
    ⟨componentMolecule base original.firstEdge,
      componentEdge base original.firstEdge⟩
    ⟨componentMolecule base original.secondEdge,
      componentEdge base original.secondEdge⟩ at compare
  have read : edgeBundleInteraction hd positive Lambda Gamma tau initial
      ⟨componentMolecule base original.firstEdge,
        componentEdge base original.firstEdge⟩
      ⟨componentMolecule base original.secondEdge,
        componentEdge base original.secondEdge⟩ ↔
      PossibleOverlapInteraction base hd positive Lambda Gamma
        tau original initial := by
    constructor
    · rintro ⟨_, active⟩
      exact active
    · intro active
      exact ⟨(possibleOverlapMolecules base original).particleSets_disjoint, active⟩
  exact congrArg (fun event => 1 - definition57PropositionIndicator event) (propext (compare.trans read))

end GeneralRegion

variable {s : ℕ} {parameters : Definition57Parameters} {s_le_N : s ≤ N}
  (split : Definition510Equation525526PhysicalSplitBoundary N ell s parameters s_le_N)

/-- The actual retained C-base with its unchanged original layer. -/
abbrev retainedCBaseOneLayer := restrictedCBaseOneLayer (retainedBaseOriginal split) (retainedBaseRegion split)

/-- The retained C-base's genuine complete deletion. -/
def retainedCBaseDeletion : AllODeletedCMolecule (retainedCBaseOneLayer split).molecule.data :=
  restrictedCBaseDeletion (retainedBaseOriginal split) (retainedBaseRegion split)

/-- The retained canonical reconstruction with inherited physical labels. -/
abbrev retainedCBaseBoundary := restrictedCBaseBoundary (retainedBaseOriginal split) (retainedBaseRegion split)

variable {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
  (tau : ℝ≥0) (initial : Definition51FullConfiguration d N)

/-- Actual local noninteraction on the two literal retained C-base raw edges. -/
def retainedPhysicalNoninteractionFactor
    (overlap : Definition510LabeledPossibleOverlap (retainedPhysicalBase split)) : ℝ :=
  restrictedCBaseNoninteractionFactor (retainedBaseOriginal split) (retainedBaseRegion split)
    parameters.Lambda parameters.Gamma hd positive tau initial overlap

/-- The local factor is the original physical factor on every input,
including off-event configurations where the noninteraction extension is neutral. -/
theorem retainedPhysicalNoninteractionFactor_eq_original
    (overlap : Definition510LabeledPossibleOverlap (retainedPhysicalBase split)) :
    retainedPhysicalNoninteractionFactor split hd positive tau initial overlap =
      possibleOverlapNoninteractionFactor (retainedBaseOriginal split) hd positive
        parameters.Lambda parameters.Gamma tau (retainedPhysicalPairEmbedding split overlap) initial :=
  restrictedCBaseNoninteractionFactor_eq_original (retainedBaseOriginal split) (retainedBaseRegion split)
    parameters.Lambda parameters.Gamma hd positive tau initial overlap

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
