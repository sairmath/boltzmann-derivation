module

public import Boltzmann.HardSphere.Section5OriginalRerootedEvents
public import Boltzmann.HardSphere.Section5TracePaperPairSupport

/-!
# Original paper time realizations under fixed rerooting

Original overlap tags are read from the same lower-edge pair and cumulative
edge map. The existing trace docking then transports each joined-pair contact
with exactly its original O time. This retains the literal paper order.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.HardSphere.Section5ActualAE.Topological
open Classical Boltzmann.Molecule
open scoped NNReal BigOperators
noncomputable section

/-- The same single-layer molecule with only its external root markers changed. -/
def oneLayerReroot {ell : ℕ} (M : Definition57OneLayerMolecule ell) (roots : Finset ℕ) :
    Definition57OneLayerMolecule ell :=
  ⟨definition57RerootLabeledMolecule M.molecule roots, M.layer_positive, M.lowestLayer_eq, M.highestLayer_eq⟩

variable {N ell : ℕ} (base : Definition55FullOneLayerCMolecule N ell)
  (M : Definition57OneLayerMolecule ell)
  {G : Finset (Definition510PossibleOverlap base)} {schedule : Definition510OverlapSchedule base G}
  (trace : Definition510CreationTrace base G schedule M.molecule) (roots : Finset ℕ)

/-- The canonical final-O tag is unchanged because its original edge pair is unchanged. -/
theorem creationTrace_reroot_originalTag (atom : M.molecule.data.incidence.OAtom) :
    ((trace.reroot roots).canonicalTargetOAtomEquivSet atom).1 =
      (trace.canonicalTargetOAtomEquivSet atom).1 := by
  apply definition510PossibleOverlap_edgePair_injective base
  dsimp only
  erw [← (trace.reroot roots).canonicalTargetOAtomEquivSet_bottomEdgePair_map atom,
    ← trace.canonicalTargetOAtomEquivSet_bottomEdgePair_map atom]
  have maps : (trace.reroot roots).edgeToBase = trace.edgeToBase :=
    funext fun edge => trace.chain.reroot_edgeToStart roots edge
  erw [maps]
  rfl

variable {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
  (Lambda Gamma : ℕ) (tau : ℝ≥0) (initial : Definition51FullConfiguration d N)

/-- The entire paper cluster factor is unchanged by the root-marker change. -/
theorem creationTrace_reroot_clusterSupport (width : PositiveLayerWidth) :
    clusterSupportIndicator (oneLayerReroot M roots)
        (definition510CreationTrace_carrierBoundary (oneLayerReroot M roots) (trace.reroot roots))
        hd positive Lambda Gamma width.1 initial =
      clusterSupportIndicator M (definition510CreationTrace_carrierBoundary M trace)
        hd positive Lambda Gamma width.1 initial := by
  erw [creationTrace_clusterSupport_eq_components (rerootFullC base roots) (oneLayerReroot M roots)
    (trace.reroot roots) hd positive Lambda Gamma width initial,
    creationTrace_clusterSupport_eq_components base M trace hd positive Lambda Gamma width initial]
  unfold actualCanonicalComponentIndicatorProduct
  apply Finset.prod_congr rfl
  intro index _
  erw [propext (actualCanonicalComponentEvent_reroot_iff base roots
    (definition55AmbientComponentEnumeration base index) hd positive Lambda Gamma width.1 initial)]
  rfl

/-- The same original O atom has the same joined-pair event at the SAME time,
for independently chosen genuine paper indexings on the two root markings. -/
theorem creationTrace_reroot_joinedPairTimedEvent_iff
    (firstIndex : Definition57ExactPaperOAtomIndexing M)
    (secondIndex : Definition57ExactPaperOAtomIndexing (oneLayerReroot M roots))
    (atom : Definition57LayerOAtom M) (time : ℝ≥0) :
    let firstBoundary := definition510CreationTrace_carrierBoundary M trace
    let secondBoundary := definition510CreationTrace_carrierBoundary (oneLayerReroot M roots) (trace.reroot roots)
    (∃ context : EdgeContext hd positive Lambda Gamma tau
        (joinedPairMolecules (oneLayerReroot M roots) secondBoundary (secondIndex.joinedPair atom)) initial,
      EdgeInteraction context (secondBoundary.joinedPair (secondIndex.joinedPair atom)).firstEdge
          (secondBoundary.joinedPair (secondIndex.joinedPair atom)).secondEdge ∧
        EdgePrecollisionAt context (secondBoundary.joinedPair (secondIndex.joinedPair atom)).firstEdge
          (secondBoundary.joinedPair (secondIndex.joinedPair atom)).secondEdge time) ↔
    (∃ context : EdgeContext hd positive Lambda Gamma tau
        (joinedPairMolecules M firstBoundary (firstIndex.joinedPair atom)) initial,
      EdgeInteraction context (firstBoundary.joinedPair (firstIndex.joinedPair atom)).firstEdge
          (firstBoundary.joinedPair (firstIndex.joinedPair atom)).secondEdge ∧
        EdgePrecollisionAt context (firstBoundary.joinedPair (firstIndex.joinedPair atom)).firstEdge
          (firstBoundary.joinedPair (firstIndex.joinedPair atom)).secondEdge time) := by
  dsimp only
  have first := creationTrace_joinedPairTimedEvent_iff base M trace hd positive Lambda Gamma tau initial firstIndex atom time
  have second := creationTrace_joinedPairTimedEvent_iff (rerootFullC base roots) (oneLayerReroot M roots)
    (trace.reroot roots) hd positive Lambda Gamma tau initial secondIndex atom time
  dsimp only at first second
  erw [creationTrace_reroot_originalTag base M trace roots atom.1] at second
  apply second.trans
  apply Iff.trans _ first.symm
  constructor
  · rintro ⟨context, interaction, contact⟩
    exact ⟨originalOverlapContextUnroot base roots hd positive Lambda Gamma tau initial _ context,
      (originalOverlapContextUnroot_interaction_iff base roots hd positive Lambda Gamma tau initial _ context).mpr interaction,
      (originalOverlapContextUnroot_contact_iff base roots hd positive Lambda Gamma tau initial _ context time).mpr contact⟩
  · rintro ⟨context, interaction, contact⟩
    exact ⟨originalOverlapContextReroot base roots hd positive Lambda Gamma tau initial _ context,
      (originalOverlapContextReroot_interaction_iff base roots hd positive Lambda Gamma tau initial _ context).mpr interaction,
      (originalOverlapContextReroot_contact_iff base roots hd positive Lambda Gamma tau initial _ context time).mpr contact⟩

/-- Transport the genuine realization while keeping every original O time. -/
def PaperOverlapTimeRealization.rerootTrace
    {firstIndex : Definition57ExactPaperOAtomIndexing M}
    (secondIndex : Definition57ExactPaperOAtomIndexing (oneLayerReroot M roots))
    (times : PaperOverlapTimeRealization M (definition510CreationTrace_carrierBoundary M trace)
      hd positive Lambda Gamma tau initial firstIndex) :
    PaperOverlapTimeRealization (oneLayerReroot M roots)
      (definition510CreationTrace_carrierBoundary (oneLayerReroot M roots) (trace.reroot roots))
      hd positive Lambda Gamma tau initial secondIndex := by
  have contacts (atom : Definition57LayerOAtom M) :=
    (creationTrace_reroot_joinedPairTimedEvent_iff base M trace roots hd positive Lambda Gamma tau initial
      firstIndex secondIndex atom (times.overlapTime atom)).mpr
      ⟨(times.interaction atom).context, (times.interaction atom).interaction, times.actualPrecollision atom⟩
  exact {
    interaction := fun atom => ⟨Classical.choose (contacts atom), (Classical.choose_spec (contacts atom)).1⟩
    overlapTime := times.overlapTime
    actualPrecollision := fun atom => (Classical.choose_spec (contacts atom)).2 }

/-- Reverse the same time-preserving realization transport. -/
def PaperOverlapTimeRealization.unrootTrace
    (firstIndex : Definition57ExactPaperOAtomIndexing M)
    {secondIndex : Definition57ExactPaperOAtomIndexing (oneLayerReroot M roots)}
    (times : PaperOverlapTimeRealization (oneLayerReroot M roots)
      (definition510CreationTrace_carrierBoundary (oneLayerReroot M roots) (trace.reroot roots))
      hd positive Lambda Gamma tau initial secondIndex) :
    PaperOverlapTimeRealization M (definition510CreationTrace_carrierBoundary M trace)
      hd positive Lambda Gamma tau initial firstIndex := by
  have contacts (atom : Definition57LayerOAtom M) :=
    (creationTrace_reroot_joinedPairTimedEvent_iff base M trace roots hd positive Lambda Gamma tau initial
      firstIndex secondIndex atom (times.overlapTime atom)).mp
      ⟨(times.interaction atom).context, (times.interaction atom).interaction, times.actualPrecollision atom⟩
  exact {
    interaction := fun atom => ⟨Classical.choose (contacts atom), (Classical.choose_spec (contacts atom)).1⟩
    overlapTime := times.overlapTime
    actualPrecollision := fun atom => (Classical.choose_spec (contacts atom)).2 }

end
end Boltzmann.HardSphere.Section5ActualAE.Topological
