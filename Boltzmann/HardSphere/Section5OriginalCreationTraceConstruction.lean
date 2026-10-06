module

public import Boltzmann.HardSphere.RootedPenroseCreationTrace
public import Boltzmann.Molecule.ODeletionSameAtomTargetIso

/-!
# Recover the original tagged creation trace from actual surgeries

A reverse deletion already supplies actual one-step creation certificates.
Their literal cumulative original-edge pairs determine the tags. The old
site-swap operation puts each pair in the paper's physical orientation,
without changing its carriers or its cumulative edge map. Exact coverage
and no repetition then construct the original overlap schedule and trace.
No second quotient, counting multiplicity or additional schedule index is
introduced.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.HardSphere
open Classical Boltzmann.Molecule
noncomputable section

namespace LabeledOCreationChain

/-- Original unordered edge pairs of every actual creation step, read
through that step's complete preceding deletion map. -/
def originalEdgePairs {start target : LabeledMolecule}
    (chain : LabeledOCreationChain start target) : List (Sym2 start.data.incidence.Edge) :=
  match chain with
  | .nil => []
  | .snoc prior created => prior.originalEdgePairs ++
      [Sym2.mk (prior.edgeToStart created.creation.firstReplacement)
        (prior.edgeToStart created.creation.secondReplacement)]

end LabeledOCreationChain

private def swappedCreation {source target : LabeledMolecule}
    (created : LabeledOCreation source target) : LabeledOCreation source target where
  creation := created.creation.swapSite
  labels_eq := created.labels_eq

private theorem tagged_chain
    {N ell : ℕ} (base : Definition55FullOneLayerCMolecule N ell)
    {target : LabeledMolecule}
    (chain : LabeledOCreationChain (definition510BaseLabeledMolecule base) target)
    (covered : ∀ pair ∈ chain.originalEdgePairs,
      ∃ overlap : Definition510PossibleOverlap base,
        Sym2.mk overlap.firstEdge overlap.secondEdge = pair) :
    ∃ (ordered : List (Definition510PossibleOverlap base))
      (oriented : LabeledOCreationChain (definition510BaseLabeledMolecule base) target),
      Nonempty (Definition510TaggedCreationChain base oriented ordered) ∧
      oriented.edgeToStart = chain.edgeToStart ∧
      ordered.map (fun overlap => Sym2.mk overlap.firstEdge overlap.secondEdge) =
        chain.originalEdgePairs := by
  induction chain with
  | nil => exact ⟨[], .nil, ⟨.nil⟩, rfl, rfl⟩
  | @snoc current target prior created ih =>
      have priorCovered : ∀ pair ∈ prior.originalEdgePairs,
          ∃ overlap : Definition510PossibleOverlap base,
            Sym2.mk overlap.firstEdge overlap.secondEdge = pair := by
        intro pair member
        exact covered pair (List.mem_append_left _ member)
      obtain ⟨ordered, oriented, ⟨tagged⟩, sameMap, pairRead⟩ := ih priorCovered
      obtain ⟨overlap, samePair⟩ := covered
        (Sym2.mk (prior.edgeToStart created.creation.firstReplacement)
          (prior.edgeToStart created.creation.secondReplacement))
        (List.mem_append_right _ (List.mem_cons_self ..))
      rcases Sym2.eq_iff.mp samePair with direct | swapped
      · refine ⟨ordered ++ [overlap], oriented.snoc created,
          ⟨tagged.snoc overlap created ?_ ?_⟩, ?_, ?_⟩
        · rw [sameMap]; exact direct.1.symm
        · rw [sameMap]; exact direct.2.symm
        · funext edge
          exact congrFun sameMap (created.creation.edgeMap edge)
        · simp only [List.map_append, List.map_cons, List.map_nil, pairRead,
            LabeledOCreationChain.originalEdgePairs, samePair]
          rfl
      · let exchanged := swappedCreation created
        refine ⟨ordered ++ [overlap], oriented.snoc exchanged,
          ⟨tagged.snoc overlap exchanged ?_ ?_⟩, ?_, ?_⟩
        · change oriented.edgeToStart created.creation.secondReplacement = overlap.firstEdge
          rw [sameMap]; exact swapped.1.symm
        · change oriented.edgeToStart created.creation.firstReplacement = overlap.secondEdge
          rw [sameMap]; exact swapped.2.symm
        · funext edge
          exact congrFun sameMap (created.creation.edgeMap edge)
        · simp only [List.map_append, List.map_cons, List.map_nil, pairRead,
            LabeledOCreationChain.originalEdgePairs, samePair]
          rfl

/-- Actual reverse surgeries with exact original edge-pair coverage and
no repeated pair give an ORIGINAL Definition-5.10 creation trace. The only
changes are swaps of named strands inside existing surgery certificates;
the target molecule and the complete cumulative edge map are retained. -/
theorem exists_originalCreationTrace_of_edgePairs
    {N ell : ℕ} (base : Definition55FullOneLayerCMolecule N ell)
    (G : Finset (Definition510PossibleOverlap base)) {target : LabeledMolecule}
    (chain : LabeledOCreationChain (definition510BaseLabeledMolecule base) target)
    (noRepeatedPair : chain.originalEdgePairs.Nodup)
    (exactPairs : ∀ pair,
      pair ∈ chain.originalEdgePairs ↔
        ∃ overlap ∈ G, Sym2.mk overlap.firstEdge overlap.secondEdge = pair) :
    ∃ (schedule : Definition510OverlapSchedule base G)
      (trace : Definition510CreationTrace base G schedule target),
      trace.chain.edgeToStart = chain.edgeToStart := by
  have covered : ∀ pair ∈ chain.originalEdgePairs,
      ∃ overlap : Definition510PossibleOverlap base,
        Sym2.mk overlap.firstEdge overlap.secondEdge = pair := by
    intro pair member
    obtain ⟨overlap, _, equal⟩ := (exactPairs pair).mp member
    exact ⟨overlap, equal⟩
  obtain ⟨ordered, oriented, tagged, sameMap, pairRead⟩ := tagged_chain base chain covered
  have distinct : ordered.Nodup := by
    have mapped : (ordered.map (fun overlap => Sym2.mk overlap.firstEdge overlap.secondEdge)).Nodup :=
      pairRead.symm ▸ noRepeatedPair
    exact List.Nodup.of_map _ mapped
  have covers : ordered.toFinset = G := by
    ext overlap
    rw [List.mem_toFinset]
    constructor
    · intro member
      have inPairs : Sym2.mk overlap.firstEdge overlap.secondEdge ∈ chain.originalEdgePairs := by
        rw [← pairRead]
        exact List.mem_map.mpr ⟨overlap, member, rfl⟩
      obtain ⟨other, inG, equal⟩ := (exactPairs _).mp inPairs
      have same := definition510PossibleOverlap_edgePair_injective base equal
      exact same ▸ inG
    · intro member
      have inPairs := (exactPairs (Sym2.mk overlap.firstEdge overlap.secondEdge)).mpr
        ⟨overlap, member, rfl⟩
      rw [← pairRead] at inPairs
      obtain ⟨other, inOrdered, equal⟩ := List.mem_map.mp inPairs
      have same := definition510PossibleOverlap_edgePair_injective base equal
      exact same ▸ inOrdered
  let schedule : Definition510OverlapSchedule base G := ⟨ordered, distinct, covers⟩
  exact ⟨schedule, ⟨oriented, Classical.choice tagged⟩, sameMap⟩

end
end Boltzmann.HardSphere
