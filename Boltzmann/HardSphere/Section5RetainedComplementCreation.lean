module

public import Boltzmann.HardSphere.Section5RetainedComplementForest
public import Boltzmann.HardSphere.Section5CreationChainDisjointUnion
public import Boltzmann.Molecule.DisjointUnionNaturality

/-!
# Actual creation after replacing the complementary C-molecule

The retained molecule's existing deletion chain is reversed and lifted
through the literal disjoint union. Its original pair list realizes the
constructed global selection forest. Thus an original creation trace is
produced for every bounded complement, with a complete physical isomorphism
to the requested union; no gluing certificate is assumed.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.HardSphere.Section5ActualAE.Topological
open Classical Boltzmann.Molecule
noncomputable section

variable {N ell s : ℕ} {parameters : Definition57Parameters} {s_le_N : s ≤ N}
  (split : Definition510Equation525526PhysicalSplitBoundary N ell s parameters s_le_N)

/-- Complete deletion preserves precisely the retained physical labels. -/
theorem retainedCanonical_labelSet_eq_base :
    (retainedCanonicalOneLayer split).molecule.labels.labelSet =
      (retainedPhysicalBase split).labels.labelSet := by
  obtain ⟨_, iso, chain, _, _, _⟩ := exists_retainedBase_creationChain split
  exact iso.labelSet_eq.symm.trans chain.labelSet_eq_start

variable (right : Definition57OneLayerMolecule ell)
  (rightLabels : right.molecule.labels.labelSet = Finset.Icc 1 N \ (retainedPhysicalBase split).labels.labelSet)

/-- The literal original retained molecule with the chosen complement. -/
abbrev retainedComplementCreatedUnion : Definition57OneLayerMolecule ell :=
  definition57OneLayerDisjointUnion (retainedCanonicalOneLayer split) right
    (by rw [retainedCanonical_labelSet_eq_base]; exact retainedComplement_labels_disjoint split right rightLabels)

variable (rightC : right.molecule.data.IsCMolecule)
  (rightNoLinks : right.molecule.data.incidence.linkCount = 0)
  (rightBounds : ∀ component, physicalComponentBound right.molecule
    parameters.Lambda parameters.Gamma component)
  (small : (definition510RootedTruncatedPenroseData (retainedBaseOriginal split) s_le_N
    ).AllRootComponentsSmall parameters.Lambda split.source.2.1.1)

local notation "newBase" => definition510Equation525PhysicalUnderlyingBase
  (retainedComplementCBase split right rightLabels rightC rightNoLinks rightBounds)
local notation "newForest" => retainedComplementSelectionForest split right rightLabels rightC rightNoLinks rightBounds small

/-- Every chosen bounded complement admits an ORIGINAL selected creation
trace, and its created target is physically the specified literal union. -/
theorem exists_retainedComplement_creationTrace :
    ∃ (target : LabeledMolecule)
      (_iso : PhysicalLabeledMoleculeIso
        (retainedComplementCreatedUnion split right rightLabels).molecule target)
      (schedule : Definition510OverlapSchedule newBase (newForest).1),
      Nonempty (Definition510CreationTrace newBase (newForest).1 schedule target) := by
  obtain ⟨retained, retainedIso, chain, nodup, pairs⟩ := exists_retainedSelected_creationChain split small
  let bounds := definition57OneLayerDisjointUnion_bounds_eq (retainedCBaseOneLayer split) right
  let disjoint := retainedComplement_labels_disjoint split right rightLabels
  let lifted := chain.disjointUnionInl right.molecule bounds disjoint
  let baseIso : PhysicalLabeledMoleculeIso
      (retainedComplementCUnion split right rightLabels).molecule
      (definition510BaseLabeledMolecule newBase) := {
    dataIso := MoleculeDataIso.refl _
    label_map := fun _ => rfl }
  obtain ⟨target, targetIso, transported, _, pairSquare⟩ := lifted.exists_transportBaseIso baseIso
  have samePairs : transported.originalEdgePairs = lifted.originalEdgePairs := by
    change transported.originalEdgePairs = lifted.originalEdgePairs.map (Sym2.map id) at pairSquare
    simpa only [Sym2.map_id, List.map_id] using pairSquare
  have liftedPairs : lifted.originalEdgePairs = chain.originalEdgePairs.map
      (Sym2.map (RawIncidence.inlEdge (retainedPhysicalBase split).data.incidence right.molecule.data.incidence)) :=
    chain.disjointUnionInl_originalEdgePairs right.molecule bounds disjoint
  have noRepeated : transported.originalEdgePairs.Nodup := by
    rw [samePairs, liftedPairs]
    exact nodup.map (Sym2.map.injective (RawIncidence.inlEdge _ _).injective)
  have exactPairs : ∀ pair, pair ∈ transported.originalEdgePairs ↔
      ∃ overlap ∈ (newForest).1, Sym2.mk overlap.firstEdge overlap.secondEdge = pair := by
    intro pair
    rw [samePairs, liftedPairs, retainedComplementSelectionForest_pairs]
    constructor
    · intro member
      obtain ⟨localPair, localMember, equal⟩ := List.mem_map.mp member
      obtain ⟨overlap, member, pairEq⟩ := (pairs localPair).mp localMember
      exact ⟨overlap, member, (congrArg (Sym2.map (RawIncidence.inlEdge _ _)) pairEq).trans equal⟩
    · rintro ⟨overlap, member, equal⟩
      exact List.mem_map.mpr ⟨Sym2.mk overlap.1.1.1 overlap.1.1.2,
        (pairs _).mpr ⟨overlap, member, rfl⟩, equal⟩
  obtain ⟨schedule, trace, _⟩ := exists_originalCreationTrace_of_edgePairs newBase
    (newForest).1 transported noRepeated exactPairs
  let unionIso : PhysicalLabeledMoleculeIso
      (retainedComplementCreatedUnion split right rightLabels).molecule _ :=
    PhysicalLabeledMoleculeIso.disjointUnion retainedIso (PhysicalLabeledMoleculeIso.refl right.molecule)
      (definition57OneLayerDisjointUnion_bounds_eq (retainedCanonicalOneLayer split) right)
      (chain.bounds_eq_start.trans bounds)
      (by rw [retainedCanonical_labelSet_eq_base]; exact disjoint)
      (by rw [chain.labelSet_eq_start]; exact disjoint)
  exact ⟨target, unionIso.trans targetIso, schedule, ⟨trace⟩⟩

end
end Boltzmann.HardSphere.Section5ActualAE.Topological
