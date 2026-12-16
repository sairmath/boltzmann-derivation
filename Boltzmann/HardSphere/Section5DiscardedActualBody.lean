module

public import Boltzmann.HardSphere.Section5RestrictedCSelectedConditions

/-!
# The original discarded forest multiplier is the actual C BODY

Both original finite products are reindexed without changing any physical
edge. The resulting indicator belongs to the literal complementary C-base
on its inherited ambient labels, in both forest regimes.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.HardSphere.Section5ActualAE.Topological
open Classical MeasureTheory Boltzmann.Molecule Boltzmann.Combinatorics
open scoped NNReal BigOperators
noncomputable section

variable {d N ell s : ℕ} {parameters : Definition57Parameters} {s_le_N : s ≤ N}
  (split : Definition510Equation525526PhysicalSplitBoundary N ell s parameters s_le_N)

/-- The original finite index complement is exactly the discarded region. -/
theorem sourceDiscardedIndex_mem_iff
    (index : Definition55ComponentLabel (definition55AmbientComponentCount (retainedBaseOriginal split))) :
    definition46ParticleLabelEquivFin _ index ∈ Finset.univ \ sourceRetainedComponentIndices split.source ↔
      definition55AmbientComponentEnumeration (retainedBaseOriginal split) index ∈ discardedBaseRegion split := by
  have retained : definition46ParticleLabelEquivFin _ index ∈ sourceRetainedComponentIndices split.source ↔
      index ∈ definition510RetainedComponentLabelSet (retainedBaseOriginal split) s_le_N
        (definition55CanonicalIndexedComponentFamily (retainedBaseOriginal split)) split.source.2.1 := by
    change (definition46ParticleLabelEquivFin _) index ∈ Finset.map (definition46ParticleLabelEquivFin _).toEmbedding _ ↔ _
    rw [Finset.mem_map]
    constructor
    · rintro ⟨other, member, same⟩
      exact (definition46ParticleLabelEquivFin _).injective same ▸ member
    · intro member
      exact ⟨index, member, rfl⟩
  rw [Finset.mem_sdiff, retained, definition510_memRetainedComponentLabelSet_iff]
  simp only [discardedBaseRegion, Finset.mem_sdiff, Finset.mem_univ, true_and]
  rfl

/-- The original discarded-internal overlap set retains exactly the two
original endpoints in the discarded region, with either physical orientation. -/
theorem sourceDiscardedOverlap_mem_iff (overlap : Definition510PossibleOverlap (retainedBaseOriginal split)) :
    overlap ∈ definition510DiscardedInternalOverlapSet (retainedBaseOriginal split)
        s_le_N parameters.Lambda split.source.2.1 ↔
      (retainedBaseOriginal split).1.data.incidence.moleculeComponentOfEdge overlap.firstEdge ∈ discardedBaseRegion split ∧
      (retainedBaseOriginal split).1.data.incidence.moleculeComponentOfEdge overlap.secondEdge ∈ discardedBaseRegion split := by
  let data := definition510RootedTruncatedPenroseData (retainedBaseOriginal split) s_le_N
  change overlap ∈ data.discardedInternalEdges (definition510PossibleOverlapSet (retainedBaseOriginal split)) split.source.2.1.1 ↔ _
  rw [data.mem_discardedInternalEdges_iff]
  simp only [definition510PossibleOverlapSet, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨first, firstMember, second, secondMember, joined⟩
    have endpoints : data.EdgeJoins overlap
        ((retainedBaseOriginal split).1.data.incidence.moleculeComponentOfEdge overlap.firstEdge)
        ((retainedBaseOriginal split).1.data.incidence.moleculeComponentOfEdge overlap.secondEdge) := rfl
    rcases joined.order_eq_or_swap endpoints with aligned | swapped
    · exact ⟨aligned.1 ▸ firstMember, aligned.2 ▸ secondMember⟩
    · exact ⟨swapped.2 ▸ secondMember, swapped.1 ▸ firstMember⟩
  · rintro ⟨firstMember, secondMember⟩
    exact ⟨_, firstMember, _, secondMember, rfl⟩

variable (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)

/-- The actual original discarded multiplier is exactly the selected
possible-overlap multiplier; all labels and overlap identities are original. -/
theorem sourceDiscardedForestFactor_eq_selectedWeight (initial : Definition51FullConfiguration d N) :
    sourceDiscardedForestFactor hd positive tau split.source initial =
      actualSelectedPossibleOverlapWeight (retainedBaseOriginal split) hd positive parameters.Lambda parameters.Gamma
        (fun index => definition55AmbientComponentEnumeration (retainedBaseOriginal split) index ∈ discardedBaseRegion split)
        tau initial := by
  unfold sourceDiscardedForestFactor actualSelectedPossibleOverlapWeight
  apply congrArg₂ (· * ·)
  · rw [← Fintype.prod_ite_mem]
    rw [← (definition46ParticleLabelEquivFin
      (definition55AmbientComponentCount (retainedBaseOriginal split))).prod_comp]
    apply Finset.prod_congr rfl
    intro index _
    simp only [sourceDiscardedIndex_mem_iff split, sourceComponentBodyFactor, Definition55IndexedComponentFamily.componentAtFin,
      Equiv.symm_apply_apply]
    split_ifs <;> rfl
  · rw [← Fintype.prod_ite_mem]
    apply Finset.prod_congr rfl
    intro overlap _
    simp only [sourceDiscardedOverlap_mem_iff split overlap]
    have endpoint (edge : (retainedBaseOriginal split).1.data.incidence.Edge) :
        definition55AmbientComponentEnumeration (retainedBaseOriginal split)
          (definition510Equation527ComponentIndexOfEdge
            (definition55CanonicalIndexedComponentFamily (retainedBaseOriginal split)) edge) =
          (retainedBaseOriginal split).1.data.incidence.moleculeComponentOfEdge edge :=
      (definition55AmbientComponentEnumeration (retainedBaseOriginal split)).apply_symm_apply _
    simp only [endpoint]

/-- The SAME discarded forest factor is the actual BODY indicator on its
literal complementary physical particle subset, for regular and error terms. -/
theorem ae_sourceDiscardedForestFactor_eq_body :
    ∀ᵐ initial : Definition51FullConfiguration d N ∂volume,
      sourceDiscardedForestFactor hd positive tau split.source initial =
        if actualTopologicalMoleculeEvent hd positive parameters.Lambda parameters.Gamma tau.1
          (restrictedCBaseMolecule (retainedBaseOriginal split) (discardedBaseRegion split)) initial then 1 else 0 := by
  filter_upwards [ae_selectedPossibleOverlapWeight_eq_restrictedBody
    (retainedBaseOriginal split) (discardedBaseRegion split) hd positive parameters.Lambda parameters.Gamma tau]
    with initial equal
  rw [sourceDiscardedForestFactor_eq_selectedWeight split hd positive tau initial]
  exact equal

end
end Boltzmann.HardSphere.Section5ActualAE.Topological
