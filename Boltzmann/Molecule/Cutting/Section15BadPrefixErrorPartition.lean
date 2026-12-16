module

public import Boltzmann.HardSphere.TruncatedDomain
public import Boltzmann.HardSphere.Definition43ActualAllComponentBounds

/-!
# The actual component-label partition in Definition 4.6

Source: Definition 4.6, equation (4.5). The partition is constructed from
the fibres of the original physical component-owner map on the literal
one-based particle labels. Every component has an actual particle owner,
including isolated empty lines, so these fibres give precisely all
components and not an arbitrary equal-cardinality collection.

This proves the missing finite converse from component bounds to the
existing partition witness. It assumes a nonempty ambient particle set,
as required by the printed index range k in [1:N]. It makes no choice of
history-reduction oracle and no claim about collision endpoints.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere
noncomputable section
open Classical Boltzmann.Molecule

/-- The literal component bounds construct the original unordered
partition witness, with exactly the original physical label fibres. -/
theorem section15Definition46Partition_of_component_bounds
    {N : ℕ} (nonempty : 1 ≤ N) (Lambda Gamma : ℕ)
    (view : Definition43CMoleculePrefixView N)
    (bounds : ∀ component, view.componentParticleLineNumber component ≤ Lambda ∧
      view.componentRecollisionNumber component ≤ (Gamma : ℤ)) :
    Nonempty (Definition46ClusterPartitionWitness Lambda Gamma view) := by
  let owner : Definition46ParticleLabel N → view.Component :=
    fun label => view.componentOfParticle (definition46ParticleLabelEquivFin N label)
  have onto : Function.Surjective owner :=
    (definition43ComponentOfParticle_surjective view).comp
      (definition46ParticleLabelEquivFin N).surjective
  let partition := Finpartition.ofSetoid (Setoid.ker owner)
  have fibreEq (label : Definition46ParticleLabel N) :
      definition46ComponentParticleLabels view (owner label) = partition.part label := by
    ext other
    rw [mem_definition46ComponentParticleLabels, Finpartition.mem_part_ofSetoid_iff_rel]
    change owner other = owner label ↔ owner label = owner other
    exact eq_comm
  have fibreMem (component : view.Component) :
      definition46ComponentParticleLabels view component ∈ partition.parts := by
    obtain ⟨label, rfl⟩ := onto component
    rw [fibreEq]
    exact partition.part_mem.mpr (Finset.mem_univ label)
  let componentMap (component : view.Component) :
      {block : Finset (Definition46ParticleLabel N) // block ∈ partition.parts} :=
    ⟨definition46ComponentParticleLabels view component, fibreMem component⟩
  have bijective : Function.Bijective componentMap := by
    constructor
    · intro first second equal
      obtain ⟨label, labelOwner⟩ := onto first
      have firstMember : label ∈ definition46ComponentParticleLabels view first :=
        (mem_definition46ComponentParticleLabels view first label).mpr labelOwner
      have equalFibres := congrArg Subtype.val equal
      change definition46ComponentParticleLabels view first =
        definition46ComponentParticleLabels view second at equalFibres
      rw [equalFibres] at firstMember
      exact labelOwner.symm.trans
        ((mem_definition46ComponentParticleLabels view second label).mp firstMember)
    · intro block
      obtain ⟨label, member⟩ := partition.nonempty_of_mem_parts block.2
      refine ⟨owner label, ?_⟩
      apply Subtype.ext
      exact (fibreEq label).trans (partition.part_eq_of_mem block.2 member)
  have labelCard : Fintype.card (Definition46ParticleLabel N) = N :=
    (Fintype.card_congr (definition46ParticleLabelEquivFin N)).trans (Fintype.card_fin N)
  have partCountPositive : 1 ≤ partition.parts.card := by
    let label := (definition46ParticleLabelEquivFin N).symm ⟨0, by omega⟩
    have member := partition.part_mem.mpr (Finset.mem_univ label)
    exact Finset.card_pos.mpr ⟨partition.part label, member⟩
  refine ⟨{
    k := partition.parts.card
    k_mem := Finset.mem_Icc.mpr ⟨partCountPositive, ?_⟩
    paperPartition := ⟨partition, rfl⟩
    componentEquiv := Equiv.ofBijective componentMap bijective
    particleLabels_map := fun _ => rfl
    part_size_le := ?_
    recollisionNumber_le := fun component => (bounds component).2 }⟩
  · simpa only [Finset.card_univ, labelCard] using partition.card_parts_le_card
  · intro block member
    obtain ⟨component, equal⟩ := bijective.2 ⟨block, member⟩
    have fibre : definition46ComponentParticleLabels view component = block :=
      congrArg Subtype.val equal
    rw [← fibre, definition46ComponentParticleLabels_card_eq_particleLineNumber]
    exact (bounds component).1

end
end Boltzmann.HardSphere
