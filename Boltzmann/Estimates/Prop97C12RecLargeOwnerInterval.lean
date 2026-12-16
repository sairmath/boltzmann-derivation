module

public import Boltzmann.Estimates.Prop97ActualProfileOwnerChoice13Gain

/-!
# The owner family on the completed upper layers (cc, P12.11, J side)

Locked arXiv:2408.07818v3, proof of Proposition 12.5 (printed pp. 132-135:
the pigeonhole "replacing A with L⁻¹·A, we may restrict all these atom pairs
to a single layer", then Choices 1 and 3), as used for the exceptional
`{33A}` molecules of Reduction 1 in the recollision-large case
(Proposition 12.11, printed pp. 140-142).

The existing completed Choice13 gain
`q97_actual_uniform_owner_family_choice13_gain_of_completed` (cc `c4eebd17a`)
asks the deletion prefix to complete the refinement of every layer. On the
recollision-large prefix only the layers strictly above `ℓ1` are completed.
Here the same argument is run with the owner layers inside a supplied set
`chosen` of completed layers: the largest fiber is taken among the layers of
`chosen`, and the existing chosen-layer Choice13 run executes it.

`c12_profile_owner_family_layer_split` splits any pair family by its original
layer into the part strictly above `one` and the rest; one of the two parts
carries at least half of the family.

Nonclaims: no completion, Word, replacement reader or payment is produced
here, and nothing is said about the pairs at or below `one`.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open MoleculeData.GeneralCutComponents
open ActualProfileCutTree ActualProfileCutTree.P818
open Boltzmann.Molecule.RawIncidence.OperationTree.P818
open Proposition97Qualified
open scoped BigOperators

noncomputable section
attribute [local instance] Classical.propDecidable Classical.decEq

/-- Reading a target layer back through the prefix agrees with pushing the
original layer forward. -/
private theorem cast_symm_eq_iff (M N : LabeledMolecule) (trace : ODeletionPrefix M.data N.data)
    (x : AtomLayer N.data.layers.bounds) (y : AtomLayer M.data.layers.bounds) :
    AtomLayer.cast trace.bounds_eq.symm x = y ↔ x = AtomLayer.cast trace.bounds_eq y := by
  constructor
  · intro equal
    apply Subtype.ext
    have values := congrArg Subtype.val equal
    simp only [AtomLayer.val_cast] at values
    simp only [AtomLayer.val_cast]
    exact values
  · intro equal
    apply Subtype.ext
    subst equal
    simp only [AtomLayer.val_cast]

/-- The largest fiber among the owner layers carries at least `1/L` of the family. -/
private theorem owned_family_largest_layer (M N : LabeledMolecule)
    (trace : ODeletionPrefix M.data N.data)
    (chosen : Finset (AtomLayer M.data.layers.bounds)) (nonempty : chosen.Nonempty)
    (family : Finset (N.data.incidence.Atom × N.data.incidence.Atom))
    (owned : ∀ pr ∈ family,
      AtomLayer.cast trace.bounds_eq.symm (N.data.layers.atomLayer pr.1) ∈ chosen)
    (L : ℕ) (layerCount : chosen.card ≤ L) :
    ∃ layer ∈ chosen, family.card ≤ L * (family.filter
      (fun pr => N.data.layers.atomLayer pr.1 = AtomLayer.cast trace.bounds_eq layer)).card := by
  let fibers := fun layer : AtomLayer M.data.layers.bounds =>
    (family.filter (fun pr =>
      N.data.layers.atomLayer pr.1 = AtomLayer.cast trace.bounds_eq layer)).card
  obtain ⟨layer, present, largest⟩ := Finset.exists_max_image chosen fibers nonempty
  have total : family.card = ∑ layer ∈ chosen, fibers layer := by
    rw [Finset.card_eq_sum_card_fiberwise
      (f := fun pr : N.data.incidence.Atom × N.data.incidence.Atom =>
        AtomLayer.cast trace.bounds_eq.symm (N.data.layers.atomLayer pr.1))
      (s := family) (t := chosen) (by intro pr member; exact owned pr member)]
    refine Finset.sum_congr rfl (fun other _ => ?_)
    dsimp only [fibers]
    congr 1
    ext pr
    simp only [Finset.mem_filter]
    rw [cast_symm_eq_iff M N trace]
  refine ⟨layer, present, ?_⟩
  calc
    family.card = ∑ other ∈ chosen, fibers other := total
    _ ≤ ∑ _other ∈ chosen, fibers layer :=
      Finset.sum_le_sum (fun other member => largest other member)
    _ = chosen.card * fibers layer := by
      simp only [Finset.sum_const, nsmul_eq_mul, Nat.cast_id]
    _ ≤ L * fibers layer := Nat.mul_le_mul_right (fibers layer) layerCount

/-- **The completed Choice13 gain with the owner layers inside the completed
set.** The same certificate as
`q97_actual_uniform_owner_family_choice13_gain_of_completed`, when the prefix
completes only the layers of `chosen` and every pair lies in one of them. -/
theorem c12_owner_family_choice13_gain_of_owned_completed
    {parameters : MoleculeData.Definition320Parameters} (M N : LabeledMolecule)
    (trace : ODeletionPrefix M.data N.data)
    (sourceForests : ∀ layer : AtomLayer M.data.layers.bounds,
      M.data.ExactLayerClusterGraphIsForest M.wellFormed layer)
    (chosen : Finset (AtomLayer M.data.layers.bounds)) (nonempty : chosen.Nonempty)
    (sourceCaps : ∀ layer ∈ chosen, ∀ cluster : M.data.ExactLayerCluster layer,
      M.data.exactLayerClusterRecollisionNumber M.wellFormed layer cluster ≤
        (parameters.recollisionCap : ℤ))
    (completed : trace.IsCompletedOriginalLayerRefinement rfl chosen.toList)
    (full : N.data.IsFull) (noTwo : N.data.incidence.NoTwoOvSegments)
    {d : ℕ} (D : N.data.incidence.SplittingData d)
    (support : Set (Definition94Variables d N.data.incidence))
    (constant : N.data.incidence.SegmentConstant support)
    (family : Finset (N.data.incidence.Atom × N.data.incidence.Atom))
    (owned : ∀ pr ∈ family,
      AtomLayer.cast trace.bounds_eq.symm (N.data.layers.atomLayer pr.1) ∈ chosen)
    (evidence : ∀ pr ∈ family,
      N.data.incidence.ActualUniformStrongPairPorts D support pr.1 pr.2 ∧
        N.data.incidence.PrimitivePair N.data.layers pr.1 pr.2)
    (apart : ∀ pr ∈ family, ∀ other ∈ family, pr ≠ other →
      Disjoint (pairAtoms pr) (pairAtoms other))
    (L : ℕ) (lowest : M.data.layers.bounds.ellLo = 1)
    (highest : M.data.layers.bounds.ellHi ≤ L) :
    q97ActualUniformOwnerFamilyChoice13Gain N.data D support family parameters.recollisionCap L := by
  have positive : 0 < L := by
    have nonemptyBounds := M.data.layers.bounds.nonempty
    omega
  have chosenCount : chosen.card ≤ L := by
    have whole : Fintype.card (AtomLayer M.data.layers.bounds) ≤ L := by
      rw [LayerBounds.card_atomLayer, lowest]
      have nonemptyBounds := M.data.layers.bounds.nonempty
      omega
    have inside : chosen.card ≤ Fintype.card (AtomLayer M.data.layers.bounds) := by
      simpa only [Finset.card_univ] using Finset.card_le_card (Finset.subset_univ chosen)
    exact inside.trans whole
  obtain ⟨originalLayer, present, density⟩ :=
    owned_family_largest_layer M N trace chosen nonempty family owned L chosenCount
  let layer := AtomLayer.cast trace.bounds_eq originalLayer
  let fiber := family.filter (fun pr => N.data.layers.atomLayer pr.1 = layer)
  have subset : fiber ⊆ family := Finset.filter_subset _ _
  have onLayer : ∀ pr ∈ fiber,
      N.data.layers.atomLayer pr.1 = AtomLayer.cast trace.bounds_eq originalLayer := by
    intro pr member
    exact (Finset.mem_filter.mp member).2
  have regular := N.data.incidence.isRegular_of_isFull full
  have executed := q1217_source_abc_uniform_completed_original_family_choice13_run
    M N sourceForests chosen sourceCaps trace completed
    originalLayer present regular full noTwo D support constant fiber onLayer
    (fun pr member => evidence pr (subset member))
    (fun pr member other otherMember different =>
      apart pr (subset member) other (subset otherMember) different)
  rcases executed with empty | result
  · exact Or.inl empty
  · obtain ⟨result⟩ := result
    let ctx : GoodnessContext d N.data.incidence := ⟨D.eps, support, N.data.links, N.data.layers⟩
    let gain := fun R : N.data.incidence.proposition1217Run => proposition1217Gain d
      (ctx.goodCount (R.steps.map (fun sa =>
        (CutComponent.remainderOf N.data.incidence sa.1).piece sa.2))) R.fourCount
    have oneCredit := q97_actual_uniform_choice_one_goodCount N.data N.wellFormed regular
      (N.data.layers.atomsAt layer) D support fiber parameters.recollisionCap result
    have first : upsilon d / 2 * (result.selected.card : ℝ) ≤ gain result.one := by
      dsimp only [gain, proposition1217Gain]
      rw [result.oneFour]
      simp only [Nat.cast_zero, mul_zero, sub_zero]
      exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr oneCredit)
        (div_nonneg (upsilon_pos d).le (by norm_num))
    have selected := actual_native_primitive_port_choice13_run_program result
    have raw := q1217_choice13_dense_layer_gain_numeric d parameters.recollisionCap L
      family.card fiber.card result.selected.card
      (ctx.goodCount (result.three.steps.map (fun sa =>
        (CutComponent.remainderOf N.data.incidence sa.1).piece sa.2))) result.three.fourCount
      positive density result.familyBound result.threeFour
    refine Or.inr ⟨layer, result, density,
      q97_actual_primitive_port_run_program N.data d result.one result.oneStart,
      q97_actual_primitive_port_run_program N.data d result.three result.threeStart,
      result.oneEnd.trans result.threeEnd.symm, ?_⟩
    intro chosenRun
    refine ⟨selected.2.1, selected.2.2.1, selected.2.2.2.1, ?_⟩
    calc
      _ ≤ max (upsilon d / 2 * (result.selected.card : ℝ)) (gain result.three) := raw
      _ ≤ max (gain result.one) (gain result.three) := max_le_max first le_rfl
      _ = gain (actualNativePrimitivePortChoice13Run result) := selected.2.2.2.2.2.symm

/-- **Splitting a pair family by its original layer.** The part strictly above
`one` and the rest partition the family; one of them carries half of it. -/
theorem c12_profile_owner_family_layer_split (M N : LabeledMolecule)
    (one : AtomLayer M.data.layers.bounds)
    (family : Finset (N.data.incidence.Atom × N.data.incidence.Atom)) :
    let up := family.filter (fun pr => one.val < (N.data.layers.atomLayer pr.1).val)
    let low := family.filter (fun pr => ¬ one.val < (N.data.layers.atomLayer pr.1).val)
    family.card = up.card + low.card ∧
      (family.card ≤ 2 * up.card ∨ family.card ≤ 2 * low.card) := by
  intro up low
  have total : family.card = up.card + low.card :=
    (Finset.card_filter_add_card_filter_not _).symm
  refine ⟨total, ?_⟩
  by_cases half : low.card ≤ up.card
  · exact Or.inl (by omega)
  · exact Or.inr (by omega)

/-- On the recollision-large prefix, the pairs strictly above `one` lie in the
completed upper layers. -/
theorem c12_recLarge_up_pairs_owned (M N : LabeledMolecule)
    (trace : ODeletionPrefix M.data N.data) (one : AtomLayer M.data.layers.bounds)
    (family : Finset (N.data.incidence.Atom × N.data.incidence.Atom)) :
    ∀ pr ∈ family.filter (fun pr => one.val < (N.data.layers.atomLayer pr.1).val),
      AtomLayer.cast trace.bounds_eq.symm (N.data.layers.atomLayer pr.1) ∈
        (Finset.univ : Finset (AtomLayer M.data.layers.bounds)).filter
          (fun layer => one.val < layer.val) := by
  intro pr member
  have above := (Finset.mem_filter.mp member).2
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, AtomLayer.val_cast]
  exact above

end

end Boltzmann.HardSphere
