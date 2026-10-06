module

public import Boltzmann.Estimates.Prop1213ActualComponentReflection
public import Boltzmann.Estimates.Prop1213ActualTotalComponentGrowth

/-!
# Missing physical roots are charged to actual component splitting

The original source supplies a root in each complete physical component.
Its SAME line survives the prefix and lies in a rooted current component
which collapses to that original owner. Hence at least the original number
of components remain rooted. Only the actual increase can be rootless.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule
open scoped BigOperators

/-- Complete physical components containing a genuinely crossing line.
Empty-line components use their literal line owner too. -/
noncomputable def q1213RootedPhysicalComponents (data : MoleculeData)
    (layer : AtomLayer data.layers.bounds) : Finset (data.ExactLayerComponent layer) := by
  classical
  exact Finset.univ.filter fun component => ∃ line : data.ExactLayerLine layer,
    data.layers.LineCrossesAt line.val layer ∧ data.exactLayerComponentOfLine layer line = component

/-- The complementary current components really have no crossing root;
no target Clause (1b) is asserted. -/
noncomputable def q1213UnrootedPhysicalComponents (data : MoleculeData)
    (layer : AtomLayer data.layers.bounds) : Finset (data.ExactLayerComponent layer) := by
  classical
  exact Finset.univ \ q1213RootedPhysicalComponents data layer

/-- The original source roots yield a surjection from current rooted
components onto original complete components, through the SAME collapse. -/
theorem q1213_actual_prefix_rooted_count_ge_original
    {parameters : MoleculeData.Definition320Parameters} (M N : LabeledMolecule)
    (member : MoleculeData.ExactIsFRepresentative parameters M)
    (trace : ODeletionPrefix M.data N.data) (layer : AtomLayer M.data.layers.bounds) :
    Nat.card (M.data.ExactLayerComponent layer) ≤
      (q1213RootedPhysicalComponents N.data (AtomLayer.cast trace.bounds_eq layer)).card := by
  classical
  let target := AtomLayer.cast trace.bounds_eq layer
  let collapse : {component // component ∈ q1213RootedPhysicalComponents N.data target} →
      M.data.ExactLayerComponent layer := fun component => q1213ActualComponentCollapse trace layer component.val
  have roots := (layerCut_componentsContainRoot_iff M layer).mpr
    (layerCut_componentsContainRoot_of_exactF M member layer)
  have onto : Function.Surjective collapse := by
    intro component
    obtain ⟨line, crossing, owner⟩ := roots component
    let mapped := trace.exactLayerLineEquiv layer line
    have targetCrossing : N.data.layers.LineCrossesAt mapped.val target := by
      rw [ODeletionPrefix.exactLayerLineEquiv_val]
      exact (q1213_actual_prefix_line_crosses trace layer line.val).mpr crossing
    let current := N.data.exactLayerComponentOfLine target mapped
    have rooted : current ∈ q1213RootedPhysicalComponents N.data target :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, mapped, targetCrossing, rfl⟩
    refine ⟨⟨current, rooted⟩, ?_⟩
    exact (q1213_actual_component_collapse_owner trace layer line).trans owner
  have bound := Nat.card_le_card_of_surjective collapse onto
  simpa only [Nat.card_eq_fintype_card, Fintype.card_coe] using bound

/-- Every rootless current component is paid by actual component growth,
with its original rooted-component inventory retained in the inequality. -/
theorem q1213_actual_prefix_unrooted_count_add_original_le
    {parameters : MoleculeData.Definition320Parameters} (M N : LabeledMolecule)
    (member : MoleculeData.ExactIsFRepresentative parameters M)
    (trace : ODeletionPrefix M.data N.data) (layer : AtomLayer M.data.layers.bounds) :
    (q1213UnrootedPhysicalComponents N.data (AtomLayer.cast trace.bounds_eq layer)).card +
        Nat.card (M.data.ExactLayerComponent layer) ≤
      Nat.card (N.data.ExactLayerComponent (AtomLayer.cast trace.bounds_eq layer)) := by
  classical
  have rooted := q1213_actual_prefix_rooted_count_ge_original M N member trace layer
  have inside := Finset.card_le_card (Finset.subset_univ
    (q1213RootedPhysicalComponents N.data (AtomLayer.cast trace.bounds_eq layer)))
  simp only [q1213UnrootedPhysicalComponents, Finset.card_sdiff, Finset.inter_univ,
    Finset.card_univ, Nat.card_eq_fintype_card] at rooted inside ⊢
  omega

end Boltzmann.HardSphere
