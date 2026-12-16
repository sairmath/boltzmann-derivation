module

public import Boltzmann.Molecule.Section14SubleadingInputExpansion

/-!
# The actual mixed input as one product over original bottom ends

Point 2 localizes each original factor independently. This finite product
identity keeps the selected remainder set V, all density factors and the
literal shifted phases; it is used by the actual mixed-input localization.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MoleculeData
open Classical
open scoped BigOperators
noncomputable section

/-- The literal selected-input summand is exactly the single bottom-end
product with the same original whole time-domain indicator. -/
theorem section14SubleadingInputQ_eq_bottom_product {d : ℕ} (data : MoleculeData)
    (tau : PositiveLayerWidth) (f remainder : PhasePoint d → ℝ)
    (V : Finset data.incidence.Edge) (subset : V ⊆ data.incidence.bottomEndEdges)
    (state : Definition73AllEdgeRealAssociatedVariables d data.incidence) :
    data.section14SubleadingInputQ tau f remainder V state =
      if state.2 ∈ definition73RealAssociatedTimeDomain data.layers tau then
        ∏ edge : data.incidence.BottomEnd,
          (if edge.1 ∈ V then remainder else f)
            ((state.1 edge.1).1 + (((data.layers.bounds.ellLo : ℝ) - 1) * (tau.val : ℝ)) •
              (state.1 edge.1).2, (state.1 edge.1).2)
      else 0 := by
  unfold section14SubleadingInputQ
  split_ifs
  · let phase := fun edge : data.incidence.Edge =>
      ((state.1 edge).1 + (((data.layers.bounds.ellLo : ℝ) - 1) * (tau.val : ℝ)) •
        (state.1 edge).2, (state.1 edge).2)
    have reindex := Finset.prod_subtype (p := data.incidence.IsBottomEnd) (F := inferInstance)
      data.incidence.bottomEndEdges (fun _ => Iff.rfl)
      (fun edge => if edge ∈ V then remainder (phase edge) else f (phase edge))
    have selected : data.incidence.bottomEndEdges.filter (fun edge => edge ∈ V) = V := by
      ext edge
      simp only [Finset.mem_filter]
      exact ⟨fun member => member.2, fun member => ⟨subset member, member⟩⟩
    have other : data.incidence.bottomEndEdges.filter (fun edge => edge ∉ V) =
        data.incidence.bottomEndEdges \ V := by
      ext edge
      simp only [Finset.mem_filter, Finset.mem_sdiff]
    calc
      _ = ∏ edge ∈ data.incidence.bottomEndEdges,
          if edge ∈ V then remainder (phase edge) else f (phase edge) := by
        rw [Finset.prod_ite, selected, other]
      _ = _ := reindex.trans (by apply Finset.prod_congr rfl; intro edge _; split_ifs <;> rfl)
  · rfl

end
end Boltzmann.Molecule.MoleculeData
