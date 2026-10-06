module

public import Boltzmann.Molecule.Section14TreeTimeInputTransport

/-!
# The full-layer endpoint of the actual input in (14.1)

In the normalized first layer, every time in the original strict domain D
is already below tau. Thus the time cutoff in the finite-tree estimates is
redundant at the layer endpoint, and their original test equals exactly
the paper's signed Q_M. This is used to read the established finite-tree
comparison as the retained integral expression in (14.6).
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MoleculeData

open Classical
open scoped BigOperators

noncomputable section

/-- At the actual first-layer endpoint, the complete truncated tree input
is exactly (14.1), without a support or time-cutoff hypothesis on state. -/
theorem section14TreeTimeInput_at_layer_end_eq_inputQ (data : MoleculeData)
    (lower : data.layers.bounds.ellLo = 1) (upper : data.layers.bounds.ellHi = 1)
    {d : ℕ} (tau : PositiveLayerWidth) (g : PhasePoint d → ℝ)
    (state : Definition73AllEdgeRealAssociatedVariables d data.incidence) :
    data.section14TreeTimeInput tau tau.val g state = data.section14InputQ tau g state := by
  have atomLayer (atom : data.incidence.Atom) : (data.layers.atomLayer atom).val = 1 := by
    have lo := (data.layers.atomLayer atom).lower_le
    have hi := (data.layers.atomLayer atom).le_upper
    omega
  unfold section14TreeTimeInput section14InputQ
  by_cases member : state.2 ∈ definition73RealAssociatedTimeDomain data.layers tau
  · have cutoff : ∀ atom, state.2 atom < (tau.val : ℝ) := by
      intro atom
      have bound := (member.1 atom).2
      simpa only [atomLayer, Nat.cast_one, one_mul] using bound
    rw [ite_eq_left ⟨member, cutoff⟩, ite_eq_left member]
    simp only [lower, Nat.cast_one, sub_self, zero_mul, zero_smul, add_zero]
  · rw [ite_eq_right (fun h => member h.1), ite_eq_right member]

end
end Boltzmann.Molecule.MoleculeData
