module

public import Boltzmann.Molecule.Section14EveryEdgeDisplacement
public import Boltzmann.Molecule.Definition73FixedTopContactSupport

/-!
# All original edge positions on the actual localized retained source

The same whole clock domain and all-bottom cells from Section 14.3 Point 2
supply all original edge balls on every retained fixed-root fiber. Actual
contact is supplied by the existing kernel. No all-edge spatial support,
line alignment, tree or zero-recollision condition is assumed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule
open Classical MeasureTheory RetainedFixedTopDisintegration
open scoped ENNReal
noncomputable section

/-- Every original edge lies in the derived ball centered at its literal
line's bottom cell, on each actual retained source where the piece is nonzero. -/
theorem section14_ae_all_edge_spatial_support {d : ℕ}
    (data : MoleculeData) (wf : data.WellFormed)
    (schedule : data.incidence.Definition73AtomLinearization)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    {epsilon : ℝ} (positive : 0 < epsilon) (fixed : FixedTopPhase d data.incidence)
    (tau : PositiveLayerWidth) (layer : ℕ)
    (singleLayer : ∀ atom, (data.layers.atomLayer atom).1 = layer)
    {speed : ℝ} (nonnegativeSpeed : 0 ≤ speed) (spatialRadius : ℝ)
    (centers : data.incidence.BottomEnd → Position d)
    (q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞)
    (support : ∀ state, q state ≠ 0 →
      state.2 ∈ definition73RealAssociatedTimeDomain data.layers tau ∧
      (∀ edge, ‖(state.1 edge).2‖ ≤ speed) ∧
      ∀ edge : data.incidence.BottomEnd, ‖(state.1 edge.1).1 - centers edge‖ ≤ spatialRadius) :
    ∀ᵐ state ∂retainedFixedTopKernel schedule wf.linePathWellFormed presentations epsilon fixed,
      q state ≠ 0 → ∀ edge : data.incidence.Edge,
        ‖(state.1 edge).1 - centers (wf.lineEndWellFormed.bottomEndOf (data.incidence.lineOfEdge edge))‖ ≤
          (data.incidence.atomCount : ℝ) * (2 * (((layer : ℝ) + 1) * (tau.1 : ℝ)) * speed) + spatialRadius := by
  filter_upwards [FixedTopContactSupport.retainedFixedTopKernel_ae_contact
    schedule wf.linePathWellFormed presentations positive fixed] with state regular
  intro nonzero edge
  obtain ⟨domain, velocities, bottom⟩ := support state nonzero
  have clocks (atom : data.incidence.Atom) : |state.2 atom| ≤ ((layer : ℝ) + 1) * (tau.1 : ℝ) := by
    have clock := domain.1 atom
    change (((data.layers.atomLayer atom).1 : ℝ) - 1) * (tau.1 : ℝ) < state.2 atom ∧
      state.2 atom < ((data.layers.atomLayer atom).1 : ℝ) * (tau.1 : ℝ) at clock
    rw [singleLayer atom] at clock
    apply abs_le.mpr
    have timePositive : 0 < (tau.1 : ℝ) := tau.2
    have layerNonnegative : (0 : ℝ) ≤ layer := Nat.cast_nonneg layer
    constructor <;> nlinarith [clock.1, clock.2]
  have displacement := section14_every_edge_bottom_displacement wf.linePathWellFormed presentations
    epsilon state (by positivity : 0 ≤ ((layer : ℝ) + 1) * (tau.1 : ℝ)) nonnegativeSpeed
    regular clocks velocities edge
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    (add_le_add displacement (bottom (wf.lineEndWellFormed.bottomEndOf (data.incidence.lineOfEdge edge))))

end
end Boltzmann.Molecule
