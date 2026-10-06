module

public import Boltzmann.Molecule.Definition73LocalClockMoleculeRebase
public import Boltzmann.Molecule.Definition73RegularClockCoordinates
public import Boltzmann.Molecule.Definition75ChronologicalTimeSector

/-!
# Exact whole-domain bridge for the genuine local-clock molecule

Locked source: Definition 3.1 layer data, Definition 3.22 and Remark 3.24,
and Definition 7.3(3) / equation (7.5), arXiv:2408.07818v3.
The original molecule is explicitly rebased on the SAME raw incidence and
initial links. Every physical layer k becomes k - ellLo + 1. The actual
inverse all-edge clock equivalence changes phases by freeTransport(origin)
and times by subtracting origin, where origin = (real ellLo - 1) * tau.

The WHOLE strict domain, including every parent inequality, corresponds
in both directions. This is not invariance of the unchanged original
domain, not merely a layer-window implication, and not a clamping of
negative times. Real ellLo - 1 is used even if ellLo is zero.

No probability measure, input density, trajectory reduction, prescribed
oracle or zero-layer interpretation is changed or identified here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Classical Set

noncomputable section

/-- The literal inverse-clock state belongs to the explicitly rebased
whole domain exactly when the original state belongs to its original D. -/
theorem definition73AllEdgeClockOrigin_symm_mem_localClockRebaseDomain_iff
    {d : ℕ} (data : MoleculeData) (tau : PositiveLayerWidth)
    (state : Definition73AllEdgeRealAssociatedVariables d data.incidence) :
    ((definition73AllEdgeClockOriginMeasurableEquiv
      (((data.layers.bounds.ellLo : ℝ) - 1) * (tau.1 : ℝ))).symm state).2 ∈
        definition73RealAssociatedTimeDomain data.definition73LocalClockRebase.layers tau ↔
      state.2 ∈ definition73RealAssociatedTimeDomain data.layers tau := by
  let origin : ℝ := ((data.layers.bounds.ellLo : ℝ) - 1) * (tau.1 : ℝ)
  have layerCast (atom : data.incidence.Atom) :
      (((data.definition73LocalClockRebase.layers.atomLayer atom).1 : ℕ) : ℝ) =
        ((data.layers.atomLayer atom).1 : ℝ) - (data.layers.bounds.ellLo : ℝ) + 1 := by
    rw [MoleculeData.definition73LocalClockRebase_atomLayer, Nat.cast_add,
      Nat.cast_sub (data.layers.atomLayer atom).lower_le, Nat.cast_one]
  have windows (atom : data.incidence.Atom) :
      (((data.definition73LocalClockRebase.layers.atomLayer atom).1 : ℝ) - 1) *
          (tau.1 : ℝ) < state.2 atom - origin ∧
        state.2 atom - origin <
          ((data.definition73LocalClockRebase.layers.atomLayer atom).1 : ℝ) * (tau.1 : ℝ) ↔
      (((data.layers.atomLayer atom).1 : ℝ) - 1) * (tau.1 : ℝ) < state.2 atom ∧
        state.2 atom < ((data.layers.atomLayer atom).1 : ℝ) * (tau.1 : ℝ) := by
    have lower :
        (((data.definition73LocalClockRebase.layers.atomLayer atom).1 : ℝ) - 1) *
            (tau.1 : ℝ) =
          (((data.layers.atomLayer atom).1 : ℝ) - 1) * (tau.1 : ℝ) - origin := by
      rw [layerCast]
      dsimp only [origin]
      ring
    have upper :
        ((data.definition73LocalClockRebase.layers.atomLayer atom).1 : ℝ) * (tau.1 : ℝ) =
          ((data.layers.atomLayer atom).1 : ℝ) * (tau.1 : ℝ) - origin := by
      rw [layerCast]
      dsimp only [origin]
      ring
    rw [lower, upper, sub_lt_sub_iff_right, sub_lt_sub_iff_right]
  change ((∀ atom,
      (((data.definition73LocalClockRebase.layers.atomLayer atom).1 : ℝ) - 1) *
          (tau.1 : ℝ) < state.2 atom - origin ∧
        state.2 atom - origin <
          ((data.definition73LocalClockRebase.layers.atomLayer atom).1 : ℝ) * (tau.1 : ℝ)) ∧
      ∀ parent child, data.incidence.Parent parent child →
        state.2 child - origin < state.2 parent - origin) ↔ _
  apply and_congr
  · exact forall_congr' windows
  · simp only [sub_lt_sub_iff_right]

end

end Boltzmann.Molecule
