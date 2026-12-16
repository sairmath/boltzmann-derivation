module

public import Boltzmann.Molecule.PhysicalCollisionWordLayers
public import Boltzmann.Molecule.Definition75ChronologicalTimeSector

/-!
# Exact strict-domain criterion for the chosen collision-word layers

Locked source: arXiv:2408.07818v3, Definition 3.8 and Definition 7.3,
equation (7.5), printed pages 28 and 64. The constructed closed layer
windows become the ORIGINAL strict domain exactly when actual event
times avoid the finite original grid, including zero and the horizon.
Parent inequalities are derived from the actual chronological word.

Grid avoidance is an explicit hypothesis, not an almost-everywhere claim
or a conclusion of finite regularity. No layer is shifted and no boundary
event is silently deleted. The statement does not repair the separate
first-band history interface or construct an associated reduction.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open scoped NNReal

noncomputable section

/-- The literal closed chosen band is strict precisely off the finite
original layer grid. Both zero and the upper horizon are retained. -/
theorem physicalCollisionWordClosedLayer_strict_window_iff
    (ell : ℕ) (ellPositive : 1 ≤ ell) (tau : PositiveLayerWidth)
    (time : ℝ≥0) (bounded : time ≤ (ell : ℝ≥0) * tau.1) :
    ((((physicalCollisionWordClosedLayer tau time : ℕ) : ℝ) - 1) * (tau.1 : ℝ) <
        (time : ℝ) ∧
      (time : ℝ) < (physicalCollisionWordClosedLayer tau time : ℝ) * (tau.1 : ℝ)) ↔
      ∀ index : ℕ, index ≤ ell → time ≠ (index : ℝ≥0) * tau.1 := by
  let layer := physicalCollisionWordClosedLayer tau time
  have bounds := physicalCollisionWordClosedLayer_bounds ell ellPositive tau time bounded
  have closed := physicalCollisionWordClosedLayer_window tau time
  have tauPositive : 0 < (tau.1 : ℝ) := by exact_mod_cast tau.2
  have lower : ((layer : ℝ) - 1) * (tau.1 : ℝ) ≤ (time : ℝ) := by
    have lowerReal : ((layer - 1 : ℕ) : ℝ) * (tau.1 : ℝ) ≤ (time : ℝ) := by
      exact_mod_cast closed.1
    rw [Nat.cast_sub bounds.1, Nat.cast_one] at lowerReal
    exact lowerReal
  have upper : (time : ℝ) ≤ (layer : ℝ) * (tau.1 : ℝ) := by
    exact_mod_cast closed.2
  constructor
  · intro strict index _indexBound equality
    have equalityReal : (time : ℝ) = (index : ℝ) * (tau.1 : ℝ) := by
      exact_mod_cast equality
    rcases lt_or_ge index layer with below | above
    · have indexBelow : (index : ℝ) ≤ (layer : ℝ) - 1 := by
        have natural : index + 1 ≤ layer := below
        have realBound : (index : ℝ) + 1 ≤ (layer : ℝ) := by exact_mod_cast natural
        linarith
      have multiplied := mul_le_mul_of_nonneg_right indexBelow tauPositive.le
      change ((layer : ℝ) - 1) * (tau.1 : ℝ) < (time : ℝ) ∧ _ at strict
      linarith [strict.1]
    · have indexAbove : (layer : ℝ) ≤ (index : ℝ) := by exact_mod_cast above
      have multiplied := mul_le_mul_of_nonneg_right indexAbove tauPositive.le
      change _ ∧ (time : ℝ) < (layer : ℝ) * (tau.1 : ℝ) at strict
      linarith [strict.2]
  · intro avoids
    constructor
    · apply lt_of_le_of_ne lower
      intro equality
      apply avoids (layer - 1) (by have bound : layer ≤ ell := bounds.2; omega)
      have castLower : ((layer - 1 : ℕ) : ℝ) = (layer : ℝ) - 1 := by
        rw [Nat.cast_sub bounds.1, Nat.cast_one]
      apply NNReal.coe_injective
      simpa only [NNReal.coe_mul, NNReal.coe_natCast, castLower] using equality.symm
    · apply lt_of_le_of_ne upper
      intro equality
      apply avoids layer bounds.2
      apply NNReal.coe_injective
      exact equality

/-- The complete original strict time-domain condition on the unchanged
word molecule is exactly finite original-grid avoidance. -/
theorem physicalCollisionWordMoleculeData_mem_realAssociatedTimeDomain_iff
    {N : ℕ} (word : List {pair : Fin N × Fin N // pair.1 ≠ pair.2})
    (ell : ℕ) (ellPositive : 1 ≤ ell) (tau : PositiveLayerWidth)
    (eventTime : Fin word.length → ℝ≥0)
    (bounded : ∀ event, eventTime event ≤ (ell : ℝ≥0) * tau.1)
    (chronological : StrictMono eventTime) :
    (fun atom => (eventTime ((physicalCollisionWordAtomEquivIdentity word).symm atom) : ℝ)) ∈
        definition73RealAssociatedTimeDomain
          (physicalCollisionWordMoleculeData word ell ellPositive tau eventTime bounded).layers tau ↔
      ∀ event index, index ≤ ell → eventTime event ≠ (index : ℝ≥0) * tau.1 := by
  constructor
  · intro domain event
    apply (physicalCollisionWordClosedLayer_strict_window_iff ell ellPositive tau
      (eventTime event) (bounded event)).mp
    have windows := domain.1 (physicalCollisionWordAtomEquivIdentity word event)
    simpa only [physicalCollisionWordMoleculeData, physicalCollisionWordLayerData,
      Equiv.symm_apply_apply] using windows
  · intro avoids
    constructor
    · intro atom
      exact (physicalCollisionWordClosedLayer_strict_window_iff ell ellPositive tau _
        (bounded ((physicalCollisionWordAtomEquivIdentity word).symm atom))).mpr
          (avoids ((physicalCollisionWordAtomEquivIdentity word).symm atom))
    · intro parent child related
      exact_mod_cast chronological
        (physicalCollisionWordRawIncidence_eventIndex_lt_of_parent word parent child related)

end

end Boltzmann.Molecule
