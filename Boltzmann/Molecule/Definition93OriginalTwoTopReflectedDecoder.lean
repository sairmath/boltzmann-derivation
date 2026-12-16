module

public import Boltzmann.Molecule.Definition73FixedTopSlotSurface

/-!
# The literal first-top C decoder at reflected local parameters

Locked arXiv:2408.07818v3, Proposition 9.3(1),
complete printed pages 78--79, the local C coordinates used in (9.26).

For parameters (-v2, (-s, -epsilon * omega)), the existing first-fixed-top
surface decoder has original clock -s. Its original top pair consists of
the supplied first anchor and the velocity-reversed local partner. Its
original bottom pair is the velocity reversal of the ACTUAL ordered C
output at local clock s. Both positions, including the collision shear,
are retained. The proof uses the existing recovered-input identity and
simultaneous branch covariance, not an assumed collision alignment.

The decoder identity is algebraic for every real epsilon and signed s.
The flux identity uses epsilon positive only to cancel its denominator;
it is precisely the usual incoming negative flux with reflected first
velocity. No source, surface-integral change, normalization, global time
reversal, molecule fixed-flag change or analytic bound is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.OriginalTwoTopReflectedDecoder

open CollisionJointSurfaceReversal CollisionJointReversal
open FixedTopContactSurface FixedTopSlotSurface
open scoped ENNReal InnerProductSpace

noncomputable section

/-- Exact original ordered bottom/top pairs and original signed clock of
the first-top surface, expressed through the actual reflected local C output. -/
theorem slotSurfaceDecoder_first_reflected
    {d : ℕ} (epsilon : ℝ) (z₁ : PhasePoint d) (s : ℝ)
    (omega : HardSphere.CollisionNormal d) (v₂ : Velocity d) :
    let reflected : PhasePoint d := (z₁.1, -z₁.2)
    let partner : PhasePoint d :=
      (reflected.1 + s • (reflected.2 - v₂) - epsilon • (omega : Velocity d), v₂)
    let output := definition73SerialOutput .C epsilon (s, (reflected, partner))
    slotSurfaceDecoder epsilon 0 z₁ (-v₂, (-s, -epsilon • (omega : Velocity d))) =
      (-s, (reversePair output, (z₁, (partner.1, -partner.2)))) := by
  let reflected : PhasePoint d := (z₁.1, -z₁.2)
  let partner : PhasePoint d :=
    (reflected.1 + s • (reflected.2 - v₂) - epsilon • (omega : Velocity d), v₂)
  let output := definition73SerialOutput .C epsilon (s, (reflected, partner))
  have surface_top :
      surfacePhasePair (-epsilon • (omega : Velocity d)) (-s) (-v₂, z₁.2) z₁.1 =
        ((partner.1, -partner.2), z₁) := by
    apply Prod.ext
    · apply Prod.ext
      · dsimp only [surfacePhasePair, partner, reflected]
        module
      · rfl
    · rfl
  have reversed_top :
      reversePair
        (surfacePhasePair (-epsilon • (omega : Velocity d)) (-s) (-v₂, z₁.2) z₁.1) =
          Prod.swap (reflected, partner) := by
    rw [surface_top]
    apply Prod.ext
    · change (partner.1, - -partner.2) = partner
      simp only [neg_neg]
    · rfl
  have recovered :
      Prod.swap (recoveredIncoming epsilon (-epsilon • (omega : Velocity d))
        (-s) (-v₂, z₁.2) z₁.1) = reversePair output := by
    have original := recoveredIncoming_eq_reverseSerial epsilon
      (-epsilon • (omega : Velocity d)) (-s) (-v₂, z₁.2) z₁.1
    rw [neg_neg, reversed_top,
      definition73SerialOutput_branchSwap .C epsilon (s, (reflected, partner))] at original
    exact congrArg Prod.swap original
  change (-s,
      (Prod.swap (recoveredIncoming epsilon (-epsilon • (omega : Velocity d))
        (-s) (-v₂, z₁.2) z₁.1),
       Prod.swap (surfacePhasePair (-epsilon • (omega : Velocity d))
         (-s) (-v₂, z₁.2) z₁.1))) = _
  apply Prod.ext
  · rfl
  · apply Prod.ext
    · exact recovered
    · exact congrArg Prod.swap surface_top

/-- The same literal reflected parameters give exactly one standard
incoming negative flux, without a changed sphere normalization or extra factor. -/
theorem reverseSurfaceFlux_first_reflected
    {d : ℕ} {epsilon : ℝ} (he : 0 < epsilon) (z₁ : PhasePoint d) (s : ℝ)
    (omega : HardSphere.CollisionNormal d) (v₂ : Velocity d) :
    reverseSurfaceFlux epsilon z₁ (-v₂, (-s, -epsilon • (omega : Velocity d))) =
      ENNReal.ofReal (-min (⟪-z₁.2 - v₂, (omega : Velocity d)⟫_ℝ) 0) := by
  have relative : -v₂ - z₁.2 = -z₁.2 - v₂ := by module
  have scalar :
      -⟪-v₂ - z₁.2, -epsilon • (omega : Velocity d)⟫_ℝ / epsilon =
        ⟪-z₁.2 - v₂, (omega : Velocity d)⟫_ℝ := by
    rw [relative, inner_smul_right, neg_mul, neg_neg,
      mul_div_cancel_left₀ _ (ne_of_gt he)]
  change ENNReal.ofReal
      (-min (-⟪-v₂ - z₁.2, -epsilon • (omega : Velocity d)⟫_ℝ / epsilon) 0) = _
  rw [scalar]

end

end Boltzmann.Molecule.OriginalTwoTopReflectedDecoder
