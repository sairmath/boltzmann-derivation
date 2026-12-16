module

public import Boltzmann.Molecule.Section14AngularSurfaceForm
public import Boltzmann.HardSphere.SphereReflection

/-!
# Equation (14.20): actual zero-radius gain and loss coordinates

The existing native angular parameters are changed by literal sign maps:
C reverses time and partner velocity; O reverses the sphere normal. Both
maps preserve the original full sphere and signed-time product measure.
The zero-radius draw then reads exactly as the paper's gain/loss pair and
positive collision flux, retaining the original ordered bottom slots.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule
open Classical MeasureTheory CollisionJointReversal
open scoped ENNReal InnerProductSpace
noncomputable section

/-- The sign substitution from the native backward surface coordinates to
the actual time, partner velocity and positive flux in (14.20). -/
def section14BoltzmannAngularEquiv {d : ℕ} (kind : AtomKind) :
    (ℝ × (HardSphere.CollisionNormal d × Velocity d)) ≃ᵐ (ℝ × (HardSphere.CollisionNormal d × Velocity d)) where
  toFun parameters := match kind with
    | .C => (-parameters.1, (parameters.2.1, -parameters.2.2))
    | .O => (parameters.1, (HardSphere.collisionNormalNeg parameters.2.1, parameters.2.2))
  invFun parameters := match kind with
    | .C => (-parameters.1, (parameters.2.1, -parameters.2.2))
    | .O => (parameters.1, (HardSphere.collisionNormalNeg parameters.2.1, parameters.2.2))
  left_inv parameters := by cases kind <;> simp [HardSphere.collisionNormalNeg]
  right_inv parameters := by cases kind <;> simp [HardSphere.collisionNormalNeg]
  measurable_toFun := by
    cases kind
    · exact measurable_fst.neg.prodMk (measurable_snd.fst.prodMk measurable_snd.snd.neg)
    · exact measurable_fst.prodMk
        ((HardSphere.measurable_collisionNormalNeg.comp measurable_snd.fst).prodMk measurable_snd.snd)
  measurable_invFun := by
    cases kind
    · exact measurable_fst.neg.prodMk (measurable_snd.fst.prodMk measurable_snd.snd.neg)
    · exact measurable_fst.prodMk
        ((HardSphere.measurable_collisionNormalNeg.comp measurable_snd.fst).prodMk measurable_snd.snd)

/-- The exact original product law is unchanged, with no sphere normalization. -/
theorem measurePreserving_section14BoltzmannAngularEquiv (d : ℕ) (kind : AtomKind) :
    MeasurePreserving (section14BoltzmannAngularEquiv (d := d) kind)
      ((volume : Measure ℝ).prod ((HardSphere.collisionSphereMeasure d).prod (volume : Measure (Velocity d)))) ((volume : Measure ℝ).prod ((HardSphere.collisionSphereMeasure d).prod (volume : Measure (Velocity d)))) := by
  cases kind
  · exact (Measure.measurePreserving_neg (volume : Measure ℝ)).prod
      ((MeasurePreserving.id (HardSphere.collisionSphereMeasure d)).prod
        (Measure.measurePreserving_neg (volume : Measure (Velocity d))))
  · exact (MeasurePreserving.id (volume : Measure ℝ)).prod
      ((HardSphere.measurePreserving_collisionNormalNeg (d := d)).prod
        (MeasurePreserving.id (volume : Measure (Velocity d))))

/-- The literal two arguments of the gain and loss products in (14.20). -/
def section14BoltzmannBranchPair {d : ℕ} (kind : AtomKind) (anchor : PhasePoint d)
    (parameters : (ℝ × (HardSphere.CollisionNormal d × Velocity d))) : PhasePoint d × PhasePoint d :=
  let time := parameters.1
  let omega : Velocity d := parameters.2.1
  let partner := parameters.2.2
  match kind with
  | .C =>
      let first := HardSphere.postVelocity anchor.2 partner omega
      let second := HardSphere.postPartnerVelocity anchor.2 partner omega
      ((anchor.1 + time • (anchor.2 - first), first),
        (anchor.1 + time • (anchor.2 - second), second))
  | .O => (anchor, (anchor.1 + time • (anchor.2 - partner), partner))

private theorem negativeVelocities {d : ℕ} (v w omega : Velocity d) :
    HardSphere.postVelocity (-v) (-w) omega = -HardSphere.postVelocity v w omega ∧
    HardSphere.postPartnerVelocity (-v) (-w) omega = -HardSphere.postPartnerVelocity v w omega := by
  have difference : -v - -w = -(v - w) := by module
  constructor
  · unfold HardSphere.postVelocity HardSphere.collisionCoefficient
    rw [difference, inner_neg_left]
    module
  · unfold HardSphere.postPartnerVelocity HardSphere.collisionCoefficient
    rw [difference, inner_neg_left]
    module

/-- Exact complete draw in the paper's physical signed-time coordinates.
Either original ordered bottom slot may contain the root anchor. -/
theorem section14_zero_surface_boltzmann {d : ℕ} (kind : AtomKind) (slot : Fin 2)
    (anchor : PhasePoint d) (parameters : (ℝ × (HardSphere.CollisionNormal d × Velocity d))) :
    section14AngularSurfaceDraw kind slot 0 anchor (section14BoltzmannAngularEquiv kind parameters) =
      ((anchor.1 + parameters.1 • (anchor.2 - parameters.2.2), parameters.2.2),
        ((parameters.1, if slot = 0 then section14BoltzmannBranchPair kind anchor parameters
          else (section14BoltzmannBranchPair kind anchor parameters).swap),
          ENNReal.ofReal (max ⟪anchor.2 - parameters.2.2, (parameters.2.1 : Velocity d)⟫_ℝ 0))) := by
  rcases anchor with ⟨x, v⟩
  rcases parameters with ⟨time, omega, w⟩
  have negative := negativeVelocities v w (omega : Velocity d)
  have incoming : -v - -w = -(v - w) := by module
  have flux (value : ℝ) : -min (-value) 0 = max value 0 := by
    by_cases nonnegative : 0 ≤ value
    · rw [min_eq_left (neg_nonpos.mpr nonnegative), max_eq_left nonnegative, neg_neg]
    · have nonpositive : value ≤ 0 := le_of_lt (lt_of_not_ge nonnegative)
      rw [min_eq_right (neg_nonneg.mpr nonpositive), max_eq_right nonpositive, neg_zero]
  cases kind
  · change ((x + (-time) • (-v - -w) - 0 • (omega : Velocity d), - -w),
        ((if slot = 0 then
          (- -time, ((x + (-time) • (-v - HardSphere.postVelocity (-v) (-w) omega),
              -HardSphere.postVelocity (-v) (-w) omega),
            (x + (-time) • (-v - -w) - 0 • (omega : Velocity d) +
                (-time) • (-w - HardSphere.postPartnerVelocity (-v) (-w) omega),
              -HardSphere.postPartnerVelocity (-v) (-w) omega)))
        else definition73LocalTimePhaseBranchSwap d
          (- -time, ((x + (-time) • (-v - HardSphere.postVelocity (-v) (-w) omega),
              -HardSphere.postVelocity (-v) (-w) omega),
            (x + (-time) • (-v - -w) - 0 • (omega : Velocity d) +
                (-time) • (-w - HardSphere.postPartnerVelocity (-v) (-w) omega),
              -HardSphere.postPartnerVelocity (-v) (-w) omega)))),
          ENNReal.ofReal (-min ⟪-v - -w, (omega : Velocity d)⟫_ℝ 0))) = _
    simp only [negative.1, negative.2, incoming, inner_neg_left, flux, neg_neg, zero_smul, sub_zero,
      section14BoltzmannBranchPair, definition73LocalTimePhaseBranchSwap_apply, Prod.swap_prod_mk]
    have freePosition : x + (-time) • -(v - w) = x + time • (v - w) := by module
    have firstPosition : x + (-time) • (-v - -HardSphere.postVelocity v w omega) =
        x + time • (v - HardSphere.postVelocity v w omega) := by module
    rw [freePosition, firstPosition]
    have secondPosition' : x + time • (v - w) +
          (-time) • (-w - -HardSphere.postPartnerVelocity v w omega) =
        x + time • (v - HardSphere.postPartnerVelocity v w omega) := by module
    rw [secondPosition']
    split_ifs <;> rfl
  · change ((x + time • (v - w) - 0 • (-(omega : Velocity d)), w),
      ((if slot = 0 then (time, ((x, v), (x + time • (v - w) - 0 • (-(omega : Velocity d)), w)))
        else definition73LocalTimePhaseBranchSwap d
          (time, ((x, v), (x + time • (v - w) - 0 • (-(omega : Velocity d)), w)))),
        ENNReal.ofReal (-min ⟪v - w, -(omega : Velocity d)⟫_ℝ 0))) = _
    simp only [zero_smul, sub_zero, inner_neg_right, flux, section14BoltzmannBranchPair,
      definition73LocalTimePhaseBranchSwap_apply, Prod.swap_prod_mk]
    split_ifs <;> rfl

end
end Boltzmann.Molecule
