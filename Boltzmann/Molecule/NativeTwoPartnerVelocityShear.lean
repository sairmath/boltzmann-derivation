module

public import Boltzmann.Molecule.NativeTwoPartnerBoundaryReadback
public import Mathlib.MeasureTheory.Group.Prod

/-!
# Native shared and terminal velocities of two partner outputs


Locked arXiv:2408.07818v3, Proposition 9.3(2), Case 3, printed
pages 81--82, (9.42)--(9.45). The actual two dependent bottom-second
readbacks give shared velocity initial.v + uF and terminal velocity
initial.v + uF + uG. Their inverse retains the original relative
velocities shared - initial.v and terminal - shared.

This measurable equivalence preserves the product of the two native
velocity volumes with coefficient one: first translate the first
velocity, then apply the ordinary additive product shear. The integral
identity keeps both the original relative velocities and their actual
shared/terminal velocities in the SAME joint test. Measurability for
both native Tonelli steps is derived from that test and the equivalence.

All natural dimensions and arbitrary infinite nonnegative tests are
retained. No contact, clock, support, source law, finite integral or
physical prescribed-boundary assertion is supplied or inferred.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.NativeTwoPartnerVelocityShear

open MeasureTheory
open scoped ENNReal

noncomputable section

/-- The actual two-partner velocity shear and its literal inverse. -/
def velocityShear {d : ℕ} (initial : PhasePoint d) :
    (Velocity d × Velocity d) ≃ᵐ (Velocity d × Velocity d) where
  toEquiv :=
    { toFun := fun p => (initial.2 + p.1, initial.2 + p.1 + p.2)
      invFun := fun p => (p.1 - initial.2, p.2 - p.1)
      left_inv := by
        intro p
        apply Prod.ext <;> dsimp <;> abel
      right_inv := by
        intro p
        apply Prod.ext <;> dsimp <;> abel }
  measurable_toFun :=
    (measurable_const.add measurable_fst).prodMk
      ((measurable_const.add measurable_fst).add measurable_snd)
  measurable_invFun :=
    (measurable_fst.sub measurable_const).prodMk (measurable_snd.sub measurable_fst)

/-- The actual velocity shear has coefficient one on the native product
volume. No determinant or measure identity is assumed. -/
theorem measurePreserving_velocityShear {d : ℕ} (initial : PhasePoint d) :
    MeasurePreserving (velocityShear initial)
      ((volume : Measure (Velocity d)).prod (volume : Measure (Velocity d)))
      ((volume : Measure (Velocity d)).prod (volume : Measure (Velocity d))) := by
  have translated :=
    (measurePreserving_add_left (volume : Measure (Velocity d)) initial.2).prod
      (MeasurePreserving.id (volume : Measure (Velocity d)))
  have sheared := measurePreserving_prod_add
    (volume : Measure (Velocity d)) (volume : Measure (Velocity d))
  exact sheared.comp translated

/-- Native integral transport retains the complete paired test of the
original relative velocities and the actual shared/terminal velocities. -/
theorem lintegral_velocityShear_same_joint_test
    {d : ℕ} (initial : PhasePoint d)
    {J : (Velocity d × Velocity d) × (Velocity d × Velocity d) → ℝ≥0∞}
    (hJ : Measurable J) :
    (∫⁻ uF : Velocity d, ∫⁻ uG : Velocity d,
      J ((uF, uG), (initial.2 + uF, initial.2 + uF + uG))
        ∂(volume : Measure (Velocity d)) ∂(volume : Measure (Velocity d))) =
      ∫⁻ shared : Velocity d, ∫⁻ terminal : Velocity d,
        J ((shared - initial.2, terminal - shared), (shared, terminal))
          ∂(volume : Measure (Velocity d)) ∂(volume : Measure (Velocity d)) := by
  let e := velocityShear initial
  have forwardMeasurable : Measurable (fun p : Velocity d × Velocity d => J (p, e p)) :=
    hJ.comp (measurable_id.prodMk e.measurable)
  have inverseMeasurable : Measurable (fun p : Velocity d × Velocity d => J (e.symm p, p)) :=
    hJ.comp (e.symm.measurable.prodMk measurable_id)
  have transported := (measurePreserving_velocityShear initial).lintegral_comp_emb
    e.measurableEmbedding (fun p => J (e.symm p, p))
  change (∫⁻ p : Velocity d × Velocity d, J (e.symm (e p), e p)
      ∂((volume : Measure (Velocity d)).prod (volume : Measure (Velocity d)))) =
    ∫⁻ p : Velocity d × Velocity d, J (e.symm p, p)
      ∂((volume : Measure (Velocity d)).prod (volume : Measure (Velocity d))) at transported
  calc
    _ = ∫⁻ p : Velocity d × Velocity d, J (p, e p)
        ∂((volume : Measure (Velocity d)).prod (volume : Measure (Velocity d))) :=
      (lintegral_prod _ forwardMeasurable.aemeasurable).symm
    _ = ∫⁻ p : Velocity d × Velocity d, J (e.symm p, p)
        ∂((volume : Measure (Velocity d)).prod (volume : Measure (Velocity d))) := by
      simpa only [MeasurableEquiv.symm_apply_apply] using transported
    _ = _ := lintegral_prod _ inverseMeasurable.aemeasurable

end

end Boltzmann.Molecule.NativeTwoPartnerVelocityShear
