module

public import Boltzmann.Molecule.ActualOProfilePolarPairing
public import Mathlib.MeasureTheory.Integral.Marginal

/-!
# One native polar extraction directly on a retained finite marginal

Consumer: the actual C2073 take-m integral. C2075 supplies the actual
copied-anchor update invariance and next-coordinate membership; C2076
supplies joint measurability. Working on the original spectator carrier
avoids introducing a second subtype fill in the successor decoder.

This is the existing position/time polar identity under one finite
marginal, with every other coordinate and signed time retained. It uses
plain radius measure and displays the original radius Jacobian and
epsilon-normal flux. No source law, finite-mass or limiting claim is made.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RetainedMarginalNativePolar

open Classical MeasureTheory Set
open scoped ENNReal InnerProductSpace

noncomputable section

theorem lmarginal_profile_polar
    {ι : Type*} [DecidableEq ι] (retained : Finset ι) (selected : ι)
    (selected_mem : selected ∈ retained)
    {d : ℕ} (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon)
    (anchor : (ι → PhasePoint d) → PhasePoint d) (hanchor : Measurable anchor)
    (anchor_update : ∀ source phase,
      anchor (Function.update source selected phase) = anchor source)
    (profile : ℝ → ℝ≥0∞) (hprofile : Measurable profile)
    (Q : (ι → PhasePoint d) × ℝ → ℝ≥0∞) (hQ : Measurable Q)
    (base : ι → PhasePoint d) :
    lmarginal (fun _ : ι => (volume : Measure (PhasePoint d))) retained
      (fun source => ∫⁻ time : ℝ,
        profile (‖(anchor source).1 - (source selected).1 +
          time • ((anchor source).2 - (source selected).2)‖ - epsilon) *
          definition73IncomingFlux epsilon (time, (anchor source, source selected)) *
          Q (source, time)) base =
    lmarginal (fun _ : ι => (volume : Measure (PhasePoint d))) (retained.erase selected)
      (fun source => ∫⁻ velocity : Velocity d, ∫⁻ time : ℝ,
        ∫⁻ radius : Ioi (0 : ℝ),
          ENNReal.ofReal (radius.val ^ (d - 1)) *
            ∫⁻ normal : HardSphere.CollisionNormal d,
              profile (radius.val - epsilon) *
                (ENNReal.ofReal (radius.val / epsilon) * ENNReal.ofReal
                  (-min (⟪(anchor source).2 - velocity, (normal : Velocity d)⟫_ℝ) 0)) *
                Q (Function.update source selected
                  ((anchor source).1 + time • ((anchor source).2 - velocity) -
                    radius.val • (normal : Velocity d), velocity), time)
              ∂HardSphere.collisionSphereMeasure d
          ∂(volume.comap (Subtype.val : Ioi (0 : ℝ) → ℝ))) base := by
  let μ := fun _ : ι => (volume : Measure (PhasePoint d))
  letI : SigmaFinite (volume : Measure (PhasePoint d)) := by
    change SigmaFinite ((volume : Measure (Position d)).prod (volume : Measure (Velocity d)))
    infer_instance
  let F : (ι → PhasePoint d) × ℝ → ℝ≥0∞ := fun point =>
    profile (‖(anchor point.1).1 - (point.1 selected).1 +
      point.2 • ((anchor point.1).2 - (point.1 selected).2)‖ - epsilon) *
      definition73IncomingFlux epsilon
        (point.2, (anchor point.1, point.1 selected)) * Q point
  have ha : Measurable (fun point : (ι → PhasePoint d) × ℝ => anchor point.1) :=
    hanchor.comp measurable_fst
  have hp : Measurable (fun point : (ι → PhasePoint d) × ℝ => point.1 selected) :=
    (measurable_pi_apply selected).comp measurable_fst
  have hradial : Measurable (fun point : (ι → PhasePoint d) × ℝ =>
      ‖(anchor point.1).1 - (point.1 selected).1 +
        point.2 • ((anchor point.1).2 - (point.1 selected).2)‖ - epsilon) :=
    ((ha.fst.sub hp.fst).add (measurable_snd.smul (ha.snd.sub hp.snd))).norm.sub
      measurable_const
  have hflux : Measurable (fun point : (ι → PhasePoint d) × ℝ =>
      definition73IncomingFlux epsilon
        (point.2, (anchor point.1, point.1 selected))) := by
    have localFlux : Measurable (definition73IncomingFlux (d := d) epsilon) := by
      unfold definition73IncomingFlux HardSphere.collisionCoefficient definition73ContactNormal
      fun_prop
    exact localFlux.comp (measurable_snd.prodMk (ha.prodMk hp))
  have hF : Measurable F := ((hprofile.comp hradial).mul hflux).mul hQ
  let f := fun source : ι → PhasePoint d => ∫⁻ time : ℝ, F (source, time)
  have hf : Measurable f := hF.lintegral_prod_right'
  rw [show lmarginal μ retained f = lmarginal μ (retained.erase selected)
      (fun source => ∫⁻ phase : PhasePoint d, f (Function.update source selected phase)) from
        lmarginal_erase' f hf selected_mem]
  apply lintegral_congr
  intro rest
  let source := Function.updateFinset base (retained.erase selected) rest
  have hphase : Measurable (fun phase : PhasePoint d =>
      f (Function.update source selected phase)) := hf.comp (measurable_update source)
  change (∫⁻ phase : PhasePoint d, f (Function.update source selected phase)
    ∂((volume : Measure (Position d)).prod (volume : Measure (Velocity d)))) = _
  rw [lintegral_prod_symm _ hphase.aemeasurable]
  apply lintegral_congr
  intro velocity
  have hinput : Measurable (fun point : Position d × ℝ =>
      (Function.update source selected (point.1, velocity), point.2)) :=
    ((measurable_update source).comp
      (measurable_fst.prodMk measurable_const)).prodMk measurable_snd
  have polar := ActualOProfilePolarPairing.lintegral_position_time_profile_polar
    hd he (anchor source) velocity profile hprofile
    (Q := fun point : Position d × ℝ =>
      Q (Function.update source selected (point.1, velocity), point.2)) (hQ.comp hinput)
  simpa only [f, F, anchor_update, Function.update_self] using polar

end

end Boltzmann.Molecule.RetainedMarginalNativePolar
