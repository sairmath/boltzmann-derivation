module

public import Boltzmann.Statistical.TheoremOneInitialRegularity

/-!
# Initial regularity of a known genuinely differentiable slice

Source: locked arXiv:2408.07818v3, complete printed pages 5--7 and
188--189, normalized initial data and the JOINT density/gradient norm
in (1.17). This is a static packaging lemma for one specified density.

The density's genuine spatial differentiability is an explicit known-slice
input. It is not inferred from the numerical totalized-gradient norm.
The output probability density has exactly the same function at every
phase point. The Riesz norm isometry identifies its actual derivative
norm with the supplied literal gradient norm, and twice the new half
weight is exactly the original weight. The finite extended bound is
proved finite BEFORE ofReal_toReal reconstructs it from its real value.
No AE norm transfer, time propagation, continuation, derivative continuity
or velocity regularity is asserted or added.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Statistical

open Boltzmann.Kinetic MeasureTheory
open scoped ENNReal

noncomputable section

/-- Package an already genuine finite normalized slice without changing
its values, using the exact JOINT ordinary gradient bound at twice the
resulting initial-regularity weight. -/
theorem exists_probabilityDensity_initialRegularity_of_joint_gradient_bound
    {d : ℕ} {beta : ℝ} {M : ℝ≥0∞} (qslice : NonnegativePhaseDensity d)
    (hq : Measurable qslice) (hmass : ∫⁻ z, qslice z ∂volume = 1)
    (hfinite : ∀ z : Boltzmann.PhasePoint d, qslice z ≠ ⊤)
    (hdiff : ∀ z : Boltzmann.PhasePoint d,
      DifferentiableAt ℝ (fun x : Boltzmann.Position d => (qslice (x,z.2)).toReal) z.1)
    (hM : M ≠ ⊤)
    (hjoint : bolNorm beta qslice +
      bolNorm beta (fun z : Boltzmann.PhasePoint d => ENNReal.ofReal
        ‖gradient (fun x : Boltzmann.Position d => (qslice (x,z.2)).toReal) z.1‖) ≤ M) :
    ∃ p : OneParticleProbabilityDensity d,
      (p : NonnegativePhaseDensity d) = qslice ∧
      TheoremOneClassicalInitialRegularity (beta/2) M.toReal p := by
  let p : OneParticleProbabilityDensity d :=
    { toFun := qslice
      measurable_toFun := hq
      lintegral_eq_one := hmass }
  refine ⟨p, rfl, ?_⟩
  refine
    { finite := hfinite
      spatial_differentiable := hdiff
      joint_bound := ?_ }
  have hnorm : (fun z : Boltzmann.PhasePoint d =>
      ENNReal.ofReal ‖theoremOneInitialSpatialDerivative p z‖) =
      (fun z : Boltzmann.PhasePoint d => ENNReal.ofReal
        ‖gradient (fun x : Boltzmann.Position d => (qslice (x,z.2)).toReal) z.1‖) := by
    funext z
    exact congrArg ENNReal.ofReal (theoremOneInitialSpatialGradient_norm p z).symm
  simp only [show 2*(beta/2) = beta by ring, hnorm]
  exact hjoint.trans_eq (ENNReal.ofReal_toReal hM).symm

end

end Boltzmann.Statistical
