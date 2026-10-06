module

public import Boltzmann.Main.ConcreteModel

/-!
# Exact Maxwellian essential-bound invariance under time-slice AE equality

Source: locked arXiv:2408.07818v3, complete printed pages 5--7,
especially the phase-space essential Maxwellian bound (1.16).

At each admitted time, phase-AE equality gives AE equality of the literal
weighted densities. Exact essential-supremum congruence preserves the
original predicate, including its weight 2*beta, amplitude and closed time
carrier. The exceptional set may depend on time. No pointwise Gaussian
replacement, velocity exception upgrade, weight loss, measurability or
finiteness premise is used. Ordinary pointwise Bol norms are not compared.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Main

open Boltzmann.Kinetic MeasureTheory Set
open scoped ENNReal

noncomputable section

/-- The exact same-beta, same-amplitude Maxwellian essential bound is
invariant under phase-AE equality separately at every admitted time. -/
theorem maxwellianEssSupBound_congr_ae
    {d : ℕ} {beta A T : ℝ} {f g : TimeDependentDensity d}
    (hfg : ∀ t ∈ Icc (0 : ℝ) T, f t =ᵐ[volume] g t) :
    maxwellianEssSupBound beta A f T ↔ maxwellianEssSupBound beta A g T := by
  unfold maxwellianEssSupBound
  apply forall_congr' fun t ↦ ?_
  apply forall_congr' fun ht ↦ ?_
  have heq : essSup (fun z : Boltzmann.PhasePoint d ↦
        maxwellianWeight (2 * beta) z * f t z) volume =
      essSup (fun z : Boltzmann.PhasePoint d ↦
        maxwellianWeight (2 * beta) z * g t z) volume :=
    essSup_congr_ae ((hfg t ht).mono fun z hz ↦
      congrArg (fun a : ℝ≥0∞ ↦ maxwellianWeight (2 * beta) z * a) hz)
  rw [heq]

end

end Boltzmann.Main
