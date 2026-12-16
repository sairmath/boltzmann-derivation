module

public import Boltzmann.Estimates.ActualCharacteristicL1Continuity
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving

/-!
# Strong L1 continuity of the actual physical solution slices

Source: locked arXiv:2408.07818v3, Definition 1.4, Theorem 1 and
Proposition A.1 with its complete proof, printed pages 6--7 and
188--189, especially the original Duhamel formula (A.6).

The L1 class below represents the literal real density f(t,z), not
the characteristic trace. Its integrability is already derived from
the actual equation, essential Maxwellian bound and initial unit mass.
The exact inverse free-transport shear recovers this physical class
from the proved Lipschitz characteristic class.

Joint continuity of composition in finite Lp under continuous
measure-preserving maps then proves physical L1 continuity on the
entire closed solution-time subtype. Both the time-dependent shear
and its volume preservation are proved for the actual map. No
spatial gradient, lattice covering, dimension restriction, time
restart, common all-times AE set or new continuity premise is used.

Physical slices are not claimed Lipschitz: only the characteristic
trace has the earlier explicit Lipschitz estimate. This is not an
epsilon-small remainder estimate or a change to the finite
interval-classical solution convention.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Kinetic

open MeasureTheory
open scoped ENNReal

noncomputable section

variable {d : ℕ} {T : ℝ} {initial : NonnegativePhaseDensity d}
  {f : TimeDependentDensity d} {A b : ℝ}

/-- The standard L1 class of the actual real density at an admitted time.
Its integrability is derived, not supplied as a separate premise. -/
def FiniteIntervalClassicalBoltzmannSolution.densityL1
    (solution : FiniteIntervalClassicalBoltzmannSolution T initial f)
    (hb : 0 < b)
    (bound : ∀ r ∈ paperSolutionTimeInterval T,
      essSup (fun z : Boltzmann.PhasePoint d ↦ maxwellianWeight b z * f r z)
        volume ≤ ENNReal.ofReal A)
    (hunit : totalMass initial = 1)
    (t : {t : ℝ // t ∈ paperSolutionTimeInterval T}) :
    Lp ℝ 1 (volume : Measure (Boltzmann.PhasePoint d)) :=
  (solution.integrable_toReal_of_essSup_of_unitMass hb bound hunit t.2).toL1
    (fun z : Boltzmann.PhasePoint d ↦ (f t.1 z).toReal)

/-- Each physical L1 class represents the original actual density almost
everywhere at that fixed time; no all-times common null set is selected. -/
theorem FiniteIntervalClassicalBoltzmannSolution.densityL1_ae_eq
    (solution : FiniteIntervalClassicalBoltzmannSolution T initial f)
    (hb : 0 < b)
    (bound : ∀ r ∈ paperSolutionTimeInterval T,
      essSup (fun z : Boltzmann.PhasePoint d ↦ maxwellianWeight b z * f r z)
        volume ≤ ENNReal.ofReal A)
    (hunit : totalMass initial = 1)
    (t : {t : ℝ // t ∈ paperSolutionTimeInterval T}) :
    (solution.densityL1 hb bound hunit t : Boltzmann.PhasePoint d → ℝ) =ᵐ[volume]
      (fun z : Boltzmann.PhasePoint d ↦ (f t.1 z).toReal) :=
  (solution.integrable_toReal_of_essSup_of_unitMass hb bound hunit t.2).coeFn_toL1

/-- Composing the literal characteristic class with the actual inverse
shear recovers exactly the physical L1 class, not only its norm. -/
theorem FiniteIntervalClassicalBoltzmannSolution.densityL1_eq_comp_characteristicL1
    (solution : FiniteIntervalClassicalBoltzmannSolution T initial f)
    (hb : 0 < b)
    (bound : ∀ r ∈ paperSolutionTimeInterval T,
      essSup (fun z : Boltzmann.PhasePoint d ↦ maxwellianWeight b z * f r z)
        volume ≤ ENNReal.ofReal A)
    (hunit : totalMass initial = 1)
    (t : {t : ℝ // t ∈ paperSolutionTimeInterval T}) :
    solution.densityL1 hb bound hunit t =
      Lp.compMeasurePreserving (freeTransport (-t.1))
        (measurePreserving_freeTransport (-t.1))
        (solution.characteristicL1 hb bound hunit t) := by
  apply Lp.ext
  filter_upwards [solution.densityL1_ae_eq hb bound hunit t,
    Lp.coeFn_compMeasurePreserving (solution.characteristicL1 hb bound hunit t)
      (measurePreserving_freeTransport (-t.1)),
    (measurePreserving_freeTransport (-t.1)).quasiMeasurePreserving.ae
      (solution.characteristicL1_ae_eq hb bound hunit t)] with z hz hcomp htrace
  rw [hz, hcomp]
  change (f t.1 z).toReal =
    (solution.characteristicL1 hb bound hunit t) (freeTransport (-t.1) z)
  rw [htrace, ← freeTransport_add, add_neg_cancel, freeTransport_zero]

/-- The actual physical density is continuous in the original full-phase
L1 space on the closed time interval, including both endpoints. No
physical-slice Lipschitz estimate is inferred from trace Lipschitzness. -/
theorem FiniteIntervalClassicalBoltzmannSolution.continuous_densityL1
    (solution : FiniteIntervalClassicalBoltzmannSolution T initial f)
    (hb : 0 < b)
    (bound : ∀ r ∈ paperSolutionTimeInterval T,
      essSup (fun z : Boltzmann.PhasePoint d ↦ maxwellianWeight b z * f r z)
        volume ≤ ENNReal.ofReal A)
    (hunit : totalMass initial = 1) :
    Continuous (solution.densityL1 hb bound hunit) := by
  let shear : {t : ℝ // t ∈ paperSolutionTimeInterval T} →
      C(Boltzmann.PhasePoint d, Boltzmann.PhasePoint d) :=
    fun t ↦ ⟨freeTransport (-t.1), by unfold freeTransport; fun_prop⟩
  have continuousShear : Continuous shear := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    change Continuous (fun p :
      {t : ℝ // t ∈ paperSolutionTimeInterval T} × Boltzmann.PhasePoint d ↦
        freeTransport (-p.1.1) p.2)
    unfold freeTransport
    fun_prop
  have continuousComposed :=
    (solution.continuous_characteristicL1 hb bound hunit).compMeasurePreservingLp
      continuousShear (fun t ↦ measurePreserving_freeTransport (-t.1))
      (by norm_num : (1 : ℝ≥0∞) ≠ ∞)
  apply continuousComposed.congr
  intro t
  exact (solution.densityL1_eq_comp_characteristicL1 hb bound hunit t).symm

end

end Boltzmann.Kinetic
