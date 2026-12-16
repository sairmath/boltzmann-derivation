module

public import Boltzmann.Estimates.ActualSolutionCharacteristicL1
public import Mathlib.Topology.MetricSpace.Lipschitz

/-!
# The actual characteristic trace is Lipschitz into L1

Source: locked arXiv:2408.07818v3, complete Definition 1.4 and Theorem 1,
printed pages 6--7, and Proposition A.1 with its complete proof, printed
pages 188--189, especially the original characteristic formula (A.6).

The trace at time `t` is the L1 class of the literal real function
`z ↦ (f t (freeTransport t z)).toReal`. Its integrability is derived from
the actual solution's proved unit mass and measure-preserving free transport.
Its representative is read by the standard almost-everywhere `toL1` theorem;
there is no new physical density or pointwise representative selection.

The exact two-time characteristic estimate is pulled back by free transport
and applied in both time orders. This yields the actual L1 extended distance
bound and Lipschitz continuity on the literal closed solution-time subtype.
The original collision coefficient is finite by the existing Gaussian-moment
theorem; only then is its `toNNReal` conversion identified with that coefficient.
No common phase-AE set for uncountably many times, lattice cover, dimension
restriction, gradient bound, or restarted solution is assumed. This result
is O(|t-s|), not an epsilon-small molecule remainder estimate.
-/

@[expose] public section

namespace Boltzmann.Kinetic

open MeasureTheory
open scoped ENNReal

noncomputable section

set_option autoImplicit false
set_option warningAsError true

variable {d : ℕ} {T : ℝ} {initial : NonnegativePhaseDensity d}
  {f : TimeDependentDensity d} {A b : ℝ}

/-- Every actual characteristic slice is integrable on the original full
phase space. No extra trace-integrability premise is introduced. -/
theorem FiniteIntervalClassicalBoltzmannSolution.integrable_characteristic_of_essSup_of_unitMass
    (solution : FiniteIntervalClassicalBoltzmannSolution T initial f)
    (hb : 0 < b)
    (bound : ∀ r ∈ paperSolutionTimeInterval T,
      essSup (fun z : Boltzmann.PhasePoint d ↦ maxwellianWeight b z * f r z)
        volume ≤ ENNReal.ofReal A)
    (hunit : totalMass initial = 1)
    {t : ℝ} (ht : t ∈ paperSolutionTimeInterval T) :
    Integrable (fun z : Boltzmann.PhasePoint d ↦
      (f t (freeTransport t z)).toReal) volume :=
  (measurePreserving_freeTransport t).integrable_comp_of_integrable
    (solution.integrable_toReal_of_essSup_of_unitMass hb bound hunit ht)

/-- The exact original trace distance is bounded for either time ordering.
The shear used to identify it with the two-time characteristic estimate is
the actual volume-preserving map, not an assumed norm invariance. -/
theorem FiniteIntervalClassicalBoltzmannSolution.lintegral_abs_characteristic_sub_le_of_essSup_of_unitMass
    (solution : FiniteIntervalClassicalBoltzmannSolution T initial f)
    (hb : 0 < b)
    (bound : ∀ r ∈ paperSolutionTimeInterval T,
      essSup (fun z : Boltzmann.PhasePoint d ↦ maxwellianWeight b z * f r z)
        volume ≤ ENNReal.ofReal A)
    (hunit : totalMass initial = 1)
    {s t : ℝ} (hs : s ∈ paperSolutionTimeInterval T)
    (ht : t ∈ paperSolutionTimeInterval T) :
    (∫⁻ z : Boltzmann.PhasePoint d,
      ENNReal.ofReal |(f t (freeTransport t z)).toReal -
        (f s (freeTransport s z)).toReal| ∂volume) ≤
      ENNReal.ofReal |t - s| *
        (4 * Boltzmann.HardSphere.collisionSphereMeasure d Set.univ *
          ENNReal.ofReal A * gaussianFirstMoment b d) := by
  let C : ℝ≥0∞ := 4 * Boltzmann.HardSphere.collisionSphereMeasure d Set.univ *
    ENNReal.ofReal A * gaussianFirstMoment b d
  have ordered : ∀ u v : ℝ, u ∈ paperSolutionTimeInterval T →
      v ∈ paperSolutionTimeInterval T → u ≤ v →
      (∫⁻ z : Boltzmann.PhasePoint d,
        ENNReal.ofReal |(f v (freeTransport v z)).toReal -
          (f u (freeTransport u z)).toReal| ∂volume) ≤
        ENNReal.ofReal (v - u) * C := by
    intro u v hu hv huv
    have hmeasurable : Measurable (fun z : Boltzmann.PhasePoint d ↦
        ENNReal.ofReal |(f v z).toReal -
          (f u (freeTransport (u - v) z)).toReal|) :=
      ENNReal.measurable_ofReal.comp (by
        simpa only [Real.norm_eq_abs, Pi.sub_apply, Function.comp_apply] using
          ((solution.measurable_toReal v hv).sub
            ((solution.measurable_toReal u hu).comp
              (measurable_freeTransport (u - v)))).norm)
    calc
      (∫⁻ z : Boltzmann.PhasePoint d,
          ENNReal.ofReal |(f v (freeTransport v z)).toReal -
            (f u (freeTransport u z)).toReal| ∂volume) =
          ∫⁻ z : Boltzmann.PhasePoint d,
            ENNReal.ofReal |(f v z).toReal -
              (f u (freeTransport (u - v) z)).toReal| ∂volume := by
        simpa only [← freeTransport_add, sub_add_cancel] using
          (measurePreserving_freeTransport v).lintegral_comp hmeasurable
      _ ≤ ENNReal.ofReal (v - u) * C :=
        solution.lintegral_abs_sub_characteristic_le_of_essSup_of_unitMass
          hb bound hunit hu hv huv
  rcases le_total s t with hst | hts
  · simpa only [abs_of_nonneg (sub_nonneg.mpr hst)] using ordered s t hs ht hst
  · calc
      (∫⁻ z : Boltzmann.PhasePoint d,
          ENNReal.ofReal |(f t (freeTransport t z)).toReal -
            (f s (freeTransport s z)).toReal| ∂volume) =
          ∫⁻ z : Boltzmann.PhasePoint d,
            ENNReal.ofReal |(f s (freeTransport s z)).toReal -
              (f t (freeTransport t z)).toReal| ∂volume := by
        apply lintegral_congr
        intro z
        rw [abs_sub_comm]
      _ ≤ ENNReal.ofReal (s - t) * C := ordered t s ht hs hts
      _ = ENNReal.ofReal |t - s| * C := by
        rw [abs_of_nonpos (sub_nonpos.mpr hts), neg_sub]

/-- The standard L1 class of the actual characteristic slice on the
literal closed time subtype. Its integrability proof is derived above. -/
def FiniteIntervalClassicalBoltzmannSolution.characteristicL1
    (solution : FiniteIntervalClassicalBoltzmannSolution T initial f)
    (hb : 0 < b)
    (bound : ∀ r ∈ paperSolutionTimeInterval T,
      essSup (fun z : Boltzmann.PhasePoint d ↦ maxwellianWeight b z * f r z)
        volume ≤ ENNReal.ofReal A)
    (hunit : totalMass initial = 1)
    (t : {t : ℝ // t ∈ paperSolutionTimeInterval T}) :
    Lp ℝ 1 (volume : Measure (Boltzmann.PhasePoint d)) :=
  (solution.integrable_characteristic_of_essSup_of_unitMass hb bound hunit t.2).toL1
    (fun z : Boltzmann.PhasePoint d ↦ (f t.1 (freeTransport t.1 z)).toReal)

/-- At each admitted time the L1 representative is almost everywhere the
literal actual trace. This does not commute the time and AE quantifiers. -/
theorem FiniteIntervalClassicalBoltzmannSolution.characteristicL1_ae_eq
    (solution : FiniteIntervalClassicalBoltzmannSolution T initial f)
    (hb : 0 < b)
    (bound : ∀ r ∈ paperSolutionTimeInterval T,
      essSup (fun z : Boltzmann.PhasePoint d ↦ maxwellianWeight b z * f r z)
        volume ≤ ENNReal.ofReal A)
    (hunit : totalMass initial = 1)
    (t : {t : ℝ // t ∈ paperSolutionTimeInterval T}) :
    (solution.characteristicL1 hb bound hunit t : Boltzmann.PhasePoint d → ℝ) =ᵐ[volume]
      (fun z : Boltzmann.PhasePoint d ↦ (f t.1 (freeTransport t.1 z)).toReal) :=
  (solution.integrable_characteristic_of_essSup_of_unitMass hb bound hunit t.2).coeFn_toL1

/-- Genuine L1 Lipschitz continuity of the actual characteristic trace,
with the original finite collision coefficient converted exactly to NNReal. -/
theorem FiniteIntervalClassicalBoltzmannSolution.lipschitzWith_characteristicL1
    (solution : FiniteIntervalClassicalBoltzmannSolution T initial f)
    (hb : 0 < b)
    (bound : ∀ r ∈ paperSolutionTimeInterval T,
      essSup (fun z : Boltzmann.PhasePoint d ↦ maxwellianWeight b z * f r z)
        volume ≤ ENNReal.ofReal A)
    (hunit : totalMass initial = 1) :
    LipschitzWith
      ((4 * Boltzmann.HardSphere.collisionSphereMeasure d Set.univ *
        ENNReal.ofReal A * gaussianFirstMoment b d).toNNReal)
      (solution.characteristicL1 hb bound hunit) := by
  intro s t
  have hC := collisionMassBound_coefficient_ne_top (d := d) A hb
  dsimp only [FiniteIntervalClassicalBoltzmannSolution.characteristicL1]
  rw [Integrable.edist_toL1_toL1, ENNReal.coe_toNNReal hC]
  simpa only [edist_dist, Subtype.dist_eq, Real.dist_eq, mul_comm] using
    solution.lintegral_abs_characteristic_sub_le_of_essSup_of_unitMass
      hb bound hunit (s := t.1) (t := s.1) t.2 s.2

/-- The literal characteristic trace is continuous as a map from the
closed time subtype into the original L1 space, including both endpoints. -/
theorem FiniteIntervalClassicalBoltzmannSolution.continuous_characteristicL1
    (solution : FiniteIntervalClassicalBoltzmannSolution T initial f)
    (hb : 0 < b)
    (bound : ∀ r ∈ paperSolutionTimeInterval T,
      essSup (fun z : Boltzmann.PhasePoint d ↦ maxwellianWeight b z * f r z)
        volume ≤ ENNReal.ofReal A)
    (hunit : totalMass initial = 1) :
    Continuous (solution.characteristicL1 hb bound hunit) :=
  (solution.lipschitzWith_characteristicL1 hb bound hunit).continuous

end

end Boltzmann.Kinetic
