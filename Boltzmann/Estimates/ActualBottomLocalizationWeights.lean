module

public import Boltzmann.Estimates.ActualApproximationBolBound
public import Boltzmann.Molecule.Definition73InputSignIsolation
public import Boltzmann.Molecule.Definition818FinitePiDensity
public import Mathlib.MeasureTheory.Integral.Lebesgue.Countable

/-!
# Summable coefficients on the actual original bottom ends

Locked paper printed pages 86--87, (9.60), (9.62), and (9.63).
The coefficient is the product of the SAME approximation's original
Bol_(2 beta / 5) local suprema, each evaluated at its literal bottom-end
start time. Counting-measure finite-Pi Tonelli gives its exact total mass.
Only earlier P6.1 layers and the SAME standing solution bound are used.

These are the existing unit-cell coefficients, not enlarged-cell weights.
No spatial coverage, pointwise Q decomposition, compact localization, or
high-velocity-tail estimate follows here. All original bottom ends,
including isolated empty ends, are retained; an empty carrier is allowed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.ActualBottomLocalizationWeights

open Boltzmann.Kinetic Boltzmann.Molecule MeasureTheory
open ActualApproximationBolBound
open scoped BigOperators ENNReal NNReal

noncomputable section

attribute [local instance 2000] Fintype.ofFinite

/-- The literal original-bottom lattice product in (9.63), using the SAME
context's signed approximation and the unchanged Bol local suprema. -/
def bottomLocalizationCoefficient
    {d : ℕ} (ctx : MainEstimateCommonContext d) (data : MoleculeData)
    (lowest : 1 ≤ data.layers.bounds.ellLo)
    (alpha : data.incidence.BottomEnd → (Fin d → ℤ)) : ℝ≥0∞ :=
  ∏ bottom : data.incidence.BottomEnd,
    bolLocalSup (2 * ctx.beta / 5)
      (fun z => ENNReal.ofReal |ctx.data.fA
        (definition73BottomEndStartTime lowest ctx.parameters.tau bottom) z|)
      (alpha bottom)

/-- Exact finite-product/counting Tonelli on the original bottom-end
carrier. Infinite local suprema and the empty carrier require no side
conditions; finiteness is supplied by the following actual-context bound. -/
theorem tsum_bottomLocalizationCoefficient
    {d : ℕ} (ctx : MainEstimateCommonContext d) (data : MoleculeData)
    (lowest : 1 ≤ data.layers.bounds.ellLo) :
    (∑' alpha : data.incidence.BottomEnd → (Fin d → ℤ),
      bottomLocalizationCoefficient ctx data lowest alpha) =
      ∏ bottom : data.incidence.BottomEnd,
        bolNormReal (2 * ctx.beta / 5) (ctx.data.fA
          (definition73BottomEndStartTime lowest ctx.parameters.tau bottom)) := by
  classical
  let factor : data.incidence.BottomEnd → (Fin d → ℤ) → ℝ≥0∞ :=
    fun bottom k => bolLocalSup (2 * ctx.beta / 5)
      (fun z => ENNReal.ofReal |ctx.data.fA
        (definition73BottomEndStartTime lowest ctx.parameters.tau bottom) z|) k
  have tonelli := FinitePiDensity.lintegral_pi_prod
    (fun _ : data.incidence.BottomEnd => (Measure.count : Measure (Fin d → ℤ)))
    factor (fun bottom => measurable_of_countable (factor bottom))
  simpa only [lintegral_countable', Measure.pi_singleton,
    Measure.count_singleton, Finset.prod_const_one, mul_one,
    bottomLocalizationCoefficient, factor, bolNormReal, bolNorm] using tonelli

/-- The actual literal-bottom coefficients have mass at most (ofReal B+1)
to the original line count. The actual start-layer bounds derive every
earlier P6.1 index and its context-time identity; neither is a matching
premise. No P6.1 assertion at the current or a later layer is used. -/
theorem tsum_bottomLocalizationCoefficient_le_of_earlier
    {d : ℕ} (ctx : MainEstimateCommonContext d)
    (data : MoleculeData) (wf : data.WellFormed)
    (lowest : 1 ≤ data.layers.bounds.ellLo)
    (ell : ℕ) (highest : data.layers.bounds.ellHi ≤ ell)
    (layer : ell ≤ ctx.layerCount)
    (h61 : ∀ previous : ℕ, previous < ell → CommonProposition61At ctx previous)
    (B T : ℝ)
    (gradientBound : ℝ → ℝ → ℝ → TimeDependentDensity d → Prop)
    (standing : StandingBolBound ctx.beta B T ctx.solution gradientBound)
    (horizon : ctx.time ctx.layerCount ≤ T) :
    (∑' alpha : data.incidence.BottomEnd → (Fin d → ℤ),
      bottomLocalizationCoefficient ctx data lowest alpha) ≤
      (ENNReal.ofReal B + 1) ^ data.incidence.lineCount := by
  classical
  rw [tsum_bottomLocalizationCoefficient]
  calc
    _ ≤ ∏ _bottom : data.incidence.BottomEnd, (ENNReal.ofReal B + 1) := by
      apply Finset.prod_le_prod'
      intro bottom _member
      let previous := (data.layers.startLayerOfBottomEnd bottom).1 - 1
      have startPositive : 1 ≤ (data.layers.startLayerOfBottomEnd bottom).1 :=
        lowest.trans (AtomLayer.lower_le _)
      have startLe : (data.layers.startLayerOfBottomEnd bottom).1 ≤ ell :=
        (AtomLayer.le_upper _).trans highest
      have earlier : previous < ell := by
        dsimp only [previous]
        omega
      have timeEq : definition73BottomEndStartTime lowest ctx.parameters.tau bottom =
          ctx.parameters.layerTime previous := rfl
      rw [timeEq]
      have bound := approximation_bolNorm_two_fifths_le_of_standing
        ctx previous (earlier.le.trans layer) (h61 previous earlier)
        B T gradientBound standing horizon
      exact bound.1.trans bound.2
    _ = (ENNReal.ofReal B + 1) ^ data.incidence.lineCount := by
      rw [Finset.prod_const, Finset.card_univ]
      have bottomCard : Fintype.card data.incidence.BottomEnd =
          data.incidence.lineCount := by
        calc
          _ = Fintype.card data.incidence.Line :=
            Fintype.card_congr wf.lineEndWellFormed.lineEquivBottomEnd.symm
          _ = _ := Identity.card
      rw [bottomCard]

end

end Boltzmann.Estimates.ActualBottomLocalizationWeights
