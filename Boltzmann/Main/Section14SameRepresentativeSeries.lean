module

public import Boltzmann.Main.FullHorizonGenuineRepresentative
public import Boltzmann.Estimates.Section14LayerTimeChoice

/-! # P14.4 for the same genuine representative selected from the original inputs -/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Main
open Boltzmann.Kinetic Boltzmann.Estimates Boltzmann.Molecule MeasureTheory
open scoped ENNReal
noncomputable section

/-- A layer threshold is selected from the original numerical data before
initial data, the solution, the diameter and the layer. The ONE full-horizon
genuine representative retains its original-beta density/gradient bounds
and spatial-AE equality, and its actual tree series equals that SAME q on
every permitted layer. All measurability, initial alignment and comparison
time conditions are derived. Consumer: P14.4 and P14.5, then P6.1/Theorem 1. -/
theorem theoremOneClassical_exists_sameRepresentative_layerTreeSeries
    (d : ℕ) (hd : 2 ≤ d) (hcover : LatticeBallsCover d)
    (T beta A B₀ : ℝ) (hT : 0 ≤ T) (hbeta : 0 < beta) :
    let N := theoremOneSpatialEssentialDensityCoefficient beta T A B₀ d
    let J := N + (d : ℝ≥0∞) * theoremOneSpatialIncrementBolCoefficient beta T A B₀ d
    ∃ L₀ : ℕ, 0 < L₀ ∧
      ∀ (f₀ : Boltzmann.Statistical.OneParticleProbabilityDensity d) (f : TimeDependentDensity d),
        FiniteIntervalClassicalBoltzmannSolution T f₀ f →
        maxwellianEssSupBound beta A f T →
        Boltzmann.Statistical.TheoremOneClassicalInitialRegularity beta B₀ f₀ →
        ∃ q : TimeDependentDensity d,
          FiniteIntervalClassicalBoltzmannSolution T f₀ q ∧
          Measurable (fun p : {s : ℝ // s ∈ paperSolutionTimeInterval T} × Boltzmann.PhasePoint d => q p.1.val p.2) ∧
          (∀ s ∈ paperSolutionTimeInterval T,
            (∀ v : Boltzmann.Velocity d, Continuous (fun x : Boltzmann.Position d => q s (x,v))) ∧
            (∀ v : Boltzmann.Velocity d, ∀ᵐ x : Boltzmann.Position d ∂volume, q s (x,v) = f s (x,v)) ∧
            bolNorm beta (q s) ≤ N) ∧
          J ≠ ⊤ ∧
          (∀ s ∈ paperSolutionTimeInterval T, ∀ z : Boltzmann.PhasePoint d,
            DifferentiableAt ℝ (fun x : Boltzmann.Position d => (q s (x,z.2)).toReal) z.1) ∧
          (∀ s ∈ paperSolutionTimeInterval T,
            bolNorm beta (q s) + bolNorm beta (fun z : Boltzmann.PhasePoint d => ENNReal.ofReal
              ‖gradient (fun x : Boltzmann.Position d => (q s (x,z.2)).toReal) z.1‖) ≤ J) ∧
          ∀ L : ℕ, L₀ ≤ L → ∀ tau : PositiveLayerWidth, (L : ℝ) * (tau.val : ℝ) ≤ T →
            ∀ previous : ℕ, previous + 1 ≤ L →
              ∀ time ∈ paperSolutionTimeInterval (tau.val : ℝ), ∀ phase : Boltzmann.PhasePoint d,
                section14ActualTreeSeries tau time
                  (fun z => (q ((previous : ℝ) * (tau.val : ℝ)) z).toReal) phase =
                    (q ((previous : ℝ) * (tau.val : ℝ) + time) (freeTransport time phase)).toReal := by
  intro N J
  have hN : N ≠ ⊤ := theoremOneSpatialEssentialDensityCoefficient_ne_top beta T A B₀ d
  obtain ⟨L₀,hL₀,budget⟩ := section14_exists_large_layer_budget d T hbeta N.toReal
  refine ⟨L₀,hL₀,?_⟩
  intro f₀ f solution bound regularity
  obtain ⟨_hC,q,_finiteQ,joint,props,_qtime,_initial,_duhamel,_AEgradient,
      classical,_gradientMeas,_gradientSpec,hJ,differentiable,jointBound,_field⟩ :=
    theoremOneClassical_exists_fullHorizon_genuine_gradient_bolRepresentative
      f₀ solution hd hcover hbeta hT bound regularity
  refine ⟨q,classical,joint,?_,hJ,differentiable,fun s hs => (jointBound s hs).1,?_⟩
  · intro s hs
    exact ⟨(props s hs).2.1,(props s hs).2.2.1,(props s hs).2.2.2.2.2.1⟩
  · intro L hL tau timeBudget previous inRange
    obtain ⟨largeLayers,timeConditions⟩ := budget L hL
    obtain ⟨unitTime,weightTime,treeTime,comparisonTime⟩ := timeConditions tau timeBudget
    apply section14ActualTreeSeries_eq_sameRepresentativeLayer (by omega : 0 < d)
      (hL₀.trans_le hL) hbeta largeLayers tau timeBudget previous inRange classical joint
      (fun s hs => (props s hs).2.1) ENNReal.toReal_nonneg _ unitTime weightTime treeTime comparisonTime
    intro s hs
    rw [ENNReal.ofReal_toReal hN]
    exact (props s hs).2.2.2.2.2.1

end
end Boltzmann.Main
