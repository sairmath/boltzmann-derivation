module

public import Boltzmann.Estimates.BlueprintActualCoveredNativeLayerRecursion
public import Boltzmann.Estimates.Section14FiniteApproximationDiameter
public import Boltzmann.Estimates.Section14PaperOrderCutoff

/-!
# The actual Proposition 6.1 layer-induction skeleton on the covered factors

Source: locked arXiv:2408.07818v3, Section 14, the (14.1)--(14.2)
identification, the (14.27) leading one-fifth budget and the (14.28)
sub-leading rate, all inside the proof of Proposition 6.1.

This module fixes the induction architecture against the rate interface
on the LITERAL covered factors and one same solution `q`:

* `covered_proposition61_identification` is the (14.1)--(14.2) anchor:
  at each used positive layer the actual covered factor is the complete
  covered step of its predecessor and agrees with the actual
  approximation `f^A` at the same physical grid time almost everywhere.
* `CoveredProposition61RateInterface` is the (14.27)/(14.28) numerical
  interface: the SAME finite positive-tree intermediate separates the
  leading one-fifth proximity from the sub-leading four-fifths payment.
  Both fields remain open numerical obligations (RATE); nothing here
  produces them.
* `coveredThrough_of_rateInterface` and
  `coveredThrough_last_of_rateInterface` are the budget algebra and the
  layer induction: the fifths split is assembled through the ordinary
  Bol triangle inequality, the zero-layer base is the actual initial
  condition of the same admitted solution, and the terminal layer is
  reached by the strict prefix chain.

The existing producer of the leading field is
`theoremOneClassical_exists_sameRepresentative_actualCovered_leadingComparison`;
the sub-leading field is the remaining covered-minus-finite-tree
numerical payment. This module is a skeleton: it claims no Proposition
6.1 closure, no rate, and no tail estimate.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates

open Classical MeasureTheory Boltzmann.Molecule Boltzmann.HardSphere Boltzmann.Statistical
open Boltzmann.Kinetic
open Boltzmann.HardSphere.Section5ActualAE.Topological.Section5ActualMeasurableLayerApproximation
open Boltzmann.Main.Section14ActualCompletePointwiseCoveredNativeRecursion
open BlueprintActualCoveredNativeLayerRecursion
open scoped ENNReal NNReal

noncomputable section

variable {d : ℕ} (p : Proposition325Parameters) (hd : 2 ≤ d)
  (two : ∀ ell, 1 ≤ ell → ell ≤ p.L → 2 ≤ p.Lambda ell)
  (f0 : OneParticleProbabilityDensity d) (finite : ∀ phase, f0 phase ≠ ⊤)

/-- The (14.1)--(14.2) identification on the actual covered recursion:
at each used positive layer the literal factor is the complete covered
step of its predecessor, and it agrees with the actual approximation
`f^A` at the same physical grid time almost everywhere. No operator
equality beyond the proved recursion and the whole-volume AE law is
asserted. -/
theorem covered_proposition61_identification (k : ℕ) (bounded : k + 1 ≤ p.L) :
    (actualCompletePointwiseCoveredNativeLayerFactors p hd two f0 finite (k + 1)).1 =
      actualCompletePointwiseCoveredNativeStep p
        ⟨k + 1, Finset.mem_Icc.mpr ⟨by omega, bounded⟩⟩
        (two (k + 1) (by omega) bounded) hd
        (actualCompletePointwiseCoveredNativeLayerFactors p hd two f0 finite k).1 ∧
    (actualCompletePointwiseCoveredNativeLayerFactors p hd two f0 finite (k + 1)).1 =ᵐ[volume]
      actualMeasurableLayerApproximation p hd two f0 finite
        (((k + 1 : ℕ) : ℝ≥0) * p.tau.1) := by
  exact ⟨(actualCompletePointwiseCoveredNativeLayerFactors_recursion p hd two f0 finite).2 k
    bounded,
    (actualCompletePointwiseCoveredNativeLayerFactors_spec p hd two f0 finite (k + 1)
      bounded).2.2⟩

/-- The (14.27)/(14.28) rate interface for the actual covered induction:
the SAME finite positive-tree intermediate separates the leading
one-fifth proximity from the sub-leading four-fifths payment at every
positive layer. Both fields are numerical obligations produced
elsewhere; this structure only fixes their exact shapes against the
literal covered factors and the same `q`. -/
structure CoveredProposition61RateInterface (beta : ℝ) (q : Kinetic.TimeDependentDensity d) :
    Prop where
  leading : ∀ ell : ℕ, 1 ≤ ell → ell ≤ p.L →
    ActualCoveredProposition61Before p hd two f0 finite beta q ell →
      Kinetic.bolNormReal (Boltzmann.layerBeta p.L beta ell)
        (fun phase =>
          section14FinitePositiveTreeApproximation
            (section14PaperTreeOrderCount (p.Lambda ell : ℝ)) p.epsilon p.tau
            (p.tau.val : ℝ)
            (actualCompletePointwiseCoveredNativeLayerFactors p hd two f0 finite (ell - 1)).1
            (Kinetic.freeTransport (-(p.tau.val : ℝ)) phase) -
          (q (BlueprintNativeLayerRecursion.nativeGridTime p ell) phase).toReal) ≤
        ENNReal.ofReal (p.epsilon ^ Boltzmann.layerTheta p.L d ell / 5)
  subleading : ∀ ell : ℕ, 1 ≤ ell → ell ≤ p.L →
    ActualCoveredProposition61Before p hd two f0 finite beta q ell →
      Kinetic.bolNormReal (Boltzmann.layerBeta p.L beta ell)
        (fun phase =>
          (actualCompletePointwiseCoveredNativeLayerFactors p hd two f0 finite ell).1 phase -
          section14FinitePositiveTreeApproximation
            (section14PaperTreeOrderCount (p.Lambda ell : ℝ)) p.epsilon p.tau
            (p.tau.val : ℝ)
            (actualCompletePointwiseCoveredNativeLayerFactors p hd two f0 finite (ell - 1)).1
            (Kinetic.freeTransport (-(p.tau.val : ℝ)) phase)) ≤
        ENNReal.ofReal (4 * (p.epsilon ^ Boltzmann.layerTheta p.L d ell) / 5)

/-- The ordinary Bol triangle inequality on signed real differences,
kept local to this skeleton. -/
private theorem covered_bolNormReal_add_le {d : ℕ} (beta : ℝ)
    (f g : Boltzmann.PhasePoint d → ℝ) :
    Kinetic.bolNormReal beta (fun z => f z + g z) ≤
      Kinetic.bolNormReal beta f + Kinetic.bolNormReal beta g := by
  have hcell (k : Fin d → ℤ) :
      Kinetic.bolLocalSup beta (fun z => ENNReal.ofReal |f z + g z|) k ≤
        Kinetic.bolLocalSup beta (fun z => ENNReal.ofReal |f z|) k +
          Kinetic.bolLocalSup beta (fun z => ENNReal.ofReal |g z|) k := by
    apply iSup_le
    intro z
    calc
      Kinetic.bolIntegrand beta (fun w => ENNReal.ofReal |f w + g w|) z.1 ≤
          Kinetic.maxwellianWeight beta z.1 *
            (ENNReal.ofReal |f z.1| + ENNReal.ofReal |g z.1|) := by
        unfold Kinetic.bolIntegrand
        apply mul_le_mul' le_rfl
        rw [← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
        exact ENNReal.ofReal_le_ofReal (abs_add_le _ _)
      _ = Kinetic.bolIntegrand beta (fun w => ENNReal.ofReal |f w|) z.1 +
            Kinetic.bolIntegrand beta (fun w => ENNReal.ofReal |g w|) z.1 := by
        simp only [Kinetic.bolIntegrand, mul_add]
      _ ≤ _ := add_le_add
          (le_iSup (fun w : {w : Boltzmann.PhasePoint d //
            ‖w.1 - Kinetic.latticePosition k‖ ≤ Real.sqrt (d : ℝ)} =>
              Kinetic.bolIntegrand beta (fun q => ENNReal.ofReal |f q|) w.1) z)
          (le_iSup (fun w : {w : Boltzmann.PhasePoint d //
            ‖w.1 - Kinetic.latticePosition k‖ ≤ Real.sqrt (d : ℝ)} =>
              Kinetic.bolIntegrand beta (fun q => ENNReal.ofReal |g q|) w.1) z)
  unfold Kinetic.bolNormReal Kinetic.bolNorm
  calc
    (∑' k : Fin d → ℤ,
        Kinetic.bolLocalSup beta (fun z => ENNReal.ofReal |f z + g z|) k) ≤
        ∑' k : Fin d → ℤ,
          (Kinetic.bolLocalSup beta (fun z => ENNReal.ofReal |f z|) k +
            Kinetic.bolLocalSup beta (fun z => ENNReal.ofReal |g z|) k) :=
      ENNReal.tsum_le_tsum hcell
    _ = _ := ENNReal.tsum_add

/-- The one-fifth/four-fifths scalar budget behind the layer assembly. -/
private theorem ofReal_fourFifths_add_oneFifth {epsilon theta : ℝ} (nonnegative : 0 ≤ epsilon) :
    ENNReal.ofReal (4 * (epsilon ^ theta) / 5) + ENNReal.ofReal (epsilon ^ theta / 5) =
      ENNReal.ofReal (epsilon ^ theta) := by
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  ring

/-- One actual induction layer from the rate interface: the strict
prefix plus the two separated payments gives the current-layer
Proposition 6.1 bound through the same finite positive-tree
intermediate. -/
theorem coveredThrough_of_rateInterface (beta : ℝ) (q : Kinetic.TimeDependentDensity d)
    (rate : CoveredProposition61RateInterface p hd two f0 finite beta q)
    (ell : ℕ) (positive : 1 ≤ ell) (bounded : ell ≤ p.L)
    (before : ActualCoveredProposition61Before p hd two f0 finite beta q ell) :
    ActualCoveredProposition61Through p hd two f0 finite beta q ell := by
  apply through_of_bounds p hd two f0 finite beta q ell bounded
  intro k inRange
  by_cases atCurrent : k = ell
  · rw [atCurrent]
    have decompose : (fun phase =>
        (actualCompletePointwiseCoveredNativeLayerFactors p hd two f0 finite ell).1 phase -
          (q (BlueprintNativeLayerRecursion.nativeGridTime p ell) phase).toReal) =
        (fun phase =>
          ((actualCompletePointwiseCoveredNativeLayerFactors p hd two f0 finite ell).1 phase -
            section14FinitePositiveTreeApproximation
              (section14PaperTreeOrderCount (p.Lambda ell : ℝ)) p.epsilon p.tau
              (p.tau.val : ℝ)
              (actualCompletePointwiseCoveredNativeLayerFactors p hd two f0 finite (ell - 1)).1
              (Kinetic.freeTransport (-(p.tau.val : ℝ)) phase)) +
          (section14FinitePositiveTreeApproximation
              (section14PaperTreeOrderCount (p.Lambda ell : ℝ)) p.epsilon p.tau
              (p.tau.val : ℝ)
              (actualCompletePointwiseCoveredNativeLayerFactors p hd two f0 finite (ell - 1)).1
              (Kinetic.freeTransport (-(p.tau.val : ℝ)) phase) -
            (q (BlueprintNativeLayerRecursion.nativeGridTime p ell) phase).toReal)) := by
      funext phase
      ring
    rw [decompose]
    calc
      _ ≤ Kinetic.bolNormReal (Boltzmann.layerBeta p.L beta ell)
            (fun phase =>
              (actualCompletePointwiseCoveredNativeLayerFactors p hd two f0 finite ell).1 phase -
              section14FinitePositiveTreeApproximation
                (section14PaperTreeOrderCount (p.Lambda ell : ℝ)) p.epsilon p.tau
                (p.tau.val : ℝ)
                (actualCompletePointwiseCoveredNativeLayerFactors p hd two f0 finite (ell - 1)).1
                (Kinetic.freeTransport (-(p.tau.val : ℝ)) phase)) +
          Kinetic.bolNormReal (Boltzmann.layerBeta p.L beta ell)
            (fun phase =>
              section14FinitePositiveTreeApproximation
                (section14PaperTreeOrderCount (p.Lambda ell : ℝ)) p.epsilon p.tau
                (p.tau.val : ℝ)
                (actualCompletePointwiseCoveredNativeLayerFactors p hd two f0 finite (ell - 1)).1
                (Kinetic.freeTransport (-(p.tau.val : ℝ)) phase) -
              (q (BlueprintNativeLayerRecursion.nativeGridTime p ell) phase).toReal) :=
        covered_bolNormReal_add_le _ _ _
      _ ≤ ENNReal.ofReal (4 * (p.epsilon ^ Boltzmann.layerTheta p.L d ell) / 5) +
          ENNReal.ofReal (p.epsilon ^ Boltzmann.layerTheta p.L d ell / 5) :=
        add_le_add (rate.subleading ell positive bounded before)
          (rate.leading ell positive bounded before)
      _ = _ := ofReal_fourFifths_add_oneFifth p.epsilon_positive.le
  · exact before.bound k (lt_of_le_of_ne inRange atCurrent)

/-- The complete actual covered Proposition 6.1 through the terminal
layer from the rate interface at every layer. The zero-layer base is
the actual initial condition of the same admitted solution; no
numerical rate is produced here. -/
theorem coveredThrough_last_of_rateInterface (beta : ℝ) (q : Kinetic.TimeDependentDensity d)
    {T : ℝ} (solution : Kinetic.FiniteIntervalClassicalBoltzmannSolution T f0.toFun q)
    (rate : CoveredProposition61RateInterface p hd two f0 finite beta q) :
    ActualCoveredProposition61Through p hd two f0 finite beta q p.L := by
  have each : ∀ k, k ≤ p.L → ActualCoveredProposition61Through p hd two f0 finite beta q k := by
    intro k
    induction k with
    | zero =>
        intro _
        exact through_zero_of_solution p hd two f0 finite beta q solution
    | succ n previous =>
        intro bounded
        exact coveredThrough_of_rateInterface p hd two f0 finite beta q rate (n + 1)
          (by omega) bounded
          (before_of_through p hd two f0 finite beta q (n + 1) bounded
            (previous ((Nat.le_succ n).trans bounded)))
  exact each p.L le_rfl

end

end Boltzmann.Estimates
