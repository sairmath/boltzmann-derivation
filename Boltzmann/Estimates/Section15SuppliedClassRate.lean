module

public import Boltzmann.Estimates.Section15ClassCoverageReadback
public import Boltzmann.Estimates.Section15ActualFullTruncationCountClassBridge
public import Boltzmann.Estimates.Section15QuantitativeClassSum
public import Boltzmann.Estimates.BlueprintActualCoveredNativeLayerRecursion
public import Boltzmann.Main.ConcreteModel
public import Boltzmann.Main.SpatialEssentialDensityBound
public import Boltzmann.Statistical.TheoremOneInitialRegularity

/-!
# Section 15: the per-class rate on the supplied truncation classes (statement)

Locked source: arXiv:2408.07818v3.

* Printed page 178, proof of Proposition 6.3 assuming Proposition 15.1: "Let
  `M ∈ F^{trc.err}_{Λ_ℓ}` and `r(M) = [s]` be fixed. ... With the number of
  choices for `M` under control, now fix one `M`. By the same proof of
  Proposition 6.2 (in Section 9.2), we know that Proposition 6.3 holds,
  provided ... (15.2)", and the particle-large alternative of (3.7) ("the
  powers of `τ^{Λ_ℓ/10}` coming from time integration will provide enough
  gain").
* Printed page 65, Proposition 7.5, (7.7): `‖|IN_M|(z_H)‖_{L¹} = ε^{(d−1)|H|} · I_M(Q_M)`,
  the root scale of the class weight.
* Printed pages 85 and 90, (9.52)--(9.53) and Part 5: the per-class bound
  `τ^{|M|/9} · ε^{2υ/5 + c(ρ' + κ)} · |log ε|^{C*ρ}` that the class count
  `C^{|M|} |log ε|^{C*(ρ'+1+κ)}` is summed against.
* Printed pages 13--14, Definition 1.6: `Γ` before `L`, `L` before `ε`,
  `τ = t_fin / L`; the constants `C` do not depend on `L`, the `C*` may.

## The statement

`Section15SuppliedClassRate d Gamma T beta A B0` is the per-class rate of the
proof of Proposition 6.3 on FRONT's whole truncation classes, restricted to
the SUPPLIED classes (`Section15ClassCoverage.WholeClassTopSupplied`: the
same-E provenance of the top in the branch `Γ < ρ(Mℓ)`), which are the only
classes the (3.20) readback over supplied classes
(`Section15ClassCoverage.exists_pos_actualErrorCorrelation_le_fullLayerSuppliedClassPLUSSum_fixedScales`)
sums. Quantifier order (that of the previous S15-B statement, without the
spatial density bound, with the horizon and `Γ + 2 ≤ |log ε|`):

* `T, β, A, B0` are the parameters of Theorem 1's datum (fixed outside);
* `rateConstant ≥ 0` and `widthMax > 0` with the per-atom smallness
  `(3125·2^33)·rateConstant·widthMax^{1/9} ≤ 1/2` of the class sum, before `L`;
* for each `L`: `logPower`, `rootLogPower` and `c > 0`;
* for each numerical width `0 < width ≤ widthMax`: one `ε₀ > 0`;
* below it, for every dimension-compatible record with this `L` and `Γ`,
  `Γ + 2 ≤ |log ε|`, physical width `τ ≤ width` and horizon `L τ ≤ T`, every
  initial law `f0` and solution `q` with Theorem 1's package (initial
  regularity, the classical solution on `[0, T]`, its Maxwellian bound, the
  standing Bol bound), every layer `ℓ` with the strict Proposition 6.1
  induction input `Before ℓ`, every `1 ≤ s ≤ |log ε|` and every SUPPLIED whole
  class of the layer: the ROOT-SCALED whole-class PLUS is at most the page-178
  class rate at FRONT's profile `(|M|, ρ', κ)`:

  `ε^{s(d−1)} · PLUS(target) ≤ classRate(rateConstant, width, logPower, rootLogPower, c)(|M|, ρ', κ)`.

## Consumption

The (6.5) assembly feeds this bound, through
`rootScaled_suppliedIndicator_le_classRate`, as the per-class premise `rate`
of `Section15QuantitativeClassSum.exists_pos_truncation_classSum_le` with the
weight `ε^{s(d−1)} · indicator_{supplied}(PLUS)` (the summand of
`actualFullTruncationSuppliedClassPLUSLayerMass`), the class map
`wholeClassMap` and the profile identity `truncationProfile_wholeClassMap` of
`Section15ActualFullTruncationCountClassBridge`. The atom smallness and
`rateConstant ≥ 0` are the class sum's `atomSmall` and `rateNonnegative`; its
threshold reads only constants fixed before the width. The strict input
`Before ℓ` follows from the head's `Through L`
(`actualCoveredProposition61Before_of_through_last`).

## Nonclaims

The rate is NOT proved here (statement only). No spatial density bound is
needed by the statement. Proposition 6.3, the factor two, the sum over the
`L` prior sectors and the residual term `Err((ℓ−1)τ)` are not treated.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.Section15SuppliedClassRateStatement

open Classical MeasureTheory Boltzmann.Molecule Boltzmann.Statistical Boltzmann.HardSphere
open BlueprintActualCoveredNativeLayerRecursion
open Section15QuantitativeClassSum Section15ClassCoverage
open Section15ActualFullTruncationCountClassBridge
open Section6ActualPositiveLayerTruncationClassReadback
open Boltzmann.HardSphere.Section5ActualAE.Topological.Section5ActualMeasurableLayerApproximation
open scoped ENNReal NNReal BigOperators

noncomputable section

/-- **The per-class rate on the supplied truncation classes** (statement only).
`T, β, A, B0` are Theorem 1's datum parameters. The rate constant and the
maximal width (with the per-atom smallness of the class sum) are fixed before
`L`; the logarithmic powers and `c > 0` per `L`; one `ε₀` per numerical width
`0 < width ≤ widthMax`. Below it, for every compatible record with this `L` and
`Γ`, `Γ + 2 ≤ |log ε|`, `τ ≤ width` and the horizon `L τ ≤ T`, every initial law
and solution `q` with Theorem 1's package, every layer `ℓ` with `Before ℓ`,
every `1 ≤ s ≤ |log ε|` and every whole class of the layer with the supplied
top clause, the root-scaled whole-class PLUS is at most the page-178 class
rate at FRONT's profile `(|M|, ρ', κ)`. -/
def Section15SuppliedClassRate (d Gamma : ℕ) (T beta A B0 : ℝ) : Prop :=
  ∀ hd : 2 ≤ d,
    ∃ rateConstant widthMax : ℝ, 0 ≤ rateConstant ∧ 0 < widthMax ∧
      (3125 * 2 ^ 33 : ℝ) * rateConstant * widthMax ^ (1 / 9 : ℝ) ≤ 1 / 2 ∧
      ∀ L : ℕ, ∃ logPower rootLogPower c : ℝ, 0 < c ∧
        ∀ width : ℝ, 0 < width → width ≤ widthMax →
          ∃ epsilon0 : ℝ, 0 < epsilon0 ∧
            ∀ parameters : Proposition325Parameters,
              parameters.DimensionCompatible d → parameters.L = L →
              parameters.Gamma = Gamma → parameters.epsilon ≤ epsilon0 →
              (parameters.Gamma : ℝ) + 2 ≤ |Real.log parameters.epsilon| →
              (parameters.tau.1 : ℝ) ≤ width →
              BlueprintNativeLayerRecursion.nativeGridTime parameters parameters.L ≤ T →
              ∀ (two : ∀ n, 1 ≤ n → n ≤ parameters.L → 2 ≤ parameters.Lambda n)
                (f0 : OneParticleProbabilityDensity d) (finite : ∀ point, f0 point ≠ ⊤)
                (q : Kinetic.TimeDependentDensity d),
                TheoremOneClassicalInitialRegularity beta B0 f0 →
                Kinetic.FiniteIntervalClassicalBoltzmannSolution T f0 q →
                Boltzmann.Main.maxwellianEssSupBound beta A q T →
                (∀ t ∈ Kinetic.paperSolutionTimeInterval T,
                  Kinetic.BolNormBounded beta (q t)
                    (Boltzmann.Main.theoremOneSpatialEssentialDensityCoefficient
                      beta T A B0 d).toReal) →
                ∀ ell : PositiveCumulantLayerIndex parameters.L,
                  ActualCoveredProposition61Before parameters hd two f0 finite beta q ell.1 →
                  ∀ s : ℕ, 1 ≤ s → (s : ℝ) ≤ |Real.log parameters.epsilon| →
                  ∀ target : ActualPositiveTruncationWholeClass (parameters.fParameters ell) s,
                    WholeClassTopSupplied d parameters.epsilon parameters.Gamma target →
                    ENNReal.ofReal (parameters.epsilon ^ (s * (d - 1))) *
                        actualPositiveTruncationWholeClassPLUS parameters.epsilon
                          parameters.epsilon_positive parameters.tau
                          (actualMeasurableLayerApproximation parameters hd two f0 finite) .near
                          target ≤
                      ENNReal.ofReal (classRate parameters d rateConstant width logPower
                        rootLogPower c (wholeClassProfile target))

/-! ## Consumer helpers -/

/-- **The supplied-indicator weight obeys the class rate.** A bound for the
supplied classes gives the bound for the summand
`ε^{s(d−1)} · indicator_{supplied}(PLUS)` of
`actualFullTruncationSuppliedClassPLUSLayerMass` at every whole class (the
unsupplied summands vanish). -/
theorem rootScaled_suppliedIndicator_le_classRate {d : ℕ}
    (parameters : Proposition325Parameters) (hd : 2 ≤ d)
    (two : ∀ n, 1 ≤ n → n ≤ parameters.L → 2 ≤ parameters.Lambda n)
    (f0 : OneParticleProbabilityDensity d) (finite : ∀ point, f0 point ≠ ⊤)
    (ell : PositiveCumulantLayerIndex parameters.L) (s : ℕ) (rate : ℕ × ℕ × ℕ → ℝ)
    (supplied : ∀ target : ActualPositiveTruncationWholeClass (parameters.fParameters ell) s,
      WholeClassTopSupplied d parameters.epsilon parameters.Gamma target →
      ENNReal.ofReal (parameters.epsilon ^ (s * (d - 1))) *
          actualPositiveTruncationWholeClassPLUS parameters.epsilon parameters.epsilon_positive
            parameters.tau (actualMeasurableLayerApproximation parameters hd two f0 finite) .near
            target ≤
        ENNReal.ofReal (rate (wholeClassProfile target)))
    (target : ActualPositiveTruncationWholeClass (parameters.fParameters ell) s) :
    ENNReal.ofReal (parameters.epsilon ^ (s * (d - 1))) *
        (suppliedClasses d parameters ell s).indicator
          (actualPositiveTruncationWholeClassPLUS parameters.epsilon parameters.epsilon_positive
            parameters.tau (actualMeasurableLayerApproximation parameters hd two f0 finite) .near)
          target ≤
      ENNReal.ofReal (rate (wholeClassProfile target)) := by
  by_cases member : target ∈ suppliedClasses d parameters ell s
  · rw [Set.indicator_of_mem member]
    exact supplied target member
  · rw [Set.indicator_of_notMem member, mul_zero]
    exact zero_le

/-- **`Before ℓ` from the head's `Through L`**: the strict induction input at every
positive layer `ℓ ≤ L` (`before_of_through` at `ℓ − 1`). -/
theorem actualCoveredProposition61Before_of_through_last {d : ℕ}
    (parameters : Proposition325Parameters) (hd : 2 ≤ d)
    (two : ∀ n, 1 ≤ n → n ≤ parameters.L → 2 ≤ parameters.Lambda n)
    (f0 : OneParticleProbabilityDensity d) (finite : ∀ point, f0 point ≠ ⊤)
    (beta : ℝ) (q : Kinetic.TimeDependentDensity d)
    (through : ActualCoveredProposition61Through parameters hd two f0 finite beta q parameters.L)
    (ell : PositiveCumulantLayerIndex parameters.L) :
    ActualCoveredProposition61Before parameters hd two f0 finite beta q ell.1 := by
  have upper : ell.1 ≤ parameters.L := (Finset.mem_Icc.mp ell.2).2
  exact before_of_through parameters hd two f0 finite beta q ell.1 upper
    { early_le := le_trans (Nat.sub_le _ _) upper
      measurable := fun k early => through.measurable k (by omega)
      actualAE := fun k early => through.actualAE k (by omega)
      bound := fun k early => through.bound k (by omega) }

end

end Boltzmann.Estimates.Section15SuppliedClassRateStatement
