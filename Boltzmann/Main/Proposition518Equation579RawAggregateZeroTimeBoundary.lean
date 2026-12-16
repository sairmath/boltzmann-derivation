module

public import Boltzmann.Main.Proposition518Equation579RawAggregateZeroTimeRate
public import Boltzmann.Main.ZeroTimeCorrelationBoundary

/-!
# Raw-aggregate zero-time correlation boundary

## Source map

Equation (1.16) on printed page 6 is the supplied Maxwellian bound, while
equation (1.18) on the same page is the correlation-error estimate packaged by
`ZeroTimeCorrelationBound`.  Equations (3.15)--(3.18) on printed page 34 give
the finite layer-zero cumulant expansion and its structural interfaces.

Proposition 5.18 on printed pages 54--56 proves the initial cumulant expansion
and estimates it through equations (5.70)--(5.82).  The imported raw-aggregate
rate implements the resulting layer-zero estimate at an arbitrary exponent
strictly below both the initial-link exponent and the dimension.  The two
private scalar lemmas below verify those strict inequalities for the paper's
explicit exponent `paperTheta d`; the public theorem then packages that rate
as the exact uniform zero-time boundary consumed by the closed-time interface.

The proof of Theorem 1 on printed page 62 treats positive final times using
Propositions 6.1--6.3.  No such positive-time argument is performed here.

## Scope and nonclaims

The Proposition-3.25 equations, layer-zero truncation match, initial-law and
original-flow matches, paper solution, and global equation-(1.16) Maxwellian
bound remain explicit premises.  No `B0` hypothesis is needed for this
zero-time consequence because the imported theorem obtains the finite spatial
density cap directly from the Maxwellian bound.

No declaration assumes `Proposition325EmptyCumulant`, an individual
`RepresentationAt`, or a concrete-signed representation.  This module does
not construct the Proposition-3.25 data, invert an aggregate identity
termwise, prove the positive-time estimates, propagate the boundary in time,
or establish Proposition 5.18 in full or Theorem 1.
-/

@[expose] public section

namespace Boltzmann.Main

open Boltzmann.Combinatorics Boltzmann.Estimates Boltzmann.Kinetic
  Boltzmann.Molecule Boltzmann.Statistical MeasureTheory
open scoped ENNReal

noncomputable section

set_option autoImplicit false
set_option warningAsError true

private theorem paperTheta_lt_initialLinkUpsilon (d : ℕ) :
    paperTheta d < initialLinkUpsilon d := by
  have hexponent_lt :
      -((d : ℝ) + 8) < (((-(d : ℤ) - 1 : ℤ) : ℤ) : ℝ) := by
    push_cast
    linarith
  calc
    paperTheta d = Real.rpow 3 (-((d : ℝ) + 8)) / 2 := rfl
    _ < Real.rpow 3 (-((d : ℝ) + 8)) := by
      exact div_lt_self (Real.rpow_pos_of_pos (by norm_num) _) (by norm_num)
    _ < Real.rpow 3 (((-(d : ℤ) - 1 : ℤ) : ℤ) : ℝ) :=
      Real.strictMono_rpow_of_base_gt_one (by norm_num) hexponent_lt
    _ = initialLinkUpsilon d := by
      unfold initialLinkUpsilon
      exact Real.rpow_intCast (3 : ℝ) (-(d : ℤ) - 1)

private theorem paperTheta_lt_dimension {d : ℕ} (hd : 2 ≤ d) :
    paperTheta d < (d : ℝ) := by
  have htheta_lt_one : paperTheta d < 1 := by
    rw [paperTheta]
    have hpow_lt_one : Real.rpow (3 : ℝ) (-((d : ℝ) + 8)) < 1 := by
      exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
    have hpow_pos : 0 < Real.rpow (3 : ℝ) (-((d : ℝ) + 8)) :=
      Real.rpow_pos_of_pos (by norm_num) _
    nlinarith
  have hone_le_d : (1 : ℝ) ≤ d := by
    exact_mod_cast (show 1 ≤ d by omega)
  exact htheta_lt_one.trans_le hone_le_d

/-- The representation-free raw-aggregate rate at the paper exponent supplies
the uniform generated zero-time correlation boundary at fixed scales. -/
theorem
    exists_pos_zeroTimeCorrelationBound_of_initialLaw_of_paperSolution_maxwellianEssSupBound_fixedScales
    (d L : ℕ) (beta A : ℝ)
    (hd : 2 ≤ d) (hbeta : 0 < beta) :
    ∃ epsilon0 : ℝ, 0 < epsilon0 ∧
      ∀ (T : ℝ), 0 ≤ T →
        ∀ (parameters : Proposition325Parameters),
          parameters.DimensionCompatible d → parameters.L = L →
          parameters.epsilon ≤ epsilon0 →
          ∀ (data : Proposition325Dependencies d parameters)
            (classes : Proposition325ClassEnumerations parameters)
            (integrals : Proposition325IntegralRealizations d parameters
              data.fA classes)
            (initial : Proposition325InitialLaw d parameters)
            (originalFlow : Proposition325OriginalFlowRealization d),
            Proposition325Equation315 data →
            Proposition325Equation316 data classes integrals →
            Proposition325Equation318 data classes integrals →
            Proposition325LayerZeroTruncationMatch data →
            data.MatchesOriginalFlow initial originalFlow →
            data.MatchesInitialLaw initial →
            ∀ (f : TimeDependentDensity d),
              PaperBoltzmannSolution T
                  (fun w ↦ data.initialOneParticleDensity w) f →
              maxwellianEssSupBound beta A f T →
              ZeroTimeCorrelationBound parameters.epsilon
                parameters.epsilon_positive initial.oneParticleDensity
                originalFlow.regularity
                originalFlow.dimension_at_least_two := by
  obtain ⟨epsilon0, hepsilon0, hrate⟩ :=
    exists_pos_correlationErrorL1_zero_le_epsilonPower_of_initialLaw_of_paperSolution_maxwellianEssSupBound_of_cast_le_log_fixedScales
      d L beta A (paperTheta d) hd hbeta
        (paperTheta_lt_initialLinkUpsilon d) (paperTheta_lt_dimension hd)
  refine ⟨epsilon0, hepsilon0, ?_⟩
  intro T hT parameters hdimension hL hepsilon data classes integrals initial
    originalFlow h315 h316 h318 hzero hflow hinitial f solution hmax s hs1
    hslog
  exact hrate T hT parameters hdimension hL hepsilon data classes integrals
    initial originalFlow h315 h316 h318 hzero hflow hinitial f solution hmax
      hs1 hslog

end

end Boltzmann.Main
