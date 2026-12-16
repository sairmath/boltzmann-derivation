module

public import Boltzmann.Main.Proposition518Equation579H0FAZeroCumulantMajorantIntegral
public import Boltzmann.Main.Proposition518Equation579H0TensorAmbientSeriesCumulantRepresentationBridge

/-!
# Concrete-signed canonical-`H0` zero-time terminal

## Composition and source map

Equation (3.16) on printed page 34 identifies `f^A(0)` with the normalized
initial one-particle density.  Equations (5.79)--(5.82) on printed pages
55--56 motivate the canonical-`H0` retained series and molecule bound, while
Step 5 on printed page 62 supplies the independent excluded-overlap rate.

The theorem below composes two already proved interfaces.  The finite
majorant endpoint bounds the genuine generated zero-time correlation error by
the exact retained certified-branch count plus `epsilon ^ targetRate`, given a
`RepresentationAt` premise for every nonempty target in the current sector.
The representation bridge obtains that family from one supplied canonical
`Proposition518Equation579ConcreteSignedCumulantRepresentation`.  The upper
sector cap `s <= parameters.A 0` required by the bridge is derived from the
same logarithmic range and dimension compatibility already present in the
terminal endpoint.

The threshold dependencies and relative order of all inherited binders are
unchanged: `d`, `L`, `beta`, `A`, and `targetRate` are fixed before one
positive threshold; the time horizon, parameter and dependency records,
equation-(3.16) realization, initial law, flow, layer-zero premises, solution,
sector, and source family all remain later.  Since the replacement concrete-
signed predicate already quantifies over all sectors, it is independent of
the current `s` and is placed immediately after the solution and Maxwellian
premises, before the sector binder.  The same `parameters.epsilon` is used by
the representation, majorant, excluded-overlap estimate, and conclusion.

## Strong-premise and scope boundary

The supplied concrete-signed representation is strictly stronger than the
family consumed by the endpoint: by definition it covers every admissible
sector and every target, including the empty target.  This module does not
construct that global premise or prove it inhabited.  It merely projects the
premise in the termwise-to-consumer direction and never derives termwise
information from an aggregate equality.

The source family, paper solution, Maxwellian estimate, and all equation-
(3.15)/(3.16)/(3.18) interfaces remain supplied.  The finite branch count is
not proved epsilon-small, so the conclusion is finite but not a decaying
zero-time rate.  This module proves neither complete equation (5.82),
Proposition 5.18, the full zero-time paper rate, nor Theorem 1.
-/

@[expose] public section

namespace Boltzmann.Main

open Boltzmann.Combinatorics Boltzmann.Estimates Boltzmann.Kinetic
  Boltzmann.Molecule Boltzmann.Statistical MeasureTheory

noncomputable section

set_option autoImplicit false
set_option warningAsError true

/-- The finite count-plus-power zero-time endpoint after replacing its
nonempty one-target representation family by one supplied stronger global
canonical concrete-signed representation. -/
theorem
    exists_pos_correlationErrorL1_zero_le_allH0FAZeroRetainedBranchCount_add_rpow_of_concreteSigned_of_paperSolution_maxwellianEssSupBound_of_cast_le_log_fixedScales
    (d L : ℕ) (beta A targetRate : ℝ)
    (hd : 2 ≤ d) (hbeta : 0 < beta)
    (hrate : targetRate < (d : ℝ)) :
    ∃ epsilon0 : ℝ, 0 < epsilon0 ∧
      ∀ (T : ℝ), 0 ≤ T →
        ∀ (parameters : Proposition325Parameters),
          parameters.DimensionCompatible d → parameters.L = L →
          parameters.epsilon ≤ epsilon0 →
          ∀ (data : Proposition325Dependencies d parameters)
            (classes : Proposition325ClassEnumerations parameters)
            (integrals : Proposition325IntegralRealizations d parameters
              data.fA classes),
            Proposition325Equation316 data classes integrals →
            ∀ (initial : Proposition325InitialLaw d parameters)
              (originalFlow : Proposition325OriginalFlowRealization d),
              data.MatchesInitialLaw initial →
              data.MatchesOriginalFlow initial originalFlow →
              Proposition325Equation315 data →
              Proposition325Equation318 data classes integrals →
              Proposition325LayerZeroTruncationMatch data →
              Proposition325EmptyCumulant data →
              ∀ (f : TimeDependentDensity d),
                PaperBoltzmannSolution T
                    (fun w ↦ data.initialOneParticleDensity w) f →
                maxwellianEssSupBound beta A f T →
                Proposition518Equation579ConcreteSignedCumulantRepresentation
                  data
                    (fun _s H0 H1 _F z ↦
                      equation579AmbientSeriesRealCoefficient
                        data H0 H1 z) →
                ∀ {s : ℕ}, 1 ≤ s →
                  (s : ℝ) ≤ |Real.log parameters.epsilon| →
                  ∀ (_sources :
                    Equation579NonemptyH0BottomForestSourceFamily d s),
                    correlationErrorL1 parameters.epsilon
                        (originalGrandCanonicalEvolution
                          originalFlow.regularity
                          originalFlow.dimension_at_least_two
                          parameters.epsilon_positive
                          initial.oneParticleDensity)
                        s 0 initial.oneParticleDensity ≤
                      ENNReal.ofReal
                          (equation579AllNonemptyH0RetainedBranchCount s) +
                        ENNReal.ofReal
                          (parameters.epsilon ^ targetRate) := by
  obtain ⟨epsilon0, hepsilon0, hterminal⟩ :=
    exists_pos_correlationErrorL1_zero_le_allH0FAZeroRetainedBranchCount_add_rpow_of_paperSolution_maxwellianEssSupBound_of_cast_le_log_fixedScales
      d L beta A targetRate hd hbeta hrate
  refine ⟨epsilon0, hepsilon0, ?_⟩
  intro T hT parameters hdimension hL hepsilon data classes integrals h316
    initial originalFlow hinitial hflow h315 h318 hzero hEmpty f solution hmax
    hrepresentation s hs1 hslog sources
  have hsA : s ≤ parameters.A 0 :=
    ((parameters.A_terminal_spec s).2 hslog).trans
      (A_terminal_le_A_zero parameters hdimension (by omega))
  exact hterminal T hT parameters hdimension hL hepsilon data classes
    integrals h316 initial originalFlow hinitial hflow h315 h318 hzero hEmpty
      f solution hmax hs1 hslog
        (all_nonempty_H0TensorAmbientSeriesCumulantRepresentations_of_concreteSigned
          hrepresentation hsA) sources

#print axioms
  exists_pos_correlationErrorL1_zero_le_allH0FAZeroRetainedBranchCount_add_rpow_of_concreteSigned_of_paperSolution_maxwellianEssSupBound_of_cast_le_log_fixedScales

end

end Boltzmann.Main
