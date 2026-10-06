module

public import Boltzmann.Estimates.PositiveTimeCommonContextFamily
public import Boltzmann.Molecule.Proposition325ParameterConstruction

/-!
# Constructing the common positive-time family shell

This module constructs the representation-neutral positive-time family shell
from fixed scalar parameters and genuinely time-dependent Section-4--5 data.
It is Lean-derived packaging, not a verbatim paper existence theorem.

The full direct source map is Definition 1.3 and equation (1.7), printed page
5, through `Proposition325Dependencies.toInitialLaw`; the equation-(1.11)
correlation seam on the same page, retained as the supplied
`MatchesOriginalFlow` witness; Definition 1.6(1), equation (1.30), printed
page 13, specialized independently at each selected `t : Ioc 0 T` to
`tau = t / L`; and the fixed scalar data of Definition 1.6(2)--(3) with the
exact equation-(1.32) floor semantics and cap recurrences on printed page 14.
The construction copies the supplied initial density and flow witnesses and
proves the initial-law match definitionally.  It neither constructs the
original hard-sphere flow nor proves its equation-(1.11) finiteness seam.

The selected-time equation-(1.30) identity does not establish the paper's
global interval subdivision.  Equation (1.32) prints a real terminal cap;
the imported parameter constructor gives its exact natural-floor range
refinement and the two printed recurrences, not a definitional equality
between a natural cap and `|log epsilon|`.

The constructor takes `L`, epsilon, `Gamma`, both `Cstar` objects, and their
positivity data after they have been chosen.  It assigns no quantitative
meaning to equations (1.31) or (1.33), proves no allowed-dependency statement,
and does not implement equation (1.34).  It constructs no Section-4--5 data,
initial-density equality, original-flow match, exact-root-fiber payload, any
of the six reduced analytic fields, `f 0 = f0`, zero boundary, Formulae or
enumeration package, Proposition 5.18, `B0`, or Theorem 1.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates

open Set Boltzmann.Kinetic Boltzmann.Molecule
open scoped NNReal

noncomputable section

/-- Construct all derived fields of a common positive-time family from fixed
scales and the three remaining genuinely time-dependent premises. -/
noncomputable def CommonPositiveTimeContextFamily.ofFixedScales
    (d L : ℕ) (T : ℝ≥0) (epsilon beta Cstar14 : ℝ)
    (f0 : Boltzmann.Statistical.OneParticleProbabilityDensity d)
    (f : TimeDependentDensity d)
    (originalFlow : Proposition325OriginalFlowRealization d)
    (hL : 1 ≤ L) (hepsilon : 0 < epsilon) (hepsilon_lt_one : epsilon < 1)
    (hlog : 1 ≤ |Real.log epsilon|) (hbeta : 0 < beta)
    (Gamma : ℕ) (hGamma : 1 ≤ Gamma)
    (parameterCstar : ℝ) (hparameterCstar : 0 < parameterCstar)
    (contextCstar : ℕ → ℝ)
    (hcontextCstar : ∀ j, 1 ≤ j → j ≤ 15 → 0 < contextCstar j)
    (hcontextCstar14 : contextCstar 14 = Cstar14)
    (data : ∀ t : Ioc (0 : ℝ≥0) T,
      Proposition325Dependencies d
        (Proposition325Parameters.ofPositiveTimeFixedScales
          d L T epsilon hL hepsilon hepsilon_lt_one hlog
            Gamma hGamma parameterCstar hparameterCstar t))
    (hinitialDensity : ∀ t, (data t).initialOneParticleDensity = f0)
    (hflow : ∀ t, (data t).MatchesOriginalFlow
      (data t).toInitialLaw originalFlow) :
    CommonPositiveTimeContextFamily
      d L T epsilon beta Cstar14 f0 f originalFlow where
  context t :=
    { parameters := Proposition325Parameters.ofPositiveTimeFixedScales
        d L T epsilon hL hepsilon hepsilon_lt_one hlog
          Gamma hGamma parameterCstar hparameterCstar t
      dimension_compatible := rfl
      beta := beta
      beta_positive := hbeta
      Cstar := contextCstar
      Cstar_positive := hcontextCstar
      solution := f
      data := data t }
  layerCount_eq _t := rfl
  tau_eq_div _t := rfl
  epsilon_eq _t := rfl
  beta_eq _t := rfl
  Cstar14_eq _t := hcontextCstar14
  solution_eq _t := rfl
  initial t := (data t).toInitialLaw
  initialDensity_eq t := hinitialDensity t
  matchesInitialLaw _t := ⟨rfl, rfl, fun _N ↦ rfl⟩
  matchesOriginalFlow t := hflow t

end


end Boltzmann.Estimates

#print axioms Boltzmann.Estimates.CommonPositiveTimeContextFamily.ofFixedScales
