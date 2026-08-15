import Boltzmann.Molecule.CumulantFormula

/-!
# Initial-density representation in equation (3.16)

Proposition 3.25, equation (3.16) on printed page 34, begins with the
initial-value identity `f^A(0) = f_0`.  The source-facing real function
`Proposition325Dependencies.initialOneParticleDensityReal` represents the
paper's `f_0`, whereas the grand-canonical implementation uses the
`ENNReal`-valued probability density
`Proposition325Dependencies.initialOneParticleDensity`.  The dependency
record relates those two carriers by an exact `ENNReal.ofReal` bridge.

The two theorems below compose the initial-value conjunct of
`Proposition325Equation316` with that representation bridge.  They give the
exact `ENNReal.ofReal` form consumed by the grand-canonical law and its
finite-real `ENNReal.toReal` companion.  The latter uses the recorded
nonnegativity of the real initial density.

These are conditional representation lemmas.  They do not construct the
parameters, dependency record, class enumerations, or integral realizations;
prove `Proposition325Equation316`; identify an initial sector density or
hard-sphere evolution; establish any positive-time property of `f^A`; or
prove an initial cumulant, Proposition 5.18, or a zero-time correlation
estimate.  No parameter choice, hierarchy estimate, or additional
normalization is inferred here.
-/

namespace Boltzmann.Molecule

open Boltzmann.Statistical

noncomputable section

set_option autoImplicit false

/-- The equation-(3.16) initial value, transported to the exact nonnegative
one-particle-density carrier used by the grand-canonical initial law. -/
theorem initialOneParticleDensity_eq_ofReal_fA_zero
    {d : ℕ} {parameters : Proposition325Parameters}
    {data : Proposition325Dependencies d parameters}
    {classes : Proposition325ClassEnumerations parameters}
    {integrals : Proposition325IntegralRealizations d parameters data.fA
      classes}
    (h316 : Proposition325Equation316 data classes integrals)
    (z : Boltzmann.PhasePoint d) :
    data.initialOneParticleDensity z = ENNReal.ofReal (data.fA 0 z) := by
  rw [h316.1 z]
  exact data.initialOneParticleDensity_eq_ofReal z

/-- The finite-real companion of the same equation-(3.16) representation
bridge. -/
theorem initialOneParticleDensity_toReal_eq_fA_zero
    {d : ℕ} {parameters : Proposition325Parameters}
    {data : Proposition325Dependencies d parameters}
    {classes : Proposition325ClassEnumerations parameters}
    {integrals : Proposition325IntegralRealizations d parameters data.fA
      classes}
    (h316 : Proposition325Equation316 data classes integrals)
    (z : Boltzmann.PhasePoint d) :
    (data.initialOneParticleDensity z).toReal = data.fA 0 z := by
  rw [initialOneParticleDensity_eq_ofReal_fA_zero h316 z,
    ENNReal.toReal_ofReal]
  rw [h316.1 z]
  exact data.initialOneParticleDensityReal_nonnegative z

end

end Boltzmann.Molecule
