module

public import Boltzmann.Molecule.CumulantFormula
public import Boltzmann.Molecule.Proposition325RepresentationNeutralConsumerView

/-!
# Initial-density representation in equation (3.16)

Proposition 3.25, equation (3.16) on printed page 34, begins with the
initial-value identity `f^A(0) = f_0`.  The source-facing real function
`Proposition325Dependencies.initialOneParticleDensityReal` represents the
paper's `f_0`, whereas the grand-canonical implementation uses the
`ENNReal`-valued probability density
`Proposition325Dependencies.initialOneParticleDensity`.  The dependency
record relates those two carriers by an exact `ENNReal.ofReal` bridge.

The two direct imports are intentional.  `CumulantFormula` owns the complete
legacy equation-(3.16), class-enumeration, and integral-realization types
retained in the old public signatures.  The representation-neutral consumer
view owns `Proposition325InitialApproximation`, which is the only formula
clause required by the new core.  Neither public interface relies on the
other import merely re-exporting its type transitively.

The two core theorems below consume only
`Proposition325InitialApproximation`, the representation-neutral projection
of that initial-value identity.  They give the exact `ENNReal.ofReal` form
consumed by the grand-canonical law and its finite-real `ENNReal.toReal`
companion.  The latter uses the recorded nonnegativity of the real initial
density.  The two legacy theorems retain their complete equation-(3.16)
signatures and delegate to the core through the first conjunct.

These are conditional representation lemmas.  They do not construct the
parameters, dependency record, class enumerations, or integral realizations;
prove or reconstruct `Proposition325Equation316` or either complete
Proposition-3.25 formula package; identify an initial sector density or
hard-sphere evolution; establish any positive-time property of `f^A`; or
prove an initial cumulant, Proposition 5.18, or a zero-time correlation
estimate.  No representation equivalence, aggregate-to-termwise inference,
parameter choice, hierarchy estimate, or additional normalization is used.
-/

@[expose] public section

namespace Boltzmann.Molecule

open Boltzmann.Statistical

noncomputable section

set_option autoImplicit false
set_option warningAsError true

/-- The representation-neutral initial approximation, transported to the
exact nonnegative one-particle-density carrier used by the grand-canonical
initial law. -/
theorem initialOneParticleDensity_eq_ofReal_fA_zero_of_initialApproximation
    {d : ℕ} {parameters : Proposition325Parameters}
    {data : Proposition325Dependencies d parameters}
    (hinitial : Proposition325InitialApproximation data)
    (z : Boltzmann.PhasePoint d) :
    data.initialOneParticleDensity z = ENNReal.ofReal (data.fA 0 z) := by
  rw [hinitial z]
  exact data.initialOneParticleDensity_eq_ofReal z

/-- The finite-real companion of the representation-neutral bridge. -/
theorem
    initialOneParticleDensity_toReal_eq_fA_zero_of_initialApproximation
    {d : ℕ} {parameters : Proposition325Parameters}
    {data : Proposition325Dependencies d parameters}
    (hinitial : Proposition325InitialApproximation data)
    (z : Boltzmann.PhasePoint d) :
    (data.initialOneParticleDensity z).toReal = data.fA 0 z := by
  rw [
    initialOneParticleDensity_eq_ofReal_fA_zero_of_initialApproximation
      hinitial z,
    ENNReal.toReal_ofReal]
  rw [hinitial z]
  exact data.initialOneParticleDensityReal_nonnegative z

/-- The legacy equation-(3.16) signature, retained as a wrapper around the
representation-neutral core. -/
theorem initialOneParticleDensity_eq_ofReal_fA_zero
    {d : ℕ} {parameters : Proposition325Parameters}
    {data : Proposition325Dependencies d parameters}
    {classes : Proposition325ClassEnumerations parameters}
    {integrals : Proposition325IntegralRealizations d parameters data.fA
      classes}
    (h316 : Proposition325Equation316 data classes integrals)
    (z : Boltzmann.PhasePoint d) :
    data.initialOneParticleDensity z = ENNReal.ofReal (data.fA 0 z) :=
  initialOneParticleDensity_eq_ofReal_fA_zero_of_initialApproximation
    h316.1 z

/-- The legacy finite-real signature, retained as a wrapper around the
representation-neutral core. -/
theorem initialOneParticleDensity_toReal_eq_fA_zero
    {d : ℕ} {parameters : Proposition325Parameters}
    {data : Proposition325Dependencies d parameters}
    {classes : Proposition325ClassEnumerations parameters}
    {integrals : Proposition325IntegralRealizations d parameters data.fA
      classes}
    (h316 : Proposition325Equation316 data classes integrals)
    (z : Boltzmann.PhasePoint d) :
    (data.initialOneParticleDensity z).toReal = data.fA 0 z :=
  initialOneParticleDensity_toReal_eq_fA_zero_of_initialApproximation
    h316.1 z

end

end Boltzmann.Molecule
