module

public import Boltzmann.HardSphere.Remark513Equation534Definition511
public import Boltzmann.HardSphere.Remark513Equation532Definition511RegularFinite
public import Boltzmann.HardSphere.Remark513Equation532Definition511FiniteSummability

/-!
# Equation-(5.34) orbit sums with no finiteness instance premise

The two equation-(5.34) orbit-sum identities for the canonical signed terms
were stated with a `Finite` instance premise on the Definition-5.11 class
carrier, which at the time was the only way to obtain the outer summability.

Both carriers are now known to be finite outright: `definition511F_finite` and
`definition511FError_finite` are theorems with no premises.  This module
restates the two identities without the instance premise.

These are removals of a hypothesis.  Every other input, and both displayed
identities, are unchanged.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open Boltzmann.Molecule

set_option autoImplicit false

noncomputable section

/-- The regular equation-(5.34) orbit-sum identity, with the finiteness of the
Definition-5.11 regular carrier supplied rather than assumed. -/
theorem definition511FEquation532CanonicalSignedTerm_equation534_orbitSum_of_finiteClasses
    {d ell : ℕ} (parameters : Definition57Parameters) (s : ℕ)
    {penrose : Definition57CarrierExactPenroseFamily d ell}
    (equation515 : Definition57Equation515CarrierExact d ell penrose)
    (epsilon : ℝ) (tau : PositiveLayerWidth)
    (density : Definition57RealDensityEvolution d)
    (densityInvariant :
      Definition57RealDensityMoleculeDataIsoInvariant density)
    (integrableFamily :
      Definition57ExactFEquation532CanonicalSignedIntegrableFamily
        parameters s penrose tau density)
    (z : PaperConfiguration d s) :
    (∑' moleculeClass : Definition511F parameters ell s,
      definition511FEquation532CanonicalSignedTerm parameters s equation515
        epsilon tau density densityInvariant integrableFamily
        moleculeClass z) =
      ∑' index : Definition511FRemark513OrbitIndex parameters ell s,
        definition511FEquation532CanonicalOrbitTerm parameters s penrose
          epsilon tau density integrableFamily z index := by
  letI : Finite (Definition511F parameters ell s) := definition511F_finite
  exact definition511FEquation532CanonicalSignedTerm_equation534_orbitSum_of_finite
    parameters s equation515 epsilon tau density densityInvariant
    integrableFamily z

/-- The exact-error equation-(5.34) orbit-sum identity, with the finiteness of
the Definition-5.11 error carrier supplied rather than assumed. -/
theorem definition511FErrorEquation532CanonicalSignedTerm_equation534_orbitSum_of_finiteClasses
    {d ell : ℕ} (parameters : Definition57Parameters) (s : ℕ)
    {penrose : Definition57CarrierExactPenroseFamily d ell}
    (equation515 : Definition57Equation515CarrierExact d ell penrose)
    (epsilon : ℝ) (tau : PositiveLayerWidth)
    (density : Definition57RealDensityEvolution d)
    (densityInvariant :
      Definition57RealDensityMoleculeDataIsoInvariant density)
    (integrableFamily :
      Definition57ExactFErrorEquation532CanonicalSignedIntegrableFamily
        parameters s penrose tau density)
    (z : PaperConfiguration d s) :
    (∑' moleculeClass : Definition511FError parameters ell s,
      definition511FErrorEquation532CanonicalSignedTerm parameters s
        equation515 epsilon tau density densityInvariant integrableFamily
        moleculeClass z) =
      ∑' index : Definition511FErrorRemark513OrbitIndex parameters ell s,
        definition511FErrorEquation532CanonicalOrbitTerm parameters s penrose
          epsilon tau density integrableFamily z index := by
  letI : Finite (Definition511FError parameters ell s) :=
    definition511FError_finite
  exact definition511FErrorEquation532CanonicalSignedTerm_equation534_orbitSum_of_finite
    parameters s equation515 epsilon tau density densityInvariant
    integrableFamily z

end

end Boltzmann.HardSphere
