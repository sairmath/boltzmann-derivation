module

public import Boltzmann.HardSphere.Remark513Equation532Definition57GlobalCollisionBound
public import Boltzmann.HardSphere.Remark513Equation532FixedCountRawCountReduction
public import Boltzmann.HardSphere.Remark513Equation532UpperDefinition57ParticleCountBound

/-!
# Definition-5.11 finiteness and equation-(5.32) summability

The exact Definition-5.7 cluster bounds now provide the sole collision-atom
input left by the committed raw-count finite-code reduction.  Consequently
every fixed-particle-count error-class fiber is finite.  The paper's global
particle-count cap then makes the complete Definition-5.11 error quotient
finite, which supplies pointwise summability of the outer upper class sum in
equation (5.32).

The final summability theorem retains the existing realization, naturality,
density invariance, and integrability data.  It removes only the previously
separate combinatorial finiteness premise.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open Boltzmann.Molecule

noncomputable section

/-- Every fixed-particle-count fiber of the exact Definition-5.11 error
quotient is finite.  The explicit uniform collision bound is
`p * (Lambda + Gamma)`. -/
theorem definition511FError_fixedParticleCount_finite
    {parameters : Definition57Parameters} {ell s p : ℕ} :
    Finite
      {moleculeClass : Definition511FError parameters ell s //
        definition537Definition511FErrorParticleCount moleculeClass = p} := by
  apply definition511FError_fixedParticleCount_finite_of_collisionAtoms_bound
    (collisionBound := p * (parameters.Lambda + parameters.Gamma))
  intro M
  exact
    definition57Exact_collisionAtoms_card_le_particle_mul_Lambda_add_Gamma
      parameters M.1.1 p M.2.1 M.1.2.1.2.2.2.2.1

/-- The complete exact Definition-5.11 error quotient is finite.  The
bounded particle-count assembly uses the paper-derived cap
`s * Lambda * Lambda`; fixed fibers are available for every `p`. -/
theorem definition511FError_finite
    {parameters : Definition57Parameters} {ell s : ℕ} :
    Finite (Definition511FError parameters ell s) := by
  apply definition511FError_finite_of_particleCount_fibers
  intro p _particleCountLe
  exact definition511FError_fixedParticleCount_finite

/-- At every fixed paper root, equation (5.32)'s outer Definition-5.11 error
class sum is summable with no remaining combinatorial premise. -/
theorem definition511FErrorEquation532UpperSummable
    {d ell : ℕ} (parameters : Definition57Parameters) (s : ℕ)
    {epsilon : ℝ} {tau : PositiveLayerWidth}
    (realizations : Definition57ExactFErrorEquation532UpperRealizationFamily
      d ell parameters s epsilon tau)
    (naturality : Definition57ExactFErrorEquation532UpperNaturalityFamily
      d ell parameters s realizations)
    (density : Definition57RealDensityEvolution d)
    (densityInvariant :
      Definition57RealDensityMoleculeDataIsoInvariant density)
    (integrableFamily :
      Definition57ExactFErrorEquation532UpperIntegrableFamily
        d ell parameters s realizations density)
    (z : PaperConfiguration d s) :
    Definition511FErrorEquation532UpperSummable parameters s realizations
      naturality density densityInvariant integrableFamily z := by
  letI : Finite (Definition511FError parameters ell s) :=
    definition511FError_finite
  exact Definition511FErrorEquation532UpperSummable.of_finite
    parameters s realizations naturality density densityInvariant
      integrableFamily z

end

end Boltzmann.HardSphere
