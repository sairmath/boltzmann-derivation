module

public import Boltzmann.Molecule.Section14ZeroOrderClass
public import Boltzmann.Molecule.Section14ZeroOrderSourceTerm

/-!
# The physical zero-order source sum is exactly one free term

Use the unchanged class integral realization on the original exact T
quotient. Its existing representative oracle is evaluated at the actual
zero-order representative, so no new integral identity is supplied as an
assumption. The original quotient has one class, giving multiplicity one
for the free input in (14.6), including its absolute counterpart.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule
open Classical
open scoped BigOperators NNReal
noncomputable section

variable (parameters : MoleculeData.Definition320TParameters)
  {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
  {tau : PositiveLayerWidth} {fA : ApproximateOneParticleDensity d}

include hd positive

/-- The original exact-T class realization computes the proved physical
free term on its actual zero-order representative. -/
theorem section14_zeroOrder_classSignedIntegral (C : Section14ZeroOrderClass parameters)
    (realization : MoleculeClassIntegralRealization d epsilon tau fA (section14ZeroOrderClassToExactT parameters C))
    (phase : PhasePoint d) :
    realization.signed (fun _ => phase) =
      fA (((parameters.ell - 1 : ℕ) : ℝ≥0) * tau.val)
        (Kinetic.freeTransport (-(tau.val : ℝ)) phase) := by
  have represents : Quotient.mk _ ⟨C.out.1, C.out.2.exactT⟩ = section14ZeroOrderClassToExactT parameters C :=
    congrArg (section14ZeroOrderClassToExactT parameters) (Quotient.out_eq C)
  change realization.oracleDescendedSigned _ = _
  rw [← realization.signed_representation_independent C.out.1 C.out.2.exactT represents (fun _ => phase)]
  exact (section14_zeroOrder_physicalIntegral C.out.2.exactT C.out.2.rhoZero C.out.2.atoms
    (realization.representativeIntegralOracle C.out.1 C.out.2.exactT represents) hd positive phase).trans
    (by rw [C.out.2.exactT.1])

/-- The same original class realization computes the absolute physical
free input from the unchanged full-Q definition. -/
theorem section14_zeroOrder_classAbsoluteIntegral (C : Section14ZeroOrderClass parameters)
    (realization : MoleculeClassIntegralRealization d epsilon tau fA (section14ZeroOrderClassToExactT parameters C))
    (phase : PhasePoint d) :
    realization.absolute (fun _ => phase) =
      |fA (((parameters.ell - 1 : ℕ) : ℝ≥0) * tau.val)
        (Kinetic.freeTransport (-(tau.val : ℝ)) phase)| := by
  have represents : Quotient.mk _ ⟨C.out.1, C.out.2.exactT⟩ = section14ZeroOrderClassToExactT parameters C :=
    congrArg (section14ZeroOrderClassToExactT parameters) (Quotient.out_eq C)
  change realization.oracleDescendedAbsolute _ = _
  rw [← realization.absolute_representation_independent C.out.1 C.out.2.exactT represents (fun _ => phase)]
  exact (section14_zeroOrder_absolutePhysicalIntegral C.out.2.exactT C.out.2.rhoZero C.out.2.atoms
    (realization.representativeIntegralOracle C.out.1 C.out.2.exactT represents) hd positive phase).trans
    (by rw [C.out.2.exactT.1])

/-- The whole original zero-order source sum, signed and absolute, contains
precisely one copy of the actual free input. -/
theorem section14_zeroOrder_physicalSums (particleCap : 1 < parameters.clusterCap)
    (realizations : ∀ C : Section14ZeroOrderClass parameters,
      MoleculeClassIntegralRealization d epsilon tau fA (section14ZeroOrderClassToExactT parameters C))
    (phase : PhasePoint d) :
    letI := section14ZeroOrderClassUnique parameters particleCap
    (∑ C : Section14ZeroOrderClass parameters, (realizations C).signed (fun _ => phase)) =
        fA (((parameters.ell - 1 : ℕ) : ℝ≥0) * tau.val)
          (Kinetic.freeTransport (-(tau.val : ℝ)) phase) ∧
      (∑ C : Section14ZeroOrderClass parameters, (realizations C).absolute (fun _ => phase)) =
        |fA (((parameters.ell - 1 : ℕ) : ℝ≥0) * tau.val)
          (Kinetic.freeTransport (-(tau.val : ℝ)) phase)| := by
  letI := section14ZeroOrderClassUnique parameters particleCap
  simp only [Finset.univ_unique, Finset.sum_singleton,
    section14_zeroOrder_classSignedIntegral parameters hd positive,
    section14_zeroOrder_classAbsoluteIntegral parameters hd positive, and_self]

end
end Boltzmann.Molecule
