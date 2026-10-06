module

public import Boltzmann.HardSphere.Definition514MarkedDataIsoOrbitConstancy
public import Boltzmann.HardSphere.Definition514ConstructedAmbientOrbitRootRestriction

/-!
# The equation-(5.61) Penrose premise, reduced to one factorization identity

Locked source: arXiv:2408.07818v3, Part 2 of the proof of Proposition 5.16,
equations (5.58)-(5.61), printed pages 52-53; Definition 5.7(2c) and equation
(5.15), printed page 41.

The constructed equation-(5.61) endpoint carries a pointwise premise: every
ambient Remark-5.13 orbit term must equal the product of the realized
component orbit terms at the allocation and component permutations selected
by the explicit carrier equivalence.  The premise quantifies over every
ambient non-root permutation, and the paper supplies no termwise statement.

Orbit constancy removes the quantifier.  Every ambient orbit term is the term
of the ambient representative and every component orbit term is the term of
that component, so the whole family of pointwise identities collapses to the
single identity

  `IN^Pen_{M_ℓ}(z) = ∏ IN^Pen_{component}(z restricted)`,

which is the equation-(5.60) factorization read on the realized components.
This file performs that reduction, and reads the constructed endpoint and the
(5.59)-(5.60) product formula off it.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule MeasureTheory

noncomputable section

variable {d : ℕ} {parameters : Definition57Parameters} {ell : ℕ} {Q : Finset ℕ}
  {penrose : Definition57CarrierExactPenroseFamily d ell}
  {rhs : Definition514Equation561IndependentRHS parameters ell Q}
  {realization : Definition514Equation561IndependentRHSRealization rhs}
  {reconstruction :
    Definition514Equation561PermutationRobustExactFComponentReconstruction
      realization}

/-- The equation-(5.60) factorization read on the realized components: the
ambient (5.42) weight at `z` is the product of the realized component weights
at the component root configurations.  This is the single identity the
pointwise premise reduces to. -/
def Definition514Equation561RealizedWeightFactorization
    (penrose : Definition57CarrierExactPenroseFamily d ell)
    (reconstruction :
      Definition514Equation561PermutationRobustExactFComponentReconstruction
        realization)
    (epsilon : ℝ) (fA : Boltzmann.PhasePoint d → ℝ)
    (cumulant : Definition514RelabelingCoherentCumulant d)
    (z : Definition514RootLabelConfiguration d Q)
    (roots : Definition514Equation561RealizedComponentRootConfigurations d
      realization) : Prop :=
  definition514MarkedEquation542UncheckedPenroseWeight penrose
      reconstruction.ambient epsilon fA
      (cumulant.value reconstruction.ambient.previousLabels) z =
    ∏ part, definition514MarkedEquation542UncheckedPenroseWeight penrose
      (definition514Equation561RealizedMarkedComponent realization part)
      epsilon fA
      (cumulant.value
        (definition514Equation561RealizedMarkedComponent realization
          part).previousLabels)
      (roots part)

/-- **The pointwise equation-(5.61) premise, from orbit constancy and one
factorization identity.** -/
theorem definition514Equation561AmbientAllocatedOrbitTermCompatibility_ofOrbitConstant
    (certificate :
      Definition514Equation561AmbientAllocatedPermutationCertificate
        reconstruction)
    (h515ambient : Definition514MarkedOrbitEquation515Data penrose
      reconstruction.ambient)
    (h515component : ∀ part : Definition514Equation561Component rhs.classChoice,
      Definition514MarkedOrbitEquation515Data penrose
        (definition514Equation561RealizedMarkedComponent realization part))
    (epsilon : ℝ) (fA : Boltzmann.PhasePoint d → ℝ)
    (cumulant : Definition514RelabelingCoherentCumulant d)
    (z : Definition514RootLabelConfiguration d Q)
    (roots : Definition514Equation561RealizedComponentRootConfigurations d
      realization)
    (factorization : Definition514Equation561RealizedWeightFactorization penrose
      reconstruction epsilon fA cumulant z roots) :
    Definition514Equation561AmbientAllocatedOrbitTermCompatibility certificate
      (definition514Equation561ReconstructedAmbientMarkedOrbitTerm penrose
        reconstruction epsilon fA cumulant z)
      (definition514Equation561ActualMarkedAllocationOrbitTerm penrose
        realization epsilon fA cumulant roots) := by
  intro ambientPermutation
  have hambient :
      definition514Equation561ReconstructedAmbientMarkedOrbitTerm penrose
          reconstruction epsilon fA cumulant z ambientPermutation =
        definition514MarkedEquation542UncheckedPenroseWeight penrose
          reconstruction.ambient epsilon fA
          (cumulant.value reconstruction.ambient.previousLabels) z :=
    definition514MarkedEquation542UncheckedOrbitTerm_eq h515ambient epsilon fA
      cumulant z ambientPermutation
  have hcomponent : ∀ part : Definition514Equation561Component rhs.classChoice,
      definition514Equation561ActualMarkedAllocationOrbitTerm penrose realization
          epsilon fA cumulant roots
          (certificate.permutationEquiv ambientPermutation).1 part
          ((certificate.permutationEquiv ambientPermutation).2 part) =
        definition514MarkedEquation542UncheckedPenroseWeight penrose
          (definition514Equation561RealizedMarkedComponent realization part)
          epsilon fA
          (cumulant.value
            (definition514Equation561RealizedMarkedComponent realization
              part).previousLabels)
          (roots part) := by
    intro part
    exact definition514MarkedEquation542UncheckedOrbitTerm_eq (h515component part)
      epsilon fA cumulant (roots part)
      ((certificate.permutationEquiv ambientPermutation).2 part)
  rw [hambient, Finset.prod_congr rfl fun part _ => hcomponent part]
  exact factorization

/-- **The constructed equation-(5.61) premise at the induced component root
configurations**, from orbit constancy and the equation-(5.60) factorization
read at those configurations. -/
theorem definition514Equation561ConstructedAmbientPenroseCompatibilityAtRoot_ofOrbitConstant
    (h515ambient : Definition514MarkedOrbitEquation515Data penrose
      reconstruction.ambient)
    (h515component : ∀ part : Definition514Equation561Component rhs.classChoice,
      Definition514MarkedOrbitEquation515Data penrose
        (definition514Equation561RealizedMarkedComponent realization part))
    (epsilon : ℝ) (fA : Boltzmann.PhasePoint d → ℝ)
    (cumulant : Definition514RelabelingCoherentCumulant d)
    (z : Definition514RootLabelConfiguration d Q)
    (factorization : Definition514Equation561RealizedWeightFactorization penrose
      reconstruction epsilon fA cumulant z
      (definition514Equation561RootRestriction realization z)) :
    Definition514Equation561ConstructedAmbientPenroseCompatibilityAtRoot penrose
      reconstruction epsilon fA cumulant z :=
  definition514Equation561AmbientAllocatedOrbitTermCompatibility_ofOrbitConstant
    (definition514Equation561ConstructedAmbientAllocatedPermutationCertificate
      reconstruction)
    h515ambient h515component epsilon fA cumulant z
    (definition514Equation561RootRestriction realization z) factorization

/-- **Equations (5.59)-(5.60) in the constructed endpoint, with no pointwise
Penrose premise.**  The ambient Remark-5.13 average at `z_Q` is the product of
the component averages at the restrictions of `z_Q`, given only the
equation-(5.15) instances the orbits consume and the equation-(5.60)
factorization at one point. -/
theorem definition514Equation561ConstructedAmbientMarkedOrbitAverage_eq_ofOrbitConstant
    (h515ambient : Definition514MarkedOrbitEquation515Data penrose
      reconstruction.ambient)
    (h515component : ∀ part : Definition514Equation561Component rhs.classChoice,
      Definition514MarkedOrbitEquation515Data penrose
        (definition514Equation561RealizedMarkedComponent realization part))
    (epsilon : ℝ) (fA : Boltzmann.PhasePoint d → ℝ)
    (cumulant : Definition514RelabelingCoherentCumulant d)
    (z : Definition514RootLabelConfiguration d Q)
    (factorization : Definition514Equation561RealizedWeightFactorization penrose
      reconstruction epsilon fA cumulant z
      (definition514Equation561RootRestriction realization z)) :
    definition514MarkedEquation542OrbitAverage penrose
        reconstruction.ambient epsilon fA cumulant z =
      ∏ part, definition514MarkedEquation542OrbitAverage penrose
        (definition514Equation561RealizedMarkedComponent realization part)
        epsilon fA cumulant
        (definition514Equation561RootRestriction realization z part) :=
  definition514Equation561ConstructedAmbientMarkedOrbitAverage_eq_rootRestriction
    penrose epsilon fA cumulant z
    (definition514Equation561ConstructedAmbientPenroseCompatibilityAtRoot_ofOrbitConstant
      h515ambient h515component epsilon fA cumulant z factorization)

/-- The factorization premise is also necessary: with the same (5.15)
instances, the product formula returns it.  The pointwise premise and the
single identity are therefore equivalent, and nothing is lost by carrying the
identity. -/
theorem definition514Equation561RealizedWeightFactorization_of_orbitAverage_eq
    (h515ambient : Definition514MarkedOrbitEquation515Data penrose
      reconstruction.ambient)
    (h515component : ∀ part : Definition514Equation561Component rhs.classChoice,
      Definition514MarkedOrbitEquation515Data penrose
        (definition514Equation561RealizedMarkedComponent realization part))
    (epsilon : ℝ) (fA : Boltzmann.PhasePoint d → ℝ)
    (cumulant : Definition514RelabelingCoherentCumulant d)
    (z : Definition514RootLabelConfiguration d Q)
    (roots : Definition514Equation561RealizedComponentRootConfigurations d
      realization)
    (product : definition514MarkedEquation542OrbitAverage penrose
        reconstruction.ambient epsilon fA cumulant z =
      ∏ part, definition514MarkedEquation542OrbitAverage penrose
        (definition514Equation561RealizedMarkedComponent realization part)
        epsilon fA cumulant (roots part)) :
    Definition514Equation561RealizedWeightFactorization penrose reconstruction
      epsilon fA cumulant z roots := by
  unfold Definition514Equation561RealizedWeightFactorization
  rw [← definition514MarkedEquation542OrbitAverage_eq_uncheckedWeight h515ambient
    epsilon fA cumulant z,
    Finset.prod_congr rfl fun part _ =>
      (definition514MarkedEquation542OrbitAverage_eq_uncheckedWeight
        (h515component part) epsilon fA cumulant (roots part)).symm]
  exact product

end

end Boltzmann.HardSphere
