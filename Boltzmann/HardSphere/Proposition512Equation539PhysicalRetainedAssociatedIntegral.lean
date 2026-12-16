module

public import Boltzmann.HardSphere.Proposition512Equation537RetainedDefinition511Fibers
public import Boltzmann.HardSphere.Proposition512Equation538PhysicalRetainedNormalizedCoordinates
public import Boltzmann.HardSphere.Remark513Equation532Definition511

/-!
# Physical retained slices as equation-(5.32) associated integrals

For a strict regular or exact-error retained representative, the forgetful
map to Definition 5.11 leaves the underlying labeled molecule unchanged.  The
normalized-coordinate bridge can therefore pull the actual carrier-exact
Penrose integrand back to the literal retained physical-label carrier.

This file proves that its fixed-root non-root integral is exactly the signed
equation-(5.32) term, including the associated-integral epsilon prefactor.
The result is a coordinate identity only.  It does not identify an
equation-(5.17) discarded-complement fiber sum with this pullback, and it does
not choose a representative of a retained quotient class.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open Boltzmann.Molecule
open MeasureTheory

noncomputable section

/-! ## Regular retained representatives -/

/-- Pull the regular carrier-exact equation-(5.32) integrand back to the
literal physical retained configuration carrier. -/
noncomputable def definition539PhysicalRegularRetainedEquation532Pullback
    {d N ell s : ℕ} {parameters : Definition57Parameters}
    (retained : Definition510Equation517PhysicalRegularRetainedRepresentative
      N ell s parameters)
    (penrose : Definition57CarrierExactPenroseFamily d ell)
    (tau : PositiveLayerWidth) (density : Definition57RealDensityEvolution d)
    (labels : NormalizedLineLabeling retained.1.1.data.incidence) :
    Definition51ComplementConfiguration d
      (definition538PhysicalRetainedComplementParticleSubset
        (definition510Equation517PhysicalRetainedClass retained.1)) → ℝ :=
  let exactF := definition510Equation517PhysicalRegularRetainedToExactF
    retained
  let molecule := definition57ExactFToOneLayerMolecule parameters ell s exactF
  definition538PhysicalRetainedNormalizedPullback retained.1 labels
    (penrose molecule (definition57Equation532Input density molecule tau))

/-- The regular physical pullback on a fixed root slice is pointwise the
standard equation-(5.32) non-root integrand. -/
@[simp]
theorem
    definition539PhysicalRegularRetainedEquation532Pullback_nonrootSlice
    {d N ell s : ℕ} {parameters : Definition57Parameters}
    (retained : Definition510Equation517PhysicalRegularRetainedRepresentative
      N ell s parameters)
    (penrose : Definition57CarrierExactPenroseFamily d ell)
    (tau : PositiveLayerWidth) (density : Definition57RealDensityEvolution d)
    (labels : NormalizedLineLabeling retained.1.1.data.incidence)
    (root : MoleculeRootConfiguration d retained.1.1.data)
    (nonroot : MoleculeNonrootConfiguration d retained.1.1.data) :
    definition538PhysicalRetainedNonrootSlice retained.1
        (definition539PhysicalRegularRetainedEquation532Pullback retained
          penrose tau density labels) root nonroot =
      penrose
        (definition57ExactFToOneLayerMolecule parameters ell s
          (definition510Equation517PhysicalRegularRetainedToExactF retained))
        (definition57Equation532Input density
          (definition57ExactFToOneLayerMolecule parameters ell s
            (definition510Equation517PhysicalRegularRetainedToExactF retained))
          tau)
        (assembleMoleculeConfiguration labels (root, nonroot)) := by
  unfold definition539PhysicalRegularRetainedEquation532Pullback
  exact
    definition538PhysicalRetainedNormalizedPullback_nonrootSlice retained.1
      labels _ root nonroot

/-- The signed regular equation-(5.32) associated integral is the physical
retained non-root slice integral in the exact normalized chart. -/
theorem definition539_regularEquation532SignedTerm_eq_physicalRetainedIntegral
    {d N ell s : ℕ} {parameters : Definition57Parameters}
    (retained : Definition510Equation517PhysicalRegularRetainedRepresentative
      N ell s parameters)
    (penrose : Definition57CarrierExactPenroseFamily d ell)
    (epsilon : ℝ) (tau : PositiveLayerWidth)
    (density : Definition57RealDensityEvolution d)
    (labels : NormalizedLineLabeling retained.1.1.data.incidence)
    (integrable : Definition57Equation532SignedIntegrable penrose
      (definition57ExactFToOneLayerMolecule parameters ell s
        (definition510Equation517PhysicalRegularRetainedToExactF retained))
      tau density labels)
    (root : MoleculeRootConfiguration d retained.1.1.data) :
    definition57Equation532SignedTerm penrose
        (definition57ExactFToOneLayerMolecule parameters ell s
          (definition510Equation517PhysicalRegularRetainedToExactF retained))
        epsilon tau density labels integrable root =
      associatedIntegralEpsilonFactor d retained.1.1.data epsilon *
        ∫ nonroot : MoleculeNonrootConfiguration d retained.1.1.data,
          definition538PhysicalRetainedNonrootSlice retained.1
            (definition539PhysicalRegularRetainedEquation532Pullback retained
              penrose tau density labels) root nonroot ∂volume := by
  rw [definition57Equation532SignedTerm_eq]
  congr 1
  symm
  exact
    definition538_integral_physicalRetainedNormalizedPullback_nonrootSlice
      retained.1 labels _ root

/-! ## Exact-error retained representatives -/

/-- Pull the exact-error carrier-exact equation-(5.32) integrand back to the
literal physical retained configuration carrier. -/
noncomputable def definition539PhysicalErrorRetainedEquation532Pullback
    {d N ell s : ℕ} {parameters : Definition57Parameters}
    (retained : Definition510Equation517PhysicalErrorRetainedRepresentative
      N ell s parameters)
    (penrose : Definition57CarrierExactPenroseFamily d ell)
    (tau : PositiveLayerWidth) (density : Definition57RealDensityEvolution d)
    (labels : NormalizedLineLabeling retained.1.1.data.incidence) :
    Definition51ComplementConfiguration d
      (definition538PhysicalRetainedComplementParticleSubset
        (definition510Equation517PhysicalRetainedClass retained.1)) → ℝ :=
  let exactF := definition510Equation517PhysicalErrorRetainedToExactFError
    retained
  let molecule := definition57ExactFErrorToOneLayerMolecule
    parameters ell s exactF
  definition538PhysicalRetainedNormalizedPullback retained.1 labels
    (penrose molecule (definition57Equation532Input density molecule tau))

/-- The exact-error physical pullback on a fixed root slice is pointwise the
standard signed equation-(5.32) non-root integrand. -/
@[simp]
theorem definition539PhysicalErrorRetainedEquation532Pullback_nonrootSlice
    {d N ell s : ℕ} {parameters : Definition57Parameters}
    (retained : Definition510Equation517PhysicalErrorRetainedRepresentative
      N ell s parameters)
    (penrose : Definition57CarrierExactPenroseFamily d ell)
    (tau : PositiveLayerWidth) (density : Definition57RealDensityEvolution d)
    (labels : NormalizedLineLabeling retained.1.1.data.incidence)
    (root : MoleculeRootConfiguration d retained.1.1.data)
    (nonroot : MoleculeNonrootConfiguration d retained.1.1.data) :
    definition538PhysicalRetainedNonrootSlice retained.1
        (definition539PhysicalErrorRetainedEquation532Pullback retained penrose
          tau density labels) root nonroot =
      penrose
        (definition57ExactFErrorToOneLayerMolecule parameters ell s
          (definition510Equation517PhysicalErrorRetainedToExactFError retained))
        (definition57Equation532Input density
          (definition57ExactFErrorToOneLayerMolecule parameters ell s
            (definition510Equation517PhysicalErrorRetainedToExactFError
              retained)) tau)
        (assembleMoleculeConfiguration labels (root, nonroot)) := by
  unfold definition539PhysicalErrorRetainedEquation532Pullback
  exact
    definition538PhysicalRetainedNormalizedPullback_nonrootSlice retained.1
      labels _ root nonroot

/-- The signed exact-error equation-(5.32) associated integral is the
physical retained non-root slice integral in the exact normalized chart. -/
theorem definition539_errorEquation532SignedTerm_eq_physicalRetainedIntegral
    {d N ell s : ℕ} {parameters : Definition57Parameters}
    (retained : Definition510Equation517PhysicalErrorRetainedRepresentative
      N ell s parameters)
    (penrose : Definition57CarrierExactPenroseFamily d ell)
    (epsilon : ℝ) (tau : PositiveLayerWidth)
    (density : Definition57RealDensityEvolution d)
    (labels : NormalizedLineLabeling retained.1.1.data.incidence)
    (integrable : Definition57Equation532SignedIntegrable penrose
      (definition57ExactFErrorToOneLayerMolecule parameters ell s
        (definition510Equation517PhysicalErrorRetainedToExactFError retained))
      tau density labels)
    (root : MoleculeRootConfiguration d retained.1.1.data) :
    definition57Equation532SignedTerm penrose
        (definition57ExactFErrorToOneLayerMolecule parameters ell s
          (definition510Equation517PhysicalErrorRetainedToExactFError retained))
        epsilon tau density labels integrable root =
      associatedIntegralEpsilonFactor d retained.1.1.data epsilon *
        ∫ nonroot : MoleculeNonrootConfiguration d retained.1.1.data,
          definition538PhysicalRetainedNonrootSlice retained.1
            (definition539PhysicalErrorRetainedEquation532Pullback retained
              penrose tau density labels) root nonroot ∂volume := by
  rw [definition57Equation532SignedTerm_eq]
  congr 1
  symm
  exact
    definition538_integral_physicalRetainedNormalizedPullback_nonrootSlice
      retained.1 labels _ root

end

end Boltzmann.HardSphere
