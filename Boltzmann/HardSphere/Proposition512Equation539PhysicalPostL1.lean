module

public import Boltzmann.HardSphere.Proposition512Equation539PenrosePostL1
public import Boltzmann.HardSphere.Proposition512Equation539PhysicalRetainedAssociatedIntegral

/-!
# Equation-(5.39) post-L1 identity on physical retained coordinates

This file combines the exact Penrose/post-L1 algebra with the physical-label
retained-coordinate chart.  For both strict regular and exact-error retained
representatives, the root-rescaled non-root integral of the physical pullback
of the Penrose post-L1 density is exactly the signed equation-(5.32)
associated integral at the preceding layer.

The result identifies the target reached after a successful equation-(5.38)
collapse.  It does not assert that the original discarded-complement fiber
series, its outer tail sum, or the actual error orbit has already been
identified with this post-L1 pullback.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open Boltzmann.Molecule
open MeasureTheory

noncomputable section

/-! ## Regular retained branch -/

/-- Pull the regular retained Penrose operator applied to the genuine post-L1
tail density back to literal physical retained coordinates. -/
noncomputable def definition539PhysicalRegularRetainedPostL1Pullback
    {d N s : ℕ} {parameters : Definition48Parameters}
    (data : Definition48GrandCanonicalDynamics d parameters)
    (realBoundary : Definition48Equation535RealCorrelationBoundary data)
    (i : Fin parameters.L)
    (penrose : Definition57CarrierExactPenroseFamily d (i.1 + 1))
    (retained : Definition510Equation517PhysicalRegularRetainedRepresentative
      N (i.1 + 1) s (parameters.definition57ParametersAt i))
    (labels : NormalizedLineLabeling retained.1.1.data.incidence) :
    Definition51ComplementConfiguration d
      (definition538PhysicalRetainedComplementParticleSubset
        (definition510Equation517PhysicalRetainedClass retained.1)) → ℝ :=
  let exactF := definition510Equation517PhysicalRegularRetainedToExactF
    retained
  let molecule := definition57ExactFToOneLayerMolecule
    (parameters.definition57ParametersAt i) (i.1 + 1) s exactF
  definition538PhysicalRetainedNormalizedPullback retained.1 labels
    (penrose molecule
      (definition539PostL1MoleculeDensity data realBoundary i molecule))

/-- Pointwise physical-coordinate form of the regular post-L1 Penrose
identity. -/
theorem
    definition539_rootRescaling_mul_physicalRegularPostL1Pullback_eq_associatedPullback
    {d N s : ℕ} {parameters : Definition48Parameters}
    (data : Definition48GrandCanonicalDynamics d parameters)
    (boundary : Definition48GrandCanonicalDecompositionBoundary data)
    (analytic : Definition48CorrelationAnalyticBoundary data boundary)
    (compatibility : Definition48GrandCanonicalPositiveSignedCompatibility data)
    (realBoundary : Definition48Equation535RealCorrelationBoundary data)
    (i : Fin parameters.L)
    (penrose : Definition57CarrierExactPenroseFamily d (i.1 + 1))
    (retained : Definition510Equation517PhysicalRegularRetainedRepresentative
      N (i.1 + 1) s (parameters.definition57ParametersAt i))
    (labels : NormalizedLineLabeling retained.1.1.data.incidence)
    (configuration : Definition51ComplementConfiguration d
      (definition538PhysicalRetainedComplementParticleSubset
        (definition510Equation517PhysicalRetainedClass retained.1))) :
    parameters.epsilon ^ (s * (d - 1)) *
        definition539PhysicalRegularRetainedPostL1Pullback data realBoundary i
          penrose retained labels configuration =
      associatedIntegralEpsilonFactor d retained.1.1.data parameters.epsilon *
        definition539PhysicalRegularRetainedEquation532Pullback retained
          penrose parameters.positiveLayerWidth
          (definition533PreviousTruncatedDensity data boundary analytic i)
          labels configuration := by
  unfold definition539PhysicalRegularRetainedPostL1Pullback
  unfold definition539PhysicalRegularRetainedEquation532Pullback
  exact
    definition539_rootRescaling_mul_penrosePostL1_eq_associatedFactor_mul_penrosePreviousInput
      data boundary analytic compatibility realBoundary i penrose
        (definition57ExactFToOneLayerMolecule
          (parameters.definition57ParametersAt i) (i.1 + 1) s
          (definition510Equation517PhysicalRegularRetainedToExactF retained))
        s
        (definition57ExactFToOneLayerMolecule_rootLabelSet_eq_Icc
          (parameters.definition57ParametersAt i) (i.1 + 1) s
          (definition510Equation517PhysicalRegularRetainedToExactF retained))
        (definition538PhysicalRetainedNormalizedConfiguration retained.1 labels
          configuration)

/-- Integrated regular physical-coordinate form of equation (5.39). -/
theorem
    definition539_rootRescaling_mul_physicalRegularPostL1Integral_eq_equation532SignedTerm
    {d N s : ℕ} {parameters : Definition48Parameters}
    (data : Definition48GrandCanonicalDynamics d parameters)
    (boundary : Definition48GrandCanonicalDecompositionBoundary data)
    (analytic : Definition48CorrelationAnalyticBoundary data boundary)
    (compatibility : Definition48GrandCanonicalPositiveSignedCompatibility data)
    (realBoundary : Definition48Equation535RealCorrelationBoundary data)
    (i : Fin parameters.L)
    (penrose : Definition57CarrierExactPenroseFamily d (i.1 + 1))
    (retained : Definition510Equation517PhysicalRegularRetainedRepresentative
      N (i.1 + 1) s (parameters.definition57ParametersAt i))
    (labels : NormalizedLineLabeling retained.1.1.data.incidence)
    (integrable : Definition57Equation532SignedIntegrable penrose
      (definition57ExactFToOneLayerMolecule
        (parameters.definition57ParametersAt i) (i.1 + 1) s
        (definition510Equation517PhysicalRegularRetainedToExactF retained))
      parameters.positiveLayerWidth
      (definition533PreviousTruncatedDensity data boundary analytic i) labels)
    (root : MoleculeRootConfiguration d retained.1.1.data) :
    parameters.epsilon ^ (s * (d - 1)) *
        ∫ nonroot : MoleculeNonrootConfiguration d retained.1.1.data,
          definition538PhysicalRetainedNonrootSlice retained.1
            (definition539PhysicalRegularRetainedPostL1Pullback data
              realBoundary i penrose retained labels) root nonroot ∂volume =
      definition57Equation532SignedTerm penrose
        (definition57ExactFToOneLayerMolecule
          (parameters.definition57ParametersAt i) (i.1 + 1) s
          (definition510Equation517PhysicalRegularRetainedToExactF retained))
        parameters.epsilon parameters.positiveLayerWidth
        (definition533PreviousTruncatedDensity data boundary analytic i)
        labels integrable root := by
  unfold definition539PhysicalRegularRetainedPostL1Pullback
  rw [definition538_integral_physicalRetainedNormalizedPullback_nonrootSlice]
  exact
    definition539_rootRescaling_mul_integral_penrosePostL1_eq_equation532SignedTerm
      data boundary analytic compatibility realBoundary i penrose
        (definition57ExactFToOneLayerMolecule
          (parameters.definition57ParametersAt i) (i.1 + 1) s
          (definition510Equation517PhysicalRegularRetainedToExactF retained))
        s
        (definition57ExactFToOneLayerMolecule_rootLabelSet_eq_Icc
          (parameters.definition57ParametersAt i) (i.1 + 1) s
          (definition510Equation517PhysicalRegularRetainedToExactF retained))
        labels integrable root

/-! ## Exact-error retained branch -/

/-- Pull the exact-error retained Penrose operator applied to the genuine
post-L1 tail density back to literal physical retained coordinates. -/
noncomputable def definition539PhysicalErrorRetainedPostL1Pullback
    {d N s : ℕ} {parameters : Definition48Parameters}
    (data : Definition48GrandCanonicalDynamics d parameters)
    (realBoundary : Definition48Equation535RealCorrelationBoundary data)
    (i : Fin parameters.L)
    (penrose : Definition57CarrierExactPenroseFamily d (i.1 + 1))
    (retained : Definition510Equation517PhysicalErrorRetainedRepresentative
      N (i.1 + 1) s (parameters.definition57ParametersAt i))
    (labels : NormalizedLineLabeling retained.1.1.data.incidence) :
    Definition51ComplementConfiguration d
      (definition538PhysicalRetainedComplementParticleSubset
        (definition510Equation517PhysicalRetainedClass retained.1)) → ℝ :=
  let exactF := definition510Equation517PhysicalErrorRetainedToExactFError
    retained
  let molecule := definition57ExactFErrorToOneLayerMolecule
    (parameters.definition57ParametersAt i) (i.1 + 1) s exactF
  definition538PhysicalRetainedNormalizedPullback retained.1 labels
    (penrose molecule
      (definition539PostL1MoleculeDensity data realBoundary i molecule))

/-- Pointwise physical-coordinate form of the exact-error post-L1 Penrose
identity. -/
theorem
    definition539_rootRescaling_mul_physicalErrorPostL1Pullback_eq_associatedPullback
    {d N s : ℕ} {parameters : Definition48Parameters}
    (data : Definition48GrandCanonicalDynamics d parameters)
    (boundary : Definition48GrandCanonicalDecompositionBoundary data)
    (analytic : Definition48CorrelationAnalyticBoundary data boundary)
    (compatibility : Definition48GrandCanonicalPositiveSignedCompatibility data)
    (realBoundary : Definition48Equation535RealCorrelationBoundary data)
    (i : Fin parameters.L)
    (penrose : Definition57CarrierExactPenroseFamily d (i.1 + 1))
    (retained : Definition510Equation517PhysicalErrorRetainedRepresentative
      N (i.1 + 1) s (parameters.definition57ParametersAt i))
    (labels : NormalizedLineLabeling retained.1.1.data.incidence)
    (configuration : Definition51ComplementConfiguration d
      (definition538PhysicalRetainedComplementParticleSubset
        (definition510Equation517PhysicalRetainedClass retained.1))) :
    parameters.epsilon ^ (s * (d - 1)) *
        definition539PhysicalErrorRetainedPostL1Pullback data realBoundary i
          penrose retained labels configuration =
      associatedIntegralEpsilonFactor d retained.1.1.data parameters.epsilon *
        definition539PhysicalErrorRetainedEquation532Pullback retained penrose
          parameters.positiveLayerWidth
          (definition533PreviousTruncatedDensity data boundary analytic i)
          labels configuration := by
  unfold definition539PhysicalErrorRetainedPostL1Pullback
  unfold definition539PhysicalErrorRetainedEquation532Pullback
  exact
    definition539_rootRescaling_mul_penrosePostL1_eq_associatedFactor_mul_penrosePreviousInput
      data boundary analytic compatibility realBoundary i penrose
        (definition57ExactFErrorToOneLayerMolecule
          (parameters.definition57ParametersAt i) (i.1 + 1) s
          (definition510Equation517PhysicalErrorRetainedToExactFError retained))
        s
        (definition57ExactFErrorToOneLayerMolecule_rootLabelSet_eq_Icc
          (parameters.definition57ParametersAt i) (i.1 + 1) s
          (definition510Equation517PhysicalErrorRetainedToExactFError retained))
        (definition538PhysicalRetainedNormalizedConfiguration retained.1 labels
          configuration)

/-- Integrated exact-error physical-coordinate form of equation (5.39). -/
theorem
    definition539_rootRescaling_mul_physicalErrorPostL1Integral_eq_equation532SignedTerm
    {d N s : ℕ} {parameters : Definition48Parameters}
    (data : Definition48GrandCanonicalDynamics d parameters)
    (boundary : Definition48GrandCanonicalDecompositionBoundary data)
    (analytic : Definition48CorrelationAnalyticBoundary data boundary)
    (compatibility : Definition48GrandCanonicalPositiveSignedCompatibility data)
    (realBoundary : Definition48Equation535RealCorrelationBoundary data)
    (i : Fin parameters.L)
    (penrose : Definition57CarrierExactPenroseFamily d (i.1 + 1))
    (retained : Definition510Equation517PhysicalErrorRetainedRepresentative
      N (i.1 + 1) s (parameters.definition57ParametersAt i))
    (labels : NormalizedLineLabeling retained.1.1.data.incidence)
    (integrable : Definition57Equation532SignedIntegrable penrose
      (definition57ExactFErrorToOneLayerMolecule
        (parameters.definition57ParametersAt i) (i.1 + 1) s
        (definition510Equation517PhysicalErrorRetainedToExactFError retained))
      parameters.positiveLayerWidth
      (definition533PreviousTruncatedDensity data boundary analytic i) labels)
    (root : MoleculeRootConfiguration d retained.1.1.data) :
    parameters.epsilon ^ (s * (d - 1)) *
        ∫ nonroot : MoleculeNonrootConfiguration d retained.1.1.data,
          definition538PhysicalRetainedNonrootSlice retained.1
            (definition539PhysicalErrorRetainedPostL1Pullback data realBoundary
              i penrose retained labels) root nonroot ∂volume =
      definition57Equation532SignedTerm penrose
        (definition57ExactFErrorToOneLayerMolecule
          (parameters.definition57ParametersAt i) (i.1 + 1) s
          (definition510Equation517PhysicalErrorRetainedToExactFError retained))
        parameters.epsilon parameters.positiveLayerWidth
        (definition533PreviousTruncatedDensity data boundary analytic i)
        labels integrable root := by
  unfold definition539PhysicalErrorRetainedPostL1Pullback
  rw [definition538_integral_physicalRetainedNormalizedPullback_nonrootSlice]
  exact
    definition539_rootRescaling_mul_integral_penrosePostL1_eq_equation532SignedTerm
      data boundary analytic compatibility realBoundary i penrose
        (definition57ExactFErrorToOneLayerMolecule
          (parameters.definition57ParametersAt i) (i.1 + 1) s
          (definition510Equation517PhysicalErrorRetainedToExactFError retained))
        s
        (definition57ExactFErrorToOneLayerMolecule_rootLabelSet_eq_Icc
          (parameters.definition57ParametersAt i) (i.1 + 1) s
          (definition510Equation517PhysicalErrorRetainedToExactFError retained))
        labels integrable root

end

end Boltzmann.HardSphere
