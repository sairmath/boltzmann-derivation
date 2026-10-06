module

public import Boltzmann.HardSphere.Proposition512Equation539PhysicalActualErrorPaperRootSourceOrbitBridge
public import Boltzmann.HardSphere.Proposition512Equation538PhysicalActualErrorSourceTailMarginalBridge

/-!
# Provenance constructor for the paper-root actual source orbit

This module derives the residual boundary fields of the support-aware actual
source-to-orbit bridge from the earlier placementwise source-to-tail-marginal
boundary.

Physical support of a Definition-5.11 error class already gives a genuine
point of the broad retained-tail carrier: use the chosen normalized
representative, regard it as a strict physical retained error class in the
shifted ambient sector, and apply the exact tail-fiber equivalence.  This is
only a carrier statement.  It does not assert that the class lies in the
paper-root realized range.

For the local orbit, the earlier boundary may use an arbitrary faithful
anchor, whereas the new boundary is phrased using `ofFiber` at its stored
placement.  Reanchoring at the old anchor's base fiber preserves faithfulness
because both permutation carriers have the exact printed factorial
cardinality and both maps onto the same residual fiber.  The resulting
equivalence transports the old placementwise integral identity without
changing its `1 / k!` normalization.

The old source-to-tail-marginal boundary remains an explicit physical and
analytic input.  Nothing here constructs that boundary, assumes orbit
coverage, or identifies the actual term with a signed or upper error term.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open Boltzmann.Molecule
open MeasureTheory
open scoped BigOperators

set_option maxHeartbeats 1000000
set_option maxRecDepth 10000

noncomputable section

/-! ## Broad retained-tail carrier support -/

/-- A physically supported Definition-5.11 error class inhabits the broad
retained-tail carrier at every shifted count.

The witness is the literal chosen normalized representative in the strict
retained physical quotient.  This theorem does not place that witness in the
source-dependent paper-root realized range. -/
theorem
    definition539PhysicalPaperRootActualRetainedTailSupport_of_classSupport
    {s : ℕ} {parameters : Definition48Parameters}
    {i : Fin parameters.L}
    (definition511Class : Definition511FError
      (parameters.definition57ParametersAt i) (i.1 + 1) s)
    (classSupport : Definition511FErrorPhysicalSupport
      (parameters.definition57ParametersAt i) (i.1 + 1) s
      definition511Class)
    (k : ℕ) :
    Definition539PhysicalPaperRootActualRetainedTailSupport
      definition511Class k := by
  let representative :=
    definition511FErrorRemark513ChosenNormalizedRepresentative
      (parameters.definition57ParametersAt i) (i.1 + 1) s
        definition511Class
  have normalized : Remark513NormalizedLabelSet representative.1 :=
    definition511FErrorChosenNormalizedRepresentative_normalized
      (parameters.definition57ParametersAt i) (i.1 + 1) s
        definition511Class
  have noLinks : representative.1.data.incidence.linkCount = 0 :=
    (definition511FErrorPhysicalSupport_iff_chosenNormalized_noLinks
      (parameters.definition57ParametersAt i) (i.1 + 1) s
        definition511Class).mp classSupport
  let retainedRepresentative :=
    definition536Equation517PhysicalActualErrorRetainedRepresentative
      representative normalized noLinks k
  have count_eq :
      definition537Definition511FErrorParticleCount definition511Class =
        representative.1.data.incidence.lineCount := by
    rw [← definition511FErrorClass_chosenNormalizedRepresentative
      (parameters.definition57ParametersAt i) (i.1 + 1) s
        definition511Class,
      definition537Definition511FErrorParticleCount_mk,
      representative.1.data.incidence.particleLineNumber_eq_lineCount]
  have ambient_eq :
      s + (definition537Definition511FErrorParticleCount
          definition511Class - s + k) =
        representative.1.data.incidence.lineCount + k := by
    have root_le :=
      definition537_rootIndex_le_definition511FErrorParticleCount
        definition511Class
    rw [← count_eq]
    omega
  have retainedError : Definition57PhysicalExactIsFErrorRepresentative
      (parameters.definition57ParametersAt i) (i.1 + 1) s
        retainedRepresentative.1 := by
    exact ⟨representative.2, noLinks⟩
  let retainedClass : Definition510Equation517PhysicalErrorRetainedClass
      (representative.1.data.incidence.lineCount + k) (i.1 + 1) s
        (parameters.definition57ParametersAt i) :=
    ⟨definition510Equation517PhysicalRetainedClass retainedRepresentative,
      retainedError⟩
  have retainedClass_projects :
      definition510Equation517PhysicalErrorRetainedClassToDefinition511FError
          retainedClass = definition511Class := by
    change definition511FErrorClass
      (parameters.definition57ParametersAt i) (i.1 + 1) s
        representative = definition511Class
    exact definition511FErrorClass_chosenNormalizedRepresentative
      (parameters.definition57ParametersAt i) (i.1 + 1) s
        definition511Class
  let retainedClassAtAmbient :
      Definition510Equation517PhysicalErrorRetainedClass
        (s + (definition537Definition511FErrorParticleCount
          definition511Class - s + k)) (i.1 + 1) s
            (parameters.definition57ParametersAt i) :=
    ambient_eq.symm ▸ retainedClass
  have retainedClassAtAmbient_projects :
      definition510Equation517PhysicalErrorRetainedClassToDefinition511FError
          retainedClassAtAmbient = definition511Class := by
    have projection_cast : ∀ (N N' : ℕ) (h : N = N')
        (retained : Definition510Equation517PhysicalErrorRetainedClass
          N (i.1 + 1) s (parameters.definition57ParametersAt i)),
        definition510Equation517PhysicalErrorRetainedClassToDefinition511FError
            (h ▸ retained) =
          definition510Equation517PhysicalErrorRetainedClassToDefinition511FError
            retained := by
      intro N N' h retained
      cases h
      rfl
    exact (projection_cast _ _ ambient_eq.symm retainedClass).trans
      retainedClass_projects
  let fiber : Definition510Equation517PhysicalErrorRetainedDefinition511Fiber
      (N := s + (definition537Definition511FErrorParticleCount
        definition511Class - s + k)) definition511Class :=
    ⟨retainedClassAtAmbient, retainedClassAtAmbient_projects⟩
  exact ⟨definition537PhysicalErrorDefinition511TailFiberEquiv
    (definition537Definition511FErrorParticleCount definition511Class - s + k)
      definition511Class fiber⟩

/-- If the broad retained-tail carrier is empty, the complete finite actual
paper-root target aggregate is zero.

The conclusion follows because physical class support would construct a
retained-tail witness, so the zero-extended target takes its unsupported
branch.  This is an aggregate conclusion; it asserts neither permutationwise
paper-root coverage nor a separate termwise vanishing law. -/
theorem
    definition539PhysicalPaperRootActualTargetKTerm_eq_zero_of_not_retainedTailSupport
    {d s : ℕ} {parameters : Definition48Parameters}
    (data : Definition48GrandCanonicalDynamics d parameters)
    (i : Fin parameters.L)
    (family : Definition512CurrentLayerGrandCanonicalPartialRealization data i)
    (sources : Definition536Equation517PhysicalAmbientSourceFamily
      (s := s) data i family)
    (z : PaperConfiguration d s)
    (definition511Class : Definition511FError
      (parameters.definition57ParametersAt i) (i.1 + 1) s)
    (k : ℕ)
    (unsupported : ¬ Definition539PhysicalPaperRootActualRetainedTailSupport
      definition511Class k) :
    definition539PhysicalPaperRootActualTargetKTerm data i family sources z
      definition511Class k = 0 := by
  have noClassSupport : ¬ Definition511FErrorPhysicalSupport
      (parameters.definition57ParametersAt i) (i.1 + 1) s
        definition511Class := by
    intro classSupport
    exact unsupported
      (definition539PhysicalPaperRootActualRetainedTailSupport_of_classSupport
        definition511Class classSupport k)
  rw [definition539PhysicalPaperRootActualTargetKTerm,
    dif_neg noClassSupport]

/-! ## Canonical reanchoring -/

/-- Reanchoring a faithful presentation at its own base fiber remains
faithful.  The conclusion uses no rigidity beyond the original faithful
presentation. -/
private theorem actualOfBaseFiber_faithful
    {parameters : Definition57Parameters} {ell s n : ℕ}
    {definition511Class : Definition511FError parameters ell s}
    {subset : Definition537PhysicalErrorAdmissibleTailSubset n
      definition511Class}
    (anchor : Definition537PhysicalErrorTailPlacementAnchor
      definition511Class subset)
    (faithful : anchor.Faithful) :
    (Definition537PhysicalErrorTailPlacementAnchor.ofFiber
      anchor.baseFiber).Faithful := by
  let reanchored :=
    Definition537PhysicalErrorTailPlacementAnchor.ofFiber anchor.baseFiber
  have card_eq :
      Nat.card (NonrootLinePermutation reanchored.representative.1) =
        Nat.card (Definition537PhysicalErrorTailPlacementFiber subset) := by
    calc
      Nat.card (NonrootLinePermutation reanchored.representative.1) =
          Fintype.card
            (NonrootLinePermutation reanchored.representative.1) :=
        Nat.card_eq_fintype_card
      _ = (definition537Definition511FErrorParticleCount
              definition511Class - s).factorial :=
        reanchored.permutation_card_eq_definition511Factorial
      _ = Nat.card (Definition537PhysicalErrorTailPlacementFiber subset) :=
        (anchor.residual_card_eq_definition511Factorial faithful).symm
  exact ((Nat.bijective_iff_surjective_and_card
    reanchored.permutationToFiber).2
      ⟨reanchored.permutationToFiber_surjective, card_eq⟩).1

/-- The reanchored permutation carrier, compared through the common honest
residual fiber. -/
private noncomputable def actualReanchoredPermutationEquiv
    {parameters : Definition57Parameters} {ell s n : ℕ}
    {definition511Class : Definition511FError parameters ell s}
    {subset : Definition537PhysicalErrorAdmissibleTailSubset n
      definition511Class}
    (anchor : Definition537PhysicalErrorTailPlacementAnchor
      definition511Class subset)
    (faithful : anchor.Faithful) :
    NonrootLinePermutation
        (Definition537PhysicalErrorTailPlacementAnchor.ofFiber
          anchor.baseFiber).representative.1 ≃
      NonrootLinePermutation anchor.representative.1 :=
  ((Definition537PhysicalErrorTailPlacementAnchor.ofFiber anchor.baseFiber)
      |>.permutationEquiv
        (actualOfBaseFiber_faithful anchor faithful)).trans
    (anchor.permutationEquiv faithful).symm

/-- Reanchoring does not change the represented point of the honest residual
fiber. -/
@[simp]
private theorem actualReanchoredPermutationEquiv_fiber
    {parameters : Definition57Parameters} {ell s n : ℕ}
    {definition511Class : Definition511FError parameters ell s}
    {subset : Definition537PhysicalErrorAdmissibleTailSubset n
      definition511Class}
    (anchor : Definition537PhysicalErrorTailPlacementAnchor
      definition511Class subset)
    (faithful : anchor.Faithful)
    (permutation : NonrootLinePermutation
      (Definition537PhysicalErrorTailPlacementAnchor.ofFiber
        anchor.baseFiber).representative.1) :
    anchor.permutationToFiber
        (actualReanchoredPermutationEquiv anchor faithful permutation) =
      (Definition537PhysicalErrorTailPlacementAnchor.ofFiber
        anchor.baseFiber).permutationToFiber permutation := by
  unfold actualReanchoredPermutationEquiv
  simp only [Equiv.trans_apply]
  exact (anchor.permutationEquiv faithful).apply_symm_apply _

/-! ## Local and ambient constructors -/

/-- Adapt the existing placementwise source-to-tail-marginal boundary to the
four-field local paper-root orbit boundary.

The earlier boundary remains a premise.  Specialization to the concrete
paper-root sector family makes its actual factorial tail term definitionally
equal to the paper-root actual factorial tail term. -/
noncomputable def
    definition539PhysicalPaperRootActualLocalOrbitBoundary_of_sourceTailMarginalBridge
    {d s : ℕ} {parameters : Definition48Parameters}
    {data : Definition48GrandCanonicalDynamics d parameters}
    {i : Fin parameters.L}
    {family : Definition512CurrentLayerGrandCanonicalPartialRealization data i}
    {sources : Definition536Equation517PhysicalAmbientSourceFamily
      (s := s) data i family}
    {unsignedBlocks :
      Definition536Equation517PhysicalActualErrorUnsignedBlockFamily
        (s := s) data i}
    {realizations :
      Definition57ExactFErrorEquation532UpperRealizationFamily
        d (i.1 + 1) (parameters.definition57ParametersAt i) s
        parameters.epsilon parameters.positiveLayerWidth}
    (assembly :
      Definition538Equation517PhysicalActualErrorPaperRootPostL1TonelliAssemblyBoundary
        data i family sources unsignedBlocks realizations)
    (z : PaperConfiguration d s)
    (definition511Class : Definition511FError
      (parameters.definition57ParametersAt i) (i.1 + 1) s)
    (support : Definition511FErrorPhysicalSupport
      (parameters.definition57ParametersAt i) (i.1 + 1) s
        definition511Class)
    (k : ℕ)
    (bridge :
      Definition538PhysicalActualErrorSourceTailMarginalBridgeBoundary
        data i family sources
          (definition536Equation517PhysicalActualErrorPaperRootSectorFamily
            sources unsignedBlocks assembly.realizedSupport
              assembly.paperRootMajorants assembly.fullFlow)
          z definition511Class support k) :
    Definition539PhysicalPaperRootActualLocalOrbitBoundary data i family
      sources z definition511Class k := by
  let reanchored :=
    Definition537PhysicalErrorTailPlacementAnchor.ofFiber bridge.anchor.baseFiber
  let reanchorEquiv :=
    actualReanchoredPermutationEquiv bridge.anchor bridge.faithful
  let orbitEquiv := reanchorEquiv.trans bridge.permutationTransport
  refine {
    representative := ⟨_, bridge.anchor.baseFiber⟩
    faithful := actualOfBaseFiber_faithful bridge.anchor bridge.faithful
    permutationTransport := orbitEquiv
    weightedSourceIntegral_eq_paperRootActualNonrootIntegral := ?_ }
  intro sourcePermutation
  dsimp only
  let anchorPermutation := reanchorEquiv sourcePermutation
  let orbitPermutation := bridge.permutationTransport anchorPermutation
  let actualRepresentative :=
    definition538Equation517ActualErrorOrbitExactRepresentative
      ⟨definition511Class, orbitPermutation⟩
  let placementSupport :=
    definition538PhysicalActualErrorPlacement_implies_classSupport
      bridge.anchor.baseFiber
  let newActualSupport :=
    definition538PhysicalActualErrorOrbitRepresentativeSupport
      definition511Class placementSupport orbitPermutation
  have sourceFiber_eq :
      bridge.anchor.permutationToFiber anchorPermutation =
        reanchored.permutationToFiber sourcePermutation := by
    exact actualReanchoredPermutationEquiv_fiber bridge.anchor
      bridge.faithful sourcePermutation
  have sourceIntegral_eq :=
    bridge.source_integral_eq_actualTailMarginal_integral anchorPermutation
  have paperRoot_eq_sector :
      definition538Equation517PhysicalActualErrorPaperRootFactorialTailNonrootTerm
          sources actualRepresentative newActualSupport
            (definition538PhysicalActualErrorOrbitRootConfiguration z
              definition511Class orbitPermutation) k =
        definition538Equation517ActualErrorFactorialTailNonrootTerm
          (definition536Equation517PhysicalActualErrorPaperRootSectorFamily
            sources unsignedBlocks assembly.realizedSupport
              assembly.paperRootMajorants assembly.fullFlow)
          actualRepresentative newActualSupport
            (definition538PhysicalActualErrorOrbitRootConfiguration z
              definition511Class orbitPermutation) k := by
    rfl
  change
    definition48InverseFactorialReal k *
        ∫ tail,
          definition537PhysicalActualErrorEquation517SourceTailTerm
            data i family sources (paperConfigurationToConfiguration z)
            (definition537Definition511FErrorParticleCount
              definition511Class - s + k)
            ⟨definition511Class, _,
              reanchored.permutationToFiber sourcePermutation⟩ tail
            ∂volume =
      ∫ nonroot : MoleculeNonrootConfiguration d actualRepresentative.1.data,
        definition538Equation517PhysicalActualErrorPaperRootFactorialTailNonrootTerm
          sources actualRepresentative newActualSupport
            (definition538PhysicalActualErrorOrbitRootConfiguration z
              definition511Class orbitPermutation) k nonroot ∂volume
  rw [← sourceFiber_eq]
  rw [paperRoot_eq_sector]
  unfold definition538Equation517ActualErrorFactorialTailNonrootTerm
  unfold definition538Equation517ActualErrorFactorialTailTerm
  rw [integral_const_mul]
  rw [definition48InverseFactorialReal_eq]
  rw [← sourceIntegral_eq]

/-- Construct the current actual ambient bridge from a reduced premise set.

The off-retained-support aggregate field is derived internally.  The old
placementwise source-to-tail-marginal bridge and flattened actual-orbit
summability remain explicit inputs. -/
noncomputable def
    definition539PhysicalPaperRootActualAmbientBridgeBoundary_of_sourceTailMarginalBridges
    {d s : ℕ} {parameters : Definition48Parameters}
    {data : Definition48GrandCanonicalDynamics d parameters}
    {decomposition : Definition48GrandCanonicalDecompositionBoundary data}
    {analytic : Definition48CorrelationAnalyticBoundary data decomposition}
    {compatibility : Definition48GrandCanonicalPositiveSignedCompatibility data}
    {realBoundary : Definition48Equation535RealCorrelationBoundary data}
    {i : Fin parameters.L}
    {family : Definition512CurrentLayerGrandCanonicalPartialRealization data i}
    {sources : Definition536Equation517PhysicalAmbientSourceFamily
      (s := s) data i family}
    {unsignedBlocks :
      Definition536Equation517PhysicalActualErrorUnsignedBlockFamily
        (s := s) data i}
    {realizations :
      Definition57ExactFErrorEquation532UpperRealizationFamily
        d (i.1 + 1) (parameters.definition57ParametersAt i) s
        parameters.epsilon parameters.positiveLayerWidth}
    {assembly :
      Definition538Equation517PhysicalActualErrorPaperRootPostL1TonelliAssemblyBoundary
        data i family sources unsignedBlocks realizations}
    {z : PaperConfiguration d s}
    (classFirst : Definition538PhysicalPaperRootActualErrorClassFirstBoundary
      data i family sources (paperConfigurationToConfiguration z))
    (sourceTailMarginal : ∀
      (definition511Class : Definition511FError
        (parameters.definition57ParametersAt i) (i.1 + 1) s)
      (support : Definition511FErrorPhysicalSupport
        (parameters.definition57ParametersAt i) (i.1 + 1) s
          definition511Class)
      (k : ℕ),
      Definition538PhysicalActualErrorSourceTailMarginalBridgeBoundary
        data i family sources
          (definition536Equation517PhysicalActualErrorPaperRootSectorFamily
            sources unsignedBlocks assembly.realizedSupport
              assembly.paperRootMajorants assembly.fullFlow)
          z definition511Class support k)
    (flattenedTargetOrbit_summable : Summable
      (definition512Equation533PhysicalActualErrorPaperRootOrbit decomposition
        analytic compatibility realBoundary i family sources unsignedBlocks
          realizations assembly z)) :
    Definition539PhysicalPaperRootActualAmbientBridgeBoundary data
      decomposition analytic compatibility realBoundary i family sources
        unsignedBlocks realizations assembly z where
  classFirst := classFirst
  localOrbit := by
    intro definition511Class k retainedSupport
    let witness := Classical.choice retainedSupport
    let support :=
      definition538PhysicalActualErrorPlacement_implies_classSupport witness.2
    exact
      definition539PhysicalPaperRootActualLocalOrbitBoundary_of_sourceTailMarginalBridge
        assembly z definition511Class support k
          (sourceTailMarginal definition511Class support k)
  targetK_eq_zero_of_not_sourceSupport := by
    intro definition511Class k unsupported
    exact
      definition539PhysicalPaperRootActualTargetKTerm_eq_zero_of_not_retainedTailSupport
        data i family sources z definition511Class k unsupported
  flattenedTargetOrbit_summable := flattenedTargetOrbit_summable

end

end Boltzmann.HardSphere
