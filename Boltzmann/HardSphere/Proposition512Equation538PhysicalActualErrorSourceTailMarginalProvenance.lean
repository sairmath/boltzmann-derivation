module

public import Boltzmann.HardSphere.Proposition512Equation538PhysicalActualErrorSourceTailMarginalBridge

/-!
# Canonical-anchor provenance for the actual source-to-tail marginal

Physical support of a Definition-5.11 exact-error class already supplies a
literal point of the normalized residual-placement fiber at every shifted
tail count.  The chosen normalized representative has no links, can be
placed in the shifted strict retained carrier, and projects back to the
original Definition-5.11 class.  The exact tail-fiber equivalence then gives
the required normalized placement and its canonical anchor.

This removes only the anchor field from
`Definition538PhysicalActualErrorSourceTailMarginalBridgeBoundary`.
Remark 5.13 says that the permutation-orbit summand is not generally
constant.  Equality of the two finite permutation-cardinalities therefore
supplies a useful carrier equivalence but not the physical alignment used by
the integral identity.  The residual boundary below honestly retains
faithfulness, the physically aligned permutation transport, and the
placementwise full-tail-to-iterated-tail measure identity indexed by that
same transport.

The final constructor is a sufficient canonical-anchor convenience.  It
does not assert a reanchoring equivalence with an arbitrary pre-existing
boundary, and it uses no coverage or full-flow premise.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open Boltzmann.Molecule
open MeasureTheory
open scoped BigOperators

set_option maxHeartbeats 1000000
set_option maxRecDepth 10000

noncomputable section

/-! ## Literal normalized placement and anchor -/

/-- The chosen normalized representative gives a literal point of the
normalized exact-error residual-placement fiber at every shifted tail
count. -/
noncomputable def definition538PhysicalActualErrorNormalizedPlacement
    {s : ℕ} {parameters : Definition48Parameters}
    {i : Fin parameters.L}
    (definition511Class : Definition511FError
      (parameters.definition57ParametersAt i) (i.1 + 1) s)
    (support : Definition511FErrorPhysicalSupport
      (parameters.definition57ParametersAt i) (i.1 + 1) s
      definition511Class)
    (k : ℕ) :
    Definition537PhysicalErrorTailPlacementFiber
      (definition537PhysicalActualErrorNormalizedAdmissibleTailSubset
        (definition537Definition511FErrorParticleCount definition511Class - s + k)
        definition511Class (by omega)) := by
  let representative :=
    definition511FErrorRemark513ChosenNormalizedRepresentative
      (parameters.definition57ParametersAt i) (i.1 + 1) s
      definition511Class
  let particleCount :=
    definition537Definition511FErrorParticleCount definition511Class
  let n := particleCount - s + k
  have root_le : s ≤ particleCount :=
    definition537_rootIndex_le_definition511FErrorParticleCount
      definition511Class
  have count_eq :
      particleCount = representative.1.data.incidence.lineCount := by
    dsimp only [particleCount]
    rw [← definition511FErrorClass_chosenNormalizedRepresentative
      (parameters.definition57ParametersAt i) (i.1 + 1) s
      definition511Class,
      definition537Definition511FErrorParticleCount_mk,
      representative.1.data.incidence.particleLineNumber_eq_lineCount]
  have normalized : Remark513NormalizedLabelSet representative.1 :=
    definition511FErrorChosenNormalizedRepresentative_normalized
      (parameters.definition57ParametersAt i) (i.1 + 1) s
      definition511Class
  have noLinks : representative.1.data.incidence.linkCount = 0 :=
    (definition511FErrorPhysicalSupport_iff_chosenNormalized_noLinks
      (parameters.definition57ParametersAt i) (i.1 + 1) s
      definition511Class).mp support
  let retainedRepresentative :
      Definition510Equation517PhysicalRetainedRepresentative
        (s + n) (i.1 + 1) s
        (parameters.definition57ParametersAt i) := by
    refine ⟨representative.1, ⟨Or.inr ⟨representative.2, noLinks⟩, ?_⟩⟩
    intro label label_mem
    rw [normalized] at label_mem
    have bounds := Finset.mem_Icc.mp label_mem
    apply Finset.mem_Icc.mpr
    constructor
    · exact bounds.1
    · rw [representative.1.data.incidence.particleLineNumber_eq_lineCount]
        at bounds
      rw [← count_eq] at bounds
      dsimp only [n]
      omega
  have retainedError : Definition57PhysicalExactIsFErrorRepresentative
      (parameters.definition57ParametersAt i) (i.1 + 1) s
      retainedRepresentative.1 :=
    ⟨representative.2, noLinks⟩
  let retainedClass : Definition510Equation517PhysicalErrorRetainedClass
      (s + n) (i.1 + 1) s
      (parameters.definition57ParametersAt i) :=
    ⟨definition510Equation517PhysicalRetainedClass retainedRepresentative,
      retainedError⟩
  have projects :
      definition510Equation517PhysicalErrorRetainedClassToDefinition511FError
        retainedClass = definition511Class := by
    change definition511FErrorClass
      (parameters.definition57ParametersAt i) (i.1 + 1) s representative =
        definition511Class
    exact definition511FErrorClass_chosenNormalizedRepresentative
      (parameters.definition57ParametersAt i) (i.1 + 1) s
      definition511Class
  let fiber : Definition510Equation517PhysicalErrorRetainedDefinition511Fiber
      (N := s + n) definition511Class := ⟨retainedClass, projects⟩
  let indexed := definition537PhysicalErrorDefinition511TailFiberEquiv
    n definition511Class fiber
  have subset_eq : indexed.1 =
      definition537PhysicalActualErrorNormalizedAdmissibleTailSubset
        n definition511Class (by dsimp only [n]; omega) := by
    apply Subtype.ext
    ext index
    change index ∈ definition537PhysicalNonrootTailSubset retainedClass.1 ↔
      index ∈ definition537NormalizedTailSubset n particleCount s (by
        dsimp only [n]
        omega)
    rw [definition537_mem_physicalNonrootTailSubset_iff,
      definition537_mem_normalizedTailSubset_iff]
    change s + 1 + index.1 ∈ representative.1.labels.labelSet ↔
      index.1 < particleCount - s
    rw [normalized]
    simp only [Finset.mem_Icc]
    rw [representative.1.data.incidence.particleLineNumber_eq_lineCount,
      ← count_eq]
    omega
  exact subset_eq ▸ indexed.2

/-- The canonical normalized placement anchor supplied mechanically by
physical support. -/
noncomputable def definition538PhysicalActualErrorNormalizedAnchor
    {s : ℕ} {parameters : Definition48Parameters}
    {i : Fin parameters.L}
    (definition511Class : Definition511FError
      (parameters.definition57ParametersAt i) (i.1 + 1) s)
    (support : Definition511FErrorPhysicalSupport
      (parameters.definition57ParametersAt i) (i.1 + 1) s
      definition511Class)
    (k : ℕ) :
    Definition537PhysicalErrorTailPlacementAnchor definition511Class
      (definition537PhysicalActualErrorNormalizedAdmissibleTailSubset
        (definition537Definition511FErrorParticleCount definition511Class - s + k)
        definition511Class (by omega)) :=
  Definition537PhysicalErrorTailPlacementAnchor.ofFiber
    (definition538PhysicalActualErrorNormalizedPlacement
      definition511Class support k)

/-! ## Permutation-cardinality comparison -/

/-- The canonical anchor and the chosen Remark-5.13 representative have the
same finite permutation cardinality.

This is only a carrier equivalence.  Because the Remark-5.13 orbit summand
can be nonconstant, this arbitrary cardinal equivalence supplies neither
physical covariance nor the alignment required by the integral identity. -/
noncomputable def
    definition538PhysicalActualErrorNormalizedPermutationCardinalEquiv
    {s : ℕ} {parameters : Definition48Parameters}
    {i : Fin parameters.L}
    (definition511Class : Definition511FError
      (parameters.definition57ParametersAt i) (i.1 + 1) s)
    (support : Definition511FErrorPhysicalSupport
      (parameters.definition57ParametersAt i) (i.1 + 1) s
      definition511Class)
    (k : ℕ) :
    NonrootLinePermutation
        (definition538PhysicalActualErrorNormalizedAnchor
          definition511Class support k).representative.1 ≃
      NonrootLinePermutation
        (definition511FErrorRemark513ChosenNormalizedRepresentative
          (parameters.definition57ParametersAt i) (i.1 + 1) s
          definition511Class).1 := by
  apply Fintype.equivOfCardEq
  calc
    Fintype.card (NonrootLinePermutation
        (definition538PhysicalActualErrorNormalizedAnchor
          definition511Class support k).representative.1) =
        (definition537Definition511FErrorParticleCount
          definition511Class - s).factorial :=
      (definition538PhysicalActualErrorNormalizedAnchor
        definition511Class support k).permutation_card_eq_definition511Factorial
    _ = Fintype.card (NonrootLinePermutation
        (definition511FErrorRemark513ChosenNormalizedRepresentative
          (parameters.definition57ParametersAt i) (i.1 + 1) s
          definition511Class).1) := by
      rw [NonrootLinePermutation.card]
      let representative :=
        definition511FErrorRemark513ChosenNormalizedRepresentative
          (parameters.definition57ParametersAt i) (i.1 + 1) s
          definition511Class
      have count_eq :
          definition537Definition511FErrorParticleCount definition511Class =
            representative.1.data.incidence.particleLineNumber := by
        rw [← definition511FErrorClass_chosenNormalizedRepresentative
          (parameters.definition57ParametersAt i) (i.1 + 1) s
          definition511Class,
          definition537Definition511FErrorParticleCount_mk]
      have nonroot_eq :=
        nonrootLineNumber_eq_particleLineNumber_sub_of_rootLabelSet_eq_Icc
          representative.1 s
          (definition57ExactFError_rootLabelSet_eq_Icc
            (parameters.definition57ParametersAt i) (i.1 + 1) s
            representative)
      change
        (definition537Definition511FErrorParticleCount definition511Class - s).factorial =
          representative.1.data.layers.nonrootLineNumber.factorial
      rw [nonroot_eq, ← count_eq]

/-! ## Honest residual and sufficient constructor -/

/-- The exact residual after mechanically fixing the normalized placement
anchor.

Faithfulness is the remaining quotient-rigidity input.  The final two fields
retain the physical permutation alignment and the exact
full-tail-to-iterated-tail measure identity coupled to that same alignment.
The cardinal equivalence above is deliberately not used here. -/
structure
    Definition538PhysicalActualErrorCanonicalSourceTailMarginalResidualBoundary
    {d s : ℕ} {parameters : Definition48Parameters}
    (data : Definition48GrandCanonicalDynamics d parameters)
    (i : Fin parameters.L)
    (family : Definition512CurrentLayerGrandCanonicalPartialRealization
      data i)
    (sources : Definition536Equation517PhysicalAmbientSourceFamily
      (s := s) data i family)
    (sectors : Definition538Equation517PhysicalActualErrorSectorFamily
      (s := s) data i family)
    (z : PaperConfiguration d s)
    (definition511Class : Definition511FError
      (parameters.definition57ParametersAt i) (i.1 + 1) s)
    (support : Definition511FErrorPhysicalSupport
      (parameters.definition57ParametersAt i) (i.1 + 1) s
      definition511Class)
    (k : ℕ) : Type where
  /-- Distinct permutations of the canonical normalized anchor remain
  distinct in the strict retained quotient. -/
  faithful :
    (definition538PhysicalActualErrorNormalizedAnchor
      definition511Class support k).Faithful
  /-- Physical alignment with the exact Remark-5.13 orbit carrier.  Mere
  equality of finite cardinalities does not determine this alignment. -/
  permutationTransport :
    NonrootLinePermutation
        (definition538PhysicalActualErrorNormalizedAnchor
          definition511Class support k).representative.1 ≃
      NonrootLinePermutation
        (definition511FErrorRemark513ChosenNormalizedRepresentative
          (parameters.definition57ParametersAt i) (i.1 + 1) s
          definition511Class).1
  /-- The placementwise coordinate, measure, and Fubini identity indexed by
  the same physical permutation transport. -/
  source_integral_eq_actualTailMarginal_integral :
    ∀ permutation : NonrootLinePermutation
        (definition538PhysicalActualErrorNormalizedAnchor
          definition511Class support k).representative.1,
    let orbitPermutation := permutationTransport permutation
    let representative :=
      definition538Equation517ActualErrorOrbitExactRepresentative
        ⟨definition511Class, orbitPermutation⟩
    let representativeSupport :=
      definition538PhysicalActualErrorOrbitRepresentativeSupport
        definition511Class support orbitPermutation
    (∫ tail,
      definition537PhysicalActualErrorEquation517SourceTailTerm
        data i family sources (paperConfigurationToConfiguration z)
        (definition537Definition511FErrorParticleCount definition511Class - s + k)
        ⟨definition511Class,
          definition537PhysicalActualErrorNormalizedAdmissibleTailSubset
            (definition537Definition511FErrorParticleCount
              definition511Class - s + k)
            definition511Class (by omega),
          (definition538PhysicalActualErrorNormalizedAnchor
            definition511Class support k).permutationToFiber permutation⟩
        tail ∂volume) =
      ∫ nonroot : MoleculeNonrootConfiguration d representative.1.data,
        definition538Equation517ActualErrorTailMarginal
          (sectors representative representativeSupport k)
          (assembleMoleculeConfiguration
            (remark513PhysicalNormalizedLineLabeling representative.1
              representativeSupport.1)
            (definition538PhysicalActualErrorOrbitRootConfiguration z
              definition511Class orbitPermutation,
              nonroot)) ∂volume

namespace
  Definition538PhysicalActualErrorCanonicalSourceTailMarginalResidualBoundary

variable {d s : ℕ} {parameters : Definition48Parameters}
  {data : Definition48GrandCanonicalDynamics d parameters}
  {i : Fin parameters.L}
  {family : Definition512CurrentLayerGrandCanonicalPartialRealization data i}
  {sources : Definition536Equation517PhysicalAmbientSourceFamily
    (s := s) data i family}
  {sectors : Definition538Equation517PhysicalActualErrorSectorFamily
    (s := s) data i family}
  {z : PaperConfiguration d s}
  {definition511Class : Definition511FError
    (parameters.definition57ParametersAt i) (i.1 + 1) s}
  {support : Definition511FErrorPhysicalSupport
    (parameters.definition57ParametersAt i) (i.1 + 1) s
    definition511Class}
  {k : ℕ}

/-- Fill the production four-field boundary with the mechanical canonical
anchor and the three honest residual fields.

This constructor is sufficient only: no equivalence with a boundary stored
at an arbitrary different anchor is asserted. -/
noncomputable def toBoundary
    (residual :
      Definition538PhysicalActualErrorCanonicalSourceTailMarginalResidualBoundary
        data i family sources sectors z definition511Class support k) :
    Definition538PhysicalActualErrorSourceTailMarginalBridgeBoundary
      data i family sources sectors z definition511Class support k where
  anchor := definition538PhysicalActualErrorNormalizedAnchor
    definition511Class support k
  faithful := residual.faithful
  permutationTransport := residual.permutationTransport
  source_integral_eq_actualTailMarginal_integral :=
    residual.source_integral_eq_actualTailMarginal_integral

end Definition538PhysicalActualErrorCanonicalSourceTailMarginalResidualBoundary

end

end Boltzmann.HardSphere
