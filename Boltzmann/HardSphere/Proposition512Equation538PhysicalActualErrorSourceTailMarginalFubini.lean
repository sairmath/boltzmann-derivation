module

public import Boltzmann.HardSphere.Proposition512Equation538PhysicalFixedRootNonrootFubini
public import Boltzmann.HardSphere.Proposition512Equation538PhysicalActualErrorPermutationTransportProvenance
public import Boltzmann.HardSphere.Proposition512Equation537Definition511TailResidualFaithfulnessProved

/-!
# Source-coherent physical actual-error Fubini for equation (5.38)

For one supported Definition-5.11 actual-error class and one normalized
placement, this module identifies the literal equation-(5.17) source-tail
integrand with the actual tail marginal of the sector constructed from the
same ambient physical source.  The proof uses the physically aligned
Remark-5.13 permutation transport, equality in the strict retained quotient,
the exact dependent ambient cast, the fixed-root physical coordinate square,
and product-measure Fubini.

The placementwise integral theorem assumes only integrability of the genuine
source-tail term.  The existing equation-(5.37)--(5.38) integrated
reindexing boundary already provides that hypothesis, yielding both the
aligned residual and the original source-tail marginal bridge without a new
analytic premise.  No arbitrary permutation-cardinality equivalence,
placement constancy, coverage, or full-flow hypothesis is introduced here.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open Boltzmann.Molecule
open MeasureTheory

set_option maxHeartbeats 1000000
set_option maxRecDepth 10000

noncomputable section

private theorem definition538PhysicalActualErrorSourceTailFubini_actualErrorOrbit_particleCount_eq_lineCount
    {s : ℕ} {parameters : Definition48Parameters}
    {i : Fin parameters.L}
    (definition511Class : Definition511FError
      (parameters.definition57ParametersAt i) (i.1 + 1) s)
    (orbitPermutation : NonrootLinePermutation
      (definition511FErrorRemark513ChosenNormalizedRepresentative
        (parameters.definition57ParametersAt i) (i.1 + 1) s
        definition511Class).1) :
    definition537Definition511FErrorParticleCount definition511Class =
      (definition538Equation517ActualErrorOrbitExactRepresentative
        ⟨definition511Class, orbitPermutation⟩).1.data.incidence.lineCount := by
  let representative :=
    definition538Equation517ActualErrorOrbitExactRepresentative
      ⟨definition511Class, orbitPermutation⟩
  calc
    definition537Definition511FErrorParticleCount definition511Class =
        definition537Definition511FErrorParticleCount
          (definition511FErrorClass
            (parameters.definition57ParametersAt i) (i.1 + 1) s
            representative) := congrArg
              definition537Definition511FErrorParticleCount
              (definition511FErrorClass_actualErrorOrbitExactRepresentative
                ⟨definition511Class, orbitPermutation⟩).symm
    _ = representative.1.data.incidence.lineCount := by
      rw [definition537Definition511FErrorParticleCount_mk,
        representative.1.data.incidence.particleLineNumber_eq_lineCount]

private theorem definition538PhysicalActualErrorSourceTailFubini_actualErrorOrbit_sourceAmbient_eq
    {s : ℕ} {parameters : Definition48Parameters}
    {i : Fin parameters.L}
    (definition511Class : Definition511FError
      (parameters.definition57ParametersAt i) (i.1 + 1) s)
    (orbitPermutation : NonrootLinePermutation
      (definition511FErrorRemark513ChosenNormalizedRepresentative
        (parameters.definition57ParametersAt i) (i.1 + 1) s
        definition511Class).1)
    (k : ℕ) :
    s + (definition537Definition511FErrorParticleCount definition511Class - s + k) =
      (definition538Equation517ActualErrorOrbitExactRepresentative
        ⟨definition511Class, orbitPermutation⟩).1.data.incidence.lineCount + k := by
  have root_le :=
    definition537_rootIndex_le_definition511FErrorParticleCount
      definition511Class
  rw [← definition538PhysicalActualErrorSourceTailFubini_actualErrorOrbit_particleCount_eq_lineCount
    definition511Class orbitPermutation]
  omega

private theorem definition538PhysicalActualErrorSourceTailFubini_actualErrorOrbit_noLinks
    {s : ℕ} {parameters : Definition48Parameters}
    {i : Fin parameters.L}
    (definition511Class : Definition511FError
      (parameters.definition57ParametersAt i) (i.1 + 1) s)
    (support : Definition511FErrorPhysicalSupport
      (parameters.definition57ParametersAt i) (i.1 + 1) s
      definition511Class)
    (orbitPermutation : NonrootLinePermutation
      (definition511FErrorRemark513ChosenNormalizedRepresentative
        (parameters.definition57ParametersAt i) (i.1 + 1) s
        definition511Class).1) :
    (definition538Equation517ActualErrorOrbitExactRepresentative
      ⟨definition511Class, orbitPermutation⟩).1.data.incidence.linkCount = 0 := by
  have orbitSupport :=
    definition538PhysicalActualErrorOrbitRepresentativeSupport
      definition511Class support orbitPermutation
  change
    Remark513NormalizedLabelSet
        (definition538Equation517ActualErrorOrbitExactRepresentative
          ⟨definition511Class, orbitPermutation⟩).1 ∧
      (definition538Equation517ActualErrorOrbitExactRepresentative
        ⟨definition511Class, orbitPermutation⟩).1.data.incidence.linkCount = 0
      at orbitSupport
  exact orbitSupport.2

/-- The transported orbit representative, placed directly in the source
ambient carrier.  This avoids introducing a cardinal equivalence and keeps
the dependent ambient cast explicit in the type. -/
private def definition538PhysicalActualErrorSourceTailFubini_actualErrorOrbitRetainedRepresentativeAtSourceAmbient
    {s : ℕ} {parameters : Definition48Parameters}
    {i : Fin parameters.L}
    (definition511Class : Definition511FError
      (parameters.definition57ParametersAt i) (i.1 + 1) s)
    (support : Definition511FErrorPhysicalSupport
      (parameters.definition57ParametersAt i) (i.1 + 1) s
      definition511Class)
    (orbitPermutation : NonrootLinePermutation
      (definition511FErrorRemark513ChosenNormalizedRepresentative
        (parameters.definition57ParametersAt i) (i.1 + 1) s
        definition511Class).1)
    (k : ℕ) :
    Definition510Equation517PhysicalRetainedRepresentative
      (s + (definition537Definition511FErrorParticleCount
        definition511Class - s + k)) (i.1 + 1) s
        (parameters.definition57ParametersAt i) := by
  let representative :=
    definition538Equation517ActualErrorOrbitExactRepresentative
      ⟨definition511Class, orbitPermutation⟩
  let representativeSupport :=
    definition538PhysicalActualErrorOrbitRepresentativeSupport
      definition511Class support orbitPermutation
  refine ⟨representative.1,
    ⟨Or.inr ⟨representative.2, representativeSupport.2⟩, ?_⟩⟩
  intro label label_mem
  rw [representativeSupport.1] at label_mem
  have bounds := Finset.mem_Icc.mp label_mem
  apply Finset.mem_Icc.mpr
  constructor
  · exact bounds.1
  · rw [representative.1.data.incidence.particleLineNumber_eq_lineCount]
      at bounds
    rw [← definition538PhysicalActualErrorSourceTailFubini_actualErrorOrbit_particleCount_eq_lineCount
      definition511Class orbitPermutation] at bounds
    have root_le :=
      definition537_rootIndex_le_definition511FErrorParticleCount
        definition511Class
    omega

@[simp]
theorem definition538PhysicalActualErrorSourceTailFubini_actualErrorOrbitRetainedRepresentativeAtSourceAmbient_val
    {s : ℕ} {parameters : Definition48Parameters}
    {i : Fin parameters.L}
    (definition511Class : Definition511FError
      (parameters.definition57ParametersAt i) (i.1 + 1) s)
    (support : Definition511FErrorPhysicalSupport
      (parameters.definition57ParametersAt i) (i.1 + 1) s
      definition511Class)
    (orbitPermutation : NonrootLinePermutation
      (definition511FErrorRemark513ChosenNormalizedRepresentative
        (parameters.definition57ParametersAt i) (i.1 + 1) s
        definition511Class).1)
    (k : ℕ) :
    (definition538PhysicalActualErrorSourceTailFubini_actualErrorOrbitRetainedRepresentativeAtSourceAmbient
      definition511Class support orbitPermutation k).1 =
      (definition538Equation517ActualErrorOrbitExactRepresentative
        ⟨definition511Class, orbitPermutation⟩).1 :=
  rfl

/-- The source placement selected by a canonical-anchor permutation is the
same strict physical retained quotient class as the physically transported
Remark-5.13 representative, both on the literal source ambient carrier. -/
private theorem definition538PhysicalActualErrorSourceTailFubini_permutationToFiber_retainedClass_eq_transportedOrbit
    {s : ℕ} {parameters : Definition48Parameters}
    {i : Fin parameters.L}
    (definition511Class : Definition511FError
      (parameters.definition57ParametersAt i) (i.1 + 1) s)
    (support : Definition511FErrorPhysicalSupport
      (parameters.definition57ParametersAt i) (i.1 + 1) s
      definition511Class)
    (k : ℕ)
    (permutation : NonrootLinePermutation
      (definition538PhysicalActualErrorNormalizedAnchor
        definition511Class support k).representative.1) :
    ((definition538PhysicalActualErrorNormalizedAnchor
        definition511Class support k).permutationToFiber permutation).1.1.1 =
      definition510Equation517PhysicalRetainedClass
        (definition538PhysicalActualErrorSourceTailFubini_actualErrorOrbitRetainedRepresentativeAtSourceAmbient
          definition511Class support
          (definition538PhysicalActualErrorNormalizedPermutationTransport
            definition511Class support k permutation) k) := by
  change definition510Equation517PhysicalRetainedClass
      ((definition538PhysicalActualErrorNormalizedAnchor
        definition511Class support k).relabeledRepresentative permutation) =
    definition510Equation517PhysicalRetainedClass
      (definition538PhysicalActualErrorSourceTailFubini_actualErrorOrbitRetainedRepresentativeAtSourceAmbient
        definition511Class support
        (definition538PhysicalActualErrorNormalizedPermutationTransport
          definition511Class support k permutation) k)
  apply (definition510Equation517PhysicalRetainedClass_eq_iff _ _).2
  exact ⟨definition538PhysicalActualErrorNormalizedPermutationTransport_relabeledPhysicalIso
    definition511Class support k permutation⟩

private theorem definition538PhysicalActualErrorSourceTailFubini_physicalRetainedClass_cast_eq_of_equivalent
    {N N' ell s : ℕ} {parameters : Definition57Parameters}
    (ambient_eq : N = N')
    (first : Definition510Equation517PhysicalRetainedRepresentative
      N ell s parameters)
    (second : Definition510Equation517PhysicalRetainedRepresentative
      N' ell s parameters)
    (equivalent : PhysicalLabeledMoleculeEquivalent first.1 second.1) :
    definition510Equation517PhysicalRetainedClass first =
      ambient_eq.symm ▸
        definition510Equation517PhysicalRetainedClass second := by
  subst N'
  exact (definition510Equation517PhysicalRetainedClass_eq_iff _ _).2
    equivalent

/-- The direct source-ambient realization of the transported orbit class is
exactly the arithmetic transport of the canonical target retained class. -/
private theorem definition538PhysicalActualErrorSourceTailFubini_transportedOrbit_directClass_eq_cast_targetClass
    {s : ℕ} {parameters : Definition48Parameters}
    {i : Fin parameters.L}
    (definition511Class : Definition511FError
      (parameters.definition57ParametersAt i) (i.1 + 1) s)
    (support : Definition511FErrorPhysicalSupport
      (parameters.definition57ParametersAt i) (i.1 + 1) s
      definition511Class)
    (orbitPermutation : NonrootLinePermutation
      (definition511FErrorRemark513ChosenNormalizedRepresentative
        (parameters.definition57ParametersAt i) (i.1 + 1) s
        definition511Class).1)
    (k : ℕ) :
    definition510Equation517PhysicalRetainedClass
        (definition538PhysicalActualErrorSourceTailFubini_actualErrorOrbitRetainedRepresentativeAtSourceAmbient
          definition511Class support orbitPermutation k) =
      (definition538PhysicalActualErrorSourceTailFubini_actualErrorOrbit_sourceAmbient_eq
          definition511Class orbitPermutation k).symm ▸
        (definition536Equation517PhysicalActualErrorRetainedClass
          (definition538Equation517ActualErrorOrbitExactRepresentative
            ⟨definition511Class, orbitPermutation⟩)
          (definition538PhysicalActualErrorOrbitRepresentativeSupport
            definition511Class support orbitPermutation).1
          (definition538PhysicalActualErrorOrbitRepresentativeSupport
            definition511Class support orbitPermutation).2 k).1 := by
  let representative :=
    definition538Equation517ActualErrorOrbitExactRepresentative
      ⟨definition511Class, orbitPermutation⟩
  let representativeSupport :=
    definition538PhysicalActualErrorOrbitRepresentativeSupport
      definition511Class support orbitPermutation
  let direct :=
    definition538PhysicalActualErrorSourceTailFubini_actualErrorOrbitRetainedRepresentativeAtSourceAmbient
      definition511Class support orbitPermutation k
  let target :=
    definition536Equation517PhysicalActualErrorRetainedRepresentative
      representative representativeSupport.1 representativeSupport.2 k
  have equivalent : PhysicalLabeledMoleculeEquivalent direct.1 target.1 := by
    exact ⟨PhysicalLabeledMoleculeIso.refl representative.1⟩
  simpa only [direct, target, representative, representativeSupport,
    definition536Equation517PhysicalActualErrorRetainedClass_val] using
    definition538PhysicalActualErrorSourceTailFubini_physicalRetainedClass_cast_eq_of_equivalent
      (definition538PhysicalActualErrorSourceTailFubini_actualErrorOrbit_sourceAmbient_eq
        definition511Class orbitPermutation k)
      direct target equivalent

/-- Complete strict-quotient placement alignment: the genuine source index
is the arithmetic transport of the canonical target sector's retained
class. -/
private theorem definition538PhysicalActualErrorSourceTailFubini_permutationToFiber_retainedClass_eq_cast_targetClass
    {s : ℕ} {parameters : Definition48Parameters}
    {i : Fin parameters.L}
    (definition511Class : Definition511FError
      (parameters.definition57ParametersAt i) (i.1 + 1) s)
    (support : Definition511FErrorPhysicalSupport
      (parameters.definition57ParametersAt i) (i.1 + 1) s
      definition511Class)
    (k : ℕ)
    (permutation : NonrootLinePermutation
      (definition538PhysicalActualErrorNormalizedAnchor
        definition511Class support k).representative.1) :
    ((definition538PhysicalActualErrorNormalizedAnchor
        definition511Class support k).permutationToFiber permutation).1.1.1 =
      (definition538PhysicalActualErrorSourceTailFubini_actualErrorOrbit_sourceAmbient_eq definition511Class
        (definition538PhysicalActualErrorNormalizedPermutationTransport
          definition511Class support k permutation) k).symm ▸
        (definition536Equation517PhysicalActualErrorRetainedClass
          (definition538Equation517ActualErrorOrbitExactRepresentative
            ⟨definition511Class,
              definition538PhysicalActualErrorNormalizedPermutationTransport
                definition511Class support k permutation⟩)
          (definition538PhysicalActualErrorOrbitRepresentativeSupport
            definition511Class support
              (definition538PhysicalActualErrorNormalizedPermutationTransport
                definition511Class support k permutation)).1
          (definition538PhysicalActualErrorOrbitRepresentativeSupport
            definition511Class support
              (definition538PhysicalActualErrorNormalizedPermutationTransport
                definition511Class support k permutation)).2 k).1 := by
  rw [definition538PhysicalActualErrorSourceTailFubini_permutationToFiber_retainedClass_eq_transportedOrbit,
    definition538PhysicalActualErrorSourceTailFubini_transportedOrbit_directClass_eq_cast_targetClass]

private theorem definition538PhysicalActualErrorSourceTailFubini_physicalErrorRetainedClass_cast_eq_of_val_eq
    {N N' ell s : ℕ} {parameters : Definition57Parameters}
    (ambient_eq : N = N')
    (first : Definition510Equation517PhysicalErrorRetainedClass
      N ell s parameters)
    (second : Definition510Equation517PhysicalErrorRetainedClass
      N' ell s parameters)
    (val_eq : first.1 = ambient_eq.symm ▸ second.1) :
    first = ambient_eq.symm ▸ second := by
  subst N'
  exact Subtype.ext val_eq

/-- The same alignment at the supported actual-error subtype consumed by
the genuine retained source operator. -/
private theorem definition538PhysicalActualErrorSourceTailFubini_permutationToFiber_errorRetainedClass_eq_cast_targetClass
    {s : ℕ} {parameters : Definition48Parameters}
    {i : Fin parameters.L}
    (definition511Class : Definition511FError
      (parameters.definition57ParametersAt i) (i.1 + 1) s)
    (support : Definition511FErrorPhysicalSupport
      (parameters.definition57ParametersAt i) (i.1 + 1) s
      definition511Class)
    (k : ℕ)
    (permutation : NonrootLinePermutation
      (definition538PhysicalActualErrorNormalizedAnchor
        definition511Class support k).representative.1) :
    ((definition538PhysicalActualErrorNormalizedAnchor
        definition511Class support k).permutationToFiber permutation).1.1 =
      (definition538PhysicalActualErrorSourceTailFubini_actualErrorOrbit_sourceAmbient_eq definition511Class
        (definition538PhysicalActualErrorNormalizedPermutationTransport
          definition511Class support k permutation) k).symm ▸
        definition536Equation517PhysicalActualErrorRetainedClass
          (definition538Equation517ActualErrorOrbitExactRepresentative
            ⟨definition511Class,
              definition538PhysicalActualErrorNormalizedPermutationTransport
                definition511Class support k permutation⟩)
          (definition538PhysicalActualErrorOrbitRepresentativeSupport
            definition511Class support
              (definition538PhysicalActualErrorNormalizedPermutationTransport
                definition511Class support k permutation)).1
          (definition538PhysicalActualErrorOrbitRepresentativeSupport
            definition511Class support
              (definition538PhysicalActualErrorNormalizedPermutationTransport
                definition511Class support k permutation)).2 k := by
  refine definition538PhysicalActualErrorSourceTailFubini_physicalErrorRetainedClass_cast_eq_of_val_eq
    (definition538PhysicalActualErrorSourceTailFubini_actualErrorOrbit_sourceAmbient_eq definition511Class
      (definition538PhysicalActualErrorNormalizedPermutationTransport
        definition511Class support k permutation) k) _ _ ?_
  exact definition538PhysicalActualErrorSourceTailFubini_permutationToFiber_retainedClass_eq_cast_targetClass
    definition511Class support k permutation

private theorem definition538PhysicalActualErrorSourceTailFubini_physicalRetainedActualErrorOperator_eq_cast
    {d s N N' : ℕ} {parameters : Definition48Parameters}
    {data : Definition48GrandCanonicalDynamics d parameters}
    {i : Fin parameters.L}
    {family :
      Definition512CurrentLayerGrandCanonicalPartialRealization data i}
    (sources : Definition536Equation517PhysicalAmbientSourceFamily
      (s := s) data i family)
    (ambient_eq : N = N')
    (s_le_N : s ≤ N) (s_le_N' : s ≤ N')
    (first : Definition510Equation517PhysicalErrorRetainedClass
      N (i.1 + 1) s (parameters.definition57ParametersAt i))
    (second : Definition510Equation517PhysicalErrorRetainedClass
      N' (i.1 + 1) s (parameters.definition57ParametersAt i))
    (class_eq : first = ambient_eq.symm ▸ second) :
    (sources N s_le_N).physicalRetainedActualErrorOperator first =
      ambient_eq.symm ▸
        (sources N' s_le_N').physicalRetainedActualErrorOperator second := by
  subst N'
  subst first
  rfl

/-- Once the physical permutation transport is fixed, the source operator
at that genuine placement is exactly the arithmetic transport of the same
ambient source family's operator at the canonical target retained class. -/
private theorem definition538PhysicalActualErrorSourceTailFubini_permutationToFiber_sourceOperator_eq_cast_targetOperator
    {d s : ℕ} {parameters : Definition48Parameters}
    {data : Definition48GrandCanonicalDynamics d parameters}
    {i : Fin parameters.L}
    {family :
      Definition512CurrentLayerGrandCanonicalPartialRealization data i}
    (sources : Definition536Equation517PhysicalAmbientSourceFamily
      (s := s) data i family)
    (definition511Class : Definition511FError
      (parameters.definition57ParametersAt i) (i.1 + 1) s)
    (support : Definition511FErrorPhysicalSupport
      (parameters.definition57ParametersAt i) (i.1 + 1) s
      definition511Class)
    (k : ℕ)
    (permutation : NonrootLinePermutation
      (definition538PhysicalActualErrorNormalizedAnchor
        definition511Class support k).representative.1) :
    (sources
        (s + (definition537Definition511FErrorParticleCount
          definition511Class - s + k)) (by omega)).physicalRetainedActualErrorOperator
        ((definition538PhysicalActualErrorNormalizedAnchor
          definition511Class support k).permutationToFiber
            permutation).1.1 =
      (definition538PhysicalActualErrorSourceTailFubini_actualErrorOrbit_sourceAmbient_eq definition511Class
        (definition538PhysicalActualErrorNormalizedPermutationTransport
          definition511Class support k permutation) k).symm ▸
        (sources
            ((definition538Equation517ActualErrorOrbitExactRepresentative
              ⟨definition511Class,
                definition538PhysicalActualErrorNormalizedPermutationTransport
                  definition511Class support k permutation⟩).1.data.incidence.lineCount + k)
            (definition536Equation517PhysicalActualError_rootCount_le_ambient
              (definition538Equation517ActualErrorOrbitExactRepresentative
                ⟨definition511Class,
                  definition538PhysicalActualErrorNormalizedPermutationTransport
                    definition511Class support k permutation⟩) k)).physicalRetainedActualErrorOperator
            (definition536Equation517PhysicalActualErrorRetainedClass
              (definition538Equation517ActualErrorOrbitExactRepresentative
                ⟨definition511Class,
                  definition538PhysicalActualErrorNormalizedPermutationTransport
                    definition511Class support k permutation⟩)
                (definition538Equation517ActualErrorOrbitExactRepresentative_normalized
                  ⟨definition511Class,
                    definition538PhysicalActualErrorNormalizedPermutationTransport
                      definition511Class support k permutation⟩)
                (definition538PhysicalActualErrorSourceTailFubini_actualErrorOrbit_noLinks definition511Class support
                  (definition538PhysicalActualErrorNormalizedPermutationTransport
                    definition511Class support k permutation)) k) := by
  apply definition538PhysicalActualErrorSourceTailFubini_physicalRetainedActualErrorOperator_eq_cast
    (ambient_eq := definition538PhysicalActualErrorSourceTailFubini_actualErrorOrbit_sourceAmbient_eq
      definition511Class
        (definition538PhysicalActualErrorNormalizedPermutationTransport
          definition511Class support k permutation) k)
  exact definition538PhysicalActualErrorSourceTailFubini_permutationToFiber_errorRetainedClass_eq_cast_targetClass
    definition511Class support k permutation

/-- For the canonical sector family constructed from the ambient sources,
the preceding operator transport is already the required sector/source
coherence.  No extra covariance premise remains at operator level. -/
private theorem
    definition538PhysicalActualErrorSourceTailFubini_permutationToFiber_sourceOperator_eq_cast_sourceCoherentSectorOperator
    {d s : ℕ} {parameters : Definition48Parameters}
    {data : Definition48GrandCanonicalDynamics d parameters}
    {i : Fin parameters.L}
    {family :
      Definition512CurrentLayerGrandCanonicalPartialRealization data i}
    (sources : Definition536Equation517PhysicalAmbientSourceFamily
      (s := s) data i family)
    (unsignedBlocks :
      Definition536Equation517PhysicalActualErrorUnsignedBlockFamily
        (s := s) data i)
    (boundaries :
      Definition536Equation517PhysicalActualErrorSectorBoundaryFamily
        sources unsignedBlocks)
    (definition511Class : Definition511FError
      (parameters.definition57ParametersAt i) (i.1 + 1) s)
    (support : Definition511FErrorPhysicalSupport
      (parameters.definition57ParametersAt i) (i.1 + 1) s
      definition511Class)
    (k : ℕ)
    (permutation : NonrootLinePermutation
      (definition538PhysicalActualErrorNormalizedAnchor
        definition511Class support k).representative.1) :
    let orbitPermutation :=
      definition538PhysicalActualErrorNormalizedPermutationTransport
        definition511Class support k permutation
    let representative :=
      definition538Equation517ActualErrorOrbitExactRepresentative
        ⟨definition511Class, orbitPermutation⟩
    let representativeSupport :=
      definition538PhysicalActualErrorOrbitRepresentativeSupport
        definition511Class support orbitPermutation
    (sources
        (s + (definition537Definition511FErrorParticleCount
          definition511Class - s + k)) (by omega)).physicalRetainedActualErrorOperator
        ((definition538PhysicalActualErrorNormalizedAnchor
          definition511Class support k).permutationToFiber
            permutation).1.1 =
      (definition538PhysicalActualErrorSourceTailFubini_actualErrorOrbit_sourceAmbient_eq definition511Class
        orbitPermutation k).symm ▸
        (definition536Equation517PhysicalActualErrorSectorFamilyOfAmbientSource
          sources unsignedBlocks boundaries representative
            representativeSupport k).actualErrorOperator := by
  dsimp only
  rw [definition536Equation517PhysicalActualErrorSectorFamilyOfAmbientSource_actualErrorOperator]
  exact definition538PhysicalActualErrorSourceTailFubini_permutationToFiber_sourceOperator_eq_cast_targetOperator
    sources definition511Class support k permutation

/-! ## The remaining finite-coordinate input square -/

/-- The piecewise standard fixed-root configuration is literally the
concatenation of the paper-root block and the nonroot block, transported
along `s + (p - s) = p`. -/
private theorem definition538PhysicalActualErrorSourceTailFubini_fixedRootHeadStandardConfiguration_eq_cast_append
    {d s : ℕ} (M : LabeledMolecule)
    (rootLabels :
      M.labels.rootLabelSet M.data.layers = Finset.Icc 1 s)
    (z : PaperConfiguration d s)
    (head : Boltzmann.Configuration d
      (M.data.incidence.lineCount - s)) :
    let rootHead_eq :
        s + (M.data.incidence.lineCount - s) =
          M.data.incidence.lineCount := by
      have root_le_particle : s ≤ M.data.incidence.particleLineNumber :=
        rootIndex_le_particleLineNumber_of_rootLabelSet_eq_Icc
          M s rootLabels
      rw [M.data.incidence.particleLineNumber_eq_lineCount]
        at root_le_particle
      omega
    definition538PhysicalNormalizedFixedRootHeadStandardConfiguration
        M z head =
      Boltzmann.Statistical.appendConfiguration
          (paperConfigurationToConfiguration z) head ∘
        Fin.cast rootHead_eq.symm := by
  dsimp only
  have root_le_particle : s ≤ M.data.incidence.particleLineNumber :=
    rootIndex_le_particleLineNumber_of_rootLabelSet_eq_Icc
      M s rootLabels
  have root_le : s ≤ M.data.incidence.lineCount := by
    rw [← M.data.incidence.particleLineNumber_eq_lineCount]
    exact root_le_particle
  have rootHead_eq :
      s + (M.data.incidence.lineCount - s) =
        M.data.incidence.lineCount := by
    omega
  funext index
  by_cases rootCoordinate : index.1 < s
  · let rootIndex : Fin s := ⟨index.1, rootCoordinate⟩
    have cast_eq : Fin.cast rootHead_eq.symm index =
        Fin.castAdd (M.data.incidence.lineCount - s) rootIndex := by
      apply Fin.ext
      rfl
    rw [definition538PhysicalNormalizedFixedRootHeadStandardConfiguration,
      dite_eq_left rootCoordinate, Function.comp_apply, cast_eq,
      Boltzmann.Statistical.appendConfiguration_castAdd]
  · have nonrootCoordinate :
        index.1 - s < M.data.incidence.lineCount - s := by
      omega
    let nonrootIndex : Fin (M.data.incidence.lineCount - s) :=
      ⟨index.1 - s, nonrootCoordinate⟩
    have cast_eq : Fin.cast rootHead_eq.symm index =
        Fin.natAdd s nonrootIndex := by
      apply Fin.ext
      change index.1 = s + (index.1 - s)
      omega
    rw [definition538PhysicalNormalizedFixedRootHeadStandardConfiguration,
      dite_eq_right rootCoordinate, Function.comp_apply, cast_eq,
      Boltzmann.Statistical.appendConfiguration_natAdd]

/-- After adjoining the discarded `k`-tail, the fixed-root standard block
is exactly the nested source concatenation, transported along the literal
ambient arithmetic equality. -/
private theorem definition538PhysicalActualErrorSourceTailFubini_append_fixedRootHeadStandard_eq_cast_nestedAppend
    {d s k : ℕ} (M : LabeledMolecule)
    (rootLabels :
      M.labels.rootLabelSet M.data.layers = Finset.Icc 1 s)
    (z : PaperConfiguration d s)
    (head : Boltzmann.Configuration d
      (M.data.incidence.lineCount - s))
    (tail : Boltzmann.Configuration d k) :
    let ambient_eq :
        s + ((M.data.incidence.lineCount - s) + k) =
          M.data.incidence.lineCount + k := by
      have root_le_particle : s ≤ M.data.incidence.particleLineNumber :=
        rootIndex_le_particleLineNumber_of_rootLabelSet_eq_Icc
          M s rootLabels
      rw [M.data.incidence.particleLineNumber_eq_lineCount]
        at root_le_particle
      omega
    Boltzmann.Statistical.appendConfiguration
        (definition538PhysicalNormalizedFixedRootHeadStandardConfiguration
          M z head) tail =
      Boltzmann.Statistical.appendConfiguration
          (paperConfigurationToConfiguration z)
          (Boltzmann.Statistical.appendConfiguration head tail) ∘
        Fin.cast ambient_eq.symm := by
  dsimp only
  have root_le_particle : s ≤ M.data.incidence.particleLineNumber :=
    rootIndex_le_particleLineNumber_of_rootLabelSet_eq_Icc
      M s rootLabels
  have root_le : s ≤ M.data.incidence.lineCount := by
    rw [← M.data.incidence.particleLineNumber_eq_lineCount]
    exact root_le_particle
  have ambient_eq :
      s + ((M.data.incidence.lineCount - s) + k) =
        M.data.incidence.lineCount + k := by
    omega
  funext index
  by_cases retainedCoordinate : index.1 < M.data.incidence.lineCount
  · let retainedIndex : Fin M.data.incidence.lineCount :=
      ⟨index.1, retainedCoordinate⟩
    have targetIndex_eq : index = Fin.castAdd k retainedIndex := by
      apply Fin.ext
      rfl
    rw [targetIndex_eq,
      Boltzmann.Statistical.appendConfiguration_castAdd]
    by_cases rootCoordinate : retainedIndex.1 < s
    · let rootIndex : Fin s := ⟨retainedIndex.1, rootCoordinate⟩
      have sourceIndex_eq :
          Fin.cast ambient_eq.symm (Fin.castAdd k retainedIndex) =
            Fin.castAdd ((M.data.incidence.lineCount - s) + k)
              rootIndex := by
        apply Fin.ext
        rfl
      rw [definition538PhysicalNormalizedFixedRootHeadStandardConfiguration,
        dite_eq_left rootCoordinate, Function.comp_apply, sourceIndex_eq,
        Boltzmann.Statistical.appendConfiguration_castAdd]
    · have nonrootCoordinate :
          retainedIndex.1 - s < M.data.incidence.lineCount - s := by
        omega
      let nonrootIndex : Fin (M.data.incidence.lineCount - s) :=
        ⟨retainedIndex.1 - s, nonrootCoordinate⟩
      have sourceIndex_eq :
          Fin.cast ambient_eq.symm (Fin.castAdd k retainedIndex) =
            Fin.natAdd s (Fin.castAdd k nonrootIndex) := by
        apply Fin.ext
        change retainedIndex.1 = s + (retainedIndex.1 - s)
        omega
      rw [definition538PhysicalNormalizedFixedRootHeadStandardConfiguration,
        dite_eq_right rootCoordinate, Function.comp_apply, sourceIndex_eq,
        Boltzmann.Statistical.appendConfiguration_natAdd,
        Boltzmann.Statistical.appendConfiguration_castAdd]
  · have tailCoordinate :
        index.1 - M.data.incidence.lineCount < k := by
      omega
    let tailIndex : Fin k :=
      ⟨index.1 - M.data.incidence.lineCount, tailCoordinate⟩
    have targetIndex_eq : index =
        Fin.natAdd M.data.incidence.lineCount tailIndex := by
      apply Fin.ext
      change index.1 = M.data.incidence.lineCount +
        (index.1 - M.data.incidence.lineCount)
      omega
    have sourceIndex_eq :
        Fin.cast ambient_eq.symm
            (Fin.natAdd M.data.incidence.lineCount tailIndex) =
          Fin.natAdd s
            (Fin.natAdd (M.data.incidence.lineCount - s) tailIndex) := by
      apply Fin.ext
      change M.data.incidence.lineCount + tailIndex.1 =
        s + ((M.data.incidence.lineCount - s) + tailIndex.1)
      omega
    rw [targetIndex_eq,
      Boltzmann.Statistical.appendConfiguration_natAdd,
      Function.comp_apply, sourceIndex_eq,
      Boltzmann.Statistical.appendConfiguration_natAdd,
      Boltzmann.Statistical.appendConfiguration_natAdd]

/-- Placement-ready pointwise chart square, with the actual physical
molecule assembly on the target side and the root/head/tail source order on
the source side. -/
private theorem definition538PhysicalActualErrorSourceTailFubini_append_fixedRootHeadAssembly_eq_cast_nestedAppend
    {d s k : ℕ} (M : LabeledMolecule)
    (normalized : Remark513NormalizedLabelSet M)
    (rootLabels :
      M.labels.rootLabelSet M.data.layers = Finset.Icc 1 s)
    (z : PaperConfiguration d s)
    (head : Boltzmann.Configuration d
      (M.data.incidence.lineCount - s))
    (tail : Boltzmann.Configuration d k) :
    let ambient_eq :
        s + ((M.data.incidence.lineCount - s) + k) =
          M.data.incidence.lineCount + k := by
      have root_le_particle : s ≤ M.data.incidence.particleLineNumber :=
        rootIndex_le_particleLineNumber_of_rootLabelSet_eq_Icc
          M s rootLabels
      rw [M.data.incidence.particleLineNumber_eq_lineCount]
        at root_le_particle
      omega
    Boltzmann.Statistical.appendConfiguration
        (definition538PhysicalNormalizedFixedRootHeadAssembly
          M normalized rootLabels z head) tail =
      Boltzmann.Statistical.appendConfiguration
          (paperConfigurationToConfiguration z)
          (Boltzmann.Statistical.appendConfiguration head tail) ∘
        Fin.cast ambient_eq.symm := by
  dsimp only
  rw [definition538PhysicalNormalizedFixedRootHeadAssembly_eq_standard]
  exact definition538PhysicalActualErrorSourceTailFubini_append_fixedRootHeadStandard_eq_cast_nestedAppend
    M rootLabels z head tail

private theorem definition538PhysicalActualErrorSourceTailFubini_nestedConfiguration_changeParticleCount
    {d s k particleCount lineCount : ℕ}
    (root_le : s ≤ particleCount)
    (count_eq : particleCount = lineCount)
    (z : Boltzmann.Configuration d s)
    (head : Boltzmann.Configuration d (lineCount - s))
    (tail : Boltzmann.Configuration d k)
    (target : Boltzmann.Configuration d (lineCount + k))
    (base :
      let ambient_eq : s + ((lineCount - s) + k) = lineCount + k := by
        omega
      target =
        Boltzmann.Statistical.appendConfiguration z
            (Boltzmann.Statistical.appendConfiguration head tail) ∘
          Fin.cast ambient_eq.symm) :
    let tailCount_eq := congrArg
      (fun count : ℕ ↦ count - s + k) count_eq
    let ambient_eq : s + (particleCount - s + k) = lineCount + k := by
      omega
    target =
      Boltzmann.Statistical.appendConfiguration z
          (tailCount_eq.symm ▸
            Boltzmann.Statistical.appendConfiguration head tail) ∘
        Fin.cast ambient_eq.symm := by
  subst particleCount
  simpa only using base

/-- The same chart square with the source tail carrier written using the
Definition-5.11 class particle count.  This is the exact dependent cast
needed by the genuine placement source term. -/
private theorem definition538PhysicalActualErrorSourceTailFubini_actualErrorOrbit_sourceNestedConfiguration_square
    {d s : ℕ} {parameters : Definition48Parameters}
    {i : Fin parameters.L}
    (definition511Class : Definition511FError
      (parameters.definition57ParametersAt i) (i.1 + 1) s)
    (orbitPermutation : NonrootLinePermutation
      (definition511FErrorRemark513ChosenNormalizedRepresentative
        (parameters.definition57ParametersAt i) (i.1 + 1) s
        definition511Class).1)
    (k : ℕ) (z : PaperConfiguration d s)
    (head : Boltzmann.Configuration d
      ((definition538Equation517ActualErrorOrbitExactRepresentative
        ⟨definition511Class, orbitPermutation⟩).1.data.incidence.lineCount - s))
    (tail : Boltzmann.Configuration d k) :
    let representative :=
      definition538Equation517ActualErrorOrbitExactRepresentative
        ⟨definition511Class, orbitPermutation⟩
    let count_eq := definition538PhysicalActualErrorSourceTailFubini_actualErrorOrbit_particleCount_eq_lineCount
      definition511Class orbitPermutation
    let tailCount_eq := congrArg
      (fun particleCount : ℕ ↦ particleCount - s + k) count_eq
    let ambient_eq := definition538PhysicalActualErrorSourceTailFubini_actualErrorOrbit_sourceAmbient_eq
      definition511Class orbitPermutation k
    Boltzmann.Statistical.appendConfiguration
        (definition538PhysicalNormalizedFixedRootHeadAssembly
          representative.1
          (definition538Equation517ActualErrorOrbitExactRepresentative_normalized
            ⟨definition511Class, orbitPermutation⟩)
          (definition57ExactFError_rootLabelSet_eq_Icc
            (parameters.definition57ParametersAt i) (i.1 + 1) s
            representative) z head) tail =
      Boltzmann.Statistical.appendConfiguration
          (paperConfigurationToConfiguration z)
          (tailCount_eq.symm ▸
            Boltzmann.Statistical.appendConfiguration head tail) ∘
        Fin.cast ambient_eq.symm := by
  dsimp only
  let representative :=
    definition538Equation517ActualErrorOrbitExactRepresentative
      ⟨definition511Class, orbitPermutation⟩
  apply definition538PhysicalActualErrorSourceTailFubini_nestedConfiguration_changeParticleCount
    (definition537_rootIndex_le_definition511FErrorParticleCount
      definition511Class)
    (definition538PhysicalActualErrorSourceTailFubini_actualErrorOrbit_particleCount_eq_lineCount
      definition511Class orbitPermutation)
  exact definition538PhysicalActualErrorSourceTailFubini_append_fixedRootHeadAssembly_eq_cast_nestedAppend
    representative.1
    (definition538Equation517ActualErrorOrbitExactRepresentative_normalized
      ⟨definition511Class, orbitPermutation⟩)
    (definition57ExactFError_rootLabelSet_eq_Icc
      (parameters.definition57ParametersAt i) (i.1 + 1) s representative)
    z head tail

private theorem definition538PhysicalActualErrorSourceTailFubini_fullConfiguration_eq_cast_of_configuration_eq
    {d N N' : ℕ} (ambient_eq : N = N')
    (sourceConfiguration : Boltzmann.Configuration d N)
    (targetConfiguration : Boltzmann.Configuration d N')
    (configuration_eq : targetConfiguration =
      sourceConfiguration ∘ Fin.cast ambient_eq.symm) :
    (definition51FullConfigurationEquiv d N).symm sourceConfiguration =
      ambient_eq.symm ▸
        (definition51FullConfigurationEquiv d N').symm
          targetConfiguration := by
  subst N'
  have target_eq : targetConfiguration = sourceConfiguration := by
    simpa only [Fin.cast_refl, Function.comp_id] using configuration_eq
  subst targetConfiguration
  rfl

/-- The source's one-based full configuration and the target sector's
retained-plus-tail full configuration are the same after the exact ambient
cast. -/
private theorem definition538PhysicalActualErrorSourceTailFubini_actualErrorOrbit_sourceOutput_eq_cast_targetOutput
    {d s : ℕ} {parameters : Definition48Parameters}
    {data : Definition48GrandCanonicalDynamics d parameters}
    {i : Fin parameters.L}
    {family :
      Definition512CurrentLayerGrandCanonicalPartialRealization data i}
    (definition511Class : Definition511FError
      (parameters.definition57ParametersAt i) (i.1 + 1) s)
    (orbitPermutation : NonrootLinePermutation
      (definition511FErrorRemark513ChosenNormalizedRepresentative
        (parameters.definition57ParametersAt i) (i.1 + 1) s
        definition511Class).1)
    (k : ℕ)
    (sector : Definition538Equation517ActualErrorSector data i family
      (definition538Equation517ActualErrorOrbitExactRepresentative
        ⟨definition511Class, orbitPermutation⟩) k)
    (z : PaperConfiguration d s)
    (head : Boltzmann.Configuration d
      ((definition538Equation517ActualErrorOrbitExactRepresentative
        ⟨definition511Class, orbitPermutation⟩).1.data.incidence.lineCount - s))
    (tail : Boltzmann.Configuration d k) :
    let representative :=
      definition538Equation517ActualErrorOrbitExactRepresentative
        ⟨definition511Class, orbitPermutation⟩
    let count_eq := definition538PhysicalActualErrorSourceTailFubini_actualErrorOrbit_particleCount_eq_lineCount
      definition511Class orbitPermutation
    let tailCount_eq := congrArg
      (fun particleCount : ℕ ↦ particleCount - s + k) count_eq
    let ambient_eq := definition538PhysicalActualErrorSourceTailFubini_actualErrorOrbit_sourceAmbient_eq
      definition511Class orbitPermutation k
    (definition51FullConfigurationEquiv d
        (s + (definition537Definition511FErrorParticleCount
          definition511Class - s + k))).symm
      (Boltzmann.Statistical.appendConfiguration
        (paperConfigurationToConfiguration z)
        (tailCount_eq.symm ▸
          Boltzmann.Statistical.appendConfiguration head tail)) =
      ambient_eq.symm ▸
        definition538Equation517ActualErrorAmbientConfiguration sector
          (definition538PhysicalNormalizedFixedRootHeadAssembly
            representative.1 sector.normalized
            (definition57ExactFError_rootLabelSet_eq_Icc
              (parameters.definition57ParametersAt i) (i.1 + 1) s
              representative) z head) tail := by
  dsimp only
  let representative :=
    definition538Equation517ActualErrorOrbitExactRepresentative
      ⟨definition511Class, orbitPermutation⟩
  let targetRetained :=
    definition538PhysicalNormalizedFixedRootHeadAssembly
      representative.1 sector.normalized
      (definition57ExactFError_rootLabelSet_eq_Icc
        (parameters.definition57ParametersAt i) (i.1 + 1) s
        representative) z head
  have targetOutput_eq :
      definition538Equation517ActualErrorAmbientConfiguration sector
          targetRetained tail =
        (definition51FullConfigurationEquiv d
          (representative.1.data.incidence.lineCount + k)).symm
          (Boltzmann.Statistical.appendConfiguration targetRetained tail) := by
    apply (definition51FullConfigurationEquiv d
      (representative.1.data.incidence.lineCount + k)).injective
    rw [definition51FullConfigurationEquiv_definition538Equation517ActualErrorAmbientConfiguration]
    exact ((definition51FullConfigurationEquiv d
      (representative.1.data.incidence.lineCount + k)).apply_symm_apply _).symm
  rw [targetOutput_eq]
  apply definition538PhysicalActualErrorSourceTailFubini_fullConfiguration_eq_cast_of_configuration_eq
    (definition538PhysicalActualErrorSourceTailFubini_actualErrorOrbit_sourceAmbient_eq
      definition511Class orbitPermutation k)
  exact definition538PhysicalActualErrorSourceTailFubini_actualErrorOrbit_sourceNestedConfiguration_square
    definition511Class orbitPermutation k z head tail

private theorem definition538PhysicalActualErrorSourceTailFubini_previousSignedSectorDensity_eq_cast
    {d N N' : ℕ} {parameters : Definition48Parameters}
    (data : Definition48GrandCanonicalDynamics d parameters)
    (i : Fin parameters.L) (ambient_eq : N = N') :
    definition536PreviousSignedSectorDensity data i N =
      ambient_eq.symm ▸
        definition536PreviousSignedSectorDensity data i N' := by
  subst N'
  rfl

private theorem definition538PhysicalActualErrorSourceTailFubini_linearOperator_apply_eq_of_cast
    {d N N' : ℕ} (ambient_eq : N = N')
    (sourceOperator : Definition57LinearOperator
      (Definition51FullConfiguration d N))
    (targetOperator : Definition57LinearOperator
      (Definition51FullConfiguration d N'))
    (sourceDensity : Definition57Function
      (Definition51FullConfiguration d N))
    (targetDensity : Definition57Function
      (Definition51FullConfiguration d N'))
    (sourceOutput : Definition51FullConfiguration d N)
    (targetOutput : Definition51FullConfiguration d N')
    (operator_eq : sourceOperator = ambient_eq.symm ▸ targetOperator)
    (density_eq : sourceDensity = ambient_eq.symm ▸ targetDensity)
    (output_eq : sourceOutput = ambient_eq.symm ▸ targetOutput) :
    sourceOperator sourceDensity sourceOutput =
      targetOperator targetDensity targetOutput := by
  subst N'
  subst sourceOperator
  subst sourceDensity
  subst sourceOutput
  rfl

/-- Placementwise source/sector integrand coherence after the exact
head-tail split.  For the source-coherent sector family it is a theorem,
not an additional covariance assumption. -/
theorem definition538PhysicalActualErrorPlacement_sourceIntegrand_eq_sourceCoherentSectorTailIntegrand
    {d s : ℕ} {parameters : Definition48Parameters}
    {data : Definition48GrandCanonicalDynamics d parameters}
    {i : Fin parameters.L}
    {family :
      Definition512CurrentLayerGrandCanonicalPartialRealization data i}
    (sources : Definition536Equation517PhysicalAmbientSourceFamily
      (s := s) data i family)
    (unsignedBlocks :
      Definition536Equation517PhysicalActualErrorUnsignedBlockFamily
        (s := s) data i)
    (boundaries :
      Definition536Equation517PhysicalActualErrorSectorBoundaryFamily
        sources unsignedBlocks)
    (z : PaperConfiguration d s)
    (definition511Class : Definition511FError
      (parameters.definition57ParametersAt i) (i.1 + 1) s)
    (support : Definition511FErrorPhysicalSupport
      (parameters.definition57ParametersAt i) (i.1 + 1) s
      definition511Class)
    (k : ℕ)
    (permutation : NonrootLinePermutation
      (definition538PhysicalActualErrorNormalizedAnchor
        definition511Class support k).representative.1)
    (head : Boltzmann.Configuration d
      ((definition538Equation517ActualErrorOrbitExactRepresentative
        ⟨definition511Class,
          definition538PhysicalActualErrorNormalizedPermutationTransport
            definition511Class support k permutation⟩).1.data.incidence.lineCount - s))
    (tail : Boltzmann.Configuration d k) :
    let orbitPermutation :=
      definition538PhysicalActualErrorNormalizedPermutationTransport
        definition511Class support k permutation
    let representative :=
      definition538Equation517ActualErrorOrbitExactRepresentative
        ⟨definition511Class, orbitPermutation⟩
    let representativeSupport :=
      definition538PhysicalActualErrorOrbitRepresentativeSupport
        definition511Class support orbitPermutation
    let count_eq := definition538PhysicalActualErrorSourceTailFubini_actualErrorOrbit_particleCount_eq_lineCount
      definition511Class orbitPermutation
    let tailCount_eq := congrArg
      (fun particleCount : ℕ ↦ particleCount - s + k) count_eq
    let sector :=
      definition536Equation517PhysicalActualErrorSectorFamilyOfAmbientSource
        sources unsignedBlocks boundaries representative representativeSupport k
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
        (tailCount_eq.symm ▸
          Boltzmann.Statistical.appendConfiguration head tail) =
      definition538Equation517ActualErrorTailIntegrand sector
        (definition538PhysicalNormalizedFixedRootHeadAssembly
          representative.1 representativeSupport.1
          (definition57ExactFError_rootLabelSet_eq_Icc
            (parameters.definition57ParametersAt i) (i.1 + 1) s
            representative) z head) tail := by
  dsimp only
  unfold definition537PhysicalActualErrorEquation517SourceTailTerm
  unfold definition538Equation517ActualErrorTailIntegrand
  unfold definition517ActualErrorTailIntegrand
  apply definition538PhysicalActualErrorSourceTailFubini_linearOperator_apply_eq_of_cast
    (definition538PhysicalActualErrorSourceTailFubini_actualErrorOrbit_sourceAmbient_eq definition511Class
      (definition538PhysicalActualErrorNormalizedPermutationTransport
        definition511Class support k permutation) k)
  · exact
      definition538PhysicalActualErrorSourceTailFubini_permutationToFiber_sourceOperator_eq_cast_sourceCoherentSectorOperator
        sources unsignedBlocks boundaries definition511Class support k permutation
  · exact definition538PhysicalActualErrorSourceTailFubini_previousSignedSectorDensity_eq_cast data i
      (definition538PhysicalActualErrorSourceTailFubini_actualErrorOrbit_sourceAmbient_eq definition511Class
        (definition538PhysicalActualErrorNormalizedPermutationTransport
          definition511Class support k permutation) k)
  · exact definition538PhysicalActualErrorSourceTailFubini_actualErrorOrbit_sourceOutput_eq_cast_targetOutput
      definition511Class
      (definition538PhysicalActualErrorNormalizedPermutationTransport
        definition511Class support k permutation) k
      (definition536Equation517PhysicalActualErrorSectorFamilyOfAmbientSource
        sources unsignedBlocks boundaries
          (definition538Equation517ActualErrorOrbitExactRepresentative
            ⟨definition511Class,
              definition538PhysicalActualErrorNormalizedPermutationTransport
                definition511Class support k permutation⟩)
          (definition538PhysicalActualErrorOrbitRepresentativeSupport
            definition511Class support
              (definition538PhysicalActualErrorNormalizedPermutationTransport
                definition511Class support k permutation)) k)
      z head tail

private theorem definition538PhysicalActualErrorSourceTailFubini_integrable_configuration_cast_iff
    {d N N' : ℕ} (carrier_eq : N = N')
    (integrand : Boltzmann.Configuration d N → ℝ) :
    Integrable integrand ↔
      Integrable (fun configuration : Boltzmann.Configuration d N' ↦
        integrand (carrier_eq.symm ▸ configuration)) := by
  subst N'
  rfl

private theorem definition538PhysicalActualErrorSourceTailFubini_integral_configuration_eq_cast_integral
    {d N N' : ℕ} (carrier_eq : N = N')
    (integrand : Boltzmann.Configuration d N → ℝ) :
    (∫ configuration : Boltzmann.Configuration d N,
      integrand configuration ∂volume) =
      ∫ configuration : Boltzmann.Configuration d N',
        integrand (carrier_eq.symm ▸ configuration) ∂volume := by
  subst N'
  rfl

/-- Exact placementwise integral reduction for the sector family
constructed from the same ambient physical sources.  The sole analytic
input is integrability of the genuine source-tail integrand. -/
theorem
    definition538PhysicalActualErrorPlacement_sourceIntegral_eq_sourceCoherentSectorMarginal
    {d s : ℕ} {parameters : Definition48Parameters}
    {data : Definition48GrandCanonicalDynamics d parameters}
    {i : Fin parameters.L}
    {family :
      Definition512CurrentLayerGrandCanonicalPartialRealization data i}
    (sources : Definition536Equation517PhysicalAmbientSourceFamily
      (s := s) data i family)
    (unsignedBlocks :
      Definition536Equation517PhysicalActualErrorUnsignedBlockFamily
        (s := s) data i)
    (boundaries :
      Definition536Equation517PhysicalActualErrorSectorBoundaryFamily
        sources unsignedBlocks)
    (z : PaperConfiguration d s)
    (definition511Class : Definition511FError
      (parameters.definition57ParametersAt i) (i.1 + 1) s)
    (support : Definition511FErrorPhysicalSupport
      (parameters.definition57ParametersAt i) (i.1 + 1) s
      definition511Class)
    (k : ℕ)
    (permutation : NonrootLinePermutation
      (definition538PhysicalActualErrorNormalizedAnchor
        definition511Class support k).representative.1)
    (sourceIntegrable : Integrable
      (fun fullTail : Boltzmann.Configuration d
          (definition537Definition511FErrorParticleCount
            definition511Class - s + k) ↦
        definition537PhysicalActualErrorEquation517SourceTailTerm
          data i family sources (paperConfigurationToConfiguration z)
          (definition537Definition511FErrorParticleCount
            definition511Class - s + k)
          ⟨definition511Class,
            definition537PhysicalActualErrorNormalizedAdmissibleTailSubset
              (definition537Definition511FErrorParticleCount
                definition511Class - s + k)
              definition511Class (by omega),
            (definition538PhysicalActualErrorNormalizedAnchor
              definition511Class support k).permutationToFiber permutation⟩
          fullTail)) :
    let orbitPermutation :=
      definition538PhysicalActualErrorNormalizedPermutationTransport
        definition511Class support k permutation
    let representative :=
      definition538Equation517ActualErrorOrbitExactRepresentative
        ⟨definition511Class, orbitPermutation⟩
    let representativeSupport :=
      definition538PhysicalActualErrorOrbitRepresentativeSupport
        definition511Class support orbitPermutation
    let sector :=
      definition536Equation517PhysicalActualErrorSectorFamilyOfAmbientSource
        sources unsignedBlocks boundaries representative representativeSupport k
    (∫ fullTail : Boltzmann.Configuration d
        (definition537Definition511FErrorParticleCount
          definition511Class - s + k),
      definition537PhysicalActualErrorEquation517SourceTailTerm
        data i family sources (paperConfigurationToConfiguration z)
        (definition537Definition511FErrorParticleCount
          definition511Class - s + k)
        ⟨definition511Class,
          definition537PhysicalActualErrorNormalizedAdmissibleTailSubset
            (definition537Definition511FErrorParticleCount
              definition511Class - s + k)
            definition511Class (by omega),
          (definition538PhysicalActualErrorNormalizedAnchor
            definition511Class support k).permutationToFiber permutation⟩
        fullTail ∂volume) =
      ∫ nonroot : MoleculeNonrootConfiguration d representative.1.data,
        definition538Equation517ActualErrorTailMarginal sector
          (assembleMoleculeConfiguration
            (remark513PhysicalNormalizedLineLabeling representative.1
              representativeSupport.1)
            (definition538PhysicalActualErrorOrbitRootConfiguration z
              definition511Class orbitPermutation, nonroot)) ∂volume := by
  dsimp only
  let orbitPermutation :=
    definition538PhysicalActualErrorNormalizedPermutationTransport
      definition511Class support k permutation
  let representative :=
    definition538Equation517ActualErrorOrbitExactRepresentative
      ⟨definition511Class, orbitPermutation⟩
  let representativeSupport :=
    definition538PhysicalActualErrorOrbitRepresentativeSupport
      definition511Class support orbitPermutation
  let sector :=
    definition536Equation517PhysicalActualErrorSectorFamilyOfAmbientSource
      sources unsignedBlocks boundaries representative representativeSupport k
  let count_eq := definition538PhysicalActualErrorSourceTailFubini_actualErrorOrbit_particleCount_eq_lineCount
    definition511Class orbitPermutation
  let tailCount_eq := congrArg
    (fun particleCount : ℕ ↦ particleCount - s + k) count_eq
  let sourceIntegrand : Boltzmann.Configuration d
      (definition537Definition511FErrorParticleCount
        definition511Class - s + k) → ℝ :=
    fun fullTail ↦
      definition537PhysicalActualErrorEquation517SourceTailTerm
        data i family sources (paperConfigurationToConfiguration z)
        (definition537Definition511FErrorParticleCount
          definition511Class - s + k)
        ⟨definition511Class,
          definition537PhysicalActualErrorNormalizedAdmissibleTailSubset
            (definition537Definition511FErrorParticleCount
              definition511Class - s + k)
            definition511Class (by omega),
          (definition538PhysicalActualErrorNormalizedAnchor
            definition511Class support k).permutationToFiber permutation⟩
        fullTail
  let castSourceIntegrand : Boltzmann.Configuration d
      (representative.1.data.incidence.lineCount - s + k) → ℝ :=
    fun fullTail ↦ sourceIntegrand (tailCount_eq.symm ▸ fullTail)
  have castSourceIntegrable : Integrable castSourceIntegrand :=
    (definition538PhysicalActualErrorSourceTailFubini_integrable_configuration_cast_iff tailCount_eq
      sourceIntegrand).mp sourceIntegrable
  have fubini :=
    definition538_integral_configuration_eq_physicalNormalized_nonroot_tail_integral
      representative.1 representativeSupport.1
      (definition57ExactFError_rootLabelSet_eq_Icc
        (parameters.definition57ParametersAt i) (i.1 + 1) s representative)
      z castSourceIntegrand
      (fun retained tail ↦
        definition538Equation517ActualErrorTailIntegrand sector retained tail)
      castSourceIntegrable
      (definition538PhysicalActualErrorPlacement_sourceIntegrand_eq_sourceCoherentSectorTailIntegrand
        sources unsignedBlocks boundaries z definition511Class support k
          permutation)
  calc
    (∫ fullTail : Boltzmann.Configuration d
        (definition537Definition511FErrorParticleCount
          definition511Class - s + k),
      sourceIntegrand fullTail ∂volume) =
        ∫ fullTail : Boltzmann.Configuration d
            (representative.1.data.incidence.lineCount - s + k),
          castSourceIntegrand fullTail ∂volume :=
      definition538PhysicalActualErrorSourceTailFubini_integral_configuration_eq_cast_integral
        tailCount_eq sourceIntegrand
    _ = ∫ nonroot : MoleculeNonrootConfiguration d representative.1.data,
        ∫ tail : Boltzmann.Configuration d k,
          definition538Equation517ActualErrorTailIntegrand sector
            (assembleMoleculeConfiguration
              (remark513PhysicalNormalizedLineLabeling representative.1
                representativeSupport.1)
              (remark513PaperConfigurationToMoleculeRoot representative.1 s
                (definition57ExactFError_rootLabelSet_eq_Icc
                  (parameters.definition57ParametersAt i) (i.1 + 1) s
                  representative) z, nonroot)) tail
          ∂volume ∂volume := fubini
    _ = ∫ nonroot : MoleculeNonrootConfiguration d representative.1.data,
        definition538Equation517ActualErrorTailMarginal sector
          (assembleMoleculeConfiguration
            (remark513PhysicalNormalizedLineLabeling representative.1
              representativeSupport.1)
            (definition538PhysicalActualErrorOrbitRootConfiguration z
              definition511Class orbitPermutation, nonroot)) ∂volume := by
      rfl

/-- For sectors constructed from the ambient source family, placementwise
integrability of the genuine source tails now constructs the complete
aligned residual: faithfulness, physical permutation transport, coordinate
input square, operator coherence, and Fubini are all discharged. -/
private noncomputable def
    definition538PhysicalActualErrorSourceTailFubini_alignedSourceTailMarginalResidual_of_sourceCoherent_integrable
    {d s : ℕ} {parameters : Definition48Parameters}
    {data : Definition48GrandCanonicalDynamics d parameters}
    {i : Fin parameters.L}
    {family :
      Definition512CurrentLayerGrandCanonicalPartialRealization data i}
    (sources : Definition536Equation517PhysicalAmbientSourceFamily
      (s := s) data i family)
    (unsignedBlocks :
      Definition536Equation517PhysicalActualErrorUnsignedBlockFamily
        (s := s) data i)
    (boundaries :
      Definition536Equation517PhysicalActualErrorSectorBoundaryFamily
        sources unsignedBlocks)
    (z : PaperConfiguration d s)
    (definition511Class : Definition511FError
      (parameters.definition57ParametersAt i) (i.1 + 1) s)
    (support : Definition511FErrorPhysicalSupport
      (parameters.definition57ParametersAt i) (i.1 + 1) s
      definition511Class)
    (k : ℕ)
    (sourceIntegrable :
      ∀ permutation : NonrootLinePermutation
          (definition538PhysicalActualErrorNormalizedAnchor
            definition511Class support k).representative.1,
        Integrable
          (fun fullTail : Boltzmann.Configuration d
              (definition537Definition511FErrorParticleCount
                definition511Class - s + k) ↦
            definition537PhysicalActualErrorEquation517SourceTailTerm
              data i family sources (paperConfigurationToConfiguration z)
              (definition537Definition511FErrorParticleCount
                definition511Class - s + k)
              ⟨definition511Class,
                definition537PhysicalActualErrorNormalizedAdmissibleTailSubset
                  (definition537Definition511FErrorParticleCount
                    definition511Class - s + k)
                  definition511Class (by omega),
                (definition538PhysicalActualErrorNormalizedAnchor
                  definition511Class support k).permutationToFiber
                    permutation⟩
              fullTail)) :
    Definition538PhysicalActualErrorAlignedSourceTailMarginalResidualBoundary
      data i family sources
        (definition536Equation517PhysicalActualErrorSectorFamilyOfAmbientSource
          sources unsignedBlocks boundaries)
        z definition511Class support k where
  faithful := anchor_faithful
    (definition538PhysicalActualErrorNormalizedAnchor
      definition511Class support k)
  source_integral_eq_actualTailMarginal_integral := fun permutation ↦
      definition538PhysicalActualErrorPlacement_sourceIntegral_eq_sourceCoherentSectorMarginal
        sources unsignedBlocks boundaries z definition511Class support k
          permutation (sourceIntegrable permutation)

/-- The existing equation-(5.37)--(5.38) integrated reindexing boundary
already contains exactly the placementwise source integrability used above.
Thus no new analytic premise is needed beyond that production boundary. -/
noncomputable def
    definition538PhysicalActualErrorAlignedSourceTailMarginalResidualBoundary_of_sourceCoherentReindexing
    {d s : ℕ} {parameters : Definition48Parameters}
    {data : Definition48GrandCanonicalDynamics d parameters}
    {i : Fin parameters.L}
    {family :
      Definition512CurrentLayerGrandCanonicalPartialRealization data i}
    (sources : Definition536Equation517PhysicalAmbientSourceFamily
      (s := s) data i family)
    (unsignedBlocks :
      Definition536Equation517PhysicalActualErrorUnsignedBlockFamily
        (s := s) data i)
    (boundaries :
      Definition536Equation517PhysicalActualErrorSectorBoundaryFamily
        sources unsignedBlocks)
    (z : PaperConfiguration d s)
    (reindexing : Definition538PhysicalIntegratedNormalizedTailReindexingBoundary
      data i family sources (paperConfigurationToConfiguration z))
    (definition511Class : Definition511FError
      (parameters.definition57ParametersAt i) (i.1 + 1) s)
    (support : Definition511FErrorPhysicalSupport
      (parameters.definition57ParametersAt i) (i.1 + 1) s
      definition511Class)
    (k : ℕ) :
    Definition538PhysicalActualErrorAlignedSourceTailMarginalResidualBoundary
      data i family sources
        (definition536Equation517PhysicalActualErrorSectorFamilyOfAmbientSource
          sources unsignedBlocks boundaries)
        z definition511Class support k :=
  definition538PhysicalActualErrorSourceTailFubini_alignedSourceTailMarginalResidual_of_sourceCoherent_integrable
    sources unsignedBlocks boundaries z definition511Class support k
    (fun permutation ↦
      (reindexing.integration
        (definition537Definition511FErrorParticleCount
          definition511Class - s + k)).actualError_term_integrable
        ⟨definition511Class,
          definition537PhysicalActualErrorNormalizedAdmissibleTailSubset
            (definition537Definition511FErrorParticleCount
              definition511Class - s + k)
            definition511Class (by omega),
          (definition538PhysicalActualErrorNormalizedAnchor
            definition511Class support k).permutationToFiber permutation⟩)

/-- Complete original source-tail marginal bridge for the canonical
source-built sector family.  This is the boundary consumed by the existing
finite placement-sum theorem. -/
noncomputable def
    definition538PhysicalActualErrorSourceTailMarginalBridgeBoundary_of_sourceCoherentReindexing
    {d s : ℕ} {parameters : Definition48Parameters}
    {data : Definition48GrandCanonicalDynamics d parameters}
    {i : Fin parameters.L}
    {family :
      Definition512CurrentLayerGrandCanonicalPartialRealization data i}
    (sources : Definition536Equation517PhysicalAmbientSourceFamily
      (s := s) data i family)
    (unsignedBlocks :
      Definition536Equation517PhysicalActualErrorUnsignedBlockFamily
        (s := s) data i)
    (boundaries :
      Definition536Equation517PhysicalActualErrorSectorBoundaryFamily
        sources unsignedBlocks)
    (z : PaperConfiguration d s)
    (reindexing : Definition538PhysicalIntegratedNormalizedTailReindexingBoundary
      data i family sources (paperConfigurationToConfiguration z))
    (definition511Class : Definition511FError
      (parameters.definition57ParametersAt i) (i.1 + 1) s)
    (support : Definition511FErrorPhysicalSupport
      (parameters.definition57ParametersAt i) (i.1 + 1) s
      definition511Class)
    (k : ℕ) :
    Definition538PhysicalActualErrorSourceTailMarginalBridgeBoundary
      data i family sources
        (definition536Equation517PhysicalActualErrorSectorFamilyOfAmbientSource
          sources unsignedBlocks boundaries)
        z definition511Class support k :=
  (definition538PhysicalActualErrorAlignedSourceTailMarginalResidualBoundary_of_sourceCoherentReindexing
      sources unsignedBlocks boundaries z reindexing definition511Class
        support k).toCanonicalResidualBoundary.toBoundary

end

end Boltzmann.HardSphere
