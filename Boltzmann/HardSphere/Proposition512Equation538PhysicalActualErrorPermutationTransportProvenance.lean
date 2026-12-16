module

public import Boltzmann.HardSphere.Proposition512Equation538PhysicalActualErrorSourceTailMarginalProvenance

/-!
# Physical permutation transport for the actual source-tail marginal

The canonical normalized placement anchor is itself normalized.  Equality of
its Definition-5.11 error class with the chosen Remark-5.13 representative
therefore supplies a Definition-3.3 molecule isomorphism between the two
carriers.  The complete normalized label sets then determine the physical
label alignment from `Remark513OrbitTransport`.

This constructs the permutation transport retained by the preceding
source-tail marginal provenance boundary.  It is not an arbitrary
cardinality equivalence: corresponding relabeled representatives are related
by an explicit `PhysicalLabeledMoleculeIso`.  Thus the nonconstant orbit of
Remark 5.13 is preserved term by term.

The remaining residual retains only placement faithfulness and the exact
full-tail-to-iterated-tail integral identity indexed by this constructed
transport.  No source-sector coherence, measure/Fubini theorem, coverage, or
full-flow premise is inferred here.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open Boltzmann.Molecule
open MeasureTheory

set_option maxHeartbeats 1000000
set_option maxRecDepth 10000

noncomputable section

/-! ## Canonical physical alignment -/

/-- The canonical anchor over the normalized tail subset has exactly the
normalized physical label set `[1, |M|_p]`.

This theorem is private implementation support for the physical orbit
transport below. -/
private theorem definition538PhysicalActualErrorNormalizedAnchor_normalized
    {s : ℕ} {parameters : Definition48Parameters}
    {i : Fin parameters.L}
    (definition511Class : Definition511FError
      (parameters.definition57ParametersAt i) (i.1 + 1) s)
    (support : Definition511FErrorPhysicalSupport
      (parameters.definition57ParametersAt i) (i.1 + 1) s
      definition511Class)
    (k : ℕ) :
    Remark513NormalizedLabelSet
      (definition538PhysicalActualErrorNormalizedAnchor
        definition511Class support k).representative.1 := by
  let particleCount :=
    definition537Definition511FErrorParticleCount definition511Class
  let n := particleCount - s + k
  let anchor := definition538PhysicalActualErrorNormalizedAnchor
    definition511Class support k
  have root_le : s ≤ particleCount :=
    definition537_rootIndex_le_definition511FErrorParticleCount
      definition511Class
  have tail_eq := anchor.tailSubset_eq
  have mapped_eq := congrArg
    (fun subset : Finset (Fin n) =>
      subset.map (definition537PhysicalTailLabelEmbedding s n)) tail_eq
  change
    (definition537PhysicalNonrootTailSubset
      (definition510Equation517PhysicalRetainedClass
        anchor.representative)).map
        (definition537PhysicalTailLabelEmbedding s n) =
      (definition537NormalizedTailSubset n particleCount s (by omega)).map
        (definition537PhysicalTailLabelEmbedding s n) at mapped_eq
  rw [definition537PhysicalNonrootTailSubset_map_eq_sdiff,
    definition537NormalizedTailSubset_physicalImage_eq_Icc] at mapped_eq
  unfold Remark513NormalizedLabelSet
  change anchor.representative.1.labels.labelSet =
    Finset.Icc 1 anchor.representative.1.data.incidence.particleLineNumber
  have particle_count_eq :
      anchor.representative.1.data.incidence.particleLineNumber =
        particleCount := by
    exact definition537_physicalErrorRetainedParticleCount_eq_definition511
      ⟨definition510Equation517PhysicalRetainedClass anchor.representative,
        anchor.error⟩ |>.trans (congrArg
          definition537Definition511FErrorParticleCount anchor.definition511_eq)
  rw [particle_count_eq]
  calc
    anchor.representative.1.labels.labelSet =
        Finset.Icc 1 s ∪
          (anchor.representative.1.labels.labelSet \ Finset.Icc 1 s) :=
      (Finset.union_sdiff_of_subset
        (definition537_Icc_subset_physicalRetainedLabelSet
          (definition510Equation517PhysicalRetainedClass
            anchor.representative))).symm
    _ = Finset.Icc 1 s ∪ Finset.Icc (s + 1) particleCount := by
      rw [← definition537PhysicalRetainedLabelSet_mk, mapped_eq]
    _ = Finset.Icc 1 particleCount := by
      ext label
      simp only [Finset.mem_union, Finset.mem_Icc]
      omega

/-- Select a Definition-3.3 molecule isomorphism from the canonical anchor
to the chosen normalized representative of its Definition-5.11 class. -/
private noncomputable def
    definition538PhysicalActualErrorNormalizedAnchorRepresentativeIso
    {s : ℕ} {parameters : Definition48Parameters}
    {i : Fin parameters.L}
    (definition511Class : Definition511FError
      (parameters.definition57ParametersAt i) (i.1 + 1) s)
    (support : Definition511FErrorPhysicalSupport
      (parameters.definition57ParametersAt i) (i.1 + 1) s
      definition511Class)
    (k : ℕ) : LabeledMoleculeIso
      (definition538PhysicalActualErrorNormalizedAnchor
        definition511Class support k).representative.1
      (definition511FErrorRemark513ChosenNormalizedRepresentative
        (parameters.definition57ParametersAt i) (i.1 + 1) s
        definition511Class).1 := by
  let anchor := definition538PhysicalActualErrorNormalizedAnchor
    definition511Class support k
  let anchorExact : Definition57ExactFError
      (parameters.definition57ParametersAt i) (i.1 + 1) s :=
    ⟨anchor.representative.1, anchor.error.1⟩
  let chosen := definition511FErrorRemark513ChosenNormalizedRepresentative
    (parameters.definition57ParametersAt i) (i.1 + 1) s
    definition511Class
  have anchor_class_eq : definition511FErrorClass
      (parameters.definition57ParametersAt i) (i.1 + 1) s anchorExact =
        definition511Class := by
    simpa only [anchorExact,
      definition510Equation517PhysicalErrorRetainedClassToDefinition511FError_mk]
      using anchor.definition511_eq
  have chosen_class_eq : definition511FErrorClass
      (parameters.definition57ParametersAt i) (i.1 + 1) s chosen =
        definition511Class :=
    definition511FErrorClass_chosenNormalizedRepresentative
      (parameters.definition57ParametersAt i) (i.1 + 1) s
      definition511Class
  let equivalent : LabeledMoleculeEquivalent anchorExact.1 chosen.1 :=
    (definition511FErrorClass_eq_iff
      (parameters.definition57ParametersAt i) (i.1 + 1) s
      anchorExact chosen).mp (anchor_class_eq.trans chosen_class_eq.symm)
  exact Classical.choice equivalent

/-- The chosen representative and the canonical anchor have the same
complete physical label set, in the orientation required by the Remark-5.13
transport. -/
private theorem
    definition538PhysicalActualErrorNormalizedAnchorRepresentativeIso_labelSet_eq
    {s : ℕ} {parameters : Definition48Parameters}
    {i : Fin parameters.L}
    (definition511Class : Definition511FError
      (parameters.definition57ParametersAt i) (i.1 + 1) s)
    (support : Definition511FErrorPhysicalSupport
      (parameters.definition57ParametersAt i) (i.1 + 1) s
      definition511Class)
    (k : ℕ) :
    (definition511FErrorRemark513ChosenNormalizedRepresentative
        (parameters.definition57ParametersAt i) (i.1 + 1) s
        definition511Class).1.labels.labelSet =
      (definition538PhysicalActualErrorNormalizedAnchor
        definition511Class support k).representative.1.labels.labelSet :=
  (definition538PhysicalActualErrorNormalizedAnchorRepresentativeIso
      definition511Class support k)
    |>.labelSet_eq_of_remark513NormalizedLabelSet
      (definition538PhysicalActualErrorNormalizedAnchor_normalized
        definition511Class support k)
      (definition511FErrorChosenNormalizedRepresentative_normalized
        (parameters.definition57ParametersAt i) (i.1 + 1) s
        definition511Class)

/-- The physically aligned permutation transport from the canonical anchor
to the exact chosen Remark-5.13 orbit carrier.

This uses complete label matching along a Definition-3.3 molecule
isomorphism.  It does not use equality of permutation cardinalities. -/
noncomputable def
    definition538PhysicalActualErrorNormalizedPermutationTransport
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
          definition511Class).1 :=
  (definition538PhysicalActualErrorNormalizedAnchorRepresentativeIso
      definition511Class support k)
    |>.remark513NonrootLinePermutationEquiv
      (definition538PhysicalActualErrorNormalizedAnchorRepresentativeIso_labelSet_eq
        definition511Class support k)

/-- Corresponding relabeled representatives under the constructed transport
are physically label preserving.  This is the explicit bridge which makes
the transport valid for the nonconstant orbit of Remark 5.13. -/
noncomputable def
    definition538PhysicalActualErrorNormalizedPermutationTransport_relabeledPhysicalIso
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
    PhysicalLabeledMoleculeIso
      ((definition538PhysicalActualErrorNormalizedAnchor
        definition511Class support k).representative.1
          |>.relabelByNonrootPermutation permutation)
      ((definition511FErrorRemark513ChosenNormalizedRepresentative
        (parameters.definition57ParametersAt i) (i.1 + 1) s
        definition511Class).1.relabelByNonrootPermutation
          (definition538PhysicalActualErrorNormalizedPermutationTransport
            definition511Class support k permutation)) :=
  (definition538PhysicalActualErrorNormalizedAnchorRepresentativeIso
      definition511Class support k)
    |>.relabeledPhysicalIso
      (definition538PhysicalActualErrorNormalizedAnchorRepresentativeIso_labelSet_eq
        definition511Class support k) permutation

/-! ## Reduced integral residual -/

/-- The residual boundary after constructing the physically aligned
permutation transport.

Faithfulness remains the exact quotient-rigidity condition.  The second
field is the still-missing source-sector coordinate, measure, and Fubini
identity, indexed by the constructed transport itself. -/
structure Definition538PhysicalActualErrorAlignedSourceTailMarginalResidualBoundary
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
  /-- Distinct canonical-anchor permutations remain distinct in the strict
  physical retained quotient. -/
  faithful :
    (definition538PhysicalActualErrorNormalizedAnchor
      definition511Class support k).Faithful
  /-- The exact full-tail-to-iterated-tail integral identity indexed by the
  constructed physical permutation transport. -/
  source_integral_eq_actualTailMarginal_integral :
    ∀ permutation : NonrootLinePermutation
        (definition538PhysicalActualErrorNormalizedAnchor
          definition511Class support k).representative.1,
    let orbitPermutation :=
      definition538PhysicalActualErrorNormalizedPermutationTransport
        definition511Class support k permutation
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
  Definition538PhysicalActualErrorAlignedSourceTailMarginalResidualBoundary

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

/-- Fill the preceding canonical residual with the constructed physical
permutation transport. -/
noncomputable def toCanonicalResidualBoundary
    (residual :
      Definition538PhysicalActualErrorAlignedSourceTailMarginalResidualBoundary
        data i family sources sectors z definition511Class support k) :
    Definition538PhysicalActualErrorCanonicalSourceTailMarginalResidualBoundary
      data i family sources sectors z definition511Class support k where
  faithful := residual.faithful
  permutationTransport :=
    definition538PhysicalActualErrorNormalizedPermutationTransport
      definition511Class support k
  source_integral_eq_actualTailMarginal_integral :=
    residual.source_integral_eq_actualTailMarginal_integral

end
  Definition538PhysicalActualErrorAlignedSourceTailMarginalResidualBoundary

end

end Boltzmann.HardSphere
