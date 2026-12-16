module

public import Boltzmann.HardSphere.Proposition512Equation539PhysicalRegularFiniteSummabilityProvenance
public import Boltzmann.Molecule.Remark513OrbitTransport

/-!
# Canonical normalization transport for the regular paper-root support bridge

A realized regular placement anchor need not itself use the complete
one-based label set of Remark 5.13.  This module first replaces that anchor
by its canonical Remark-5.13 normalization.  Normalization leaves the
underlying molecule data definitionally unchanged, so it leaves the source
nonroot-permutation carrier unchanged.  The normalized anchor and the chosen
normalized representative belong to the same Definition-5.11 class.  An
exact Definition-3.3 molecule isomorphism between them, together with their
equal complete normalized label sets, therefore supplies the physical
label-matching permutation transport of `Remark513OrbitTransport`.

No equivalence is selected from equality of finite cardinalities.  The
additive constructor at the end uses this exact transport and the existing
finiteness of regular Definition-5.11 classes.  It removes only the indexing
choice and the flattened-target summability input.  The class-first source
and all four remaining physical or analytic groups stay explicit and
unchanged: supported placement equality, off-support target zero, Penrose
`tsum` compatibility, and permutationwise integral--`tsum` interchange.

In particular, this module proves no realized-support coverage, no
source-to-target Penrose-block identification, no placement integral
transport, and no new post-`L1` analytic interchange.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open Boltzmann.Molecule
open MeasureTheory

set_option maxHeartbeats 1000000
set_option maxRecDepth 10000

noncomputable section

/-! ## Canonical normalization transport for one regular anchor -/

private noncomputable def regularAnchorExact
    {parameters : Definition57Parameters} {ell s n : ℕ}
    {definition511Class : Definition511F parameters ell s}
    {subset : Definition537PhysicalRegularAdmissibleTailSubset n
      definition511Class}
    (anchor : Definition537PhysicalRegularTailPlacementAnchor
      definition511Class subset) :
    Definition57ExactF parameters ell s :=
  ⟨anchor.representative.1, anchor.regular.1⟩

private noncomputable def regularAnchorNormalized
    {parameters : Definition57Parameters} {ell s n : ℕ}
    {definition511Class : Definition511F parameters ell s}
    {subset : Definition537PhysicalRegularAdmissibleTailSubset n
      definition511Class}
    (anchor : Definition537PhysicalRegularTailPlacementAnchor
      definition511Class subset) :
    Definition57ExactF parameters ell s :=
  definition57ExactFRemark513NormalizedRepresentative parameters ell s
    (regularAnchorExact anchor)

private theorem regularAnchorExact_class_eq
    {parameters : Definition57Parameters} {ell s n : ℕ}
    {definition511Class : Definition511F parameters ell s}
    {subset : Definition537PhysicalRegularAdmissibleTailSubset n
      definition511Class}
    (anchor : Definition537PhysicalRegularTailPlacementAnchor
      definition511Class subset) :
    definition511FClass parameters ell s (regularAnchorExact anchor) =
      definition511Class := by
  simpa only [regularAnchorExact,
    definition510Equation517PhysicalRegularRetainedClassToDefinition511F_mk]
    using anchor.definition511_eq

private theorem regularAnchorNormalized_class_eq
    {parameters : Definition57Parameters} {ell s n : ℕ}
    {definition511Class : Definition511F parameters ell s}
    {subset : Definition537PhysicalRegularAdmissibleTailSubset n
      definition511Class}
    (anchor : Definition537PhysicalRegularTailPlacementAnchor
      definition511Class subset) :
    definition511FClass parameters ell s (regularAnchorNormalized anchor) =
      definition511Class := by
  rw [regularAnchorNormalized,
    definition511FClass_normalizedRepresentative]
  exact regularAnchorExact_class_eq anchor

private theorem regularChosenNormalized_normalized
    (parameters : Definition57Parameters) (ell s : ℕ)
    (definition511Class : Definition511F parameters ell s) :
    Remark513NormalizedLabelSet
      (definition511FRemark513ChosenNormalizedRepresentative parameters ell s
        definition511Class).1 := by
  unfold definition511FRemark513ChosenNormalizedRepresentative
  exact definition57ExactFRemark513NormalizedRepresentative_isNormalized
    parameters ell s (Quotient.out definition511Class)

private noncomputable def regularAnchorNormalizedRepresentativeIso
    {parameters : Definition57Parameters} {ell s n : ℕ}
    {definition511Class : Definition511F parameters ell s}
    {subset : Definition537PhysicalRegularAdmissibleTailSubset n
      definition511Class}
    (anchor : Definition537PhysicalRegularTailPlacementAnchor
      definition511Class subset) :
    LabeledMoleculeIso
      (regularAnchorNormalized anchor).1
      (definition511FRemark513ChosenNormalizedRepresentative parameters ell s
        definition511Class).1 := by
  let normalized := regularAnchorNormalized anchor
  let chosen := definition511FRemark513ChosenNormalizedRepresentative
    parameters ell s definition511Class
  have normalized_class_eq :
      definition511FClass parameters ell s normalized =
        definition511Class :=
    regularAnchorNormalized_class_eq anchor
  have chosen_class_eq :
      definition511FClass parameters ell s chosen = definition511Class :=
    definition511FClass_chosenNormalizedRepresentative parameters ell s
      definition511Class
  let equivalent : LabeledMoleculeEquivalent normalized.1 chosen.1 :=
    (definition511FClass_eq_iff parameters ell s normalized chosen).mp
      (normalized_class_eq.trans chosen_class_eq.symm)
  exact Classical.choice equivalent

private theorem regularAnchorNormalizedRepresentativeIso_labelSet_eq
    {parameters : Definition57Parameters} {ell s n : ℕ}
    {definition511Class : Definition511F parameters ell s}
    {subset : Definition537PhysicalRegularAdmissibleTailSubset n
      definition511Class}
    (anchor : Definition537PhysicalRegularTailPlacementAnchor
      definition511Class subset) :
    (definition511FRemark513ChosenNormalizedRepresentative parameters ell s
        definition511Class).1.labels.labelSet =
      (regularAnchorNormalized anchor).1.labels.labelSet :=
  (regularAnchorNormalizedRepresentativeIso anchor)
    |>.labelSet_eq_of_remark513NormalizedLabelSet
      (definition57ExactFRemark513NormalizedRepresentative_isNormalized
        parameters ell s (regularAnchorExact anchor))
      (regularChosenNormalized_normalized parameters ell s definition511Class)

/-- The exact physical-label-matching transport from the permutation carrier
of a regular placement anchor to the chosen normalized representative of its
Definition-5.11 class.

The source anchor is first normalized without changing its molecule data.
The transport is then induced by a Definition-3.3 isomorphism between the two
normalized representatives and equality of their complete physical-label
sets.  It is not obtained from equality of permutation cardinalities. -/
noncomputable def regularCanonicalNormalizationPermutationTransport
    {parameters : Definition57Parameters} {ell s n : ℕ}
    {definition511Class : Definition511F parameters ell s}
    {subset : Definition537PhysicalRegularAdmissibleTailSubset n
      definition511Class}
    (anchor : Definition537PhysicalRegularTailPlacementAnchor
      definition511Class subset) :
    NonrootLinePermutation anchor.representative.1 ≃
      NonrootLinePermutation
        (definition511FRemark513ChosenNormalizedRepresentative parameters ell s
          definition511Class).1 := by
  change NonrootLinePermutation (regularAnchorNormalized anchor).1 ≃ _
  exact (regularAnchorNormalizedRepresentativeIso anchor)
    |>.remark513NonrootLinePermutationEquiv
      (regularAnchorNormalizedRepresentativeIso_labelSet_eq anchor)

/-- Corresponding relabeled representatives are physically label preserving
after canonical normalization of the source anchor.  This private witness
records the semantic provenance of the public permutation transport. -/
private noncomputable def
    regularCanonicalNormalizationPermutationTransport_relabeledPhysicalIso
    {parameters : Definition57Parameters} {ell s n : ℕ}
    {definition511Class : Definition511F parameters ell s}
    {subset : Definition537PhysicalRegularAdmissibleTailSubset n
      definition511Class}
    (anchor : Definition537PhysicalRegularTailPlacementAnchor
      definition511Class subset)
    (sourcePermutation : NonrootLinePermutation anchor.representative.1) :
    PhysicalLabeledMoleculeIso
      ((regularAnchorNormalized anchor).1.relabelByNonrootPermutation
        sourcePermutation)
      ((definition511FRemark513ChosenNormalizedRepresentative parameters ell s
          definition511Class).1.relabelByNonrootPermutation
        (regularCanonicalNormalizationPermutationTransport anchor
          sourcePermutation)) := by
  exact (regularAnchorNormalizedRepresentativeIso anchor)
    |>.relabeledPhysicalIso
      (regularAnchorNormalizedRepresentativeIso_labelSet_eq anchor)
      sourcePermutation

/-! ## Additive support-bridge constructor -/

namespace Definition539PhysicalPaperRootRealizedRegularSupportBridgeBoundary

/-- Construct the support-aware regular paper-root bridge using the exact
canonical-normalization permutation transport and finite regular
Definition-5.11 classes.

The class-first source remains explicit.  The constructor also retains the
four unresolved physical or analytic groups verbatim: supported placement
equality, off-support target zero, Penrose `tsum` compatibility, and
permutationwise integral--`tsum` interchange.  It fills only the aligned
permutation transport and flattened-target summability fields. -/
noncomputable def of_canonicalNormalization_finiteClasses
    {d s : ℕ} {parameters : Definition48Parameters}
    {data : Definition48GrandCanonicalDynamics d parameters}
    {realBoundary : Definition48Equation535RealCorrelationBoundary data}
    {i : Fin parameters.L}
    {family : Definition512CurrentLayerGrandCanonicalPartialRealization data i}
    {sources : Definition536Equation517PhysicalAmbientSourceFamily
      (s := s) data i family}
    {z : PaperConfiguration d s}
    {penrose : Definition57CarrierExactPenroseFamily d (i.1 + 1)}
    (classFirst :
      Definition538PhysicalPaperRootRealizedRegularClassFirstBoundary
        data i family sources (paperConfigurationToConfiguration z))
    (supportedPlacementFullTail_eq_nonrootPhysical :
      ∀ definition511Class k
        (supported :
          Definition538PhysicalPaperRootRealizedRegularClassTailSupport sources
            definition511Class k)
        (sourcePermutation : NonrootLinePermutation
          (definition537PhysicalPaperRootRealizedRegularPlacementAnchor
            ((classFirst.localOrbit definition511Class k supported)
              |>.representative.2)).representative.1),
        definition537PhysicalPaperRootSupportedFactorizedRetainedPlacementIntegral
            data i family sources (paperConfigurationToConfiguration z)
            (definition538PhysicalPaperRootRegularNonrootCount
              definition511Class + k)
            (classFirst.penroseBlock
              (definition538PhysicalPaperRootRegularNonrootCount
                definition511Class + k))
            (classFirst.factorization
              (definition538PhysicalPaperRootRegularNonrootCount
                definition511Class + k))
            (classFirst.localOrbit definition511Class k supported
              |>.representative.1)
            ((classFirst.localOrbit definition511Class k supported
              |>.fullOrbit).permutationToRealizedPlacement sourcePermutation) =
          ∫ nonroot : Definition539RegularPostL1OrbitNonrootConfiguration
              (d := d) i definition511Class,
            definition539RegularPostL1OrbitUnweightedTailValue data i penrose
              definition511Class z
              (regularCanonicalNormalizationPermutationTransport
                (definition537PhysicalPaperRootRealizedRegularPlacementAnchor
                  ((classFirst.localOrbit definition511Class k supported)
                    |>.representative.2)) sourcePermutation)
              k nonroot ∂volume)
    (targetK_eq_zero_of_not_realizedSupport :
      ∀ definition511Class k,
        ¬ Definition538PhysicalPaperRootRealizedRegularClassTailSupport
            sources definition511Class k →
          definition539PhysicalPaperRootRealizedRegularTargetKTerm data
            i penrose z definition511Class k = 0)
    (penrose_tsum : ∀ definition511Class,
      Definition539RegularPostL1OrbitPenroseTsumCompatibility data realBoundary
        i penrose definition511Class z)
    (integralTsumBoundary : ∀ definition511Class permutation,
      Definition538IntegralTsumBoundary volume
        (fun k
          (nonroot : Definition539RegularPostL1OrbitNonrootConfiguration
            (d := d) i definition511Class) ↦
          definition539RegularPostL1OrbitTailSummand data i penrose
            definition511Class z permutation k nonroot)) :
    Definition539PhysicalPaperRootRealizedRegularSupportBridgeBoundary data
      realBoundary i family sources z penrose :=
  of_finiteClasses classFirst
    (fun definition511Class k supported ↦
      regularCanonicalNormalizationPermutationTransport
        (definition537PhysicalPaperRootRealizedRegularPlacementAnchor
          ((classFirst.localOrbit definition511Class k supported)
            |>.representative.2)))
    supportedPlacementFullTail_eq_nonrootPhysical
    targetK_eq_zero_of_not_realizedSupport penrose_tsum integralTsumBoundary

end Definition539PhysicalPaperRootRealizedRegularSupportBridgeBoundary

end

end Boltzmann.HardSphere
