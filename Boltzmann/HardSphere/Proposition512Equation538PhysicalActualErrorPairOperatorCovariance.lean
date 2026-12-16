module

public import Boltzmann.HardSphere.Proposition512Equation538PhysicalActualErrorNormalizationResidualProvenance
public import Boltzmann.HardSphere.Proposition512Equation538PhysicalRetainedComplementFiberCarrierRelabel

/-!
# Pair-operator covariance below actual-error normalization

This module derives the genuine discarded-complement-fiber reindexing from
the canonical normalization transport and the public strict physical
carrier-relabel API.  It then identifies the exact termwise premise sufficient
for the retained actual-error operator normalization boundary.

Termwise covariance of every strict error-pair operator is stronger than an
aggregate equality of retained operators, but it lies at the lower dependency
level where the individual equation-(5.26) operators are defined.  The
single-field boundary below records this covariance only as a sufficient
residual: this module does not prove the covariance itself.  In particular,
no aggregate equality is used to infer a termwise statement, and no
independent equivalence of discarded-complement fibers is assumed.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open Boltzmann.Molecule

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000

noncomputable section

private def definition538PairCovarianceNaturalRootFixedAmbientTailPermutation
    (s n : ℕ) (tailPermutation : Equiv.Perm (Fin n)) : Equiv.Perm ℕ :=
  Equiv.Perm.subtypeCongr
    (definition510Equation526OneBasedRootFixedAmbientTailPermutation
      s n tailPermutation)
    (Equiv.refl {label : ℕ // label ∉ Finset.Icc 1 (s + n)})

private theorem
    definition538PairCovarianceNaturalRootFixedAmbientTailPermutation_eq_public
    (s n : ℕ) (tailPermutation : Equiv.Perm (Fin n)) :
    definition538PairCovarianceNaturalRootFixedAmbientTailPermutation
        s n tailPermutation =
      definition510Equation526NaturalRootFixedAmbientTailPermutation
        s n tailPermutation := by
  rfl

private theorem definition538PairCovarianceNaturalRootFixedAmbientTailPermutation_root
    (s n : ℕ) (tailPermutation : Equiv.Perm (Fin n))
    {label : ℕ} (label_mem : label ∈ Finset.Icc 1 s) :
    definition510Equation526NaturalRootFixedAmbientTailPermutation
        s n tailPermutation label = label := by
  let root : Fin s := ⟨label - 1, by
    have bounds := Finset.mem_Icc.mp label_mem
    omega⟩
  let ambientLabel : Definition46ParticleLabel (s + n) := ⟨label, by
    have bounds := Finset.mem_Icc.mp label_mem
    simp only [Finset.mem_Icc]
    omega⟩
  have ambientLabel_eq :
      ambientLabel =
        (definition46ParticleLabelEquivFin (s + n)).symm
          (Fin.castAdd n root) := by
    apply Subtype.ext
    simp only [definition46ParticleLabelEquivFin_symm_apply,
      definition46FinToParticleLabel]
    change label = root.1 + 1
    simp only [root]
    have bounds := Finset.mem_Icc.mp label_mem
    omega
  rw [← definition538PairCovarianceNaturalRootFixedAmbientTailPermutation_eq_public]
  change definition538PairCovarianceNaturalRootFixedAmbientTailPermutation
    s n tailPermutation ambientLabel.1 = ambientLabel.1
  unfold definition538PairCovarianceNaturalRootFixedAmbientTailPermutation
  rw [Equiv.Perm.subtypeCongr.left_apply
    (definition510Equation526OneBasedRootFixedAmbientTailPermutation
      s n tailPermutation)
    (Equiv.refl {label : ℕ // label ∉ Finset.Icc 1 (s + n)})
    ambientLabel.2]
  exact (congrArg Subtype.val (by
    rw [ambientLabel_eq]
    change
      (definition46ParticleLabelEquivFin (s + n)).symm
          (definition510Equation526RootFixedAmbientTailPermutation
            s n tailPermutation
            (definition46ParticleLabelEquivFin (s + n)
              ((definition46ParticleLabelEquivFin (s + n)).symm
                (Fin.castAdd n root)))) =
        (definition46ParticleLabelEquivFin (s + n)).symm
          (Fin.castAdd n root)
    rw [(definition46ParticleLabelEquivFin (s + n)).apply_symm_apply,
      definition510Equation526RootFixedAmbientTailPermutation_castAdd])).trans rfl

private theorem definition538PairCovarianceNaturalRootFixedAmbientTailPermutation_tail
    (s n : ℕ) (tailPermutation : Equiv.Perm (Fin n)) (tail : Fin n) :
    definition510Equation526NaturalRootFixedAmbientTailPermutation
        s n tailPermutation (s + 1 + tail.1) =
      s + 1 + (tailPermutation tail).1 := by
  let ambientLabel : Definition46ParticleLabel (s + n) :=
    ⟨s + 1 + tail.1, by
      simp only [Finset.mem_Icc]
      omega⟩
  have ambientLabel_eq :
      ambientLabel =
        (definition46ParticleLabelEquivFin (s + n)).symm
          (Fin.natAdd s tail) := by
    apply Subtype.ext
    change s + 1 + tail.1 = (Fin.natAdd s tail).1 + 1
    rw [Fin.val_natAdd]
    omega
  rw [← definition538PairCovarianceNaturalRootFixedAmbientTailPermutation_eq_public]
  change definition538PairCovarianceNaturalRootFixedAmbientTailPermutation
    s n tailPermutation ambientLabel.1 = _
  unfold definition538PairCovarianceNaturalRootFixedAmbientTailPermutation
  rw [Equiv.Perm.subtypeCongr.left_apply
    (definition510Equation526OneBasedRootFixedAmbientTailPermutation
      s n tailPermutation)
    (Equiv.refl {label : ℕ // label ∉ Finset.Icc 1 (s + n)})
    ambientLabel.2]
  change
    ((definition510Equation526OneBasedRootFixedAmbientTailPermutation
      s n tailPermutation ambientLabel).1) = _
  rw [ambientLabel_eq]
  change
    ((definition46ParticleLabelEquivFin (s + n)).symm
      (definition510Equation526RootFixedAmbientTailPermutation
        s n tailPermutation
        (definition46ParticleLabelEquivFin (s + n)
          ((definition46ParticleLabelEquivFin (s + n)).symm
            (Fin.natAdd s tail))))).1 = _
  rw [(definition46ParticleLabelEquivFin (s + n)).apply_symm_apply,
    definition510Equation526RootFixedAmbientTailPermutation_natAdd]
  simp only [definition46ParticleLabelEquivFin_symm_apply,
    definition46FinToParticleLabel]
  rw [Fin.val_natAdd]
  omega

/-- The generated full-tail permutation sends the arbitrary strict retained
class to the canonical strict retained class selected by the same transport.
This is a quotient characterization derived from the normalization data, not
an additional alignment premise. -/
theorem definition538PhysicalActualErrorRetainedClassRelabel_eq_canonical
    {s : ℕ} {parameters : Definition48Parameters}
    {i : Fin parameters.L}
    (definition511Class : Definition511FError
      (parameters.definition57ParametersAt i) (i.1 + 1) s)
    (support : Definition511FErrorPhysicalSupport
      (parameters.definition57ParametersAt i) (i.1 + 1) s
      definition511Class)
    (k : ℕ)
    (subset : Definition537PhysicalErrorAdmissibleTailSubset
      (definition537Definition511FErrorParticleCount definition511Class - s + k)
      definition511Class)
    (placement : Definition537PhysicalErrorTailPlacementFiber subset) :
    let n := definition537Definition511FErrorParticleCount
      definition511Class - s + k
    let transport :=
      definition538PhysicalActualErrorCanonicalNormalizationTransport
        definition511Class support k subset placement
    definition510Equation517PhysicalErrorRetainedClassRelabelEquiv
        s n transport.2.1 placement.1.1 =
      ((definition538PhysicalActualErrorNormalizedAnchor
        definition511Class support k).permutationToFiber transport.1).1.1 := by
  dsimp only
  let n := definition537Definition511FErrorParticleCount
    definition511Class - s + k
  let transport :=
    definition538PhysicalActualErrorCanonicalNormalizationTransport
      definition511Class support k subset placement
  let sourceAnchor :=
    Definition537PhysicalErrorTailPlacementAnchor.ofFiber placement
  let targetAnchor :=
    definition538PhysicalActualErrorNormalizedAnchor
      definition511Class support k
  let sourceRepresentative :
      Definition510Equation517PhysicalErrorRetainedRepresentative
        (s + n) (i.1 + 1) s
        (parameters.definition57ParametersAt i) :=
    ⟨sourceAnchor.representative, sourceAnchor.error⟩
  let targetRepresentative :
      Definition510Equation517PhysicalErrorRetainedRepresentative
        (s + n) (i.1 + 1) s
        (parameters.definition57ParametersAt i) :=
    ⟨targetAnchor.relabeledRepresentative transport.1,
      targetAnchor.relabeledRepresentative_error transport.1⟩
  have labelMap : ∀ line,
      targetRepresentative.1.1.labels
          (transport.2.2.1.dataIso.incidenceIso.lineEquiv line) =
        definition510Equation526NaturalRootFixedAmbientTailPermutation
          s n transport.2.1 (sourceRepresentative.1.1.labels line) := by
    intro line
    by_cases line_root :
        sourceRepresentative.1.1.data.layers.IsRootLine line
    · have rootLabel_mem : sourceRepresentative.1.1.labels line ∈
          Finset.Icc 1 s := by
        rw [← definition57ExactFError_rootLabelSet_eq_Icc
          (parameters.definition57ParametersAt i) (i.1 + 1) s
          ⟨sourceRepresentative.1.1, sourceRepresentative.2.1⟩]
        exact (LineLabeling.mem_rootLabelSet
          sourceRepresentative.1.1.labels
          sourceRepresentative.1.1.data.layers
          (sourceRepresentative.1.1.labels line)).2
            ⟨line, line_root, rfl⟩
      rw [transport.2.2.1.rootLabel_map line line_root,
        definition538PairCovarianceNaturalRootFixedAmbientTailPermutation_root
          s n transport.2.1 rootLabel_mem]
    · have label_mem : sourceRepresentative.1.1.labels line ∈
          sourceRepresentative.1.1.labels.labelSet :=
        (sourceRepresentative.1.1.labels.mem_labelSet _).2 ⟨line, rfl⟩
      have label_bounds : sourceRepresentative.1.1.labels line ∈
          Finset.Icc 1 (s + n) :=
        sourceRepresentative.1.2.2 label_mem
      have label_not_rootSet : sourceRepresentative.1.1.labels line ∉
          sourceRepresentative.1.1.labels.rootLabelSet
            sourceRepresentative.1.1.data.layers := by
        intro label_root
        obtain ⟨rootLine, rootLine_root, label_eq⟩ :=
          (LineLabeling.mem_rootLabelSet
            sourceRepresentative.1.1.labels
            sourceRepresentative.1.1.data.layers
            (sourceRepresentative.1.1.labels line)).1 label_root
        have line_eq : rootLine = line :=
          sourceRepresentative.1.1.labels.injective label_eq
        exact line_root (line_eq ▸ rootLine_root)
      have label_after_root : s < sourceRepresentative.1.1.labels line := by
        by_contra not_after
        have label_le : sourceRepresentative.1.1.labels line ≤ s :=
          Nat.le_of_not_gt not_after
        apply label_not_rootSet
        rw [definition57ExactFError_rootLabelSet_eq_Icc
          (parameters.definition57ParametersAt i) (i.1 + 1) s
          ⟨sourceRepresentative.1.1, sourceRepresentative.2.1⟩]
        exact Finset.mem_Icc.mpr
          ⟨(Finset.mem_Icc.mp label_bounds).1, label_le⟩
      let tail : Fin n :=
        ⟨sourceRepresentative.1.1.labels line - (s + 1), by
          have upper := (Finset.mem_Icc.mp label_bounds).2
          omega⟩
      have label_eq : sourceRepresentative.1.1.labels line =
          s + 1 + tail.1 := by
        dsimp only [tail]
        omega
      calc
        targetRepresentative.1.1.labels
            (transport.2.2.1.dataIso.incidenceIso.lineEquiv line) =
            s + 1 + (transport.2.1 tail).1 := by
          exact transport.2.2.2.down.2 line tail label_eq
        _ = definition510Equation526NaturalRootFixedAmbientTailPermutation
              s n transport.2.1 (sourceRepresentative.1.1.labels line) := by
          rw [label_eq,
            definition538PairCovarianceNaturalRootFixedAmbientTailPermutation_tail]
  have characterized :=
    definition510Equation517PhysicalErrorRetainedClassRelabelEquiv_eq_of_component_label_map
      s n transport.2.1 sourceRepresentative targetRepresentative
      transport.2.2.1.dataIso labelMap
  have source_eq :
      (⟨definition510Equation517PhysicalRetainedClass sourceAnchor.representative,
          sourceAnchor.error⟩ :
        Definition510Equation517PhysicalErrorRetainedClass
          (s + n) (i.1 + 1) s
          (parameters.definition57ParametersAt i)) =
        placement.1.1 := by
    exact congrArg (fun fiber ↦ fiber.1.1)
      (Definition537PhysicalErrorTailPlacementAnchor.baseFiber_ofFiber placement)
  change
    definition510Equation517PhysicalErrorRetainedClassRelabelEquiv
        s n transport.2.1 placement.1.1 = _
  rw [← source_eq]
  exact characterized

/-- The genuine canonical-to-arbitrary discarded-complement reindex.  It is
the inverse of the public pair/fiber relabeling, with only the derived
retained-target equality used to align the dependent fiber type. -/
noncomputable def
    definition538PhysicalActualErrorCanonicalToPlacementComplementFiberEquiv
    {s : ℕ} {parameters : Definition48Parameters}
    {i : Fin parameters.L}
    (definition511Class : Definition511FError
      (parameters.definition57ParametersAt i) (i.1 + 1) s)
    (support : Definition511FErrorPhysicalSupport
      (parameters.definition57ParametersAt i) (i.1 + 1) s
      definition511Class)
    (k : ℕ)
    (subset : Definition537PhysicalErrorAdmissibleTailSubset
      (definition537Definition511FErrorParticleCount definition511Class - s + k)
      definition511Class)
    (placement : Definition537PhysicalErrorTailPlacementFiber subset) :
    let transport :=
      definition538PhysicalActualErrorCanonicalNormalizationTransport
        definition511Class support k subset placement
    let canonicalPlacement :=
      (definition538PhysicalActualErrorNormalizedAnchor
        definition511Class support k).permutationToFiber transport.1
    Definition510Equation517PhysicalErrorDiscardedComplementFiber
        canonicalPlacement.1.1 ≃
      Definition510Equation517PhysicalErrorDiscardedComplementFiber
        placement.1.1 := by
  dsimp only
  let n := definition537Definition511FErrorParticleCount
    definition511Class - s + k
  let transport :=
    definition538PhysicalActualErrorCanonicalNormalizationTransport
      definition511Class support k subset placement
  let target_eq :=
    definition538PhysicalActualErrorRetainedClassRelabel_eq_canonical
      definition511Class support k subset placement
  exact
    (Equiv.cast (congrArg
      Definition510Equation517PhysicalErrorDiscardedComplementFiber
      target_eq)).symm |>.trans
      (definition510Equation517PhysicalErrorDiscardedComplementFiberRelabelEquiv
        s n transport.2.1 placement.1.1).symm

/-- The sole mathematical seam below retained-operator normalization: every
strict canonical error-pair operator is conjugate to the corresponding
arbitrary error-pair operator under the carrier-derived genuine fiber
reindex.  The covariance itself is not proved here. -/
structure Definition538PhysicalActualErrorPairOperatorCovarianceBoundary
    {d s : ℕ} {parameters : Definition48Parameters}
    (data : Definition48GrandCanonicalDynamics d parameters)
    (i : Fin parameters.L)
    (family : Definition512CurrentLayerGrandCanonicalPartialRealization data i)
    (sources : Definition536Equation517PhysicalAmbientSourceFamily
      (s := s) data i family)
    (definition511Class : Definition511FError
      (parameters.definition57ParametersAt i) (i.1 + 1) s)
    (support : Definition511FErrorPhysicalSupport
      (parameters.definition57ParametersAt i) (i.1 + 1) s
      definition511Class)
    (k : ℕ)
    (subset : Definition537PhysicalErrorAdmissibleTailSubset
      (definition537Definition511FErrorParticleCount definition511Class - s + k)
      definition511Class)
    (placement : Definition537PhysicalErrorTailPlacementFiber subset) :
    Prop where
  pairOperator_conjugacy :
    let n := definition537Definition511FErrorParticleCount
      definition511Class - s + k
    let transport :=
      definition538PhysicalActualErrorCanonicalNormalizationTransport
        definition511Class support k subset placement
    let rootFixedAmbientPermutation : Equiv.Perm (Fin (s + n)) :=
      finSumFinEquiv.symm |>.trans
        ((Equiv.refl (Fin s)).sumCongr transport.2.1) |>.trans
        finSumFinEquiv
    let coordinate : Definition51FullConfiguration d (s + n) ≃
        Definition51FullConfiguration d (s + n) :=
      (definition51FullConfigurationEquiv d (s + n)).trans
        (((Boltzmann.Statistical.configurationRelabelMeasurableEquiv
          rootFixedAmbientPermutation).toEquiv).trans
            (definition51FullConfigurationEquiv d (s + n)).symm)
    let source := sources (s + n) (by omega)
    let canonicalPlacement :=
      (definition538PhysicalActualErrorNormalizedAnchor
        definition511Class support k).permutationToFiber transport.1
    let reindex :=
      definition538PhysicalActualErrorCanonicalToPlacementComplementFiberEquiv
        definition511Class support k subset placement
    ∀ fiber : Definition510Equation517PhysicalErrorDiscardedComplementFiber
        canonicalPlacement.1.1,
      definition57ConjugateLinearOperator coordinate
          (source.physicalErrorPairOperators fiber.1) =
        source.physicalErrorPairOperators (reindex fiber).1

/-- Exact `tsum_congr` followed by the carrier-derived equivalence's
`tsum_eq` lifts pairwise covariance to the retained actual-error operator.
The target normalization boundary is unchanged. -/
theorem
    Definition538PhysicalActualErrorPairOperatorCovarianceBoundary.toRetainedOperatorNormalizationConjugacyBoundary
    {d s : ℕ} {parameters : Definition48Parameters}
    {data : Definition48GrandCanonicalDynamics d parameters}
    {i : Fin parameters.L}
    {family : Definition512CurrentLayerGrandCanonicalPartialRealization data i}
    {sources : Definition536Equation517PhysicalAmbientSourceFamily
      (s := s) data i family}
    {definition511Class : Definition511FError
      (parameters.definition57ParametersAt i) (i.1 + 1) s}
    {support : Definition511FErrorPhysicalSupport
      (parameters.definition57ParametersAt i) (i.1 + 1) s
      definition511Class}
    {k : ℕ}
    {subset : Definition537PhysicalErrorAdmissibleTailSubset
      (definition537Definition511FErrorParticleCount definition511Class - s + k)
      definition511Class}
    {placement : Definition537PhysicalErrorTailPlacementFiber subset}
    (lower : Definition538PhysicalActualErrorPairOperatorCovarianceBoundary
      data i family sources definition511Class support k subset placement) :
    Definition538PhysicalActualErrorRetainedOperatorNormalizationConjugacyBoundary
      data i family sources definition511Class support k subset placement := by
  let n := definition537Definition511FErrorParticleCount
    definition511Class - s + k
  let transport :=
    definition538PhysicalActualErrorCanonicalNormalizationTransport
      definition511Class support k subset placement
  let rootFixedAmbientPermutation : Equiv.Perm (Fin (s + n)) :=
    finSumFinEquiv.symm |>.trans
      ((Equiv.refl (Fin s)).sumCongr transport.2.1) |>.trans
      finSumFinEquiv
  let coordinate : Definition51FullConfiguration d (s + n) ≃
      Definition51FullConfiguration d (s + n) :=
    (definition51FullConfigurationEquiv d (s + n)).trans
      (((Boltzmann.Statistical.configurationRelabelMeasurableEquiv
        rootFixedAmbientPermutation).toEquiv).trans
          (definition51FullConfigurationEquiv d (s + n)).symm)
  let source := sources (s + n) (by omega)
  let canonicalPlacement :=
    (definition538PhysicalActualErrorNormalizedAnchor
      definition511Class support k).permutationToFiber transport.1
  let reindex :=
    definition538PhysicalActualErrorCanonicalToPlacementComplementFiberEquiv
      definition511Class support k subset placement
  have pairConjugacy : ∀ fiber :
      Definition510Equation517PhysicalErrorDiscardedComplementFiber
        canonicalPlacement.1.1,
      definition57ConjugateLinearOperator coordinate
          (source.physicalErrorPairOperators fiber.1) =
        source.physicalErrorPairOperators (reindex fiber).1 := by
    exact lower.pairOperator_conjugacy
  constructor
  change definition57ConjugateLinearOperator coordinate
      (source.physicalRetainedActualErrorOperator canonicalPlacement.1.1) =
    source.physicalRetainedActualErrorOperator placement.1.1
  apply LinearMap.ext
  intro f
  funext output
  change
    (∑' fiber :
        Definition510Equation517PhysicalErrorDiscardedComplementFiber
          canonicalPlacement.1.1,
      source.physicalErrorPairOperators fiber.1
        (definition57PullbackFunction coordinate f)
        (coordinate.symm output)) =
      ∑' fiber :
        Definition510Equation517PhysicalErrorDiscardedComplementFiber
          placement.1.1,
      source.physicalErrorPairOperators fiber.1 f output
  calc
    _ = ∑' fiber :
          Definition510Equation517PhysicalErrorDiscardedComplementFiber
            canonicalPlacement.1.1,
        source.physicalErrorPairOperators (reindex fiber).1 f output := by
      apply tsum_congr
      intro fiber
      have evaluated := congrArg
        (fun operator : Definition57LinearOperator
            (Definition51FullConfiguration d (s + n)) ↦
          operator f output) (pairConjugacy fiber)
      simpa only [definition57ConjugateLinearOperator_apply] using evaluated
    _ = ∑' fiber :
          Definition510Equation517PhysicalErrorDiscardedComplementFiber
            placement.1.1,
        source.physicalErrorPairOperators fiber.1 f output := by
      exact reindex.tsum_eq
        (fun fiber ↦ source.physicalErrorPairOperators fiber.1 f output)

end

end Boltzmann.HardSphere
