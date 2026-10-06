module

public import Boltzmann.HardSphere.Proposition512Equation538PhysicalActualErrorFullTailNormalizationTransport
public import Boltzmann.HardSphere.Proposition512Equation533DensityCovariance

/-!
# Actual-error normalization residual provenance

For every honest physical actual-error placement, this module constructs an
explicit normalization transport to the canonical normalized anchor.  The
tail-subset equivalence follows physical nonroot labels through a
Definition-3.3 molecule isomorphism and is extended to the complete tail
carrier.  It is therefore an explicit equivalence bridge, not an equivalence
selected from equality of finite cardinalities.

The public transport records the canonical orbit permutation, the resulting
full-tail permutation, the Definition-3.3 placement isomorphism, exact
normalized-subset transport, and pointwise physical tail-label alignment.
The only remaining mathematical residual is then one retained actual-error
operator conjugacy equality along exactly that generated transport.

Given this conjugacy equality, permutation invariance of the preceding
positive sector and the positive/signed compatibility bridge imply invariance
of the preceding signed density.  Root-fixed configuration transport and the
append identity then give literal pointwise source-term covariance, hence the
existing full-tail normalization residual.

No aggregate source equality is converted into a termwise equality.  No
signed cancellation, cardinality-selected permutation, support-coverage
claim, or statement uniform over infinitely many tail offsets is used.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open Boltzmann.Molecule
open MeasureTheory

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000

noncomputable section

private noncomputable def definition538PhysicalActualErrorNormalizationPlacementToCanonicalIso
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
    LabeledMoleculeIso
      (Definition537PhysicalErrorTailPlacementAnchor.ofFiber
        placement).representative.1
      (definition538PhysicalActualErrorNormalizedAnchor
        definition511Class support k).representative.1 := by
  let sourceAnchor :=
    Definition537PhysicalErrorTailPlacementAnchor.ofFiber placement
  let targetAnchor := definition538PhysicalActualErrorNormalizedAnchor
    definition511Class support k
  let sourceExact : Definition57ExactFError
      (parameters.definition57ParametersAt i) (i.1 + 1) s :=
    ⟨sourceAnchor.representative.1, sourceAnchor.error.1⟩
  let targetExact : Definition57ExactFError
      (parameters.definition57ParametersAt i) (i.1 + 1) s :=
    ⟨targetAnchor.representative.1, targetAnchor.error.1⟩
  have source_class_eq : definition511FErrorClass
      (parameters.definition57ParametersAt i) (i.1 + 1) s sourceExact =
        definition511Class := by
    simpa only [sourceExact,
      definition510Equation517PhysicalErrorRetainedClassToDefinition511FError_mk]
      using sourceAnchor.definition511_eq
  have target_class_eq : definition511FErrorClass
      (parameters.definition57ParametersAt i) (i.1 + 1) s targetExact =
        definition511Class := by
    simpa only [targetExact,
      definition510Equation517PhysicalErrorRetainedClassToDefinition511FError_mk]
      using targetAnchor.definition511_eq
  exact Classical.choice
    ((definition511FErrorClass_eq_iff
      (parameters.definition57ParametersAt i) (i.1 + 1) s
      sourceExact targetExact).mp
        (source_class_eq.trans target_class_eq.symm))

/-! ## Tail subsets as exact physical nonroot-label carriers -/

private theorem definition538PhysicalActualErrorNormalizationAnchor_nonrootLabel_gt_rootCount
    {parameters : Definition57Parameters} {ell s n : ℕ}
    {definition511Class : Definition511FError parameters ell s}
    {subset : Definition537PhysicalErrorAdmissibleTailSubset n
      definition511Class}
    (anchor : Definition537PhysicalErrorTailPlacementAnchor
      definition511Class subset)
    (label : {label : ℕ // label ∈
      anchor.representative.1.labels.nonrootLabelSet
        anchor.representative.1.data.layers}) :
    s < label.1 := by
  obtain ⟨line, line_nonroot, line_label⟩ :=
    (anchor.representative.1.labels.mem_nonrootLabelSet
      anchor.representative.1.data.layers label.1).mp label.2
  by_contra not_after
  have label_le : label.1 ≤ s := Nat.le_of_not_gt not_after
  have label_pos : 1 ≤ label.1 := by
    have label_mem : label.1 ∈
        anchor.representative.1.labels.labelSet :=
      (anchor.representative.1.labels.mem_labelSet label.1).mpr
        ⟨line, line_label⟩
    exact (Finset.mem_Icc.mp (anchor.representative.2.2 label_mem)).1
  have root_mem : label.1 ∈
      anchor.representative.1.labels.rootLabelSet
        anchor.representative.1.data.layers := by
    rw [definition57ExactFError_rootLabelSet_eq_Icc parameters ell s
      ⟨anchor.representative.1, anchor.error.1⟩]
    exact Finset.mem_Icc.mpr ⟨label_pos, label_le⟩
  obtain ⟨rootLine, rootLine_root, rootLine_label⟩ :=
    (anchor.representative.1.labels.mem_rootLabelSet
      anchor.representative.1.data.layers label.1).mp root_mem
  have line_eq : line = rootLine :=
    anchor.representative.1.labels.injective
      (line_label.trans rootLine_label.symm)
  exact line_nonroot (line_eq ▸ rootLine_root)

private theorem definition538PhysicalActualErrorNormalizationAnchor_nonrootLabel_le_ambient
    {parameters : Definition57Parameters} {ell s n : ℕ}
    {definition511Class : Definition511FError parameters ell s}
    {subset : Definition537PhysicalErrorAdmissibleTailSubset n
      definition511Class}
    (anchor : Definition537PhysicalErrorTailPlacementAnchor
      definition511Class subset)
    (label : {label : ℕ // label ∈
      anchor.representative.1.labels.nonrootLabelSet
        anchor.representative.1.data.layers}) :
    label.1 ≤ s + n := by
  obtain ⟨line, _line_nonroot, line_label⟩ :=
    (anchor.representative.1.labels.mem_nonrootLabelSet
      anchor.representative.1.data.layers label.1).mp label.2
  have label_mem : label.1 ∈ anchor.representative.1.labels.labelSet :=
    (anchor.representative.1.labels.mem_labelSet label.1).mpr
      ⟨line, line_label⟩
  exact (Finset.mem_Icc.mp (anchor.representative.2.2 label_mem)).2

private noncomputable def definition538PhysicalActualErrorNormalizationAnchorTailSubsetEquivNonrootLabelSet
    {parameters : Definition57Parameters} {ell s n : ℕ}
    {definition511Class : Definition511FError parameters ell s}
    {subset : Definition537PhysicalErrorAdmissibleTailSubset n
      definition511Class}
    (anchor : Definition537PhysicalErrorTailPlacementAnchor
      definition511Class subset) :
    subset.1 ≃ {label : ℕ // label ∈
      anchor.representative.1.labels.nonrootLabelSet
        anchor.representative.1.data.layers} := by
  let toFun : subset.1 → {label : ℕ // label ∈
      anchor.representative.1.labels.nonrootLabelSet
        anchor.representative.1.data.layers} := fun index ↦ by
    have physical_mem : index.1 ∈
        definition537PhysicalNonrootTailSubset
          (definition510Equation517PhysicalRetainedClass
            anchor.representative) := by
      rw [anchor.tailSubset_eq]
      exact index.2
    have label_mem : s + 1 + index.1.1 ∈
        anchor.representative.1.labels.labelSet := by
      simpa only [definition537PhysicalRetainedLabelSet_mk] using
        (definition537_mem_physicalNonrootTailSubset_iff
          (definition510Equation517PhysicalRetainedClass
            anchor.representative) index.1).mp physical_mem
    have line_exists : ∃ line,
        anchor.representative.1.labels line = s + 1 + index.1.1 :=
      (anchor.representative.1.labels.mem_labelSet
        (s + 1 + index.1.1)).mp label_mem
    let line := Classical.choose line_exists
    have line_label : anchor.representative.1.labels line =
        s + 1 + index.1.1 := Classical.choose_spec line_exists
    have line_nonroot : ¬ anchor.representative.1.data.layers.IsRootLine
        line := by
      intro line_root
      have root_mem : s + 1 + index.1.1 ∈
          anchor.representative.1.labels.rootLabelSet
            anchor.representative.1.data.layers :=
        (anchor.representative.1.labels.mem_rootLabelSet
          anchor.representative.1.data.layers
          (s + 1 + index.1.1)).mpr ⟨line, line_root, line_label⟩
      rw [definition57ExactFError_rootLabelSet_eq_Icc parameters ell s
        ⟨anchor.representative.1, anchor.error.1⟩] at root_mem
      exact (not_le_of_gt (by omega : s < s + 1 + index.1.1))
        (Finset.mem_Icc.mp root_mem).2
    exact ⟨s + 1 + index.1.1,
      (anchor.representative.1.labels.mem_nonrootLabelSet
        anchor.representative.1.data.layers _).mpr
          ⟨line, line_nonroot, line_label⟩⟩
  let invFun : {label : ℕ // label ∈
      anchor.representative.1.labels.nonrootLabelSet
        anchor.representative.1.data.layers} → subset.1 := fun label ↦ by
    have after_root := definition538PhysicalActualErrorNormalizationAnchor_nonrootLabel_gt_rootCount
      anchor label
    have ambient_upper := definition538PhysicalActualErrorNormalizationAnchor_nonrootLabel_le_ambient
      anchor label
    let index : Fin n := ⟨label.1 - (s + 1), by omega⟩
    have index_label : s + 1 + index.1 = label.1 := by
      dsimp only [index]
      omega
    have label_mem : label.1 ∈ anchor.representative.1.labels.labelSet :=
      by
        obtain ⟨line, _line_nonroot, line_label⟩ :=
          (anchor.representative.1.labels.mem_nonrootLabelSet
            anchor.representative.1.data.layers label.1).mp label.2
        exact (anchor.representative.1.labels.mem_labelSet label.1).mpr
          ⟨line, line_label⟩
    have physical_mem : index ∈
        definition537PhysicalNonrootTailSubset
          (definition510Equation517PhysicalRetainedClass
            anchor.representative) := by
      apply (definition537_mem_physicalNonrootTailSubset_iff
        (definition510Equation517PhysicalRetainedClass
          anchor.representative) index).mpr
      simpa only [definition537PhysicalRetainedLabelSet_mk, index_label]
        using label_mem
    refine ⟨index, ?_⟩
    rw [← anchor.tailSubset_eq]
    exact physical_mem
  exact
    { toFun := toFun
      invFun := invFun
      left_inv := by
        intro index
        apply Subtype.ext
        apply Fin.ext
        dsimp only [toFun, invFun]
        omega
      right_inv := by
        intro label
        apply Subtype.ext
        dsimp only [toFun, invFun]
        have after_root := definition538PhysicalActualErrorNormalizationAnchor_nonrootLabel_gt_rootCount
          anchor label
        omega }

@[simp]
private theorem definition538PhysicalActualErrorNormalizationAnchorTailSubsetEquivNonrootLabelSet_apply_val
    {parameters : Definition57Parameters} {ell s n : ℕ}
    {definition511Class : Definition511FError parameters ell s}
    {subset : Definition537PhysicalErrorAdmissibleTailSubset n
      definition511Class}
    (anchor : Definition537PhysicalErrorTailPlacementAnchor
      definition511Class subset)
    (index : subset.1) :
    (definition538PhysicalActualErrorNormalizationAnchorTailSubsetEquivNonrootLabelSet anchor index).1 =
      s + 1 + index.1.1 :=
  rfl

/-! ## Non-cardinal ambient tail permutation -/

private noncomputable def definition538PhysicalActualErrorNormalizationPlacementTailSubsetEquiv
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
    subset.1 ≃
      (definition537PhysicalActualErrorNormalizedAdmissibleTailSubset
        (definition537Definition511FErrorParticleCount definition511Class - s + k)
        definition511Class (by omega)).1 := by
  let sourceAnchor :=
    Definition537PhysicalErrorTailPlacementAnchor.ofFiber placement
  let targetAnchor := definition538PhysicalActualErrorNormalizedAnchor
    definition511Class support k
  let placementIso := definition538PhysicalActualErrorNormalizationPlacementToCanonicalIso
    definition511Class support k subset placement
  exact
    (definition538PhysicalActualErrorNormalizationAnchorTailSubsetEquivNonrootLabelSet sourceAnchor).trans
      ((nonrootLineEquivNonrootLabelSet sourceAnchor.representative.1).symm.trans
        (placementIso.dataIso.nonrootLineEquiv.trans
          (nonrootLineEquivNonrootLabelSet targetAnchor.representative.1))) |>.trans
      (definition538PhysicalActualErrorNormalizationAnchorTailSubsetEquivNonrootLabelSet targetAnchor).symm

private noncomputable def definition538PhysicalActualErrorNormalizationPlacementAmbientTailPermutation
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
    Equiv.Perm (Fin
      (definition537Definition511FErrorParticleCount definition511Class - s + k)) :=
  (definition538PhysicalActualErrorNormalizationPlacementTailSubsetEquiv
    definition511Class support k subset placement).extendSubtype

private theorem definition538PhysicalActualErrorNormalizationPlacementAmbientTailPermutation_map_eq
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
    subset.1.map
        (definition538PhysicalActualErrorNormalizationPlacementAmbientTailPermutation definition511Class
          support k subset placement).toEmbedding =
      (definition537PhysicalActualErrorNormalizedAdmissibleTailSubset
        (definition537Definition511FErrorParticleCount definition511Class - s + k)
        definition511Class (by omega)).1 := by
  let equivalence := definition538PhysicalActualErrorNormalizationPlacementTailSubsetEquiv
    definition511Class support k subset placement
  ext target
  constructor
  · intro target_mem
    rw [Finset.mem_map] at target_mem
    obtain ⟨source, source_mem, rfl⟩ := target_mem
    exact Equiv.extendSubtype_mem equivalence source source_mem
  · intro target_mem
    let targetSubtype :
        (definition537PhysicalActualErrorNormalizedAdmissibleTailSubset
          (definition537Definition511FErrorParticleCount
            definition511Class - s + k)
          definition511Class (by omega)).1 := ⟨target, target_mem⟩
    let sourceSubtype : subset.1 := equivalence.symm targetSubtype
    rw [Finset.mem_map]
    refine ⟨sourceSubtype.1, sourceSubtype.2, ?_⟩
    change equivalence.extendSubtype sourceSubtype.1 = target
    rw [Equiv.extendSubtype_apply_of_mem equivalence
      sourceSubtype.1 sourceSubtype.2]
    exact congrArg Subtype.val (equivalence.apply_symm_apply targetSubtype)

/-! ## Pointwise physical placement alignment -/

private theorem definition538PhysicalActualErrorNormalizationPlacementTailSubsetEquiv_label_map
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
    (placement : Definition537PhysicalErrorTailPlacementFiber subset)
    (line : (Definition537PhysicalErrorTailPlacementAnchor.ofFiber
      placement).representative.1.data.incidence.Line)
    (tail : Fin
      (definition537Definition511FErrorParticleCount definition511Class - s + k))
    (line_label :
      (Definition537PhysicalErrorTailPlacementAnchor.ofFiber
        placement).representative.1.labels line = s + 1 + tail.1) :
    let placementIso := definition538PhysicalActualErrorNormalizationPlacementToCanonicalIso
      definition511Class support k subset placement
    let equivalence := definition538PhysicalActualErrorNormalizationPlacementTailSubsetEquiv
      definition511Class support k subset placement
    (definition538PhysicalActualErrorNormalizedAnchor
        definition511Class support k).representative.1.labels
        (placementIso.dataIso.incidenceIso.lineEquiv line) =
      s + 1 + (equivalence ⟨tail, by
        let sourceAnchor :=
          Definition537PhysicalErrorTailPlacementAnchor.ofFiber placement
        have label_mem : s + 1 + tail.1 ∈
            sourceAnchor.representative.1.labels.labelSet :=
          (sourceAnchor.representative.1.labels.mem_labelSet _).mpr
            ⟨line, line_label⟩
        have physical_mem : tail ∈
            definition537PhysicalNonrootTailSubset
              (definition510Equation517PhysicalRetainedClass
                sourceAnchor.representative) := by
          apply (definition537_mem_physicalNonrootTailSubset_iff
            (definition510Equation517PhysicalRetainedClass
              sourceAnchor.representative) tail).mpr
          simpa only [definition537PhysicalRetainedLabelSet_mk] using label_mem
        rw [← sourceAnchor.tailSubset_eq]
        exact physical_mem⟩).1 := by
  dsimp only
  let sourceAnchor :=
    Definition537PhysicalErrorTailPlacementAnchor.ofFiber placement
  let targetAnchor := definition538PhysicalActualErrorNormalizedAnchor
    definition511Class support k
  let placementIso := definition538PhysicalActualErrorNormalizationPlacementToCanonicalIso
    definition511Class support k subset placement
  let equivalence := definition538PhysicalActualErrorNormalizationPlacementTailSubsetEquiv
    definition511Class support k subset placement
  have label_mem : s + 1 + tail.1 ∈
      sourceAnchor.representative.1.labels.labelSet :=
    (sourceAnchor.representative.1.labels.mem_labelSet _).mpr
      ⟨line, line_label⟩
  have physical_mem : tail ∈
      definition537PhysicalNonrootTailSubset
        (definition510Equation517PhysicalRetainedClass
          sourceAnchor.representative) := by
    apply (definition537_mem_physicalNonrootTailSubset_iff
      (definition510Equation517PhysicalRetainedClass
        sourceAnchor.representative) tail).mpr
    simpa only [definition537PhysicalRetainedLabelSet_mk] using label_mem
  have tail_mem : tail ∈ subset.1 := by
    rw [← sourceAnchor.tailSubset_eq]
    exact physical_mem
  have line_nonroot : ¬ sourceAnchor.representative.1.data.layers.IsRootLine
      line := by
    intro line_root
    have root_mem : s + 1 + tail.1 ∈
        sourceAnchor.representative.1.labels.rootLabelSet
          sourceAnchor.representative.1.data.layers :=
      (sourceAnchor.representative.1.labels.mem_rootLabelSet
        sourceAnchor.representative.1.data.layers _).mpr
          ⟨line, line_root, line_label⟩
    rw [definition57ExactFError_rootLabelSet_eq_Icc
      (parameters.definition57ParametersAt i) (i.1 + 1) s
      ⟨sourceAnchor.representative.1, sourceAnchor.error.1⟩] at root_mem
    exact (not_le_of_gt (by omega : s < s + 1 + tail.1))
      (Finset.mem_Icc.mp root_mem).2
  let sourceNonroot : NonrootLine sourceAnchor.representative.1.data.layers :=
    ⟨line, line_nonroot⟩
  have source_label_eq :
      definition538PhysicalActualErrorNormalizationAnchorTailSubsetEquivNonrootLabelSet sourceAnchor
          ⟨tail, tail_mem⟩ =
        nonrootLineEquivNonrootLabelSet sourceAnchor.representative.1
          sourceNonroot := by
    apply Subtype.ext
    rw [definition538PhysicalActualErrorNormalizationAnchorTailSubsetEquivNonrootLabelSet_apply_val,
      nonrootLineEquivNonrootLabelSet_apply_val]
    exact line_label.symm
  calc
    targetAnchor.representative.1.labels
        (placementIso.dataIso.incidenceIso.lineEquiv line) =
        (nonrootLineEquivNonrootLabelSet targetAnchor.representative.1
          (placementIso.dataIso.nonrootLineEquiv sourceNonroot)).1 := rfl
    _ = (definition538PhysicalActualErrorNormalizationAnchorTailSubsetEquivNonrootLabelSet targetAnchor
          (equivalence ⟨tail, tail_mem⟩)).1 := by
      congr 1
      simp only [equivalence, definition538PhysicalActualErrorNormalizationPlacementTailSubsetEquiv,
        Equiv.trans_apply]
      rw [source_label_eq]
      rw [(nonrootLineEquivNonrootLabelSet
          sourceAnchor.representative.1).symm_apply_apply,
        (definition538PhysicalActualErrorNormalizationAnchorTailSubsetEquivNonrootLabelSet
          targetAnchor).apply_symm_apply]
    _ = s + 1 + (equivalence ⟨tail, tail_mem⟩).1 :=
      definition538PhysicalActualErrorNormalizationAnchorTailSubsetEquivNonrootLabelSet_apply_val
        targetAnchor (equivalence ⟨tail, tail_mem⟩)

private noncomputable def definition538PhysicalActualErrorNormalizationPlacementIsoToIdentityCanonical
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
    LabeledMoleculeIso
      (Definition537PhysicalErrorTailPlacementAnchor.ofFiber
        placement).representative.1
      ((definition538PhysicalActualErrorNormalizedAnchor
        definition511Class support k).relabeledRepresentative
          (1 : NonrootLinePermutation
            (definition538PhysicalActualErrorNormalizedAnchor
              definition511Class support k).representative.1)).1 := by
  simpa using definition538PhysicalActualErrorNormalizationPlacementToCanonicalIso
    definition511Class support k subset placement

private theorem definition538PhysicalActualErrorNormalizationPlacement_tail_label_map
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
    ∀ (line : (Definition537PhysicalErrorTailPlacementAnchor.ofFiber
        placement).representative.1.data.incidence.Line)
      (tail : Fin
        (definition537Definition511FErrorParticleCount
          definition511Class - s + k)),
      (Definition537PhysicalErrorTailPlacementAnchor.ofFiber
          placement).representative.1.labels line = s + 1 + tail.1 →
        ((definition538PhysicalActualErrorNormalizedAnchor
            definition511Class support k).relabeledRepresentative
              (1 : NonrootLinePermutation
                (definition538PhysicalActualErrorNormalizedAnchor
                  definition511Class support k).representative.1)).1.labels
            ((definition538PhysicalActualErrorNormalizationPlacementIsoToIdentityCanonical
              definition511Class support k subset placement).dataIso.incidenceIso.lineEquiv
                line) =
          s + 1 + (definition538PhysicalActualErrorNormalizationPlacementAmbientTailPermutation
            definition511Class support k subset placement tail).1 := by
  intro line tail line_label
  let sourceAnchor :=
    Definition537PhysicalErrorTailPlacementAnchor.ofFiber placement
  have label_mem : s + 1 + tail.1 ∈
      sourceAnchor.representative.1.labels.labelSet :=
    (sourceAnchor.representative.1.labels.mem_labelSet _).mpr
      ⟨line, line_label⟩
  have physical_mem : tail ∈
      definition537PhysicalNonrootTailSubset
        (definition510Equation517PhysicalRetainedClass
          sourceAnchor.representative) := by
    apply (definition537_mem_physicalNonrootTailSubset_iff
      (definition510Equation517PhysicalRetainedClass
        sourceAnchor.representative) tail).mpr
    simpa only [definition537PhysicalRetainedLabelSet_mk] using label_mem
  have tail_mem : tail ∈ subset.1 := by
    rw [← sourceAnchor.tailSubset_eq]
    exact physical_mem
  have transported := definition538PhysicalActualErrorNormalizationPlacementTailSubsetEquiv_label_map
    definition511Class support k subset placement line tail line_label
  change
    (definition538PhysicalActualErrorNormalizedAnchor
        definition511Class support k).representative.1.labels
        ((definition538PhysicalActualErrorNormalizationPlacementToCanonicalIso definition511Class support k
          subset placement).dataIso.incidenceIso.lineEquiv line) = _
  unfold definition538PhysicalActualErrorNormalizationPlacementAmbientTailPermutation
  rw [Equiv.extendSubtype_apply_of_mem
    (definition538PhysicalActualErrorNormalizationPlacementTailSubsetEquiv
      definition511Class support k subset placement) tail tail_mem]
  exact transported

/-! ## Root-fixed ambient coordinate transport -/

/-- Extend a supplied permutation of the complete tail carrier by the
identity on the paper-root carrier.  Unlike the older fixed-cardinality
normalization helper, this construction makes no cardinality-based choice. -/
private def definition538PhysicalActualErrorNormalizationRootFixedAmbientTailPermutation
    (s n : ℕ) (permutation : Equiv.Perm (Fin n)) :
    Equiv.Perm (Fin (s + n)) :=
  finSumFinEquiv.symm |>.trans
    ((Equiv.refl (Fin s)).sumCongr permutation) |>.trans
    finSumFinEquiv

@[simp]
private theorem definition538PhysicalActualErrorNormalizationRootFixedAmbientTailPermutation_castAdd
    (s n : ℕ) (permutation : Equiv.Perm (Fin n)) (root : Fin s) :
    definition538PhysicalActualErrorNormalizationRootFixedAmbientTailPermutation s n permutation
        (Fin.castAdd n root) =
      Fin.castAdd n root := by
  simp [definition538PhysicalActualErrorNormalizationRootFixedAmbientTailPermutation]

@[simp]
private theorem definition538PhysicalActualErrorNormalizationRootFixedAmbientTailPermutation_natAdd
    (s n : ℕ) (permutation : Equiv.Perm (Fin n)) (tail : Fin n) :
    definition538PhysicalActualErrorNormalizationRootFixedAmbientTailPermutation s n permutation
        (Fin.natAdd s tail) =
      Fin.natAdd s (permutation tail) := by
  simp [definition538PhysicalActualErrorNormalizationRootFixedAmbientTailPermutation]

/-- Appending a relabeled complete tail is exactly full-coordinate
relabeling by the supplied root-fixed extension. -/
private theorem definition538PhysicalActualErrorNormalization_appendConfiguration_relabelTail
    {d s n : ℕ} (permutation : Equiv.Perm (Fin n))
    (z : Boltzmann.Configuration d s)
    (tail : Boltzmann.Configuration d n) :
    Boltzmann.Statistical.appendConfiguration z
        (Boltzmann.Statistical.relabelConfiguration permutation tail) =
      Boltzmann.Statistical.relabelConfiguration
        (definition538PhysicalActualErrorNormalizationRootFixedAmbientTailPermutation s n permutation)
        (Boltzmann.Statistical.appendConfiguration z tail) := by
  funext index
  refine Fin.addCases ?_ ?_ index
  · intro root
    simp
  · intro tailIndex
    simp

/-- The supplied root-fixed zero-based permutation conjugated to the
paper's literal one-based full-configuration carrier. -/
private def definition538PhysicalActualErrorNormalizationFullRootFixedTailConfigurationEquiv
    (d s n : ℕ) (permutation : Equiv.Perm (Fin n)) :
    Definition51FullConfiguration d (s + n) ≃
      Definition51FullConfiguration d (s + n) :=
  (definition51FullConfigurationEquiv d (s + n)).trans
    (((Boltzmann.Statistical.configurationRelabelMeasurableEquiv
      (definition538PhysicalActualErrorNormalizationRootFixedAmbientTailPermutation
        s n permutation)).toEquiv).trans
        (definition51FullConfigurationEquiv d (s + n)).symm)

private theorem definition538PhysicalActualErrorNormalizationFullRootFixedTailConfigurationEquiv_apply
    {d s n : ℕ} (permutation : Equiv.Perm (Fin n))
    (output : Definition51FullConfiguration d (s + n)) :
    definition51FullConfigurationEquiv d (s + n)
        (definition538PhysicalActualErrorNormalizationFullRootFixedTailConfigurationEquiv
          d s n permutation output) =
      Boltzmann.Statistical.relabelConfiguration
        (definition538PhysicalActualErrorNormalizationRootFixedAmbientTailPermutation s n permutation)
        (definition51FullConfigurationEquiv d (s + n) output) := by
  exact Boltzmann.Statistical.configurationRelabelMeasurableEquiv_apply
    (definition538PhysicalActualErrorNormalizationRootFixedAmbientTailPermutation
      s n permutation)
    (definition51FullConfigurationEquiv d (s + n) output)

/-- On an appended paper-root/full-tail configuration, the literal
one-based carrier equivalence acts by the supplied tail relabeling and
leaves the root block unchanged. -/
private theorem definition538PhysicalActualErrorNormalizationFullRootFixedTailConfigurationEquiv_append
    {d s n : ℕ} (permutation : Equiv.Perm (Fin n))
    (z : Boltzmann.Configuration d s)
    (tail : Boltzmann.Configuration d n) :
    definition538PhysicalActualErrorNormalizationFullRootFixedTailConfigurationEquiv d s n permutation
        ((definition51FullConfigurationEquiv d (s + n)).symm
          (Boltzmann.Statistical.appendConfiguration z tail)) =
      (definition51FullConfigurationEquiv d (s + n)).symm
        (Boltzmann.Statistical.appendConfiguration z
          (Boltzmann.Statistical.relabelConfiguration permutation tail)) := by
  apply (definition51FullConfigurationEquiv d (s + n)).injective
  rw [definition538PhysicalActualErrorNormalizationFullRootFixedTailConfigurationEquiv_apply]
  simp only [Equiv.apply_symm_apply]
  exact (definition538PhysicalActualErrorNormalization_appendConfiguration_relabelTail permutation z tail).symm

/-! ## Previous signed-density covariance -/

/-- Positive-sector permutation invariance and the exact positive/signed
compatibility imply pointwise permutation invariance of the previous signed
sector density on the literal one-based carrier. -/
private theorem definition538PhysicalActualErrorNormalizationPreviousSignedSectorDensity_permutationInvariant
    {d : ℕ} {parameters : Definition48Parameters}
    (data : Definition48GrandCanonicalDynamics d parameters)
    (i : Fin parameters.L)
    (sectorInvariant :
      Definition533PreviousTruncatedSectorPermutationInvariant data i)
    (compatibility : Definition48GrandCanonicalPositiveSignedCompatibility
      data)
    (N : ℕ) (permutation : Equiv.Perm (Fin N))
    (output : Definition51FullConfiguration d N) :
    definition536PreviousSignedSectorDensity data i N
        ((definition51FullConfigurationEquiv d N).symm
          (Boltzmann.Statistical.relabelConfiguration permutation
            (definition51FullConfigurationEquiv d N output))) =
      definition536PreviousSignedSectorDensity data i N output := by
  simp only [definition536PreviousSignedSectorDensity_apply,
    Equiv.apply_symm_apply]
  rw [((compatibility.sectorCompatibility N).truncated_pointwise
      (definition48PreviousLayerOfFin i)
      (Boltzmann.Statistical.relabelConfiguration permutation
        (definition51FullConfigurationEquiv d N output))).2,
    ((compatibility.sectorCompatibility N).truncated_pointwise
      (definition48PreviousLayerOfFin i)
      (definition51FullConfigurationEquiv d N output)).2]
  exact congrArg ENNReal.toReal
    (sectorInvariant N permutation
      (definition51FullConfigurationEquiv d N output))

/-- Consequently, the previous signed density is fixed by pullback along
the exact root-fixed one-based carrier equivalence generated by any supplied
tail permutation. -/
private theorem definition538PhysicalActualErrorNormalizationPreviousSignedSectorDensity_pullback_rootFixedTail
    {d s n : ℕ} {parameters : Definition48Parameters}
    (data : Definition48GrandCanonicalDynamics d parameters)
    (i : Fin parameters.L)
    (sectorInvariant :
      Definition533PreviousTruncatedSectorPermutationInvariant data i)
    (compatibility : Definition48GrandCanonicalPositiveSignedCompatibility
      data)
    (permutation : Equiv.Perm (Fin n)) :
    definition57PullbackFunction
        (definition538PhysicalActualErrorNormalizationFullRootFixedTailConfigurationEquiv
          d s n permutation)
        (definition536PreviousSignedSectorDensity data i (s + n)) =
      definition536PreviousSignedSectorDensity data i (s + n) := by
  funext output
  have coordinate_eq :
      definition538PhysicalActualErrorNormalizationFullRootFixedTailConfigurationEquiv
          d s n permutation output =
        (definition51FullConfigurationEquiv d (s + n)).symm
          (Boltzmann.Statistical.relabelConfiguration
            (definition538PhysicalActualErrorNormalizationRootFixedAmbientTailPermutation
              s n permutation)
            (definition51FullConfigurationEquiv d (s + n) output)) := by
    apply (definition51FullConfigurationEquiv d (s + n)).injective
    rw [definition538PhysicalActualErrorNormalizationFullRootFixedTailConfigurationEquiv_apply]
    exact (definition51FullConfigurationEquiv d (s + n)).apply_symm_apply _ |>.symm
  change definition536PreviousSignedSectorDensity data i (s + n)
      (definition538PhysicalActualErrorNormalizationFullRootFixedTailConfigurationEquiv
        d s n permutation output) = _
  rw [coordinate_eq]
  exact definition538PhysicalActualErrorNormalizationPreviousSignedSectorDensity_permutationInvariant
    data i sectorInvariant compatibility (s + n)
      (definition538PhysicalActualErrorNormalizationRootFixedAmbientTailPermutation s n permutation) output

/-! ## Canonical explicit normalization transport -/

/-- The exact canonical normalization transport generated from one honest
actual-error placement.

The dependent sigma records, in order, the canonical orbit permutation, the
explicit permutation of the complete full-tail carrier, the Definition-3.3
placement isomorphism, normalized-subset transport, and the pointwise
physical tail-label law.  The full-tail permutation is constructed by
following nonroot labels through the placement isomorphism and extending the
resulting subtype equivalence.  No finite-cardinality equivalence is used. -/
noncomputable def
    definition538PhysicalActualErrorCanonicalNormalizationTransport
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
    Σ canonicalPermutation : NonrootLinePermutation
        (definition538PhysicalActualErrorNormalizedAnchor
          definition511Class support k).representative.1,
      Σ ambientTailPermutation : Equiv.Perm (Fin n),
        Σ placementIso : LabeledMoleculeIso
            (Definition537PhysicalErrorTailPlacementAnchor.ofFiber
              placement).representative.1
            ((definition538PhysicalActualErrorNormalizedAnchor
              definition511Class support k).relabeledRepresentative
                canonicalPermutation).1,
          PLift
            ((subset.1.map ambientTailPermutation.toEmbedding =
                (definition537PhysicalActualErrorNormalizedAdmissibleTailSubset
                  n definition511Class (by omega)).1) ∧
              (∀ (line : (Definition537PhysicalErrorTailPlacementAnchor.ofFiber
                    placement).representative.1.data.incidence.Line)
                  (tail : Fin n),
                (Definition537PhysicalErrorTailPlacementAnchor.ofFiber
                    placement).representative.1.labels line =
                      s + 1 + tail.1 →
                  ((definition538PhysicalActualErrorNormalizedAnchor
                      definition511Class support k).relabeledRepresentative
                        canonicalPermutation).1.labels
                      (placementIso.dataIso.incidenceIso.lineEquiv line) =
                    s + 1 + (ambientTailPermutation tail).1)) := by
  let ambientTailPermutation :=
    definition538PhysicalActualErrorNormalizationPlacementAmbientTailPermutation
      definition511Class support k subset placement
  let placementIso :=
    definition538PhysicalActualErrorNormalizationPlacementIsoToIdentityCanonical
      definition511Class support k subset placement
  exact ⟨1, ambientTailPermutation, placementIso, ⟨
    definition538PhysicalActualErrorNormalizationPlacementAmbientTailPermutation_map_eq
      definition511Class support k subset placement,
    definition538PhysicalActualErrorNormalizationPlacement_tail_label_map
      definition511Class support k subset placement⟩⟩

/-! ## The sole retained-operator residual -/

/-- The sole mathematical residual after the canonical non-cardinal
normalization transport has been generated.

The field is operator conjugacy along exactly
`definition538PhysicalActualErrorCanonicalNormalizationTransport`; it does
not quantify over arbitrary aligned permutations or molecule isomorphisms.
The root-fixed ambient permutation and the literal one-based coordinate
equivalence are expanded using public configuration APIs, so this public
signature contains no private implementation name. -/
structure
    Definition538PhysicalActualErrorRetainedOperatorNormalizationConjugacyBoundary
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
  retainedOperator_conjugacy :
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
    definition57ConjugateLinearOperator coordinate
        ((sources (s + n) (by omega)).physicalRetainedActualErrorOperator
          ((definition538PhysicalActualErrorNormalizedAnchor
            definition511Class support k).permutationToFiber
              transport.1).1.1) =
      (sources (s + n) (by omega)).physicalRetainedActualErrorOperator
        placement.1.1

namespace
  Definition538PhysicalActualErrorRetainedOperatorNormalizationConjugacyBoundary

/-- Convert the exact retained-operator conjugacy residual into the existing
full-tail normalization residual.

The preceding signed density is invariant by the explicit sector symmetry
and positive/signed compatibility inputs.  The root-fixed configuration
equivalence and append identity then turn operator conjugacy into pointwise
source-term covariance. -/
noncomputable def toFullTailNormalizationResidualBoundary
    {d s : ℕ} {parameters : Definition48Parameters}
    {data : Definition48GrandCanonicalDynamics d parameters}
    {i : Fin parameters.L}
    {family : Definition512CurrentLayerGrandCanonicalPartialRealization data i}
    {sources : Definition536Equation517PhysicalAmbientSourceFamily
      (s := s) data i family}
    {z : PaperConfiguration d s}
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
    (boundary :
      Definition538PhysicalActualErrorRetainedOperatorNormalizationConjugacyBoundary
        data i family sources definition511Class support k subset placement)
    (sectorInvariant :
      Definition533PreviousTruncatedSectorPermutationInvariant data i)
    (compatibility : Definition48GrandCanonicalPositiveSignedCompatibility
      data) :
    Definition538PhysicalActualErrorFullTailNormalizationResidualBoundary
      data i family sources z definition511Class support k subset placement := by
  let n := definition537Definition511FErrorParticleCount
    definition511Class - s + k
  let transport :=
    definition538PhysicalActualErrorCanonicalNormalizationTransport
      definition511Class support k subset placement
  let permutation := transport.2.1
  let coordinate :=
    definition538PhysicalActualErrorNormalizationFullRootFixedTailConfigurationEquiv
      d s n permutation
  let source := sources (s + n) (by omega)
  let canonicalPlacement :=
    (definition538PhysicalActualErrorNormalizedAnchor
      definition511Class support k).permutationToFiber transport.1
  let density := definition536PreviousSignedSectorDensity data i (s + n)
  refine
    { canonicalPermutation := transport.1
      ambientTailPermutation := permutation
      subset_map_eq_normalized := transport.2.2.2.down.1
      placementIso := transport.2.2.1
      placement_tail_label_map := transport.2.2.2.down.2
      sourceTerm_ae_covariant := ?_ }
  filter_upwards [] with fullTail
  let canonicalOutput :=
    (definition51FullConfigurationEquiv d (s + n)).symm
      (Boltzmann.Statistical.appendConfiguration
        (paperConfigurationToConfiguration z) fullTail)
  have densityPullback :
      definition57PullbackFunction coordinate density = density := by
    exact
      definition538PhysicalActualErrorNormalizationPreviousSignedSectorDensity_pullback_rootFixedTail
        data i sectorInvariant compatibility permutation
  have coordinateOutput :
      coordinate canonicalOutput =
        (definition51FullConfigurationEquiv d (s + n)).symm
          (Boltzmann.Statistical.appendConfiguration
            (paperConfigurationToConfiguration z)
            (Boltzmann.Statistical.relabelConfiguration
              permutation fullTail)) := by
    exact
      definition538PhysicalActualErrorNormalizationFullRootFixedTailConfigurationEquiv_append
        permutation (paperConfigurationToConfiguration z) fullTail
  have conjugacy :
      definition57ConjugateLinearOperator coordinate
          (source.physicalRetainedActualErrorOperator
            canonicalPlacement.1.1) =
        source.physicalRetainedActualErrorOperator placement.1.1 := by
    simpa only [coordinate, source, canonicalPlacement, permutation,
      definition538PhysicalActualErrorNormalizationFullRootFixedTailConfigurationEquiv,
      definition538PhysicalActualErrorNormalizationRootFixedAmbientTailPermutation,
      n, transport] using boundary.retainedOperator_conjugacy
  have evaluated := congrArg
    (fun operator : Definition57LinearOperator
        (Definition51FullConfiguration d (s + n)) ↦
      operator density (coordinate canonicalOutput)) conjugacy
  have operatorValue :
      source.physicalRetainedActualErrorOperator canonicalPlacement.1.1
          density canonicalOutput =
        source.physicalRetainedActualErrorOperator placement.1.1
          density (coordinate canonicalOutput) := by
    simpa only [definition57ConjugateLinearOperator_apply,
      densityPullback, Equiv.symm_apply_apply] using evaluated
  change
    source.physicalRetainedActualErrorOperator placement.1.1 density
        ((definition51FullConfigurationEquiv d (s + n)).symm
          (Boltzmann.Statistical.appendConfiguration
            (paperConfigurationToConfiguration z)
            (Boltzmann.Statistical.relabelConfiguration
              permutation fullTail))) =
      source.physicalRetainedActualErrorOperator canonicalPlacement.1.1
        density canonicalOutput
  rw [← coordinateOutput]
  exact operatorValue.symm

end
  Definition538PhysicalActualErrorRetainedOperatorNormalizationConjugacyBoundary

end

end Boltzmann.HardSphere
