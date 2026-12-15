module

public import Boltzmann.HardSphere.Section5ActualAllocatedSingleOrbit
public import Boltzmann.HardSphere.Section5ActualMarkedAnchorProducts

/-!
# The allocated retained and single factors on the original root carrier

Pull the retained conull set to its literal subset of the original roots,
and pull each single phase conull set to that root's coordinate. The retained
conull set is chosen before every single-term family, so substituting the
phase-dependent single terms is legitimate. The original class, all orbit
permutations, the inverse factorials and the whole support guard are kept.

The pointwise component-coordinate readers below identify the original
anchor's actual product with those literal root arguments before applying
the phase AE statements. No root slice is inferred from an ambient AE set.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Section5ActualAE.Topological

open Classical MeasureTheory Boltzmann.Molecule
open Definition514MarkedExactFAtRootIso
open scoped BigOperators

noncomputable section

private theorem restrict_roots_quasiMeasurePreserving {d : ℕ} {H Q : Finset ℕ} (included : H ⊆ Q) :
    MeasureTheory.QuasiMeasurePreserving
      (fun phases : Definition514RootLabelConfiguration d Q =>
        fun label : {label : ℕ // label ∈ H} => phases ⟨label.1, included label.2⟩) volume volume := by
  let embedding : {label : ℕ // label ∈ H} ↪ {label : ℕ // label ∈ Q} :=
    { toFun := fun label => ⟨label.1, included label.2⟩
      inj' := fun first second equal => Subtype.ext (congrArg (fun label : {label : ℕ // label ∈ Q} => label.1) equal) }
  let predicate : {label : ℕ // label ∈ Q} → Prop := fun label => label ∈ Set.range embedding
  let split := MeasurableEquiv.piEquivPiSubtypeProd
    (fun _ : {label : ℕ // label ∈ Q} => PhasePoint d) predicate
  have splitPreserving := measurePreserving_piEquivPiSubtypeProd
    (fun _ : {label : ℕ // label ∈ Q} => (volume : Measure (PhasePoint d))) predicate
  letI : Fintype (Set.range embedding) := Subtype.fintype predicate
  let index := Equiv.ofInjective embedding embedding.injective
  let rename := MeasurableEquiv.piCongrLeft
    (fun _ : {label : ℕ // label ∈ H} => PhasePoint d) index.symm
  have renamePreserving : MeasurePreserving rename volume volume :=
    volume_measurePreserving_piCongrLeft (fun _ : {label : ℕ // label ∈ H} => PhasePoint d) index.symm
  have projected := Measure.quasiMeasurePreserving_fst.comp splitPreserving.quasiMeasurePreserving
  have result := renamePreserving.quasiMeasurePreserving.comp projected
  convert result using 1 <;> try rfl
  funext phases label
  have read := MeasurableEquiv.piCongrLeft_apply_apply
    (β := fun _ : {label : ℕ // label ∈ H} => PhasePoint d)
    index.symm ((split phases).1) (index label)
  rw [Equiv.symm_apply_apply] at read
  exact read.symm

variable {parameters : Definition57Parameters} {ell s : ℕ}
  {choice : Definition514Equation561IndependentClassChoice parameters ell (Finset.Icc 1 s)}
  (realization : Definition514Equation561IndependentRHSRealization
    (definition514Equation561IndependentRHSOfClassChoice choice))

private abbrev ordered := definition514Equation561OrderPreservingIndependentRHSRealization realization
private abbrev assembly := definition514Equation561ActualPermutationRobustReconstruction (ordered realization)
private abbrev Supported := (assembly realization).ambient.molecule.1.data.IsFull ∧
  (assembly realization).ambient.molecule.1.data.incidence.linkCount = 0

private theorem retained_included : realization.retainedRepresentative.rootLabels ⊆ Finset.Icc 1 s := by
  rw [realization.retainedRootLabels_eq]
  exact choice.retainedRootLabels_subset

/-- The retained phase argument is the literal restriction to the retained
representative's original root labels, including the empty-root case. -/
def actualAllocatedRetainedRootRestriction {d : ℕ}
    (z : Definition514RootLabelConfiguration d (Finset.Icc 1 s)) :
    Definition514RootLabelConfiguration d realization.retainedRepresentative.rootLabels :=
  fun label => z ⟨label.1, retained_included realization label.2⟩

private def retainedClassAtOriginalRoots :
    {class_ : Definition514AnyRootMarkedExactFClass parameters ell //
      definition514AnyRootMarkedExactFClassRootLabels parameters ell class_ =
          realization.retainedRepresentative.rootLabels ∧
        Definition514Equation561RetainedClassEligible parameters ell class_} :=
  ⟨choice.retainedClass, by
    exact (congrArg (definition514AnyRootMarkedExactFClassRootLabels parameters ell)
      realization.retainedClass_eq).symm, choice.retainedClass_eligible⟩

variable (two : 2 ≤ parameters.Lambda)
  {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)

/-- The actual retained complete orbit with its actual allocated single
terms evaluated at their own original root phases. The same whole support
guard and the original retained nonroot orbit remain in the definition. -/
def actualAllocatedRootOrbitAverage
    (fA : PhasePoint d → ℝ) (cumulant : Definition514RelabelingCoherentCumulant d)
    (z : Definition514RootLabelConfiguration d (Finset.Icc 1 s)) : ℝ :=
  if supported : Supported realization then
    actualRetainedAllocatedOrbitAverage realization two hd positive tau fA cumulant
      (fun root permutation => actualAllocatedSingleOrbitTerm realization two supported.1 supported.2
        root permutation hd positive tau fA (z ⟨root.1, (Finset.mem_sdiff.mp root.2).1⟩))
      (actualAllocatedRetainedRootRestriction realization z)
  else 0

/-- The actual nonconstant orbit becomes the original retained-class scalar
times the original T-class scalars on ONE original root conull set. This
uses the retained set before ALL single functions, then each single phase
set through its genuine root-coordinate projection. -/
theorem ae_actualAllocatedRootOrbitAverage_eq_classes
    (fA : PhasePoint d → ℝ) (cumulant : Definition514RelabelingCoherentCumulant d) :
    ∀ᵐ z : Definition514RootLabelConfiguration d (Finset.Icc 1 s) ∂volume,
      actualAllocatedRootOrbitAverage realization two hd positive tau fA cumulant z =
        if Supported realization then
          actualEligibleMarkedClassOrbitScalar (retainedClassAtOriginalRoots realization)
            two hd positive tau fA cumulant (actualAllocatedRetainedRootRestriction realization z) *
            ∏ root : Definition514Equation561DiscardedRoot choice,
              actualSingleClassOrbitScalar (choice.singleClasses root) two hd positive tau fA
                (z ⟨root.1, (Finset.mem_sdiff.mp root.2).1⟩)
        else 0 := by
  by_cases supported : Supported realization
  · have retained := (restrict_roots_quasiMeasurePreserving (d := d) (retained_included realization)).ae
      (ae_actualRetainedAllocatedOrbitAverage_eq_class_allSingleTerms realization two hd positive tau fA cumulant)
    have singles := ae_all_iff.mpr (fun root : Definition514Equation561DiscardedRoot choice =>
      (Measure.quasiMeasurePreserving_eval
        (fun _ : {label : ℕ // label ∈ Finset.Icc 1 s} => (volume : Measure (PhasePoint d)))
        ⟨root.1, (Finset.mem_sdiff.mp root.2).1⟩).ae
          (ae_actualAllocatedSingleOrbitTerm_average realization two supported.1 supported.2 root
            hd positive tau fA))
    filter_upwards [retained, singles] with z retainedEqual singleEqual
    rw [actualAllocatedRootOrbitAverage, dite_eq_left supported, ite_eq_left supported]
    have equal := retainedEqual (fun root permutation =>
      actualAllocatedSingleOrbitTerm realization two supported.1 supported.2 root permutation
        hd positive tau fA (z ⟨root.1, (Finset.mem_sdiff.mp root.2).1⟩))
    rw [ite_eq_left supported] at equal
    refine equal.trans ?_
    apply congrArg (fun value : ℝ =>
      actualEligibleMarkedClassOrbitScalar (retainedClassAtOriginalRoots realization)
        two hd positive tau fA cumulant (actualAllocatedRetainedRootRestriction realization z) * value)
    exact Finset.prod_congr rfl (fun root _ => singleEqual root)
  · filter_upwards [] with z
    rw [actualAllocatedRootOrbitAverage, dite_eq_right supported, ite_eq_right supported]

end

noncomputable section

section ComponentCoordinates

variable {d ell : ℕ} {parameters : Definition57Parameters} {Q : Finset ℕ}
  (marked : Definition514MarkedExactFAtRoot parameters ell Q)

private abbrev componentRoots (z : Definition514RootLabelConfiguration d Q) :=
  (definition514RootConfigurationMeasurableEquiv marked.molecule marked.previousLabels d).symm
    (definition514RootConfigurationOfLabels d marked z)

private def retainedRestriction (z : Definition514RootLabelConfiguration d Q) :
    Definition514RootLabelConfiguration d (definition514CanonicalRetainedRootLabels marked) :=
  fun label => z ⟨label.1, (definition514Equation561ForwardClassChoice marked).retainedRootLabels_subset label.2⟩

private theorem componentRoots_retained (z : Definition514RootLabelConfiguration d Q) :
    (componentRoots marked z).1 =
      definition514RootConfigurationOfLabels d (definition514CanonicalRetainedMarkedExactFAtRoot marked)
        (retainedRestriction marked z) := by
  funext root
  have reader := definition514RootConfigurationMeasurableEquiv_apply_inverseRootLine
    marked.molecule marked.previousLabels d (componentRoots marked z) (Sum.inl root)
  have cancel := (definition514RootConfigurationMeasurableEquiv marked.molecule marked.previousLabels d).apply_symm_apply
    (definition514RootConfigurationOfLabels d marked z)
  rw [show definition514RootConfigurationMeasurableEquiv marked.molecule marked.previousLabels d
    (componentRoots marked z) = definition514RootConfigurationOfLabels d marked z from cancel] at reader
  simp only [Sum.elim_inl] at reader
  refine reader.symm.trans ?_
  change z _ = z _
  apply congrArg z
  apply Subtype.ext
  change marked.molecule.1.labels
      ((definition514RootLineEquivResidualAndNormalizedSingleComponents
        marked.molecule marked.previousLabels).symm (Sum.inl root)).1 =
    (definition514CanonicalRetainedMarkedExactFAtRoot marked).molecule.1.labels root.1
  exact (congrArg marked.molecule.1.labels
    (definition514RootLineEquivResidualAndNormalizedSingleComponents_symm_val
      marked.molecule marked.previousLabels (Sum.inl root))).trans
    (definition514LineEquivResidualAndSingleComponents_symm_label
      marked.molecule marked.previousLabels (Sum.inl root.1))

private def singleLabel (root : Definition514SingleRoot marked.molecule marked.previousLabels) :
    {label : ℕ // label ∈ Q} :=
  ⟨marked.molecule.1.labels root.1, by
    have member := (marked.molecule.1.labels.mem_rootLabelSet marked.molecule.1.data.layers _).mpr
      ⟨root.1, root.2.1, rfl⟩
    rwa [definition57ExactFAtRoot_rootLabelSet_eq marked.molecule] at member⟩

private theorem componentRoots_single (z : Definition514RootLabelConfiguration d Q)
    (root : Definition514SingleRoot marked.molecule marked.previousLabels) :
    (componentRoots marked z).2 root = fun _ => z (singleLabel marked root) := by
  funext singleRoot
  have reader := definition514RootConfigurationMeasurableEquiv_apply_inverseRootLine
    marked.molecule marked.previousLabels d (componentRoots marked z) (Sum.inr ⟨root, singleRoot⟩)
  have cancel := (definition514RootConfigurationMeasurableEquiv marked.molecule marked.previousLabels d).apply_symm_apply
    (definition514RootConfigurationOfLabels d marked z)
  rw [show definition514RootConfigurationMeasurableEquiv marked.molecule marked.previousLabels d
    (componentRoots marked z) = definition514RootConfigurationOfLabels d marked z from cancel] at reader
  simp only [Sum.elim_inr] at reader
  refine reader.symm.trans ?_
  change z _ = z _
  apply congrArg z
  apply Subtype.ext
  change marked.molecule.1.labels
      ((definition514RootLineEquivResidualAndNormalizedSingleComponents
        marked.molecule marked.previousLabels).symm (Sum.inr ⟨root, singleRoot⟩)).1 =
    marked.molecule.1.labels root.1
  have decoded := (congrArg marked.molecule.1.labels
    (definition514RootLineEquivResidualAndNormalizedSingleComponents_symm_val
      marked.molecule marked.previousLabels (Sum.inr ⟨root, singleRoot⟩))).trans
    (definition514LineEquivResidualAndSingleComponents_symm_label
      marked.molecule marked.previousLabels (Sum.inr ⟨root, singleRoot.1⟩))
  refine decoded.trans ?_
  have member : (definition514SingleComponent marked.molecule marked.previousLabels root).labels singleRoot.1 ∈
      (definition514SingleComponent marked.molecule marked.previousLabels root).labels.rootLabelSet
        (definition514SingleComponent marked.molecule marked.previousLabels root).data.layers :=
    ((definition514SingleComponent marked.molecule marked.previousLabels root).labels.mem_rootLabelSet _ _).mpr
      ⟨singleRoot.1, singleRoot.2, rfl⟩
  rw [definition514SingleComponent_rootLabelSet] at member
  exact Finset.mem_singleton.mp member

end ComponentCoordinates

section ActualRowCoordinates

variable {parameters : Definition57Parameters} {ell s : ℕ}
  {choice : Definition514Equation561IndependentClassChoice parameters ell (Finset.Icc 1 s)}
  {realization : Definition514Equation561IndependentRHSRealization
    (definition514Equation561IndependentRHSOfClassChoice choice)}
  {permutation : NonrootLinePermutation (assembly realization).ambient.molecule.1}
  {two : 2 ≤ parameters.Lambda} (row : ActualRetainedAllocatedOrbitRow realization permutation two)
  {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)

private abbrev ambient := definition514MarkedRelabelByNonrootPermutation (assembly realization).ambient permutation
private abbrev split := actualRealizedPairSplit two row.pair
private abbrev roots := actualRealizedPairSplit_hasPaperRoots two row.pair
private abbrev owner := (canonicalSourceSplit (split row)).retainedOwnerMolecule row.small
private theorem previousSubset : (ambient (realization := realization) (permutation := permutation)).previousLabels ⊆
    (owner row).1.labels.labelSet := by
  rw [row.wholeIso.labelSet_eq]
  exact (ambient (realization := realization) (permutation := permutation)).previousLabels_subset
private abbrev marked := markedActualInputMolecule (split row) row.small
  (ambient (realization := realization) (permutation := permutation)).previousLabels (previousSubset row)
private def wholeMarkedIso : Definition514MarkedExactFAtRootIso
    (ambient (realization := realization) (permutation := permutation)) (marked row) where
  moleculeIso := row.wholeIso.toLabeledMoleculeIso
  previous_mem_map line := by
    change (owner row).1.labels (row.wholeIso.dataIso.incidenceIso.lineEquiv line) ∈
      (ambient (realization := realization) (permutation := permutation)).previousLabels ↔ _
    rw [row.wholeIso.label_map]

private abbrev AssemblyRoot := Definition514SingleRoot (assembly realization).ambient.molecule
  (assembly realization).ambient.previousLabels
private def singlesEquiv : AssemblyRoot (realization := realization) ≃
    Definition514SingleRoot (owner row) (marked row).previousLabels :=
  (definition514MarkedRelabelByNonrootPermutationIso (assembly realization).ambient permutation).singleRootEquiv.trans
    (wholeMarkedIso row).singleRootEquiv

private theorem singleLabel_read (root : AssemblyRoot (realization := realization)) :
    singleLabel (marked row) (row.allocatedSingleRoot root) =
      ⟨((assembly realization).discardedRootEquiv root).1,
        (Finset.mem_sdiff.mp ((assembly realization).discardedRootEquiv root).2).1⟩ := by
  apply Subtype.ext
  exact ((wholeMarkedIso row).singleRootEquiv_label
    ((definition514MarkedRelabelByNonrootPermutationIso (assembly realization).ambient permutation).singleRootEquiv root)).trans
      (((definition514MarkedRelabelByNonrootPermutationIso (assembly realization).ambient permutation).singleRootEquiv_label root).trans
        ((assembly realization).discardedRootEquiv_label root).symm)

private def residualAtOriginalRoots : Definition514MarkedExactFAtRoot parameters ell
    realization.retainedRepresentative.rootLabels where
  molecule := ⟨(canonicalRetainedAnyRootMarkedExactF (marked row)).marked.molecule.1, by
    have regular := (canonicalRetainedAnyRootMarkedExactF (marked row)).marked.molecule.2
    exact (congrArg (fun labels => Definition57ExactIsFRepresentativeAtRoot parameters ell labels
      (canonicalRetainedAnyRootMarkedExactF (marked row)).marked.molecule.1)
      row.componentIso.rootLabels_eq).mpr regular⟩
  previousLabels := (canonicalRetainedAnyRootMarkedExactF (marked row)).marked.previousLabels
  previousLabels_subset := (canonicalRetainedAnyRootMarkedExactF (marked row)).marked.previousLabels_subset

private theorem retainedRoots_read (z : Definition514RootLabelConfiguration d (Finset.Icc 1 s)) :
    (componentRoots (marked row) z).1 =
      definition514RootConfigurationOfLabels d (residualAtOriginalRoots row)
        (actualAllocatedRetainedRootRestriction realization z) := by
  exact (componentRoots_retained (marked row) z).trans (by
    funext root
    rfl)

private def retainedIntegral
    (fA : PhasePoint d → ℝ) (cumulant : Definition514NormalizedRelabelingCoherentCumulant d)
    (root : MoleculeRootConfiguration d (residualAtOriginalRoots row).molecule.1.data) : ℝ :=
  associatedIntegralEpsilonFactor d (residualAtOriginalRoots row).molecule.1.data epsilon *
    ∫ nonroot, markedActualNativeLocalOperator (split row) row.small (marked row).previousLabels
      (roots row) hd positive tau none
      (definition514CanonicalMarkedComponentEquation542Input d (marked row) fA cumulant none)
      (assembleMoleculeConfiguration
        (MoleculeDataIso.canonicalNormalizedLineLabeling (residualAtOriginalRoots row).molecule.1.data)
        (root, nonroot))

private def singleIntegral
    (fA : PhasePoint d → ℝ) (cumulant : Definition514NormalizedRelabelingCoherentCumulant d)
    (single : Definition514SingleRoot (owner row) (marked row).previousLabels)
    (root : MoleculeRootConfiguration d
      (definition514CanonicalSingleEmptyMarkedComponent (marked row) single).molecule.1.data) : ℝ :=
  associatedIntegralEpsilonFactor d
      (definition514CanonicalSingleEmptyMarkedComponent (marked row) single).molecule.1.data epsilon *
    ∫ nonroot, markedActualNativeLocalOperator (split row) row.small (marked row).previousLabels
      (roots row) hd positive tau (some single)
      (definition514CanonicalMarkedComponentEquation542Input d (marked row) fA cumulant (some single))
      (assembleMoleculeConfiguration
        (MoleculeDataIso.canonicalNormalizedLineLabeling
          (definition514CanonicalSingleEmptyMarkedComponent (marked row) single).molecule.1.data)
        (root, nonroot))

private def rowProductAtRoots
    (fA : PhasePoint d → ℝ) (cumulant : Definition514NormalizedRelabelingCoherentCumulant d)
    (componentRoot : Definition514CanonicalMarkedComponentRootConfiguration d (marked row)) : ℝ :=
  retainedIntegral row hd positive tau fA cumulant componentRoot.1 *
    ∏ single, singleIntegral row hd positive tau fA cumulant single (componentRoot.2 single)

private def rowProduct
    (fA : PhasePoint d → ℝ) (cumulant : Definition514NormalizedRelabelingCoherentCumulant d)
    (z : Definition514RootLabelConfiguration d (Finset.Icc 1 s)) : ℝ :=
  rowProductAtRoots row hd positive tau fA cumulant (componentRoots (marked row) z)

private theorem rowProduct_paper_read
    (fA : PhasePoint d → ℝ) (cumulant : Definition514NormalizedRelabelingCoherentCumulant d)
    (z : Definition514RootLabelConfiguration d (Finset.Icc 1 s)) :
    rowProductAtRoots row hd positive tau fA cumulant
      ((definition514RootConfigurationMeasurableEquiv (owner row) (marked row).previousLabels d).symm
        (remark513PaperConfigurationToMoleculeRoot (owner row).1 s
          (definition57ExactFAtRoot_rootLabelSet_eq (owner row)) z)) =
      rowProduct row hd positive tau fA cumulant z := by
  apply congrArg (rowProductAtRoots row hd positive tau fA cumulant)
  apply congrArg (definition514RootConfigurationMeasurableEquiv (owner row) (marked row).previousLabels d).symm
  funext root
  apply congrArg z
  apply Subtype.ext
  rfl

private def retainedTerm
    (fA : PhasePoint d → ℝ) (cumulant : Definition514NormalizedRelabelingCoherentCumulant d)
    (z : Definition514RootLabelConfiguration d realization.retainedRepresentative.rootLabels) : ℝ :=
  retainedIntegral row hd positive tau fA cumulant
    (definition514RootConfigurationOfLabels d (residualAtOriginalRoots row) z)

private theorem rowProduct_read
    (fA : PhasePoint d → ℝ) (cumulant : Definition514NormalizedRelabelingCoherentCumulant d)
    (z : Definition514RootLabelConfiguration d (Finset.Icc 1 s)) :
    rowProduct row hd positive tau fA cumulant z =
      retainedTerm row hd positive tau fA cumulant (actualAllocatedRetainedRootRestriction realization z) *
        ∏ root : AssemblyRoot (realization := realization),
          row.allocatedSingleRootIntegral root hd positive tau fA cumulant
            (z ⟨((assembly realization).discardedRootEquiv root).1,
              (Finset.mem_sdiff.mp ((assembly realization).discardedRootEquiv root).2).1⟩) := by
  unfold rowProduct rowProductAtRoots
  rw [retainedRoots_read]
  apply congrArg (fun value : ℝ =>
    retainedTerm row hd positive tau fA cumulant (actualAllocatedRetainedRootRestriction realization z) * value)
  rw [← (singlesEquiv row).prod_comp
    (fun single => singleIntegral row hd positive tau fA cumulant single ((componentRoots (marked row) z).2 single))]
  apply Finset.prod_congr rfl
  intro root _
  change singleIntegral row hd positive tau fA cumulant (row.allocatedSingleRoot root)
    ((componentRoots (marked row) z).2 (row.allocatedSingleRoot root)) = _
  rw [componentRoots_single, singleLabel_read]
  rfl

private theorem ae_rowProduct_encoded
    (full : (assembly realization).ambient.molecule.1.data.IsFull)
    (noLinks : (assembly realization).ambient.molecule.1.data.incidence.linkCount = 0)
    (fA : PhasePoint d → ℝ) (cumulant : Definition514NormalizedRelabelingCoherentCumulant d) :
    ∀ᵐ z : Definition514RootLabelConfiguration d (Finset.Icc 1 s) ∂volume,
      rowProduct row hd positive tau fA cumulant z =
        retainedTerm row hd positive tau fA cumulant (actualAllocatedRetainedRootRestriction realization z) *
          ∏ root : Definition514Equation561DiscardedRoot choice,
            actualAllocatedSingleOrbitTerm realization two full noLinks root
              ((definition514Equation561ConstructedAmbientAllocatedPermutationEquiv
                (assembly realization) permutation).2 (some root)) hd positive tau fA
              (z ⟨root.1, (Finset.mem_sdiff.mp root.2).1⟩) := by
  have singles := ae_all_iff.mpr (fun root : AssemblyRoot (realization := realization) =>
    (Measure.quasiMeasurePreserving_eval
      (fun _ : {label : ℕ // label ∈ Finset.Icc 1 s} => (volume : Measure (PhasePoint d)))
      ⟨((assembly realization).discardedRootEquiv root).1,
        (Finset.mem_sdiff.mp ((assembly realization).discardedRootEquiv root).2).1⟩).ae
      (row.ae_allocatedSingleRootIntegral_readback full noLinks root hd positive tau fA cumulant))
  filter_upwards [singles] with z equal
  rw [rowProduct_read]
  apply congrArg (fun value : ℝ =>
    retainedTerm row hd positive tau fA cumulant (actualAllocatedRetainedRootRestriction realization z) * value)
  let term : Definition514Equation561DiscardedRoot choice → ℝ := fun root =>
    actualAllocatedSingleOrbitTerm realization two full noLinks root
      ((definition514Equation561ConstructedAmbientAllocatedPermutationEquiv
        (assembly realization) permutation).2 (some root)) hd positive tau fA
      (z ⟨root.1, (Finset.mem_sdiff.mp root.2).1⟩)
  calc
    _ = ∏ root : AssemblyRoot (realization := realization),
        term ((assembly realization).discardedRootEquiv root) := by
      exact Finset.prod_congr rfl (fun root _ => equal root)
    _ = ∏ root : Definition514Equation561DiscardedRoot choice, term root :=
      (assembly realization).discardedRootEquiv.prod_comp term

end ActualRowCoordinates

section AllocatedAverage

variable {parameters : Definition57Parameters} {ell s : ℕ}
  {choice : Definition514Equation561IndependentClassChoice parameters ell (Finset.Icc 1 s)}
  (realization : Definition514Equation561IndependentRHSRealization
    (definition514Equation561IndependentRHSOfClassChoice choice))
  (two : 2 ≤ parameters.Lambda)
  {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)

private def rowProductAverage
    (fA : PhasePoint d → ℝ) (cumulant : Definition514NormalizedRelabelingCoherentCumulant d)
    (z : Definition514RootLabelConfiguration d (Finset.Icc 1 s)) : ℝ :=
  if supported : Supported realization then
    definition48InverseFactorialReal (assembly realization).ambient.molecule.1.data.layers.nonrootLineNumber *
      ∑ permutation : NonrootLinePermutation (assembly realization).ambient.molecule.1,
        rowProduct (actualRetainedAllocatedOrbitRow realization permutation two supported.1 supported.2)
          hd positive tau fA cumulant z
  else 0

private theorem ae_rowProductAverage_encoded
    (fA : PhasePoint d → ℝ) (cumulant : Definition514NormalizedRelabelingCoherentCumulant d) :
    ∀ᵐ z : Definition514RootLabelConfiguration d (Finset.Icc 1 s) ∂volume,
      rowProductAverage realization two hd positive tau fA cumulant z =
        actualAllocatedRootOrbitAverage realization two hd positive tau fA cumulant.coherent z := by
  by_cases supported : Supported realization
  · have rows := ae_all_iff.mpr (fun permutation : NonrootLinePermutation (assembly realization).ambient.molecule.1 =>
      ae_rowProduct_encoded
        (actualRetainedAllocatedOrbitRow realization permutation two supported.1 supported.2)
        hd positive tau supported.1 supported.2 fA cumulant)
    filter_upwards [rows] with z equal
    rw [rowProductAverage, dite_eq_left supported, actualAllocatedRootOrbitAverage, dite_eq_left supported,
      actualRetainedAllocatedOrbitAverage, dite_eq_left supported, definition48InverseFactorialReal_eq,
      mul_comm, ← div_eq_mul_inv]
    apply congrArg (fun value : ℝ => value /
      ((assembly realization).ambient.molecule.1.data.layers.nonrootLineNumber.factorial : ℝ))
    apply Finset.sum_congr rfl
    intro permutation _
    exact equal permutation
  · filter_upwards [] with z
    rw [rowProductAverage, dite_eq_right supported, actualAllocatedRootOrbitAverage, dite_eq_right supported]

section OriginalAnchor

private abbrev Anchor (cls : Definition511F parameters ell s) :=
  Definition537PhysicalRegularTailPlacementAnchor cls
    (definition537PhysicalRegularNormalizedAdmissibleTailSubset
      (definition537Definition511FParticleCount cls - s) cls le_rfl)

variable (cls : Definition511F parameters ell s) (anchor : Anchor cls)
  (H : {H : Finset ℕ // H ∈ anchor.representative.1.labels.labelSet.powerset})

private theorem originalAnchor_average_read
    (fA : PhasePoint d → ℝ) (cumulant : Definition514NormalizedRelabelingCoherentCumulant d)
    (head : Configuration d s) :
    actualRegularAnchorAssemblyProductAverage cls anchor H two hd positive tau fA cumulant head =
      rowProductAverage (actualRegularAnchorIndependentRealization cls anchor H) two hd positive tau fA cumulant
        ((paperConfigurationMeasurableEquiv d s).symm head) := by
  let actual := actualRegularAnchorIndependentRealization cls anchor H
  by_cases supported : Supported actual
  · rw [actualRegularAnchorAssemblyProductAverage, rowProductAverage,
      dite_eq_left supported, dite_eq_left supported]
    apply congrArg (fun value : ℝ =>
      definition48InverseFactorialReal (assembly actual).ambient.molecule.1.data.layers.nonrootLineNumber * value)
    apply Finset.sum_congr rfl
    intro permutation _
    let row := actualRetainedAllocatedOrbitRow actual permutation two supported.1 supported.2
    change rowProductAtRoots row hd positive tau fA cumulant
      ((definition514RootConfigurationMeasurableEquiv (owner row) (marked row).previousLabels d).symm
        (remark513PaperConfigurationToMoleculeRoot (owner row).1 s
          (definition57ExactFAtRoot_rootLabelSet_eq (owner row))
          ((paperConfigurationMeasurableEquiv d s).symm head))) =
      rowProduct row hd positive tau fA cumulant ((paperConfigurationMeasurableEquiv d s).symm head)
    exact rowProduct_paper_read row hd positive tau fA cumulant
      ((paperConfigurationMeasurableEquiv d s).symm head)
  · rw [actualRegularAnchorAssemblyProductAverage, rowProductAverage,
      dite_eq_right supported, dite_eq_right supported]

/-- The original anchor's actual equation-(5.60) product orbit reads the
allocated retained/single orbit on its SAME original paper root. Every
component root is first identified with the literal restriction `z_H` or
the actual phase `z_r`; then the genuine single AE theorem is pulled back
through that coordinate. All permutations and support branches remain. -/
theorem ae_actualRegularAnchorAssemblyProductAverage_eq_rootOrbit
    (fA : PhasePoint d → ℝ) (cumulant : Definition514NormalizedRelabelingCoherentCumulant d) :
    ∀ᵐ head : Configuration d s ∂volume,
      actualRegularAnchorAssemblyProductAverage cls anchor H two hd positive tau fA cumulant head =
        actualAllocatedRootOrbitAverage (actualRegularAnchorIndependentRealization cls anchor H)
          two hd positive tau fA cumulant.coherent ((paperConfigurationMeasurableEquiv d s).symm head) := by
  have pulled := ((measurePreserving_paperConfigurationToConfiguration d s).symm
    (paperConfigurationMeasurableEquiv d s)).quasiMeasurePreserving.ae
      (ae_rowProductAverage_encoded (actualRegularAnchorIndependentRealization cls anchor H)
        two hd positive tau fA cumulant)
  filter_upwards [pulled] with head equal
  exact (originalAnchor_average_read two hd positive tau cls anchor H fA cumulant head).trans equal

end OriginalAnchor

end AllocatedAverage

end

end Boltzmann.HardSphere.Section5ActualAE.Topological

namespace Boltzmann.HardSphere.Section5ActualAE.Topological

open MeasureTheory

/-- Pull a conull set on a literal subset of roots to the original root
carrier. This is the same projection used by the actual allocated product. -/
theorem actualRootRestriction_quasiMeasurePreserving {d : ℕ} {H Q : Finset ℕ} (included : H ⊆ Q) :
    MeasureTheory.QuasiMeasurePreserving
      (fun phases : Definition514RootLabelConfiguration d Q =>
        fun label : {label : ℕ // label ∈ H} => phases ⟨label.1, included label.2⟩) volume volume :=
  restrict_roots_quasiMeasurePreserving included

end Boltzmann.HardSphere.Section5ActualAE.Topological
