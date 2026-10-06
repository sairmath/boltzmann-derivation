module

public import Boltzmann.HardSphere.Section5ActualSingleOrbitScalar
public import Boltzmann.HardSphere.Section5MarkedActualNativeProduct
public import Boltzmann.HardSphere.Definition514MarkedInputIntegrable
public import Boltzmann.Molecule.CanonicalComponentRestrictionAllRecovery

/-!
# L1 of the original actual single class scalar

The all-marked actual presentation has no discarded components. Its one
`none` operator therefore reads the existing whole retained operator through
the physical all-component recovery. The existing native contraction gives
joint L1 from the tensor input. Root/nonroot Fubini, the genuine singleton
root chart, and the finite original orbit then give the T-class scalar L1.
Only input L1 and the probability density used by the accepted contraction
are premises; no local-output L1 or integral identity is assumed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Section5ActualAE.Topological

open Classical MeasureTheory Boltzmann.Molecule Boltzmann.Statistical
open Boltzmann.Molecule.ComponentRestrictionConstruction
open scoped BigOperators

noncomputable section

private def tensorFamily {d : ℕ} (fA : PhasePoint d → ℝ) :
    Definition514NormalizedRelabelingCoherentCumulant d where
  coherent := {
    value := fun H z => ∏ label : {label : ℕ // label ∈ H}, fA (z label)
    natural := fun equiv z => (Equiv.prod_comp equiv (fun label => fA (z label))).symm }
  empty_eq_one := by intro z; simp

private def nativeChart {first second : MoleculeData}
    (iso : MoleculeDataIso first second) (d : ℕ) :
    Configuration d second.incidence.lineCount ≃ᵐ Configuration d first.incidence.lineCount where
  toEquiv := iso.configurationEquiv d
  measurable_toFun := Measurable.of_eval (fun _ => measurable_pi_apply _)
  measurable_invFun := Measurable.of_eval (fun _ => measurable_pi_apply _)

private theorem nativeChart_preserving {first second : MoleculeData}
    (iso : MoleculeDataIso first second) (d : ℕ) : MeasurePreserving (nativeChart iso d) := by
  convert volume_measurePreserving_piCongrLeft
    (fun _ : Fin first.incidence.lineCount => PhasePoint d) iso.lineFinEquiv.symm using 1 <;> try rfl
  funext z index
  change z (iso.lineFinEquiv index) =
    (Equiv.piCongrLeft (fun _ : Fin first.incidence.lineCount => PhasePoint d)
      iso.lineFinEquiv.symm) z index
  simp only [Equiv.piCongrLeft_apply_eq_cast, cast_eq, Equiv.symm_symm]

private theorem noSingles
    {parameters : Definition57Parameters} {ell : ℕ} {Q : Finset ℕ}
    (M : Definition57ExactFAtRoot parameters ell Q) (H : Finset ℕ)
    (covers : ∀ line : M.1.data.incidence.Line, M.1.labels line ∈ H) :
    IsEmpty (Definition514SingleRoot M H) := by
  refine ⟨fun root => ?_⟩
  have unmarked := ((definition514CanonicalResidual_discarded_iff_single M H
    (definition57ExactComponentOfLine M.1 root.1)).mp root.2.2).1
  exact unmarked root.1 rfl (covers root.1)

private theorem residual_all
    {parameters : Definition57Parameters} {ell : ℕ} {Q : Finset ℕ}
    (M : Definition57ExactFAtRoot parameters ell Q) (H : Finset ℕ)
    (covers : ∀ line : M.1.data.incidence.Line, M.1.labels line ∈ H) :
    definition514CanonicalResidualComponents M.1 H = Finset.univ := by
  apply Finset.eq_univ_iff_forall.mpr
  intro component
  by_contra absent
  obtain ⟨root, _, owner⟩ := M.2.1.2.2.2.1 component
  exact ((definition514CanonicalResidual_discarded_iff_single M H component).mp absent).1
    root owner (covers root)

private def wholeNoneIso
    {parameters : Definition57Parameters} {ell : ℕ} {Q : Finset ℕ}
    (M : Definition57ExactFAtRoot parameters ell Q) (H : Finset ℕ)
    (covers : ∀ line : M.1.data.incidence.Line, M.1.labels line ∈ H) :
    PhysicalLabeledMoleculeIso M.1 (definition514ComponentPart M H none) := by
  change PhysicalLabeledMoleculeIso M.1
    (canonicalComponentRestrictionLabeledMolecule M.1 (definition514CanonicalResidualComponents M.1 H))
  rw [residual_all M H covers]
  exact M.1.canonicalComponentRestrictionAllPhysicalIso

private theorem wholeNone_read
    {parameters : Definition57Parameters} {ell d : ℕ} {Q : Finset ℕ}
    (M : Definition57ExactFAtRoot parameters ell Q) (H : Finset ℕ)
    (physical : PhysicalLabeledMoleculeIso M.1 (definition514ComponentPart M H none))
    (initial : Configuration d (definition514ComponentPart M H none).data.incidence.lineCount) :
    definition514ComponentConfigurationAt M H d Identity.equivFin none Identity.equivFin
        (physical.dataIso.configurationEquiv d initial) = initial := by
  have cancel (line : (definition514ComponentPart M H none).data.incidence.Line) :
      physical.dataIso.incidenceIso.lineEquiv (definition514ComponentLineEmbedding M H none line) = line := by
    apply (definition514ComponentPart M H none).labels.injective
    exact (physical.label_map (definition514ComponentLineEmbedding M H none line)).trans
      (definition514ComponentLineEmbedding_label M H none line)
  funext index
  change initial (physical.dataIso.incidenceIso.lineEquiv
      (definition514ComponentLineEmbedding M H none (Identity.equivFin.symm index))).val = initial index
  exact congrArg (fun line => initial line.val) (cancel (Identity.equivFin.symm index))

section WholeToNone

variable {parameters : Definition57Parameters} {N ell s : ℕ} {fits : s ≤ N}
  (split : Definition510Equation525526PhysicalSplitBoundary N ell s parameters fits)
  (small : (definition510RootedTruncatedPenroseData (retainedBaseOriginal split) fits).AllRootComponentsSmall
    parameters.Lambda split.source.2.1.1)
  (H : Finset ℕ) (roots : Definition510Equation525PhysicalSourceHasPaperRoots split.source)
  (previous : H ⊆ ((canonicalSourceSplit split).retainedOwnerMolecule small).1.labels.labelSet)

private abbrev owner := (canonicalSourceSplit split).retainedOwnerMolecule small
private abbrev wholeMarked := markedActualInputMolecule split small H previous
private abbrev noneMarked := definition514CanonicalRetainedMarkedExactFAtRoot (wholeMarked split small H previous)

private theorem integrable_none_tensor_input
    (covers : ∀ line : (owner split small).1.data.incidence.Line, (owner split small).1.labels line ∈ H)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
    (f0 : OneParticleProbabilityDensity d) (finite : ∀ point, f0 point ≠ ⊤)
    (fA : PhasePoint d → ℝ) (factorL1 : Integrable fA) :
    Integrable (markedActualNativeLocalOperator split small H roots hd positive tau none
      (definition514MarkedEquation542Input d (noneMarked split small H previous) fA
        ((tensorFamily fA).coherent.value H))) := by
  letI : IsEmpty (Definition514SingleRoot (owner split small) H) := noSingles (owner split small) H covers
  let physical := wholeNoneIso (owner split small) H covers
  let density := definition514MarkedEquation542Input d (wholeMarked split small H previous) fA
    ((tensorFamily fA).coherent.value H)
  have previousL1 : Integrable ((tensorFamily fA).coherent.value H) :=
    Integrable.fintype_prod_dep (fun _ => factorL1)
  have inputL1 : Integrable density :=
    definition514MarkedEquation542Input_integrable (wholeMarked split small H previous) factorL1 previousL1
  have joint := integrable_markedActualNativeRetainedOperator split small roots hd positive tau f0 finite density inputL1
  have preserving := nativeChart_preserving physical.dataIso d
  have pulled := preserving.integrable_comp_of_integrable joint
  apply pulled.congr
  have product := preserving.quasiMeasurePreserving.ae
    (ae_markedActualNativeRetainedInput_eq_componentProduct split small roots hd positive tau H previous)
  filter_upwards [product] with initial equal
  have law := equal fA (tensorFamily fA)
  simp only [Fintype.prod_option, Fintype.prod_empty, mul_one] at law
  have read := wholeNone_read (owner split small) H physical initial
  erw [read] at law
  exact law

end WholeToNone

private theorem root_marginal_integrable
    {d : ℕ} (data : MoleculeData)
    (F : Configuration d data.incidence.lineCount → ℝ) (joint : Integrable F) :
    Integrable (fun root : MoleculeRootConfiguration d data =>
      ∫ nonroot : MoleculeNonrootConfiguration d data,
        F (assembleMoleculeConfiguration (MoleculeDataIso.canonicalNormalizedLineLabeling data) (root, nonroot))) := by
  haveI : SigmaFinite (volume : Measure (MoleculeRootConfiguration d data)) := Measure.pi.sigmaFinite _
  haveI : SigmaFinite (volume : Measure (MoleculeNonrootConfiguration d data)) := Measure.pi.sigmaFinite _
  let labels := MoleculeDataIso.canonicalNormalizedLineLabeling data
  let chart := moleculeConfigurationSplitMeasurableEquiv d data labels
  have product := ((measurePreserving_moleculeConfigurationSplitMeasurableEquiv d data labels).symm chart).integrable_comp_of_integrable joint
  exact product.integral_prod_left.congr (Filter.Eventually.of_forall fun _ => by
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun _ => congrArg F
      (moleculeConfigurationSplitMeasurableEquiv_symm_apply d data labels _))

private theorem root_labels_preserving
    {parameters : Definition57Parameters} {ell : ℕ} {Q : Finset ℕ}
    (marked : Definition514MarkedExactFAtRoot parameters ell Q) (d : ℕ) :
    MeasurePreserving (definition514RootConfigurationOfLabels d marked) := by
  let names : RootLine marked.molecule.1.data.layers ≃ {label : ℕ // label ∈ Q} :=
    (LineLabeling.rootLineEquivRootLabelSet marked.molecule.1).trans
      (Equiv.subtypeEquivRight (fun label => by rw [definition57ExactFAtRoot_rootLabelSet_eq marked.molecule]))
  let chart := MeasurableEquiv.piCongrLeft (fun _ : RootLine marked.molecule.1.data.layers => PhasePoint d) names.symm
  have preserving : MeasurePreserving chart := volume_measurePreserving_piCongrLeft _ names.symm
  convert preserving using 1
  funext z root
  change z _ = (Equiv.piCongrLeft (fun _ : RootLine marked.molecule.1.data.layers => PhasePoint d) names.symm) z root
  simp only [Equiv.piCongrLeft_apply_eq_cast, cast_eq, Equiv.symm_symm]
  apply congrArg z
  apply Subtype.ext
  rfl

private theorem single_labels_preserving (d : ℕ) :
    MeasurePreserving (fun phase : PhasePoint d =>
      (fun _ : {label : ℕ // label ∈ Finset.Icc 1 1} => phase)) := by
  letI : Unique {label : ℕ // label ∈ Finset.Icc 1 1} :=
    { default := ⟨1, by simp⟩
      uniq := fun label => Subtype.ext
        (Nat.le_antisymm (Finset.mem_Icc.mp label.2).2 (Finset.mem_Icc.mp label.2).1) }
  exact (volume_preserving_funUnique {label : ℕ // label ∈ Finset.Icc 1 1}
    (PhasePoint d)).symm (MeasurableEquiv.funUnique _ _)

private theorem presentation_covers
    {parameters : Definition57Parameters} {ell : ℕ} {Q : Finset ℕ}
    {marked : Definition514MarkedExactFAtRoot parameters ell Q} {two : 2 ≤ parameters.Lambda}
    (presentation : ActualMarkedScalarPresentation marked two)
    (complete : marked.previousLabels = marked.molecule.1.labels.labelSet)
    (line : ((canonicalSourceSplit (actualRealizedPairSplit two presentation.pair)).retainedOwnerMolecule
      presentation.small).1.data.incidence.Line) :
    ((canonicalSourceSplit (actualRealizedPairSplit two presentation.pair)).retainedOwnerMolecule
      presentation.small).1.labels line ∈ presentation.markedNone.previousLabels := by
  have labels : presentation.markedNone.previousLabels =
      Finset.Icc 1 marked.molecule.1.data.incidence.particleLineNumber := by
    change marked.previousLabels.image (section5ActualOrderedRootNormalizationPermutation marked.molecule.1) = _
    rw [complete, ← LabeledMolecule.postcomposeLabels_labelSet]
    exact section5ActualOrderedRootNormalizedMolecule_labelSet marked.molecule.1
  rw [labels]
  exact markedActualRootedBounds (actualRealizedPairSplit two presentation.pair) presentation.small
    (actualRealizedPairSplit_hasPaperRoots two presentation.pair) line

private theorem presented_scalar_integrable
    {parameters : Definition57Parameters} {ell : ℕ}
    {marked : Definition514MarkedExactFAtRoot parameters ell (Finset.Icc 1 1)}
    {two : 2 ≤ parameters.Lambda}
    (presentation : ActualMarkedScalarPresentation marked two)
    (complete : marked.previousLabels = marked.molecule.1.labels.labelSet)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
    (f0 : OneParticleProbabilityDensity d) (finite : ∀ point, f0 point ≠ ⊤)
    (fA : PhasePoint d → ℝ) (factorL1 : Integrable fA) :
    Integrable (fun phase : PhasePoint d =>
      associatedIntegralEpsilonFactor d presentation.markedNone.molecule.1.data epsilon *
        ∫ nonroot : MoleculeNonrootConfiguration d presentation.markedNone.molecule.1.data,
          markedActualNativeLocalOperator (actualRealizedPairSplit two presentation.pair)
            presentation.small presentation.markedNone.previousLabels
            (actualRealizedPairSplit_hasPaperRoots two presentation.pair) hd positive tau none
            (definition514MarkedEquation542Input d presentation.markedNone fA
              (presentation.pullbackCumulant d ((tensorFamily fA).coherent.value marked.previousLabels)))
            (assembleMoleculeConfiguration
              (MoleculeDataIso.canonicalNormalizedLineLabeling presentation.markedNone.molecule.1.data)
              ((presentation.noneIso.dataIso.rootConfigurationMeasurableEquiv d).symm
                (definition514RootConfigurationOfLabels d marked (fun _ => phase)), nonroot))) := by
  let split := actualRealizedPairSplit two presentation.pair
  let roots := actualRealizedPairSplit_hasPaperRoots two presentation.pair
  have inputs : presentation.pullbackCumulant d ((tensorFamily fA).coherent.value marked.previousLabels) =
      (tensorFamily fA).coherent.value presentation.markedNone.previousLabels := by
    funext z
    exact ((tensorFamily fA).coherent.natural presentation.previousLabelEquiv z).symm
  rw [inputs]
  have joint := integrable_none_tensor_input split presentation.small presentation.markedNone.previousLabels
    roots presentation.previousSubset (presentation_covers presentation complete) hd positive tau f0 finite fA factorL1
  have marginal := root_marginal_integrable presentation.markedNone.molecule.1.data _ joint
  let rootMap := presentation.noneIso.dataIso.rootConfigurationMeasurableEquiv d
  have preserving := (((presentation.noneIso.dataIso.measurePreserving_rootConfigurationMeasurableEquiv d).symm rootMap).comp
    (root_labels_preserving marked d)).comp (single_labels_preserving d)
  exact (preserving.integrable_comp_of_integrable marginal).const_mul _

private def singleAllMarked
    {parameters : Definition57Parameters} {ell : ℕ} (M : Definition57ExactF parameters ell 1) :
    Definition514MarkedExactFAtRoot parameters ell (Finset.Icc 1 1) where
  molecule := ⟨M.1, (definition57ExactIsFRepresentativeAtRoot_Icc_iff parameters ell 1 M.1).mpr M.2⟩
  previousLabels := M.1.labels.labelSet
  previousLabels_subset := Finset.Subset.refl _

private theorem singleAllMarked_qualified
    {parameters : Definition57Parameters} {ell : ℕ} (M : Definition57ExactF parameters ell 1) :
    Definition514RootDescendsIntoLabels (singleAllMarked M).molecule.1 (singleAllMarked M).previousLabels := by
  refine ⟨Finset.Subset.refl _, ?_⟩
  intro root _
  apply Or.inr
  refine ⟨root, ?_, Or.inl rfl⟩
  apply (M.1.labels.mem_linesLabeledBy M.1.labels.labelSet root).mpr
  exact (M.1.labels.mem_labelSet _).mpr ⟨root, rfl⟩

private theorem orbit_complete
    {parameters : Definition57Parameters} {ell : ℕ} (M : Definition57ExactF parameters ell 1)
    (permutation : NonrootLinePermutation (definition514QNormalizedMarkedExactFAtRoot (singleAllMarked M)).molecule.1) :
    let marked := definition514MarkedRelabelByNonrootPermutation
      (definition514QNormalizedMarkedExactFAtRoot (singleAllMarked M)) permutation
    marked.previousLabels = marked.molecule.1.labels.labelSet := by
  let normalized := definition514QNormalizedMarkedExactFAtRoot (singleAllMarked M)
  let marked := definition514MarkedRelabelByNonrootPermutation normalized permutation
  apply Finset.Subset.antisymm marked.previousLabels_subset
  intro label member
  obtain ⟨line, rfl⟩ := (marked.molecule.1.labels.mem_labelSet _).mp member
  apply (definition514MarkedRelabelByNonrootPermutation_previous_mem_iff normalized permutation line).mpr
  apply (definition514_mem_previousLabelsUnderLabeling_iff
    (singleAllMarked M).molecule.1.labels normalized.molecule.1.labels (singleAllMarked M).previousLabels line).mpr
  exact (M.1.labels.mem_labelSet _).mpr ⟨line, rfl⟩

private theorem representative_integrable
    {parameters : Definition57Parameters} {ell : ℕ} (M : Definition57ExactF parameters ell 1)
    (two : 2 ≤ parameters.Lambda)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
    (f0 : OneParticleProbabilityDensity d) (finite : ∀ point, f0 point ≠ ⊤)
    (fA : PhasePoint d → ℝ) (factorL1 : Integrable fA) :
    Integrable (actualSingleRepresentativeOrbitScalar M two hd positive tau fA) := by
  change Integrable (fun phase => actualMarkedRepresentativeOrbitScalar (singleAllMarked M)
    (singleAllMarked_qualified M) two hd positive tau fA (tensorFamily fA).coherent (fun _ => phase))
  by_cases supported : (singleAllMarked M).molecule.1.data.IsFull ∧
      (singleAllMarked M).molecule.1.data.incidence.linkCount = 0
  · unfold actualMarkedRepresentativeOrbitScalar
    simp only [dite_eq_left supported]
    apply Integrable.div_const
    apply integrable_finsetSum
    intro permutation _
    exact presented_scalar_integrable
      (actualMarkedRepresentativeOrbitPresentation (singleAllMarked M)
        (singleAllMarked_qualified M) two supported permutation)
      (orbit_complete M permutation) hd positive tau f0 finite fA factorL1
  · unfold actualMarkedRepresentativeOrbitScalar
    simp only [dite_eq_right supported]
    exact integrable_zero _ _ _

/-- Input factor L1 yields the original actual T-class scalar L1 through
the accepted native contraction, whole/none recovery, root marginal, and
the complete finite original orbit. The probability law is exactly the
auxiliary input already required by the native contraction theorem. -/
theorem actualSingleClassOrbitScalar_integrable
    {parameters : Definition57Parameters} {ell : ℕ}
    (cls : Definition511T parameters ell) (two : 2 ≤ parameters.Lambda)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
    (f0 : OneParticleProbabilityDensity d) (finite : ∀ point, f0 point ≠ ⊤)
    (fA : PhasePoint d → ℝ) (factorL1 : Integrable fA) :
    Integrable (actualSingleClassOrbitScalar cls two hd positive tau fA) :=
  representative_integrable (Quotient.out cls) two hd positive tau f0 finite fA factorL1

/-- The native coordinate permutation already used by the single L1 proof. -/
theorem moleculeDataIso_configurationEquiv_measurePreserving {first second : MoleculeData}
    (iso : MoleculeDataIso first second) (d : ℕ) :
    MeasurePreserving (iso.configurationEquiv d) :=
  nativeChart_preserving iso d

/-- Read the whole native configuration through its physical `none` recovery. -/
theorem definition514WholeNoneConfiguration_read
    {parameters : Definition57Parameters} {ell d : ℕ} {Q : Finset ℕ}
    (M : Definition57ExactFAtRoot parameters ell Q) (H : Finset ℕ)
    (physical : PhysicalLabeledMoleculeIso M.1 (definition514ComponentPart M H none))
    (initial : Configuration d (definition514ComponentPart M H none).data.incidence.lineCount) :
    definition514ComponentConfigurationAt M H d Identity.equivFin none Identity.equivFin
        (physical.dataIso.configurationEquiv d initial) = initial :=
  wholeNone_read M H physical initial

/-- Joint native L1 gives the same original root/nonroot marginal L1. -/
theorem actualNativeRootMarginal_integrable
    {d : ℕ} (data : MoleculeData)
    (F : Configuration d data.incidence.lineCount → ℝ) (joint : Integrable F) :
    Integrable (fun root : MoleculeRootConfiguration d data =>
      ∫ nonroot : MoleculeNonrootConfiguration d data,
        F (assembleMoleculeConfiguration (MoleculeDataIso.canonicalNormalizedLineLabeling data) (root, nonroot))) :=
  root_marginal_integrable data F joint

/-- The original literal-root reader preserves the root phase measure. -/
theorem definition514RootConfigurationOfLabels_measurePreserving
    {parameters : Definition57Parameters} {ell : ℕ} {Q : Finset ℕ}
    (marked : Definition514MarkedExactFAtRoot parameters ell Q) (d : ℕ) :
    MeasurePreserving (definition514RootConfigurationOfLabels d marked) :=
  root_labels_preserving marked d

end

end Boltzmann.HardSphere.Section5ActualAE.Topological
