module

public import Boltzmann.HardSphere.Definition322MixedEndDecoration
public import Boltzmann.HardSphere.Section5GeometricCSourceNaturality

/-!
# Actual mixed source steps and complete end-retagged source evaluation

The original marked input and literal initial forest from (5.86)--(5.87)
are reused unchanged. Every source piece has its actual supplied complete
O-deletion. The full nested source evaluation is invariant when those
chains and pieces are freely retagged together. Actual cut/source step
naturality also holds for mixed pieces under their original inherited
physical labels; no source class or multiplicity is discarded.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Section5GeometricMixedSourceWeight
open Classical Boltzmann.Molecule MeasureTheory
open Section5GeometricCSourceWeight Definition322323GeometricDynamicsIntegral AllODeletionEndDecoration
open scoped BigOperators NNReal
noncomputable section

/-- One original geometric unsigned source step. The external Q coordinates
are the actual root labels, and the integrated variables are exactly the
original nonroot lines, with their original product Lebesgue volume. -/
def sourceStep (M : LabeledMolecule) (deleted : AllODeletedCMolecule M.data)
    (previous Q : Finset ℕ) (included : previous ⊆ M.labels.labelSet)
    (roots : M.labels.rootLabelSet M.data.layers = Q)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (tau : PositiveLayerWidth) (fA : PhasePoint d → ℝ)
    (prior : LabelConfiguration d previous → ℝ) (root : LabelConfiguration d Q) : ℝ :=
  associatedIntegralEpsilonFactor d M.data epsilon *
    ∫ nonroot : MoleculeNonrootConfiguration d M.data,
      geometricUnsignedOperator deleted
        (MoleculeDataIso.canonicalNormalizedLineLabeling M.data) hd positive tau
        (sourceInput M previous included fA prior)
        (assembleMoleculeConfiguration (MoleculeDataIso.canonicalNormalizedLineLabeling M.data)
          (rootConfigurationFromLabels M roots root, nonroot))

/-- Free retagging preserves the actual marked source step: its own input,
external root parameters, nonroot integration carrier, volume and epsilon
factor are identified, in addition to the actual geometric operator. -/
theorem sourceStep_freeMolecule (M : LabeledMolecule) (deleted : AllODeletedCMolecule M.data)
    (previous Q : Finset ℕ) (included : previous ⊆ M.labels.labelSet)
    (roots : M.labels.rootLabelSet M.data.layers = Q)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (tau : PositiveLayerWidth) (fA : PhasePoint d → ℝ)
    (prior : LabelConfiguration d previous → ℝ) :
    sourceStep (freeMolecule M) (freeDeleted deleted) previous Q included roots hd positive tau fA prior =
      sourceStep M deleted previous Q included roots hd positive tau fA prior := by
  funext root
  unfold sourceStep
  congr 1
  apply integral_congr_ae
  filter_upwards [] with nonroot
  exact Definition322MixedEndDecoration.unsignedOperator_freeEndRetag deleted
    (MoleculeDataIso.canonicalNormalizedLineLabeling M.data) hd positive tau _ _

private def rootIndex {ell : ℕ} (n : ℕ) (bounded : n ≤ ell) : CumulantLayerIndex ell :=
  ⟨n, Finset.mem_Icc.mpr ⟨Nat.zero_le n, bounded⟩⟩

private def nextPiece {ell : ℕ} (n : ℕ) (bounded : n + 1 ≤ ell) : PositiveCumulantLayerIndex ell :=
  ⟨n + 1, Finset.mem_Icc.mpr ⟨by omega, bounded⟩⟩

variable {parameters : Proposition325Parameters}
  {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}

/-- The ordered mixed source summand of (5.87), through an arbitrary prefix.
False evaluates the original pieces; true evaluates their free retags with
the SAME literal root sets, original fA factors and original initial L.
This Boolean chooses an evaluation, not a new summation domain or quotient. -/
def iteratedSourceWeight
    (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (deleted : ∀ piece, AllODeletedCMolecule (sequence.pieces piece).1.data)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (tau : PositiveLayerWidth) (fA : ApproximateOneParticleDensity d)
    (forest : Equation571InitialForestSummand (sequence.roots (equation588ZeroRootIndex ell)))
    (boundary : forest.Edge → InitialLinkBoundaryConvention) (freed : Bool) :
    (n : ℕ) → (bounded : n ≤ ell.1) →
      LabelConfiguration d (sequence.roots (rootIndex n bounded)) → ℝ
  | 0, _ => initialForestInput forest epsilon fA boundary
  | n + 1, bounded =>
      let piece := nextPiece n bounded
      let M := (sequence.pieces piece).1
      let prior := iteratedSourceWeight sequence deleted hd positive tau fA forest boundary freed n (by omega)
      let factor := fA (((piece.1 - 1 : ℕ) : ℝ≥0) * tau.1)
      if freed then
        sourceStep (freeMolecule M) (freeDeleted (deleted piece))
          (sequence.roots (equation587PreviousRootIndex piece))
          (sequence.roots (equation587CurrentRootIndex piece))
          (sequence.previousRoot_subset_labelSet piece) (sequence.piece_rootLabelSet_eq piece)
          hd positive tau factor prior
      else
        sourceStep M (deleted piece)
          (sequence.roots (equation587PreviousRootIndex piece))
          (sequence.roots (equation587CurrentRootIndex piece))
          (sequence.previousRoot_subset_labelSet piece) (sequence.piece_rootLabelSet_eq piece)
          hd positive tau factor prior

/-- Equality of the complete original nested source evaluation and its
end-freed evaluation, at every prefix and terminal root. The initial forest,
all birth densities, every intermediate root function and every nonroot
integral are carried through the induction. No intermediate equality,
nonzero value, integrability or source-fiber multiplicity is assumed. -/
theorem iteratedSourceWeight_freeEndRetag
    (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (deleted : ∀ piece, AllODeletedCMolecule (sequence.pieces piece).1.data)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (tau : PositiveLayerWidth) (fA : ApproximateOneParticleDensity d)
    (forest : Equation571InitialForestSummand (sequence.roots (equation588ZeroRootIndex ell)))
    (boundary : forest.Edge → InitialLinkBoundaryConvention)
    (n : ℕ) (bounded : n ≤ ell.1) :
    iteratedSourceWeight sequence deleted hd positive tau fA forest boundary true n bounded =
      iteratedSourceWeight sequence deleted hd positive tau fA forest boundary false n bounded := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [iteratedSourceWeight, ite_true, Bool.false_eq_true, ite_false]
      rw [ih (by omega)]
      exact sourceStep_freeMolecule _ _ _ _ _ _ _ _ _ _ _

private theorem rootFromLabels_preserving (M : LabeledMolecule) {Q : Finset ℕ}
    (roots : M.labels.rootLabelSet M.data.layers = Q) (d : ℕ) :
    MeasurePreserving (rootConfigurationFromLabels (d := d) M roots) volume volume := by
  let names : RootLine M.data.layers ≃ {label : ℕ // label ∈ Q} :=
    (LineLabeling.rootLineEquivRootLabelSet M).trans
      (Equiv.subtypeEquivRight (fun label => by rw [roots]))
  let chart := MeasurableEquiv.piCongrLeft (fun _ : RootLine M.data.layers => PhasePoint d) names.symm
  have preserving : MeasurePreserving chart volume volume :=
    volume_measurePreserving_piCongrLeft (fun _ : RootLine M.data.layers => PhasePoint d) names.symm
  have equal : rootConfigurationFromLabels (d := d) M roots = chart := by
    funext root line
    have read := MeasurableEquiv.piCongrLeft_apply_apply
      (β := fun _ : RootLine M.data.layers => PhasePoint d) names.symm root (names line)
    rw [Equiv.symm_apply_apply] at read
    exact read.symm
  rw [equal]
  exact preserving

/-- Actual geometric source steps agree on the SAME literal Q roots.
ONE root conull set precedes ALL fA and complete previous-H functions.
The Bochner integral equality includes its usual totalization, and does
not assert integrability at every root. -/
theorem ae_sourceStep_physicalIso {source target : LabeledMolecule}
    (iso : PhysicalLabeledMoleculeIso source target)
    (sourceDeleted : AllODeletedCMolecule source.data)
    (targetDeleted : AllODeletedCMolecule target.data)
    (previous Q : Finset ℕ)
    (sourceIncluded : previous ⊆ source.labels.labelSet)
    (targetIncluded : previous ⊆ target.labels.labelSet)
    (sourceRoots : source.labels.rootLabelSet source.data.layers = Q)
    (targetRoots : target.labels.rootLabelSet target.data.layers = Q)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth) :
    ∀ᵐ root : LabelConfiguration d Q ∂volume,
      ∀ (fA : PhasePoint d → ℝ) (prior : LabelConfiguration d previous → ℝ),
        sourceStep source sourceDeleted previous Q sourceIncluded sourceRoots hd positive tau fA prior root =
          sourceStep target targetDeleted previous Q targetIncluded targetRoots hd positive tau fA prior root := by
  let sourceLabels := MoleculeDataIso.canonicalNormalizedLineLabeling source.data
  let targetLabels := MoleculeDataIso.canonicalNormalizedLineLabeling target.data
  let first := sourceDeleted
  let second := targetDeleted
  haveI : SigmaFinite (volume : Measure (MoleculeRootConfiguration d target.data)) := Measure.pi.sigmaFinite _
  haveI : SigmaFinite (volume : Measure (MoleculeNonrootConfiguration d target.data)) := Measure.pi.sigmaFinite _
  let chart := moleculeConfigurationSplitMeasurableEquiv d target.data targetLabels
  have inversePreserving : MeasurePreserving chart.symm
      ((volume : Measure (MoleculeRootConfiguration d target.data)).prod
        (volume : Measure (MoleculeNonrootConfiguration d target.data)))
      (volume : Measure (Configuration d target.data.incidence.lineCount)) :=
    (measurePreserving_moleculeConfigurationSplitMeasurableEquiv d target.data targetLabels).symm
  have operators := Definition322GeometricOperatorNaturality.ae_geometricUnsignedOperator_iso
    iso.dataIso first second sourceLabels targetLabels
    iso.dataIso.normalizedLineLabelingCompatible_canonical hd positive tau
  have sections := Measure.ae_ae_of_ae_prod (inversePreserving.quasiMeasurePreserving.ae operators)
  filter_upwards [(rootFromLabels_preserving target targetRoots d).quasiMeasurePreserving.ae sections]
    with root good
  intro fA prior
  have rootEq : iso.dataIso.rootConfigurationMeasurableEquiv d
      (rootConfigurationFromLabels target targetRoots root) =
      rootConfigurationFromLabels source sourceRoots root := by
    funext line
    rw [MoleculeDataIso.rootConfigurationMeasurableEquiv_apply]
    apply congrArg root
    apply Subtype.ext
    exact iso.label_map line.1
  let firstInput := sourceInput source previous sourceIncluded fA prior
  let secondInput := sourceInput target previous targetIncluded fA prior
  have inputEq : firstInput ∘ iso.dataIso.configurationEquiv d = secondInput :=
    Section5GeometricCSourceNaturality.sourceInput_physicalIso iso previous sourceIncluded targetIncluded fA prior
  let firstIntegrand := fun nonroot : MoleculeNonrootConfiguration d source.data =>
    geometricUnsignedOperator first sourceLabels hd positive tau firstInput
      (assembleMoleculeConfiguration sourceLabels (rootConfigurationFromLabels source sourceRoots root, nonroot))
  let secondIntegrand := fun nonroot : MoleculeNonrootConfiguration d target.data =>
    geometricUnsignedOperator second targetLabels hd positive tau secondInput
      (assembleMoleculeConfiguration targetLabels (rootConfigurationFromLabels target targetRoots root, nonroot))
  have sectionEq : (fun nonroot => firstIntegrand (iso.dataIso.nonrootConfigurationMeasurableEquiv d nonroot)) =ᵐ[volume]
      secondIntegrand := by
    filter_upwards [good] with nonroot equal
    have result := equal firstInput
    rw [inputEq] at result
    change geometricUnsignedOperator first sourceLabels hd positive tau firstInput
        (iso.dataIso.configurationEquiv d ((moleculeConfigurationSplitMeasurableEquiv d target.data targetLabels).symm
          (rootConfigurationFromLabels target targetRoots root, nonroot))) =
      geometricUnsignedOperator second targetLabels hd positive tau secondInput
        ((moleculeConfigurationSplitMeasurableEquiv d target.data targetLabels).symm
          (rootConfigurationFromLabels target targetRoots root, nonroot)) at result
    rw [moleculeConfigurationSplitMeasurableEquiv_symm_apply,
      iso.dataIso.configurationEquiv_assemble_of_compatible d sourceLabels targetLabels
        iso.dataIso.normalizedLineLabelingCompatible_canonical, rootEq] at result
    exact result
  have integralEq : (∫ nonroot, firstIntegrand nonroot) = ∫ nonroot, secondIntegrand nonroot :=
    (iso.dataIso.integral_comp_nonrootConfigurationMeasurableEquiv d firstIntegrand).symm.trans
      (integral_congr_ae sectionEq)
  change associatedIntegralEpsilonFactor d source.data epsilon * (∫ nonroot, firstIntegrand nonroot) =
    associatedIntegralEpsilonFactor d target.data epsilon * (∫ nonroot, secondIntegrand nonroot)
  rw [MoleculeDataIso.associatedIntegralEpsilonFactor_eq d iso.dataIso epsilon, integralEq]


private abbrev cutMolecule
    (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (piece : PositiveCumulantLayerIndex ell.1)
    (kernel : Equation588InheritedLabelKernelExact sequence) :=
  (equation588CandidateLabeledMolecule sequence kernel).layerCut (equation588CandidatePieceLayer piece)

private theorem cutIncluded
    (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (piece : PositiveCumulantLayerIndex ell.1)
    (kernel : Equation588InheritedLabelKernelExact sequence) :
    sequence.roots (equation587PreviousRootIndex piece) ⊆
      (cutMolecule sequence piece kernel).labels.labelSet := by
  have labels := (Section5GeometricCSourceNaturality.freePhysicalIso sequence piece kernel).labelSet_eq
  exact labels ▸ sequence.previousRoot_subset_labelSet piece

private theorem cutRoots
    (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (piece : PositiveCumulantLayerIndex ell.1)
    (kernel : Equation588InheritedLabelKernelExact sequence) :
    (cutMolecule sequence piece kernel).labels.rootLabelSet (cutMolecule sequence piece kernel).data.layers =
      sequence.roots (equation587CurrentRootIndex piece) :=
  (Section5GeometricCSourceNaturality.freePhysicalIso sequence piece kernel).rootLabelSet_eq.symm.trans
    (sequence.piece_rootLabelSet_eq piece)

/-- ORIGINAL mixed cut/source steps on the SAME H roots. Each side keeps
its own actual deletion, original marked input and nonroot integral.
One root conull set precedes ALL fA and previous-H functions. No C-only,
consumed-free or target-shaped weight-equality premise is present. -/
theorem ae_sourceStep_cut_source
    (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (piece : PositiveCumulantLayerIndex ell.1)
    (kernel : Equation588InheritedLabelKernelExact sequence)
    (cutDeleted : AllODeletedCMolecule (cutMolecule sequence piece kernel).data)
    (sourceDeleted : AllODeletedCMolecule (sequence.pieces piece).1.data)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth) :
    ∀ᵐ root : LabelConfiguration d (sequence.roots (equation587CurrentRootIndex piece)) ∂volume,
      ∀ (fA : PhasePoint d → ℝ)
        (prior : LabelConfiguration d (sequence.roots (equation587PreviousRootIndex piece)) → ℝ),
        sourceStep (cutMolecule sequence piece kernel) cutDeleted
            (sequence.roots (equation587PreviousRootIndex piece))
            (sequence.roots (equation587CurrentRootIndex piece))
            (cutIncluded sequence piece kernel) (cutRoots sequence piece kernel)
            hd positive tau fA prior root =
          sourceStep (sequence.pieces piece).1 sourceDeleted
            (sequence.roots (equation587PreviousRootIndex piece))
            (sequence.roots (equation587CurrentRootIndex piece))
            (sequence.previousRoot_subset_labelSet piece) (sequence.piece_rootLabelSet_eq piece)
            hd positive tau fA prior root := by
  have natural := ae_sourceStep_physicalIso
    (Section5GeometricCSourceNaturality.freePhysicalIso sequence piece kernel)
    (freeDeleted cutDeleted) (freeDeleted sourceDeleted)
    (sequence.roots (equation587PreviousRootIndex piece))
    (sequence.roots (equation587CurrentRootIndex piece))
    (cutIncluded sequence piece kernel) (sequence.previousRoot_subset_labelSet piece)
    (cutRoots sequence piece kernel) (sequence.piece_rootLabelSet_eq piece) hd positive tau
  filter_upwards [natural] with root good
  intro fA prior
  exact (congrFun (sourceStep_freeMolecule (cutMolecule sequence piece kernel) cutDeleted _ _
    (cutIncluded sequence piece kernel) (cutRoots sequence piece kernel) hd positive tau fA prior) root).symm.trans
      ((good fA prior).trans (congrFun (sourceStep_freeMolecule (sequence.pieces piece).1 sourceDeleted _ _
        (sequence.previousRoot_subset_labelSet piece) (sequence.piece_rootLabelSet_eq piece)
        hd positive tau fA prior) root))

end
end Boltzmann.HardSphere.Section5GeometricMixedSourceWeight
