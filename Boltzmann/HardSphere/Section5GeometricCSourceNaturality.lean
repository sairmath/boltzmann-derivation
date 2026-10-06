module

public import Boltzmann.HardSphere.Section5GeometricCSourceWeight
public import Boltzmann.HardSphere.Equation588GeometricCutRecovery
public import Boltzmann.Molecule.AssociatedIntegralRootNonrootFubini

/-!
# Actual marked source steps under physical cut/source transport

The complete marked input, including its joint H function, commutes with
an actual physical-label-preserving isomorphism. The output conull set is
then pulled through the genuine root/nonroot product chart before ALL
one-particle and prior functions. The original nonroot volume and epsilon
factor are retained. This is a statement about actual source steps, not
an identification of unrelated arbitrary densities or a class-sum formula.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Section5GeometricCSourceNaturality
open Classical Boltzmann.Molecule MeasureTheory
open Section5GeometricCSourceWeight Definition322323GeometricDynamicsIntegral
open scoped BigOperators NNReal
noncomputable section

/-- The source's own complementary tensor and literal previous-H function
pull back to the target's own input under the genuine physical label map. -/
theorem sourceInput_physicalIso {source target : LabeledMolecule}
    (iso : PhysicalLabeledMoleculeIso source target) (previous : Finset ℕ)
    (sourceIncluded : previous ⊆ source.labels.labelSet)
    (targetIncluded : previous ⊆ target.labels.labelSet)
    {d : ℕ} (fA : PhasePoint d → ℝ) (prior : LabelConfiguration d previous → ℝ) :
    sourceInput source previous sourceIncluded fA prior ∘ iso.dataIso.configurationEquiv d =
      sourceInput target previous targetIncluded fA prior := by
  funext phases
  have tensor :
      (∏ line : source.data.incidence.Line,
        if source.labels line ∈ previous then 1
        else fA ((iso.dataIso.configurationEquiv d phases) line.val)) =
      ∏ line : target.data.incidence.Line,
        if target.labels line ∈ previous then 1 else fA (phases line.val) := by
    apply Fintype.prod_equiv iso.dataIso.incidenceIso.lineEquiv
    intro line
    have coordinate : iso.dataIso.configurationEquiv d phases line.val =
        phases (iso.dataIso.incidenceIso.lineEquiv line).val := by
      have index : Identity.equivFin.symm line.val = line := Identity.equivFin.symm_apply_apply line
      rw [MoleculeDataIso.configurationEquiv_apply, MoleculeDataIso.lineFinEquiv_apply, index]
    rw [iso.label_map, coordinate]
  have joint :
      (fun label : {label : ℕ // label ∈ previous} =>
        iso.dataIso.configurationEquiv d phases
          (((source.labels.linesLabeledByEquiv previous sourceIncluded).symm label).1.val)) =
      fun label => phases (((target.labels.linesLabeledByEquiv previous targetIncluded).symm label).1.val) := by
    funext label
    have lineEq : iso.dataIso.incidenceIso.lineEquiv
        (((source.labels.linesLabeledByEquiv previous sourceIncluded).symm label).1) =
        ((target.labels.linesLabeledByEquiv previous targetIncluded).symm label).1 := by
      apply target.labels.toEmbedding.injective
      exact (iso.label_map _).trans
        ((source.labels.linesLabeledByEquiv_symm_label previous sourceIncluded label).trans
          (target.labels.linesLabeledByEquiv_symm_label previous targetIncluded label).symm)
    change phases (iso.dataIso.lineFinEquiv _) = _
    have index : Identity.equivFin.symm
        (((source.labels.linesLabeledByEquiv previous sourceIncluded).symm label).1.val) =
        ((source.labels.linesLabeledByEquiv previous sourceIncluded).symm label).1 :=
      Identity.equivFin.symm_apply_apply _
    rw [MoleculeDataIso.lineFinEquiv_apply, index, lineEq]
  change _ * prior _ = _ * prior _
  rw [tensor, joint]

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
    (sourceC : source.data.IsCMolecule) (targetC : target.data.IsCMolecule)
    (previous Q : Finset ℕ)
    (sourceIncluded : previous ⊆ source.labels.labelSet)
    (targetIncluded : previous ⊆ target.labels.labelSet)
    (sourceRoots : source.labels.rootLabelSet source.data.layers = Q)
    (targetRoots : target.labels.rootLabelSet target.data.layers = Q)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth) :
    ∀ᵐ root : LabelConfiguration d Q ∂volume,
      ∀ (fA : PhasePoint d → ℝ) (prior : LabelConfiguration d previous → ℝ),
        sourceStep source sourceC previous Q sourceIncluded sourceRoots hd positive tau fA prior root =
          sourceStep target targetC previous Q targetIncluded targetRoots hd positive tau fA prior root := by
  let sourceLabels := MoleculeDataIso.canonicalNormalizedLineLabeling source.data
  let targetLabels := MoleculeDataIso.canonicalNormalizedLineLabeling target.data
  let first := allODeletedCMoleculeSelf source.data source.wellFormed sourceC
  let second := allODeletedCMoleculeSelf target.data target.wellFormed targetC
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
    sourceInput_physicalIso iso previous sourceIncluded targetIncluded fA prior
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

variable {parameters : Proposition325Parameters}
  {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
  (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
  (piece : PositiveCumulantLayerIndex ell.1)
  (kernel : Equation588InheritedLabelKernelExact sequence)

private abbrev cutMolecule :=
  (equation588CandidateLabeledMolecule sequence kernel).layerCut (equation588CandidatePieceLayer piece)

/-- The actual inherited-label law upgrades the freely retagged cut/source
recovery to preservation of EVERY physical label. The original exact kernel
is kept explicit; no consumed-free or source-fullness assumption is added. -/
def freePhysicalIso : PhysicalLabeledMoleculeIso
    (freeMolecule (cutMolecule sequence piece kernel))
    (freeMolecule (sequence.pieces piece).1) where
  dataIso := Equation588GeometricCutRecovery.freeDataIso sequence piece
  label_map := equation588CandidateLayerCut_label sequence piece kernel

private theorem cutIncluded : sequence.roots (equation587PreviousRootIndex piece) ⊆
    (cutMolecule sequence piece kernel).labels.labelSet := by
  have labels := (freePhysicalIso sequence piece kernel).labelSet_eq
  exact labels ▸ sequence.previousRoot_subset_labelSet piece

private theorem cutRoots : (cutMolecule sequence piece kernel).labels.rootLabelSet
    (cutMolecule sequence piece kernel).data.layers =
      sequence.roots (equation587CurrentRootIndex piece) :=
  (freePhysicalIso sequence piece kernel).rootLabelSet_eq.symm.trans
    (sequence.piece_rootLabelSet_eq piece)

/-- The ORIGINAL ordinary cut and ORIGINAL source piece have equal actual
marked source steps on the SAME current H roots, before ALL original fA and
previous-H functions. Their original molecular classes may be different.
The source kernel supplies literal labels; the theorem derives both cut
marking inclusion and root equality from the actual cut/source map. -/
theorem ae_sourceStep_cut_source
    (isC : (sequence.pieces piece).1.data.IsCMolecule)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth) :
    ∀ᵐ root : LabelConfiguration d (sequence.roots (equation587CurrentRootIndex piece)) ∂volume,
      ∀ (fA : PhasePoint d → ℝ)
        (prior : LabelConfiguration d (sequence.roots (equation587PreviousRootIndex piece)) → ℝ),
        sourceStep (cutMolecule sequence piece kernel)
            ((freePhysicalIso sequence piece kernel).isCMolecule_iff.mp isC)
            (sequence.roots (equation587PreviousRootIndex piece))
            (sequence.roots (equation587CurrentRootIndex piece))
            (cutIncluded sequence piece kernel) (cutRoots sequence piece kernel)
            hd positive tau fA prior root =
          sourceStep (sequence.pieces piece).1 isC
            (sequence.roots (equation587PreviousRootIndex piece))
            (sequence.roots (equation587CurrentRootIndex piece))
            (sequence.previousRoot_subset_labelSet piece) (sequence.piece_rootLabelSet_eq piece)
            hd positive tau fA prior root := by
  have cutC := (freePhysicalIso sequence piece kernel).isCMolecule_iff.mp isC
  have natural := ae_sourceStep_physicalIso (freePhysicalIso sequence piece kernel) cutC isC
    (sequence.roots (equation587PreviousRootIndex piece))
    (sequence.roots (equation587CurrentRootIndex piece))
    (cutIncluded sequence piece kernel) (sequence.previousRoot_subset_labelSet piece)
    (cutRoots sequence piece kernel) (sequence.piece_rootLabelSet_eq piece) hd positive tau
  filter_upwards [natural] with root good
  intro fA prior
  exact (congrFun (sourceStep_freeMolecule (cutMolecule sequence piece kernel) cutC _ _
    (cutIncluded sequence piece kernel) (cutRoots sequence piece kernel) hd positive tau fA prior) root).symm.trans
      ((good fA prior).trans (congrFun (sourceStep_freeMolecule (sequence.pieces piece).1 isC _ _
        (sequence.previousRoot_subset_labelSet piece) (sequence.piece_rootLabelSet_eq piece)
        hd positive tau fA prior) root))

end
end Boltzmann.HardSphere.Section5GeometricCSourceNaturality
