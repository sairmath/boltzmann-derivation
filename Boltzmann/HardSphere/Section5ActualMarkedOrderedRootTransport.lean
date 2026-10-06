module

public import Boltzmann.HardSphere.Section5ActualEligibleRootRelabeling
public import Boltzmann.HardSphere.Section5ActualMarkedOrbitScalar

/-!
# Actual signed presentation integrals under ordered changes of root labels

The relabeling below changes the literal root carrier and transports the
entire previous marking through the same permutation. Comparison uses the
existing actual ordered native root integral, with the complete original
input and its literal root coordinates. Only a full line-order-preserving
relabeling is used here; arbitrary root permutation symmetry is a separate
whole-class statement.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.HardSphere.Section5ActualAE.Topological
open Classical MeasureTheory Boltzmann.Molecule
open Section5ActualEligibleRootRelabeling
open scoped BigOperators
noncomputable section
variable {parameters : Definition57Parameters} {ell : ℕ} {Q R : Finset ℕ}

private def presentedScalar
    {marked : Definition514MarkedExactFAtRoot parameters ell Q} {two : 2 ≤ parameters.Lambda}
    (presentation : ActualMarkedScalarPresentation marked two)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
    (fA : PhasePoint d → ℝ) (previous : Definition514MarkedLabelConfiguration d marked → ℝ)
    (z : Definition514RootLabelConfiguration d Q) : ℝ :=
  let split := actualRealizedPairSplit two presentation.pair
  let roots := actualRealizedPairSplit_hasPaperRoots two presentation.pair
  associatedIntegralEpsilonFactor d presentation.markedNone.molecule.1.data epsilon *
    ∫ nonroot : MoleculeNonrootConfiguration d presentation.markedNone.molecule.1.data,
      markedActualNativeLocalOperator split presentation.small presentation.markedNone.previousLabels
        roots hd positive tau none
        (definition514MarkedEquation542Input d presentation.markedNone fA
          (presentation.pullbackCumulant d previous))
        (assembleMoleculeConfiguration
          (MoleculeDataIso.canonicalNormalizedLineLabeling presentation.markedNone.molecule.1.data)
          ((presentation.noneIso.dataIso.rootConfigurationMeasurableEquiv d).symm
            (definition514RootConfigurationOfLabels d marked z), nonroot))


private theorem rootLabels_preserving (marked : Definition514MarkedExactFAtRoot parameters ell Q) (d : ℕ) :
    MeasurePreserving (definition514RootConfigurationOfLabels d marked) := by
  let names : RootLine marked.molecule.1.data.layers ≃ {label : ℕ // label ∈ Q} :=
    (LineLabeling.rootLineEquivRootLabelSet marked.molecule.1).trans
      (Equiv.subtypeEquivRight (fun label => by
        rw [definition57ExactFAtRoot_rootLabelSet_eq marked.molecule]))
  let chart := MeasurableEquiv.piCongrLeft
    (fun _ : RootLine marked.molecule.1.data.layers => PhasePoint d) names.symm
  have preserving : MeasurePreserving chart := volume_measurePreserving_piCongrLeft _ names.symm
  convert preserving using 1
  funext z root
  change z _ = (Equiv.piCongrLeft
    (fun _ : RootLine marked.molecule.1.data.layers => PhasePoint d) names.symm) z root
  simp only [Equiv.piCongrLeft_apply_eq_cast, cast_eq, Equiv.symm_symm]
  apply congrArg z
  apply Subtype.ext
  rfl


variable (sigma : Equiv.Perm ℕ) (rootImage : Q.image sigma = R)
  (source : Definition514MarkedExactFAtRoot parameters ell Q)
private abbrev target := actualMarkedRelabel sigma rootImage source

private def rootRead {d : ℕ} (z : Definition514RootLabelConfiguration d R) :
    Definition514RootLabelConfiguration d Q :=
  fun label => z ⟨sigma label.val, by
    rw [← rootImage]
    exact Finset.mem_image.mpr ⟨label.val, label.property, rfl⟩⟩

private def previousNames : {label : ℕ // label ∈ source.previousLabels} ≃
    {label : ℕ // label ∈ (target sigma rootImage source).previousLabels} :=
  definition514FinsetImageEquiv source.previousLabels sigma

private theorem previousLine_read (label : {label : ℕ // label ∈ source.previousLabels}) :
    definition514MarkedLineOfPreviousLabel (target sigma rootImage source)
        (previousNames sigma rootImage source label) =
      definition514MarkedLineOfPreviousLabel source label := by
  apply (target sigma rootImage source).molecule.1.labels.injective
  rw [definition514MarkedLineOfPreviousLabel_label]
  change sigma label.val = sigma (source.molecule.1.labels (definition514MarkedLineOfPreviousLabel source label))
  rw [definition514MarkedLineOfPreviousLabel_label]

private theorem markedInput_read {d : ℕ} (fA : PhasePoint d → ℝ)
    (cumulant : Definition514RelabelingCoherentCumulant d)
    (initial : Configuration d source.molecule.1.data.incidence.lineCount) :
    definition514MarkedEquation542Input d (target sigma rootImage source) fA
        (cumulant.value (target sigma rootImage source).previousLabels) initial =
      definition514MarkedEquation542Input d source fA (cumulant.value source.previousLabels) initial := by
  unfold definition514MarkedEquation542Input
  apply congrArg₂ (· * ·)
  · apply Fintype.prod_congr
    intro line
    have membership := actualMarkedRelabel_previous_mem_map sigma rootImage source line
    by_cases chosen : source.molecule.1.labels line ∈ source.previousLabels
    · exact (ite_eq_left (membership.mpr chosen)).trans (ite_eq_left chosen).symm
    · exact (ite_eq_right (fun h => chosen (membership.mp h))).trans (ite_eq_right chosen).symm
  · have natural := cumulant.natural (previousNames sigma rootImage source)
      (definition514MarkedLabelConfigurationOfFull d (target sigma rootImage source) initial)
    refine natural.trans ?_
    apply congrArg (cumulant.value source.previousLabels)
    funext label
    exact congrArg (fun line : source.molecule.1.data.incidence.Line => initial line.val)
      (previousLine_read sigma rootImage source label)

variable {two : 2 ≤ parameters.Lambda}
  (first : ActualMarkedScalarPresentation source two)
  (second : ActualMarkedScalarPresentation (target sigma rootImage source) two)

private def actualIso : MoleculeDataIso first.markedNone.molecule.1.data second.markedNone.molecule.1.data :=
  first.noneIso.dataIso.symm.trans second.noneIso.dataIso

private theorem actualIso_line (line : source.molecule.1.data.incidence.Line) :
    (actualIso sigma rootImage source first second).incidenceIso.lineEquiv
        (first.noneIso.dataIso.incidenceIso.lineEquiv line) =
      second.noneIso.dataIso.incidenceIso.lineEquiv line := by
  change second.noneIso.dataIso.incidenceIso.lineEquiv
    (first.noneIso.dataIso.incidenceIso.lineEquiv.symm
      (first.noneIso.dataIso.incidenceIso.lineEquiv line)) = _
  rw [Equiv.symm_apply_apply]

private theorem actualIso_order
    (ordered : ∀ a b : source.molecule.1.data.incidence.Line,
      sigma (source.molecule.1.labels a) < sigma (source.molecule.1.labels b) ↔
        source.molecule.1.labels a < source.molecule.1.labels b)
    (a b : first.markedNone.molecule.1.data.incidence.Line) :
    second.markedNone.molecule.1.labels
          ((actualIso sigma rootImage source first second).incidenceIso.lineEquiv a) <
        second.markedNone.molecule.1.labels
          ((actualIso sigma rootImage source first second).incidenceIso.lineEquiv b) ↔
      first.markedNone.molecule.1.labels a < first.markedNone.molecule.1.labels b := by
  let oldA := first.noneIso.dataIso.incidenceIso.lineEquiv.symm a
  let oldB := first.noneIso.dataIso.incidenceIso.lineEquiv.symm b
  have targetOrder := second.order oldA oldB
  have sourceOrder := first.order oldA oldB
  have cancelA := first.noneIso.dataIso.incidenceIso.lineEquiv.apply_symm_apply a
  have cancelB := first.noneIso.dataIso.incidenceIso.lineEquiv.apply_symm_apply b
  erw [cancelA, cancelB] at sourceOrder
  exact targetOrder.trans ((ordered oldA oldB).trans sourceOrder.symm)

private theorem actualIso_configuration {d : ℕ}
    (initial : Configuration d second.markedNone.molecule.1.data.incidence.lineCount) :
    first.noneIso.dataIso.configurationEquiv d
        ((actualIso sigma rootImage source first second).configurationEquiv d initial) =
      second.noneIso.dataIso.configurationEquiv d initial := by
  funext index
  let line : source.molecule.1.data.incidence.Line := Identity.equivFin.symm index
  change initial ((actualIso sigma rootImage source first second).incidenceIso.lineEquiv
      (Identity.equivFin.symm (first.noneIso.dataIso.incidenceIso.lineEquiv line).val)).val =
    initial (second.noneIso.dataIso.incidenceIso.lineEquiv line).val
  have cancel := Identity.equivFin.symm_apply_apply (first.noneIso.dataIso.incidenceIso.lineEquiv line)
  erw [cancel, actualIso_line sigma rootImage source first second line]

private theorem actualIso_root {d : ℕ} (z : Definition514RootLabelConfiguration d R) :
    (actualIso sigma rootImage source first second).rootConfigurationMeasurableEquiv d
        ((second.noneIso.dataIso.rootConfigurationMeasurableEquiv d).symm
          (definition514RootConfigurationOfLabels d (target sigma rootImage source) z)) =
      (first.noneIso.dataIso.rootConfigurationMeasurableEquiv d).symm
        (definition514RootConfigurationOfLabels d source (rootRead sigma rootImage z)) := by
  apply (first.noneIso.dataIso.rootConfigurationMeasurableEquiv d).injective
  have cancel := (first.noneIso.dataIso.rootConfigurationMeasurableEquiv d).apply_symm_apply
    (definition514RootConfigurationOfLabels d source (rootRead sigma rootImage z))
  erw [cancel]
  funext root
  simp only [MoleculeDataIso.rootConfigurationMeasurableEquiv_apply,
    MoleculeDataIso.rootConfigurationMeasurableEquiv_symm_apply]
  have roots : (actualIso sigma rootImage source first second).rootLineEquiv
      (first.noneIso.dataIso.rootLineEquiv root) = second.noneIso.dataIso.rootLineEquiv root := by
    apply Subtype.ext
    exact actualIso_line sigma rootImage source first second root.val
  erw [roots, second.noneIso.dataIso.rootLineEquiv.symm_apply_apply]
  rfl

/-- Changing the actual root carrier by a relabeling that preserves the
complete line order transports the original signed presentation integral
at AE literal target roots. Every marked input and coefficient is retained. -/
theorem ae_actualMarkedPresentedScalar_ordered_root_transport
    (ordered : ∀ a b : source.molecule.1.data.incidence.Line,
      sigma (source.molecule.1.labels a) < sigma (source.molecule.1.labels b) ↔
        source.molecule.1.labels a < source.molecule.1.labels b)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
    (fA : PhasePoint d → ℝ) (cumulant : Definition514RelabelingCoherentCumulant d) :
    ∀ᵐ z : Definition514RootLabelConfiguration d R ∂volume,
      presentedScalar second hd positive tau fA
          (cumulant.value (target sigma rootImage source).previousLabels) z =
        presentedScalar first hd positive tau fA (cumulant.value source.previousLabels)
          (rootRead sigma rootImage z) := by
  let firstSplit := actualRealizedPairSplit two first.pair
  let secondSplit := actualRealizedPairSplit two second.pair
  let firstRoots := actualRealizedPairSplit_hasPaperRoots two first.pair
  let secondRoots := actualRealizedPairSplit_hasPaperRoots two second.pair
  let iso := actualIso sigma rootImage source first second
  let firstInput := definition514MarkedEquation542Input d first.markedNone fA
    (first.pullbackCumulant d (cumulant.value source.previousLabels))
  let secondInput := definition514MarkedEquation542Input d second.markedNone fA
    (second.pullbackCumulant d (cumulant.value (target sigma rootImage source).previousLabels))
  have inputs : (fun initial => firstInput (iso.configurationEquiv d initial)) = secondInput := by
    funext initial
    calc
      firstInput (iso.configurationEquiv d initial) =
          definition514MarkedEquation542Input d source fA (cumulant.value source.previousLabels)
            (first.noneIso.dataIso.configurationEquiv d (iso.configurationEquiv d initial)) :=
        first.input_readback d fA (cumulant.value source.previousLabels) _
      _ = definition514MarkedEquation542Input d source fA (cumulant.value source.previousLabels)
          (second.noneIso.dataIso.configurationEquiv d initial) :=
        congrArg _ (actualIso_configuration sigma rootImage source first second initial)
      _ = definition514MarkedEquation542Input d (target sigma rootImage source) fA
          (cumulant.value (target sigma rootImage source).previousLabels)
          (second.noneIso.dataIso.configurationEquiv d initial) :=
        (markedInput_read sigma rootImage source fA cumulant _).symm
      _ = secondInput initial :=
        (second.input_readback d fA (cumulant.value (target sigma rootImage source).previousLabels) initial).symm
  have natural := ae_markedActualRootIntegral_ordered (first := firstSplit) (second := secondSplit)
    first.small second.small first.markedNone.previousLabels second.markedNone.previousLabels
    firstRoots secondRoots none none iso
    (actualIso_order sigma rootImage source first second ordered) hd positive tau firstInput
  erw [inputs] at natural
  let rootMap := second.noneIso.dataIso.rootConfigurationMeasurableEquiv d
  have preserving := ((second.noneIso.dataIso.measurePreserving_rootConfigurationMeasurableEquiv d).symm
    rootMap).comp (rootLabels_preserving (target sigma rootImage source) d)
  filter_upwards [preserving.quasiMeasurePreserving.ae natural] with z equal
  have roots := actualIso_root sigma rootImage source first second z
  erw [roots] at equal
  exact equal.symm

end
end Boltzmann.HardSphere.Section5ActualAE.Topological
