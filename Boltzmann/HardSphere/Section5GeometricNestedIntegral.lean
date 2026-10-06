module

public import Boltzmann.HardSphere.Section5GeometricFiberIntegral

/-!
# Fubini for two actual geometric source steps

The joint kernel is built from both actual source operators, their literal
birth inputs, physical root readers, nonroot measures, and epsilon factors.
Its L1 domain and AE integrability of the inner input sections remain
explicit analytic conditions. This proves an interchange, not those bounds
or the unmasked whole-molecule identity (5.88).
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Section5GeometricNestedIntegral
open Classical Boltzmann.Molecule MeasureTheory
open Section5GeometricCSourceWeight Definition322323GeometricDynamicsIntegral
open scoped NNReal BigOperators
noncomputable section

/-- The literal integrand of an actual mixed source step, including its
original epsilon factor. Both root and nonroot coordinates are unchanged. -/
def sourceStepKernel (M : LabeledMolecule) (deleted : AllODeletedCMolecule M.data)
    (previous Q : Finset ℕ) (included : previous ⊆ M.labels.labelSet)
    (roots : M.labels.rootLabelSet M.data.layers = Q)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (tau : PositiveLayerWidth) (factor : PhasePoint d → ℝ)
    (prior : LabelConfiguration d previous → ℝ) (root : LabelConfiguration d Q)
    (nonroot : MoleculeNonrootConfiguration d M.data) : ℝ :=
  associatedIntegralEpsilonFactor d M.data epsilon *
    geometricUnsignedOperator deleted (MoleculeDataIso.canonicalNormalizedLineLabeling M.data)
      hd positive tau (sourceInput M previous included factor prior)
      (assembleMoleculeConfiguration (MoleculeDataIso.canonicalNormalizedLineLabeling M.data)
        (rootConfigurationFromLabels M roots root, nonroot))

private theorem integral_sourceStepKernel
    (M : LabeledMolecule) (deleted : AllODeletedCMolecule M.data)
    (previous Q : Finset ℕ) (included : previous ⊆ M.labels.labelSet)
    (roots : M.labels.rootLabelSet M.data.layers = Q)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (tau : PositiveLayerWidth) (factor : PhasePoint d → ℝ)
    (prior : LabelConfiguration d previous → ℝ) (root : LabelConfiguration d Q) :
    (∫ nonroot, sourceStepKernel M deleted previous Q included roots hd positive tau factor prior root nonroot) =
      Section5GeometricMixedSourceWeight.sourceStep M deleted previous Q included roots hd positive tau factor prior root := by
  exact integral_const_mul _ _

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

private theorem ae_sourceStep_integral
    (M : LabeledMolecule) (deleted : AllODeletedCMolecule M.data)
    (previous Q : Finset ℕ) (included : previous ⊆ M.labels.labelSet)
    (roots : M.labels.rootLabelSet M.data.layers = Q)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (tau : PositiveLayerWidth) (factor : PhasePoint d → ℝ)
    {A : Type*} [MeasurableSpace A] (measure : Measure A) [SFinite measure]
    (kernel : LabelConfiguration d previous → A → ℝ)
    (sections : ∀ᵐ initial : Configuration d M.data.incidence.lineCount ∂volume,
      Integrable (fun parameter => sourceInput M previous included factor
        (fun root => kernel root parameter) initial) measure) :
    ∀ᵐ root : LabelConfiguration d Q ∂volume,
      let joint := fun paired : MoleculeNonrootConfiguration d M.data × A =>
        sourceStepKernel M deleted previous Q included roots hd positive tau factor
          (fun previousRoot => kernel previousRoot paired.2) root paired.1
      Integrable joint (volume.prod measure) →
      Section5GeometricMixedSourceWeight.sourceStep M deleted previous Q included roots hd positive tau factor
        (fun previousRoot => ∫ parameter, kernel previousRoot parameter ∂measure) root =
        ∫ paired, joint paired ∂volume.prod measure := by
  let labels := MoleculeDataIso.canonicalNormalizedLineLabeling M.data
  let input := fun initial parameter => sourceInput M previous included factor
    (fun previousRoot => kernel previousRoot parameter) initial
  have operators := ae_geometricUnsignedOperator_integral deleted labels hd positive tau measure input sections
  haveI : SigmaFinite (volume : Measure (MoleculeRootConfiguration d M.data)) := Measure.pi.sigmaFinite _
  haveI : SigmaFinite (volume : Measure (MoleculeNonrootConfiguration d M.data)) := Measure.pi.sigmaFinite _
  let chart := moleculeConfigurationSplitMeasurableEquiv d M.data labels
  have inversePreserving : MeasurePreserving chart.symm
      ((volume : Measure (MoleculeRootConfiguration d M.data)).prod
        (volume : Measure (MoleculeNonrootConfiguration d M.data)))
      (volume : Measure (Configuration d M.data.incidence.lineCount)) :=
    (measurePreserving_moleculeConfigurationSplitMeasurableEquiv d M.data labels).symm
  have sliced := Measure.ae_ae_of_ae_prod (inversePreserving.quasiMeasurePreserving.ae operators)
  filter_upwards [(rootFromLabels_preserving M roots d).quasiMeasurePreserving.ae sliced] with root good
  intro joint integrable
  have inputEq : (fun initial => ∫ parameter, input initial parameter ∂measure) =
      sourceInput M previous included factor (fun previousRoot => ∫ parameter, kernel previousRoot parameter ∂measure) := by
    funext initial
    exact integral_const_mul _ _
  calc
    _ = ∫ nonroot, sourceStepKernel M deleted previous Q included roots hd positive tau factor
        (fun previousRoot => ∫ parameter, kernel previousRoot parameter ∂measure) root nonroot :=
      (integral_sourceStepKernel _ _ _ _ _ _ _ _ _ _ _ _).symm
    _ = ∫ nonroot, ∫ parameter, joint (nonroot, parameter) ∂measure := by
      apply integral_congr_ae
      filter_upwards [good] with nonroot equal
      rw [inputEq] at equal
      change geometricUnsignedOperator deleted labels hd positive tau
          (sourceInput M previous included factor (fun previousRoot => ∫ parameter, kernel previousRoot parameter ∂measure))
          (assembleMoleculeConfiguration labels (rootConfigurationFromLabels M roots root, nonroot)) =
        ∫ parameter, geometricUnsignedOperator deleted labels hd positive tau
          (input · parameter)
          (assembleMoleculeConfiguration labels (rootConfigurationFromLabels M roots root, nonroot)) ∂measure at equal
      change associatedIntegralEpsilonFactor d M.data epsilon * _ =
        ∫ parameter, associatedIntegralEpsilonFactor d M.data epsilon * _ ∂measure
      rw [equal, integral_const_mul]
    _ = _ := integral_integral integrable

/-- TWO genuine source steps become one joint nonroot integral on its
actual L1 domain. The inner input sections must be AE integrable; their
exceptional supported images are removed by the proved physical theorem.
Both epsilon factors, both birth factors, every root and every original
geometric support indicator occur in the displayed joint kernel. -/
theorem ae_sourceStep_twoStep
    (first second : LabeledMolecule)
    (firstDeleted : AllODeletedCMolecule first.data) (secondDeleted : AllODeletedCMolecule second.data)
    (previous middle Q : Finset ℕ)
    (firstIncluded : previous ⊆ first.labels.labelSet) (secondIncluded : middle ⊆ second.labels.labelSet)
    (firstRoots : first.labels.rootLabelSet first.data.layers = middle)
    (secondRoots : second.labels.rootLabelSet second.data.layers = Q)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
    (firstFactor secondFactor : PhasePoint d → ℝ) (prior : LabelConfiguration d previous → ℝ)
    (sections : ∀ᵐ initial : Configuration d second.data.incidence.lineCount ∂volume,
      Integrable (fun firstNonroot => sourceInput second middle secondIncluded secondFactor
        (fun middleRoot => sourceStepKernel first firstDeleted previous middle firstIncluded firstRoots
          hd positive tau firstFactor prior middleRoot firstNonroot) initial) volume) :
    ∀ᵐ root : LabelConfiguration d Q ∂volume,
      let joint := fun paired : MoleculeNonrootConfiguration d second.data × MoleculeNonrootConfiguration d first.data =>
        sourceStepKernel second secondDeleted middle Q secondIncluded secondRoots hd positive tau secondFactor
          (fun middleRoot => sourceStepKernel first firstDeleted previous middle firstIncluded firstRoots
            hd positive tau firstFactor prior middleRoot paired.2) root paired.1
      Integrable joint (volume.prod volume) →
      Section5GeometricMixedSourceWeight.sourceStep second secondDeleted middle Q secondIncluded secondRoots
        hd positive tau secondFactor
        (Section5GeometricMixedSourceWeight.sourceStep first firstDeleted previous middle firstIncluded firstRoots
          hd positive tau firstFactor prior) root = ∫ paired, joint paired ∂volume.prod volume := by
  haveI : SigmaFinite (volume : Measure (MoleculeNonrootConfiguration d first.data)) := Measure.pi.sigmaFinite _
  have result := ae_sourceStep_integral second secondDeleted middle Q secondIncluded secondRoots
    hd positive tau secondFactor volume
    (sourceStepKernel first firstDeleted previous middle firstIncluded firstRoots hd positive tau firstFactor prior)
    sections
  simpa only [integral_sourceStepKernel] using result

end
end Boltzmann.HardSphere.Section5GeometricNestedIntegral
