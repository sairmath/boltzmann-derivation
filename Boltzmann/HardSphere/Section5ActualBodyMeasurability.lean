module

public import Boltzmann.HardSphere.Section5ActualTruncatedSupportMeasurability
public import Boltzmann.HardSphere.Section5SubsetMoleculeNormalization

/-!
# Null measurability of the original Definition 5.3 body event

The literal subset input is pulled back through its existing finite label
chart. Actual causal covariance identifies the molecule trajectory on one
ambient conull set, before all times. The body event is exactly existence
of an original reduction with the prescribed particle-line labeling.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.HardSphere.Section5ActualAE.Topological
open Classical MeasureTheory Boltzmann.Molecule
open scoped NNReal
noncomputable section

/-- The original restricted input in the molecule's own line coordinates. -/
def actualMoleculeInitial {d N ell : ℕ} (M : Definition53OneLayerCMolecule N ell)
    (initial : Definition51FullConfiguration d N) : Configuration d M.data.incidence.lineCount :=
  fun particle => definition51SubsetConfigurationEquiv d M.particleSet
    (definition51RestrictConfiguration M.particleSet initial) (M.lineToSubsetIndexEquiv particle)

private theorem nativeInput_quasiMeasurePreserving
    {d N ell : ℕ} (M : Definition53OneLayerCMolecule N ell) :
    MeasureTheory.QuasiMeasurePreserving
      (fun initial : Definition51FullConfiguration d N =>
        definition51SubsetConfigurationEquiv d M.particleSet
          (definition51RestrictConfiguration M.particleSet initial)) volume volume := by
  have composed := (measurePreserving_definition51FullConfigurationEquiv d
    (actualSubsetParticleCount M.particleSet)).quasiMeasurePreserving.comp
      (actualSubsetPhysicalOutput_quasiMeasurePreserving (d := d) M.particleSet)
  simpa only [Function.comp_def, actualSubsetPhysicalChart, Equiv.trans_apply,
    Equiv.apply_symm_apply] using composed

/-- The actual molecule input chart pulls null events back to the original
ambient volume, including molecules on proper particle subsets. -/
theorem actualMoleculeInitial_quasiMeasurePreserving
    {d N ell : ℕ} (M : Definition53OneLayerCMolecule N ell) :
    MeasureTheory.QuasiMeasurePreserving (actualMoleculeInitial (d := d) M) volume volume := by
  have chart : MeasurePreserving
      (fun initial : Configuration d (actualSubsetParticleCount M.particleSet) =>
        fun particle => initial (M.lineToSubsetIndexEquiv particle)) volume volume := by
    convert volume_measurePreserving_piCongrLeft
      (fun _ : Fin M.data.incidence.lineCount => PhasePoint d)
      M.lineToSubsetIndexEquiv.symm using 1
    funext initial particle
    simpa only [Equiv.symm_apply_apply] using
      (MeasurableEquiv.piCongrLeft_apply_apply M.lineToSubsetIndexEquiv.symm
        (β := fun _ : Fin M.data.incidence.lineCount => PhasePoint d)
        initial (M.lineToSubsetIndexEquiv particle)).symm
  exact chart.quasiMeasurePreserving.comp (nativeInput_quasiMeasurePreserving M)

/-- The molecule's actual partial trajectory is the actual causal
selection on its original line input, on one ambient conull set. -/
theorem ae_moleculePartialTrajectory_eq_lineSelection
    {d N ell : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (Lambda Gamma : ℕ) (M : Definition53OneLayerCMolecule N ell) :
    ∀ᵐ initial : Definition51FullConfiguration d N ∂volume,
      moleculePartialTrajectory hd positive Lambda Gamma M initial =
        (alexanderModifiedDynamicsRegularRealization hd positive
          (section4CausalHistoryGoverning .particleLineCount Lambda Gamma)).trajectory
          (actualMoleculeInitial M initial) := by
  filter_upwards [(nativeInput_quasiMeasurePreserving (d := d) M).ae
    (ae_actualCausalTrajectory_equiv hd positive Lambda Gamma M.lineToSubsetIndexEquiv)]
    with initial same
  funext time particle
  exact (same time particle).symm

private theorem body_iff_namedReduction
    {d N ell : ℕ} {epsilon : ℝ} {tau : ℝ≥0}
    (M : Definition53OneLayerCMolecule N ell)
    (gamma : RawTrajectory d M.data.incidence.lineCount) :
    TopologicalMoleculeEvent (epsilon := epsilon) tau M gamma ↔
      ∃ r : AssociatedTopologicalReduction M.data epsilon gamma tau,
        r.lineParticleEquiv = Identity.equivFin := by
  constructor
  · rintro ⟨witness⟩
    exact ⟨witness.reduction, witness.lineParticleEquiv_eq⟩
  · rintro ⟨r, named⟩
    refine ⟨⟨r, ?_⟩⟩
    intro edge
    rw [r.segmentPiece_particle_eq_lineParticle]
    exact DFunLike.congr_fun named (M.data.incidence.lineOfEdge edge)

/-- The actual Definition 5.3 BODY support on the original ambient input
is null measurable; no support or measurability assumption remains. -/
theorem nullMeasurableSet_actualTopologicalMoleculeEvent
    {d N ell : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (Lambda Gamma : ℕ) (capPositive : 1 ≤ Lambda) (tau : PositiveLayerWidth)
    (M : Definition53OneLayerCMolecule N ell) :
    NullMeasurableSet
      {initial : Definition51FullConfiguration d N |
        actualTopologicalMoleculeEvent hd positive Lambda Gamma tau.1 M initial} volume := by
  have lowest : 1 ≤ M.data.layers.bounds.ellLo := M.lowestLayer_eq.symm ▸ M.layer_positive
  have native := M.wellFormed.section5_nullMeasurableSet_actualTruncatedReductionSupport
    hd positive M.isCMolecule lowest Identity.equivFin tau Lambda Gamma capPositive
  apply (native.preimage (actualMoleculeInitial_quasiMeasurePreserving (d := d) M)).congr
  filter_upwards [ae_moleculePartialTrajectory_eq_lineSelection hd positive Lambda Gamma M]
    with initial same
  apply propext
  change (∃ r : AssociatedTopologicalReduction M.data epsilon
      ((alexanderModifiedDynamicsRegularRealization hd positive
        (section4CausalHistoryGoverning .particleLineCount Lambda Gamma)).trajectory
        (actualMoleculeInitial M initial)) tau.1, r.lineParticleEquiv = Identity.equivFin) ↔
    TopologicalMoleculeEvent tau.1 M (moleculePartialTrajectory hd positive Lambda Gamma M initial)
  rw [same, body_iff_namedReduction]

/-- The literal real BODY indicator is AE measurable on ordinary ambient
configuration volume. -/
theorem aemeasurable_actualTopologicalMoleculeIndicator
    {d N ell : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (Lambda Gamma : ℕ) (capPositive : 1 ≤ Lambda) (tau : PositiveLayerWidth)
    (M : Definition53OneLayerCMolecule N ell) :
    AEMeasurable (actualTopologicalMoleculeIndicator hd positive Lambda Gamma tau.1 M)
      (volume : Measure (Definition51FullConfiguration d N)) := by
  exact (aemeasurable_const : AEMeasurable (fun _ : Definition51FullConfiguration d N => (1 : ℝ)) volume).indicator₀
    (nullMeasurableSet_actualTopologicalMoleculeEvent hd positive Lambda Gamma capPositive tau M)

end
end Boltzmann.HardSphere.Section5ActualAE.Topological
