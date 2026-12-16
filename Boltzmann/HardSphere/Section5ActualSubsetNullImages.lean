module

public import Boltzmann.HardSphere.Section5ActualSubsetEquation56
public import Boltzmann.HardSphere.Section5GeometricSourceNullImages

/-!
# Actual subset dynamics preserve outer-null images with frozen complement

Use the existing selected-flow product law in the exact physical split
chart. The molecular line count only supplies the already present finite
coordinate chart; no new flow or exceptional representative is constructed.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.HardSphere.Section5ActualAE.Topological
open Classical MeasureTheory Boltzmann.Molecule
open scoped NNReal
noncomputable section

variable {d N ell : ℕ} (M : Definition53OneLayerCMolecule N ell)
  (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (Lambda Gamma : ℕ)

private theorem selectedProduct_null {R : Type*} [MeasureSpace R] [SFinite (volume : Measure R)]
    (query : ℝ≥0) (bad : Set (Configuration d (actualSubsetParticleCount M.particleSet) × R))
    (null : volume bad = 0) :
    volume ((fun paired : Configuration d (actualSubsetParticleCount M.particleSet) × R =>
      ((alexanderModifiedDynamicsRegularRealization hd positive
        (section4CausalHistoryGoverning .particleLineCount Lambda Gamma)).trajectory paired.1 query, paired.2)) '' bad) = 0 := by
  have count : actualSubsetParticleCount M.particleSet = M.data.incidence.lineCount := by
    simpa only [Fintype.card_fin] using (Fintype.card_congr M.lineToSubsetIndexEquiv).symm
  revert bad
  rw [count]
  intro bad null
  exact Section15StructuralEngine.Section5GeometricSourceNullImages.volume_selected_prod_image_of_null
    (data := M.data) Identity.equivFin hd positive query
    (section4CausalHistoryGoverning .particleLineCount Lambda Gamma) bad null

/-- Every outer-null ambient set has outer-null image under the actual
subset flow, including its selected exceptional fallback and frozen labels. -/
theorem actualSubsetExtendedFlow_null_image (query : ℝ≥0)
    (bad : Set (Definition51FullConfiguration d N)) (null : volume bad = 0) :
    volume (actualSubsetExtendedFlow M.particleSet hd positive Lambda Gamma query '' bad) = 0 := by
  letI : SigmaFinite (volume : Measure (PhasePoint d)) := by
    change SigmaFinite ((volume : Measure (Position d)).prod (volume : Measure (Velocity d)))
    infer_instance
  letI : Fintype (Definition51ComplementLabel M.particleSet) :=
    Subtype.fintype (fun label => label ∉ M.particleSet)
  letI : MeasureSpace (Definition51ComplementConfiguration d M.particleSet) := MeasureSpace.pi
  letI : MeasureSpace (Configuration d (actualSubsetParticleCount M.particleSet) ×
      Definition51ComplementConfiguration d M.particleSet) := Measure.prod.measureSpace
  letI : SigmaFinite (volume : Measure (Definition51ComplementConfiguration d M.particleSet)) := by
    rw [volume_pi]
    exact Measure.pi.sigmaFinite _
  let chart := (definition51SplitConfigurationMeasurableEquiv d M.particleSet).trans
    ((definition51SubsetConfigurationMeasurableEquiv d M.particleSet).prodCongr
      (MeasurableEquiv.refl (Definition51ComplementConfiguration d M.particleSet)))
  have preserving : MeasurePreserving chart volume volume :=
    ((measurePreserving_definition51SubsetConfigurationEquiv d M.particleSet).prod
      (MeasurePreserving.id (volume : Measure (Definition51ComplementConfiguration d M.particleSet)))).comp
      (measurePreserving_definition51SplitConfigurationMeasurableEquiv d M.particleSet)
  have inputNull : volume (chart '' bad) = 0 := by
    rw [chart.image_eq_preimage_symm]
    exact (preserving.symm chart).quasiMeasurePreserving.preimage_null null
  have evolvedNull := selectedProduct_null M hd positive Lambda Gamma query (chart '' bad) inputNull
  have updated (initial : Definition51FullConfiguration d N) :
      chart (actualSubsetExtendedFlow M.particleSet hd positive Lambda Gamma query initial) =
        ((alexanderModifiedDynamicsRegularRealization hd positive
          (section4CausalHistoryGoverning .particleLineCount Lambda Gamma)).trajectory (chart initial).1 query,
          (chart initial).2) := by
    have splitMerge := (definition51SplitConfiguration M.particleSet).apply_symm_apply
      (partialTrajectory hd positive Lambda Gamma M.particleSet
        (definition51RestrictConfiguration M.particleSet initial) query,
        definition51RestrictComplementConfiguration M.particleSet initial)
    apply Prod.ext
    · change (definition51SubsetConfigurationEquiv d M.particleSet)
        (definition51RestrictConfiguration M.particleSet
          (actualSubsetExtendedFlow M.particleSet hd positive Lambda Gamma query initial)) = _
      have selectedRead : definition51RestrictConfiguration M.particleSet
          (actualSubsetExtendedFlow M.particleSet hd positive Lambda Gamma query initial) =
          partialTrajectory hd positive Lambda Gamma M.particleSet
            (definition51RestrictConfiguration M.particleSet initial) query :=
        congrArg Prod.fst splitMerge
      rw [selectedRead]
      exact (definition51SubsetConfigurationEquiv d M.particleSet).apply_symm_apply _
    · change definition51RestrictComplementConfiguration M.particleSet
        (actualSubsetExtendedFlow M.particleSet hd positive Lambda Gamma query initial) =
          definition51RestrictComplementConfiguration M.particleSet initial
      exact congrArg Prod.snd splitMerge
  apply measure_mono_null ?_ (preserving.quasiMeasurePreserving.preimage_null evolvedNull)
  rintro output ⟨initial, inBad, rfl⟩
  exact ⟨chart initial, ⟨initial, inBad, rfl⟩, (updated initial).symm⟩

end
end Boltzmann.HardSphere.Section5ActualAE.Topological
