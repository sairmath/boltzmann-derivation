module

public import Boltzmann.HardSphere.Section5CanonicalProductCoordinates
public import Boltzmann.HardSphere.Section5ActualSymmetricDensityRepresentative

/-!
# Original symmetric density in arbitrary retained coordinates

The original selected line labels and literal complement form a permutation
of all particle labels. AE symmetry and the existing product chart therefore
identify the native complementary marginal with the original standard tail.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.HardSphere.Section5ActualAE.Topological
open Classical MeasureTheory Boltzmann.Molecule Boltzmann.Statistical Section4ActualAE
open scoped NNReal
noncomputable section
local instance marginalSymmetryComplementFintype {N : ℕ} (lambda : Definition51ParticleSubset N) :
    Fintype (Definition51ComplementLabel lambda) := Subtype.fintype _

/-- AE symmetry of the original full density identifies the literal
complementary marginal in any physical molecule labeling with its standard
factorial-tail marginal. No coordinate coherence assumption is needed. -/
theorem ae_canonicalComplementMarginal_eq_standardTail
    {d ell k : ℕ} (M : Definition57OneLayerMolecule ell)
    (bounds : ∀ line, M.molecule.labels line ∈ Finset.Icc 1 (M.molecule.data.incidence.lineCount + k))
    (density : Definition51FullConfiguration d (M.molecule.data.incidence.lineCount + k) → ℝ)
    (symmetric : ∀ permutation : Equiv.Perm (Definition46ParticleLabel (M.molecule.data.incidence.lineCount + k)),
      (fun initial => density (fun label => initial (permutation label))) =ᵐ[volume] density) :
    ∀ᵐ head : Configuration d M.molecule.data.incidence.lineCount ∂volume,
      (∫ complement : Definition51ComplementConfiguration d
        (definition510Equation517LabeledMoleculeParticleSubset (M.molecule.data.incidence.lineCount + k) M.molecule),
        density ((canonicalProductCoordinates M bounds d).symm (head, complement))) =
      ∫ tail : Configuration d k, density ((definition51FullConfigurationMeasurableEquiv d
        (M.molecule.data.incidence.lineCount + k)).symm (appendConfiguration head tail)) := by
  let m := M.molecule.data.incidence.lineCount
  let subset := definition510Equation517LabeledMoleculeParticleSubset (m + k) M.molecule
  let Complement := Definition51ComplementLabel subset
  let lineIndex : Fin m ≃ Definition51SubsetLabel subset := Identity.equivFin.symm.trans
    (definition510Equation517LabeledMoleculeLineLabelEquiv M.molecule (by
      intro label member
      obtain ⟨line, rfl⟩ := (M.molecule.labels.mem_labelSet label).mp member
      exact bounds line))
  let sumIndex : Fin m ⊕ Complement ≃ Definition46ParticleLabel (m + k) :=
    (Equiv.sumCongr lineIndex (Equiv.refl Complement)).trans (Equiv.sumCompl (fun label => label ∈ subset))
  let labels := definition46ParticleLabelEquivFin (m + k)
  have count := Fintype.card_congr (sumIndex.trans labels)
  simp only [Fintype.card_sum, Fintype.card_fin] at count
  have complementCount : Fintype.card Complement = k := by omega
  let tailIndex : Complement ≃ Fin k := (Fintype.equivFin Complement).trans (finCongr complementCount)
  let fullIndex : Fin (m + k) ≃ Definition46ParticleLabel (m + k) :=
    finSumFinEquiv.symm.trans ((Equiv.sumCongr (Equiv.refl (Fin m)) tailIndex.symm).trans sumIndex)
  let permutation := labels.trans fullIndex
  let chart := canonicalProductCoordinates M bounds d
  let tailChart := MeasurableEquiv.piCongrLeft (fun _ : Fin k => PhasePoint d) tailIndex
  have tailMP : MeasurePreserving tailChart volume volume :=
    volume_measurePreserving_piCongrLeft (fun _ : Fin k => PhasePoint d) tailIndex
  have read (head : Configuration d m) (tail : Complement → PhasePoint d) :
      (fun label => chart.symm (head, tail) (permutation label)) =
      (definition51FullConfigurationMeasurableEquiv d (m + k)).symm (appendConfiguration head (tailChart tail)) := by
    funext label
    obtain ⟨particle, rfl⟩ := labels.symm.surjective label
    change chart.symm (head, tail) (fullIndex (labels (labels.symm particle))) =
      appendConfiguration head (tailChart tail) (labels (labels.symm particle))
    rw [labels.apply_symm_apply]
    refine Fin.addCases (fun left => ?_) (fun right => ?_) particle
    · have selected := congrFun (canonicalProductCoordinates_fst M bounds (chart.symm (head, tail))) left
      change (chart (chart.symm (head, tail))).1 left = _ at selected
      rw [chart.apply_symm_apply] at selected
      simp only [fullIndex, Equiv.trans_apply, finSumFinEquiv_symm_apply_castAdd,
        Equiv.sumCongr_apply, Sum.map_inl, Equiv.refl_apply, sumIndex, appendConfiguration_castAdd]
      exact selected.symm
    · have frozen := canonicalProductCoordinates_snd M bounds (chart.symm (head, tail)) (tailIndex.symm right)
      change (chart (chart.symm (head, tail))).2 (tailIndex.symm right) = _ at frozen
      rw [chart.apply_symm_apply] at frozen
      have tailRead := MeasurableEquiv.piCongrLeft_apply_apply tailIndex
        (β := fun _ : Fin k => PhasePoint d) tail (tailIndex.symm right)
      rw [Equiv.apply_symm_apply] at tailRead
      simp only [fullIndex, Equiv.trans_apply, finSumFinEquiv_symm_apply_natAdd,
        Equiv.sumCongr_apply, Sum.map_inr, sumIndex, Equiv.refl_apply, appendConfiguration_natAdd]
      exact frozen.symm.trans tailRead.symm
  haveI : SigmaFinite (volume : Measure (Configuration d m)) := Measure.pi.sigmaFinite _
  haveI : SigmaFinite (volume : Measure (Complement → PhasePoint d)) := Measure.pi.sigmaFinite _
  have joint := ((canonicalProductCoordinates_measurePreserving M bounds d).symm chart).quasiMeasurePreserving.ae
    (symmetric permutation)
  filter_upwards [Measure.ae_ae_of_ae_prod joint] with head equal
  calc
    _ = ∫ tail : Complement → PhasePoint d,
        density ((definition51FullConfigurationMeasurableEquiv d (m + k)).symm
          (appendConfiguration head (tailChart tail))) := by
      apply integral_congr_ae
      filter_upwards [equal] with tail law
      change density (fun label => chart.symm (head, tail) (permutation label)) = density (chart.symm (head, tail)) at law
      rw [read] at law
      exact law.symm
    _ = _ := tailMP.integral_comp tailChart.measurableEmbedding
      (fun tail : Configuration d k => density ((definition51FullConfigurationMeasurableEquiv d (m + k)).symm
        (appendConfiguration head tail)))

/-- The original actual previous-layer density supplies this symmetry;
the resulting input is exactly the original standard actual sector tail. -/
theorem ae_actualPreviousCanonicalMarginal_eq_standardTail
    {d ell k : ℕ} (M : Definition57OneLayerMolecule ell)
    (bounds : ∀ line, M.molecule.labels line ∈ Finset.Icc 1 (M.molecule.data.incidence.lineCount + k))
    (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (caps : ℕ → ℕ) (Gamma : ℕ) (tau : ℝ≥0) (L : ℕ) (f0 : OneParticleProbabilityDensity d) :
    ∀ᵐ head : Configuration d M.molecule.data.incidence.lineCount ∂volume,
      (∫ complement : Definition51ComplementConfiguration d
        (definition510Equation517LabeledMoleculeParticleSubset (M.molecule.data.incidence.lineCount + k) M.molecule),
        actualPreviousLayerDensity hd positive caps Gamma tau L f0 _
          ((canonicalProductCoordinates M bounds d).symm (head, complement))) =
      ∫ tail : Configuration d k, actualTruncatedInitialSector hd positive caps Gamma tau L f0
        (M.molecule.data.incidence.lineCount + k) (appendConfiguration head tail) := by
  have original := ae_canonicalComplementMarginal_eq_standardTail M bounds
    (actualPreviousLayerDensity hd positive caps Gamma tau L f0 _)
    (ae_actualPreviousLayerDensity_symmetric hd positive caps Gamma tau L f0)
  simpa only [actualPreviousLayerDensity, definition51FullConfigurationMeasurableEquiv_apply,
    ← definition51FullConfigurationMeasurableEquiv_apply, MeasurableEquiv.apply_symm_apply] using original

end
end Boltzmann.HardSphere.Section5ActualAE.Topological
