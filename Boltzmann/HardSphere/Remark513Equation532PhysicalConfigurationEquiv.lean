module

public import Boltzmann.HardSphere.Remark513Equation532PhysicalChartCriterion

/-!
# Configuration transport in physical normalized charts

The carrier-exact equation-(5.15) transport uses the finite-coordinate
equivalence induced by the stored internal line isomorphism.  A different,
chart-dependent equivalence is needed when configurations are indexed by a
chosen normalized line chart.  This file constructs that equivalence and
proves that root/non-root assembly is natural for it without any additional
chart-compatibility premise.

For the Remark-5.13 physical chart `j |-> j - 1`, a physical-label-preserving
isomorphism induces exactly the value-preserving `finCongr` cast.  Equality
with the internal equation-(5.15) coordinate equivalence is still equivalent
to the explicit compatibility criterion; no such equality is asserted
unconditionally.
-/

@[expose] public section

namespace Boltzmann.Molecule

noncomputable section

/-! ## The chart-induced finite-coordinate equivalence -/

/-- Transport a source chart coordinate to the corresponding target chart
coordinate by first recovering its source line and then applying the exact
line isomorphism. -/
def MoleculeDataIso.normalizedLineFinEquiv
    {source target : MoleculeData}
    (iso : MoleculeDataIso source target)
    (sourceLabels : NormalizedLineLabeling source.incidence)
    (targetLabels : NormalizedLineLabeling target.incidence) :
    Fin source.incidence.lineCount ≃ Fin target.incidence.lineCount :=
  sourceLabels.symm.trans
    (iso.incidenceIso.lineEquiv.trans targetLabels)

@[simp]
theorem MoleculeDataIso.normalizedLineFinEquiv_apply_chart
    {source target : MoleculeData}
    (iso : MoleculeDataIso source target)
    (sourceLabels : NormalizedLineLabeling source.incidence)
    (targetLabels : NormalizedLineLabeling target.incidence)
    (line : source.incidence.Line) :
    iso.normalizedLineFinEquiv sourceLabels targetLabels
        (sourceLabels line) =
      targetLabels (iso.incidenceIso.lineEquiv line) := by
  simp [MoleculeDataIso.normalizedLineFinEquiv]

/-- Reindex configurations along an arbitrary finite-coordinate
equivalence.  The direction agrees with carrier-exact equation (5.15): a
target-coordinate configuration is read in source coordinates. -/
def configurationEquivOfFinEquiv
    (d : ℕ) {sourceCount targetCount : ℕ}
    (coordinate : Fin sourceCount ≃ Fin targetCount) :
    Boltzmann.Configuration d targetCount ≃
      Boltzmann.Configuration d sourceCount where
  toFun z index := z (coordinate index)
  invFun z index := z (coordinate.symm index)
  left_inv z := by
    funext index
    simp
  right_inv z := by
    funext index
    simp

@[simp]
theorem configurationEquivOfFinEquiv_apply
    (d : ℕ) {sourceCount targetCount : ℕ}
    (coordinate : Fin sourceCount ≃ Fin targetCount)
    (z : Boltzmann.Configuration d targetCount)
    (index : Fin sourceCount) :
    configurationEquivOfFinEquiv d coordinate z index =
      z (coordinate index) :=
  rfl

/-- Configuration transport determined by a pair of normalized line charts.
Unlike `MoleculeDataIso.configurationEquiv`, this map does not interpret raw
finite indices using the internal identity charts. -/
def MoleculeDataIso.normalizedLineConfigurationEquiv
    (d : ℕ) {source target : MoleculeData}
    (iso : MoleculeDataIso source target)
    (sourceLabels : NormalizedLineLabeling source.incidence)
    (targetLabels : NormalizedLineLabeling target.incidence) :
    Boltzmann.Configuration d target.incidence.lineCount ≃
      Boltzmann.Configuration d source.incidence.lineCount :=
  configurationEquivOfFinEquiv d
    (iso.normalizedLineFinEquiv sourceLabels targetLabels)

@[simp]
theorem MoleculeDataIso.normalizedLineConfigurationEquiv_apply
    (d : ℕ) {source target : MoleculeData}
    (iso : MoleculeDataIso source target)
    (sourceLabels : NormalizedLineLabeling source.incidence)
    (targetLabels : NormalizedLineLabeling target.incidence)
    (z : Boltzmann.Configuration d target.incidence.lineCount)
    (index : Fin source.incidence.lineCount) :
    iso.normalizedLineConfigurationEquiv d sourceLabels targetLabels z index =
      z (iso.normalizedLineFinEquiv sourceLabels targetLabels index) :=
  rfl

/-! ## Exact assembly naturality -/

/-- Root/non-root assembly commutes with the chart-induced configuration
equivalence for every pair of normalized charts.  No compatibility with the
separate internal identity charts is needed. -/
theorem MoleculeDataIso.normalizedLineConfigurationEquiv_assemble
    (d : ℕ) {source target : MoleculeData}
    (iso : MoleculeDataIso source target)
    (sourceLabels : NormalizedLineLabeling source.incidence)
    (targetLabels : NormalizedLineLabeling target.incidence)
    (root : MoleculeRootConfiguration d target)
    (nonroot : MoleculeNonrootConfiguration d target) :
    iso.normalizedLineConfigurationEquiv d sourceLabels targetLabels
        (assembleMoleculeConfiguration targetLabels (root, nonroot)) =
      assembleMoleculeConfiguration sourceLabels
        (iso.rootConfigurationMeasurableEquiv d root,
          iso.nonrootConfigurationMeasurableEquiv d nonroot) := by
  funext index
  let line : source.incidence.Line := sourceLabels.symm index
  have hsourceLabel : sourceLabels line = index :=
    sourceLabels.apply_symm_apply index
  have htargetLabel :
      iso.normalizedLineFinEquiv sourceLabels targetLabels index =
        targetLabels (iso.incidenceIso.lineEquiv line) := by
    rw [← hsourceLabel]
    exact iso.normalizedLineFinEquiv_apply_chart
      sourceLabels targetLabels line
  by_cases hroot : source.layers.IsRootLine line
  · have htargetRoot : target.layers.IsRootLine
        (iso.incidenceIso.lineEquiv line) :=
      (iso.isRootLine_iff line).2 hroot
    rw [iso.normalizedLineConfigurationEquiv_apply, htargetLabel,
      assembleMoleculeConfiguration_root_apply targetLabels root nonroot
        ⟨iso.incidenceIso.lineEquiv line, htargetRoot⟩,
      ← hsourceLabel,
      assembleMoleculeConfiguration_root_apply sourceLabels
        (iso.rootConfigurationMeasurableEquiv d root)
        (iso.nonrootConfigurationMeasurableEquiv d nonroot)
        ⟨line, hroot⟩,
      rootConfigurationMeasurableEquiv_apply]
    apply congrArg root
    apply Subtype.ext
    rfl
  · have htargetNonroot : ¬ target.layers.IsRootLine
        (iso.incidenceIso.lineEquiv line) :=
      (not_congr (iso.isRootLine_iff line)).2 hroot
    rw [iso.normalizedLineConfigurationEquiv_apply, htargetLabel,
      assembleMoleculeConfiguration_nonroot_apply targetLabels root nonroot
        ⟨iso.incidenceIso.lineEquiv line, htargetNonroot⟩,
      ← hsourceLabel,
      assembleMoleculeConfiguration_nonroot_apply sourceLabels
        (iso.rootConfigurationMeasurableEquiv d root)
        (iso.nonrootConfigurationMeasurableEquiv d nonroot)
        ⟨line, hroot⟩,
      nonrootConfigurationMeasurableEquiv_apply]
    apply congrArg nonroot
    apply Subtype.ext
    rfl

/-! ## Comparison with the internal equation-(5.15) coordinates -/

/-- The chart-induced finite-coordinate map is the internal map exactly
when the two charts satisfy the compatibility premise used by the existing
equation-(5.32) covariance theorem. -/
theorem MoleculeDataIso.normalizedLineFinEquiv_eq_lineFinEquiv_iff
    {source target : MoleculeData}
    (iso : MoleculeDataIso source target)
    (sourceLabels : NormalizedLineLabeling source.incidence)
    (targetLabels : NormalizedLineLabeling target.incidence) :
    iso.normalizedLineFinEquiv sourceLabels targetLabels = iso.lineFinEquiv ↔
      iso.NormalizedLineLabelingCompatible sourceLabels targetLabels := by
  constructor
  · intro same line
    have applied := Equiv.congr_fun same (sourceLabels line)
    simpa using applied
  · intro compatible
    apply Equiv.ext
    intro index
    obtain ⟨line, rfl⟩ := sourceLabels.surjective index
    rw [iso.normalizedLineFinEquiv_apply_chart]
    exact compatible line

/-- Under the explicit compatibility premise, the chart-induced
configuration equivalence is literally the internal carrier equivalence. -/
theorem MoleculeDataIso.normalizedLineConfigurationEquiv_eq_configurationEquiv
    (d : ℕ) {source target : MoleculeData}
    (iso : MoleculeDataIso source target)
    (sourceLabels : NormalizedLineLabeling source.incidence)
    (targetLabels : NormalizedLineLabeling target.incidence)
    (compatible : iso.NormalizedLineLabelingCompatible
      sourceLabels targetLabels) :
    iso.normalizedLineConfigurationEquiv d sourceLabels targetLabels =
      iso.configurationEquiv d := by
  apply Equiv.ext
  intro z
  funext index
  rw [iso.normalizedLineConfigurationEquiv_apply,
    iso.configurationEquiv_apply,
    (iso.normalizedLineFinEquiv_eq_lineFinEquiv_iff
      sourceLabels targetLabels).2 compatible]

/-- Changing from the target internal chart to the target selected chart and
then transporting to the source selected chart is the same as first using
the internal molecule-data coordinate equivalence and then changing to the
source selected chart.  This commuting square is unconditional because each
side is induced by the same line isomorphism. -/
theorem MoleculeDataIso.canonicalToNormalized_trans_normalized
    (d : ℕ) {source target : MoleculeData}
    (iso : MoleculeDataIso source target)
    (sourceLabels : NormalizedLineLabeling source.incidence)
    (targetLabels : NormalizedLineLabeling target.incidence) :
    ((MoleculeDataIso.refl target).normalizedLineConfigurationEquiv d
        targetLabels (canonicalNormalizedLineLabeling target)).trans
        (iso.normalizedLineConfigurationEquiv d
          sourceLabels targetLabels) =
      (iso.configurationEquiv d).trans
        ((MoleculeDataIso.refl source).normalizedLineConfigurationEquiv d
          sourceLabels (canonicalNormalizedLineLabeling source)) := by
  apply Equiv.ext
  intro z
  funext index
  simp [MoleculeDataIso.normalizedLineConfigurationEquiv,
    configurationEquivOfFinEquiv,
    MoleculeDataIso.normalizedLineFinEquiv,
    MoleculeDataIso.configurationEquiv,
    MoleculeDataIso.canonicalNormalizedLineLabeling]
  apply congrArg z
  apply Fin.ext
  rfl

end

end Boltzmann.Molecule

namespace Boltzmann.HardSphere

open Boltzmann.Molecule

noncomputable section

/-! ## The literal physical chart -/

/-- In normalized physical charts, an all-label-preserving isomorphism
induces the value-preserving finite-coordinate cast. -/
theorem remark513PhysicalNormalizedLineFinEquiv_eq_finCongr
    {source target : LabeledMolecule}
    (iso : PhysicalLabeledMoleculeIso source target)
    (sourceNormalized : Remark513NormalizedLabelSet source)
    (targetNormalized : Remark513NormalizedLabelSet target) :
    iso.dataIso.normalizedLineFinEquiv
        (remark513PhysicalNormalizedLineLabeling source sourceNormalized)
        (remark513PhysicalNormalizedLineLabeling target targetNormalized) =
      finCongr iso.dataIso.lineCount_eq.symm := by
  apply Equiv.ext
  intro index
  obtain ⟨line, rfl⟩ :=
    (remark513PhysicalNormalizedLineLabeling source sourceNormalized)
      |>.surjective index
  rw [MoleculeDataIso.normalizedLineFinEquiv_apply_chart]
  exact remark513PhysicalNormalizedLineLabeling_map_eq_finCongr
    iso sourceNormalized targetNormalized line

/-- Consequently, physical-chart configuration transport acts by the same
raw finite index, up to the unavoidable equality cast between line counts. -/
theorem remark513PhysicalNormalizedLineConfigurationEquiv_apply
    (d : ℕ) {source target : LabeledMolecule}
    (iso : PhysicalLabeledMoleculeIso source target)
    (sourceNormalized : Remark513NormalizedLabelSet source)
    (targetNormalized : Remark513NormalizedLabelSet target)
    (z : Boltzmann.Configuration d target.data.incidence.lineCount)
    (index : Fin source.data.incidence.lineCount) :
    iso.dataIso.normalizedLineConfigurationEquiv d
        (remark513PhysicalNormalizedLineLabeling source sourceNormalized)
        (remark513PhysicalNormalizedLineLabeling target targetNormalized)
        z index =
      z (finCongr iso.dataIso.lineCount_eq.symm index) := by
  rw [MoleculeDataIso.normalizedLineConfigurationEquiv_apply,
    remark513PhysicalNormalizedLineFinEquiv_eq_finCongr]

end

end Boltzmann.HardSphere
