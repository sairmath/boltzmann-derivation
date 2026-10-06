module

public import Boltzmann.Molecule.AssociatedIntegral
public import Boltzmann.Molecule.Isomorphism

/-!
# Isomorphism naturality of associated-integral coordinates

An exact `MoleculeDataIso` carries root lines to root lines and non-root
lines to non-root lines.  This file lifts those finite-carrier equivalences
to the corresponding phase-configuration spaces, proves preservation of the
finite product Lebesgue volume, and records the associated integral and
integrability change-of-variables laws.

The final section uses the canonical internal line chart
`Identity.equivFin`.  In that chart, splitting a full configuration into its
root and non-root coordinates commutes exactly with a molecule-data
isomorphism.  No statement about physical natural-number labels or a Penrose
operator is made here.
-/

@[expose] public section

namespace Boltzmann.Molecule

open MeasureTheory

noncomputable section

namespace MoleculeDataIso

/-! ## Root and non-root line carriers -/

/-- Exact equality of the target and source internal line counts. -/
theorem lineCount_eq {source target : MoleculeData}
    (iso : MoleculeDataIso source target) :
    target.incidence.lineCount = source.incidence.lineCount := by
  simpa only [Identity.card] using
    (Fintype.card_congr iso.incidenceIso.lineEquiv).symm

/-- The finite-coordinate equivalence induced by the exact internal line
equivalence. -/
def lineFinEquiv {source target : MoleculeData}
    (iso : MoleculeDataIso source target) :
    Fin source.incidence.lineCount ≃ Fin target.incidence.lineCount :=
  Identity.equivFin.symm.trans
    (iso.incidenceIso.lineEquiv.trans Identity.equivFin)

@[simp]
theorem lineFinEquiv_apply {source target : MoleculeData}
    (iso : MoleculeDataIso source target)
    (index : Fin source.incidence.lineCount) :
    iso.lineFinEquiv index =
      (iso.incidenceIso.lineEquiv
        (Identity.equivFin.symm index)).val :=
  rfl

/-- Non-root particle lines are carried bijectively by an exact molecule-data
isomorphism. -/
def nonrootLineEquiv {source target : MoleculeData}
    (iso : MoleculeDataIso source target) :
    NonrootLine source.layers ≃ NonrootLine target.layers where
  toFun line :=
    ⟨iso.incidenceIso.lineEquiv line.1,
      (not_congr (iso.isRootLine_iff line.1)).2 line.2⟩
  invFun line :=
    ⟨iso.incidenceIso.lineEquiv.symm line.1,
      (not_congr (iso.symm.isRootLine_iff line.1)).2 line.2⟩
  left_inv line := by
    apply Subtype.ext
    simp
  right_inv line := by
    apply Subtype.ext
    simp

@[simp]
theorem nonrootLineEquiv_apply_val {source target : MoleculeData}
    (iso : MoleculeDataIso source target)
    (line : NonrootLine source.layers) :
    (iso.nonrootLineEquiv line).1 =
      iso.incidenceIso.lineEquiv line.1 :=
  rfl

@[simp]
theorem nonrootLineEquiv_symm_apply_val {source target : MoleculeData}
    (iso : MoleculeDataIso source target)
    (line : NonrootLine target.layers) :
    (iso.nonrootLineEquiv.symm line).1 =
      iso.incidenceIso.lineEquiv.symm line.1 :=
  rfl

/-- Exact equality of the target and source non-root particle-line counts. -/
theorem nonrootLineNumber_eq {source target : MoleculeData}
    (iso : MoleculeDataIso source target) :
    target.layers.nonrootLineNumber = source.layers.nonrootLineNumber := by
  simpa only [fintypeCard_nonrootLine] using
    (Fintype.card_congr iso.nonrootLineEquiv).symm

/-! ## Configuration-space equivalences -/

/-- Reindex target root-line coordinates as source root-line coordinates.
The direction agrees with the full configuration equivalence used by
carrier-exact equation (5.15). -/
def rootConfigurationMeasurableEquiv (d : ℕ)
    {source target : MoleculeData} (iso : MoleculeDataIso source target) :
    MoleculeRootConfiguration d target ≃ᵐ
      MoleculeRootConfiguration d source :=
  MeasurableEquiv.piCongrLeft
    (fun _ : RootLine source.layers ↦ Boltzmann.PhasePoint d)
    iso.rootLineEquiv.symm

/-- Reindex target non-root coordinates as source non-root coordinates. -/
def nonrootConfigurationMeasurableEquiv (d : ℕ)
    {source target : MoleculeData} (iso : MoleculeDataIso source target) :
    MoleculeNonrootConfiguration d target ≃ᵐ
      MoleculeNonrootConfiguration d source :=
  MeasurableEquiv.piCongrLeft
    (fun _ : NonrootLine source.layers ↦ Boltzmann.PhasePoint d)
    iso.nonrootLineEquiv.symm

@[simp]
theorem rootConfigurationMeasurableEquiv_apply
    (d : ℕ) {source target : MoleculeData}
    (iso : MoleculeDataIso source target)
    (z : MoleculeRootConfiguration d target)
    (line : RootLine source.layers) :
    iso.rootConfigurationMeasurableEquiv d z line =
      z (iso.rootLineEquiv line) := by
  change (Equiv.piCongrLeft
    (fun _ : RootLine source.layers ↦ Boltzmann.PhasePoint d)
    iso.rootLineEquiv.symm) z line = _
  rw [Equiv.piCongrLeft_apply]
  simp

@[simp]
theorem nonrootConfigurationMeasurableEquiv_apply
    (d : ℕ) {source target : MoleculeData}
    (iso : MoleculeDataIso source target)
    (z : MoleculeNonrootConfiguration d target)
    (line : NonrootLine source.layers) :
    iso.nonrootConfigurationMeasurableEquiv d z line =
      z (iso.nonrootLineEquiv line) := by
  change (Equiv.piCongrLeft
    (fun _ : NonrootLine source.layers ↦ Boltzmann.PhasePoint d)
    iso.nonrootLineEquiv.symm) z line = _
  rw [Equiv.piCongrLeft_apply]
  simp

@[simp]
theorem rootConfigurationMeasurableEquiv_symm_apply
    (d : ℕ) {source target : MoleculeData}
    (iso : MoleculeDataIso source target)
    (z : MoleculeRootConfiguration d source)
    (line : RootLine target.layers) :
    (iso.rootConfigurationMeasurableEquiv d).symm z line =
      z (iso.rootLineEquiv.symm line) := by
  change z (iso.rootLineEquiv.symm line) = _
  rfl

@[simp]
theorem nonrootConfigurationMeasurableEquiv_symm_apply
    (d : ℕ) {source target : MoleculeData}
    (iso : MoleculeDataIso source target)
    (z : MoleculeNonrootConfiguration d source)
    (line : NonrootLine target.layers) :
    (iso.nonrootConfigurationMeasurableEquiv d).symm z line =
      z (iso.nonrootLineEquiv.symm line) := by
  change z (iso.nonrootLineEquiv.symm line) = _
  rfl

/-! ## Product-volume and integration naturality -/

/-- Reindexing the root variables preserves their exact product Lebesgue
volume. -/
theorem measurePreserving_rootConfigurationMeasurableEquiv
    (d : ℕ) {source target : MoleculeData}
    (iso : MoleculeDataIso source target) :
    MeasurePreserving (iso.rootConfigurationMeasurableEquiv d) := by
  exact MeasureTheory.volume_measurePreserving_piCongrLeft
    (fun _ : RootLine source.layers ↦ Boltzmann.PhasePoint d)
    iso.rootLineEquiv.symm

/-- Reindexing the integrated non-root variables preserves their exact
product Lebesgue volume. -/
theorem measurePreserving_nonrootConfigurationMeasurableEquiv
    (d : ℕ) {source target : MoleculeData}
    (iso : MoleculeDataIso source target) :
    MeasurePreserving (iso.nonrootConfigurationMeasurableEquiv d) := by
  exact MeasureTheory.volume_measurePreserving_piCongrLeft
    (fun _ : NonrootLine source.layers ↦ Boltzmann.PhasePoint d)
    iso.nonrootLineEquiv.symm

/-- Integrability is equivalent before and after the non-root coordinate
reindexing. -/
theorem integrable_comp_nonrootConfigurationMeasurableEquiv_iff
    (d : ℕ) {source target : MoleculeData}
    (iso : MoleculeDataIso source target)
    (f : MoleculeNonrootConfiguration d source → ℝ) :
    Integrable
        (fun z : MoleculeNonrootConfiguration d target ↦
          f (iso.nonrootConfigurationMeasurableEquiv d z)) ↔
      Integrable f := by
  simpa only [Function.comp_def] using
    (iso.measurePreserving_nonrootConfigurationMeasurableEquiv d
      |>.integrable_comp_emb
        (iso.nonrootConfigurationMeasurableEquiv d).measurableEmbedding
        (g := f))

/-- The non-root integral is unchanged by the exact coordinate reindexing. -/
theorem integral_comp_nonrootConfigurationMeasurableEquiv
    (d : ℕ) {source target : MoleculeData}
    (iso : MoleculeDataIso source target)
    (f : MoleculeNonrootConfiguration d source → ℝ) :
    (∫ z : MoleculeNonrootConfiguration d target,
        f (iso.nonrootConfigurationMeasurableEquiv d z) ∂volume) =
      ∫ z : MoleculeNonrootConfiguration d source, f z ∂volume := by
  exact iso.measurePreserving_nonrootConfigurationMeasurableEquiv d
    |>.integral_comp' f

/-- The epsilon prefactor of an associated integral is invariant under an
exact molecule-data isomorphism. -/
theorem associatedIntegralEpsilonFactor_eq
    (d : ℕ) {source target : MoleculeData}
    (iso : MoleculeDataIso source target) (epsilon : ℝ) :
    associatedIntegralEpsilonFactor d target epsilon =
      associatedIntegralEpsilonFactor d source epsilon := by
  unfold associatedIntegralEpsilonFactor associatedIntegralEpsilonExponent
  rw [iso.nonrootLineNumber_eq]

/-! ## Canonical full-configuration chart -/

/-- The canonical internal line-identity chart of a molecule. -/
def canonicalNormalizedLineLabeling (data : MoleculeData) :
    NormalizedLineLabeling data.incidence :=
  Identity.equivFin

@[simp]
theorem canonicalNormalizedLineLabeling_apply
    (data : MoleculeData) (line : data.incidence.Line) :
    canonicalNormalizedLineLabeling data line = line.val :=
  rfl

/-- Reindex a target full configuration by the exact internal line
equivalence, producing a source full configuration. -/
def configurationEquiv (d : ℕ) {source target : MoleculeData}
    (iso : MoleculeDataIso source target) :
    Boltzmann.Configuration d target.incidence.lineCount ≃
      Boltzmann.Configuration d source.incidence.lineCount where
  toFun z index :=
    z (iso.lineFinEquiv index)
  invFun z index :=
    z (iso.incidenceIso.lineEquiv.symm
      (Identity.equivFin.symm index)).val
  left_inv z := by
    funext index
    apply congrArg z
    exact congrArg (fun line : target.incidence.Line ↦ line.val)
      (iso.incidenceIso.lineEquiv.apply_symm_apply
        (Identity.equivFin.symm index))
  right_inv z := by
    funext index
    apply congrArg z
    exact congrArg (fun line : source.incidence.Line ↦ line.val)
      (iso.incidenceIso.lineEquiv.symm_apply_apply
        (Identity.equivFin.symm index))

@[simp]
theorem configurationEquiv_apply
    (d : ℕ) {source target : MoleculeData}
    (iso : MoleculeDataIso source target)
    (z : Boltzmann.Configuration d target.incidence.lineCount)
    (index : Fin source.incidence.lineCount) :
    iso.configurationEquiv d z index =
      z (iso.lineFinEquiv index) :=
  rfl

/-! ## Naturality for compatible full-configuration charts -/

/-- Two normalized line charts are compatible with a molecule-data
isomorphism when the target chart is the exact transport of the source chart
through the induced finite-coordinate equivalence. -/
def NormalizedLineLabelingCompatible {source target : MoleculeData}
    (iso : MoleculeDataIso source target)
    (sourceLabels : NormalizedLineLabeling source.incidence)
    (targetLabels : NormalizedLineLabeling target.incidence) : Prop :=
  ∀ line, targetLabels (iso.incidenceIso.lineEquiv line) =
    iso.lineFinEquiv (sourceLabels line)

/-- Canonical internal line charts are compatible with every exact
molecule-data isomorphism. -/
theorem normalizedLineLabelingCompatible_canonical
    {source target : MoleculeData}
    (iso : MoleculeDataIso source target) :
    iso.NormalizedLineLabelingCompatible
      (canonicalNormalizedLineLabeling source)
      (canonicalNormalizedLineLabeling target) := by
  intro line
  change (iso.incidenceIso.lineEquiv line).val =
    (iso.incidenceIso.lineEquiv
      (Identity.equivFin.symm line.val)).val
  congr 2

/-- Full assembly commutes with every pair of explicitly compatible
normalized line charts. -/
theorem configurationEquiv_assemble_of_compatible
    (d : ℕ) {source target : MoleculeData}
    (iso : MoleculeDataIso source target)
    (sourceLabels : NormalizedLineLabeling source.incidence)
    (targetLabels : NormalizedLineLabeling target.incidence)
    (compatible : iso.NormalizedLineLabelingCompatible
      sourceLabels targetLabels)
    (root : MoleculeRootConfiguration d target)
    (nonroot : MoleculeNonrootConfiguration d target) :
    iso.configurationEquiv d
        (assembleMoleculeConfiguration targetLabels (root, nonroot)) =
      assembleMoleculeConfiguration sourceLabels
        (iso.rootConfigurationMeasurableEquiv d root,
          iso.nonrootConfigurationMeasurableEquiv d nonroot) := by
  funext index
  let line : source.incidence.Line := sourceLabels.symm index
  have hsourceLabel : sourceLabels line = index :=
    sourceLabels.apply_symm_apply index
  have htargetLabel :
      targetLabels (iso.incidenceIso.lineEquiv line) =
        iso.lineFinEquiv index := by
    rw [← hsourceLabel]
    exact compatible line
  by_cases hroot : source.layers.IsRootLine line
  · have htargetRoot : target.layers.IsRootLine
        (iso.incidenceIso.lineEquiv line) :=
      (iso.isRootLine_iff line).2 hroot
    rw [iso.configurationEquiv_apply, ← htargetLabel,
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
    rw [iso.configurationEquiv_apply, ← htargetLabel,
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

/-- In the canonical internal line chart, assembly commutes exactly with
root and non-root coordinate transport. -/
theorem configurationEquiv_assemble_canonical
    (d : ℕ) {source target : MoleculeData}
    (iso : MoleculeDataIso source target)
    (root : MoleculeRootConfiguration d source)
    (nonroot : MoleculeNonrootConfiguration d source) :
    iso.configurationEquiv d
        (assembleMoleculeConfiguration
          (canonicalNormalizedLineLabeling target)
          ((iso.rootConfigurationMeasurableEquiv d).symm root,
            (iso.nonrootConfigurationMeasurableEquiv d).symm nonroot)) =
      assembleMoleculeConfiguration
        (canonicalNormalizedLineLabeling source) (root, nonroot) := by
  simpa using iso.configurationEquiv_assemble_of_compatible d
    (canonicalNormalizedLineLabeling source)
    (canonicalNormalizedLineLabeling target)
    iso.normalizedLineLabelingCompatible_canonical
    ((iso.rootConfigurationMeasurableEquiv d).symm root)
    ((iso.nonrootConfigurationMeasurableEquiv d).symm nonroot)

/-- Target-facing form of canonical assembly naturality. -/
theorem configurationEquiv_assemble_canonical_target
    (d : ℕ) {source target : MoleculeData}
    (iso : MoleculeDataIso source target)
    (root : MoleculeRootConfiguration d target)
    (nonroot : MoleculeNonrootConfiguration d target) :
    iso.configurationEquiv d
        (assembleMoleculeConfiguration
          (canonicalNormalizedLineLabeling target) (root, nonroot)) =
      assembleMoleculeConfiguration
        (canonicalNormalizedLineLabeling source)
        (iso.rootConfigurationMeasurableEquiv d root,
          iso.nonrootConfigurationMeasurableEquiv d nonroot) := by
  simpa using iso.configurationEquiv_assemble_canonical d
    (iso.rootConfigurationMeasurableEquiv d root)
    (iso.nonrootConfigurationMeasurableEquiv d nonroot)

end MoleculeDataIso

end

end Boltzmann.Molecule
