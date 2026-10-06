module

public import Boltzmann.Molecule.AssociatedIntegral
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Fubini for the root/non-root split of a molecule configuration

Locked source: arXiv:2408.07818v3, Definition 3.23 and equations
(3.11)-(3.13), printed page 33; equation (5.42), printed page 50.

The associated integrals of Definitions 3.23 and 5.16 integrate a function of
the full molecule configuration over the non-root variables at a fixed root
configuration.  The paper never assumes that this section is integrable at
every root configuration; the functions it integrates are in `L^1` of all
variables, and Fubini gives integrability of the section for almost every
root configuration.

This file makes the root/non-root split `splitMoleculeConfiguration` a
measure-preserving measurable equivalence and proves that almost-everywhere
statement for an arbitrary integrable function of the full configuration.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open MeasureTheory

noncomputable section

variable (d : ℕ) (data : MoleculeData)
  (labels : NormalizedLineLabeling data.incidence)

/-- The root/non-root split as a measurable equivalence: relabel the
coordinates by the normalized labeling, then separate the root lines. -/
def moleculeConfigurationSplitMeasurableEquiv :
    Boltzmann.Configuration d data.incidence.lineCount ≃ᵐ
      MoleculeRootConfiguration d data × MoleculeNonrootConfiguration d data :=
  (MeasurableEquiv.piCongrLeft (fun _ : Fin data.incidence.lineCount ↦ Boltzmann.PhasePoint d)
      labels).symm.trans
    (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : data.incidence.Line ↦ Boltzmann.PhasePoint d)
      data.layers.IsRootLine)

theorem moleculeConfigurationSplitMeasurableEquiv_apply
    (z : Boltzmann.Configuration d data.incidence.lineCount) :
    moleculeConfigurationSplitMeasurableEquiv d data labels z =
      splitMoleculeConfiguration labels z := by
  rfl

theorem moleculeConfigurationSplitMeasurableEquiv_symm_apply
    (parts : MoleculeRootConfiguration d data × MoleculeNonrootConfiguration d data) :
    (moleculeConfigurationSplitMeasurableEquiv d data labels).symm parts =
      assembleMoleculeConfiguration labels parts := by
  apply (moleculeConfigurationSplitMeasurableEquiv d data labels).injective
  rw [MeasurableEquiv.apply_symm_apply,
    moleculeConfigurationSplitMeasurableEquiv_apply,
    split_assemble_moleculeConfiguration]

/-- The split preserves the product Lebesgue phase measure. -/
theorem measurePreserving_moleculeConfigurationSplitMeasurableEquiv :
    MeasurePreserving (moleculeConfigurationSplitMeasurableEquiv d data labels)
      (volume : Measure (Boltzmann.Configuration d data.incidence.lineCount))
      ((volume : Measure (MoleculeRootConfiguration d data)).prod
        (volume : Measure (MoleculeNonrootConfiguration d data))) := by
  have hcongr : MeasurePreserving
      (MeasurableEquiv.piCongrLeft
        (fun _ : Fin data.incidence.lineCount ↦ Boltzmann.PhasePoint d) labels).symm
      (volume : Measure (Boltzmann.Configuration d data.incidence.lineCount))
      (volume : Measure (data.incidence.Line → Boltzmann.PhasePoint d)) :=
    (volume_measurePreserving_piCongrLeft
      (fun _ : Fin data.incidence.lineCount ↦ Boltzmann.PhasePoint d) labels).symm
  have hsplit : MeasurePreserving
      (MeasurableEquiv.piEquivPiSubtypeProd
        (fun _ : data.incidence.Line ↦ Boltzmann.PhasePoint d) data.layers.IsRootLine)
      (volume : Measure (data.incidence.Line → Boltzmann.PhasePoint d))
      ((volume : Measure (MoleculeRootConfiguration d data)).prod
        (volume : Measure (MoleculeNonrootConfiguration d data))) := by
    convert measurePreserving_piEquivPiSubtypeProd
      (α := fun _ : data.incidence.Line ↦ Boltzmann.PhasePoint d)
      (fun _ ↦ (volume : Measure (Boltzmann.PhasePoint d))) data.layers.IsRootLine using 1 <;>
      rfl
  exact hcongr.trans hsplit

/-- **Fubini for the associated integral.**  An integrable function of the
full configuration has an integrable non-root section at almost every root
configuration. -/
theorem Integrable.ae_integrable_nonroot_of_assemble
    {F : Boltzmann.Configuration d data.incidence.lineCount → ℝ}
    (hF : Integrable F) :
    ∀ᵐ root : MoleculeRootConfiguration d data,
      Integrable (fun nonroot : MoleculeNonrootConfiguration d data ↦
        F (assembleMoleculeConfiguration labels (root, nonroot))) := by
  haveI : SigmaFinite (volume : Measure (MoleculeRootConfiguration d data)) :=
    Measure.pi.sigmaFinite _
  haveI : SigmaFinite (volume : Measure (MoleculeNonrootConfiguration d data)) :=
    Measure.pi.sigmaFinite _
  let e := moleculeConfigurationSplitMeasurableEquiv d data labels
  have hmp : MeasurePreserving e.symm
      ((volume : Measure (MoleculeRootConfiguration d data)).prod
        (volume : Measure (MoleculeNonrootConfiguration d data)))
      (volume : Measure (Boltzmann.Configuration d data.incidence.lineCount)) :=
    (measurePreserving_moleculeConfigurationSplitMeasurableEquiv d data labels).symm
  have hG : Integrable (F ∘ e.symm)
      ((volume : Measure (MoleculeRootConfiguration d data)).prod
        (volume : Measure (MoleculeNonrootConfiguration d data))) :=
    (hmp.integrable_comp_emb e.symm.measurableEmbedding).mpr hF
  filter_upwards [hG.prod_right_ae] with root hroot
  refine hroot.congr (Filter.Eventually.of_forall fun nonroot ↦ ?_)
  show F (e.symm (root, nonroot)) = F (assembleMoleculeConfiguration labels (root, nonroot))
  rw [moleculeConfigurationSplitMeasurableEquiv_symm_apply]

end

end Boltzmann.Molecule
