module

public import Boltzmann.HardSphere.Section5ActualSubsetTransferIntegral
public import Boltzmann.HardSphere.Section5RetainedCanonicalOperator

/-!
# Exact retained geometric product coordinates

Use the existing literal selected/complement split and line-label
bijection. The first coordinate is exactly the molecule's physical input;
the second is its untouched original complement. The true geometric
update is conjugate to its own native flow times this identity.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.HardSphere.Section5ActualAE.Topological
open Classical MeasureTheory Boltzmann.Molecule
open Definition317ActualGeometricDynamics
open scoped NNReal
noncomputable section
local instance canonicalComplementLabelFintype {N : ℕ} (lambda : Definition51ParticleSubset N) :
    Fintype (Definition51ComplementLabel lambda) := Subtype.fintype _

variable {N ell : ℕ} (M : Definition57OneLayerMolecule ell)
  (bounds : ∀ line, M.molecule.labels line ∈ Finset.Icc 1 N)

private def canonicalLineSubsetEquiv : Fin M.molecule.data.incidence.lineCount ≃
    Definition51SubsetLabel (definition510Equation517LabeledMoleculeParticleSubset N M.molecule) :=
  Identity.equivFin.symm.trans
    (definition510Equation517LabeledMoleculeLineLabelEquiv M.molecule (by
      intro label member
      obtain ⟨line, rfl⟩ := (M.molecule.labels.mem_labelSet label).mp member
      exact bounds line))

/-- Complete ordinary physical coordinates: the original molecule lines
and the literal untouched complement. -/
def canonicalProductCoordinates (d : ℕ) : Definition51FullConfiguration d N ≃ᵐ
    Configuration d M.molecule.data.incidence.lineCount ×
      Definition51ComplementConfiguration d
        (definition510Equation517LabeledMoleculeParticleSubset N M.molecule) :=
  (definition51SplitConfigurationMeasurableEquiv d
    (definition510Equation517LabeledMoleculeParticleSubset N M.molecule)).trans
      ((MeasurableEquiv.piCongrLeft (fun _ : Fin M.molecule.data.incidence.lineCount => PhasePoint d)
        (canonicalLineSubsetEquiv M bounds).symm).prodCongr (MeasurableEquiv.refl _))

/-- The first product coordinate is the existing physical molecule input. -/
theorem canonicalProductCoordinates_fst {d : ℕ} (initial : Definition51FullConfiguration d N) :
    (canonicalProductCoordinates M bounds d initial).1 = canonicalPhysicalInput M bounds initial := by
  funext particle
  let index := canonicalLineSubsetEquiv M bounds
  have read := MeasurableEquiv.piCongrLeft_apply_apply
    (β := fun _ : Fin M.molecule.data.incidence.lineCount => PhasePoint d) index.symm
    ((definition51SplitConfigurationMeasurableEquiv d
      (definition510Equation517LabeledMoleculeParticleSubset N M.molecule) initial).1) (index particle)
  rw [Equiv.symm_apply_apply] at read
  exact read

/-- The complement keeps precisely its original physical labels. -/
theorem canonicalProductCoordinates_snd {d : ℕ} (initial : Definition51FullConfiguration d N)
    (label : Definition51ComplementLabel
      (definition510Equation517LabeledMoleculeParticleSubset N M.molecule)) :
    (canonicalProductCoordinates M bounds d initial).2 label = initial label.1 := rfl

/-- The exact coordinate change preserves the full product volume. -/
theorem canonicalProductCoordinates_measurePreserving (d : ℕ) :
    MeasurePreserving (canonicalProductCoordinates M bounds d) volume
      ((volume : Measure (Configuration d M.molecule.data.incidence.lineCount)).prod volume) := by
  haveI : SigmaFinite (volume : Measure (Configuration d M.molecule.data.incidence.lineCount)) := Measure.pi.sigmaFinite _
  have rename := volume_measurePreserving_piCongrLeft
    (fun _ : Fin M.molecule.data.incidence.lineCount => PhasePoint d) (canonicalLineSubsetEquiv M bounds).symm
  exact (rename.prod (MeasurePreserving.id (volume : Measure (Definition51ComplementConfiguration d
    (definition510Equation517LabeledMoleculeParticleSubset N M.molecule))))).comp
      (measurePreserving_definition51SplitConfigurationMeasurableEquiv d _)

/-- Every complete geometric update, including fallbacks, is its own
native geometric update times the frozen complement in these coordinates. -/
theorem canonicalProductCoordinates_flow
    (deleted : AllODeletedCMolecule M.molecule.data)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (tau : PositiveLayerWidth) (query : ℝ≥0) (initial : Definition51FullConfiguration d N) :
    canonicalProductCoordinates M bounds d
        (canonicalGeometricUpdate M deleted bounds hd positive tau query initial) =
      (geometricTrajectory deleted Identity.equivFin hd positive tau
        (canonicalProductCoordinates M bounds d initial).1 query,
        (canonicalProductCoordinates M bounds d initial).2) := by
  apply Prod.ext
  · rw [canonicalProductCoordinates_fst, canonicalProductCoordinates_fst]
    funext particle
    change canonicalGeometricUpdate M deleted bounds hd positive tau query initial
      ⟨M.molecule.labels (Identity.equivFin.symm particle), bounds _⟩ = _
    rw [canonicalGeometricUpdate_line, Equiv.apply_symm_apply]
  · funext label
    rw [canonicalProductCoordinates_snd, canonicalProductCoordinates_snd]
    apply canonicalGeometricUpdate_outside
    intro member
    exact label.2 ((mem_definition510Equation517LabeledMoleculeParticleSubset_iff M.molecule label.1).mpr member)

end
end Boltzmann.HardSphere.Section5ActualAE.Topological
