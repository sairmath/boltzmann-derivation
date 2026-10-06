module

public import Boltzmann.HardSphere.Section5ActualAEPartialRelabel
public import Boltzmann.HardSphere.Section5ActualComponentFlow

/-!
# The actual full flow in a full molecule's own particle chart

Full particle-set coverage gives a genuine bijection between the molecule's
native subset enumeration and the full physical labels. The existing
actual causal chart covariance identifies the independently selected
representatives on one physical input conull set, for all times. No BODY
event, reduction, certificate or trajectory equality is assumed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Section5ActualAE
open Classical MeasureTheory Boltzmann.Molecule
open scoped NNReal
noncomputable section

/-- A full molecule's actual partial trajectory is the same actual full
flow in its physical particle chart, at every time on one input AE set. -/
theorem ae_moleculePartialTrajectory_eq_actualFullFlow
    {d N ell : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (Lambda Gamma : ℕ) (ambient : Definition55FullOneLayerCMolecule N ell) :
    ∀ᵐ initial : Definition51FullConfiguration d N ∂volume,
      ∀ time : ℝ≥0, ∀ line : ambient.1.data.incidence.Line,
        moleculePartialTrajectory hd positive Lambda Gamma ambient.1 initial time (Identity.equivFin line) =
          actualFullFlowMap hd positive Lambda Gamma time initial (ambient.1.particleLabel line) := by
  let physical : Definition51SubsetLabel ambient.1.particleSet ≃ Definition46ParticleLabel N :=
    Equiv.ofBijective Subtype.val ⟨Subtype.val_injective, by
      intro label
      have member : label ∈ ambient.1.particleSet := by
        rw [ambient.2]
        exact Finset.mem_univ _
      exact ⟨⟨label, member⟩, rfl⟩⟩
  let particles := ((Fintype.equivFin (Definition51SubsetLabel ambient.1.particleSet)).symm.trans physical).trans
    (definition46ParticleLabelEquivFin N)
  filter_upwards [(measurePreserving_definition51FullConfigurationEquiv d N).quasiMeasurePreserving.ae
    (ae_actualCausalTrajectory_equiv hd positive Lambda Gamma particles)] with initial comparison
  have initialEq : (fun particle => definition51FullConfigurationEquiv d N initial (particles particle)) =
      definition51SubsetConfigurationEquiv d ambient.1.particleSet
        (definition51RestrictConfiguration ambient.1.particleSet initial) := by
    funext particle
    change initial ((definition46ParticleLabelEquivFin N).symm
        ((definition46ParticleLabelEquivFin N)
          ((Fintype.equivFin (Definition51SubsetLabel ambient.1.particleSet)).symm particle).1)) =
      initial ((Fintype.equivFin (Definition51SubsetLabel ambient.1.particleSet)).symm particle).1
    rw [Equiv.symm_apply_apply]
  intro time line
  have same := comparison time (ambient.1.lineToSubsetIndexEquiv (Identity.equivFin line))
  rw [initialEq] at same
  have label : particles (ambient.1.lineToSubsetIndexEquiv (Identity.equivFin line)) =
      (definition46ParticleLabelEquivFin N) (ambient.1.particleLabel line) := by
    simp only [particles, physical, Equiv.trans_apply, Equiv.ofBijective_apply,
      Definition53OneLayerCMolecule.lineToSubsetIndexEquiv, Equiv.symm_apply_apply,
      Definition53OneLayerCMolecule.particleLabel]
  rw [label] at same
  exact same

end
end Boltzmann.HardSphere.Section5ActualAE
