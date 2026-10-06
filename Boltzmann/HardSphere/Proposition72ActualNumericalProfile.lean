module

public import Boltzmann.HardSphere.Proposition72NumericalProfiles
public import Boltzmann.HardSphere.Proposition72ActualCompleteFiniteCode

/-!
# The actual original profile and full reader into its finite union

The original physical-layer equivalence preserves every layer index.
Transporting sums through that equivalence gives the exact original total
atom number and Definition-7.1 rho. The complete finite code is then read
into the whole finite dependent profile union, with no profile-counting
or molecule-recovery hypothesis.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical Boltzmann.Molecule
noncomputable section

variable (parameters : Proposition325Parameters)
variable (ell : PositiveCumulantLayerIndex parameters.L) (M : LabeledMolecule)
variable (representative : MoleculeData.ExactIsFRepresentative (parameters.fParameters ell) M)

/-- The original atom coordinates sum to the complete original atom count. -/
theorem proposition72OriginalAtomProfile_sum :
    (∑ k, proposition72OriginalAtomProfile parameters ell M representative k) = M.data.incidence.atomCount := by
  calc
    _ = ∑ layer, (M.data.layers.atomsAt layer).card :=
      Fintype.sum_equiv (layerCutPhysicalLayerEquiv parameters ell M representative) _ _ (fun _ => rfl)
    _ = _ := M.data.atomCount_eq_sum_card_atomsAt.symm

/-- The original crossing coordinates retain their complete physical sum. -/
theorem proposition72OriginalRootProfile_sum :
    (∑ k, proposition72OriginalRootProfile parameters ell M representative k) =
      ∑ layer, M.layerCrossingNumber layer :=
  Fintype.sum_equiv (layerCutPhysicalLayerEquiv parameters ell M representative) _ _ (fun _ => rfl)

/-- The original recollision coordinates retain their complete physical sum. -/
theorem proposition72OriginalExtraProfile_sum :
    (∑ k, proposition72OriginalExtraProfile parameters ell M representative k) =
      ∑ layer, (M.layerRecollisionNumber layer).toNat :=
  Fintype.sum_equiv (layerCutPhysicalLayerEquiv parameters ell M representative) _ _ (fun _ => rfl)

/-- The numerical profile uses the original Definition-7.1 budget exactly. -/
theorem proposition72OriginalProfile_rho :
    M.initialLinkParticleNumber + (∑ k, proposition72OriginalExtraProfile parameters ell M representative k) +
      (∑ k, proposition72OriginalRootProfile parameters ell M representative k) = M.definition71Rho := by
  rw [proposition72OriginalExtraProfile_sum, proposition72OriginalRootProfile_sum]
  unfold LabeledMolecule.definition71Rho
  omega

/-- Read the actual original profile at its specified original total counts. -/
def proposition72ActualNumericalProfile (totalAtoms rho : ℕ)
    (atomCount : M.data.incidence.atomCount = totalAtoms) (rhoCount : M.definition71Rho = rho) :
    Proposition72NumericalProfile (PositiveCumulantLayerIndex ell.1) totalAtoms rho :=
  ⟨⟨proposition72OriginalAtomProfile parameters ell M representative,
      proposition72OriginalExtraProfile parameters ell M representative,
      proposition72OriginalRootProfile parameters ell M representative,
      M.initialLinkParticleNumber⟩,
    (proposition72OriginalAtomProfile_sum parameters ell M representative).trans atomCount,
    (proposition72OriginalProfile_rho parameters ell M representative).trans rhoCount⟩

/-- The full actual reader into the finite union over ALL original profiles. -/
def proposition72ActualProfiledCode (totalAtoms rho P : ℕ)
    (atomCount : M.data.incidence.atomCount = totalAtoms) (rhoCount : M.definition71Rho = rho)
    (lineBound : M.data.incidence.lineCount ≤ P)
    {H : Finset ℕ} (rootSet : M.labels.rootLabelSet M.data.layers = H) :
    Proposition72ProfiledCodeChoices (PositiveCumulantLayerIndex ell.1) (Proposition72CodeInterface ell)
      totalAtoms rho P (proposition72InterfaceLower ell) (proposition72InterfaceUpper ell)
      (proposition72FirstLayer ell) (equation587TerminalPositiveLayer ell) H :=
  ⟨proposition72ActualNumericalProfile parameters ell M representative totalAtoms rho atomCount rhoCount,
    proposition72ActualCompleteFiniteCode parameters ell M representative P lineBound rootSet⟩

end
end Boltzmann.HardSphere
