module

public import Boltzmann.Estimates.Proposition72TruncationClassEncoding
public import Boltzmann.Estimates.Proposition72TruncationZeroProfile

/-!
# Original zero-rho truncation classes use a single exact numerical profile

Zero rho allows atoms at the exceptional top. The proved original profile
is therefore used to restrict the actual class injection to one full
finite code fiber. The existing zero-profile bound then counts these
original classes without a spurious layer-distribution cost.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Section10
open Classical Boltzmann.HardSphere
noncomputable section

/-- The actual forced profile: all atoms at the exceptional top, with zero
rank, crossing and original initial-support coordinates. -/
def proposition72TruncationZeroNumericalProfile {L : ℕ}
    (ell : PositiveCumulantLayerIndex L) (totalAtoms : ℕ) :
    Proposition72NumericalProfile (PositiveCumulantLayerIndex ell.1) totalAtoms 0 :=
  ⟨⟨fun k => if k = proposition72LastLayer ell then totalAtoms else 0,
    fun _ => 0, fun _ => 0, 0⟩, by simp, by simp⟩

/-- The actual original reader has this exact profile; zero rho is never
replaced by a false zero-total-atoms assertion. -/
theorem RealScaleTruncationFClauses.profiledCode_profile_of_rho_zero
    {scales : RealScaleSequence} {Gamma : ℕ}
    {ell : PositiveCumulantLayerIndex scales.layers} {M : LabeledMolecule}
    (source : RealScaleTruncationFClauses scales Gamma ell M)
    (dimension : 1 ≤ scales.dimension) (small : (Gamma : ℝ) + 2 ≤ |Real.log scales.epsilon|)
    {H : Finset ℕ} (roots : M.labels.rootLabelSet M.data.layers = H)
    (totalAtoms : ℕ) (atoms : M.data.incidence.atomCount = totalAtoms) (zero : M.definition71Rho = 0) :
    (source.profiledCode dimension small roots totalAtoms 0 atoms zero).1 =
      proposition72TruncationZeroNumericalProfile ell totalAtoms := by
  apply Subtype.ext
  apply Prod.ext
  · change source.atomProfile = _
    rw [source.atomProfile_eq_terminal_of_rho_zero zero, atoms]
    rfl
  · apply Prod.ext
    · exact funext (source.extraProfile_eq_zero_of_rho_zero zero)
    · apply Prod.ext
      · exact funext (source.rootProfile_eq_zero_of_rho_zero zero)
      · exact source.initialSupport_eq_zero_of_rho_zero zero

variable (scales : RealScaleSequence) (Gamma : ℕ)
variable (ell : PositiveCumulantLayerIndex scales.layers) (H : Finset ℕ) (totalAtoms : ℕ)
variable (dimension : 1 ≤ scales.dimension)
variable (small : (Gamma : ℝ) + 2 ≤ |Real.log scales.epsilon|)

private theorem zeroProfile (fiber : RealScaleTruncationFFixedSizeRhoFiber scales Gamma ell H totalAtoms 0) :
    (proposition72TruncationClassCode scales Gamma ell H totalAtoms 0 dimension small fiber).1 =
      proposition72TruncationZeroNumericalProfile ell totalAtoms := by
  let M := proposition72TruncationClassRepresentative scales Gamma ell H totalAtoms 0 fiber
  have facts := proposition72TruncationClassRepresentative_spec scales Gamma ell H totalAtoms 0 fiber
  exact M.2.profiledCode_profile_of_rho_zero dimension small facts.2.2.2 totalAtoms facts.2.1 facts.2.2.1

/-- The actual original class code lands in the single forced full fiber. -/
def proposition72TruncationZeroClassCode
    (fiber : RealScaleTruncationFFixedSizeRhoFiber scales Gamma ell H totalAtoms 0) :
    Proposition72FullCodeChoices (PositiveCumulantLayerIndex ell.1) (Proposition72CodeInterface ell)
      (proposition72TruncationZeroNumericalProfile ell totalAtoms).atoms
      (proposition72TruncationZeroNumericalProfile ell totalAtoms).extras
      (proposition72TruncationZeroNumericalProfile ell totalAtoms).roots scales.proposition72LineCap
      (proposition72InterfaceLower ell) (proposition72InterfaceUpper ell)
      (proposition72FirstLayer ell) (proposition72LastLayer ell)
      (proposition72TruncationZeroNumericalProfile ell totalAtoms).initial H :=
  (Equiv.sigmaSubtype (proposition72TruncationZeroNumericalProfile ell totalAtoms))
    ⟨proposition72TruncationClassCode scales Gamma ell H totalAtoms 0 dimension small fiber,
      zeroProfile scales Gamma ell H totalAtoms dimension small fiber⟩

/-- Restricting to the proved exact profile retains original-class injectivity. -/
theorem proposition72TruncationZeroClassCode_injective :
    Function.Injective (proposition72TruncationZeroClassCode scales Gamma ell H totalAtoms dimension small) := by
  intro first second same
  apply proposition72TruncationClassCode_injective scales Gamma ell H totalAtoms 0 dimension small
  have equal := (Equiv.sigmaSubtype (proposition72TruncationZeroNumericalProfile ell totalAtoms)).injective same
  exact congrArg Subtype.val equal

include dimension small in
/-- Zero-budget ORIGINAL classes retain the universal atom exponential,
including the possibly nonempty exceptional top. -/
theorem proposition72TruncationClass_zero_card_le :
    Nat.card (RealScaleTruncationFFixedSizeRhoFiber scales Gamma ell H totalAtoms 0) ≤
      (3125 * 2 ^ 33) ^ totalAtoms := by
  by_cases inhabited : Nonempty (RealScaleTruncationFFixedSizeRhoFiber scales Gamma ell H totalAtoms 0)
  · obtain ⟨fiber⟩ := inhabited
    let M := proposition72TruncationClassRepresentative scales Gamma ell H totalAtoms 0 fiber
    have facts := proposition72TruncationClassRepresentative_spec scales Gamma ell H totalAtoms 0 fiber
    have profile := M.2.profiledCode_profile_of_rho_zero dimension small facts.2.2.2
      totalAtoms facts.2.1 facts.2.2.1
    have bound := M.2.zero_fullCodeChoices_card_le facts.2.2.1 scales.proposition72LineCap H
    change Nat.card (Proposition72FullCodeChoices
      (PositiveCumulantLayerIndex ell.1) (Proposition72CodeInterface ell)
      (M.2.profiledCode dimension small facts.2.2.2 totalAtoms 0 facts.2.1 facts.2.2.1).1.atoms
      (M.2.profiledCode dimension small facts.2.2.2 totalAtoms 0 facts.2.1 facts.2.2.1).1.extras
      (M.2.profiledCode dimension small facts.2.2.2 totalAtoms 0 facts.2.1 facts.2.2.1).1.roots
      scales.proposition72LineCap
      (proposition72InterfaceLower ell) (proposition72InterfaceUpper ell)
      (proposition72FirstLayer ell) (proposition72LastLayer ell)
      (M.2.profiledCode dimension small facts.2.2.2 totalAtoms 0 facts.2.1 facts.2.2.1).1.initial H) ≤
        (3125 * 2 ^ 33) ^ M.1.data.incidence.atomCount at bound
    rw [profile, facts.2.1] at bound
    exact (Nat.card_le_card_of_injective _
      (proposition72TruncationZeroClassCode_injective scales Gamma ell H totalAtoms dimension small)).trans bound
  · letI : IsEmpty (RealScaleTruncationFFixedSizeRhoFiber scales Gamma ell H totalAtoms 0) :=
      not_nonempty_iff.mp inhabited
    rw [Nat.card_of_isEmpty]
    exact Nat.zero_le _

end
end Boltzmann.Molecule.Section10
