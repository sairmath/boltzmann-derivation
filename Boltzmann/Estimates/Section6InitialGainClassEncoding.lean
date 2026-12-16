module

public import Boltzmann.Estimates.Section6InitialGainPackedRecovery
public import Boltzmann.Estimates.Section6InitialGainSourceSize
public import Boltzmann.Molecule.InitialGainIsomorphismQuotient

/-!
# Fixed physical size/rho classes enter the existing complete code union

Each element is an original gain-preserving root class together with an
actual qualified representative witnessing its atom count and corrected
physical rho. The chosen witness supplies the same full physical code,
with the separate real links and gains recoverable from its initial slot.
Equal codes recover an initial-gain molecule isomorphism and hence equality
in the original quotient. No old clause D, new source quotient, counting
premise or geometric integral invariance is used.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.Section6InitialGainClassEncoding

open Classical Boltzmann.Molecule Boltzmann.Molecule.Section10 Boltzmann.HardSphere
open Section6InitialGainPhysicalCode Section6InitialGainSourceSize
open Section6InitialGainPackedRecovery
noncomputable section

/-- Fixed original atom count and physical rho in the original corrected
regular root quotient, witnessed by one and the same actual representative. -/
abbrev RegularFixedSizeRhoFiber (parameters : Proposition325Parameters)
    (ell : PositiveCumulantLayerIndex parameters.L) (H : Finset ℕ) (m rho : ℕ) :=
  {cls : InitialGainExactFRootClass (parameters.fParameters ell) H //
    ∃ representative : InitialGainExactFRootRepresentative (parameters.fParameters ell) H,
      Quotient.mk _ representative = cls ∧
        representative.1.molecule.data.incidence.atomCount = m ∧
        representative.1.definition71Rho = rho}

/-- The corresponding original bounded-error root quotient, retaining the
actual exceptional top, gains and literal root-label set. -/
abbrev ErrorFixedSizeRhoFiber (parameters : Proposition325Parameters)
    (ell : PositiveCumulantLayerIndex parameters.L) (H : Finset ℕ) (m rho : ℕ) :=
  {cls : InitialGainExactFErrorRootClass (parameters.fParameters ell) H //
    ∃ representative : InitialGainExactFErrorRootRepresentative (parameters.fParameters ell) H,
      Quotient.mk _ representative = cls ∧
        representative.1.molecule.data.incidence.atomCount = m ∧
        representative.1.definition71Rho = rho}

private abbrev CodeChoices {L : ℕ} (ell : PositiveCumulantLayerIndex L)
    (H : Finset ℕ) (m rho P : ℕ) :=
  Proposition72ProfiledCodeChoices (PositiveCumulantLayerIndex ell.1)
    (Proposition72CodeInterface ell) m rho P
    (proposition72InterfaceLower ell) (proposition72InterfaceUpper ell)
    (proposition72FirstLayer ell) (proposition72LastLayer ell) H

section Profile
variable {scales : RealScaleSequence} {ell : PositiveCumulantLayerIndex scales.layers}
variable {decorated : InitialGainMolecule} {P : ℕ}
variable (source : Input ell decorated P)
variable {H : Finset ℕ}
variable (rootSet : decorated.molecule.labels.rootLabelSet decorated.molecule.data.layers = H)
variable (m rho : ℕ)
variable (atoms : decorated.molecule.data.incidence.atomCount = m)
variable (budget : decorated.definition71Rho = rho)

private def profiledCode : CodeChoices ell H m rho P :=
  ⟨⟨⟨source.atomProfile, source.extraProfile, source.rootProfile,
        decorated.initialSupportParticleNumber⟩,
      source.atomProfile_sum.trans atoms, by
        have old := source.profile_linkedBudget
        have support := decorated.initialSupportParticleNumber_eq
        have physical := decorated.definition71Rho_eq
        change decorated.initialSupportParticleNumber + (∑ k, source.extraProfile k) +
          (∑ k, source.rootProfile k) = rho
        omega⟩,
    actualPackedCode source rootSet⟩

private abbrev ProfiledRealization {m rho : ℕ} (code : CodeChoices ell H m rho P)
    (geometry : Proposition72LayeredCodeGeometry ell decorated.molecule) : Prop :=
  PackedRealization code.2 geometry

private theorem profiledCode_realization :
    ProfiledRealization (profiledCode source rootSet m rho atoms budget) source.geometry :=
  actualPackedRealization source rootSet

variable {other : InitialGainMolecule}
variable (target : Input ell other P)
variable (otherRootSet : other.molecule.labels.rootLabelSet other.molecule.data.layers = H)
variable (otherAtoms : other.molecule.data.incidence.atomCount = m)
variable (otherBudget : other.definition71Rho = rho)

private def profiledCodeIso
    (same : profiledCode source rootSet m rho atoms budget =
      profiledCode target otherRootSet m rho otherAtoms otherBudget) :
    InitialGainMoleculeIso decorated other := by
  have left : ProfiledRealization
      (profiledCode target otherRootSet m rho otherAtoms otherBudget) source.geometry :=
    same ▸ profiledCode_realization source rootSet m rho atoms budget
  exact initialGainIso left
    (profiledCode_realization target otherRootSet m rho otherAtoms otherBudget)

end Profile

variable (parameters : Proposition325Parameters)
variable (ell : PositiveCumulantLayerIndex parameters.L) (H : Finset ℕ) (m rho : ℕ)

private abbrev indexScales : RealScaleSequence :=
  RealScaleSequence.ofParameters parameters.scaleDimension parameters.L parameters.epsilon

private def regularRepresentative (fiber : RegularFixedSizeRhoFiber parameters ell H m rho) :
    InitialGainExactFRootRepresentative (parameters.fParameters ell) H :=
  Classical.choose fiber.2

private theorem regularRepresentative_spec
    (fiber : RegularFixedSizeRhoFiber parameters ell H m rho) :
    let M := regularRepresentative parameters ell H m rho fiber
    Quotient.mk _ M = fiber.1 ∧
      M.1.molecule.data.incidence.atomCount = m ∧ M.1.definition71Rho = rho :=
  Classical.choose_spec fiber.2

private theorem regularInput (fiber : RegularFixedSizeRhoFiber parameters ell H m rho) :
    Input ell (regularRepresentative parameters ell H m rho fiber).1
      (parameters.fParameters ell).exactFLineBound :=
  Input.ofRegular parameters ell (regularRepresentative parameters ell H m rho fiber).1
    (regularRepresentative parameters ell H m rho fiber).2.1
    (parameters.fParameters ell).exactFLineBound
    (regular_rawBounds parameters ell (regularRepresentative parameters ell H m rho fiber).1
      (regularRepresentative parameters ell H m rho fiber).2.1).1

private def regularCode (fiber : RegularFixedSizeRhoFiber parameters ell H m rho) :
    CodeChoices ell H m rho (parameters.fParameters ell).exactFLineBound :=
  let M := regularRepresentative parameters ell H m rho fiber
  let facts := regularRepresentative_spec parameters ell H m rho fiber
  profiledCode (scales := indexScales parameters)
    (regularInput parameters ell H m rho fiber) M.2.2.2 m rho facts.2.1 facts.2.2

private theorem regularCode_injective :
    Function.Injective (regularCode parameters ell H m rho) := by
  intro first second same
  let M := regularRepresentative parameters ell H m rho first
  let N := regularRepresentative parameters ell H m rho second
  have factsM := regularRepresentative_spec parameters ell H m rho first
  have factsN := regularRepresentative_spec parameters ell H m rho second
  have iso : InitialGainMoleculeIso M.1 N.1 :=
    profiledCodeIso (scales := indexScales parameters)
      (regularInput parameters ell H m rho first) M.2.2.2 m rho factsM.2.1 factsM.2.2
      (regularInput parameters ell H m rho second) N.2.2.2 factsN.2.1 factsN.2.2 same
  have classes : Quotient.mk
      (Setoid.comap
        (Subtype.val : InitialGainExactFRootRepresentative (parameters.fParameters ell) H →
          InitialGainMolecule) initialGainMoleculeSetoid) M =
      Quotient.mk _ N := Quotient.sound ⟨iso⟩
  apply Subtype.ext
  exact factsM.1.symm.trans (classes.trans factsN.1)

private def errorRepresentative (fiber : ErrorFixedSizeRhoFiber parameters ell H m rho) :
    InitialGainExactFErrorRootRepresentative (parameters.fParameters ell) H :=
  Classical.choose fiber.2

private theorem errorRepresentative_spec
    (fiber : ErrorFixedSizeRhoFiber parameters ell H m rho) :
    let M := errorRepresentative parameters ell H m rho fiber
    Quotient.mk _ M = fiber.1 ∧
      M.1.molecule.data.incidence.atomCount = m ∧ M.1.definition71Rho = rho :=
  Classical.choose_spec fiber.2

private theorem errorInput (fiber : ErrorFixedSizeRhoFiber parameters ell H m rho) :
    Input ell (errorRepresentative parameters ell H m rho fiber).1
      (parameters.fParameters ell).exactFLineBound :=
  Input.ofBoundedError parameters ell (errorRepresentative parameters ell H m rho fiber).1
    (errorRepresentative parameters ell H m rho fiber).2.1
    (parameters.fParameters ell).exactFLineBound
    (boundedError_rawBounds parameters ell (errorRepresentative parameters ell H m rho fiber).1
      (errorRepresentative parameters ell H m rho fiber).2.1).1

private def errorCode (fiber : ErrorFixedSizeRhoFiber parameters ell H m rho) :
    CodeChoices ell H m rho (parameters.fParameters ell).exactFLineBound :=
  let M := errorRepresentative parameters ell H m rho fiber
  let facts := errorRepresentative_spec parameters ell H m rho fiber
  profiledCode (scales := indexScales parameters)
    (errorInput parameters ell H m rho fiber) M.2.2.2 m rho facts.2.1 facts.2.2

private theorem errorCode_injective :
    Function.Injective (errorCode parameters ell H m rho) := by
  intro first second same
  let M := errorRepresentative parameters ell H m rho first
  let N := errorRepresentative parameters ell H m rho second
  have factsM := errorRepresentative_spec parameters ell H m rho first
  have factsN := errorRepresentative_spec parameters ell H m rho second
  have iso : InitialGainMoleculeIso M.1 N.1 :=
    profiledCodeIso (scales := indexScales parameters)
      (errorInput parameters ell H m rho first) M.2.2.2 m rho factsM.2.1 factsM.2.2
      (errorInput parameters ell H m rho second) N.2.2.2 factsN.2.1 factsN.2.2 same
  have classes : Quotient.mk
      (Setoid.comap
        (Subtype.val : InitialGainExactFErrorRootRepresentative (parameters.fParameters ell) H →
          InitialGainMolecule) initialGainMoleculeSetoid) M =
      Quotient.mk _ N := Quotient.sound ⟨iso⟩
  apply Subtype.ext
  exact factsM.1.symm.trans (classes.trans factsN.1)

/-- The actual regular fixed fiber is finite and injects into the complete
existing profile code union with its corrected physical s0 and rho. -/
theorem regular_finite_and_card_le :
    Finite (RegularFixedSizeRhoFiber parameters ell H m rho) ∧
      Nat.card (RegularFixedSizeRhoFiber parameters ell H m rho) ≤
        Nat.card (Proposition72ProfiledCodeChoices
          (PositiveCumulantLayerIndex ell.1) (Proposition72CodeInterface ell)
          m rho (parameters.fParameters ell).exactFLineBound
          (proposition72InterfaceLower ell) (proposition72InterfaceUpper ell)
          (proposition72FirstLayer ell) (proposition72LastLayer ell) H) :=
  ⟨Finite.of_injective _ (regularCode_injective parameters ell H m rho),
    Nat.card_le_card_of_injective _ (regularCode_injective parameters ell H m rho)⟩

/-- The actual bounded-error fixed fiber has the same finite-code bound,
without replacing its original terminal condition or gain-preserving class. -/
theorem error_finite_and_card_le :
    Finite (ErrorFixedSizeRhoFiber parameters ell H m rho) ∧
      Nat.card (ErrorFixedSizeRhoFiber parameters ell H m rho) ≤
        Nat.card (Proposition72ProfiledCodeChoices
          (PositiveCumulantLayerIndex ell.1) (Proposition72CodeInterface ell)
          m rho (parameters.fParameters ell).exactFLineBound
          (proposition72InterfaceLower ell) (proposition72InterfaceUpper ell)
          (proposition72FirstLayer ell) (proposition72LastLayer ell) H) :=
  ⟨Finite.of_injective _ (errorCode_injective parameters ell H m rho),
    Nat.card_le_card_of_injective _ (errorCode_injective parameters ell H m rho)⟩

end
end Boltzmann.Estimates.Section6InitialGainClassEncoding
