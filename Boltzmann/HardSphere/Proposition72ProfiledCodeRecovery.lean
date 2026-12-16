module

public import Boltzmann.HardSphere.Proposition72CompleteCodeRealization
public import Boltzmann.HardSphere.Proposition72ActualNumericalProfile

/-!
# Equality of actual profiled codes recovers the original equivalence class

The finite profile union includes all original atom, recollision, crossing
and initial-support coordinates. Equality of its actual readers transports
the proved readbacks into a common complete code. The original labeled
isomorphism is then constructed by the established full decoder. Class
equality holds in the original representative predicate's own setoid.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical Boltzmann.Molecule
noncomputable section

/-- Actual complete readbacks for one code in the entire profile union. -/
abbrev Proposition72ProfiledCodeRealization
    (parameters : Proposition325Parameters)
    (ell : PositiveCumulantLayerIndex parameters.L)
    {totalAtoms rho P : ℕ} {H : Finset ℕ}
    (code : Proposition72ProfiledCodeChoices (PositiveCumulantLayerIndex ell.1)
      (Proposition72CodeInterface ell) totalAtoms rho P
      (proposition72InterfaceLower ell) (proposition72InterfaceUpper ell)
      (proposition72FirstLayer ell) (equation587TerminalPositiveLayer ell) H)
    (M : LabeledMolecule)
    (representative : MoleculeData.ExactIsFRepresentative (parameters.fParameters ell) M) : Prop :=
  Proposition72CompleteCodeRealization parameters ell code.2 M representative

variable (parameters : Proposition325Parameters)
variable (ell : PositiveCumulantLayerIndex parameters.L)
variable (M N : LabeledMolecule)
variable (representativeM : MoleculeData.ExactIsFRepresentative (parameters.fParameters ell) M)
variable (representativeN : MoleculeData.ExactIsFRepresentative (parameters.fParameters ell) N)
variable (totalAtoms rho P : ℕ)
variable (atomsM : M.data.incidence.atomCount = totalAtoms) (rhoM : M.definition71Rho = rho)
variable (atomsN : N.data.incidence.atomCount = totalAtoms) (rhoN : N.definition71Rho = rho)
variable (linesM : M.data.incidence.lineCount ≤ P) (linesN : N.data.incidence.lineCount ≤ P)
variable {H : Finset ℕ}
variable (rootM : M.labels.rootLabelSet M.data.layers = H) (rootN : N.labels.rootLabelSet N.data.layers = H)

/-- The actual reader supplies its complete realization in the whole union. -/
theorem proposition72ActualProfiledCode_realization :
    Proposition72ProfiledCodeRealization parameters ell
      (proposition72ActualProfiledCode parameters ell M representativeM totalAtoms rho P atomsM rhoM linesM rootM)
      M representativeM :=
  proposition72ActualCompleteFiniteCode_realization parameters ell M representativeM P linesM rootM

/-- Equality of the complete actual readers, including original numerical
profiles, yields the full original labeled isomorphism with no recovery premise. -/
def proposition72ActualProfiledCode_eq_labeledIso
    (same : proposition72ActualProfiledCode parameters ell M representativeM
        totalAtoms rho P atomsM rhoM linesM rootM =
      proposition72ActualProfiledCode parameters ell N representativeN
        totalAtoms rho P atomsN rhoN linesN rootN) : LabeledMoleculeIso M N := by
  have left : Proposition72ProfiledCodeRealization parameters ell
      (proposition72ActualProfiledCode parameters ell N representativeN
        totalAtoms rho P atomsN rhoN linesN rootN) M representativeM :=
    same ▸ proposition72ActualProfiledCode_realization parameters ell M representativeM
      totalAtoms rho P atomsM rhoM linesM rootM
  exact left.originalLabeledIso
    (proposition72ActualProfiledCode_realization parameters ell N representativeN
      totalAtoms rho P atomsN rhoN linesN rootN)

/-- The equality is in the ORIGINAL predicate's own representative setoid;
no auxiliary exact-F quotient replaces the source family. -/
theorem proposition72ActualProfiledCode_eq_originalClass
    (predicate : LabeledMolecule → Prop) (sourceM : predicate M) (sourceN : predicate N)
    (same : proposition72ActualProfiledCode parameters ell M representativeM
        totalAtoms rho P atomsM rhoM linesM rootM =
      proposition72ActualProfiledCode parameters ell N representativeN
        totalAtoms rho P atomsN rhoN linesN rootN) :
    (Quotient.mk (representativeSetoid predicate) ⟨M, sourceM⟩) =
      Quotient.mk (representativeSetoid predicate) ⟨N, sourceN⟩ :=
  Quotient.sound ⟨proposition72ActualProfiledCode_eq_labeledIso parameters ell M N
    representativeM representativeN totalAtoms rho P atomsM rhoM atomsN rhoN linesM linesN rootM rootN same⟩

end
end Boltzmann.HardSphere
