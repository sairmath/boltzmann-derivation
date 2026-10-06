module

public import Boltzmann.Estimates.Proposition72TruncationCodeRealization

/-!
# Equality of actual truncation profiled readers recovers original classes

Actual numerical counts are retained in the whole dependent code union.
Equality of two actual readers supplies a common full realization and
therefore the complete original labeled isomorphism, hence equality in
the original predicate's own representative quotient.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Section10
open Classical Boltzmann.HardSphere
noncomputable section

/-- Literal actual readbacks for a member of the existing whole profile union. -/
abbrev TruncationProfiledCodeRealization
    {scales : RealScaleSequence} {Gamma : ℕ}
    {ell : PositiveCumulantLayerIndex scales.layers}
    {totalAtoms rho P : ℕ} {H : Finset ℕ}
    (code : Proposition72ProfiledCodeChoices (PositiveCumulantLayerIndex ell.1)
      (Proposition72CodeInterface ell) totalAtoms rho P
      (proposition72InterfaceLower ell) (proposition72InterfaceUpper ell)
      (proposition72FirstLayer ell) (proposition72LastLayer ell) H)
    {M : LabeledMolecule} (source : RealScaleTruncationFClauses scales Gamma ell M) : Prop :=
  TruncationFullCodeRealization code.2 source.codeGeometry

namespace RealScaleTruncationFClauses
variable {scales : RealScaleSequence} {Gamma : ℕ}
variable {ell : PositiveCumulantLayerIndex scales.layers} {M N : LabeledMolecule}
variable (source : RealScaleTruncationFClauses scales Gamma ell M)
variable (target : RealScaleTruncationFClauses scales Gamma ell N)
variable (dimension : 1 ≤ scales.dimension)
variable (small : (Gamma : ℝ) + 2 ≤ |Real.log scales.epsilon|)
variable {H : Finset ℕ}
variable (rootsM : M.labels.rootLabelSet M.data.layers = H)
variable (rootsN : N.labels.rootLabelSet N.data.layers = H)
variable (totalAtoms rho : ℕ)
variable (atomsM : M.data.incidence.atomCount = totalAtoms) (rhoM : M.definition71Rho = rho)
variable (atomsN : N.data.incidence.atomCount = totalAtoms) (rhoN : N.definition71Rho = rho)

/-- The actual reader supplies its realization in the full dependent union. -/
theorem profiledCode_realization :
    TruncationProfiledCodeRealization
      (source.profiledCode dimension small rootsM totalAtoms rho atomsM rhoM) source :=
  source.fullCode_realization dimension small rootsM

/-- Equality of actual full profiled readers yields the original labeled
isomorphism; no reconstruction conclusion is a source assumption. -/
def profiledCode_eq_labeledIso
    (same : source.profiledCode dimension small rootsM totalAtoms rho atomsM rhoM =
      target.profiledCode dimension small rootsN totalAtoms rho atomsN rhoN) : LabeledMoleculeIso M N := by
  have left : TruncationProfiledCodeRealization
      (target.profiledCode dimension small rootsN totalAtoms rho atomsN rhoN) source :=
    same ▸ source.profiledCode_realization dimension small rootsM totalAtoms rho atomsM rhoM
  exact left.originalLabeledIso
    (target.profiledCode_realization dimension small rootsN totalAtoms rho atomsN rhoN)

/-- Class equality is in the original predicate's own Definition-3.3
setoid, without replacing it by a smaller auxiliary family. -/
theorem profiledCode_eq_originalClass
    (predicate : LabeledMolecule → Prop) (memberM : predicate M) (memberN : predicate N)
    (same : source.profiledCode dimension small rootsM totalAtoms rho atomsM rhoM =
      target.profiledCode dimension small rootsN totalAtoms rho atomsN rhoN) :
    Quotient.mk (representativeSetoid predicate) ⟨M, memberM⟩ =
      Quotient.mk (representativeSetoid predicate) ⟨N, memberN⟩ :=
  Quotient.sound ⟨source.profiledCode_eq_labeledIso target dimension small rootsM rootsN
    totalAtoms rho atomsM rhoM atomsN rhoN same⟩

end RealScaleTruncationFClauses
end
end Boltzmann.Molecule.Section10
