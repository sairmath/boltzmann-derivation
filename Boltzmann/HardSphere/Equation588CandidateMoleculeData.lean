module

public import Boltzmann.HardSphere.Equation588CandidateInitialLinkData
public import Boltzmann.HardSphere.Equation588CandidateLinePathWellFormed

/-!
# Equation (5.88) candidate molecule data

This module bundles the already constructed equation-(5.88) candidate raw
incidence, full-occurrence layer data, and transported initial-link data into
one `MoleculeData`.  It then packages the exact component certificates into
the complete implemented `MoleculeData.WellFormed` conjunction.

No new carrier identification or counting argument is introduced here.  In
particular, the result is not yet a `LabeledMolecule`: injective inherited
labels still require the separate explicit label-kernel boundary.  Thus this
module does not by itself prove equation (5.88) or a Definition 3.20
representative statement.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere
namespace Section15StructuralEngine

open Boltzmann.Molecule

noncomputable section

variable {parameters : Proposition325Parameters}
variable {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
variable
  (sequence : Section15StructuralSequence parameters ell H)

/-- The exact implemented molecule data assembled on the candidate raw
incidence carrier. -/
def equation588CandidateMoleculeData : MoleculeData where
  incidence := equation588CandidateRawIncidence sequence
  layers := equation588CandidateLayerData sequence
  links := equation588CandidateInitialLinkData sequence

/-- Naming law for the bundled candidate incidence. -/
@[simp] theorem equation588CandidateMoleculeData_incidence :
    (equation588CandidateMoleculeData sequence).incidence =
      equation588CandidateRawIncidence sequence :=
  rfl

/-- Naming law for the bundled full-occurrence layer data. -/
@[simp] theorem equation588CandidateMoleculeData_layers :
    (equation588CandidateMoleculeData sequence).layers =
      equation588CandidateLayerData sequence :=
  rfl

/-- Naming law for the bundled transported initial-link data. -/
@[simp] theorem equation588CandidateMoleculeData_links :
    (equation588CandidateMoleculeData sequence).links =
      equation588CandidateInitialLinkData sequence :=
  rfl

/-- Complete implemented Definition 3.1 well-formedness for the assembled
equation-(5.88) candidate molecule data. -/
theorem equation588CandidateMoleculeData_wellFormed :
    (equation588CandidateMoleculeData sequence).WellFormed where
  linePathWellFormed :=
    equation588CandidateRawIncidence_linePathWellFormed sequence
  atomsHaveTwoTopPorts :=
    equation588CandidateRawIncidence_atomsHaveTwoTopPorts sequence
  atomsHaveTwoBottomPorts :=
    equation588CandidateRawIncidence_atomsHaveTwoBottomPorts sequence
  parentAcyclic :=
    equation588CandidateRawIncidence_parentAcyclic sequence
  layerWellFormed :=
    equation588CandidateLayerData_wellFormed sequence
  initialLinkWellFormed :=
    equation588CandidateInitialLinkData_wellFormed sequence

end

end Section15StructuralEngine

/-! Compatibility API: original regular types and computational entry points
are retained; their proofs and implementation reuse the structural engine. -/

open Boltzmann.Molecule

noncomputable abbrev equation588CandidateMoleculeData :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) =>
    @Section15StructuralEngine.equation588CandidateMoleculeData parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

@[simp] theorem equation588CandidateMoleculeData_incidence :
  ∀ {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
    {H : Finset.{0} ℕ} (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H),
    Eq.{1}
      (MoleculeData.incidence
        (@equation588CandidateMoleculeData parameters ell H
          sequence))
      (@equation588CandidateRawIncidence parameters ell H
        sequence) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) =>
    @Section15StructuralEngine.equation588CandidateMoleculeData_incidence parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

@[simp] theorem equation588CandidateMoleculeData_layers :
  ∀ {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
    {H : Finset.{0} ℕ} (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H),
    Eq.{1}
      (MoleculeData.layers
        (@equation588CandidateMoleculeData parameters ell H
          sequence))
      (@equation588CandidateLayerData parameters ell H
        sequence) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) =>
    @Section15StructuralEngine.equation588CandidateMoleculeData_layers parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

@[simp] theorem equation588CandidateMoleculeData_links :
  ∀ {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
    {H : Finset.{0} ℕ} (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H),
    Eq.{1}
      (MoleculeData.links
        (@equation588CandidateMoleculeData parameters ell H
          sequence))
      (@equation588CandidateInitialLinkData parameters ell H
        sequence) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) =>
    @Section15StructuralEngine.equation588CandidateMoleculeData_links parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

theorem equation588CandidateMoleculeData_wellFormed :
  ∀ {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
    {H : Finset.{0} ℕ} (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H),
    MoleculeData.WellFormed
      (@equation588CandidateMoleculeData parameters ell H
        sequence) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) =>
    @Section15StructuralEngine.equation588CandidateMoleculeData_wellFormed parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

end Boltzmann.HardSphere
