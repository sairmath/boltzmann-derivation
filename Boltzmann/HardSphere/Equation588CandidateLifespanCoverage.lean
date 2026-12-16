module

public import Boltzmann.HardSphere.Equation588CandidateMoleculeData
public import Boltzmann.Molecule.AllParticleLineLifespanCoverage

/-!
# Complete lifespan coverage for the equation-(5.88) candidate

This module records the exact candidate layer bounds and proves the complete
raw-line lifespan boundary used by the corrected Definition 3.20 predicates.
For each raw line, the proof decodes its pushout owner through the registered
equivalence and compares the least and greatest indices of the full literal
occurrence carrier.  It includes atom-free lines and uses no line count or
aggregate identity.

The result supplies only the bounds and all-line lifespan part of the future
representative proof.  It does not prove any Definition 3.20 clause or
equation (5.88).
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

/-- The candidate's lower physical layer is literally one. -/
@[simp] theorem equation588CandidateLayerData_ellLo_eq_one :
    (equation588CandidateLayerData sequence).bounds.ellLo = 1 :=
  rfl

/-- The candidate's upper physical layer is the selected positive cumulant
layer index. -/
@[simp] theorem equation588CandidateLayerData_ellHi_eq :
    (equation588CandidateLayerData sequence).bounds.ellHi = ell.1 :=
  rfl

/-- The least full literal occurrence of a pushout line precedes its greatest
full literal occurrence. -/
theorem equation588FirstOccurrenceIndex_le_lastOccurrenceIndex
    (owner : Equation588PushoutLine sequence) :
    equation588FirstOccurrenceIndex sequence owner ≤
      equation588LastOccurrenceIndex sequence owner :=
  equation588FirstOccurrenceIndex_le sequence owner
    (equation588LastOccurrenceIndex sequence owner)

/-- Pointwise complete-carrier lifespan coverage: the candidate finish of
each raw line contains its candidate start.  Both endpoints come from extrema
of the full literal occurrence carrier, including empty source occurrences. -/
theorem equation588CandidateFinishLayer_contains_startLayer
    (rawLine : (equation588CandidateRawIncidence sequence).Line) :
    ((equation588CandidateLayerData sequence).finishLayer rawLine).Contains
      ((equation588CandidateLayerData sequence).startLayer rawLine) := by
  let owner := (equation588PushoutLineEquivIdentity sequence).symm rawLine
  have firstOrder : equation588FirstOccurrenceIndex sequence owner ≤
      equation588LastOccurrenceIndex sequence owner :=
    equation588FirstOccurrenceIndex_le_lastOccurrenceIndex sequence owner
  change (equation588CandidateFinishLayer sequence rawLine).Contains
    (equation588CandidateStartLayer sequence rawLine)
  unfold equation588CandidateFinishLayer equation588CandidateLastOccurrence
  dsimp only [equation588CandidateStartLayer, owner] at firstOrder ⊢
  let lastOccurrence :=
    (equation588PushoutLineOccurrenceEquivIndex sequence
      ((equation588PushoutLineEquivIdentity sequence).symm rawLine)).symm
        (equation588LastOccurrenceIndex sequence
          ((equation588PushoutLineEquivIdentity sequence).symm rawLine))
  generalize finishEq :
      (sequence.pieces lastOccurrence.1.1).1.data.layers.finishLayer
        lastOccurrence.1.2 = finish
  cases finish with
  | physical sourceFinish =>
      simp only [FinishLayer.Contains]
      change
        (equation588FirstOccurrenceIndex sequence owner).1.1 ≤
          lastOccurrence.1.1.1
      change
        (equation588FirstOccurrenceIndex sequence owner).1.1 ≤
          (equation588LastOccurrenceIndex sequence owner).1.1 at firstOrder
      rw [equation588PushoutLineOccurrenceEquivIndex_symm_piece]
      exact firstOrder
  | rootSentinel =>
      simp only [FinishLayer.Contains]

/-- Every candidate raw particle-line identity has a nonempty physical
lifespan, including atom-free lines. -/
theorem equation588CandidateLayerData_allParticleLinesHaveNonemptyLifespan :
    (equation588CandidateLayerData sequence).AllParticleLinesHaveNonemptyLifespan := by
  intro rawLine
  exact equation588CandidateFinishLayer_contains_startLayer sequence rawLine

/-- The same exact coverage boundary on the assembled candidate
`MoleculeData`. -/
theorem equation588CandidateMoleculeData_allParticleLinesHaveNonemptyLifespan :
    (equation588CandidateMoleculeData sequence).layers.AllParticleLinesHaveNonemptyLifespan :=
  equation588CandidateLayerData_allParticleLinesHaveNonemptyLifespan sequence

end

end Section15StructuralEngine

/-! The original regular API is retained with its literal public types.
Each wrapper reuses the structural proof above on the unchanged pieces. -/

open Boltzmann.Molecule

theorem equation588CandidateFinishLayer_contains_startLayer :
  ∀ {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
    {H : Finset.{0} ℕ} (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (rawLine :
      RawIncidence.Line
        (@equation588CandidateRawIncidence parameters ell H
          sequence)),
    FinishLayer.Contains
      (LayerData.finishLayer
        (@equation588CandidateLayerData parameters ell H
          sequence)
        rawLine)
      (LayerData.startLayer
        (@equation588CandidateLayerData parameters ell H
          sequence)
        rawLine) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) =>
    @Section15StructuralEngine.equation588CandidateFinishLayer_contains_startLayer parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

theorem equation588CandidateLayerData_allParticleLinesHaveNonemptyLifespan :
  ∀ {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
    {H : Finset.{0} ℕ} (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H),
    LayerData.AllParticleLinesHaveNonemptyLifespan
      (@equation588CandidateLayerData parameters ell H
        sequence) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) =>
    @Section15StructuralEngine.equation588CandidateLayerData_allParticleLinesHaveNonemptyLifespan
      parameters ell H (@Section15StructuralSequence.ofRegular parameters ell H sequence)

@[simp] theorem equation588CandidateLayerData_ellHi_eq :
  ∀ {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
    {H : Finset.{0} ℕ} (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H),
    Eq.{1}
      (LayerBounds.ellHi
        (LayerData.bounds
          (@equation588CandidateLayerData parameters ell H
            sequence)))
      (Subtype.val.{1} ell) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) =>
    @Section15StructuralEngine.equation588CandidateLayerData_ellHi_eq parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

@[simp] theorem equation588CandidateLayerData_ellLo_eq_one :
  ∀ {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
    {H : Finset.{0} ℕ} (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H),
    Eq.{1}
      (LayerBounds.ellLo
        (LayerData.bounds
          (@equation588CandidateLayerData parameters ell H
            sequence)))
      (OfNat.ofNat.{0} 1) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) =>
    @Section15StructuralEngine.equation588CandidateLayerData_ellLo_eq_one parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

theorem equation588CandidateMoleculeData_allParticleLinesHaveNonemptyLifespan :
  ∀ {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
    {H : Finset.{0} ℕ} (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H),
    LayerData.AllParticleLinesHaveNonemptyLifespan
      (MoleculeData.layers
        (@equation588CandidateMoleculeData parameters ell H
          sequence)) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) =>
    @Section15StructuralEngine.equation588CandidateMoleculeData_allParticleLinesHaveNonemptyLifespan
      parameters ell H (@Section15StructuralSequence.ofRegular parameters ell H sequence)

theorem equation588FirstOccurrenceIndex_le_lastOccurrenceIndex :
  ∀ {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
    {H : Finset.{0} ℕ} (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (owner :
      @Equation588PushoutLine parameters ell H
        sequence),
    LE.le.{0}
      (@equation588FirstOccurrenceIndex parameters ell H
        sequence owner)
      (@equation588LastOccurrenceIndex parameters ell H
        sequence owner) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H) =>
    @Section15StructuralEngine.equation588FirstOccurrenceIndex_le_lastOccurrenceIndex parameters ell
      H (@Section15StructuralSequence.ofRegular parameters ell H sequence)

end Boltzmann.HardSphere
