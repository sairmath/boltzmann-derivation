module

public import Boltzmann.HardSphere.Equation588CandidateMoleculeData
public import Boltzmann.HardSphere.Equation588CoherentLabelFreshening

/-!
# Conditional labeling of the equation-(5.88) candidate

This module transports the inherited pushout labels to the implemented
candidate raw-line carrier.  The transport crosses the explicit equivalence
`equation588PushoutLineEquivIdentity`; it does not identify the abstract
pushout carrier with the `RawIncidence` implementation carrier definitionally.

The construction depends explicitly on the exact inherited-label kernel.  A
second declaration instantiates that boundary only after coherent freshening
from the weaker required-label kernel.  Nothing here proves equation (5.88)
or a Definition 3.20 representative statement.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule

noncomputable section

variable {parameters : Proposition325Parameters}
variable {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}

/-- Conditional candidate labeling transported through the registered
pushout-to-raw-line equivalence. -/
def equation588CandidateLineLabeling
    (sequence :
      Equation587ExactRegularRepresentativeSequence parameters ell H)
    (hkernel : Equation588InheritedLabelKernelExact sequence) :
    LineLabeling (equation588CandidateRawIncidence sequence) ℕ where
  toEmbedding :=
    (equation588PushoutLineEquivIdentity sequence).symm.toEmbedding.trans
      (equation588PushoutLineLabelEmbedding sequence hkernel)

/-- A raw line receives the label of its explicitly decoded pushout owner. -/
@[simp] theorem equation588CandidateLineLabeling_apply
    (sequence :
      Equation587ExactRegularRepresentativeSequence parameters ell H)
    (hkernel : Equation588InheritedLabelKernelExact sequence)
    (line : (equation588CandidateRawIncidence sequence).Line) :
    equation588CandidateLineLabeling sequence hkernel line =
      equation588PushoutLineLabel sequence
        ((equation588PushoutLineEquivIdentity sequence).symm line) :=
  rfl

/-- Encoding a pushout owner into the raw-line carrier and labeling it returns
the descended pushout label. -/
@[simp] theorem equation588CandidateLineLabeling_owner
    (sequence :
      Equation587ExactRegularRepresentativeSequence parameters ell H)
    (hkernel : Equation588InheritedLabelKernelExact sequence)
    (owner : Equation588PushoutLine sequence) :
    equation588CandidateLineLabeling sequence hkernel
        (equation588PushoutLineEquivIdentity sequence owner) =
      equation588PushoutLineLabel sequence owner := by
  rw [equation588CandidateLineLabeling_apply]
  exact congrArg (equation588PushoutLineLabel sequence)
    ((equation588PushoutLineEquivIdentity sequence).symm_apply_apply owner)

/-- The transported candidate label of an encoded tagged source line is its
literal source-piece label. -/
@[simp] theorem equation588CandidateLineLabeling_mk
    (sequence :
      Equation587ExactRegularRepresentativeSequence parameters ell H)
    (hkernel : Equation588InheritedLabelKernelExact sequence)
    (line : Equation588TaggedLine sequence) :
    equation588CandidateLineLabeling sequence hkernel
        (equation588PushoutLineEquivIdentity sequence
          (equation588PushoutLineMk sequence line)) =
      equation588TaggedLineLabel sequence line := by
  rw [equation588CandidateLineLabeling_owner]
  exact equation588PushoutLineLabelEmbedding_mk sequence hkernel line

/-- Conditional well-formed labeled candidate; the inherited-label kernel is
an explicit argument and is not derived from the representative sequence. -/
def equation588CandidateLabeledMolecule
    (sequence :
      Equation587ExactRegularRepresentativeSequence parameters ell H)
    (hkernel : Equation588InheritedLabelKernelExact sequence) :
    LabeledMolecule where
  data := equation588CandidateMoleculeData sequence
  wellFormed := equation588CandidateMoleculeData_wellFormed sequence
  labels := equation588CandidateLineLabeling sequence hkernel

/-- Coherent freshening discharges the full inherited-label kernel before the
same conditional candidate constructor is instantiated. -/
def equation588FreshCandidateLabeledMolecule
    (data : Equation588ExactRegularPregluingData parameters ell H)
    (hkernel : Equation588RequiredLabelKernelExact
      data.toEquation587ExactRegularRepresentativeSequence) :
    LabeledMolecule :=
  equation588CandidateLabeledMolecule
    (equation588FreshPregluingData data hkernel).toEquation587ExactRegularRepresentativeSequence
    (equation588FreshPregluingData_inheritedLabelKernelExact data hkernel)

end

end Boltzmann.HardSphere
