module

public import Boltzmann.HardSphere.Section15ExceptionalSequence
public import Boltzmann.HardSphere.Equation588TaggedLinePushout

/-!
# Structural tagged lines and compatibility with the original pushout

Source: the adjacent-interface merge preceding (5.88). Only genuine
adjacent interfaces generate identifications. For regular input the new
carrier is explicitly equivalent to the old pushout on the identical
source lines and labels; equality of unrelated labels is not a gluing rule.
This isolates a compatibility check, not a final representative theorem.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere
noncomputable section
open Classical Boltzmann.Molecule

namespace Section15StructuralSequence

variable {parameters : Proposition325Parameters}
  {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
  (sequence : Section15StructuralSequence parameters ell H)

abbrev TaggedLine := Σ k : PositiveCumulantLayerIndex ell.1, (sequence.pieces k).1.data.incidence.Line

/-- Only actual ADJACENT interfaces generate line identifications. Equal
unrelated labels do not silently identify disconnected source occurrences. -/
def LineInterfaceStep (first second : sequence.TaggedLine) : Prop :=
  ∃ (current next : PositiveCumulantLayerIndex ell.1) (hnext : current.1 + 1 = next.1)
    (line : RootLine (sequence.pieces current).1.data.layers),
      first = ⟨current, line.1⟩ ∧
        second = ⟨next, (sequence.interfaceLineEquiv current next hnext line).1⟩

def lineSetoid : Setoid sequence.TaggedLine := Relation.EqvGen.setoid sequence.LineInterfaceStep

abbrev PushoutLine := Quotient sequence.lineSetoid

instance pushoutLineFintype : Fintype sequence.PushoutLine := Fintype.ofFinite _

def pushoutLineMk (line : sequence.TaggedLine) : sequence.PushoutLine := Quotient.mk _ line

theorem pushoutLineMk_eq_iff (first second : sequence.TaggedLine) :
    sequence.pushoutLineMk first = sequence.pushoutLineMk second ↔
      Relation.EqvGen sequence.LineInterfaceStep first second := Quotient.eq

def taggedLineLabel (line : sequence.TaggedLine) : ℕ := (sequence.pieces line.1).1.labels line.2

theorem lineInterfaceStep_label_eq {first second : sequence.TaggedLine}
    (step : sequence.LineInterfaceStep first second) :
    sequence.taggedLineLabel first = sequence.taggedLineLabel second := by
  rcases step with ⟨current, next, hnext, line, rfl, rfl⟩
  exact (sequence.interfaceLineEquiv_label current next hnext line).symm

theorem lineEqv_label_eq {first second : sequence.TaggedLine}
    (same : Relation.EqvGen sequence.LineInterfaceStep first second) :
    sequence.taggedLineLabel first = sequence.taggedLineLabel second := by
  induction same with
  | rel _ _ step => exact sequence.lineInterfaceStep_label_eq step
  | refl _ => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ first second => exact first.trans second

def pushoutLineLabel : sequence.PushoutLine → ℕ :=
  Quotient.lift sequence.taggedLineLabel (fun _ _ same => sequence.lineEqv_label_eq same)

/-- The old line carrier and relation are recovered on the literal same
regular pieces; there is no new label-based gluing convention. -/
def ofRegularPushoutEquiv {parameters : Proposition325Parameters}
    {terminal : PositiveCumulantLayerIndex parameters.L} {roots : Finset ℕ}
    (regular : Equation587ExactRegularRepresentativeSequence parameters terminal roots) :
    (ofRegular regular).PushoutLine ≃ Equation588PushoutLine regular :=
  Quotient.congr (Equiv.refl _) (fun _ _ => Iff.rfl)

theorem ofRegularPushoutEquiv_mk {parameters : Proposition325Parameters}
    {terminal : PositiveCumulantLayerIndex parameters.L} {roots : Finset ℕ}
    (regular : Equation587ExactRegularRepresentativeSequence parameters terminal roots)
    (line : (ofRegular regular).TaggedLine) :
    ofRegularPushoutEquiv regular ((ofRegular regular).pushoutLineMk line) =
      equation588PushoutLineMk regular line := rfl

theorem ofRegularPushoutEquiv_label {parameters : Proposition325Parameters}
    {terminal : PositiveCumulantLayerIndex parameters.L} {roots : Finset ℕ}
    (regular : Equation587ExactRegularRepresentativeSequence parameters terminal roots)
    (line : (ofRegular regular).PushoutLine) :
    equation588PushoutLineLabel regular (ofRegularPushoutEquiv regular line) =
      (ofRegular regular).pushoutLineLabel line := by
  refine Quotient.inductionOn line ?_
  intro tagged
  rfl

end Section15StructuralSequence

end
end Boltzmann.HardSphere
