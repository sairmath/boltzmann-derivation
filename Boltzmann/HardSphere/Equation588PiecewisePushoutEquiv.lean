module

public import Boltzmann.HardSphere.Equation588TaggedLinePushout
public import Boltzmann.Molecule.Isomorphism

/-!
# Complete pushout-line naturality under compatible piece isomorphisms

Source: the exact molecule carriers and root state in Definitions 3.1
and 3.3, printed pages 25--26; adjacent same-line merging between (5.87)
and (5.88), with Figure 11, printed pages 57--58, of the locked v3 paper.

The sole extra compatibility premise is the displayed FORWARD square
for the actual adjacent interface. Actual piecewise MoleculeDataIso maps
give a dependent tagged-line equivalence with every piece index retained.
The inverse root-line equivalence derives the reverse generator transport.
Both directions of the complete generated equivalence relation descend
through Quotient.congr to the entire quotient-line carrier. Forward and
inverse constructor laws retain the actual source and target projections.

No additional label law, label kernel, forest, root-family equality, or
target glued-molecule isomorphism is assumed. No identification by equal
labels or counts is used. This is complete LINE-carrier naturality under
the stated compatibility, not a full glued-molecule isomorphism, coarse
source-class descent, reverse layer coverage, enumeration, or (5.88).
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule

noncomputable section

variable {parameters : Proposition325Parameters}
variable {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}

/-- Compatibility is only the forward square for the actual adjacent
matching. The target matching and all its carriers remain unchanged. -/
def Equation588PiecewiseInterfaceCompatible
    (source target : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (pieceIso : ∀ k : PositiveCumulantLayerIndex ell.1,
      MoleculeDataIso (source.pieces k).1.data (target.pieces k).1.data) : Prop :=
  ∀ (current next : PositiveCumulantLayerIndex ell.1)
    (hnext : current.1 + 1 = next.1)
    (line : RootLine (source.pieces current).1.data.layers),
    (pieceIso next).incidenceIso.lineEquiv
        ((source.interfaceLineEquiv current next hnext line).1) =
      (target.interfaceLineEquiv current next hnext
        ((pieceIso current).rootLineEquiv line)).1

/-- The actual piecewise line equivalences act on the dependent tagged
carrier while retaining each exact absolute piece index. -/
def equation588TaggedLineEquivOfPieceIso
    (source target : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (pieceIso : ∀ k : PositiveCumulantLayerIndex ell.1,
      MoleculeDataIso (source.pieces k).1.data (target.pieces k).1.data) :
    Equation588TaggedLine source ≃ Equation588TaggedLine target :=
  Equiv.sigmaCongrRight fun k => (pieceIso k).incidenceIso.lineEquiv

@[simp] theorem equation588TaggedLineEquivOfPieceIso_piece
    (source target : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (pieceIso : ∀ k : PositiveCumulantLayerIndex ell.1,
      MoleculeDataIso (source.pieces k).1.data (target.pieces k).1.data)
    (line : Equation588TaggedLine source) :
    (equation588TaggedLineEquivOfPieceIso source target pieceIso line).1 =
      line.1 := rfl

@[simp] theorem equation588TaggedLineEquivOfPieceIso_symm_piece
    (source target : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (pieceIso : ∀ k : PositiveCumulantLayerIndex ell.1,
      MoleculeDataIso (source.pieces k).1.data (target.pieces k).1.data)
    (line : Equation588TaggedLine target) :
    ((equation588TaggedLineEquivOfPieceIso source target pieceIso).symm line).1 =
      line.1 := rfl

@[simp] theorem equation588TaggedLineEquivOfPieceIso_mk
    (source target : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (pieceIso : ∀ k : PositiveCumulantLayerIndex ell.1,
      MoleculeDataIso (source.pieces k).1.data (target.pieces k).1.data)
    (k : PositiveCumulantLayerIndex ell.1)
    (line : (source.pieces k).1.data.incidence.Line) :
    equation588TaggedLineEquivOfPieceIso source target pieceIso ⟨k, line⟩ =
      ⟨k, (pieceIso k).incidenceIso.lineEquiv line⟩ := rfl

@[simp] theorem equation588TaggedLineEquivOfPieceIso_symm_mk
    (source target : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (pieceIso : ∀ k : PositiveCumulantLayerIndex ell.1,
      MoleculeDataIso (source.pieces k).1.data (target.pieces k).1.data)
    (k : PositiveCumulantLayerIndex ell.1)
    (line : (target.pieces k).1.data.incidence.Line) :
    (equation588TaggedLineEquivOfPieceIso source target pieceIso).symm
        ⟨k, line⟩ =
      ⟨k, (pieceIso k).incidenceIso.lineEquiv.symm line⟩ := rfl

/-- One forward matching square gives both directions of the exact
interface-generator relation. The reverse direction lifts the target root
through the actual root-line equivalence, not a raw identity assumption. -/
theorem equation588TaggedLineInterfaceStep_iff_of_pieceIso
    (source target : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (pieceIso : ∀ k : PositiveCumulantLayerIndex ell.1,
      MoleculeDataIso (source.pieces k).1.data (target.pieces k).1.data)
    (compatible : Equation588PiecewiseInterfaceCompatible source target pieceIso)
    (first second : Equation588TaggedLine source) :
    Equation588TaggedLineInterfaceStep source first second ↔
      Equation588TaggedLineInterfaceStep target
        (equation588TaggedLineEquivOfPieceIso source target pieceIso first)
        (equation588TaggedLineEquivOfPieceIso source target pieceIso second) := by
  constructor
  · rintro ⟨current, next, hnext, line, hfirst, hsecond⟩
    refine ⟨current, next, hnext, (pieceIso current).rootLineEquiv line, ?_, ?_⟩
    · rw [hfirst]
      rfl
    · rw [hsecond, equation588TaggedLineEquivOfPieceIso_mk]
      exact Sigma.ext rfl (heq_of_eq (compatible current next hnext line))
  · rintro ⟨current, next, hnext, line, hfirst, hsecond⟩
    let sourceRoot : RootLine (source.pieces current).1.data.layers :=
      (pieceIso current).rootLineEquiv.symm line
    have rootMap : (pieceIso current).rootLineEquiv sourceRoot = line :=
      (pieceIso current).rootLineEquiv.apply_symm_apply line
    refine ⟨current, next, hnext, sourceRoot, ?_, ?_⟩
    · apply (equation588TaggedLineEquivOfPieceIso source target pieceIso).injective
      rw [hfirst, equation588TaggedLineEquivOfPieceIso_mk]
      exact Sigma.ext rfl (heq_of_eq (congrArg Subtype.val rootMap).symm)
    · apply (equation588TaggedLineEquivOfPieceIso source target pieceIso).injective
      rw [hsecond, equation588TaggedLineEquivOfPieceIso_mk]
      have matchedMap := compatible current next hnext sourceRoot
      rw [rootMap] at matchedMap
      exact Sigma.ext rfl (heq_of_eq matchedMap.symm)

/-- The actual tagged equivalence transports the complete least
equivalence closure, including every reverse and transitive path. -/
theorem equation588TaggedLineEqvGen_iff_of_pieceIso
    (source target : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (pieceIso : ∀ k : PositiveCumulantLayerIndex ell.1,
      MoleculeDataIso (source.pieces k).1.data (target.pieces k).1.data)
    (compatible : Equation588PiecewiseInterfaceCompatible source target pieceIso)
    (first second : Equation588TaggedLine source) :
    Relation.EqvGen (Equation588TaggedLineInterfaceStep source) first second ↔
      Relation.EqvGen (Equation588TaggedLineInterfaceStep target)
        (equation588TaggedLineEquivOfPieceIso source target pieceIso first)
        (equation588TaggedLineEquivOfPieceIso source target pieceIso second) := by
  constructor
  · intro hsame
    induction hsame with
    | rel first second hstep =>
        exact Relation.EqvGen.rel _ _
          ((equation588TaggedLineInterfaceStep_iff_of_pieceIso
            source target pieceIso compatible first second).mp hstep)
    | refl line => exact Relation.EqvGen.refl _
    | symm first second _ ih => exact Relation.EqvGen.symm _ _ ih
    | trans first second third _ _ ihFirst ihSecond =>
        exact Relation.EqvGen.trans _ _ _ ihFirst ihSecond
  · intro hsame
    have lift : ∀ {targetFirst targetSecond : Equation588TaggedLine target},
        Relation.EqvGen (Equation588TaggedLineInterfaceStep target)
          targetFirst targetSecond →
        Relation.EqvGen (Equation588TaggedLineInterfaceStep source)
          ((equation588TaggedLineEquivOfPieceIso source target pieceIso).symm
            targetFirst)
          ((equation588TaggedLineEquivOfPieceIso source target pieceIso).symm
            targetSecond) := by
      intro targetFirst targetSecond htarget
      induction htarget with
      | rel targetFirst targetSecond hstep =>
          apply Relation.EqvGen.rel _ _
          apply (equation588TaggedLineInterfaceStep_iff_of_pieceIso
            source target pieceIso compatible
            ((equation588TaggedLineEquivOfPieceIso source target pieceIso).symm
              targetFirst)
            ((equation588TaggedLineEquivOfPieceIso source target pieceIso).symm
              targetSecond)).mpr
          simpa only [Equiv.apply_symm_apply] using hstep
      | refl line => exact Relation.EqvGen.refl _
      | symm first second _ ih => exact Relation.EqvGen.symm _ _ ih
      | trans first second third _ _ ihFirst ihSecond =>
          exact Relation.EqvGen.trans _ _ _ ihFirst ihSecond
    have hsame' := lift hsame
    simpa only [Equiv.symm_apply_apply] using hsame'

/-- The explicit tagged equivalence and complete generated-relation iff
induce an equivalence of the full quotient line carriers. -/
def equation588PushoutLineEquivOfPieceIso
    (source target : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (pieceIso : ∀ k : PositiveCumulantLayerIndex ell.1,
      MoleculeDataIso (source.pieces k).1.data (target.pieces k).1.data)
    (compatible : Equation588PiecewiseInterfaceCompatible source target pieceIso) :
    Equation588PushoutLine source ≃ Equation588PushoutLine target :=
  Quotient.congr (equation588TaggedLineEquivOfPieceIso source target pieceIso)
    (equation588TaggedLineEqvGen_iff_of_pieceIso source target pieceIso compatible)

@[simp] theorem equation588PushoutLineEquivOfPieceIso_mk
    (source target : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (pieceIso : ∀ k : PositiveCumulantLayerIndex ell.1,
      MoleculeDataIso (source.pieces k).1.data (target.pieces k).1.data)
    (compatible : Equation588PiecewiseInterfaceCompatible source target pieceIso)
    (line : Equation588TaggedLine source) :
    equation588PushoutLineEquivOfPieceIso source target pieceIso compatible
        (equation588PushoutLineMk source line) =
      equation588PushoutLineMk target
        (equation588TaggedLineEquivOfPieceIso source target pieceIso line) := rfl

@[simp] theorem equation588PushoutLineEquivOfPieceIso_symm_mk
    (source target : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (pieceIso : ∀ k : PositiveCumulantLayerIndex ell.1,
      MoleculeDataIso (source.pieces k).1.data (target.pieces k).1.data)
    (compatible : Equation588PiecewiseInterfaceCompatible source target pieceIso)
    (line : Equation588TaggedLine target) :
    (equation588PushoutLineEquivOfPieceIso source target pieceIso compatible).symm
        (equation588PushoutLineMk target line) =
      equation588PushoutLineMk source
        ((equation588TaggedLineEquivOfPieceIso source target pieceIso).symm line) := rfl

end

end Boltzmann.HardSphere
