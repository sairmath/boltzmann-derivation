import Boltzmann.HardSphere.Equation588CandidateLifespanCoverage

/-!
# Source-piece atoms as exact candidate-layer atoms

For one selected source piece, this module restricts the
registered tagged-atom equivalence to the candidate atoms in that piece's
exact physical layer.  The proof is pointwise and dependent-carrier exact;
it uses no cardinality equality.
-/

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule

noncomputable section

variable {parameters : Proposition325Parameters}
variable {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
variable
  (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)

/-- For a fixed source piece, its atom carrier is explicitly equivalent to
the candidate raw atoms in that piece's exact physical layer. -/
def equation588PieceAtomEquivCandidateAtomsAt
    (piece : PositiveCumulantLayerIndex ell.1) :
    (sequence.pieces piece).1.data.incidence.Atom ≃
      {rawAtom : (equation588CandidateRawIncidence sequence).Atom //
        rawAtom ∈ (equation588CandidateLayerData sequence).atomsAt
          ⟨piece.1, piece.2⟩} :=
  Equiv.ofBijective
    (fun atom =>
      ⟨equation588TaggedAtomEquivIdentity sequence ⟨piece, atom⟩, by
        rw [LayerData.mem_atomsAt]
        exact equation588CandidateAtomLayer_tagged sequence ⟨piece, atom⟩⟩)
    ⟨by
      intro first second equal
      have taggedEqual :
          (⟨piece, first⟩ : Equation588TaggedAtom sequence) =
            ⟨piece, second⟩ :=
        (equation588TaggedAtomEquivIdentity sequence).injective
          (congrArg Subtype.val equal)
      simpa using taggedEqual,
    by
      intro rawAtLayer
      let tagged :=
        (equation588TaggedAtomEquivIdentity sequence).symm rawAtLayer.1
      have rawName : equation588TaggedAtomEquivIdentity sequence tagged =
          rawAtLayer.1 :=
        (equation588TaggedAtomEquivIdentity sequence).apply_symm_apply
          rawAtLayer.1
      have layerName :
          (equation588CandidateLayerData sequence).atomLayer
              (equation588TaggedAtomEquivIdentity sequence tagged) =
            ⟨piece.1, piece.2⟩ := by
        rw [rawName]
        exact (LayerData.mem_atomsAt _ _ _).mp rawAtLayer.2
      rcases tagged with ⟨taggedPiece, taggedAtom⟩
      have taggedPieceValue : taggedPiece.1 = piece.1 := by
        rw [equation588CandidateAtomLayer_tagged] at layerName
        exact congrArg Subtype.val layerName
      have taggedPieceEq : taggedPiece = piece :=
        Subtype.ext taggedPieceValue
      subst taggedPiece
      refine ⟨taggedAtom, ?_⟩
      apply Subtype.ext
      exact rawName⟩

/-- Value naming law for the fixed-piece atom equivalence. -/
@[simp] theorem equation588PieceAtomEquivCandidateAtomsAt_value
    (piece : PositiveCumulantLayerIndex ell.1)
    (atom : (sequence.pieces piece).1.data.incidence.Atom) :
    (equation588PieceAtomEquivCandidateAtomsAt sequence piece atom).1 =
      equation588TaggedAtomEquivIdentity sequence ⟨piece, atom⟩ :=
  rfl

/-- Decoding the image recovers the exact dependent tagged source atom. -/
@[simp] theorem equation588PieceAtomEquivCandidateAtomsAt_tag
    (piece : PositiveCumulantLayerIndex ell.1)
    (atom : (sequence.pieces piece).1.data.incidence.Atom) :
    (equation588TaggedAtomEquivIdentity sequence).symm
        (equation588PieceAtomEquivCandidateAtomsAt sequence piece atom).1 =
      ⟨piece, atom⟩ := by
  rw [equation588PieceAtomEquivCandidateAtomsAt_value]
  exact (equation588TaggedAtomEquivIdentity sequence).symm_apply_apply
    ⟨piece, atom⟩

/-- The image atom lies at the fixed piece's exact physical layer. -/
@[simp] theorem equation588PieceAtomEquivCandidateAtomsAt_layer
    (piece : PositiveCumulantLayerIndex ell.1)
    (atom : (sequence.pieces piece).1.data.incidence.Atom) :
    (equation588CandidateLayerData sequence).atomLayer
        (equation588PieceAtomEquivCandidateAtomsAt sequence piece atom).1 =
      ⟨piece.1, piece.2⟩ := by
  exact (LayerData.mem_atomsAt _ _ _).mp
    (equation588PieceAtomEquivCandidateAtomsAt sequence piece atom).2

end

end Boltzmann.HardSphere
