module

public import Boltzmann.HardSphere.Equation588CandidateSourceTraversalLift

/-!
# Equation (5.88): candidate source-atom disjointness

This module uses the explicit candidate atom carrier equivalence to preserve
the complete dependent tagged source-atom Sigma identity.  It derives
fixed-piece injectivity, cross-piece inequality and list disjointness, and the
atom nodup and atom-disjointness hypotheses needed by traversal splicing.

These are atom-side domain facts only.  This module proves no edge
disjointness, global edge- or atom-fiber coverage, `LineEndWellFormed`,
`LinePathWellFormed`, layer data, molecule package, or equation (5.88).
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere
namespace Section15StructuralEngine

open Boltzmann.Molecule

noncomputable section

/-- Equality of two encoded candidate raw source atoms is exactly equality of
their dependent tagged source-atom Sigma values. -/
theorem equation588CandidateRawAtom_eq_iff_taggedAtom_eq
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    {sequence :
      Section15StructuralSequence parameters ell H}
    (firstPiece secondPiece : PositiveCumulantLayerIndex ell.1)
    (firstAtom : (sequence.pieces firstPiece).1.data.incidence.Atom)
    (secondAtom : (sequence.pieces secondPiece).1.data.incidence.Atom) :
    equation588CandidateRawAtom firstPiece firstAtom =
        equation588CandidateRawAtom secondPiece secondAtom ↔
      (⟨firstPiece, firstAtom⟩ : Equation588TaggedAtom sequence) =
        ⟨secondPiece, secondAtom⟩ := by
  constructor
  · intro equal
    exact (equation588TaggedAtomEquivIdentity sequence).injective equal
  · intro equal
    exact congrArg (equation588TaggedAtomEquivIdentity sequence) equal

/-- Encoding source atoms from one fixed piece is injective. -/
theorem equation588CandidateRawAtom_injective
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    {sequence :
      Section15StructuralSequence parameters ell H}
    (piece : PositiveCumulantLayerIndex ell.1) :
    Function.Injective (@equation588CandidateRawAtom parameters ell H sequence
      piece) := by
  intro first second equal
  have taggedEqual :
      (⟨piece, first⟩ : Equation588TaggedAtom sequence) = ⟨piece, second⟩ :=
    (equation588CandidateRawAtom_eq_iff_taggedAtom_eq piece piece first second).mp
      equal
  exact eq_of_heq (Sigma.mk.inj taggedEqual).2

/-- Equality of encoded atoms recovers equality of their source-piece
indices before any comparison of the dependent local atoms. -/
theorem equation588CandidateRawAtom_piece_eq_of_eq
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    {sequence :
      Section15StructuralSequence parameters ell H}
    {firstPiece secondPiece : PositiveCumulantLayerIndex ell.1}
    {firstAtom : (sequence.pieces firstPiece).1.data.incidence.Atom}
    {secondAtom : (sequence.pieces secondPiece).1.data.incidence.Atom}
    (equal : equation588CandidateRawAtom firstPiece firstAtom =
      equation588CandidateRawAtom secondPiece secondAtom) :
    firstPiece = secondPiece := by
  have taggedEqual :=
    (equation588CandidateRawAtom_eq_iff_taggedAtom_eq
      firstPiece secondPiece firstAtom secondAtom).mp equal
  exact congrArg Sigma.fst taggedEqual

/-- Atoms encoded from distinct source pieces are pointwise unequal. -/
theorem equation588CandidateRawAtom_ne_of_piece_ne
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    {sequence :
      Section15StructuralSequence parameters ell H}
    {firstPiece secondPiece : PositiveCumulantLayerIndex ell.1}
    (pieceNe : firstPiece ≠ secondPiece)
    (firstAtom : (sequence.pieces firstPiece).1.data.incidence.Atom)
    (secondAtom : (sequence.pieces secondPiece).1.data.incidence.Atom) :
    equation588CandidateRawAtom firstPiece firstAtom ≠
      equation588CandidateRawAtom secondPiece secondAtom := by
  intro equal
  exact pieceNe (equation588CandidateRawAtom_piece_eq_of_eq equal)

/-- The explicit source-atom encoding preserves and reflects list nodup
within one source piece. -/
theorem equation588CandidateRawAtom_map_nodup_iff
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    {sequence :
      Section15StructuralSequence parameters ell H}
    (piece : PositiveCumulantLayerIndex ell.1)
    (atoms : List (sequence.pieces piece).1.data.incidence.Atom) :
    (atoms.map (equation588CandidateRawAtom piece)).Nodup ↔ atoms.Nodup := by
  exact List.nodup_map_iff
    (equation588CandidateRawAtom_injective piece)

/-- Encoded atom lists from two distinct source pieces are disjoint. -/
theorem equation588CandidateRawAtom_maps_disjoint_of_piece_ne
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    {sequence :
      Section15StructuralSequence parameters ell H}
    {firstPiece secondPiece : PositiveCumulantLayerIndex ell.1}
    (pieceNe : firstPiece ≠ secondPiece)
    (firstAtoms :
      List (sequence.pieces firstPiece).1.data.incidence.Atom)
    (secondAtoms :
      List (sequence.pieces secondPiece).1.data.incidence.Atom) :
    List.Disjoint
      (firstAtoms.map (equation588CandidateRawAtom firstPiece))
      (secondAtoms.map (equation588CandidateRawAtom secondPiece)) := by
  rw [List.disjoint_left]
  intro rawAtom firstMem secondMem
  rcases List.mem_map.mp firstMem with ⟨firstAtom, _firstMem, firstEqual⟩
  rcases List.mem_map.mp secondMem with ⟨secondAtom, _secondMem, secondEqual⟩
  exact equation588CandidateRawAtom_ne_of_piece_ne pieceNe firstAtom secondAtom
    (firstEqual.trans secondEqual.symm)

/-- The exact atom list of one lifted source segment is nodup whenever the
literal source traversal atom list is nodup. -/
theorem Equation588CandidateRawTraversalSegment.rawWalk_atoms_nodup
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    {sequence :
      Section15StructuralSequence parameters ell H}
    {piece : PositiveCumulantLayerIndex ell.1}
    {incoming top : (sequence.pieces piece).1.data.incidence.Edge}
    {atom : (sequence.pieces piece).1.data.incidence.Atom}
    {walk : (sequence.pieces piece).1.data.incidence.LineTraversal
      incoming atom top}
    (segment : Equation588CandidateRawTraversalSegment piece walk)
    (sourceNodup : walk.atoms.Nodup) :
    segment.rawWalk.atoms.Nodup := by
  rw [segment.atoms_exact,
    equation588CandidateRawAtom_map_nodup_iff piece walk.atoms]
  exact sourceNodup

/-- Raw traversal atom lists of source segments from distinct pieces are
disjoint, using only their exact literal atom-list encodings. -/
theorem Equation588CandidateRawTraversalSegment.rawWalk_atoms_disjoint_of_piece_ne
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    {sequence :
      Section15StructuralSequence parameters ell H}
    {firstPiece secondPiece : PositiveCumulantLayerIndex ell.1}
    {firstIncoming firstTop :
      (sequence.pieces firstPiece).1.data.incidence.Edge}
    {firstAtom : (sequence.pieces firstPiece).1.data.incidence.Atom}
    {firstWalk :
      (sequence.pieces firstPiece).1.data.incidence.LineTraversal
        firstIncoming firstAtom firstTop}
    {secondIncoming secondTop :
      (sequence.pieces secondPiece).1.data.incidence.Edge}
    {secondAtom : (sequence.pieces secondPiece).1.data.incidence.Atom}
    {secondWalk :
      (sequence.pieces secondPiece).1.data.incidence.LineTraversal
        secondIncoming secondAtom secondTop}
    (firstSegment :
      Equation588CandidateRawTraversalSegment firstPiece firstWalk)
    (secondSegment :
      Equation588CandidateRawTraversalSegment secondPiece secondWalk)
    (pieceNe : firstPiece ≠ secondPiece) :
    List.Disjoint firstSegment.rawWalk.atoms secondSegment.rawWalk.atoms := by
  rw [firstSegment.atoms_exact, secondSegment.atoms_exact]
  exact equation588CandidateRawAtom_maps_disjoint_of_piece_ne pieceNe
    firstWalk.atoms secondWalk.atoms

end

end Section15StructuralEngine

/-! Compatibility API: original regular types and computational entry points
are retained; their proofs and implementation reuse the structural engine. -/

open Boltzmann.Molecule

theorem equation588CandidateRawAtom_eq_iff_taggedAtom_eq :
  ∀ {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
    {H : Finset.{0} ℕ} {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H}
    (firstPiece secondPiece : PositiveCumulantLayerIndex (Subtype.val.{1} ell))
    (firstAtom :
      RawIncidence.Atom
        (MoleculeData.incidence
          (LabeledMolecule.data
            (Subtype.val.{1}
              (@Equation587ExactRegularRepresentativeSequence.pieces parameters ell H
                sequence firstPiece)))))
    (secondAtom :
      RawIncidence.Atom
        (MoleculeData.incidence
          (LabeledMolecule.data
            (Subtype.val.{1}
              (@Equation587ExactRegularRepresentativeSequence.pieces parameters ell H
                sequence secondPiece))))),
    Eq.{1}
        (@equation588CandidateRawAtom parameters ell H
          sequence firstPiece firstAtom)
        (@equation588CandidateRawAtom parameters ell H
          sequence secondPiece
          secondAtom) ↔
      Eq.{1} ((Sigma.mk.{0, 0} firstPiece firstAtom) : @Equation588TaggedAtom parameters ell H sequence) (Sigma.mk.{0, 0} secondPiece secondAtom) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H} =>
    @Section15StructuralEngine.equation588CandidateRawAtom_eq_iff_taggedAtom_eq parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

theorem equation588CandidateRawAtom_injective :
  ∀ {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
    {H : Finset.{0} ℕ} {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H}
    (piece : PositiveCumulantLayerIndex (Subtype.val.{1} ell)),
    Function.Injective.{1, 1}
      (@equation588CandidateRawAtom parameters ell H
        sequence piece) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H} =>
    @Section15StructuralEngine.equation588CandidateRawAtom_injective parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

theorem equation588CandidateRawAtom_map_nodup_iff :
  ∀ {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
    {H : Finset.{0} ℕ} {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H}
    (piece : PositiveCumulantLayerIndex (Subtype.val.{1} ell))
    (atoms :
      List.{0}
        (RawIncidence.Atom
          (MoleculeData.incidence
            (LabeledMolecule.data
              (Subtype.val.{1}
                (@Equation587ExactRegularRepresentativeSequence.pieces parameters ell H
                  sequence piece)))))),
    List.Nodup.{0}
        (List.map.{0, 0}
          (@equation588CandidateRawAtom parameters ell H
            sequence piece)
          atoms) ↔
      List.Nodup.{0} atoms :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H} =>
    @Section15StructuralEngine.equation588CandidateRawAtom_map_nodup_iff parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

theorem equation588CandidateRawAtom_maps_disjoint_of_piece_ne :
  ∀ {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
    {H : Finset.{0} ℕ} {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H}
    {firstPiece secondPiece : PositiveCumulantLayerIndex (Subtype.val.{1} ell)},
    Ne.{1} firstPiece secondPiece →
      ∀
        (firstAtoms :
          List.{0}
            (RawIncidence.Atom
              (MoleculeData.incidence
                (LabeledMolecule.data
                  (Subtype.val.{1}
                    (@Equation587ExactRegularRepresentativeSequence.pieces parameters ell H
                      sequence
                      firstPiece))))))
        (secondAtoms :
          List.{0}
            (RawIncidence.Atom
              (MoleculeData.incidence
                (LabeledMolecule.data
                  (Subtype.val.{1}
                    (@Equation587ExactRegularRepresentativeSequence.pieces parameters ell H
                      sequence
                      secondPiece)))))),
        List.Disjoint.{0}
          (List.map.{0, 0}
            (@equation588CandidateRawAtom parameters ell H
              sequence firstPiece)
            firstAtoms)
          (List.map.{0, 0}
            (@equation588CandidateRawAtom parameters ell H
              sequence secondPiece)
            secondAtoms) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H} =>
    @Section15StructuralEngine.equation588CandidateRawAtom_maps_disjoint_of_piece_ne parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

theorem equation588CandidateRawAtom_ne_of_piece_ne :
  ∀ {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
    {H : Finset.{0} ℕ} {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H}
    {firstPiece secondPiece : PositiveCumulantLayerIndex (Subtype.val.{1} ell)},
    Ne.{1} firstPiece secondPiece →
      ∀
        (firstAtom :
          RawIncidence.Atom
            (MoleculeData.incidence
              (LabeledMolecule.data
                (Subtype.val.{1}
                  (@Equation587ExactRegularRepresentativeSequence.pieces parameters ell H
                    sequence
                    firstPiece)))))
        (secondAtom :
          RawIncidence.Atom
            (MoleculeData.incidence
              (LabeledMolecule.data
                (Subtype.val.{1}
                  (@Equation587ExactRegularRepresentativeSequence.pieces parameters ell H
                    sequence
                    secondPiece))))),
        Ne.{1}
          (@equation588CandidateRawAtom parameters ell H
            sequence firstPiece firstAtom)
          (@equation588CandidateRawAtom parameters ell H
            sequence secondPiece
            secondAtom) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H} =>
    @Section15StructuralEngine.equation588CandidateRawAtom_ne_of_piece_ne parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

theorem equation588CandidateRawAtom_piece_eq_of_eq :
  ∀ {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
    {H : Finset.{0} ℕ} {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H}
    {firstPiece secondPiece : PositiveCumulantLayerIndex (Subtype.val.{1} ell)}
    {firstAtom :
      RawIncidence.Atom
        (MoleculeData.incidence
          (LabeledMolecule.data
            (Subtype.val.{1}
              (@Equation587ExactRegularRepresentativeSequence.pieces parameters ell H
                sequence firstPiece))))}
    {secondAtom :
      RawIncidence.Atom
        (MoleculeData.incidence
          (LabeledMolecule.data
            (Subtype.val.{1}
              (@Equation587ExactRegularRepresentativeSequence.pieces parameters ell H
                sequence secondPiece))))},
    Eq.{1}
        (@equation588CandidateRawAtom parameters ell H
          sequence firstPiece firstAtom)
        (@equation588CandidateRawAtom parameters ell H
          sequence secondPiece
          secondAtom) →
      Eq.{1} firstPiece secondPiece :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H} =>
    @Section15StructuralEngine.equation588CandidateRawAtom_piece_eq_of_eq parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

theorem Equation588CandidateRawTraversalSegment.rawWalk_atoms_disjoint_of_piece_ne :
  ∀ {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
    {H : Finset.{0} ℕ} {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H}
    {firstPiece secondPiece : PositiveCumulantLayerIndex (Subtype.val.{1} ell)}
    {firstIncoming firstTop :
      RawIncidence.Edge
        (MoleculeData.incidence
          (LabeledMolecule.data
            (Subtype.val.{1}
              (@Equation587ExactRegularRepresentativeSequence.pieces parameters ell H
                sequence firstPiece))))}
    {firstAtom :
      RawIncidence.Atom
        (MoleculeData.incidence
          (LabeledMolecule.data
            (Subtype.val.{1}
              (@Equation587ExactRegularRepresentativeSequence.pieces parameters ell H
                sequence firstPiece))))}
    {firstWalk :
      RawIncidence.LineTraversal
        (MoleculeData.incidence
          (LabeledMolecule.data
            (Subtype.val.{1}
              (@Equation587ExactRegularRepresentativeSequence.pieces parameters ell H
                sequence firstPiece))))
        firstIncoming firstAtom firstTop}
    {secondIncoming secondTop :
      RawIncidence.Edge
        (MoleculeData.incidence
          (LabeledMolecule.data
            (Subtype.val.{1}
              (@Equation587ExactRegularRepresentativeSequence.pieces parameters ell H
                sequence secondPiece))))}
    {secondAtom :
      RawIncidence.Atom
        (MoleculeData.incidence
          (LabeledMolecule.data
            (Subtype.val.{1}
              (@Equation587ExactRegularRepresentativeSequence.pieces parameters ell H
                sequence secondPiece))))}
    {secondWalk :
      RawIncidence.LineTraversal
        (MoleculeData.incidence
          (LabeledMolecule.data
            (Subtype.val.{1}
              (@Equation587ExactRegularRepresentativeSequence.pieces parameters ell H
                sequence secondPiece))))
        secondIncoming secondAtom secondTop}
    (firstSegment :
      @Equation588CandidateRawTraversalSegment parameters ell H
        sequence firstPiece firstIncoming
        firstTop firstAtom firstWalk)
    (secondSegment :
      @Equation588CandidateRawTraversalSegment parameters ell H
        sequence secondPiece secondIncoming
        secondTop secondAtom secondWalk),
    Ne.{1} firstPiece secondPiece →
      List.Disjoint.{0}
        (RawIncidence.LineTraversal.atoms
          (@Equation588CandidateRawTraversalSegment.rawWalk parameters ell H
            sequence firstPiece
            firstIncoming firstTop firstAtom firstWalk firstSegment))
        (RawIncidence.LineTraversal.atoms
          (@Equation588CandidateRawTraversalSegment.rawWalk parameters ell H
            sequence secondPiece
            secondIncoming secondTop secondAtom secondWalk secondSegment)) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H} =>
    @Section15StructuralEngine.Equation588CandidateRawTraversalSegment.rawWalk_atoms_disjoint_of_piece_ne parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

theorem Equation588CandidateRawTraversalSegment.rawWalk_atoms_nodup :
  ∀ {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
    {H : Finset.{0} ℕ} {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H}
    {piece : PositiveCumulantLayerIndex (Subtype.val.{1} ell)}
    {incoming top :
      RawIncidence.Edge
        (MoleculeData.incidence
          (LabeledMolecule.data
            (Subtype.val.{1}
              (@Equation587ExactRegularRepresentativeSequence.pieces parameters ell H
                sequence piece))))}
    {atom :
      RawIncidence.Atom
        (MoleculeData.incidence
          (LabeledMolecule.data
            (Subtype.val.{1}
              (@Equation587ExactRegularRepresentativeSequence.pieces parameters ell H
                sequence piece))))}
    {walk :
      RawIncidence.LineTraversal
        (MoleculeData.incidence
          (LabeledMolecule.data
            (Subtype.val.{1}
              (@Equation587ExactRegularRepresentativeSequence.pieces parameters ell H
                sequence piece))))
        incoming atom top}
    (segment :
      @Equation588CandidateRawTraversalSegment parameters ell H
        sequence piece incoming top atom
        walk),
    List.Nodup.{0} (RawIncidence.LineTraversal.atoms walk) →
      List.Nodup.{0}
        (RawIncidence.LineTraversal.atoms
          (@Equation588CandidateRawTraversalSegment.rawWalk parameters ell H
            sequence piece incoming top
            atom walk segment)) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H} =>
    @Section15StructuralEngine.Equation588CandidateRawTraversalSegment.rawWalk_atoms_nodup parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

end Boltzmann.HardSphere
