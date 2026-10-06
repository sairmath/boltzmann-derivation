module

public import Boltzmann.HardSphere.Equation588CandidateSourceTraversalLift
public import Boltzmann.HardSphere.Equation588GlobalPortTargetCollision

/-!
# Equation (5.88): exact distinct-source-piece edge collisions

This module removes the surviving-source branch from the exact global
port-target collision classifier when the two source pieces differ.  Equality
of candidate raw port targets is thereby classified by one exact dependent
compression bond and two explicit boundary roles.  The roles are intentionally
unrestricted: equality of their target edge does not imply that the roles are
equal or opposite.

The classification is transported pointwise through the exact local-edge
representation relation and through the `Forall₂` certificate of two lifted
source traversal segments.  Every local membership, representing port, target
equality, dependent bond, and boundary-port equality remains explicit.

This module does not prove residual edge-list disjointness; that additionally
requires boundary-role-to-endpoint-position lemmas.  It also does not prove raw
list nodup or coverage, `LinePathWellFormed`, layer or molecule data, or
equation (5.88).
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere
namespace Section15StructuralEngine

open Boltzmann.Molecule

noncomputable section

/-- For distinct source pieces, equality of two implemented port targets is
equivalent to both tagged ports being explicit boundary roles of one exact
dependent compression bond.  The surviving-source branch is excluded by
literal equality of the dependent piece tags. -/
theorem equation588CandidateRawPortTargetEdge_eq_iff_sameCompressionBond_of_piece_ne
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    {sequence :
      Section15StructuralSequence parameters ell H}
    {firstPiece secondPiece : PositiveCumulantLayerIndex ell.1}
    (pieceNe : firstPiece ≠ secondPiece)
    (firstPort : (sequence.pieces firstPiece).1.data.incidence.Port)
    (secondPort : (sequence.pieces secondPiece).1.data.incidence.Port) :
    equation588CandidateRawPortTargetEdge firstPiece firstPort =
        equation588CandidateRawPortTargetEdge secondPiece secondPort ↔
      ∃ (bond : Equation588GlobalCompressionBond sequence)
          (firstRole secondRole : Equation588MatchedEndRoleTag),
        (⟨firstPiece, firstPort⟩ : Equation588TaggedPort sequence) =
            equation588GlobalCompressionBoundaryPort (bond, firstRole) ∧
          (⟨secondPiece, secondPort⟩ : Equation588TaggedPort sequence) =
            equation588GlobalCompressionBoundaryPort
              (bond, secondRole) := by
  let firstTagged : Equation588TaggedPort sequence :=
    ⟨firstPiece, firstPort⟩
  let secondTagged : Equation588TaggedPort sequence :=
    ⟨secondPiece, secondPort⟩
  constructor
  · intro targetEqual
    have encodedEqual := targetEqual
    change equation588GlobalEdgeSlotEquivIdentity sequence
          (equation588GlobalPortEdge firstTagged) =
        equation588GlobalEdgeSlotEquivIdentity sequence
          (equation588GlobalPortEdge secondTagged) at encodedEqual
    rcases
        (equation588CandidateRawPortTargetEdge_eq_iff_targetCollision
          firstTagged secondTagged).mp encodedEqual with
      source | compression
    · exfalso
      apply pieceNe
      exact congrArg Sigma.fst source.2.2
    · simpa [firstTagged, secondTagged] using compression
  · rintro ⟨bond, firstRole, secondRole, firstEqual, secondEqual⟩
    have collision :
        Equation588GlobalPortTargetCollision firstTagged secondTagged :=
      Or.inr ⟨bond, firstRole, secondRole, by
        simpa [firstTagged] using firstEqual, by
        simpa [secondTagged] using secondEqual⟩
    have encodedEqual :=
      (equation588CandidateRawPortTargetEdge_eq_iff_targetCollision
        firstTagged secondTagged).mpr collision
    change equation588GlobalEdgeSlotEquivIdentity sequence
          (equation588GlobalPortEdge firstTagged) =
        equation588GlobalEdgeSlotEquivIdentity sequence
          (equation588GlobalPortEdge secondTagged)
    exact encodedEqual

/-- For raw edges already represented by local edges in two distinct source
pieces, raw equality is equivalent to choosing exact representing ports that
are boundary roles of one common dependent compression bond. -/
theorem equation588CandidateRawEdgeRepresentsLocal_eq_iff_sameCompressionBond_of_piece_ne
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    {sequence :
      Section15StructuralSequence parameters ell H}
    {firstPiece secondPiece : PositiveCumulantLayerIndex ell.1}
    (pieceNe : firstPiece ≠ secondPiece)
    (firstLocalEdge :
      (sequence.pieces firstPiece).1.data.incidence.Edge)
    (secondLocalEdge :
      (sequence.pieces secondPiece).1.data.incidence.Edge)
    (firstRawEdge secondRawEdge :
      (equation588CandidateRawIncidence sequence).Edge)
    (firstRepresents : Equation588CandidateRawEdgeRepresentsLocal
      firstPiece firstLocalEdge firstRawEdge)
    (secondRepresents : Equation588CandidateRawEdgeRepresentsLocal
      secondPiece secondLocalEdge secondRawEdge) :
    firstRawEdge = secondRawEdge ↔
      ∃ (firstPort :
            (sequence.pieces firstPiece).1.data.incidence.Port)
          (secondPort :
            (sequence.pieces secondPiece).1.data.incidence.Port)
          (bond : Equation588GlobalCompressionBond sequence)
          (firstRole secondRole : Equation588MatchedEndRoleTag),
        (sequence.pieces firstPiece).1.data.incidence.portEdge firstPort =
            firstLocalEdge ∧
          firstRawEdge =
            equation588CandidateRawPortTargetEdge firstPiece firstPort ∧
          (sequence.pieces secondPiece).1.data.incidence.portEdge secondPort =
            secondLocalEdge ∧
          secondRawEdge =
            equation588CandidateRawPortTargetEdge secondPiece secondPort ∧
          (⟨firstPiece, firstPort⟩ : Equation588TaggedPort sequence) =
            equation588GlobalCompressionBoundaryPort (bond, firstRole) ∧
          (⟨secondPiece, secondPort⟩ : Equation588TaggedPort sequence) =
            equation588GlobalCompressionBoundaryPort
              (bond, secondRole) := by
  constructor
  · intro rawEqual
    rcases firstRepresents with
      ⟨firstPort, firstPortEdge, firstRawTarget⟩
    rcases secondRepresents with
      ⟨secondPort, secondPortEdge, secondRawTarget⟩
    have targetEqual :
        equation588CandidateRawPortTargetEdge firstPiece firstPort =
          equation588CandidateRawPortTargetEdge secondPiece secondPort :=
      firstRawTarget.symm.trans (rawEqual.trans secondRawTarget)
    rcases
        (equation588CandidateRawPortTargetEdge_eq_iff_sameCompressionBond_of_piece_ne
          pieceNe firstPort secondPort).mp targetEqual with
      ⟨bond, firstRole, secondRole, firstBoundary, secondBoundary⟩
    exact ⟨firstPort, secondPort, bond, firstRole, secondRole,
      firstPortEdge, firstRawTarget, secondPortEdge, secondRawTarget,
      firstBoundary, secondBoundary⟩
  · rintro ⟨firstPort, secondPort, bond, firstRole, secondRole,
      _firstPortEdge, firstRawTarget, _secondPortEdge, secondRawTarget,
      firstBoundary, secondBoundary⟩
    have targetEqual :=
      (equation588CandidateRawPortTargetEdge_eq_iff_sameCompressionBond_of_piece_ne
        pieceNe firstPort secondPort).mpr
          ⟨bond, firstRole, secondRole, firstBoundary, secondBoundary⟩
    exact firstRawTarget.trans (targetEqual.trans secondRawTarget.symm)

/-- A right-list member of a pointwise `Forall₂` relation has an exact
related member on the left. -/
theorem equation588ListForall₂_right_mem_exists_left
    {α β : Type*} {relation : α → β → Prop}
    {left : List α} {right : List β}
    (related : List.Forall₂ relation left right)
    {rightValue : β} (rightMem : rightValue ∈ right) :
    ∃ leftValue : α, leftValue ∈ left ∧ relation leftValue rightValue := by
  induction related with
  | nil => simp at rightMem
  | @cons leftHead rightHead leftTail rightTail headRelated tailRelated ih =>
      simp only [List.mem_cons] at rightMem
      rcases rightMem with rightEqual | rightMem
      · subst rightEqual
        exact ⟨leftHead, by simp, headRelated⟩
      · rcases ih rightMem with ⟨leftValue, leftMem, valueRelated⟩
        exact ⟨leftValue, by simp [leftMem], valueRelated⟩

/-- Every equality between members of two lifted raw traversal edge lists
from distinct source pieces is exactly a collision at one dependent
compression bond.  Both local representatives, list memberships, ports, and
boundary roles remain explicit. -/
theorem equation588CandidateRawTraversalSegment_edge_mem_eq_iff_sameCompressionBond_of_piece_ne
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    {sequence :
      Section15StructuralSequence parameters ell H}
    {firstPiece secondPiece : PositiveCumulantLayerIndex ell.1}
    (pieceNe : firstPiece ≠ secondPiece)
    {firstIncoming firstTop :
      (sequence.pieces firstPiece).1.data.incidence.Edge}
    {firstAtom : (sequence.pieces firstPiece).1.data.incidence.Atom}
    {firstWalk :
      (sequence.pieces firstPiece).1.data.incidence.LineTraversal
        firstIncoming firstAtom firstTop}
    (firstSegment :
      Equation588CandidateRawTraversalSegment firstPiece firstWalk)
    {secondIncoming secondTop :
      (sequence.pieces secondPiece).1.data.incidence.Edge}
    {secondAtom : (sequence.pieces secondPiece).1.data.incidence.Atom}
    {secondWalk :
      (sequence.pieces secondPiece).1.data.incidence.LineTraversal
        secondIncoming secondAtom secondTop}
    (secondSegment :
      Equation588CandidateRawTraversalSegment secondPiece secondWalk)
    (firstRawEdge secondRawEdge :
      (equation588CandidateRawIncidence sequence).Edge)
    (firstMem : firstRawEdge ∈ firstSegment.rawWalk.edges)
    (secondMem : secondRawEdge ∈ secondSegment.rawWalk.edges) :
    firstRawEdge = secondRawEdge ↔
      ∃ (firstLocalEdge :
            (sequence.pieces firstPiece).1.data.incidence.Edge)
          (secondLocalEdge :
            (sequence.pieces secondPiece).1.data.incidence.Edge)
          (firstPort :
            (sequence.pieces firstPiece).1.data.incidence.Port)
          (secondPort :
            (sequence.pieces secondPiece).1.data.incidence.Port)
          (bond : Equation588GlobalCompressionBond sequence)
          (firstRole secondRole : Equation588MatchedEndRoleTag),
        firstLocalEdge ∈ firstWalk.edges ∧
          secondLocalEdge ∈ secondWalk.edges ∧
          (sequence.pieces firstPiece).1.data.incidence.portEdge firstPort =
            firstLocalEdge ∧
          firstRawEdge =
            equation588CandidateRawPortTargetEdge firstPiece firstPort ∧
          (sequence.pieces secondPiece).1.data.incidence.portEdge secondPort =
            secondLocalEdge ∧
          secondRawEdge =
            equation588CandidateRawPortTargetEdge secondPiece secondPort ∧
          (⟨firstPiece, firstPort⟩ : Equation588TaggedPort sequence) =
            equation588GlobalCompressionBoundaryPort (bond, firstRole) ∧
          (⟨secondPiece, secondPort⟩ : Equation588TaggedPort sequence) =
            equation588GlobalCompressionBoundaryPort
              (bond, secondRole) := by
  constructor
  · intro rawEqual
    rcases equation588ListForall₂_right_mem_exists_left
        firstSegment.edges_exact firstMem with
      ⟨firstLocalEdge, firstLocalMem, firstRepresents⟩
    rcases equation588ListForall₂_right_mem_exists_left
        secondSegment.edges_exact secondMem with
      ⟨secondLocalEdge, secondLocalMem, secondRepresents⟩
    rcases firstRepresents with
      ⟨firstPort, firstPortEdge, firstRawTarget⟩
    rcases secondRepresents with
      ⟨secondPort, secondPortEdge, secondRawTarget⟩
    have targetEqual :
        equation588CandidateRawPortTargetEdge firstPiece firstPort =
          equation588CandidateRawPortTargetEdge secondPiece secondPort :=
      firstRawTarget.symm.trans (rawEqual.trans secondRawTarget)
    rcases
        (equation588CandidateRawPortTargetEdge_eq_iff_sameCompressionBond_of_piece_ne
          pieceNe firstPort secondPort).mp targetEqual with
      ⟨bond, firstRole, secondRole, firstBoundary, secondBoundary⟩
    exact ⟨firstLocalEdge, secondLocalEdge, firstPort, secondPort,
      bond, firstRole, secondRole, firstLocalMem, secondLocalMem,
      firstPortEdge, firstRawTarget, secondPortEdge, secondRawTarget,
      firstBoundary, secondBoundary⟩
  · rintro ⟨firstLocalEdge, secondLocalEdge, firstPort, secondPort,
      bond, firstRole, secondRole, _firstLocalMem, _secondLocalMem,
      _firstPortEdge, firstRawTarget, _secondPortEdge, secondRawTarget,
      firstBoundary, secondBoundary⟩
    have targetEqual :=
      (equation588CandidateRawPortTargetEdge_eq_iff_sameCompressionBond_of_piece_ne
        pieceNe firstPort secondPort).mpr
          ⟨bond, firstRole, secondRole, firstBoundary, secondBoundary⟩
    exact firstRawTarget.trans (targetEqual.trans secondRawTarget.symm)

end

end Section15StructuralEngine

/-! Compatibility API: original regular types and computational entry points
are retained; their proofs and implementation reuse the structural engine. -/

open Boltzmann.Molecule

theorem equation588CandidateRawEdgeRepresentsLocal_eq_iff_sameCompressionBond_of_piece_ne :
  ∀ {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
    {H : Finset.{0} ℕ} {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H}
    {firstPiece secondPiece : PositiveCumulantLayerIndex (Subtype.val.{1} ell)},
    Ne.{1} firstPiece secondPiece →
      ∀
        (firstLocalEdge :
          RawIncidence.Edge
            (MoleculeData.incidence
              (LabeledMolecule.data
                (Subtype.val.{1}
                  (@Equation587ExactRegularRepresentativeSequence.pieces parameters ell H
                    sequence
                    firstPiece)))))
        (secondLocalEdge :
          RawIncidence.Edge
            (MoleculeData.incidence
              (LabeledMolecule.data
                (Subtype.val.{1}
                  (@Equation587ExactRegularRepresentativeSequence.pieces parameters ell H
                    sequence
                    secondPiece)))))
        (firstRawEdge secondRawEdge :
          RawIncidence.Edge
            (@equation588CandidateRawIncidence parameters ell H
              sequence)),
        @Equation588CandidateRawEdgeRepresentsLocal parameters ell H
            sequence firstPiece
            firstLocalEdge firstRawEdge →
          @Equation588CandidateRawEdgeRepresentsLocal parameters ell H
              sequence secondPiece
              secondLocalEdge secondRawEdge →
            (Eq.{1} firstRawEdge secondRawEdge ↔
              Exists.{1}
                fun
                  (firstPort :
                    RawIncidence.Port
                      (MoleculeData.incidence
                        (LabeledMolecule.data
                          (Subtype.val.{1}
                            (@Equation587ExactRegularRepresentativeSequence.pieces parameters ell H
                              sequence
                              firstPiece))))) =>
                Exists.{1}
                  fun
                    (secondPort :
                      RawIncidence.Port
                        (MoleculeData.incidence
                          (LabeledMolecule.data
                            (Subtype.val.{1}
                              (@Equation587ExactRegularRepresentativeSequence.pieces parameters ell H
                                sequence
                                secondPiece))))) =>
                  Exists.{1}
                    fun
                      (bond :
                        @Equation588GlobalCompressionBond parameters ell H
                          sequence) =>
                    Exists.{1} fun (firstRole : Equation588MatchedEndRoleTag) =>
                      Exists.{1} fun (secondRole : Equation588MatchedEndRoleTag) =>
                        Eq.{1}
                            (RawIncidence.portEdge
                              (MoleculeData.incidence
                                (LabeledMolecule.data
                                  (Subtype.val.{1}
                                    (@Equation587ExactRegularRepresentativeSequence.pieces parameters ell H
                                      sequence
                                      firstPiece))))
                              firstPort)
                            firstLocalEdge ∧
                          Eq.{1} firstRawEdge
                              (@equation588CandidateRawPortTargetEdge parameters ell H
                                sequence
                                firstPiece firstPort) ∧
                            Eq.{1}
                                (RawIncidence.portEdge
                                  (MoleculeData.incidence
                                    (LabeledMolecule.data
                                      (Subtype.val.{1}
                                        (@Equation587ExactRegularRepresentativeSequence.pieces parameters ell H
                                          sequence
                                          secondPiece))))
                                  secondPort)
                                secondLocalEdge ∧
                              Eq.{1} secondRawEdge
                                  (@equation588CandidateRawPortTargetEdge parameters ell H
                                    sequence
                                    secondPiece secondPort) ∧
                                Eq.{1} (Sigma.mk.{0, 0} firstPiece firstPort)
                                    (@equation588GlobalCompressionBoundaryPort parameters ell H
                                      sequence
                                      (Prod.mk.{0, 0} bond firstRole)) ∧
                                  Eq.{1} (Sigma.mk.{0, 0} secondPiece secondPort)
                                    (@equation588GlobalCompressionBoundaryPort parameters ell H
                                      sequence
                                      (Prod.mk.{0, 0} bond secondRole))) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H} =>
    @Section15StructuralEngine.equation588CandidateRawEdgeRepresentsLocal_eq_iff_sameCompressionBond_of_piece_ne parameters ell
      H (@Section15StructuralSequence.ofRegular parameters ell H sequence)

theorem equation588CandidateRawPortTargetEdge_eq_iff_sameCompressionBond_of_piece_ne :
  ∀ {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
    {H : Finset.{0} ℕ} {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H}
    {firstPiece secondPiece : PositiveCumulantLayerIndex (Subtype.val.{1} ell)},
    Ne.{1} firstPiece secondPiece →
      ∀
        (firstPort :
          RawIncidence.Port
            (MoleculeData.incidence
              (LabeledMolecule.data
                (Subtype.val.{1}
                  (@Equation587ExactRegularRepresentativeSequence.pieces parameters ell H
                    sequence
                    firstPiece)))))
        (secondPort :
          RawIncidence.Port
            (MoleculeData.incidence
              (LabeledMolecule.data
                (Subtype.val.{1}
                  (@Equation587ExactRegularRepresentativeSequence.pieces parameters ell H
                    sequence
                    secondPiece))))),
        Eq.{1}
            (@equation588CandidateRawPortTargetEdge parameters ell H
              sequence firstPiece
              firstPort)
            (@equation588CandidateRawPortTargetEdge parameters ell H
              sequence secondPiece
              secondPort) ↔
          Exists.{1}
            fun
              (bond :
                @Equation588GlobalCompressionBond parameters ell H
                  sequence) =>
            Exists.{1} fun (firstRole : Equation588MatchedEndRoleTag) =>
              Exists.{1} fun (secondRole : Equation588MatchedEndRoleTag) =>
                Eq.{1} (Sigma.mk.{0, 0} firstPiece firstPort)
                    (@equation588GlobalCompressionBoundaryPort parameters ell H
                      sequence
                      (Prod.mk.{0, 0} bond firstRole)) ∧
                  Eq.{1} (Sigma.mk.{0, 0} secondPiece secondPort)
                    (@equation588GlobalCompressionBoundaryPort parameters ell H
                      sequence
                      (Prod.mk.{0, 0} bond secondRole)) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H} =>
    @Section15StructuralEngine.equation588CandidateRawPortTargetEdge_eq_iff_sameCompressionBond_of_piece_ne parameters ell H
      (@Section15StructuralSequence.ofRegular parameters ell H sequence)

theorem equation588CandidateRawTraversalSegment_edge_mem_eq_iff_sameCompressionBond_of_piece_ne :
  ∀ {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
    {H : Finset.{0} ℕ} {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H}
    {firstPiece secondPiece : PositiveCumulantLayerIndex (Subtype.val.{1} ell)},
    Ne.{1} firstPiece secondPiece →
      ∀
        {firstIncoming firstTop :
          RawIncidence.Edge
            (MoleculeData.incidence
              (LabeledMolecule.data
                (Subtype.val.{1}
                  (@Equation587ExactRegularRepresentativeSequence.pieces parameters ell H
                    sequence
                    firstPiece))))}
        {firstAtom :
          RawIncidence.Atom
            (MoleculeData.incidence
              (LabeledMolecule.data
                (Subtype.val.{1}
                  (@Equation587ExactRegularRepresentativeSequence.pieces parameters ell H
                    sequence
                    firstPiece))))}
        {firstWalk :
          RawIncidence.LineTraversal
            (MoleculeData.incidence
              (LabeledMolecule.data
                (Subtype.val.{1}
                  (@Equation587ExactRegularRepresentativeSequence.pieces parameters ell H
                    sequence firstPiece))))
            firstIncoming firstAtom firstTop}
        (firstSegment :
          @Equation588CandidateRawTraversalSegment parameters ell H
            sequence firstPiece
            firstIncoming firstTop firstAtom firstWalk)
        {secondIncoming secondTop :
          RawIncidence.Edge
            (MoleculeData.incidence
              (LabeledMolecule.data
                (Subtype.val.{1}
                  (@Equation587ExactRegularRepresentativeSequence.pieces parameters ell H
                    sequence
                    secondPiece))))}
        {secondAtom :
          RawIncidence.Atom
            (MoleculeData.incidence
              (LabeledMolecule.data
                (Subtype.val.{1}
                  (@Equation587ExactRegularRepresentativeSequence.pieces parameters ell H
                    sequence
                    secondPiece))))}
        {secondWalk :
          RawIncidence.LineTraversal
            (MoleculeData.incidence
              (LabeledMolecule.data
                (Subtype.val.{1}
                  (@Equation587ExactRegularRepresentativeSequence.pieces parameters ell H
                    sequence
                    secondPiece))))
            secondIncoming secondAtom secondTop}
        (secondSegment :
          @Equation588CandidateRawTraversalSegment parameters ell H
            sequence secondPiece
            secondIncoming secondTop secondAtom secondWalk)
        (firstRawEdge secondRawEdge :
          RawIncidence.Edge
            (@equation588CandidateRawIncidence parameters ell H
              sequence)),
        Membership.mem.{0, 0}
            (RawIncidence.LineTraversal.edges
              (@Equation588CandidateRawTraversalSegment.rawWalk parameters ell H
                sequence firstPiece
                firstIncoming firstTop firstAtom firstWalk firstSegment))
            firstRawEdge →
          Membership.mem.{0, 0}
              (RawIncidence.LineTraversal.edges
                (@Equation588CandidateRawTraversalSegment.rawWalk parameters ell H
                  sequence secondPiece
                  secondIncoming secondTop secondAtom secondWalk secondSegment))
              secondRawEdge →
            (Eq.{1} firstRawEdge secondRawEdge ↔
              Exists.{1}
                fun
                  (firstLocalEdge :
                    RawIncidence.Edge
                      (MoleculeData.incidence
                        (LabeledMolecule.data
                          (Subtype.val.{1}
                            (@Equation587ExactRegularRepresentativeSequence.pieces parameters ell H
                              sequence
                              firstPiece))))) =>
                Exists.{1}
                  fun
                    (secondLocalEdge :
                      RawIncidence.Edge
                        (MoleculeData.incidence
                          (LabeledMolecule.data
                            (Subtype.val.{1}
                              (@Equation587ExactRegularRepresentativeSequence.pieces parameters ell H
                                sequence
                                secondPiece))))) =>
                  Exists.{1}
                    fun
                      (firstPort :
                        RawIncidence.Port
                          (MoleculeData.incidence
                            (LabeledMolecule.data
                              (Subtype.val.{1}
                                (@Equation587ExactRegularRepresentativeSequence.pieces parameters ell H
                                  sequence
                                  firstPiece))))) =>
                    Exists.{1}
                      fun
                        (secondPort :
                          RawIncidence.Port
                            (MoleculeData.incidence
                              (LabeledMolecule.data
                                (Subtype.val.{1}
                                  (@Equation587ExactRegularRepresentativeSequence.pieces parameters ell H
                                    sequence
                                    secondPiece))))) =>
                      Exists.{1}
                        fun
                          (bond :
                            @Equation588GlobalCompressionBond parameters ell H
                              sequence) =>
                        Exists.{1} fun (firstRole : Equation588MatchedEndRoleTag) =>
                          Exists.{1} fun (secondRole : Equation588MatchedEndRoleTag) =>
                            Membership.mem.{0, 0} (RawIncidence.LineTraversal.edges firstWalk)
                                firstLocalEdge ∧
                              Membership.mem.{0, 0} (RawIncidence.LineTraversal.edges secondWalk)
                                  secondLocalEdge ∧
                                Eq.{1}
                                    (RawIncidence.portEdge
                                      (MoleculeData.incidence
                                        (LabeledMolecule.data
                                          (Subtype.val.{1}
                                            (@Equation587ExactRegularRepresentativeSequence.pieces parameters ell H
                                              sequence
                                              firstPiece))))
                                      firstPort)
                                    firstLocalEdge ∧
                                  Eq.{1} firstRawEdge
                                      (@equation588CandidateRawPortTargetEdge parameters ell H
                                        sequence
                                        firstPiece firstPort) ∧
                                    Eq.{1}
                                        (RawIncidence.portEdge
                                          (MoleculeData.incidence
                                            (LabeledMolecule.data
                                              (Subtype.val.{1}
                                                (@Equation587ExactRegularRepresentativeSequence.pieces parameters ell H
                                                  sequence
                                                  secondPiece))))
                                          secondPort)
                                        secondLocalEdge ∧
                                      Eq.{1} secondRawEdge
                                          (@equation588CandidateRawPortTargetEdge parameters ell H
                                            sequence
                                            secondPiece secondPort) ∧
                                        Eq.{1} (Sigma.mk.{0, 0} firstPiece firstPort)
                                            (@equation588GlobalCompressionBoundaryPort parameters ell
                                              H
                                              sequence
                                              (Prod.mk.{0, 0} bond firstRole)) ∧
                                          Eq.{1} (Sigma.mk.{0, 0} secondPiece secondPort)
                                            (@equation588GlobalCompressionBoundaryPort parameters ell
                                              H
                                              sequence
                                              (Prod.mk.{0, 0} bond secondRole))) :=
  fun {parameters : Proposition325Parameters}
      {ell : PositiveCumulantLayerIndex (Proposition325Parameters.L parameters)}
      {H : Finset.{0} ℕ}
      {sequence : Equation587ExactRegularRepresentativeSequence parameters ell H} =>
    @Section15StructuralEngine.equation588CandidateRawTraversalSegment_edge_mem_eq_iff_sameCompressionBond_of_piece_ne
      parameters ell H (@Section15StructuralSequence.ofRegular parameters ell H sequence)

end Boltzmann.HardSphere
