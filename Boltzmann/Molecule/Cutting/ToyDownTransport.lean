module

public import Boltzmann.Molecule.Cutting.ToyDownIncidence

/-!
# Cut and order transport under actual toy direction reversal

This is the duality used in Proposition 11.12.  In the no-O setting the cut
edge forms and all elementary shapes are unchanged; the parent order and
the forbidden fixed-end side are exchanged.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

attribute [local instance] Classical.propDecidable

theorem toyReverse_oSerialNext (M : RawIncidence) (e f : M.Edge) :
    M.toyReverse.OSerialNext e f ↔ M.OSerialNext f e := by
  simp only [OSerialNext, toyReverse_serialAt]

theorem toyReverse_oSerialChain (M : RawIncidence) (e f : M.Edge) :
    Relation.ReflTransGen M.toyReverse.OSerialNext e f ↔
      Relation.ReflTransGen M.OSerialNext f e := by
  have hrel : M.toyReverse.OSerialNext = Function.swap M.OSerialNext := by
    funext e f
    exact propext (M.toyReverse_oSerialNext e f)
  rw [hrel, Relation.reflTransGen_swap]

theorem toyReverse_sameMaximalOvSegment (M : RawIncidence) (e f : M.Edge) :
    M.toyReverse.SameMaximalOvSegment e f ↔ M.SameMaximalOvSegment e f := by
  have hrel : M.toyReverse.OSerialAdjacent = M.OSerialAdjacent := by
    funext e f
    apply propext
    simp only [OSerialAdjacent, toyReverse_oSerialNext, or_comm]
  simp only [SameMaximalOvSegment, hrel]

theorem toyReverse_segmentAtoms (M : RawIncidence) (e : M.Edge) :
    M.toyReverse.segmentAtoms e = M.segmentAtoms e := by
  ext a
  simp only [mem_segmentAtoms, toyReverse_sameMaximalOvSegment]

theorem toyReverse_segmentIntact (M : RawIncidence) (S : Finset M.Atom)
    (e : M.Edge) : M.toyReverse.SegmentIntact S e ↔ M.SegmentIntact S e := by
  simp only [SegmentIntact, toyReverse_segmentAtoms]

theorem toyReverse_seesAtom (M : RawIncidence) (p : M.Port) (a : M.Atom) :
    M.toyReverse.SeesAtom p a ↔ M.SeesAtom p a := by
  simp only [SeesAtom, toyReverse_edgeAtAtomOnSide, toyReverse_oSerialChain,
    Side.toyReverse]
  change (((M.portSide p).toyReverse = .bottom ∧ _) ∨
    ((M.portSide p).toyReverse = .top ∧ _)) ↔ _
  simp only [Side.toyReverse_eq_bottom, Side.toyReverse_eq_top]
  exact or_comm

theorem toyReverse_precedes (M : RawIncidence) (a b : M.Atom) :
    M.toyReverse.Precedes a b ↔ M.Precedes b a := by
  have hrel : M.toyReverse.Parent = Function.swap M.Parent := by
    funext a b
    exact propext (M.toyReverse_parent a b)
  simp only [Precedes, hrel, Relation.transGen_swap]

theorem toyReverse_parentAcyclic (M : RawIncidence) (h : M.ParentAcyclic) :
    M.toyReverse.ParentAcyclic := by
  intro a ha
  exact h a ((M.toyReverse_precedes a a).mp ha)

theorem toyReverse_isLowestIn (M : RawIncidence) (S : Finset M.Atom) (a : M.Atom) :
    M.toyReverse.IsLowestIn S a ↔ M.IsHighestIn S a := by
  simp only [IsLowestIn, IsHighestIn, toyReverse_precedes]

theorem toyReverse_isHighestIn (M : RawIncidence) (S : Finset M.Atom) (a : M.Atom) :
    M.toyReverse.IsHighestIn S a ↔ M.IsLowestIn S a := by
  simp only [IsLowestIn, IsHighestIn, toyReverse_precedes]

theorem toyReverse_portForm (M : RawIncidence) (hC : M.IsCMolecule)
    (S : Finset M.Atom) (p : M.Port) :
    M.toyReverse.portForm S p = M.portForm S p := by
  classical
  unfold portForm
  rw [M.toyReverse_segmentIntact]
  change (if _ then _ else if M.atomKind (M.portAtom p) = AtomKind.C then _ else _) = _
  simp only [hC (M.portAtom p), ite_true]

theorem toyReverse_degreeIn (M : RawIncidence) (hC : M.IsCMolecule)
    (S : Finset M.Atom) (a : M.Atom) :
    M.toyReverse.degreeIn S a = M.degreeIn S a := by
  unfold degreeIn
  congr 1
  ext p
  simp only [mem_nonFixedPortsIn, toyReverse_portForm M hC]

theorem toyReverse_piecePortForm (M : RawIncidence) (hC : M.IsCMolecule)
    (S A : Finset M.Atom) (p : M.Port) :
    M.toyReverse.piecePortForm S A p = M.piecePortForm S A p := by
  simp only [piecePortForm, toyReverse_segmentIntact, toyReverse_portForm M hC,
    toyReverse_seesAtom]
  split_ifs <;> rfl

theorem toyReverse_pieceDegree (M : RawIncidence) (hC : M.IsCMolecule)
    (S A : Finset M.Atom) (a : M.Atom) :
    M.toyReverse.pieceDegree S A a = M.pieceDegree S A a := by
  unfold pieceDegree
  congr 1
  ext p
  simp only [mem_nonFixedPiecePortsIn, toyReverse_piecePortForm M hC]

theorem toyReverse_fixedPiecePortsAt (M : RawIncidence) (hC : M.IsCMolecule)
    (S A : Finset M.Atom) (a : M.Atom) :
    M.toyReverse.fixedPiecePortsAt S A a = M.fixedPiecePortsAt S A a := by
  ext p
  simp only [mem_fixedPiecePortsAt, toyReverse_piecePortForm M hC]

theorem toyReverse_pieceIsTwoAt (M : RawIncidence) (hC : M.IsCMolecule)
    (S A : Finset M.Atom) (a : M.Atom) :
    M.toyReverse.PieceIsTwoAt S A a ↔ M.PieceIsTwoAt S A a := by
  simp only [PieceIsTwoAt, toyReverse_pieceDegree M hC,
    toyReverse_fixedPiecePortsAt M hC]
  simp only [hC a, true_implies, reduceCtorEq,
    false_implies, and_true]
  change (_ ∧ ((∀ p ∈ _, (M.portSide p).toyReverse = .top) ∨
    (∀ p ∈ _, (M.portSide p).toyReverse = .bottom))) ↔ _
  simp only [Side.toyReverse_eq_top, Side.toyReverse_eq_bottom]
  tauto

theorem toyReverse_pieceIsTwo (M : RawIncidence) (hC : M.IsCMolecule)
    (S A : Finset M.Atom) : M.toyReverse.PieceIsTwo S A ↔ M.PieceIsTwo S A := by
  simp only [PieceIsTwo, toyReverse_pieceIsTwoAt M hC]

theorem toyReverse_pieceIsThree (M : RawIncidence) (hC : M.IsCMolecule)
    (S A : Finset M.Atom) : M.toyReverse.PieceIsThree S A ↔ M.PieceIsThree S A := by
  simp only [PieceIsThree, toyReverse_pieceDegree M hC]

theorem toyReverse_pieceIsFour (M : RawIncidence) (hC : M.IsCMolecule)
    (S A : Finset M.Atom) : M.toyReverse.PieceIsFour S A ↔ M.PieceIsFour S A := by
  simp only [PieceIsFour, toyReverse_pieceDegree M hC]

theorem toyReverse_pieceBondBetween (M : RawIncidence) (hC : M.IsCMolecule)
    (S A : Finset M.Atom) (a b : M.Atom) :
    M.toyReverse.PieceBondBetween S A a b ↔ M.PieceBondBetween S A a b := by
  simp only [PieceBondBetween, toyReverse_piecePortForm M hC, toyReverse_seesAtom]

theorem toyReverse_pieceIsThirtyThree (M : RawIncidence) (hC : M.IsCMolecule)
    (S A : Finset M.Atom) :
    M.toyReverse.PieceIsThirtyThree S A ↔ M.PieceIsThirtyThree S A := by
  simp only [PieceIsThirtyThree, toyReverse_pieceDegree M hC,
    toyReverse_pieceBondBetween M hC]

theorem toyReverse_pieceIsThirtyThreeA (M : RawIncidence) (hC : M.IsCMolecule)
    (S A : Finset M.Atom) :
    M.toyReverse.PieceIsThirtyThreeA S A ↔ M.PieceIsThirtyThreeA S A := by
  simp only [PieceIsThirtyThreeA, toyReverse_pieceIsThirtyThree M hC,
    toyReverse_pieceIsTwoAt M hC]

theorem toyReverse_pieceIsFortyFour (M : RawIncidence) (hC : M.IsCMolecule)
    (S A : Finset M.Atom) :
    M.toyReverse.PieceIsFortyFour S A ↔ M.PieceIsFortyFour S A := by
  simp only [PieceIsFortyFour, toyReverse_pieceDegree M hC,
    toyReverse_pieceBondBetween M hC]

theorem toyReverse_pieceIsElementary (M : RawIncidence) (hC : M.IsCMolecule)
    (S A : Finset M.Atom) :
    M.toyReverse.PieceIsElementary S A ↔ M.PieceIsElementary S A := by
  simp only [PieceIsElementary, toyReverse_pieceIsTwo M hC,
    toyReverse_pieceIsThree M hC, toyReverse_pieceIsFour M hC,
    toyReverse_pieceIsThirtyThree M hC, toyReverse_pieceIsFortyFour M hC]

theorem toyReverse_noTwoOvSegments (M : RawIncidence) (h : M.NoTwoOvSegments) :
    M.toyReverse.NoTwoOvSegments := by
  unfold NoTwoOvSegments
  simp only [toyReverse_segmentAtoms, toyReverse_sameMaximalOvSegment]
  exact h

theorem toyReverse_twoTopPorts (M : RawIncidence) (h : M.AtomsHaveTwoBottomPorts) :
    M.toyReverse.AtomsHaveTwoTopPorts := by
  intro a
  have heq : M.toyReverse.topPortsAt a = M.bottomPortsAt a := by
    ext p
    rw [M.toyReverse.mem_topPortsAt, M.mem_bottomPortsAt]
    change (M.portAtom p = a ∧ (M.portSide p).toyReverse = .top) ↔ _
    simp only [Side.toyReverse_eq_top]
  rw [heq]
  exact h a

theorem toyReverse_twoBottomPorts (M : RawIncidence) (h : M.AtomsHaveTwoTopPorts) :
    M.toyReverse.AtomsHaveTwoBottomPorts := by
  intro a
  have heq : M.toyReverse.bottomPortsAt a = M.topPortsAt a := by
    ext p
    rw [M.toyReverse.mem_bottomPortsAt, M.mem_topPortsAt]
    change (M.portAtom p = a ∧ (M.portSide p).toyReverse = .bottom) ↔ _
    simp only [Side.toyReverse_eq_bottom]
  rw [heq]
  exact h a

theorem toyReverse_noCTopFixedEnd (M : RawIncidence)
    (h : M.NoCBottomFixedEndIn Finset.univ Finset.univ) :
    M.toyReverse.NoCTopFixedEnd := by
  intro p hC hside
  have hside' : M.portSide p = .bottom := (Side.toyReverse_eq_top _).mp hside
  simpa only [M.portForm_univ] using h p (Finset.mem_univ _) hC hside'

theorem toyReverse_ovParent (M : RawIncidence) (a b : M.Atom) :
    M.toyReverse.OvParent a b ↔ M.OvParent b a := by
  simp only [OvParent, toyReverse_edgeAtAtomOnSide, toyReverse_oSerialChain,
    Side.toyReverse]
  constructor <;> rintro ⟨upper, lower, hup, hlow, hchain⟩
  · exact ⟨lower, upper, hlow, hup, hchain⟩
  · exact ⟨lower, upper, hlow, hup, hchain⟩

theorem toyReverse_ovAdjacent (M : RawIncidence) (a b : M.Atom) :
    M.toyReverse.OvAdjacent a b ↔ M.OvAdjacent a b := by
  simp only [OvAdjacent, toyReverse_ovParent, or_comm]

theorem toyReverse_isOvConnected (M : RawIncidence) (S : Finset M.Atom) :
    M.toyReverse.IsOvConnected S ↔ M.IsOvConnected S := by
  have hrel : M.toyReverse.OvAdjacent = M.OvAdjacent := by
    funext a b
    exact propext (M.toyReverse_ovAdjacent a b)
  simp only [IsOvConnected, OvConnected, hrel]

theorem toyReverse_bondSimpleGraph (M : RawIncidence) (S : Finset M.Atom) :
    M.toyReverse.bondSimpleGraph S = M.bondSimpleGraph S := by
  ext a b
  simp only [bondSimpleGraph_adj, BondAdjacent, toyReverse_parent, or_comm]

theorem toyReverse_initialThreeAtoms (M : RawIncidence) (hC : M.IsCMolecule) :
    M.toyReverse.toyInitialThreeAtoms = M.toyInitialThreeAtoms := by
  ext a
  simp only [toyInitialThreeAtoms, mem_toyDegreeThreeAtoms, toyReverse_degreeIn M hC]

theorem toyReverse_noCBottomFixedEndIn (M : RawIncidence) (hC : M.IsCMolecule)
    (S X : Finset M.Atom) :
    M.toyReverse.NoCBottomFixedEndIn S X ↔ M.NoCTopFixedEndIn S X := by
  simp only [NoCBottomFixedEndIn, NoCTopFixedEndIn, toyReverse_portForm M hC]
  change (∀ p, M.portAtom p ∈ X → M.atomKind (M.portAtom p) = .C →
    (M.portSide p).toyReverse = .bottom → _) ↔ _
  simp only [Side.toyReverse_eq_bottom]

theorem toyReverse_noCTopFixedEndIn (M : RawIncidence) (hC : M.IsCMolecule)
    (S X : Finset M.Atom) :
    M.toyReverse.NoCTopFixedEndIn S X ↔ M.NoCBottomFixedEndIn S X := by
  simp only [NoCBottomFixedEndIn, NoCTopFixedEndIn, toyReverse_portForm M hC]
  change (∀ p, M.portAtom p ∈ X → M.atomKind (M.portAtom p) = .C →
    (M.portSide p).toyReverse = .top → _) ↔ _
  simp only [Side.toyReverse_eq_top]

end Boltzmann.Molecule.RawIncidence
