module

public import Boltzmann.Molecule.Cutting.Section15TransInvariantCharge

/-!
# The actual dual TRANSUP central sweep

Locked source: arXiv:2408.07818v3, printed page 182, Definition 15.5.
The source's analogous algorithm is transported through the existing
literal direction reversal. Original atoms and original bonds are retained;
the upper partner set becomes exactly the source lower two-connection set.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

noncomputable section
variable {M : RawIncidence}
attribute [local instance] Classical.propDecidable

/-- Direction reversal swaps the two genuine transversal complement sets. -/
def Section15TransversalWitness.toyReverse {A : Finset M.Atom}
    (w : M.Section15TransversalWitness A) : M.toyReverse.Section15TransversalWitness A where
  plus := w.minus
  minus := w.plus
  disjoint := w.disjoint.symm
  cover := by rw [Finset.union_comm]; exact w.cover
  minus_not_parent := by
    intro a ha b hb hparent
    have hba := (M.toyReverse_parent a b).mp hparent
    rcases Finset.mem_union.mp hb with hb | hb
    · exact w.base_not_parent b hb a ha hba
    · exact w.minus_not_parent b hb a (Finset.mem_union_right A ha) hba
  base_not_parent := by
    intro a ha b hb hparent
    exact w.minus_not_parent b hb a (Finset.mem_union_left w.plus ha)
      ((M.toyReverse_parent a b).mp hparent)

/-- Reversal exchanges the endpoint atoms of the very same original bond. -/
theorem section15Reverse_parentAtom (orientation : M.BondOrientationWellFormed)
    (e : M.BondEdge) :
    (M.toyReverse_bondOrientation orientation).parentAtom e = orientation.childAtom e := by
  have h := (M.toyReverse_parentVia e.1 (orientation.childAtom e)
    (orientation.parentAtom e)).mpr (orientation.parentVia_endpoints e)
  exact ((M.toyReverse_bondOrientation orientation).eq_parentAtom_of_parentVia h).symm

theorem section15Reverse_childAtom (orientation : M.BondOrientationWellFormed)
    (e : M.BondEdge) :
    (M.toyReverse_bondOrientation orientation).childAtom e = orientation.parentAtom e := by
  have h := (M.toyReverse_parentVia e.1 (orientation.childAtom e)
    (orientation.parentAtom e)).mpr (orientation.parentVia_endpoints e)
  exact ((M.toyReverse_bondOrientation orientation).eq_childAtom_of_parentVia h).symm

/-- The dual partner test uses exactly two original parent bonds, including
the original distinctness test; it is not a fresh neighbor enumeration. -/
theorem section15Reverse_XPlusZero (orientation : M.BondOrientationWellFormed)
    (A : Finset M.Atom) :
    M.toyReverse.section15XPlusZero (M.toyReverse_bondOrientation orientation) A =
      M.section15XMinusZero orientation A := by
  ext n
  simp only [section15XPlusZero, section15XMinusZero, Finset.mem_filter,
    Section15TwoChildrenIn, Section15TwoParentsIn,
    M.section15Reverse_parentAtom orientation, M.section15Reverse_childAtom orientation]

/-- TRANSUP has a complete literal central run on the original atom
carrier under the source hypotheses. Its terminal fixed-end conditions
are the exact dual conditions, not assumed degree bounds. -/
theorem section15TransUp_exists_complete_prefix
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hC : M.IsCMolecule) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) (orientation : M.BondOrientationWellFormed)
    {A : Finset M.Atom} (w : M.Section15TransversalWitness A) (hfull : M.IsFull) :
    ∃ steps fin, M.Section15TransUpPrefixRun orientation A
      M.toyReverse.section15InitialTransState steps fin ∧
      A ∩ fin.remaining = ∅ ∧ steps.length ≤ 2 * M.atomCount + 1 ∧
      M.NoCBottomFixedEndIn fin.remaining (fin.remaining ∩ w.minus) ∧
      M.NoCTopFixedEndIn fin.remaining (fin.remaining ∩ w.plus) := by
  obtain ⟨steps, fin, hrun, hdone, hlen, htopfin, hbottomfin⟩ :=
    M.toyReverse.section15TransDn_exists_complete_prefix (M.toyReverse_linePath hpath)
      (M.toyReverse_parentAcyclic hacyclic) hC (M.toyReverse_twoTopPorts hbottom)
      (M.toyReverse_twoBottomPorts htop) (M.toyReverse_bondOrientation orientation)
      w.toyReverse hfull
  refine ⟨steps, fin, ?_, hdone, hlen, ?_, ?_⟩
  · change M.toyReverse.Section15TransDnRun A (M.section15XMinusZero orientation A) _ _ _
    simpa only [Section15TransDnPrefixRun, M.section15Reverse_XPlusZero orientation A] using hrun
  · exact (M.toyReverse_noCTopFixedEndIn hC _ _).mp htopfin
  · exact (M.toyReverse_noCBottomFixedEndIn hC _ _).mp hbottomfin

/-- The dual recorded prefix has the source elementary output shapes on
the original molecule, not merely on an unrelated reversed carrier. -/
theorem section15TransUp_prefix_piece_shapes
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hC : M.IsCMolecule) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) (h104 : M.NoTwoOvSegments)
    (orientation : M.BondOrientationWellFormed) (hfull : M.IsFull)
    {A : Finset M.Atom} (w : M.Section15TransversalWitness A)
    {fin : M.toyReverse.Section15TransState}
    {steps : List (M.toyReverse.Section15TransState × Finset M.Atom)}
    (run : M.Section15TransUpPrefixRun orientation A
      M.toyReverse.section15InitialTransState steps fin) :
    ∀ entry ∈ steps, entry.2.Nonempty →
      M.PieceIsTwo entry.1.remaining entry.2 ∨ M.PieceIsThree entry.1.remaining entry.2 ∨
        M.PieceIsFour entry.1.remaining entry.2 ∨ M.PieceIsThirtyThreeA entry.1.remaining entry.2 := by
  have hrun : M.toyReverse.Section15TransDnPrefixRun (M.toyReverse_bondOrientation orientation)
      A M.toyReverse.section15InitialTransState steps fin := by
    simpa only [Section15TransDnPrefixRun, M.section15Reverse_XPlusZero orientation A] using run
  have hshape := hrun.piece_shapes (M.toyReverse_linePath hpath)
    (M.toyReverse_parentAcyclic hacyclic) hC (M.toyReverse_twoTopPorts hbottom)
    (M.toyReverse_twoBottomPorts htop) (M.toyReverse_noTwoOvSegments h104)
    (M.toyReverse_bondOrientation orientation)
    (section15Trans_initial_fixedInvariant w.toyReverse hfull)
  intro entry he hne
  simpa only [M.toyReverse_pieceIsTwo hC, M.toyReverse_pieceIsThree hC,
    M.toyReverse_pieceIsFour hC, M.toyReverse_pieceIsThirtyThreeA hC] using hshape entry he hne

/-- The same second-child argument gives the exact original lower-set
charging inequality for TRANSUP. Counts test original molecule shapes. -/
theorem section15TransUp_prefix_two_connection_count
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hC : M.IsCMolecule) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) (h104 : M.NoTwoOvSegments)
    (orientation : M.BondOrientationWellFormed) (hfull : M.IsFull)
    {A : Finset M.Atom} (w : M.Section15TransversalWitness A)
    {fin : M.toyReverse.Section15TransState}
    {steps : List (M.toyReverse.Section15TransState × Finset M.Atom)}
    (run : M.Section15TransUpPrefixRun orientation A
      M.toyReverse.section15InitialTransState steps fin)
    (hdone : A ∩ fin.remaining = ∅) :
    (M.section15XMinusZero orientation A).card ≤
      2 * (M.toyReverse.section15TransCount M.PieceIsTwo steps +
        M.toyReverse.section15TransCount M.PieceIsFour steps +
        M.toyReverse.section15TransCount M.PieceIsThirtyThreeA steps) := by
  have hrun : M.toyReverse.Section15TransDnPrefixRun (M.toyReverse_bondOrientation orientation)
      A M.toyReverse.section15InitialTransState steps fin := by
    simpa only [Section15TransDnPrefixRun, M.section15Reverse_XPlusZero orientation A] using run
  have hcount := hrun.two_connection_count (M.toyReverse_linePath hpath)
    (M.toyReverse_parentAcyclic hacyclic) hC (M.toyReverse_twoTopPorts hbottom)
    (M.toyReverse_twoBottomPorts htop) (M.toyReverse_noTwoOvSegments h104)
    (M.toyReverse_bondOrientation orientation) hfull w.toyReverse hdone
  simpa only [M.section15Reverse_XPlusZero orientation A, section15TransCount,
    M.toyReverse_pieceIsTwo hC, M.toyReverse_pieceIsFour hC,
    M.toyReverse_pieceIsThirtyThreeA hC] using hcount

end
end Boltzmann.Molecule.RawIncidence
