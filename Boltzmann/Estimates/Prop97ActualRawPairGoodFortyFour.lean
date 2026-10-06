module

public import Boltzmann.Molecule.Cutting.StrongDegeneracy
public import Boltzmann.Molecule.Cutting.Definition94PairRemainderBridge

/-!
# Actual raw pair ports and the same component Good44 clause

This consumer uses the repaired Definition94 remainder reader through the
same-pair bridge `pairPiece_becomesThirtyThreeA_of_raw`.  Every
input is a field of the genuine pair certificate: actual pair shape,
owned free ends, raw auxiliary-cut shape, and the two inequalities on the
same context.  The Good44 conclusion is derived, not an input.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

/-- The SAME pair and ports from the raw certificate satisfy Definition94
Good44 when its after-fixing reader follows the actual remainder. -/
theorem q97_actual_pair_goodFortyFour_of_raw_afterFixing {M : RawIncidence}
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic) (regular : M.IsRegular)
    (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    {d : ℕ} (ctx : GoodnessContext d M) {n n' : M.Atom} (different : n ≠ n')
    {e e' : M.Port} (owner : M.portAtom e = n) (owner' : M.portAtom e' = n')
    (shape : (M.pairPiece n n').IsFortyFour)
    (free : (M.pairPiece n n').IsFreePort e)
    (free' : (M.pairPiece n n').IsFreePort e')
    (after : M.IsThirtyThreeAAfterFixing Finset.univ n n' e' ∨
      M.IsThirtyThreeAAfterFixing Finset.univ n' n e)
    (nearX : ctx.PositionsNear (M.portEdge e) (M.portEdge e'))
    (nearV : ctx.VelocitiesNearWeak (M.portEdge e) (M.portEdge e')) :
    ctx.IsGoodFortyFour (M.pairPiece n n') := by
  have becomes : (M.pairPiece n n').BecomesThirtyThreeA n n' e e' :=
    pairPiece_becomesThirtyThreeA_of_raw path acyclic regular top bottom different owner owner' after
  exact ⟨shape, n, n', different, rfl, e, e', free, owner, free', owner', becomes, nearX, nearV⟩

end Boltzmann.Molecule.RawIncidence
