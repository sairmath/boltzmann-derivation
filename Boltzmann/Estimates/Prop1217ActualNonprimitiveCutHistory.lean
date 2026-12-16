module

public import Boltzmann.Estimates.Prop1217ActualBrokenPartnerGood
public import Boltzmann.Molecule.Cutting.Section12Lemma126

/-!
# Actual earlier history for the nonprimitive two-piece refinement

Lemma 12.6 needs its intermediate atom to precede each of the singleton
pieces which will replace the pair. Generate that history from the actual
complete tally and its current surviving state. No prior-atom, arbitrary
cut order, or local-goodness premise is added.

The final theorem discharges the already-cut interval branch of the actual
nonprimitive refinement. Producing such an intermediate atom from the
nonprimitive original pair, and accounting for the remaining primitive
exceptions, remain separate obligations.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence

private theorem restrict_right {M : RawIncidence} {tree : CutTree M}
    {A B C : Finset M.Atom} (order : M.CutPrecedes tree A B) (subset : C ⊆ B) :
    M.CutPrecedes tree A C := by
  induction order with
  | split first second => exact CutPrecedes.split first (subset.trans second)
  | free _ ih => exact CutPrecedes.free (ih subset)
  | fixed _ ih => exact CutPrecedes.fixed (ih subset)

/-- An atom removed before the current actual state precedes every
singleton of the current piece, in this very tally's generated history. -/
theorem q1217_actual_l126_cutBefore_of_not_remaining
    {M : RawIncidence} {d : ℕ} (D : M.SplittingData d)
    (T : M.proposition1217Tally) (sa : Finset M.Atom × Finset M.Atom)
    (current : sa ∈ T.steps) {r : M.Atom}
    (original : r ∈ T.start) (removed : r ∉ sa.1) :
    M.l126CutBefore (q1217_actual_tally_splittingData D T) sa.2 r := by
  obtain ⟨sb, member, inPiece⟩ := q1217_exists_step_of_mem T original
  have different : sa ≠ sb := by
    intro same
    subst sb
    exact removed (T.piece_subset sa current inPiece)
  have before : M.CutPrecedes (q1217StepsCutTree M T.steps) sb.2 sa.2 := by
    rcases q1217_tally_steps_compare_states T current member different with
      ⟨_order, _apart, subset⟩ | ⟨order, _apart, _subset⟩
    · exact (removed (subset (T.piece_subset sb member inPiece))).elim
    · exact order
  intro atom inCurrent
  exact ⟨sb.2, restrict_right before (Finset.singleton_subset_iff.mpr inCurrent), inPiece⟩

/-- The actual already-cut interval branch of Lemma 12.6. The physical
clock, coordinates, links and layers remain those of D; only its history
is supplied by the same actual T. Both time subcases are proved by the
existing lemma, producing good 33A or the real good 3 / normal 2 cut. -/
theorem q1217_actual_l126_outcome_of_cut_interval
    {M : RawIncidence} (path : M.LinePathWellFormed) (regular : M.IsRegular)
    (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    {d : ℕ} (D : M.SplittingData d) (T : M.proposition1217Tally)
    (sa : Finset M.Atom × Finset M.Atom) (current : sa ∈ T.steps)
    {n n' r : M.Atom} (shape : M.PieceIsThirtyThreeA sa.1 sa.2)
    (different : n ≠ n') (pair : sa.2 = {n, n'})
    (monotone : M.l126TimeMonotoneAlongOvChild D)
    (above : Relation.TransGen M.OvParent n r)
    (below : Relation.TransGen M.OvParent r n')
    (original : r ∈ T.start) (removed : r ∉ sa.1) :
    M.lemma126Outcome sa.1 sa.2 (q1217_actual_tally_splittingData D T) := by
  exact M.l126_outcome_of_cut_before path regular top bottom shape different pair
    monotone above below
    (q1217_actual_l126_cutBefore_of_not_remaining D T sa current original removed)

end Boltzmann.HardSphere
