module

public import Boltzmann.Molecule.Cutting.Prop1218MainudRepairPotential

/-!
# The original potential telescopes along the same actual lower execution

Each actual repair macro subtracts its literal 33 count; each degree-three
singleton of MAINUD (8) preserves the quantity. Reading the given traces
therefore identifies the original lower-entry potential exactly with the
33 count in their complete recorded elementary list. No run is reselected.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}
attribute [local instance] Classical.propDecidable

/-- Telescope the local potential law along the already recorded repair
trace, propagating the original single-loss reference internally. -/
theorem p1218_mainud_repairTrace_potential
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (regular : M.IsRegular) (noTwo : M.NoTwoOvSegments)
    {hbond : M.BondOrientationWellFormed} {R S T : Finset M.Atom}
    {steps : List (Finset M.Atom × Finset M.Atom)}
    (state : M.proposition1218LowerNearProper hbond R S)
    (trace : M.proposition1218LowerRepairTrace hbond S steps T) :
    M.proposition1218LowerNearProper hbond R T ∧
      M.proposition1218MainudLowerPotential T = M.proposition1218MainudLowerPotential S -
        ((steps.countP fun sa => decide (M.PieceIsThirtyThree sa.1 sa.2)) : ℤ) := by
  revert state
  induction trace with
  | nil proper =>
      intro state
      exact ⟨state, by simp⟩
  | cons step tail ih =>
      intro state
      obtain ⟨next, localBalance⟩ := p1218_mainud_repair_step_potential path acyclic regular noTwo state step
      obtain ⟨last, tailBalance⟩ := ih next
      refine ⟨last, ?_⟩
      simp only [List.countP_append, Nat.cast_add]
      omega

/-- The complete original MAINUD (8) trace has exactly as many 33 pieces
as its actual initial degree-three-minus-component quantity. This reads
the existing literal singleton/repair execution and its empty endpoint. -/
theorem p1218_mainud_lowerTrace_potential_eq_thirtyThree
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (regular : M.IsRegular) (noTwo : M.NoTwoOvSegments)
    {hbond : M.BondOrientationWellFormed} {S : Finset M.Atom}
    {steps : List (Finset M.Atom × Finset M.Atom)}
    (trace : M.proposition1218MainudLowerTrace hbond S steps) :
    M.proposition1218MainudLowerPotential S =
      ((steps.countP fun sa => decide (M.PieceIsThirtyThree sa.1 sa.2)) : ℤ) := by
  classical
  induction trace with
  | nil =>
      simp [proposition1218MainudLowerPotential, proposition1218StageTwoDegreeThree,
        proposition1218StageTwoLowerComponents]
  | @cons S mid n repair rest proper member degree normalization tail ih =>
      have invariant := p1218_lower_proper_single_nearProper path acyclic regular noTwo hbond proper member degree
      have singleton := p1218_mainud_single_potential path acyclic regular noTwo proper member degree
      have repairBalance := (p1218_mainud_repairTrace_potential path acyclic regular noTwo invariant normalization).2
      have notPair : ¬ M.PieceIsThirtyThree S {n} := by
        intro pair
        have one : ({n} : Finset M.Atom).card = 1 := Finset.card_singleton n
        have two := M.card_eq_two_of_pieceIsThirtyThree pair
        omega
      simp only [List.countP_append, List.countP_cons, Nat.cast_add,
        ite_eq_right (show ¬ decide (M.PieceIsThirtyThree S {n}) = true by simpa using notPair)]
      omega

end Boltzmann.Molecule.RawIncidence
