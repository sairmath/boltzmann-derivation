module

public import Boltzmann.Molecule.Cutting.Prop132ChargeableLabels
public import Boltzmann.Molecule.Cutting.Prop132CleanupStepLabels
public import Boltzmann.Molecule.Cutting.Prop132UpperLoop

/-!
# Actual chargeable-label loss on the whole original upper loop

The per-phase pair charge and zero loss at every literal cleanup step
compose through the canonical endpoints of the same recorded rounds.
Summing the resulting actual step inequalities uses the upper Run's own
Four and 33A counters.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}
attribute [local instance] Classical.propDecidable

/-- Phase charge and literal cleanup give the per-step bound on the same
actual original upper round. -/
theorem proposition132UpperRoundTrace.chargeable_loss_bound
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (regular : M.IsRegular) (noTwo : M.NoTwoOvSegments)
    (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    {hbond : M.BondOrientationWellFormed} {source U V : M.proposition1217UD}
    {steps : List (Finset M.Atom × Finset M.Atom)}
    (trace : M.proposition132UpperRoundTrace source U steps V)
    (sourceCanonical : M.proposition1217IsCanonicalUD hbond source)
    (canonical : M.proposition1217IsCanonicalUD hbond U)
    (subset : U.state ⊆ source.state)
    (upper : U.upper = source.upper ∩ U.state) (lower : U.lower = source.lower ∩ U.state) :
    ∀ sa ∈ steps,
      (M.proposition132BrokenAtCut source sa.1 sa.2 ∩ M.proposition132ChargeableLabels source sa.1).card ≤
        2 * ((if M.PieceIsFour sa.1 sa.2 then 1 else 0) + (if M.PieceIsThirtyThreeA sa.1 sa.2 then 1 else 0)) := by
  cases trace with
  | @intro n B W V phaseSteps cuts anchor choice first head phase wUpper wLower cleanup vUpper vLower terminal =>
      have phaseBound := p132_actual_phase_chargeable_loss_bound path acyclic regular noTwo top bottom
        sourceCanonical canonical subset upper lower anchor choice phase
      obtain ⟨wSubset, wInv⟩ := p132_actual_phase_terminal_invariant path acyclic regular noTwo
        top bottom canonical lower anchor choice phase wUpper wLower
      have sourceUpper : W.upper = source.upper ∩ W.state := by
        rw [wUpper, upper, Finset.inter_assoc, Finset.inter_eq_right.mpr wSubset]
      have sourceLower : W.lower = source.lower ∩ W.state := by
        rw [wLower, lower, Finset.inter_assoc, Finset.inter_eq_right.mpr wSubset]
      have cleanupEmpty := p132_degreeTwoRun_each_label_loss_empty path acyclic regular top bottom
        source cleanup W rfl sourceUpper sourceLower wInv
      intro sa member
      rcases List.mem_append.mp member with phaseMember | cleanupMember
      · exact phaseBound sa phaseMember
      · rw [cleanupEmpty sa cleanupMember, Finset.empty_inter, Finset.card_empty]
        exact Nat.zero_le _

/-- Replay the same actual loop's canonical rounds and propagate the
fixed original carriers to charge every newly broken eligible label. -/
theorem proposition132UpperLoopTrace.chargeable_loss_bound
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (regular : M.IsRegular) (noTwo : M.NoTwoOvSegments)
    (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    {hbond : M.BondOrientationWellFormed} {source U V : M.proposition1217UD}
    {steps : List (Finset M.Atom × Finset M.Atom)}
    (trace : M.proposition132UpperLoopTrace source U steps V)
    (sourceCanonical : M.proposition1217IsCanonicalUD hbond source) :
    M.proposition1217IsCanonicalUD hbond U → U.state ⊆ source.state →
      U.upper = source.upper ∩ U.state → U.lower = source.lower ∩ U.state →
      ∀ sa ∈ steps,
        (M.proposition132BrokenAtCut source sa.1 sa.2 ∩ M.proposition132ChargeableLabels source sa.1).card ≤
          2 * ((if M.PieceIsFour sa.1 sa.2 then 1 else 0) + (if M.PieceIsThirtyThreeA sa.1 sa.2 then 1 else 0)) := by
  induction trace with
  | nil U _ => intro canonical subset upper lower sa member; simp at member
  | @cons U W V roundSteps rest roundTrace tail ih =>
      intro canonical subset upper lower sa member
      rcases List.mem_append.mp member with inRound | inTail
      · exact roundTrace.chargeable_loss_bound path acyclic regular noTwo top bottom
          sourceCanonical canonical subset upper lower sa inRound
      · obtain ⟨wSubset, wUpper, wLower, wCanonical⟩ :=
          roundTrace.canonical path acyclic regular noTwo top bottom canonical lower
        have sourceUpper : W.upper = source.upper ∩ W.state := by
          rw [wUpper, upper, Finset.inter_assoc, Finset.inter_eq_right.mpr wSubset]
        have sourceLower : W.lower = source.lower ∩ W.state := by
          rw [wLower, lower, Finset.inter_assoc, Finset.inter_eq_right.mpr wSubset]
        exact ih wCanonical (wSubset.trans subset) sourceUpper sourceLower sa inTail

private theorem sum_chargeable_bound (source : M.proposition1217UD)
    (steps : List (Finset M.Atom × Finset M.Atom))
    (bound : ∀ sa ∈ steps,
      (M.proposition132BrokenAtCut source sa.1 sa.2 ∩ M.proposition132ChargeableLabels source sa.1).card ≤
        2 * ((if M.PieceIsFour sa.1 sa.2 then 1 else 0) + (if M.PieceIsThirtyThreeA sa.1 sa.2 then 1 else 0))) :
    (steps.map (fun sa =>
      (M.proposition132BrokenAtCut source sa.1 sa.2 ∩ M.proposition132ChargeableLabels source sa.1).card)).sum ≤
        2 * (steps.countP (fun sa => decide (M.PieceIsFour sa.1 sa.2)) +
          steps.countP (fun sa => decide (M.PieceIsThirtyThreeA sa.1 sa.2))) := by
  induction steps with
  | nil => simp
  | cons sa rest ih =>
      have first := bound sa List.mem_cons_self
      have afterBound := ih (fun x member => bound x (List.mem_cons_of_mem _ member))
      simp only [List.map_cons, List.sum_cons, List.countP_cons, decide_eq_true_eq]
      omega

/-- Total actual chargeable-label loss is paid by the same original
upper Run's own Four and 33A outputs. -/
theorem p132_upper_loop_chargeable_sum_bound
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (regular : M.IsRegular) (noTwo : M.NoTwoOvSegments)
    (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    {hbond : M.BondOrientationWellFormed} {source U V : M.proposition1217UD}
    (R : M.proposition1217Run) (trace : M.proposition132UpperLoopTrace source U R.steps V)
    (sourceCanonical : M.proposition1217IsCanonicalUD hbond source)
    (canonical : M.proposition1217IsCanonicalUD hbond U)
    (subset : U.state ⊆ source.state)
    (upper : U.upper = source.upper ∩ U.state) (lower : U.lower = source.lower ∩ U.state) :
    (R.steps.map (fun sa =>
      (M.proposition132BrokenAtCut source sa.1 sa.2 ∩ M.proposition132ChargeableLabels source sa.1).card)).sum ≤
        2 * (R.fourCount + R.thirtyThreeACount) :=
  sum_chargeable_bound source R.steps
    (trace.chargeable_loss_bound path acyclic regular noTwo top bottom sourceCanonical canonical subset upper lower)

end Boltzmann.Molecule.RawIncidence
