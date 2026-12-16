module

public import Mathlib.Tactic.Linarith

public import Boltzmann.Molecule.Cutting.ToyTwoConnGain

/-!
# Proposition 11.22: the gain on the full two-phase execution

A complete legal run contains an actual complete lower prefix. Every witness
from that prefix remains an entry of the full chronological trace. Thus the
lower-phase coverage proof applies directly to the source's final count,
including its final UP phase.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}
attribute [local instance] Classical.propDecidable

/-- A legal transition cannot leave the lower phase while a lower atom
still survives. -/
theorem ToyTwoConnStep.lower_of_live_lower {U D : Finset M.Atom}
    {st st' : ToyTwoConnState M} {A : Finset M.Atom}
    (step : M.ToyTwoConnStep U D st A st') (hstage : st.stage = .lower)
    (hlive : st.up.remaining ∩ D ≠ ∅) : st'.stage = .lower := by
  cases step with
  | lowerTwo | lowerChooseThree | lowerChooseAny | lowerSingle | lowerPair => rfl
  | finishLower _ _ hempty => exact False.elim (hlive hempty)
  | upper hs _ => rw [hstage] at hs; cases hs

/-- A trace which starts in the lower phase and ends with no lower atoms
has a complete lower prefix, preserving both actual sub-runs and list order. -/
theorem ToyTwoConnRun.split_complete_lower {U D : Finset M.Atom}
    {st fin : ToyTwoConnState M} {steps : List (ToyTwoConnState M × Finset M.Atom)}
    (run : M.ToyTwoConnRun U D st steps fin) (hstage : st.stage = .lower)
    (hfinalD : fin.up.remaining ∩ D = ∅) :
    ∃ before after mid, steps = before ++ after ∧
      M.ToyTwoConnRun U D st before mid ∧ M.ToyTwoConnRun U D mid after fin ∧
      mid.stage = .lower ∧ mid.up.remaining ∩ D = ∅ := by
  induction run with
  | nil => exact ⟨[], [], _, rfl, ToyTwoConnRun.nil _, ToyTwoConnRun.nil _, hstage, hfinalD⟩
  | @cons st st' fin A steps step run ih =>
      by_cases hempty : st.up.remaining ∩ D = ∅
      · exact ⟨[], (st, A) :: steps, st, rfl, ToyTwoConnRun.nil _,
          ToyTwoConnRun.cons step run, hstage, hempty⟩
      · obtain ⟨before, after, mid, heq, hbefore, hafter, hmid, hempty'⟩ :=
          ih (step.lower_of_live_lower hstage hempty) hfinalD
        exact ⟨(st, A) :: before, after, mid, by simp only [List.cons_append, heq],
          ToyTwoConnRun.cons step hbefore, hafter, hmid, hempty'⟩

/-- Full two-phase executions cover every original 2-connection; the
witnesses are inherited from their actual complete lower prefix. -/
theorem ToyTwoConnRun.complete_covered_eq_twoConnections
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (htop : M.AtomsHaveTwoTopPorts) (hbottom : M.AtomsHaveTwoBottomPorts)
    {orientation : M.BondOrientationWellFormed} {U D : Finset M.Atom} {rho : ℕ}
    (hmodel : M.ToyTwoLayerStructure orientation U D rho)
    {fin : ToyTwoConnState M} {steps : List (ToyTwoConnState M × Finset M.Atom)}
    (run : M.ToyTwoConnRun U D M.toyTwoConnInitial steps fin)
    (hfinal : fin.up.remaining = ∅) :
    M.toyTwoConnCovered orientation U D steps = M.toyTwoConnections orientation U D := by
  obtain ⟨before, after, mid, heq, hbefore, _, hmid, hempty⟩ :=
    run.split_complete_lower rfl (by rw [hfinal]; exact Finset.empty_inter D)
  have hcover := hbefore.covered_eq_twoConnections hpath hacyclic htop hbottom hmodel hmid hempty
  apply Finset.Subset.antisymm (Finset.filter_subset _ _)
  intro n hn
  obtain ⟨hn2, entry, hentry, h33, hchild⟩ :=
    (M.mem_toyTwoConnCovered orientation U D before n).mp (hcover.symm ▸ hn)
  exact (M.mem_toyTwoConnCovered orientation U D steps n).mpr
    ⟨hn2, entry, heq.symm ▸ List.mem_append_left after hentry, h33, hchild⟩

/-- Proposition 11.22, equation (11.17), on the full actual execution:
every two original 2-connections account for at least one `{33}` output. -/
theorem ToyTwoConnRun.complete_twoConnections_le_two_mul_thirtyThree
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (htop : M.AtomsHaveTwoTopPorts) (hbottom : M.AtomsHaveTwoBottomPorts)
    {orientation : M.BondOrientationWellFormed} {U D : Finset M.Atom} {rho : ℕ}
    (hmodel : M.ToyTwoLayerStructure orientation U D rho)
    {fin : ToyTwoConnState M} {steps : List (ToyTwoConnState M × Finset M.Atom)}
    (run : M.ToyTwoConnRun U D M.toyTwoConnInitial steps fin)
    (hfinal : fin.up.remaining = ∅) :
    (M.toyTwoConnections orientation U D).card ≤
      2 * M.toyUpCount M.PieceIsThirtyThree (steps.map fun entry => (entry.1.up, entry.2)) := by
  rw [← run.complete_covered_eq_twoConnections hpath hacyclic htop hbottom hmodel hfinal]
  exact run.covered_card_le_two_mul_count hpath htop orientation hmodel.disjoint
    (M.toyTwoConn_initial_carrierInvariant U D hmodel.cover)

/-- The literal rational factor one half from (11.17). -/
theorem ToyTwoConnRun.complete_half_twoConnections_le_thirtyThree
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (htop : M.AtomsHaveTwoTopPorts) (hbottom : M.AtomsHaveTwoBottomPorts)
    {orientation : M.BondOrientationWellFormed} {U D : Finset M.Atom} {rho : ℕ}
    (hmodel : M.ToyTwoLayerStructure orientation U D rho)
    {fin : ToyTwoConnState M} {steps : List (ToyTwoConnState M × Finset M.Atom)}
    (run : M.ToyTwoConnRun U D M.toyTwoConnInitial steps fin)
    (hfinal : fin.up.remaining = ∅) :
    (1 / 2 : ℚ) * (M.toyTwoConnections orientation U D).card ≤
      (M.toyUpCount M.PieceIsThirtyThree (steps.map fun entry => (entry.1.up, entry.2)) : ℚ) := by
  have hcount : ((M.toyTwoConnections orientation U D).card : ℚ) ≤
      2 * (M.toyUpCount M.PieceIsThirtyThree (steps.map fun entry => (entry.1.up, entry.2)) : ℚ) := by
    exact_mod_cast run.complete_twoConnections_le_two_mul_thirtyThree
      hpath hacyclic htop hbottom hmodel hfinal
  linarith

/-- Combining the actual count with Definition 11.20's original positive
ratio preserves its constant: the final gain is at least `(c / 2) * |X|`. -/
theorem ToyTwoConnRun.complete_modelIII_gain
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (htop : M.AtomsHaveTwoTopPorts) (hbottom : M.AtomsHaveTwoBottomPorts)
    {orientation : M.BondOrientationWellFormed} {U D : Finset M.Atom} {rho : ℕ} {c : ℚ}
    (hmodel : M.ToyModelIII orientation U D rho c)
    {fin : ToyTwoConnState M} {steps : List (ToyTwoConnState M × Finset M.Atom)}
    (run : M.ToyTwoConnRun U D M.toyTwoConnInitial steps fin)
    (hfinal : fin.up.remaining = ∅) :
    (c / 2) * (M.toyX orientation U D).card ≤
      (M.toyUpCount M.PieceIsThirtyThree (steps.map fun entry => (entry.1.up, entry.2)) : ℚ) := by
  have hhalf := run.complete_half_twoConnections_le_thirtyThree
    hpath hacyclic htop hbottom hmodel.1 hfinal
  have hratio := hmodel.2.2
  nlinarith

end Boltzmann.Molecule.RawIncidence
