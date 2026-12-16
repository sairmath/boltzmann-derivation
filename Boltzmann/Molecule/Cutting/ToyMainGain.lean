module

public import Boltzmann.Molecule.Cutting.ToyMainElementary
public import Boltzmann.Molecule.Cutting.ToyMainPotential
public import Boltzmann.Molecule.Cutting.ToyMainTermination
public import Boltzmann.Molecule.Cutting.ToyMainFour
public import Boltzmann.Molecule.Cutting.ToyCrossBounds
public import Mathlib.Tactic.Linarith

/-!
# Proposition 11.7 and equations (11.2)--(11.4)

Locked source: arXiv:2408.07818v3, printed pages 104--107.
The proof combines the actual output refinement count, the actual lower
potential telescope, and the actual first-break cross-bond charge. All
quantities are functions of the same recorded complete main execution.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

attribute [local instance] Classical.propDecidable

/-- The actual first-break charge of each nonsplit model-I operation is
bounded by one for (a) and four for a pair-or-greedy event. The sharper
individual 1,2,3,4 bounds remain in `ToyCrossBounds`. -/
theorem ToyMainStep.cross_charge_modelI {M : RawIncidence}
    (orientation : M.BondOrientationWellFormed) (htop : M.AtomsHaveTwoTopPorts)
    {U D X : Finset M.Atom} (hcross : M.ToyAtMostOneCross orientation U D)
    (hdis : Disjoint U D) (hreverse : ∀ d ∈ D, ∀ u ∈ U, ¬ M.Parent d u)
    {st st' : ToyMainState M} {op : ToyMainAction M}
    (step : M.ToyMainStep .modelI U D X st op st')
    (hf : st.up.focus ⊆ st.up.remaining ∩ U)
    (hnosplit : ∀ n m, op ≠ .upperSplitPair n m) :
    (M.toyBrokenCrossBonds orientation U D st.up.remaining op.atoms).card ≤
      (if op.isLowerSingleChange st.up.remaining D then 1 else 0) +
        4 * (if op.isPairOrGreedy then 1 else 0) := by
  cases step with
  | chooseI | resumeUpper | nextAnchor | beginFinalLower =>
      simp [ToyMainAction.atoms, ToyMainAction.isLowerSingleChange, ToyMainAction.isPairOrGreedy]
  | cutTwoPlus hkind => cases hkind
  | choosePlus hkind => cases hkind
  | choosePlusAny hkind => cases hkind
  | @upperSingle n _ hn _ =>
      simp only [ToyMainAction.atoms, ToyMainAction.isLowerSingleChange,
        ToyMainAction.isPairOrGreedy, Bool.false_eq_true, ite_false, mul_zero, add_zero]
      by_cases hex : ∃ m ∈ st.up.remaining ∩ D, M.BondAdjacent n m
      · rw [ite_eq_left hex]
        exact M.toy_upperSingle_cross_le_one orientation hdis hcross (Finset.mem_inter.mp (hf hn.1)).2
      · rw [ite_eq_right hex, M.toy_upperSingle_cross_eq_zero_of_no_neighbor orientation hdis
          (Finset.mem_inter.mp (hf hn.1)).2 (by simpa using hex)]
        simp
  | upperPair _ hn hm hadj _ _ =>
      have hcap := M.toy_crossPair_cross_le_two orientation htop (S := st.up.remaining)
        hdis hcross hreverse (Finset.mem_inter.mp (hf hn.1)).2 (Finset.mem_inter.mp hm).2 hadj
      simpa [ToyMainAction.atoms, ToyMainAction.isLowerSingleChange,
        ToyMainAction.isPairOrGreedy] using hcap.trans (by omega : 2 ≤ 4)
  | upperSplitPair => exact False.elim (hnosplit _ _ rfl)
  | @greedy action _ hop =>
      cases action with
      | pair r s =>
          have hcap := M.toy_greedyPair_cross_bound orientation htop hdis hop
          simpa [ToyMainAction.atoms, ToyGreedyAction.atoms, ToyMainAction.isLowerSingleChange,
            ToyMainAction.isPairOrGreedy] using hcap.trans (by omega : 3 ≤ 4)
      | triple r s t =>
          simpa [ToyMainAction.atoms, ToyGreedyAction.atoms, ToyMainAction.isLowerSingleChange,
            ToyMainAction.isPairOrGreedy] using M.toy_greedyTriple_cross_bound orientation htop hdis hop.2
  | finalLowerSingle _ _ hU _ _ _ =>
      rw [M.toyBrokenCrossBonds_eq_empty_of_upper_empty orientation hU]
      simp

/-- Summing the actual per-operation bond charges counts the same recorded
(a) and pair-or-greedy events used in the potential and output identities. -/
theorem ToyMainRun.cross_charge_modelI {M : RawIncidence}
    (orientation : M.BondOrientationWellFormed) (htop : M.AtomsHaveTwoTopPorts)
    {U D X : Finset M.Atom} (hcross : M.ToyAtMostOneCross orientation U D)
    (hdis : Disjoint U D) (hreverse : ∀ d ∈ D, ∀ u ∈ U, ¬ M.Parent d u)
    {st fin : ToyMainState M} {steps : List (ToyMainState M × ToyMainAction M)}
    (run : M.ToyMainRun .modelI U D X st steps fin)
    (hf : st.up.focus ⊆ st.up.remaining ∩ U)
    (hnosplit : ∀ entry ∈ steps, ∀ n m, entry.2 ≠ .upperSplitPair n m) :
    (steps.map fun e => (M.toyBrokenCrossBonds orientation U D e.1.up.remaining e.2.atoms).card).sum ≤
      (steps.filter fun e => e.2.isLowerSingleChange e.1.up.remaining D).length +
        4 * (steps.filter fun e => e.2.isPairOrGreedy).length := by
  induction run with
  | nil => simp
  | @cons st st' fin op steps hstep tail ih =>
      have hlocal := hstep.cross_charge_modelI orientation htop hcross hdis hreverse hf
        (fun n m => hnosplit (st, op) (by simp) n m)
      have htail := ih (hstep.focus_subset hdis hf)
        (fun e he => hnosplit e (List.mem_cons_of_mem _ he))
      by_cases ha : op.isLowerSingleChange st.up.remaining D <;>
        by_cases hg : op.isPairOrGreedy <;>
          simp only [ha, hg, Bool.false_eq_true, ite_true, ite_false, add_zero, zero_add, mul_zero, mul_one] at hlocal <;>
          simp [ha, hg] <;> omega

/-- Every greedy macro is one of the pair-or-greedy events counted as a
`{33}` output; the inequality is proved directly on the actual list. -/
theorem toyMain_greedy_count_le_pairOrGreedy (M : RawIncidence)
    (steps : List (ToyMainState M × ToyMainAction M)) :
    (steps.filter fun e => e.2.isLowerGreedy).length ≤
      (steps.filter fun e => e.2.isPairOrGreedy).length := by
  induction steps with
  | nil => simp
  | cons entry steps ih =>
      obtain ⟨st, op⟩ := entry
      cases op <;> simp_all [ToyMainAction.isLowerGreedy, ToyMainAction.isPairOrGreedy]
      omega

/-- Equation (11.3): the actual refined `{33}` count equals the actual
cross-pair plus greedy event count in a model-I run. -/
theorem toyModelI_equation1103 (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (htop : M.AtomsHaveTwoTopPorts) (hbottom : M.AtomsHaveTwoBottomPorts)
    {orientation : M.BondOrientationWellFormed} {U D : Finset M.Atom} {rho : ℕ}
    (h : M.ToyModelI orientation U D rho) {fin : ToyMainState M}
    {steps : List (ToyMainState M × ToyMainAction M)}
    (run : M.ToyMainRun .modelI U D (M.toyX orientation U D) M.toyMainInitial steps fin) :
    M.toyUpCount M.PieceIsThirtyThree (toyMainEntries steps) =
      (steps.filter fun e => e.2.isPairOrGreedy).length := by
  apply (run.refinement_counts hpath hacyclic h.1.cMolecule h.1.noTwoOvSegments h.1.disjoint
    (by simp [toyMainInitial, initialUpState]) ?_).1
  intro entry hentry n m heq
  have hf := run.entry_focus_subset h.1.disjoint
    (by simp [toyMainInitial, initialUpState]) entry hentry
  have hnt := run.modelI_noTop_entries hpath hacyclic h.1.cMolecule h.1.disjoint
    h.1.noReverseParent (by simp [toyMainInitial, initialUpState])
    (by simp [toyMainInitial, initialUpState])
    (M.toy_full_initial_noTop h.1.full _) entry hentry
  obtain ⟨next, hs⟩ := run.entry_step entry hentry
  exact (heq ▸ hs).upperPair_degree_modelI hpath hacyclic h.1.cMolecule htop hbottom
    h.1.noReverseParent hf hnt

/-- The integer form of (11.2), with no subtraction truncation:
`|MU| ≤ 5 * #{33} + 1` for every actual complete model-I run. -/
theorem toyModelI_thirtyThree_lower_bound (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (htop : M.AtomsHaveTwoTopPorts) (hbottom : M.AtomsHaveTwoBottomPorts)
    {orientation : M.BondOrientationWellFormed} {U D : Finset M.Atom} {rho : ℕ}
    (h : M.ToyModelI orientation U D rho) {fin : ToyMainState M}
    {steps : List (ToyMainState M × ToyMainAction M)}
    (run : M.ToyMainRun .modelI U D (M.toyX orientation U D) M.toyMainInitial steps fin)
    (hfin : fin.up.remaining = ∅) :
    U.card ≤ 5 * M.toyUpCount M.PieceIsThirtyThree (toyMainEntries steps) + 1 := by
  have hcross : M.ToyAtMostOneCross orientation U D := fun n hn => le_of_eq (h.2 n hn)
  have hcharge := run.cross_charge_modelI orientation htop hcross h.1.disjoint h.1.noReverseParent
    (by simp [toyMainInitial, initialUpState]) (run.no_split_modelI hpath hacyclic htop hbottom h hfin)
  rw [run.crossBond_count_complete orientation hfin, M.toy_cross_card_eq_X_card orientation U D hcross,
    h.toyX_eq] at hcharge
  have hpot := M.toyModelI_equation1104 hpath hacyclic htop hbottom h run hfin
  have hcount := M.toyModelI_equation1103 hpath hacyclic htop hbottom h run
  have hgreedy := M.toyMain_greedy_count_le_pairOrGreedy steps
  omega

/-- Proposition 11.7 and equation (11.2), on every actual completed run:
all refined outputs are elementary, exactly one is `{4}`, and the printed
rational lower bound holds for `{33}`. -/
theorem toy_proposition1107 (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (htop : M.AtomsHaveTwoTopPorts) (hbottom : M.AtomsHaveTwoBottomPorts)
    {orientation : M.BondOrientationWellFormed} {U D : Finset M.Atom} {rho : ℕ}
    (h : M.ToyModelI orientation U D rho) {fin : ToyMainState M}
    {steps : List (ToyMainState M × ToyMainAction M)}
    (run : M.ToyMainRun .modelI U D (M.toyX orientation U D) M.toyMainInitial steps fin)
    (hfin : fin.up.remaining = ∅) :
    (∀ entry ∈ toyMainEntries steps, M.PieceIsElementary entry.1.remaining entry.2) ∧
    M.toyUpCount M.PieceIsFour (toyMainEntries steps) = 1 ∧
    ((U.card : ℚ) - 1) / 5 ≤ (M.toyUpCount M.PieceIsThirtyThree (toyMainEntries steps) : ℚ) := by
  refine ⟨M.toyModelI_refinement_elementary hpath hacyclic htop hbottom h run,
    (run.four_and_no_split_modelI hpath hacyclic htop hbottom h hfin).1, ?_⟩
  have hbound := M.toyModelI_thirtyThree_lower_bound hpath hacyclic htop hbottom h run hfin
  have hq : (U.card : ℚ) ≤ 5 * (M.toyUpCount M.PieceIsThirtyThree (toyMainEntries steps) : ℚ) + 1 :=
    by exact_mod_cast hbound
  linarith


/-- Proposition 11.7 constructs a complete cutting sequence with its proved
structural and quantitative conclusions, without assuming an execution. -/
theorem toy_proposition1107_exists (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (htop : M.AtomsHaveTwoTopPorts) (hbottom : M.AtomsHaveTwoBottomPorts)
    {orientation : M.BondOrientationWellFormed} {U D : Finset M.Atom} {rho : ℕ}
    (h : M.ToyModelI orientation U D rho) :
    ∃ steps fin,
      M.ToyMainRun .modelI U D (M.toyX orientation U D) M.toyMainInitial steps fin ∧
      fin.up.remaining = ∅ ∧
      (∀ entry ∈ toyMainEntries steps, M.PieceIsElementary entry.1.remaining entry.2) ∧
      M.toyUpCount M.PieceIsFour (toyMainEntries steps) = 1 ∧
      ((U.card : ℚ) - 1) / 5 ≤ (M.toyUpCount M.PieceIsThirtyThree (toyMainEntries steps) : ℚ) := by
  obtain ⟨steps, fin, run, hfin⟩ := M.toyModelI_exists_complete_run hpath hacyclic htop hbottom h
  exact ⟨steps, fin, run, hfin, M.toy_proposition1107 hpath hacyclic htop hbottom h run hfin⟩

end Boltzmann.Molecule.RawIncidence
