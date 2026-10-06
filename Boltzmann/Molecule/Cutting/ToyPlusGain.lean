module

public import Boltzmann.Molecule.Cutting.ToyPlusFour
public import Boltzmann.Molecule.Cutting.ToyMainGain

/-!
# Proposition 11.14 and equations (11.6)--(11.7)

Locked source: arXiv:2408.07818v3, printed pages 112--113. All counts belong
to the same actual ordered main execution. The positive scale is retained
explicitly. The physical H0/goodness attachments of the original source are
not inferred from these combinatorial counting and elementarity conclusions.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

attribute [local instance] Classical.propDecidable

/-- First-break cross-bond charges include the actual split-pair exceptions.
The additional degree-two priority operation contributes zero by MONO. -/
theorem ToyMainStep.cross_charge_modelIPlus {M : RawIncidence}
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic) (hC : M.IsCMolecule)
    (orientation : M.BondOrientationWellFormed) (htop : M.AtomsHaveTwoTopPorts)
    {U D X : Finset M.Atom} (hcross : M.ToyAtMostOneCross orientation U D)
    (hdis : Disjoint U D) (hreverse : ∀ d ∈ D, ∀ u ∈ U, ¬ M.Parent d u)
    {st st' : ToyMainState M} {op : ToyMainAction M}
    (step : M.ToyMainStep .modelIPlus U D X st op st')
    (hmono : M.ToyPlusStateInvariant U X st.up) :
    (M.toyBrokenCrossBonds orientation U D st.up.remaining op.atoms).card ≤
      (if op.isLowerSingleChange st.up.remaining D then 1 else 0) +
        4 * ((if op.isPairOrGreedy then 1 else 0) + (if op.isSplitPair then 1 else 0)) := by
  have shared {op' : ToyMainAction M} {next : ToyMainState M}
      (h : M.ToyMainStep .modelI U D X st op' next)
      (hnosplit : ∀ n m, op' ≠ .upperSplitPair n m) :=
    h.cross_charge_modelI orientation htop hcross hdis hreverse hmono.focus_subset hnosplit
  cases step with
  | chooseI hk => cases hk
  | choosePlus | choosePlusAny =>
      simp [ToyMainAction.atoms, ToyMainAction.isLowerSingleChange,
        ToyMainAction.isPairOrGreedy, ToyMainAction.isSplitPair]
  | @cutTwoPlus n _ _ hf hn h2 =>
      have hno := hmono.degreeTwo_no_lower_neighbor hpath hacyclic hC htop hreverse hf hn h2
      have hzero := M.toy_upperSingle_cross_eq_zero_of_no_neighbor orientation hdis
        (Finset.mem_inter.mp hn).2 hno
      simp [ToyMainAction.atoms, hzero]
  | upperSingle hs hn hp =>
      simpa [ToyMainAction.isSplitPair] using shared (.upperSingle hs hn hp) (by simp)
  | upperPair hs hn hm hadj h3 h4 =>
      simpa [ToyMainAction.isSplitPair] using shared (.upperPair hs hn hm hadj h3 h4) (by simp)
  | upperSplitPair _ hn hm hadj _ _ =>
      have hcap := M.toy_crossPair_cross_le_two orientation htop (S := st.up.remaining)
        hdis hcross hreverse (Finset.mem_inter.mp (hmono.focus_subset hn.1)).2
        (Finset.mem_inter.mp hm).2 hadj
      simpa [ToyMainAction.atoms, ToyMainAction.isLowerSingleChange,
        ToyMainAction.isPairOrGreedy, ToyMainAction.isSplitPair] using hcap.trans (by omega : 2 ≤ 4)
  | greedy hs hop =>
      simpa [ToyMainAction.isSplitPair] using shared (.greedy hs hop) (by simp)
  | resumeUpper hs hf hp =>
      simpa [ToyMainAction.isSplitPair] using shared (.resumeUpper hs hf hp) (by simp)
  | nextAnchor hs hf hU hp =>
      simpa [ToyMainAction.isSplitPair] using shared (.nextAnchor hs hf hU hp) (by simp)
  | beginFinalLower hs hf hU =>
      simpa [ToyMainAction.isSplitPair] using shared (.beginFinalLower hs hf hU) (by simp)
  | finalLowerSingle hs hf hU hp hn h3 =>
      simpa [ToyMainAction.isSplitPair] using shared (.finalLowerSingle hs hf hU hp hn h3) (by simp)

/-- The actual charge sum is bounded by the same (a), pair/greedy, and split
operation counts used in the output and lower-potential identities. -/
theorem ToyMainRun.cross_charge_modelIPlus {M : RawIncidence}
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic) (hC : M.IsCMolecule)
    (orientation : M.BondOrientationWellFormed) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts)
    {U D X : Finset M.Atom} (hcross : M.ToyAtMostOneCross orientation U D)
    (hdis : Disjoint U D) (hX : X = M.toyX orientation U D)
    (hreverse : ∀ d ∈ D, ∀ u ∈ U, ¬ M.Parent d u)
    {st fin : ToyMainState M} {steps : List (ToyMainState M × ToyMainAction M)}
    (run : M.ToyMainRun .modelIPlus U D X st steps fin)
    (hmono : M.ToyPlusStateInvariant U X st.up) :
    (steps.map fun e => (M.toyBrokenCrossBonds orientation U D e.1.up.remaining e.2.atoms).card).sum ≤
      (steps.filter fun e => e.2.isLowerSingleChange e.1.up.remaining D).length +
        4 * ((steps.filter fun e => e.2.isPairOrGreedy).length +
          (steps.filter fun e => e.2.isSplitPair).length) := by
  induction run with
  | nil => simp
  | @cons st st' fin op steps hstep _ ih =>
      have hlocal := hstep.cross_charge_modelIPlus hpath hacyclic hC orientation htop hcross hdis hreverse hmono
      have htail := ih (hstep.plusStateInvariant hpath hacyclic hC htop hbottom orientation hdis hX hreverse hmono)
      by_cases ha : op.isLowerSingleChange st.up.remaining D <;>
        cases hg : op.isPairOrGreedy <;> cases hs : op.isSplitPair <;>
          simp [ha, hg, hs] at hlocal ⊢ <;> try omega
      all_goals simpa [hlocal] using htail

/-- Equation (11.7): every operation (b), including split cross pairs, and
every greedy macro contributes a `{33}`, apart from at most comp(X) exceptions. -/
theorem toyModelIPlus_equation1107 (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (htop : M.AtomsHaveTwoTopPorts) (hbottom : M.AtomsHaveTwoBottomPorts)
    {orientation : M.BondOrientationWellFormed} {U D : Finset M.Atom} {rho : ℕ} {delta : ℚ}
    (model : M.ToyModelIPlus orientation U D rho delta) (hpos : 0 < rho)
    {fin : ToyMainState M} {steps : List (ToyMainState M × ToyMainAction M)}
    (run : M.ToyMainRun .modelIPlus U D (M.toyX orientation U D) M.toyMainInitial steps fin) :
    ((steps.filter fun e => e.2.isPairOrGreedy).length : ℤ) +
        (steps.filter fun e => e.2.isSplitPair).length -
        M.bondComponentNumber (M.toyX orientation U D) ≤
      M.toyUpCount M.PieceIsThirtyThree (toyMainEntries steps) := by
  have hcount := (M.toyModelIPlus_refinement_counts hpath hacyclic htop hbottom model run).1
  have hbound := M.toyModelIPlus_four_and_split_bound hpath hacyclic htop hbottom model hpos run
  omega

/-- The integer form of the printed lower bound in (11.6), without
truncated subtraction or a postulated conservation law. -/
theorem toyModelIPlus_thirtyThree_lower_bound (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (htop : M.AtomsHaveTwoTopPorts) (hbottom : M.AtomsHaveTwoBottomPorts)
    {orientation : M.BondOrientationWellFormed} {U D : Finset M.Atom} {rho : ℕ} {delta : ℚ}
    (model : M.ToyModelIPlus orientation U D rho delta) (hpos : 0 < rho)
    {fin : ToyMainState M} {steps : List (ToyMainState M × ToyMainAction M)}
    (run : M.ToyMainRun .modelIPlus U D (M.toyX orientation U D) M.toyMainInitial steps fin)
    (hfin : fin.up.remaining = ∅) :
    (M.toyX orientation U D).card ≤
      5 * (M.toyUpCount M.PieceIsThirtyThree (toyMainEntries steps) +
        M.bondComponentNumber (M.toyX orientation U D)) + 1 := by
  have hcharge := run.cross_charge_modelIPlus hpath hacyclic model.1.cMolecule orientation htop hbottom
    model.2.1 model.1.disjoint rfl model.1.noReverseParent
    (M.toyPlusStateInvariant_initial hpath hacyclic htop hbottom model.1.full U _)
  rw [run.crossBond_count_complete orientation hfin,
    M.toy_cross_card_eq_X_card orientation U D model.2.1] at hcharge
  have hpot := M.toyModelIPlus_equation1104 hpath hacyclic htop hbottom model run hfin
  have hcount := (M.toyModelIPlus_refinement_counts hpath hacyclic htop hbottom model run).1
  have hgreedy := M.toyMain_greedy_count_le_pairOrGreedy steps
  have hsplit := M.toyModelIPlus_four_and_split_bound hpath hacyclic htop hbottom model hpos run
  omega

/-- Proposition 11.14 and (11.6), on every actual completed execution:
all outputs are elementary and the exact printed counting constants hold.
The physical H0 and `{33}`-goodness assertions remain separate source interfaces. -/
theorem toy_proposition1114 (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (htop : M.AtomsHaveTwoTopPorts) (hbottom : M.AtomsHaveTwoBottomPorts)
    {orientation : M.BondOrientationWellFormed} {U D : Finset M.Atom} {rho : ℕ} {delta : ℚ}
    (model : M.ToyModelIPlus orientation U D rho delta) (hpos : 0 < rho)
    {fin : ToyMainState M} {steps : List (ToyMainState M × ToyMainAction M)}
    (run : M.ToyMainRun .modelIPlus U D (M.toyX orientation U D) M.toyMainInitial steps fin)
    (hfin : fin.up.remaining = ∅) :
    (∀ entry ∈ toyMainEntries steps, M.PieceIsElementary entry.1.remaining entry.2) ∧
    M.toyUpCount M.PieceIsFour (toyMainEntries steps) ≤
      M.bondComponentNumber (M.toyX orientation U D) ∧
    (((M.toyX orientation U D).card : ℚ) - 1) / 5 -
      M.bondComponentNumber (M.toyX orientation U D) ≤
      (M.toyUpCount M.PieceIsThirtyThree (toyMainEntries steps) : ℚ) := by
  refine ⟨M.toyModelIPlus_refinement_elementary hpath hacyclic htop hbottom model run, ?_, ?_⟩
  · have hbound := M.toyModelIPlus_four_and_split_bound hpath hacyclic htop hbottom model hpos run
    omega
  · have hbound := M.toyModelIPlus_thirtyThree_lower_bound hpath hacyclic htop hbottom model hpos run hfin
    have hq : ((M.toyX orientation U D).card : ℚ) ≤
        5 * ((M.toyUpCount M.PieceIsThirtyThree (toyMainEntries steps) : ℚ) +
          M.bondComponentNumber (M.toyX orientation U D)) + 1 := by exact_mod_cast hbound
    linarith

/-- The algorithm constructs a complete cutting sequence with all of the
proved combinatorial conclusions of Proposition 11.14, from source data alone. -/
theorem toy_proposition1114_exists (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (htop : M.AtomsHaveTwoTopPorts) (hbottom : M.AtomsHaveTwoBottomPorts)
    {orientation : M.BondOrientationWellFormed} {U D : Finset M.Atom} {rho : ℕ} {delta : ℚ}
    (model : M.ToyModelIPlus orientation U D rho delta) (hpos : 0 < rho) :
    ∃ steps fin,
      M.ToyMainRun .modelIPlus U D (M.toyX orientation U D) M.toyMainInitial steps fin ∧
      fin.up.remaining = ∅ ∧
      (∀ entry ∈ toyMainEntries steps, M.PieceIsElementary entry.1.remaining entry.2) ∧
      M.toyUpCount M.PieceIsFour (toyMainEntries steps) ≤
        M.bondComponentNumber (M.toyX orientation U D) ∧
      (((M.toyX orientation U D).card : ℚ) - 1) / 5 -
        M.bondComponentNumber (M.toyX orientation U D) ≤
        (M.toyUpCount M.PieceIsThirtyThree (toyMainEntries steps) : ℚ) := by
  obtain ⟨steps, fin, run, hfin⟩ := M.toyModelIPlus_exists_complete_run hpath hacyclic htop hbottom model hpos
  exact ⟨steps, fin, run, hfin, M.toy_proposition1114 hpath hacyclic htop hbottom model hpos run hfin⟩

end Boltzmann.Molecule.RawIncidence
