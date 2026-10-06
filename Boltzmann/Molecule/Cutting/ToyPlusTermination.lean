module

public import Boltzmann.Molecule.Cutting.ToyPlusElementary
public import Boltzmann.Molecule.Cutting.ToyMainTermination

/-!
# Termination of the actual model-I-plus algorithm

Locked source: arXiv:2408.07818v3, Definition 11.13. The source comparison
`rho >> 1` is used here through its exact consequence `0 < rho`, which
supplies an original cross bond and connectedness of the whole molecule.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

attribute [local instance] Classical.propDecidable

/-- The focus and control stages agree after each plus transition. -/
theorem ToyMainStep.control_modelIPlus {M : RawIncidence}
    {U D X : Finset M.Atom} {st st' : ToyMainState M} {op : ToyMainAction M}
    (step : M.ToyMainStep .modelIPlus U D X st op st') : M.ToyMainControlInvariant st' := by
  cases step with
  | chooseI hk => cases hk
  | choosePlus _ _ _ _ hn =>
      have hnSU := (Finset.mem_filter.mp hn.1).1
      have hne := Finset.nonempty_iff_ne_empty.mpr (show M.descendantsIn (_ ∩ U) _ ≠ ∅ from
        Finset.nonempty_iff_ne_empty.mp ⟨_, M.mem_descendantsIn_self hnSU⟩)
      simpa [ToyMainControlInvariant] using hne
  | choosePlusAny _ _ _ _ _ hn =>
      have hne := Finset.nonempty_iff_ne_empty.mpr (show M.descendantsIn (_ ∩ U) _ ≠ ∅ from
        Finset.nonempty_iff_ne_empty.mp ⟨_, M.mem_descendantsIn_self hn.1⟩)
      simpa [ToyMainControlInvariant] using hne
  | upperSingle | upperPair | upperSplitPair | greedy | cutTwoPlus | beginFinalLower | finalLowerSingle =>
      simp [ToyMainControlInvariant]
  | resumeUpper _ hne _ => simpa [ToyMainControlInvariant] using hne
  | nextAnchor => simp [ToyMainControlInvariant]

/-- Away from selection the model-I and model-I-plus legal constructors
agree literally, preserving their operation and state carriers. -/
theorem ToyMainStep.toPlus_of_not_select {M : RawIncidence}
    {U D X : Finset M.Atom} {st st' : ToyMainState M} {op : ToyMainAction M}
    (step : M.ToyMainStep .modelI U D X st op st') (hs : st.stage ≠ .select) :
    M.ToyMainStep .modelIPlus U D X st op st' := by
  cases step with
  | chooseI _ hst => exact False.elim (hs hst)
  | cutTwoPlus hk | choosePlus hk | choosePlusAny hk => cases hk
  | upperSingle hs hn hp => exact .upperSingle hs hn hp
  | upperPair hs hn hm hadj h3 h4 => exact .upperPair hs hn hm hadj h3 h4
  | upperSplitPair hs hn hm hadj h3 h4 => exact .upperSplitPair hs hn hm hadj h3 h4
  | greedy hs hop => exact .greedy hs hop
  | resumeUpper hs hf hp => exact .resumeUpper hs hf hp
  | nextAnchor hs hf hU hp => exact .nextAnchor hs hf hU hp
  | beginFinalLower hst => exact False.elim (hs hst)
  | finalLowerSingle hs hf hU hp hn h3 => exact .finalLowerSingle hs hf hU hp hn h3

/-- Every nonterminal plus state with the proved lower and control invariants
has an actual next step, including the exact degree-two priority and fixed-X choice. -/
theorem toyMain_modelIPlus_progress (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hC : M.IsCMolecule) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts)
    {U D X : Finset M.Atom} (hcover : U ∪ D = Finset.univ) (hU : U.Nonempty)
    (hconn : (M.bondSimpleGraph Finset.univ).Preconnected)
    {st : ToyMainState M} (hcontrol : M.ToyMainControlInvariant st)
    (hlower : M.ToyMainLowerInvariant D st) (hS : st.up.remaining.Nonempty) :
    ∃ op next, M.ToyMainStep .modelIPlus U D X st op next := by
  by_cases hs : st.stage = .select
  · have hf := hcontrol.2 hs
    by_cases hSU : (st.up.remaining ∩ U).Nonempty
    · by_cases h2 : ∃ n ∈ st.up.remaining ∩ U, M.degreeIn st.up.remaining n = 2
      · obtain ⟨n, hn, h2n⟩ := h2
        exact ⟨_, _, .cutTwoPlus rfl hs hf hn h2n⟩
      · have hno2 : ∀ n ∈ st.up.remaining ∩ U, M.degreeIn st.up.remaining n ≠ 2 := by
          simpa using h2
        by_cases hc : (M.toyMainCandidates st.up.remaining U X).Nonempty
        · obtain ⟨n, hn⟩ := M.exists_isLowestIn hacyclic hc
          exact ⟨_, _, .choosePlus rfl hs hf hno2 hn⟩
        · obtain ⟨n, hn⟩ := M.exists_isLowestIn hacyclic hSU
          exact ⟨_, _, .choosePlusAny rfl hs hf hno2 (Finset.not_nonempty_iff_eq_empty.mp hc) hn⟩
    · exact ⟨_, _, .beginFinalLower hs hf (Finset.not_nonempty_iff_eq_empty.mp hSU)⟩
  · obtain ⟨op, next, step⟩ := M.toyMain_modelI_progress (X := X) hpath hacyclic hC htop hbottom
      hcover hU hconn hcontrol hlower hS
    exact ⟨op, next, step.toPlus_of_not_select hs⟩

/-- Every plus step decreases the existing bounded atom/control measure. -/
theorem ToyMainStep.measure_lt_modelIPlus {M : RawIncidence}
    {U D X : Finset M.Atom} {st st' : ToyMainState M} {op : ToyMainAction M}
    (step : M.ToyMainStep .modelIPlus U D X st op st')
    (hf : st.up.focus ⊆ st.up.remaining ∩ U) :
    M.toyMainMeasure U st' < M.toyMainMeasure U st := by
  have shared {op' : ToyMainAction M} {next : ToyMainState M}
      (h : M.ToyMainStep .modelI U D X st op' next) := h.measure_lt_modelI hf
  cases step with
  | chooseI hk => cases hk
  | choosePlus _ hs | choosePlusAny _ hs => simp [toyMainMeasure, hs]
  | @cutTwoPlus n _ hs _ hn _ =>
      have hlt := Finset.card_erase_lt_of_mem (Finset.mem_inter.mp hn).1
      simp only [toyMainMeasure, hs]
      omega
  | upperSingle hs hn hp => exact shared (.upperSingle hs hn hp)
  | upperPair hs hn hm hadj h3 h4 => exact shared (.upperPair hs hn hm hadj h3 h4)
  | upperSplitPair hs hn hm hadj h3 h4 => exact shared (.upperSplitPair hs hn hm hadj h3 h4)
  | greedy hs hop => exact shared (.greedy hs hop)
  | resumeUpper hs hf hp => exact shared (.resumeUpper hs hf hp)
  | nextAnchor hs hf hU hp => exact shared (.nextAnchor hs hf hU hp)
  | beginFinalLower hs hf hU => exact shared (.beginFinalLower hs hf hU)
  | finalLowerSingle hs hf hU hp hn h3 => exact shared (.finalLowerSingle hs hf hU hp hn h3)

/-- The actual plus algorithm terminates by recursion on the existing
atom/control measure, while simultaneously preserving the proved invariants. -/
theorem toyMain_modelIPlus_exists_complete_run (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hC : M.IsCMolecule) (h104 : M.NoTwoOvSegments)
    (htop : M.AtomsHaveTwoTopPorts) (hbottom : M.AtomsHaveTwoBottomPorts)
    {orientation : M.BondOrientationWellFormed} {U D X : Finset M.Atom}
    (hcross : M.ToyAtMostOneCross orientation U D) (hdis : Disjoint U D)
    (hX : X = M.toyX orientation U D)
    (hreverse : ∀ d ∈ D, ∀ u ∈ U, ¬ M.Parent d u)
    (hforest : (M.bondSimpleGraph D).IsAcyclic)
    (hcover : U ∪ D = Finset.univ) (hU : U.Nonempty)
    (hconn : (M.bondSimpleGraph Finset.univ).Preconnected)
    {st : ToyMainState M} (hmono : M.ToyPlusStateInvariant U X st.up)
    (hlower : M.ToyMainLowerInvariant D st) (hcontrol : M.ToyMainControlInvariant st) :
    ∃ steps fin, M.ToyMainRun .modelIPlus U D X st steps fin ∧ fin.up.remaining = ∅ := by
  by_cases he : st.up.remaining = ∅
  · exact ⟨[], st, .nil st, he⟩
  obtain ⟨op, next, step⟩ := M.toyMain_modelIPlus_progress (X := X) hpath hacyclic hC htop hbottom
    hcover hU hconn hcontrol hlower (Finset.nonempty_iff_ne_empty.mpr he)
  have hlt := step.measure_lt_modelIPlus hmono.focus_subset
  obtain ⟨steps, fin, run, hfin⟩ := M.toyMain_modelIPlus_exists_complete_run
    hpath hacyclic hC h104 htop hbottom hcross hdis hX hreverse hforest hcover hU hconn
    (step.plusStateInvariant hpath hacyclic hC htop hbottom orientation hdis hX hreverse hmono)
    (step.lower_modelIPlus hpath hacyclic hC h104 htop hcross hdis hreverse hforest
      hmono.focus_subset hlower hmono.noTop_of_focus_empty) step.control_modelIPlus
  exact ⟨(st, op) :: steps, fin, .cons step run, hfin⟩
termination_by M.toyMainMeasure U st

/-- Positive source scale supplies an actual original cross bond. -/
theorem ToyModelIPlus.cross_nonempty {M : RawIncidence}
    {orientation : M.BondOrientationWellFormed} {U D : Finset M.Atom} {rho : ℕ} {delta : ℚ}
    (model : M.ToyModelIPlus orientation U D rho delta) (hpos : 0 < rho) :
    (M.toyCrossBonds orientation U D).Nonempty :=
  Finset.card_pos.mp (hpos.trans_le model.1.crossingLowerBound)

/-- Definition 11.13 has a finite complete run from every toy source with
positive scale. No execution-existence or final invariant is assumed. -/
theorem toyModelIPlus_exists_complete_run (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (htop : M.AtomsHaveTwoTopPorts) (hbottom : M.AtomsHaveTwoBottomPorts)
    {orientation : M.BondOrientationWellFormed} {U D : Finset M.Atom} {rho : ℕ} {delta : ℚ}
    (model : M.ToyModelIPlus orientation U D rho delta) (hpos : 0 < rho) :
    ∃ steps fin, M.ToyMainRun .modelIPlus U D (M.toyX orientation U D)
      M.toyMainInitial steps fin ∧ fin.up.remaining = ∅ := by
  have hU : U.Nonempty := by
    obtain ⟨n⟩ := model.1.upperTree.connected.nonempty
    exact ⟨n.1, n.2⟩
  exact M.toyMain_modelIPlus_exists_complete_run hpath hacyclic model.1.cMolecule
    model.1.noTwoOvSegments htop hbottom model.2.1 model.1.disjoint rfl model.1.noReverseParent
    model.1.lowerTree.isAcyclic model.1.cover hU (model.1.preconnected (model.cross_nonempty hpos))
    (M.toyPlusStateInvariant_initial hpath hacyclic htop hbottom model.1.full U _)
    (M.toyMainLowerInvariant_initial hpath hacyclic htop hbottom model.1.full D)
    (by simp [ToyMainControlInvariant, toyMainInitial, initialUpState])

end Boltzmann.Molecule.RawIncidence
