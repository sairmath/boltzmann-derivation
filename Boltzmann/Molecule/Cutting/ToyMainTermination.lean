module

public import Boltzmann.Molecule.Cutting.ToyMainMono
public import Boltzmann.Molecule.Cutting.ToyMainLower

/-!
# Termination of the model-I state machine

Locked source: arXiv:2408.07818v3, Definition 11.4 and Proposition 11.7.
The final lower sweep cannot get stuck: if any lower atoms survive after the
upper layer is removed, connectedness of the original molecule gives an
actual cut boundary, whose surviving endpoint has degree three.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

attribute [local instance] Classical.propDecidable

/-- The control stages agree with whether an upper focus is active. -/
def ToyMainControlInvariant (M : RawIncidence) (st : ToyMainState M) : Prop :=
  (st.stage = .upper → st.up.focus.Nonempty) ∧
    (st.stage = .select → st.up.focus = ∅)

/-- Actual model-I transitions preserve the control-stage invariant. -/
theorem ToyMainStep.control_modelI {M : RawIncidence}
    {U D X : Finset M.Atom} {st st' : ToyMainState M} {op : ToyMainAction M}
    (step : M.ToyMainStep .modelI U D X st op st') : M.ToyMainControlInvariant st' := by
  cases step with
  | chooseI => simp [ToyMainControlInvariant]
  | cutTwoPlus hkind => cases hkind
  | choosePlus hkind => cases hkind
  | choosePlusAny hkind => cases hkind
  | upperSingle | upperPair | upperSplitPair | greedy | beginFinalLower | finalLowerSingle =>
      simp [ToyMainControlInvariant]
  | resumeUpper _ hne _ => simpa [ToyMainControlInvariant] using hne
  | nextAnchor => simp [ToyMainControlInvariant]

/-- A proper nonempty remaining lower state contains a degree-three atom
once a nonempty upper layer has been removed. -/
theorem toy_final_lower_has_three (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hC : M.IsCMolecule) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts)
    {U D S : Finset M.Atom} (hcover : U ∪ D = Finset.univ) (hU : U.Nonempty)
    (hconn : (M.bondSimpleGraph Finset.univ).Preconnected)
    (hS : S.Nonempty) (hSU : S ∩ U = ∅)
    (hdeg : ∀ n ∈ S ∩ D, M.degreeIn S n = 3 ∨ M.degreeIn S n = 4) :
    ∃ n ∈ S ∩ D, M.degreeIn S n = 3 := by
  obtain ⟨a, ha⟩ := hS
  obtain ⟨b, hbU⟩ := hU
  have hb : b ∉ S := by
    intro hbS
    have hmem := Finset.mem_inter.mpr ⟨hbS, hbU⟩
    rw [hSU] at hmem
    exact Finset.notMem_empty _ hmem
  obtain ⟨q, hqS, c, hc, hqc⟩ := M.toy_exists_boundary hconn ha hb
  have hqD : q ∈ D := by
    have hqUD : q ∈ U ∪ D := hcover ▸ Finset.mem_univ q
    rcases Finset.mem_union.mp hqUD with hqU | hqD
    · have hmem := Finset.mem_inter.mpr ⟨hqS, hqU⟩
      rw [hSU] at hmem
      exact False.elim (Finset.notMem_empty _ hmem)
    · exact hqD
  have hqSD := Finset.mem_inter.mpr ⟨hqS, hqD⟩
  have hle := M.toy_degree_le_three_of_cut_neighbor hpath hacyclic hC htop hbottom
    hqS hc hqc.symm
  have hd := hdeg q hqSD
  exact ⟨q, hqSD, by omega⟩

/-- Every nonterminal model-I state reached with the lower and control
invariants admits an actual next legal transition. -/
theorem toyMain_modelI_progress (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hC : M.IsCMolecule) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts)
    {U D X : Finset M.Atom} (hcover : U ∪ D = Finset.univ) (hU : U.Nonempty)
    (hconn : (M.bondSimpleGraph Finset.univ).Preconnected)
    {st : ToyMainState M} (hcontrol : M.ToyMainControlInvariant st)
    (hlower : M.ToyMainLowerInvariant D st) (hS : st.up.remaining.Nonempty) :
    ∃ op next, M.ToyMainStep .modelI U D X st op next := by
  obtain ⟨⟨R, hnear⟩, _⟩ := hlower
  cases hs : st.stage with
  | select =>
      have hf := hcontrol.2 hs
      by_cases hSU : (st.up.remaining ∩ U).Nonempty
      · obtain ⟨n, hn⟩ := M.exists_isLowestIn hacyclic hSU
        exact ⟨_, _, .chooseI rfl hs hf hn⟩
      · exact ⟨_, _, .beginFinalLower hs hf (Finset.not_nonempty_iff_eq_empty.mp hSU)⟩
  | upper =>
      obtain ⟨n, hn⟩ := M.exists_isHighestIn hacyclic (hcontrol.1 hs)
      by_cases hpartner : M.ToyLowerThreeNeighbor st.up.remaining D n
      · obtain ⟨m, hm, hadj, h3⟩ := hpartner
        by_cases h4 : M.degreeIn st.up.remaining n = 4
        · exact ⟨_, _, .upperSplitPair hs hn hm hadj h3 h4⟩
        · exact ⟨_, _, .upperPair hs hn hm hadj h3 h4⟩
      · exact ⟨_, _, .upperSingle hs hn hpartner⟩
  | normalize =>
      by_cases hp : M.ToyProper st.up.remaining (st.up.remaining ∩ D)
      · by_cases hf : st.up.focus.Nonempty
        · exact ⟨_, _, .resumeUpper hs hf hp⟩
        · have hf0 := Finset.not_nonempty_iff_eq_empty.mp hf
          by_cases hSU : (st.up.remaining ∩ U).Nonempty
          · exact ⟨_, _, .nextAnchor hs hf0 hSU hp⟩
          · have hSU0 := Finset.not_nonempty_iff_eq_empty.mp hSU
            obtain ⟨n, hn, h3⟩ := M.toy_final_lower_has_three hpath hacyclic hC htop hbottom
              hcover hU hconn hS hSU0 (fun n hn => hnear.degree_three_or_four hn)
            exact ⟨_, _, .finalLowerSingle hs hf0 hSU0 hp hn h3⟩
      · obtain ⟨op, hop⟩ := M.toy_greedy_exists_of_not_proper hacyclic
          Finset.inter_subset_left (fun n hn => hnear.degree_three_or_four hn) hp
        have hop' : op.Legal st.up.remaining D := by
          cases op <;> simpa [ToyGreedyAction.Legal, ToyGreedyPair, ToyGreedyTriple,
            Finset.inter_assoc] using hop
        exact ⟨_, _, .greedy hs hop'⟩

/-- A bounded control weight makes all bookkeeping steps decrease without
changing the atom count. The final lower sweep has its own zero weight. -/
noncomputable def toyMainMeasure (M : RawIncidence) (U : Finset M.Atom)
    (st : ToyMainState M) : ℕ :=
  3 * st.up.remaining.card + match st.stage with
  | .select => 1
  | .upper => 0
  | .normalize => if st.up.remaining ∩ U = ∅ then 0 else 2

/-- Every legal model-I step strictly decreases the bounded atom/control
measure, including transitions that only change the current stage. -/
theorem ToyMainStep.measure_lt_modelI {M : RawIncidence}
    {U D X : Finset M.Atom} {st st' : ToyMainState M} {op : ToyMainAction M}
    (step : M.ToyMainStep .modelI U D X st op st')
    (hf : st.up.focus ⊆ st.up.remaining ∩ U) :
    M.toyMainMeasure U st' < M.toyMainMeasure U st := by
  have bounds (q : ToyMainState M) :
      3 * q.up.remaining.card ≤ M.toyMainMeasure U q ∧
      M.toyMainMeasure U q ≤ 3 * q.up.remaining.card + 2 := by
    unfold toyMainMeasure
    split
    · omega
    · omega
    · split_ifs <;> omega
  by_cases hne : op.atoms.Nonempty
  · have hsub := step.atoms_subset hf
    have hlt : (st.up.remaining \ op.atoms).card < st.up.remaining.card := by
      apply Finset.card_lt_card
      apply Finset.ssubset_iff_of_subset Finset.sdiff_subset |>.mpr
      obtain ⟨a, ha⟩ := hne
      exact ⟨a, hsub ha, fun hn => (Finset.mem_sdiff.mp hn).2 ha⟩
    rw [← step.remaining_eq] at hlt
    have hb := bounds st
    have hb' := bounds st'
    omega
  · have hop : op = .bookkeeping := by
      cases op with
      | bookkeeping => rfl
      | lowerGreedy action => cases action <;> simp [ToyMainAction.atoms, ToyGreedyAction.atoms] at hne
      | upperSingle | upperPair | upperSplitPair | lowerSingle =>
          simp [ToyMainAction.atoms] at hne
    subst op
    cases step with
    | chooseI _ hs _ _ => simp [toyMainMeasure, hs]
    | choosePlus hkind => cases hkind
    | choosePlusAny hkind => cases hkind
    | resumeUpper hs hfocus _ =>
        have hnot := Finset.nonempty_iff_ne_empty.mp (hfocus.mono hf)
        simp [toyMainMeasure, hs, hnot]
    | nextAnchor hs _ hSU _ =>
        have hnot := Finset.nonempty_iff_ne_empty.mp hSU
        simp [toyMainMeasure, hs, hnot]
    | beginFinalLower hs _ hSU => simp [toyMainMeasure, hs, hSU]


/-- The actual model-I state machine has a finite complete execution from
any state satisfying the proved carrier, lower, and control invariants. -/
theorem toyMain_modelI_exists_complete_run (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hC : M.IsCMolecule) (h104 : M.NoTwoOvSegments)
    (htop : M.AtomsHaveTwoTopPorts) (hbottom : M.AtomsHaveTwoBottomPorts)
    {orientation : M.BondOrientationWellFormed} {U D X : Finset M.Atom}
    (hcross : M.ToyAtMostOneCross orientation U D) (hdis : Disjoint U D)
    (hreverse : ∀ d ∈ D, ∀ u ∈ U, ¬ M.Parent d u)
    (hforest : (M.bondSimpleGraph D).IsAcyclic)
    (hcover : U ∪ D = Finset.univ) (hU : U.Nonempty)
    (hconn : (M.bondSimpleGraph Finset.univ).Preconnected)
    {st : ToyMainState M} (hf : st.up.focus ⊆ st.up.remaining ∩ U)
    (hlower : M.ToyMainLowerInvariant D st) (hcontrol : M.ToyMainControlInvariant st) :
    ∃ steps fin, M.ToyMainRun .modelI U D X st steps fin ∧ fin.up.remaining = ∅ := by
  by_cases he : st.up.remaining = ∅
  · exact ⟨[], st, .nil st, he⟩
  obtain ⟨op, next, step⟩ := M.toyMain_modelI_progress (X := X) hpath hacyclic hC htop hbottom
    hcover hU hconn hcontrol hlower (Finset.nonempty_iff_ne_empty.mpr he)
  have hlt := step.measure_lt_modelI hf
  obtain ⟨steps, fin, run, hfin⟩ := M.toyMain_modelI_exists_complete_run
    hpath hacyclic hC h104 htop hbottom hcross hdis hreverse hforest hcover hU hconn
    (step.focus_subset hdis hf)
    (step.lower_modelI hpath hacyclic hC h104 hcross hdis hreverse hforest hf hlower)
    step.control_modelI
  exact ⟨(st, op) :: steps, fin, .cons step run, hfin⟩
termination_by M.toyMainMeasure U st

/-- A two-layer source is connected whenever it has an actual cross bond.
The proof joins the two original tree carriers at that bond. -/
theorem ToyTwoLayerStructure.preconnected {M : RawIncidence}
    {orientation : M.BondOrientationWellFormed} {U D : Finset M.Atom} {rho : ℕ}
    (h : M.ToyTwoLayerStructure orientation U D rho)
    (hcross : (M.toyCrossBonds orientation U D).Nonempty) :
    (M.bondSimpleGraph Finset.univ).Preconnected := by
  obtain ⟨e, he⟩ := hcross
  obtain ⟨hp, hc⟩ := (M.mem_toyCrossBonds orientation U D e).mp he
  have hconn := M.toy_union_preconnected_of_bond h.upperTree.connected.preconnected
    h.lowerTree.connected.preconnected hp hc (Or.inl ⟨e.1, orientation.parentVia_endpoints e⟩)
  rwa [h.cover] at hconn

/-- A model-I source has a cross bond because its upper tree is nonempty
and each upper atom has exactly one such bond. -/
theorem ToyModelI.cross_nonempty {M : RawIncidence}
    {orientation : M.BondOrientationWellFormed} {U D : Finset M.Atom} {rho : ℕ}
    (h : M.ToyModelI orientation U D rho) :
    (M.toyCrossBonds orientation U D).Nonempty := by
  obtain ⟨n⟩ := h.1.upperTree.connected.nonempty
  have hone := h.2 n.1 n.2
  obtain ⟨e, he⟩ := Finset.card_pos.mp (show 0 < (M.toyCrossAt orientation U D n.1).card by omega)
  exact ⟨e, ((M.mem_toyCrossAt orientation U D n.1 e).mp he).1⟩

/-- Definition 11.4 has a complete finite run on each original toy model I.
No termination or output-count conclusion is a premise. -/
theorem toyModelI_exists_complete_run (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (htop : M.AtomsHaveTwoTopPorts) (hbottom : M.AtomsHaveTwoBottomPorts)
    {orientation : M.BondOrientationWellFormed} {U D : Finset M.Atom} {rho : ℕ}
    (h : M.ToyModelI orientation U D rho) :
    ∃ steps fin, M.ToyMainRun .modelI U D (M.toyX orientation U D)
      M.toyMainInitial steps fin ∧ fin.up.remaining = ∅ := by
  have hU : U.Nonempty := by
    obtain ⟨n⟩ := h.1.upperTree.connected.nonempty
    exact ⟨n.1, n.2⟩
  exact M.toyMain_modelI_exists_complete_run hpath hacyclic h.1.cMolecule h.1.noTwoOvSegments
    htop hbottom (fun n hn => le_of_eq (h.2 n hn)) h.1.disjoint h.1.noReverseParent
    h.1.lowerTree.isAcyclic h.1.cover hU (h.1.preconnected h.cross_nonempty)
    (by simp [toyMainInitial, initialUpState])
    (M.toyMainLowerInvariant_initial hpath hacyclic htop hbottom h.1.full D)
    (by simp [ToyMainControlInvariant, toyMainInitial, initialUpState])

end Boltzmann.Molecule.RawIncidence
