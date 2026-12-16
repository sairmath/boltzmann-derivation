module

public import Boltzmann.Molecule.Cutting.ToyPlusMono
public import Boltzmann.Molecule.Cutting.ToyMainElementary

/-!
# Proposition 11.14: actual elementary outputs of model I plus

Locked source: arXiv:2408.07818v3, printed pages 112--113. The initial
MONO and lower-state invariants are proved from the source structure, then
applied to the actual ordered refinements of the recorded execution.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

attribute [local instance] Classical.propDecidable

/-- Two nonfixed bottom ports give the local degree-two lower bound. -/
theorem toy_two_le_degree_noBottom_at (M : RawIncidence)
    (hC : M.IsCMolecule) (hbottom : M.AtomsHaveTwoBottomPorts)
    {S E : Finset M.Atom} (hnoBottom : M.NoCBottomFixedEndIn S E)
    {n : M.Atom} (hn : n ∈ E) : 2 ≤ M.degreeIn S n := by
  have hsub : M.bottomPortsAt n ⊆ M.nonFixedPortsIn S n := by
    intro p hp
    obtain ⟨hpn, hside⟩ := (M.mem_bottomPortsAt n p).mp hp
    exact (M.mem_nonFixedPortsIn S n p).mpr
      ⟨hpn, hnoBottom p (hpn ▸ hn) (hC _) hside⟩
  have hc := Finset.card_le_card hsub
  change 2 ≤ (M.nonFixedPortsIn S n).card
  simpa only [M.card_bottomPortsAt hbottom n] using hc

/-- A no-bottom-fixed-end singleton is elementary; a degree-two singleton
retains two same-side fixed ends, as required by the existing definition. -/
theorem toy_singleton_elementary_noBottom (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hC : M.IsCMolecule) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) {S E : Finset M.Atom}
    (hnoBottom : M.NoCBottomFixedEndIn S E) {n : M.Atom} (hnE : n ∈ E) (hnS : n ∈ S) :
    M.PieceIsElementary S {n} := by
  have hlow := M.toy_two_le_degree_noBottom_at hC hbottom hnoBottom hnE
  have hsum := M.degreeIn_add_card_fixedPortsIn htop hbottom S n
  by_cases h2 : M.degreeIn S n = 2
  · apply M.pieceIsElementary_of_pieceIsTwo
    refine ⟨n, rfl, M.pieceIsTwoAt_of_degreeIn_two hpath hacyclic
      (M.isRegular_of_isCMolecule hC) hnS h2 ?_⟩
    intro _
    refine ⟨.top, ?_⟩
    intro p hpn hfix
    cases hside : M.portSide p with
    | top => rfl
    | bottom => exact False.elim (hnoBottom p (hpn ▸ hnE) (hC _) hside hfix)
  · by_cases h3 : M.degreeIn S n = 3
    · exact M.pieceIsElementary_of_pieceIsThree
        (M.pieceIsThree_of_degreeIn_eq_three hpath (M.isRegular_of_isCMolecule hC) h3)
    · exact M.pieceIsElementary_of_pieceIsFour
        (M.pieceIsFour_of_degreeIn_eq_four hpath (M.isRegular_of_isCMolecule hC) (by omega))

/-- The two literal MONO regions cover every surviving upper atom. -/
theorem ToyPlusStateInvariant.singleton_elementary {M : RawIncidence}
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hC : M.IsCMolecule) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts)
    {U X : Finset M.Atom} {st : UpState M}
    (h : M.ToyPlusStateInvariant U X st) {n : M.Atom} (hn : n ∈ st.remaining ∩ U) :
    M.PieceIsElementary st.remaining {n} := by
  by_cases hs : n ∈ st.focus \ st.anchor
  · exact M.toy_singleton_elementary_noBottom hpath hacyclic hC htop hbottom
      h.noBottom hs (Finset.mem_inter.mp hn).1
  · exact M.toy_singleton_elementary_noTop hpath hacyclic hC htop hbottom
      h.noTop (Finset.mem_sdiff.mpr ⟨hn, hs⟩) (Finset.mem_inter.mp hn).1

/-- An upper atom paired with a lower neighbor cannot be a strict focused
atom: strict focus was proved disjoint from the original cross-bond set `X`. -/
theorem ToyPlusStateInvariant.cross_pair_not_strict {M : RawIncidence}
    (orientation : M.BondOrientationWellFormed) {U D X : Finset M.Atom}
    (hX : X = M.toyX orientation U D)
    (hreverse : ∀ d ∈ D, ∀ u ∈ U, ¬ M.Parent d u)
    {st : UpState M} (h : M.ToyPlusStateInvariant U X st)
    {n m : M.Atom} (hn : n ∈ st.focus) (hm : m ∈ D) (hadj : M.BondAdjacent n m) :
    n ∉ st.focus \ st.anchor := by
  intro hstrict
  have hnotX : n ∉ M.toyX orientation U D := by
    rw [← hX]
    exact h.outside_X n hstrict
  exact M.toy_no_lower_neighbor_of_not_mem_X orientation hreverse
    (Finset.mem_inter.mp (h.focus_subset hn)).2 hm hnotX hadj

/-- In an actual unsplit cross pair of model I plus, the upper atom has
exactly degree three. Its lower bond provides the third nonfixed port. -/
theorem ToyMainStep.upperPair_degree_modelIPlus {M : RawIncidence}
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hC : M.IsCMolecule) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts)
    (orientation : M.BondOrientationWellFormed) {U D X : Finset M.Atom}
    (hX : X = M.toyX orientation U D)
    (hreverse : ∀ d ∈ D, ∀ u ∈ U, ¬ M.Parent d u)
    {st st' : ToyMainState M} {n m : M.Atom}
    (step : M.ToyMainStep .modelIPlus U D X st (.upperPair n m) st')
    (h : M.ToyPlusStateInvariant U X st.up) : M.degreeIn st.up.remaining n = 3 := by
  cases step with
  | upperPair _ hn hm hadj _ hn4 =>
      have hnSU := h.focus_subset hn.1
      have hnot := h.cross_pair_not_strict orientation hX hreverse hn.1 (Finset.mem_inter.mp hm).2 hadj
      have hparent := M.toy_parent_of_upper_lower_adjacent hreverse
        (Finset.mem_inter.mp hnSU).2 (Finset.mem_inter.mp hm).2 hadj
      have hthree := M.toy_three_le_degree_noTop_live_child hpath hacyclic hC htop
        h.noTop (Finset.mem_sdiff.mpr ⟨hnSU, hnot⟩)
        (Finset.mem_inter.mp hnSU).1 (Finset.mem_inter.mp hm).1 hparent
      have hfour := M.degreeIn_add_card_fixedPortsIn htop hbottom st.up.remaining n
      omega

/-- Every ordered output of one actual model-I-plus step is elementary. -/
theorem ToyMainStep.refinement_elementary_modelIPlus {M : RawIncidence}
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hC : M.IsCMolecule) (h104 : M.NoTwoOvSegments)
    (htop : M.AtomsHaveTwoTopPorts) (hbottom : M.AtomsHaveTwoBottomPorts)
    (orientation : M.BondOrientationWellFormed) {U D X : Finset M.Atom}
    (hdis : Disjoint U D) (hX : X = M.toyX orientation U D)
    (hreverse : ∀ d ∈ D, ∀ u ∈ U, ¬ M.Parent d u)
    {st st' : ToyMainState M} {op : ToyMainAction M}
    (step : M.ToyMainStep .modelIPlus U D X st op st')
    (h : M.ToyPlusStateInvariant U X st.up) :
    ∀ entry ∈ op.entries st.up, M.PieceIsElementary entry.1.remaining entry.2 := by
  have hupper3 {n m : M.Atom} (heq : op = .upperPair n m) :
      M.degreeIn st.up.remaining n = 3 :=
    (heq ▸ step).upperPair_degree_modelIPlus hpath hacyclic hC htop hbottom orientation hX hreverse h
  have ne {n m : M.Atom} (hn : n ∈ st.up.focus) (hm : m ∈ st.up.remaining ∩ D) : n ≠ m := by
    intro heq
    exact Finset.disjoint_left.mp hdis (Finset.mem_inter.mp (h.focus_subset hn)).2
      (heq ▸ (Finset.mem_inter.mp hm).2)
  cases step with
  | chooseI hk => cases hk
  | choosePlus | choosePlusAny | resumeUpper | nextAnchor | beginFinalLower =>
      simp [ToyMainAction.entries, ToyMainAction.refinement, toyRefinementEntries]
  | cutTwoPlus _ _ _ hn _ =>
      simpa [ToyMainAction.entries, ToyMainAction.refinement, toyRefinementEntries] using
        h.singleton_elementary hpath hacyclic hC htop hbottom hn
  | upperSingle _ hn _ =>
      simpa [ToyMainAction.entries, ToyMainAction.refinement, toyRefinementEntries] using
        h.singleton_elementary hpath hacyclic hC htop hbottom (h.focus_subset hn.1)
  | upperPair _ hn hm hadj hm3 _ =>
      have hs := M.toy_pieceIsThirtyThree_of_adjacent hpath hacyclic hC
        (Finset.mem_inter.mp (h.focus_subset hn.1)).1 (Finset.mem_inter.mp hm).1
        (ne hn.1 hm) hadj (hupper3 rfl) hm3
      simpa [ToyMainAction.entries, ToyMainAction.refinement, toyRefinementEntries] using
        M.pieceIsElementary_of_pieceIsThirtyThree hs
  | upperSplitPair _ hn hm hadj hm3 hn4 =>
      have hs := M.toy_upperSplitPair_shapes hpath hacyclic hC h104
        (Finset.mem_inter.mp (h.focus_subset hn.1)).1 (Finset.mem_inter.mp hm).1
        (ne hn.1 hm) hadj hn4 hm3
      simpa [ToyMainAction.entries, ToyMainAction.refinement, toyRefinementEntries,
        Finset.sdiff_singleton_eq_erase] using
        And.intro (M.pieceIsElementary_of_pieceIsThree hs.1) (M.pieceIsElementary_of_pieceIsThree hs.2)
  | @greedy action _ hop =>
      cases action with
      | pair r s =>
          simpa [ToyMainAction.entries, ToyMainAction.refinement, ToyGreedyAction.refinement,
            toyRefinementEntries] using
            M.pieceIsElementary_of_pieceIsThirtyThree (M.toy_greedyPair_shape hpath hacyclic hC hop)
      | triple r s t =>
          have hs := M.toy_greedyTriple_refinement_shape hpath hacyclic hC h104 hop
          simpa [ToyMainAction.entries, ToyMainAction.refinement, ToyGreedyAction.refinement,
            toyRefinementEntries, Finset.sdiff_singleton_eq_erase] using
            And.intro (M.pieceIsElementary_of_pieceIsThree hs.1)
              (M.pieceIsElementary_of_pieceIsThirtyThree hs.2)
  | finalLowerSingle _ _ _ _ _ h3 =>
      simpa [ToyMainAction.entries, ToyMainAction.refinement, toyRefinementEntries] using
        M.pieceIsElementary_of_pieceIsThree
          (M.pieceIsThree_of_degreeIn_eq_three hpath (M.isRegular_of_isCMolecule hC) h3)

/-- The source model proves both state invariants at every recorded entry;
neither a MONO result nor a lower-properness result is an extra input. -/
theorem toyModelIPlus_state_entries (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (htop : M.AtomsHaveTwoTopPorts) (hbottom : M.AtomsHaveTwoBottomPorts)
    {orientation : M.BondOrientationWellFormed} {U D : Finset M.Atom} {rho : ℕ} {delta : ℚ}
    (model : M.ToyModelIPlus orientation U D rho delta)
    {fin : ToyMainState M} {steps : List (ToyMainState M × ToyMainAction M)}
    (run : M.ToyMainRun .modelIPlus U D (M.toyX orientation U D) M.toyMainInitial steps fin) :
    ∀ entry ∈ steps, M.ToyPlusStateInvariant U (M.toyX orientation U D) entry.1.up ∧
      M.ToyMainLowerInvariant D entry.1 := by
  exact run.modelIPlus_state_entries hpath hacyclic model.1.cMolecule model.1.noTwoOvSegments
    htop hbottom model.2.1 model.1.disjoint rfl model.1.noReverseParent model.1.lowerTree.2
    (M.toyPlusStateInvariant_initial hpath hacyclic htop hbottom model.1.full U _)
    (M.toyMainLowerInvariant_initial hpath hacyclic htop hbottom model.1.full D)

/-- Proposition 11.14's elementarity conclusion on the entire actual output
list, with every source structural dependency retained explicitly. -/
theorem toyModelIPlus_refinement_elementary (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (htop : M.AtomsHaveTwoTopPorts) (hbottom : M.AtomsHaveTwoBottomPorts)
    {orientation : M.BondOrientationWellFormed} {U D : Finset M.Atom} {rho : ℕ} {delta : ℚ}
    (model : M.ToyModelIPlus orientation U D rho delta)
    {fin : ToyMainState M} {steps : List (ToyMainState M × ToyMainAction M)}
    (run : M.ToyMainRun .modelIPlus U D (M.toyX orientation U D) M.toyMainInitial steps fin) :
    ∀ entry ∈ toyMainEntries steps, M.PieceIsElementary entry.1.remaining entry.2 := by
  intro entry hentry
  obtain ⟨outer, houter, hinner⟩ := List.mem_flatMap.mp hentry
  obtain ⟨next, hstep⟩ := run.entry_step outer houter
  have hinv := M.toyModelIPlus_state_entries hpath hacyclic htop hbottom model run outer houter
  exact hstep.refinement_elementary_modelIPlus hpath hacyclic model.1.cMolecule
    model.1.noTwoOvSegments htop hbottom orientation model.1.disjoint rfl
    model.1.noReverseParent hinv.1 entry hinner

/-- The actual model-I-plus output counts satisfy the shared exact refinement
accounting, now with the upper-pair degree premise discharged by MONO. -/
theorem toyModelIPlus_refinement_counts (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (htop : M.AtomsHaveTwoTopPorts) (hbottom : M.AtomsHaveTwoBottomPorts)
    {orientation : M.BondOrientationWellFormed} {U D : Finset M.Atom} {rho : ℕ} {delta : ℚ}
    (model : M.ToyModelIPlus orientation U D rho delta)
    {fin : ToyMainState M} {steps : List (ToyMainState M × ToyMainAction M)}
    (run : M.ToyMainRun .modelIPlus U D (M.toyX orientation U D) M.toyMainInitial steps fin) :
    M.toyUpCount M.PieceIsThirtyThree (toyMainEntries steps) =
      (steps.filter fun entry => entry.2.isPairOrGreedy).length ∧
    M.toyUpCount M.PieceIsFour (toyMainEntries steps) =
      (steps.filter fun entry => entry.2.isFourEvent entry.1.up).length := by
  apply run.refinement_counts hpath hacyclic model.1.cMolecule model.1.noTwoOvSegments model.1.disjoint
  · simp [toyMainInitial, initialUpState]
  · intro entry hentry n m heq
    obtain ⟨next, hstep⟩ := run.entry_step entry hentry
    have hmono := (M.toyModelIPlus_state_entries hpath hacyclic htop hbottom model run entry hentry).1
    exact (heq ▸ hstep).upperPair_degree_modelIPlus hpath hacyclic model.1.cMolecule htop hbottom
      orientation rfl model.1.noReverseParent hmono

end Boltzmann.Molecule.RawIncidence
