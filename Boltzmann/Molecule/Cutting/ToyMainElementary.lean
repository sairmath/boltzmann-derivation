module

public import Boltzmann.Molecule.Cutting.ToyMainMono
public import Boltzmann.Molecule.Cutting.ToyMainCount

/-!
# Elementary outputs of toy model I

Locked source: arXiv:2408.07818v3, Proposition 11.7, printed pages 104--107.
Every output below is an entry in the actual ordered refinement list. The
singleton degree-two case retains the required same-side fixed-end condition.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

attribute [local instance] Classical.propDecidable

/-- A surviving C-atom with no top fixed end cuts into an elementary
singleton, including the fixed-end side condition in the degree-two case. -/
theorem toy_singleton_elementary_noTop (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hC : M.IsCMolecule) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) {S E : Finset M.Atom}
    (hnoTop : M.NoCTopFixedEndIn S E) {n : M.Atom} (hnE : n ∈ E) (hnS : n ∈ S) :
    M.PieceIsElementary S {n} := by
  have hlow := M.toy_two_le_degree_noTop_at hC htop hnoTop hnE
  have hsum := M.degreeIn_add_card_fixedPortsIn htop hbottom S n
  by_cases h2 : M.degreeIn S n = 2
  · apply M.pieceIsElementary_of_pieceIsTwo
    refine ⟨n, rfl, M.pieceIsTwoAt_of_degreeIn_two hpath hacyclic
      (M.isRegular_of_isCMolecule hC) hnS h2 ?_⟩
    intro _
    refine ⟨.bottom, ?_⟩
    intro p hpn hfix
    cases hside : M.portSide p with
    | bottom => rfl
    | top => exact False.elim (hnoTop p (hpn ▸ hnE) (hC _) hside hfix)
  · by_cases h3 : M.degreeIn S n = 3
    · exact M.pieceIsElementary_of_pieceIsThree
        (M.pieceIsThree_of_degreeIn_eq_three hpath (M.isRegular_of_isCMolecule hC) h3)
    · exact M.pieceIsElementary_of_pieceIsFour
        (M.pieceIsFour_of_degreeIn_eq_four hpath (M.isRegular_of_isCMolecule hC) (by omega))

/-- Every actual ordered output of one model-I operation is elementary. -/
theorem ToyMainStep.refinement_elementary_modelI {M : RawIncidence}
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hC : M.IsCMolecule) (h104 : M.NoTwoOvSegments)
    (htop : M.AtomsHaveTwoTopPorts) (hbottom : M.AtomsHaveTwoBottomPorts)
    {U D X : Finset M.Atom} {st st' : ToyMainState M} {op : ToyMainAction M}
    (step : M.ToyMainStep .modelI U D X st op st') (hdis : Disjoint U D)
    (hreverse : ∀ d ∈ D, ∀ u ∈ U, ¬ M.Parent d u)
    (hf : st.up.focus ⊆ st.up.remaining ∩ U)
    (hnoTop : M.NoCTopFixedEndIn st.up.remaining (st.up.remaining ∩ U)) :
    ∀ entry ∈ op.entries st.up, M.PieceIsElementary entry.1.remaining entry.2 := by
  have hupper3 {n m : M.Atom} (heq : op = .upperPair n m) :
      M.degreeIn st.up.remaining n = 3 :=
    (heq ▸ step).upperPair_degree_modelI hpath hacyclic hC htop hbottom hreverse hf hnoTop
  have ne {n m : M.Atom} (hn : n ∈ st.up.focus) (hm : m ∈ st.up.remaining ∩ D) : n ≠ m := by
    intro heq
    exact Finset.disjoint_left.mp hdis (Finset.mem_inter.mp (hf hn)).2
      (heq ▸ (Finset.mem_inter.mp hm).2)
  cases step with
  | chooseI | resumeUpper | nextAnchor | beginFinalLower =>
      simp [ToyMainAction.entries, ToyMainAction.refinement, toyRefinementEntries]
  | cutTwoPlus hkind => cases hkind
  | choosePlus hkind => cases hkind
  | choosePlusAny hkind => cases hkind
  | upperSingle _ hn _ =>
      simpa [ToyMainAction.entries, ToyMainAction.refinement, toyRefinementEntries] using
        M.toy_singleton_elementary_noTop hpath hacyclic hC htop hbottom hnoTop
          (hf hn.1) (Finset.mem_inter.mp (hf hn.1)).1
  | upperPair _ hn hm hadj h3 _ =>
      have hs := M.toy_pieceIsThirtyThree_of_adjacent hpath hacyclic hC
        (Finset.mem_inter.mp (hf hn.1)).1 (Finset.mem_inter.mp hm).1
        (ne hn.1 hm) hadj (hupper3 rfl) h3
      simpa [ToyMainAction.entries, ToyMainAction.refinement, toyRefinementEntries] using
        M.pieceIsElementary_of_pieceIsThirtyThree hs
  | upperSplitPair _ hn hm hadj h3 h4 =>
      have hs := M.toy_upperSplitPair_shapes hpath hacyclic hC h104
        (Finset.mem_inter.mp (hf hn.1)).1 (Finset.mem_inter.mp hm).1
        (ne hn.1 hm) hadj h4 h3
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

/-- Elementarity holds for every actual refined output along a model-I
execution, with upper monotonicity proved across all intervening lower cuts. -/
theorem ToyMainRun.modelI_refinement_elementary {M : RawIncidence}
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hC : M.IsCMolecule) (h104 : M.NoTwoOvSegments)
    (htop : M.AtomsHaveTwoTopPorts) (hbottom : M.AtomsHaveTwoBottomPorts)
    {U D X : Finset M.Atom} {st fin : ToyMainState M}
    {steps : List (ToyMainState M × ToyMainAction M)}
    (run : M.ToyMainRun .modelI U D X st steps fin) (hdis : Disjoint U D)
    (hreverse : ∀ d ∈ D, ∀ u ∈ U, ¬ M.Parent d u)
    (hf : st.up.focus ⊆ st.up.remaining ∩ U)
    (hlow : ∀ n ∈ st.up.focus, M.IsLowestIn (st.up.remaining ∩ U) n)
    (hnoTop : M.NoCTopFixedEndIn st.up.remaining (st.up.remaining ∩ U)) :
    ∀ entry ∈ toyMainEntries steps, M.PieceIsElementary entry.1.remaining entry.2 := by
  induction run with
  | nil => simp [toyMainEntries]
  | cons hstep _ ih =>
      intro entry hentry
      simp only [toyMainEntries, List.flatMap_cons, List.mem_append] at hentry
      rcases hentry with hhead | htail
      · exact hstep.refinement_elementary_modelI hpath hacyclic hC h104 htop hbottom
          hdis hreverse hf hnoTop entry hhead
      · exact ih (hstep.focus_subset hdis hf) (hstep.lowest_modelI hdis hf hlow)
          (hstep.noTop_modelI hpath hacyclic hC hreverse hlow hnoTop) entry htail

/-- A full source has no initial top fixed ends on any displayed carrier. -/
theorem toy_full_initial_noTop (M : RawIncidence) (hfull : M.IsFull) (E : Finset M.Atom) :
    M.NoCTopFixedEndIn Finset.univ E := by
  intro p _ _ _
  rw [M.portForm_univ p]
  exact M.isFull_iff_no_fixedEnd.mp hfull (M.portEdge p)

/-- Proposition 11.7's elementarity conclusion on the complete ordered
output carrier (and equally on every partial run). -/
theorem toyModelI_refinement_elementary (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (htop : M.AtomsHaveTwoTopPorts) (hbottom : M.AtomsHaveTwoBottomPorts)
    {orientation : M.BondOrientationWellFormed} {U D : Finset M.Atom} {rho : ℕ}
    (h : M.ToyModelI orientation U D rho) {fin : ToyMainState M}
    {steps : List (ToyMainState M × ToyMainAction M)}
    (run : M.ToyMainRun .modelI U D (M.toyX orientation U D) M.toyMainInitial steps fin) :
    ∀ entry ∈ toyMainEntries steps, M.PieceIsElementary entry.1.remaining entry.2 := by
  apply run.modelI_refinement_elementary hpath hacyclic h.1.cMolecule h.1.noTwoOvSegments
    htop hbottom h.1.disjoint h.1.noReverseParent
  · simp [toyMainInitial, initialUpState]
  · simp [toyMainInitial, initialUpState]
  · exact M.toy_full_initial_noTop h.1.full _

end Boltzmann.Molecule.RawIncidence
