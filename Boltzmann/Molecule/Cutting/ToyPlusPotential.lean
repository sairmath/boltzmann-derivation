module

public import Boltzmann.Molecule.Cutting.ToyPlusTermination
public import Boltzmann.Molecule.Cutting.ToyMainPotential

/-!
# The exact lower potential in model I plus

Locked source: arXiv:2408.07818v3, Proposition 11.14, proof part 4.
Equation (11.4) survives unchanged: the extra degree-two priority cut has
no live lower neighbor, so its actual lower potential change is zero.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

attribute [local instance] Classical.propDecidable

/-- The additional degree-two priority cut has no surviving lower neighbor. -/
theorem ToyPlusStateInvariant.degreeTwo_no_lower_neighbor {M : RawIncidence}
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hC : M.IsCMolecule) (htop : M.AtomsHaveTwoTopPorts)
    {U D X : Finset M.Atom}
    (hreverse : ∀ d ∈ D, ∀ u ∈ U, ¬ M.Parent d u)
    {st : UpState M} (h : M.ToyPlusStateInvariant U X st)
    (hf : st.focus = ∅) {n : M.Atom} (hn : n ∈ st.remaining ∩ U)
    (h2 : M.degreeIn st.remaining n = 2) :
    ∀ q ∈ st.remaining ∩ D, ¬ M.BondAdjacent n q := by
  have hnoChild := M.toy_degreeTwo_no_live_child hpath hacyclic hC htop
    (h.noTop_of_focus_empty hf) hn (Finset.mem_inter.mp hn).1 h2
  intro q hq hadj
  exact hnoChild q (Finset.mem_inter.mp hq).1
    (M.toy_parent_of_upper_lower_adjacent hreverse (Finset.mem_inter.mp hn).2
      (Finset.mem_inter.mp hq).2 hadj)

/-- The actual plus step has the same increments +1, -1, and 0 in the lower potential as
model I; the exceptional selection and degree-two constructors are handled directly. -/
theorem ToyMainStep.lowerPotential_modelIPlus {M : RawIncidence}
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hC : M.IsCMolecule) (h104 : M.NoTwoOvSegments) (htop : M.AtomsHaveTwoTopPorts)
    {orientation : M.BondOrientationWellFormed} {U D X : Finset M.Atom}
    (hcross : M.ToyAtMostOneCross orientation U D) (hdis : Disjoint U D)
    (hreverse : ∀ d ∈ D, ∀ u ∈ U, ¬ M.Parent d u)
    (hforest : (M.bondSimpleGraph D).IsAcyclic)
    {st st' : ToyMainState M} {op : ToyMainAction M}
    (step : M.ToyMainStep .modelIPlus U D X st op st')
    (hmono : M.ToyPlusStateInvariant U X st.up) (hinv : M.ToyMainLowerInvariant D st) :
    M.toyLowerPotential st'.up.remaining (st'.up.remaining ∩ D) =
      M.toyLowerPotential st.up.remaining (st.up.remaining ∩ D) +
        (if op.isLowerSingleChange st.up.remaining D then 1 else 0) -
        (if op.isLowerGreedy then 1 else 0) := by
  have shared {op' : ToyMainAction M} {next : ToyMainState M}
      (h : M.ToyMainStep .modelI U D X st op' next) :=
    h.lowerPotential_modelI hpath hacyclic hC h104 hcross hdis hreverse hforest hmono.focus_subset hinv
  cases step with
  | chooseI hk => cases hk
  | choosePlus | choosePlusAny => simp [ToyMainAction.isLowerSingleChange, ToyMainAction.isLowerGreedy]
  | @cutTwoPlus n _ _ hf hn h2 =>
      have hnot := hmono.degreeTwo_no_lower_neighbor hpath hacyclic hC htop hreverse hf hn h2
      have hnD : n ∉ D := fun hnD => Finset.disjoint_left.mp hdis (Finset.mem_inter.mp hn).2 hnD
      have hE : st.up.remaining.erase n ∩ D = st.up.remaining ∩ D := by
        ext q
        simp only [Finset.mem_inter, Finset.mem_erase]
        constructor
        · tauto
        · rintro ⟨hqS, hqD⟩
          exact ⟨⟨fun heq => hnD (heq ▸ hqD), hqS⟩, hqD⟩
      have hnex : ¬ ∃ q ∈ st.up.remaining ∩ D, M.BondAdjacent n q := by
        rintro ⟨q, hq, hnq⟩
        exact hnot q hq hnq
      simp only [ToyMainAction.isLowerSingleChange, ToyMainAction.isLowerGreedy,
        ite_eq_right hnex, ite_false, add_zero, sub_zero]
      rw [hE]
      apply M.toyLowerPotential_congr_state Finset.inter_subset_left
      · intro q hq
        exact Finset.mem_erase.mpr ⟨fun heq => hnD (heq ▸ (Finset.mem_inter.mp hq).2),
          (Finset.mem_inter.mp hq).1⟩
      · intro q hq
        exact M.toy_degree_erase_of_not_adjacent hpath hC
          (Finset.mem_erase.mpr ⟨fun heq => hnD (heq ▸ (Finset.mem_inter.mp hq).2),
            (Finset.mem_inter.mp hq).1⟩) (hnot q hq)
  | upperSingle hs hn hp => exact shared (.upperSingle hs hn hp)
  | upperPair hs hn hm hadj h3 h4 => exact shared (.upperPair hs hn hm hadj h3 h4)
  | upperSplitPair hs hn hm hadj h3 h4 => exact shared (.upperSplitPair hs hn hm hadj h3 h4)
  | greedy hs hop => exact shared (.greedy hs hop)
  | resumeUpper hs hf hp => exact shared (.resumeUpper hs hf hp)
  | nextAnchor hs hf hU hp => exact shared (.nextAnchor hs hf hU hp)
  | beginFinalLower hs hf hU => exact shared (.beginFinalLower hs hf hU)
  | finalLowerSingle hs hf hU hp hn h3 => exact shared (.finalLowerSingle hs hf hU hp hn h3)

/-- The actual potential telescopes over exactly the recorded (a) and greedy events. -/
theorem ToyMainRun.lowerPotential_modelIPlus {M : RawIncidence}
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hC : M.IsCMolecule) (h104 : M.NoTwoOvSegments)
    (htop : M.AtomsHaveTwoTopPorts) (hbottom : M.AtomsHaveTwoBottomPorts)
    {orientation : M.BondOrientationWellFormed} {U D X : Finset M.Atom}
    (hcross : M.ToyAtMostOneCross orientation U D) (hdis : Disjoint U D)
    (hX : X = M.toyX orientation U D)
    (hreverse : ∀ d ∈ D, ∀ u ∈ U, ¬ M.Parent d u)
    (hforest : (M.bondSimpleGraph D).IsAcyclic)
    {st fin : ToyMainState M} {steps : List (ToyMainState M × ToyMainAction M)}
    (run : M.ToyMainRun .modelIPlus U D X st steps fin)
    (hmono : M.ToyPlusStateInvariant U X st.up) (hinv : M.ToyMainLowerInvariant D st) :
    M.toyLowerPotential fin.up.remaining (fin.up.remaining ∩ D) =
      M.toyLowerPotential st.up.remaining (st.up.remaining ∩ D) +
        ((steps.filter fun e => e.2.isLowerSingleChange e.1.up.remaining D).length : ℤ) -
        (steps.filter fun e => e.2.isLowerGreedy).length := by
  induction run with
  | nil => simp
  | @cons st st' fin op steps hstep _ ih =>
      have hlocal := hstep.lowerPotential_modelIPlus hpath hacyclic hC h104 htop
        hcross hdis hreverse hforest hmono hinv
      have htail := ih
        (hstep.plusStateInvariant hpath hacyclic hC htop hbottom orientation hdis hX hreverse hmono)
        (hstep.lower_modelIPlus hpath hacyclic hC h104 htop hcross hdis hreverse hforest
          hmono.focus_subset hinv hmono.noTop_of_focus_empty)
      by_cases ha : op.isLowerSingleChange st.up.remaining D <;>
        by_cases hg : op.isLowerGreedy <;>
          simp [ha, hg] at hlocal ⊢ <;> omega

/-- Equation (11.4) also holds on every actual complete plus execution. -/
theorem toyModelIPlus_equation1104 (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (htop : M.AtomsHaveTwoTopPorts) (hbottom : M.AtomsHaveTwoBottomPorts)
    {orientation : M.BondOrientationWellFormed} {U D : Finset M.Atom} {rho : ℕ} {delta : ℚ}
    (model : M.ToyModelIPlus orientation U D rho delta) {fin : ToyMainState M}
    {steps : List (ToyMainState M × ToyMainAction M)}
    (run : M.ToyMainRun .modelIPlus U D (M.toyX orientation U D) M.toyMainInitial steps fin)
    (hfin : fin.up.remaining = ∅) :
    ((steps.filter fun e => e.2.isLowerSingleChange e.1.up.remaining D).length : ℤ) -
      (steps.filter fun e => e.2.isLowerGreedy).length = 1 := by
  have htel := run.lowerPotential_modelIPlus hpath hacyclic model.1.cMolecule model.1.noTwoOvSegments
    htop hbottom model.2.1 model.1.disjoint rfl model.1.noReverseParent model.1.lowerTree.isAcyclic
    (M.toyPlusStateInvariant_initial hpath hacyclic htop hbottom model.1.full U _)
    (M.toyMainLowerInvariant_initial hpath hacyclic htop hbottom model.1.full D)
  simp only [hfin, Finset.empty_inter, toyMainInitial, initialUpState, Finset.univ_inter,
    M.toyLowerPotential_empty] at htel
  rw [M.toyLowerPotential_initial_tree hpath hacyclic htop hbottom model.1.full model.1.lowerTree] at htel
  omega

end Boltzmann.Molecule.RawIncidence
