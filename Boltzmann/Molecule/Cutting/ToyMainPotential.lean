module

public import Boltzmann.Molecule.Cutting.ToyMainLower
public import Boltzmann.Molecule.Cutting.ToyBoundaryCount

/-!
# Equation (11.4) on actual main executions

Locked source: arXiv:2408.07818v3, printed pages 106--107.
An operation (a) is an upper singleton whose actual surviving lower neighbor
exists. Every local potential increment is derived from the cut-state degrees
and the forest component maps; it is not a field of the execution relation.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

attribute [local instance] Classical.propDecidable

/-- The upper singleton operations that actually perform (a) on the lower
state. Neighbor existence is tested at the original recorded pre-state. -/
def ToyMainAction.isLowerSingleChange {M : RawIncidence} (S D : Finset M.Atom) :
    ToyMainAction M → Prop
  | .upperSingle n => ∃ m ∈ S ∩ D, M.BondAdjacent n m
  | _ => False

/-- The actual lower greedy macros counted in equation (11.4). -/
def ToyMainAction.isLowerGreedy {M : RawIncidence} : ToyMainAction M → Prop
  | .lowerGreedy _ => True
  | _ => False

/-- Equal actual degrees on the same displayed surviving lower carrier
imply equality of its potential. -/
theorem toyLowerPotential_congr_state (M : RawIncidence)
    {S T E : Finset M.Atom} (hES : E ⊆ S) (hET : E ⊆ T)
    (heq : ∀ n ∈ E, M.degreeIn T n = M.degreeIn S n) :
    M.toyLowerPotential T E = M.toyLowerPotential S E := by
  have hset : E ∩ M.toyDegreeThreeAtoms T = E ∩ M.toyDegreeThreeAtoms S := by
    ext n
    simp only [Finset.mem_inter, mem_toyDegreeThreeAtoms]
    constructor
    · rintro ⟨hn, _, h3⟩
      exact ⟨hn, hES hn, (heq n hn) ▸ h3⟩
    · rintro ⟨hn, _, h3⟩
      exact ⟨hn, hET hn, (heq n hn).trans h3⟩
  unfold toyLowerPotential
  rw [hset]

/-- Operation (b), including the upper partner removal, preserves the
actual lower potential. -/
theorem ToyProper.lowerPotential_cross_pair {M : RawIncidence}
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hC : M.IsCMolecule) (h104 : M.NoTwoOvSegments)
    {S E : Finset M.Atom} (hp : M.ToyProper S E) (hES : E ⊆ S)
    (hdeg : ∀ n ∈ E, M.degreeIn S n = 3 ∨ M.degreeIn S n = 4)
    (hforest : (M.bondSimpleGraph E).IsAcyclic)
    {n m : M.Atom} (hnE : n ∉ E) (hm : m ∈ E) (h3 : M.degreeIn S m = 3)
    (hunique : ∀ q ∈ E, M.BondAdjacent n q → q = m) :
    M.toyLowerPotential (S \ {n, m}) (E.erase m) = M.toyLowerPotential S E := by
  have hsub : E.erase m ⊆ S \ {n, m} := by
    intro q hq
    obtain ⟨hqm, hqE⟩ := Finset.mem_erase.mp hq
    apply Finset.mem_sdiff.mpr
    refine ⟨hES hqE, ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro (heq | heq)
    · exact hnE (heq ▸ hqE)
    · exact hqm heq
  have heq := M.toyLowerPotential_congr_state
    (Finset.erase_subset_erase m hES) hsub
    (fun q hq => M.toy_lower_degree_cross_pair hpath hC hES hnE hunique hq)
  exact heq.trans (hp.lowerPotential_erase_three hpath hacyclic hC h104 hES hdeg hforest hm h3)

/-- The potential increment of every actual model-I transition is exactly
+1 for (a), -1 for a greedy macro, and zero for the other operations. -/
theorem ToyMainStep.lowerPotential_modelI {M : RawIncidence}
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hC : M.IsCMolecule) (h104 : M.NoTwoOvSegments)
    {orientation : M.BondOrientationWellFormed} {U D X : Finset M.Atom}
    (hcross : M.ToyAtMostOneCross orientation U D) (hdis : Disjoint U D)
    (hreverse : ∀ d ∈ D, ∀ u ∈ U, ¬ M.Parent d u)
    (hforest : (M.bondSimpleGraph D).IsAcyclic)
    {st st' : ToyMainState M} {op : ToyMainAction M}
    (step : M.ToyMainStep .modelI U D X st op st')
    (hf : st.up.focus ⊆ st.up.remaining ∩ U)
    (hinv : M.ToyMainLowerInvariant D st) :
    M.toyLowerPotential st'.up.remaining (st'.up.remaining ∩ D) =
      M.toyLowerPotential st.up.remaining (st.up.remaining ∩ D) +
        (if op.isLowerSingleChange st.up.remaining D then 1 else 0) -
        (if op.isLowerGreedy then 1 else 0) := by
  obtain ⟨⟨R, hnear⟩, hproper⟩ := hinv
  have hdeg := fun q hq => hnear.degree_three_or_four (n := q) hq
  have hforestS := M.toy_forest_subset (Finset.inter_subset_right (s₁ := st.up.remaining)) hforest
  have outside {n : M.Atom} (hn : n ∈ st.up.focus) : n ∉ D :=
    fun hnD => Finset.disjoint_left.mp hdis (Finset.mem_inter.mp (hf hn)).2 hnD
  have unique {n : M.Atom} (hn : n ∈ st.up.focus) :
      ∀ a ∈ st.up.remaining ∩ D, ∀ b ∈ st.up.remaining ∩ D,
        M.BondAdjacent n a → M.BondAdjacent n b → a = b := by
    intro a ha b hb hna hnb
    exact hcross.lower_neighbor_unique hreverse (Finset.mem_inter.mp (hf hn)).2
      (Finset.mem_inter.mp ha).2 (Finset.mem_inter.mp hb).2 hna hnb
  have eraseE {n : M.Atom} (hnD : n ∉ D) :
      st.up.remaining.erase n ∩ D = st.up.remaining ∩ D := by
    ext q
    simp only [Finset.mem_inter, Finset.mem_erase]
    constructor
    · tauto
    · rintro ⟨hqS, hqD⟩
      exact ⟨⟨fun heq => hnD (heq ▸ hqD), hqS⟩, hqD⟩
  have pairE {n m : M.Atom} (hnD : n ∉ D) :
      (st.up.remaining \ {n, m}) ∩ D = (st.up.remaining ∩ D).erase m := by
    ext q
    simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.mem_insert,
      Finset.mem_singleton, Finset.mem_erase, not_or]
    constructor
    · tauto
    · rintro ⟨hqm, hqS, hqD⟩
      exact ⟨⟨hqS, fun heq => hnD (heq ▸ hqD), hqm⟩, hqD⟩
  cases step with
  | chooseI | resumeUpper | nextAnchor | beginFinalLower =>
      simp [ToyMainAction.isLowerSingleChange, ToyMainAction.isLowerGreedy]
  | cutTwoPlus hkind => cases hkind
  | choosePlus hkind => cases hkind
  | choosePlusAny hkind => cases hkind
  | @upperSingle n _ hn hnot =>
      simp only [ToyMainAction.isLowerSingleChange, ToyMainAction.isLowerGreedy, ite_false, sub_zero]
      rw [eraseE (outside hn.1)]
      by_cases hex : ∃ m ∈ st.up.remaining ∩ D, M.BondAdjacent n m
      · rw [ite_eq_left hex]
        obtain ⟨m, hm, hadj⟩ := hex
        have h4 : M.degreeIn st.up.remaining m = 4 := by
          rcases hdeg m hm with h3 | h4
          · exact False.elim (hnot ⟨m, hm, hadj, h3⟩)
          · exact h4
        exact M.toy_lowerPotential_erase_external hpath hacyclic hC h104
          Finset.inter_subset_left (Finset.mem_inter.mp (hf hn.1)).1
          (fun hmem => outside hn.1 (Finset.mem_inter.mp hmem).2) hm h4 hadj
          (fun q hq hnq => unique hn.1 q hq m hm hnq hadj)
      · rw [ite_eq_right hex, add_zero]
        apply M.toyLowerPotential_congr_state Finset.inter_subset_left
        · intro q hq
          exact Finset.mem_erase.mpr
            ⟨fun heq => outside hn.1 (heq ▸ (Finset.mem_inter.mp hq).2), (Finset.mem_inter.mp hq).1⟩
        · intro q hq
          apply M.toy_degree_erase_of_not_adjacent hpath hC
          · exact Finset.mem_erase.mpr
              ⟨fun heq => outside hn.1 (heq ▸ (Finset.mem_inter.mp hq).2), (Finset.mem_inter.mp hq).1⟩
          · exact fun hadj => hex ⟨q, hq, hadj⟩
  | upperPair hs hn hm hadj h3 _ =>
      simp only [ToyMainAction.isLowerSingleChange, ToyMainAction.isLowerGreedy, ite_false,
        add_zero, sub_zero]
      rw [pairE (outside hn.1)]
      exact (hproper (by simp [hs])).lowerPotential_cross_pair hpath hacyclic hC h104
        Finset.inter_subset_left hdeg hforestS
        (fun hmem => outside hn.1 (Finset.mem_inter.mp hmem).2) hm h3
        (fun q hq hnq => unique hn.1 q hq _ hm hnq hadj)
  | upperSplitPair hs hn hm hadj h3 _ =>
      simp only [ToyMainAction.isLowerSingleChange, ToyMainAction.isLowerGreedy, ite_false,
        add_zero, sub_zero]
      rw [pairE (outside hn.1)]
      exact (hproper (by simp [hs])).lowerPotential_cross_pair hpath hacyclic hC h104
        Finset.inter_subset_left hdeg hforestS
        (fun hmem => outside hn.1 (Finset.mem_inter.mp hmem).2) hm h3
        (fun q hq hnq => unique hn.1 q hq _ hm hnq hadj)
  | @greedy action _ hop =>
      simp only [ToyMainAction.isLowerSingleChange, ToyMainAction.isLowerGreedy,
        ite_false, ite_true, add_zero]
      have heq : (st.up.remaining \ action.atoms) ∩ D =
          (st.up.remaining ∩ D) \ action.atoms := by
        ext q
        simp only [Finset.mem_sdiff, Finset.mem_inter]
        tauto
      rw [heq]
      exact hop.inter.lowerPotential_drop_one hpath hacyclic hC h104 hnear
        Finset.inter_subset_left hforestS
  | @finalLowerSingle n _ _ _ hp hn h3 =>
      simp only [ToyMainAction.isLowerSingleChange, ToyMainAction.isLowerGreedy, ite_false,
        add_zero, sub_zero]
      have heq : st.up.remaining.erase n ∩ D = (st.up.remaining ∩ D).erase n := by
        ext q
        simp only [Finset.mem_erase, Finset.mem_inter]
        tauto
      rw [heq]
      exact hp.lowerPotential_erase_three hpath hacyclic hC h104
        Finset.inter_subset_left hdeg hforestS hn h3


/-- Equation (11.4) before specializing the initial and final values: the
actual lower potential telescopes over the recorded upper and greedy events. -/
theorem ToyMainRun.lowerPotential_modelI {M : RawIncidence}
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hC : M.IsCMolecule) (h104 : M.NoTwoOvSegments)
    {orientation : M.BondOrientationWellFormed} {U D X : Finset M.Atom}
    (hcross : M.ToyAtMostOneCross orientation U D) (hdis : Disjoint U D)
    (hreverse : ∀ d ∈ D, ∀ u ∈ U, ¬ M.Parent d u)
    (hforest : (M.bondSimpleGraph D).IsAcyclic)
    {st fin : ToyMainState M} {steps : List (ToyMainState M × ToyMainAction M)}
    (run : M.ToyMainRun .modelI U D X st steps fin)
    (hf : st.up.focus ⊆ st.up.remaining ∩ U)
    (hinv : M.ToyMainLowerInvariant D st) :
    M.toyLowerPotential fin.up.remaining (fin.up.remaining ∩ D) =
      M.toyLowerPotential st.up.remaining (st.up.remaining ∩ D) +
        ((steps.filter fun e => e.2.isLowerSingleChange e.1.up.remaining D).length : ℤ) -
        (steps.filter fun e => e.2.isLowerGreedy).length := by
  induction run with
  | nil => simp
  | @cons st st' fin op steps hstep tail ih =>
      have hlocal := hstep.lowerPotential_modelI hpath hacyclic hC h104
        hcross hdis hreverse hforest hf hinv
      have htail := ih (hstep.focus_subset hdis hf)
        (hstep.lower_modelI hpath hacyclic hC h104 hcross hdis hreverse hforest hf hinv)
      by_cases ha : op.isLowerSingleChange st.up.remaining D <;>
        by_cases hg : op.isLowerGreedy <;>
          simp [ha, hg] at hlocal ⊢ <;> omega

/-- The empty lower carrier has potential zero, proved from its actual
empty component type. -/
theorem toyLowerPotential_empty (M : RawIncidence) (S : Finset M.Atom) :
    M.toyLowerPotential S ∅ = 0 := by
  letI : IsEmpty (M.BondComponent ∅) :=
    ⟨fun c => Finset.notMem_empty _ (M.bondComponentRepresentative ∅ c).2⟩
  simp [toyLowerPotential, bondComponentNumber]

/-- A full initial lower tree has the exact initial potential -1. -/
theorem toyLowerPotential_initial_tree (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (htop : M.AtomsHaveTwoTopPorts) (hbottom : M.AtomsHaveTwoBottomPorts)
    (hfull : M.IsFull) {D : Finset M.Atom} (htree : (M.bondSimpleGraph D).IsTree) :
    M.toyLowerPotential Finset.univ D = -1 := by
  have hthree : M.toyDegreeThreeAtoms Finset.univ = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro n hn
    have h3 := ((M.mem_toyDegreeThreeAtoms Finset.univ n).mp hn).2
    have h4 := (M.forall_degree_eq_four_iff_isFull hpath hacyclic htop hbottom).mpr hfull n
    rw [M.degreeIn_univ_eq_degree hpath hacyclic] at h3
    omega
  have hD : D.Nonempty := by
    obtain ⟨n⟩ := htree.connected.nonempty
    exact ⟨n.1, n.2⟩
  rw [toyLowerPotential, hthree, Finset.inter_empty, Finset.card_empty,
    M.toy_bondComponentNumber_eq_one hD htree.connected.preconnected]
  norm_num

/-- Printed equation (11.4), with each count taken from the actual completed
model-I execution: number of (a) operations minus greedy macro count is one. -/
theorem toyModelI_equation1104 (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (htop : M.AtomsHaveTwoTopPorts) (hbottom : M.AtomsHaveTwoBottomPorts)
    {orientation : M.BondOrientationWellFormed} {U D : Finset M.Atom} {rho : ℕ}
    (h : M.ToyModelI orientation U D rho) {fin : ToyMainState M}
    {steps : List (ToyMainState M × ToyMainAction M)}
    (run : M.ToyMainRun .modelI U D (M.toyX orientation U D) M.toyMainInitial steps fin)
    (hfin : fin.up.remaining = ∅) :
    ((steps.filter fun e => e.2.isLowerSingleChange e.1.up.remaining D).length : ℤ) -
      (steps.filter fun e => e.2.isLowerGreedy).length = 1 := by
  have htel := run.lowerPotential_modelI hpath hacyclic h.1.cMolecule h.1.noTwoOvSegments
    (fun n hn => le_of_eq (h.2 n hn)) h.1.disjoint h.1.noReverseParent h.1.lowerTree.isAcyclic
    (by simp [toyMainInitial, initialUpState])
    (M.toyMainLowerInvariant_initial hpath hacyclic htop hbottom h.1.full D)
  simp only [hfin, Finset.empty_inter, toyMainInitial, initialUpState, Finset.univ_inter,
    M.toyLowerPotential_empty] at htel
  rw [M.toyLowerPotential_initial_tree hpath hacyclic htop hbottom h.1.full h.1.lowerTree] at htel
  omega

end Boltzmann.Molecule.RawIncidence
