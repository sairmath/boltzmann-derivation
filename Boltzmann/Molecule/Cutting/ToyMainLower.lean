module

public import Boltzmann.Molecule.Cutting.ToyMainInvariant
public import Boltzmann.Molecule.Cutting.ToyCrossEffects

/-!
# Lower-state invariant of the main toy algorithm

Locked source: arXiv:2408.07818v3, Lemma 11.8 and Proposition 11.7.
An upper cut starts from proper lower atoms. Lower greedy cuts retain a
proper reference state with at most one degree loss in each current lower
component. The reference is existentially retained, never replaced by an
assumed properness conclusion at an intermediate greedy step.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

attribute [local instance] Classical.propDecidable

/-- Normalization may be in progress only at the normalization stage.
Every lower state has the proved single-loss invariant relative to a proper
reference; the selection and upper-cut stages require actual properness. -/
def ToyMainLowerInvariant (M : RawIncidence) (D : Finset M.Atom)
    (st : ToyMainState M) : Prop :=
  (∃ R, M.ToyNearProper R st.up.remaining (st.up.remaining ∩ D)) ∧
    (st.stage ≠ .normalize → M.ToyProper st.up.remaining (st.up.remaining ∩ D))

/-- A single upper cut either does not affect the lower state, or realizes
operation (a) at its unique lower neighbor. -/
theorem toy_upper_single_lower_nearProper (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hC : M.IsCMolecule) (h104 : M.NoTwoOvSegments)
    {S E : Finset M.Atom} (hp : M.ToyProper S E) (hES : E ⊆ S)
    (hdeg : ∀ q ∈ E, M.degreeIn S q = 3 ∨ M.degreeIn S q = 4)
    {n : M.Atom} (hn : n ∈ S) (hnE : n ∉ E)
    (hunique : ∀ a ∈ E, ∀ b ∈ E,
      M.BondAdjacent n a → M.BondAdjacent n b → a = b)
    (hnoThree : ∀ q ∈ E, M.BondAdjacent n q → M.degreeIn S q ≠ 3) :
    M.ToyNearProper S (S.erase n) E := by
  by_cases hex : ∃ q ∈ E, M.BondAdjacent n q
  · obtain ⟨q, hq, hnq⟩ := hex
    have h4 : M.degreeIn S q = 4 := (hdeg q hq).resolve_left (hnoThree q hq hnq)
    exact hp.erase_external hpath hacyclic hC h104 hES hdeg hn hnE hq h4 hnq
      (fun r hr hnr => hunique r hr q hq hnr hnq)
  · exact hp.erase_external_without_neighbor hpath hC hES hdeg hnE (by simpa using hex)

/-- Restricting a legal lower action to the actual surviving lower atoms
does not change any of its membership or priority tests. -/
theorem ToyGreedyAction.Legal.inter {M : RawIncidence}
    {S D : Finset M.Atom} {op : ToyGreedyAction M} (h : op.Legal S D) :
    op.Legal S (S ∩ D) := by
  cases op <;> simpa [ToyGreedyAction.Legal, ToyGreedyPair, ToyGreedyTriple,
    Finset.inter_assoc] using h

/-- The actual lower-state invariant is preserved by each model-I step.
The only structural uniqueness used is the original at-most-one-cross-bond
condition, on the original upper and lower carriers. -/
theorem ToyMainStep.lower_modelI {M : RawIncidence}
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hC : M.IsCMolecule) (h104 : M.NoTwoOvSegments)
    {orientation : M.BondOrientationWellFormed} {U D X : Finset M.Atom}
    (hcross : M.ToyAtMostOneCross orientation U D) (hdis : Disjoint U D)
    (hreverse : ∀ d ∈ D, ∀ u ∈ U, ¬ M.Parent d u)
    (hforest : (M.bondSimpleGraph D).IsAcyclic)
    {st st' : ToyMainState M} {op : ToyMainAction M}
    (step : M.ToyMainStep .modelI U D X st op st')
    (hf : st.up.focus ⊆ st.up.remaining ∩ U)
    (hinv : M.ToyMainLowerInvariant D st) : M.ToyMainLowerInvariant D st' := by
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
  | chooseI _ hs _ _ =>
      exact ⟨⟨R, hnear⟩, fun _ => hproper (by simp [hs])⟩
  | cutTwoPlus hkind => cases hkind
  | choosePlus hkind => cases hkind
  | choosePlusAny hkind => cases hkind
  | upperSingle hs hn hnot =>
      refine ⟨⟨st.up.remaining, ?_⟩, by simp⟩
      rw [eraseE (outside hn.1)]
      apply M.toy_upper_single_lower_nearProper hpath hacyclic hC h104
        (hproper (by simp [hs])) Finset.inter_subset_left hdeg
        (Finset.mem_inter.mp (hf hn.1)).1
        (fun hmem => outside hn.1 (Finset.mem_inter.mp hmem).2) (unique hn.1)
      intro q hq hadj h3
      exact hnot ⟨q, hq, hadj, h3⟩
  | upperPair hs hn hm hadj h3 _ =>
      refine ⟨⟨st.up.remaining, ?_⟩, by simp⟩
      rw [pairE (outside hn.1)]
      exact (hproper (by simp [hs])).cut_cross_pair hpath hacyclic hC h104
        Finset.inter_subset_left hdeg hforestS
        (fun hmem => outside hn.1 (Finset.mem_inter.mp hmem).2) hm h3
        (fun q hq hnq => unique hn.1 q hq _ hm hnq hadj)
  | upperSplitPair hs hn hm hadj h3 _ =>
      refine ⟨⟨st.up.remaining, ?_⟩, by simp⟩
      rw [pairE (outside hn.1)]
      exact (hproper (by simp [hs])).cut_cross_pair hpath hacyclic hC h104
        Finset.inter_subset_left hdeg hforestS
        (fun hmem => outside hn.1 (Finset.mem_inter.mp hmem).2) hm h3
        (fun q hq hnq => unique hn.1 q hq _ hm hnq hadj)
  | @greedy action _ hop =>
      refine ⟨⟨R, ?_⟩, by simp⟩
      have heq : (st.up.remaining \ action.atoms) ∩ D =
          (st.up.remaining ∩ D) \ action.atoms := by
        ext q
        simp only [Finset.mem_sdiff, Finset.mem_inter]
        tauto
      change M.ToyNearProper _ _ (_ ∩ D)
      rw [heq]
      exact hop.inter.nearProper hpath hacyclic hC h104 hnear Finset.inter_subset_left hforestS
  | resumeUpper _ _ hp => exact ⟨⟨R, hnear⟩, fun _ => hp⟩
  | nextAnchor _ _ _ hp => exact ⟨⟨R, hnear⟩, fun _ => hp⟩
  | beginFinalLower => exact ⟨⟨R, hnear⟩, by simp⟩
  | @finalLowerSingle n _ _ _ hp hn h3 =>
      refine ⟨⟨st.up.remaining, ?_⟩, by simp⟩
      have heq : st.up.remaining.erase n ∩ D = (st.up.remaining ∩ D).erase n := by
        ext q
        simp only [Finset.mem_erase, Finset.mem_inter]
        tauto
      change M.ToyNearProper _ _ (_ ∩ D)
      rw [heq]
      exact hp.erase_three hpath hacyclic hC h104 Finset.inter_subset_left hdeg hforestS hn h3


/-- The uncut full molecule gives an initially proper lower state with all
lower degrees four. -/
theorem toyMainLowerInvariant_initial (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (htop : M.AtomsHaveTwoTopPorts) (hbottom : M.AtomsHaveTwoBottomPorts)
    (hfull : M.IsFull) (D : Finset M.Atom) :
    M.ToyMainLowerInvariant D M.toyMainInitial := by
  have h4 (n : M.Atom) : M.degreeIn Finset.univ n = 4 :=
    (M.degreeIn_univ_eq_degree hpath hacyclic n).trans
      ((M.forall_degree_eq_four_iff_isFull hpath hacyclic htop hbottom).mpr hfull n)
  have hp : M.ToyProper Finset.univ D := by
    simp [ToyProper, h4]
  change (∃ R, M.ToyNearProper R Finset.univ (Finset.univ ∩ D)) ∧ _
  simp only [Finset.univ_inter]
  exact ⟨⟨Finset.univ, hp.nearProper_refl (fun n _ => Or.inr (h4 n))⟩,
    fun _ => by simpa only [toyMainInitial, initialUpState, Finset.univ_inter] using hp⟩

/-- Lower properness and the single-loss condition are retained at every
recorded pre-state of a model-I execution. -/
theorem ToyMainRun.modelI_lower_entries {M : RawIncidence}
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
    ∀ entry ∈ steps, M.ToyMainLowerInvariant D entry.1 := by
  induction run with
  | nil => simp
  | cons hstep _ ih =>
      intro entry hentry
      rcases List.mem_cons.mp hentry with heq | htail
      · subst entry
        exact hinv
      · exact ih (hstep.focus_subset hdis hf)
          (hstep.lower_modelI hpath hacyclic hC h104 hcross hdis hreverse hforest hf hinv)
          entry htail

/-- The lower invariant also holds at the final state of every finite
prefix, independently of whether that prefix has finished normalizing. -/
theorem ToyMainRun.modelI_lower_final {M : RawIncidence}
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hC : M.IsCMolecule) (h104 : M.NoTwoOvSegments)
    {orientation : M.BondOrientationWellFormed} {U D X : Finset M.Atom}
    (hcross : M.ToyAtMostOneCross orientation U D) (hdis : Disjoint U D)
    (hreverse : ∀ d ∈ D, ∀ u ∈ U, ¬ M.Parent d u)
    (hforest : (M.bondSimpleGraph D).IsAcyclic)
    {st fin : ToyMainState M} {steps : List (ToyMainState M × ToyMainAction M)}
    (run : M.ToyMainRun .modelI U D X st steps fin)
    (hf : st.up.focus ⊆ st.up.remaining ∩ U)
    (hinv : M.ToyMainLowerInvariant D st) : M.ToyMainLowerInvariant D fin := by
  induction run with
  | nil => exact hinv
  | cons hstep _ ih =>
      exact ih (hstep.focus_subset hdis hf)
        (hstep.lower_modelI hpath hacyclic hC h104 hcross hdis hreverse hforest hf hinv)

end Boltzmann.Molecule.RawIncidence
