module

public import Boltzmann.Molecule.Cutting.ToyMainLower
public import Boltzmann.Molecule.Cutting.ToyMainMono

/-!
# Lower-state preservation for model I plus

Locked source: arXiv:2408.07818v3, Definition 11.13 and Proposition 11.14.
All shared transitions reuse the model-I preservation proof. The additional
degree-two upper cut has no surviving lower neighbor, as proved from its
actual degree and upper top-port condition.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

attribute [local instance] Classical.propDecidable

/-- Properness is unchanged when all degrees on its actual lower carrier agree. -/
theorem ToyProper.congr_state {M : RawIncidence} {S T D : Finset M.Atom}
    (hp : M.ToyProper S D) (heq : ∀ n ∈ D, M.degreeIn T n = M.degreeIn S n) :
    M.ToyProper T D := by
  refine ⟨?_, ?_, ?_⟩
  · intro n hn
    rw [heq n hn]
    exact hp.1 n hn
  · intro n hn m hm hnm
    rw [heq n hn, heq m hm]
    exact hp.2.1 n hn m hm hnm
  · intro n hn m hm r hr hnr hnm hrm
    rw [heq n hn, heq m hm, heq r hr]
    exact hp.2.2 n hn m hm r hr hnr hnm hrm

/-- A degree-two upper atom with both top ports nonfixed has no live child. -/
theorem toy_degreeTwo_no_live_child (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hC : M.IsCMolecule) (htop : M.AtomsHaveTwoTopPorts)
    {S E : Finset M.Atom} (hnoTop : M.NoCTopFixedEndIn S E)
    {n : M.Atom} (hnE : n ∈ E) (hn : n ∈ S) (h2 : M.degreeIn S n = 2) :
    ∀ c ∈ S, ¬ M.Parent n c := by
  intro c hc hparent
  have h3 := M.toy_three_le_degree_noTop_live_child hpath hacyclic hC htop
    hnoTop hnE hn hc hparent
  omega

/-- Every model-I-plus step preserves the same existing lower-state
invariant. The no-top condition is needed only at the empty-focus degree-two
priority step, and is supplied by the proved MONO state invariant. -/
theorem ToyMainStep.lower_modelIPlus {M : RawIncidence}
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hC : M.IsCMolecule) (h104 : M.NoTwoOvSegments)
    (htop : M.AtomsHaveTwoTopPorts)
    {orientation : M.BondOrientationWellFormed} {U D X : Finset M.Atom}
    (hcross : M.ToyAtMostOneCross orientation U D) (hdis : Disjoint U D)
    (hreverse : ∀ d ∈ D, ∀ u ∈ U, ¬ M.Parent d u)
    (hforest : (M.bondSimpleGraph D).IsAcyclic)
    {st st' : ToyMainState M} {op : ToyMainAction M}
    (step : M.ToyMainStep .modelIPlus U D X st op st')
    (hf : st.up.focus ⊆ st.up.remaining ∩ U)
    (hinv : M.ToyMainLowerInvariant D st)
    (hnoTop : st.up.focus = ∅ → M.NoCTopFixedEndIn st.up.remaining (st.up.remaining ∩ U)) :
    M.ToyMainLowerInvariant D st' := by
  have shared {op' : ToyMainAction M} {next : ToyMainState M}
      (h : M.ToyMainStep .modelI U D X st op' next) : M.ToyMainLowerInvariant D next :=
    h.lower_modelI hpath hacyclic hC h104 hcross hdis hreverse hforest hf hinv
  cases step with
  | chooseI hk => cases hk
  | choosePlus _ hs _ _ _ => exact ⟨hinv.1, fun _ => hinv.2 (by simp [hs])⟩
  | choosePlusAny _ hs _ _ _ _ => exact ⟨hinv.1, fun _ => hinv.2 (by simp [hs])⟩
  | @cutTwoPlus n _ hs hfocus hn h2 =>
      have hnD : n ∉ D := fun hnD =>
        Finset.disjoint_left.mp hdis (Finset.mem_inter.mp hn).2 hnD
      have hnoChild := M.toy_degreeTwo_no_live_child hpath hacyclic hC htop
        (hnoTop hfocus) hn (Finset.mem_inter.mp hn).1 h2
      have hnot : ∀ q ∈ st.up.remaining ∩ D, ¬ M.BondAdjacent n q := by
        intro q hq hadj
        rcases hadj with hnq | hqn
        · exact hnoChild q (Finset.mem_inter.mp hq).1 hnq
        · exact hreverse q (Finset.mem_inter.mp hq).2 n (Finset.mem_inter.mp hn).2 hqn
      have hE : st.up.remaining.erase n ∩ D = st.up.remaining ∩ D := by
        ext q
        simp only [Finset.mem_inter, Finset.mem_erase]
        constructor
        · tauto
        · rintro ⟨hqS, hqD⟩
          exact ⟨⟨fun heq => hnD (heq ▸ hqD), hqS⟩, hqD⟩
      have hp := hinv.2 (by simp [hs])
      obtain ⟨R, hnear⟩ := hinv.1
      have hdeg := fun q hq => hnear.degree_three_or_four (n := q) hq
      have hnE : n ∉ st.up.remaining ∩ D := fun hmem => hnD (Finset.mem_inter.mp hmem).2
      have hnear' := hp.erase_external_without_neighbor hpath hC
        Finset.inter_subset_left hdeg hnE hnot
      have heq : ∀ q ∈ st.up.remaining ∩ D,
          M.degreeIn (st.up.remaining.erase n) q = M.degreeIn st.up.remaining q := by
        intro q hq
        exact M.toy_degree_erase_of_not_adjacent hpath hC
          (Finset.mem_erase.mpr ⟨fun heq => hnD (heq ▸ (Finset.mem_inter.mp hq).2),
            (Finset.mem_inter.mp hq).1⟩) (hnot q hq)
      change (∃ R, M.ToyNearProper R _ (_ ∩ D)) ∧ _
      rw [hE]
      exact ⟨⟨st.up.remaining, hnear'⟩, fun _ => hp.congr_state heq⟩
  | upperSingle hs hn hnot => exact shared (.upperSingle hs hn hnot)
  | upperPair hs hn hm hadj hm3 hn4 => exact shared (.upperPair hs hn hm hadj hm3 hn4)
  | upperSplitPair hs hn hm hadj hm3 hn4 => exact shared (.upperSplitPair hs hn hm hadj hm3 hn4)
  | greedy hs hop => exact shared (.greedy hs hop)
  | resumeUpper hs hf hp => exact shared (.resumeUpper hs hf hp)
  | nextAnchor hs hf hU hp => exact shared (.nextAnchor hs hf hU hp)
  | beginFinalLower hs hf hU => exact shared (.beginFinalLower hs hf hU)
  | finalLowerSingle hs hf hU hp hn h3 => exact shared (.finalLowerSingle hs hf hU hp hn h3)

end Boltzmann.Molecule.RawIncidence
