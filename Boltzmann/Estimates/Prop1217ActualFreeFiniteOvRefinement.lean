module

public import Boltzmann.Estimates.Prop1217RefinementTreeComposition
public import Boltzmann.Estimates.Prop1217ActualFreeOvInventory
public import Boltzmann.Estimates.Prop1217ActualTallyShapeContext

/-!
# Finite refinement of the actual nonprimitive 33A components

Each necessary Lemma 12.6 step creates one new good component and injects
all previously good positions into the output. Actual Sound bounds their
number by the original atom count. This supplies termination and the
original exponential subcase budget without an all-good assumption.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere
open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open MoleculeData.GeneralCutComponents GeneralCutOutputRegular

noncomputable section

private abbrev Variables (d : ℕ) (data : MoleculeData) := Definition94Variables d data.incidence

private def stateContext {data : MoleculeData} {d : ℕ}
    (ctx : GoodnessContext d data.incidence)
    (s : OperationTree.State data.incidence (Variables d data)) : GoodnessContext d data.incidence :=
  { ctx with restriction := s.restriction }

private def goodPositions {data : MoleculeData} {d : ℕ} (gain : InitialGainSet data)
    (ctx : GoodnessContext d data.incidence)
    (s : OperationTree.State data.incidence (Variables d data)) : Finset ℕ :=
  (Finset.range s.molecule.length).filter fun i => ∃ X, s.molecule[i]? = some X ∧
    InitialGainGoodness.Component.IsGood gain (stateContext ctx s) (s.molecule.take i) X

private theorem mem_goodPositions {data : MoleculeData} {d : ℕ} (gain : InitialGainSet data)
    (ctx : GoodnessContext d data.incidence)
    (s : OperationTree.State data.incidence (Variables d data)) (i : ℕ) :
    i ∈ goodPositions gain ctx s ↔ ∃ X, s.molecule[i]? = some X ∧
      InitialGainGoodness.Component.IsGood gain (stateContext ctx s) (s.molecule.take i) X := by
  constructor
  · exact fun h => (Finset.mem_filter.mp h).2
  · rintro ⟨X, member, good⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (List.getElem?_eq_some_iff.mp member).1,
      X, member, good⟩

private theorem sound_length_bound {M : RawIncidence} (mol : M.CutMolecule) (sound : mol.Sound) :
    mol.length ≤ Fintype.card M.Atom := by
  have inhabited : ∀ i : Fin mol.length, (mol[i.val]).atoms.Nonempty :=
    fun i => sound.nonempty _ (List.getElem_mem i.isLt)
  let pick : Fin mol.length → M.Atom := fun i => (inhabited i).choose
  have chosen (i : Fin mol.length) : pick i ∈ (mol[i.val]).atoms := (inhabited i).choose_spec
  have injective : Function.Injective pick := by
    intro i j same
    by_contra different
    have apart := sound.disjoint i.val j.val (fun h => different (Fin.ext h))
      (mol[i.val]) (mol[j.val]) (List.getElem?_eq_getElem i.isLt)
        (List.getElem?_eq_getElem j.isLt)
    exact Finset.disjoint_left.mp apart (chosen i) (same ▸ chosen j)
  simpa only [Fintype.card_fin] using Fintype.card_le_of_injective pick injective

private theorem good_capacity {data : MoleculeData} {d : ℕ} (gain : InitialGainSet data)
    (ctx : GoodnessContext d data.incidence)
    (s : OperationTree.State data.incidence (Variables d data)) (sound : s.molecule.Sound) :
    (goodPositions gain ctx s).card ≤ Fintype.card data.incidence.Atom :=
  (Finset.card_le_card (Finset.filter_subset _ _)).trans
    (by simpa only [Finset.card_range] using sound_length_bound s.molecule sound)

private def credits {data : MoleculeData} {d : ℕ} (gain : InitialGainSet data)
    (ctx : GoodnessContext d data.incidence)
    (before after : OperationTree.State data.incidence (Variables d data)) : Prop :=
  ∃ index : ℕ → ℕ, StrictMono index ∧ ∀ j Y, before.molecule[j]? = some Y →
    InitialGainGoodness.Component.IsGood gain (stateContext ctx before) (before.molecule.take j) Y →
      ∃ Z, after.molecule[index j]? = some Z ∧
        InitialGainGoodness.Component.IsGood gain (stateContext ctx after)
          (after.molecule.take (index j)) Z

private theorem credits_refl {data : MoleculeData} {d : ℕ} (gain : InitialGainSet data)
    (ctx : GoodnessContext d data.incidence)
    (s : OperationTree.State data.incidence (Variables d data)) : credits gain ctx s s :=
  ⟨id, strictMono_id, fun _ Y member good => ⟨Y, member, good⟩⟩

private theorem credits_trans {data : MoleculeData} {d : ℕ} (gain : InitialGainSet data)
    (ctx : GoodnessContext d data.incidence)
    {first mid last : OperationTree.State data.incidence (Variables d data)}
    (a : credits gain ctx first mid) (b : credits gain ctx mid last) :
    credits gain ctx first last := by
  obtain ⟨f, increasingF, first⟩ := a
  obtain ⟨g, increasingG, second⟩ := b
  refine ⟨g ∘ f, increasingG.comp increasingF, ?_⟩
  intro j Y member good
  obtain ⟨Z, atZ, goodZ⟩ := first j Y member good
  exact second (f j) Z atZ goodZ

private theorem new_credit_increases {data : MoleculeData} {d : ℕ} (gain : InitialGainSet data)
    (ctx : GoodnessContext d data.incidence)
    {before after : OperationTree.State data.incidence (Variables d data)}
    {i : ℕ} {X : data.incidence.CutComponent} (atX : before.molecule[i]? = some X)
    (bad : ¬ InitialGainGoodness.Component.IsGood gain (stateContext ctx before)
      (before.molecule.take i) X)
    (newGood : ∃ Y, after.molecule[i]? = some Y ∧
      (stateContext ctx after).IsGood (after.molecule.take i) Y)
    (index : ℕ → ℕ) (increasing : StrictMono index) (fixed : index i = i)
    (kept : ∀ j Y, before.molecule[j]? = some Y →
      InitialGainGoodness.Component.IsGood gain (stateContext ctx before) (before.molecule.take j) Y →
      ∃ Z, after.molecule[index j]? = some Z ∧
        InitialGainGoodness.Component.IsGood gain (stateContext ctx after)
          (after.molecule.take (index j)) Z) :
    (goodPositions gain ctx before).card + 1 ≤ (goodPositions gain ctx after).card := by
  have oldAbsent : i ∉ goodPositions gain ctx before := by
    intro member
    obtain ⟨Y, atY, good⟩ := (mem_goodPositions gain ctx before i).mp member
    obtain rfl := Option.some.inj (atX.symm.trans atY)
    exact bad good
  have imageSubset : (goodPositions gain ctx before).image index ⊆ goodPositions gain ctx after := by
    intro k member
    obtain ⟨j, old, rfl⟩ := Finset.mem_image.mp member
    obtain ⟨Y, atY, good⟩ := (mem_goodPositions gain ctx before j).mp old
    exact (mem_goodPositions gain ctx after (index j)).mpr (kept j Y atY good)
  have newAbsent : i ∉ (goodPositions gain ctx before).image index := by
    rintro member
    obtain ⟨j, old, same⟩ := Finset.mem_image.mp member
    have equal := increasing.injective (same.trans fixed.symm)
    exact oldAbsent (equal ▸ old)
  have newMember : i ∈ goodPositions gain ctx after := by
    obtain ⟨Y, atY, good⟩ := newGood
    exact (mem_goodPositions gain ctx after i).mpr ⟨Y, atY, Or.inl good⟩
  have bound := Finset.card_le_card (Finset.insert_subset newMember imageSubset)
  simpa only [Finset.card_insert_of_notMem newAbsent,
    Finset.card_image_of_injective _ increasing.injective] using bound

private def finished {data : MoleculeData} {d : ℕ} (gain : InitialGainSet data)
    (ctx : GoodnessContext d data.incidence)
    (s : OperationTree.State data.incidence (Variables d data)) : Prop :=
  ∀ i X, s.molecule[i]? = some X → X.IsThirtyThreeA →
    ∀ n n', X.atoms = {n, n'} → data.incidence.OvParent n n' →
      ¬ data.incidence.PrimitivePair ctx.layers n n' →
      InitialGainGoodness.Component.IsGood gain (stateContext ctx s) (s.molecule.take i) X

private theorem positive_branch {M : RawIncidence} {V : Type} :
    ∀ (tree : OperationTree M V), 0 < tree.subCases → Nonempty tree.Branch
  | .leaf, _ => ⟨.leaf⟩
  | .cut _ _ tree, h => by
      obtain ⟨branch⟩ := positive_branch tree h
      exact ⟨.cut branch⟩
  | .split n _ trees, h => by
      change 0 < ∑ j : Fin n, (trees j).subCases at h
      obtain ⟨j, _, positive⟩ := Finset.sum_pos_iff.mp h
      obtain ⟨branch⟩ := positive_branch (trees j) positive
      exact ⟨.split j branch⟩

private def finishProperty {data : MoleculeData} {d : ℕ} (gain : InitialGainSet data)
    (ctx : GoodnessContext d data.incidence)
    (s : OperationTree.State data.incidence (Variables d data))
    (tree : OperationTree data.incidence (Variables d data)) : Prop :=
  ∀ branch : tree.Branch, branch.Legal s ∧ (branch.run s).molecule.Sound ∧
    (branch.run s).restriction ⊆ s.restriction ∧
    finished gain ctx (branch.run s) ∧ credits gain ctx s (branch.run s) ∧
    ((∀ Y ∈ s.molecule, Y.IsElementary) → ∀ Y ∈ (branch.run s).molecule, Y.IsElementary) ∧
    GoodnessContext.fourCount (branch.run s).molecule = GoodnessContext.fourCount s.molecule

private theorem finish_actual
    (source : MoleculeData) (wf : source.WellFormed) (full : source.IsFull)
    (forest : ∀ layer, source.ExactLayerClusterGraphIsForest wf layer)
    (A : Finset source.incidence.Atom) {d : ℕ} :
    let data := generalCutOutputData source wf A true
    ∀ (_D : data.incidence.SplittingData d) (epsilon : ℝ)
    (R : Set (Definition94Variables d data.incidence)) (gain : InitialGainSet data)
    (_phase : ∀ z ∈ R, ∀ e f,
      data.incidence.SameMaximalOvSegment e f → z.1 e = z.1 f)
    (_monotone : TimeMonotone data.incidence R)
    (T : data.incidence.proposition1217Tally) (_whole : T.start = Finset.univ),
    let ctx : GoodnessContext d data.incidence := ⟨epsilon, R, data.links, data.layers⟩
    ∀ (fuel : ℕ),
    ∀ (history : OperationTree data.incidence (Variables d data)) (prior : history.Branch),
      prior.Legal ⟨q1217TallyComponents T, ctx.restriction⟩ →
      let current := prior.run ⟨q1217TallyComponents T, ctx.restriction⟩
      Fintype.card data.incidence.Atom ≤ (goodPositions gain ctx current).card + fuel →
      ∃ tree : OperationTree data.incidence (Variables d data),
        tree.subCases ≤ 2 ^ fuel ∧ finishProperty gain ctx current tree := by
  intro data D epsilon R gain phase monotone T whole ctx fuel
  induction fuel with
  | zero =>
      intro history prior legal current capacity
      have sound := (q1217_actual_history_sound D T whole).2 history prior ctx.restriction legal
      have done : finished gain ctx current := by
        intro i X atX shape n n' pair parent nonprimitive
        by_contra bad
        obtain ⟨tree, count, outputs⟩ := q1217_actual_free_history_ov_inventory source wf full forest A D epsilon R
          gain phase monotone T whole history prior legal i X atX shape n n' pair
          parent nonprimitive
        obtain ⟨branch⟩ := positive_branch tree (by omega)
        obtain ⟨_, newSound, _, newGood, _, _, index, increasing, fixed, kept⟩ := outputs branch
        have improved : (goodPositions gain ctx current).card + 1 ≤
            (goodPositions gain ctx (branch.run current)).card :=
              new_credit_increases gain ctx atX bad newGood index increasing fixed kept
        have bounded := good_capacity gain ctx (branch.run current) newSound
        omega
      refine ⟨.leaf, by simp [OperationTree.subCases], ?_⟩
      intro branch
      cases branch
      exact ⟨True.intro, sound, Set.Subset.refl _, done, credits_refl gain ctx current, fun h => h, rfl⟩
  | succ fuel ih =>
      intro history prior legal current capacity
      have sound := (q1217_actual_history_sound D T whole).2 history prior ctx.restriction legal
      by_cases done : finished gain ctx current
      · refine ⟨.leaf, ?_, ?_⟩
        · change 1 ≤ 2 ^ (fuel + 1)
          exact Nat.one_le_pow _ _ (by omega)
        · intro branch
          cases branch
          exact ⟨True.intro, sound, Set.Subset.refl _, done, credits_refl gain ctx current, fun h => h, rfl⟩
      · simp only [finished, not_forall] at done
        obtain ⟨i, X, atX, shape, n, n', pair, parent, nonprimitive, bad⟩ := done
        obtain ⟨step, count, outputs⟩ := q1217_actual_free_history_ov_inventory source wf full forest A D epsilon R
          gain phase monotone T whole history prior legal i X atX shape n n' pair
          parent nonprimitive
        let joined := q1217RefinementTreeCompose history (fun _ => step)
        let joinedBranch (branch : step.Branch) : joined.Branch :=
          q1217RefinementBranchCompose (fun _ => step) prior branch
        have next (branch : step.Branch) :
            ∃ tree : OperationTree data.incidence (Variables d data),
              tree.subCases ≤ 2 ^ fuel ∧ finishProperty gain ctx (branch.run current) tree := by
          obtain ⟨stepLegal, _newSound, _restricted, newGood, _, _, index, increasing, fixed, kept⟩ := outputs branch
          have improved : (goodPositions gain ctx current).card + 1 ≤
            (goodPositions gain ctx (branch.run current)).card :=
              new_credit_increases gain ctx atX bad newGood index increasing fixed kept
          have newCapacity : Fintype.card data.incidence.Atom ≤
              (goodPositions gain ctx (branch.run current)).card + fuel := by omega
          have joinedLegal : (joinedBranch branch).Legal ⟨q1217TallyComponents T, ctx.restriction⟩ :=
            (q1217_refinement_branch_compose_legal (fun _ => step) prior branch _).mpr ⟨legal, stepLegal⟩
          have same : (joinedBranch branch).run ⟨q1217TallyComponents T, ctx.restriction⟩ =
              branch.run current := q1217_refinement_branch_compose_run (fun _ => step) prior branch _
          simpa only [same] using ih joined (joinedBranch branch) joinedLegal (same.symm ▸ newCapacity)
        choose tails tailBound tailDone using next
        refine ⟨q1217RefinementTreeCompose step tails, ?_, ?_⟩
        · calc
            (q1217RefinementTreeCompose step tails).subCases ≤ step.subCases * 2 ^ fuel :=
              q1217_refinement_tree_compose_subCases step tails _ tailBound
            _ = 2 ^ (fuel + 1) := by rw [count, pow_succ, Nat.mul_comm]
        · intro branch
          obtain ⟨b, c, same, legalIff⟩ := q1217_refinement_tree_compose_decode step tails branch current
          obtain ⟨legalStep, _, restricted, _, elementaryStep, fourStep, index, increasing, _fixed, kept⟩ := outputs b
          obtain ⟨legalTail, soundTail, subsetTail, doneTail, creditsTail, elementaryTail, fourTail⟩ := tailDone b c
          refine ⟨legalIff.mpr ⟨legalStep, legalTail⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · rw [same]
            exact soundTail
          · rw [same]
            exact subsetTail.trans restricted
          · rw [same]
            exact doneTail
          · rw [same]
            exact credits_trans gain ctx ⟨index, increasing, kept⟩ creditsTail
          · rw [same]
            exact fun elementary => elementaryTail (elementaryStep elementary)
          · rw [same, fourTail, fourStep]

/-- All actual nonprimitive 33A components are made good by a finite legal
refinement of the same original tally. The old corrected good credits are
preserved injectively, the original atom set bounds the number of splits,
and no exceptional-pair budget or all-good conclusion is supplied. -/
theorem q1217_actual_free_finite_ov_refinement
    (source : MoleculeData) (wf : source.WellFormed) (regular : source.incidence.IsRegular)
    (full : source.IsFull)
    (forest : ∀ layer, source.ExactLayerClusterGraphIsForest wf layer)
    (A : Finset source.incidence.Atom) {d : ℕ} :
    let data := generalCutOutputData source wf A true
    ∀ (_D : data.incidence.SplittingData d) (epsilon : ℝ)
    (R : Set (Definition94Variables d data.incidence)) (gain : InitialGainSet data)
    (_phase : ∀ z ∈ R, ∀ e f,
      data.incidence.SameMaximalOvSegment e f → z.1 e = z.1 f)
    (_monotone : TimeMonotone data.incidence R)
    (T : data.incidence.proposition1217Tally) (_whole : T.start = Finset.univ),
    let ctx : GoodnessContext d data.incidence := ⟨epsilon, R, data.links, data.layers⟩
    ∃ tree : OperationTree data.incidence (Definition94Variables d data.incidence),
      tree.subCases ≤ 2 ^ Fintype.card data.incidence.Atom ∧
      ∀ branch : tree.Branch,
        branch.Legal ⟨q1217TallyComponents T, ctx.restriction⟩ ∧
        (branch.run ⟨q1217TallyComponents T, ctx.restriction⟩).molecule.Sound ∧
        (branch.run ⟨q1217TallyComponents T, ctx.restriction⟩).restriction ⊆ ctx.restriction ∧
        (∀ Y ∈ (branch.run ⟨q1217TallyComponents T, ctx.restriction⟩).molecule, Y.IsElementary) ∧
        GoodnessContext.fourCount (branch.run ⟨q1217TallyComponents T, ctx.restriction⟩).molecule = T.fourCount ∧
        (let output := branch.run ⟨q1217TallyComponents T, ctx.restriction⟩
         let outputCtx : GoodnessContext d data.incidence := { ctx with restriction := output.restriction }
         (∀ i X, output.molecule[i]? = some X → X.IsThirtyThreeA →
           ∀ n n', X.atoms = {n, n'} → data.incidence.OvParent n n' →
             ¬ data.incidence.PrimitivePair ctx.layers n n' →
             InitialGainGoodness.Component.IsGood gain outputCtx (output.molecule.take i) X) ∧
         ∃ index : ℕ → ℕ, StrictMono index ∧ ∀ j Y,
           (q1217TallyComponents T)[j]? = some Y →
           InitialGainGoodness.Component.IsGood gain ctx ((q1217TallyComponents T).take j) Y →
             ∃ Z, output.molecule[index j]? = some Z ∧
               InitialGainGoodness.Component.IsGood gain outputCtx (output.molecule.take (index j)) Z) := by
  intro data D epsilon R gain phase monotone T whole ctx
  obtain ⟨tree, bound, outputs⟩ := finish_actual source wf full forest A D epsilon R
    gain phase monotone T whole (Fintype.card data.incidence.Atom) .leaf .leaf True.intro
    (by change Fintype.card data.incidence.Atom ≤ _ + Fintype.card data.incidence.Atom; omega)
  have wfF := generalCutOutputData_wellFormed source wf A true
  have regularF := generalCutOutputData_isRegular source wf A regular true
  refine ⟨tree, bound, ?_⟩
  intro branch
  obtain ⟨legal, sound, subset, done, kept, elementary, four⟩ := outputs branch
  refine ⟨legal, sound, subset, elementary ?_, ?_, done, kept⟩
  · exact fun _ member => q1217_actual_tally_component_elementary wfF.linePathWellFormed
      wfF.parentAcyclic regularF T member
  · exact four.trans (q1217_actual_tally_context_four_count wfF.linePathWellFormed wfF.parentAcyclic regularF T)

end
end Boltzmann.HardSphere
