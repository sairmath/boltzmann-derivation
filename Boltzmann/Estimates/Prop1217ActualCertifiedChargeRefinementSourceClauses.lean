module

public import Boltzmann.Estimates.Prop1217ActualPrimitivePortCellSplitting
public import Boltzmann.Estimates.Prop1217ActualCertifiedChargeRefinement
public import Boltzmann.Estimates.Prop1217ActualPrimitivePortCellSplittingSourceClauses

/-!
# Certified actual finite Ov charge refinement

The measurable local Lemma 12.6 tree is retained at its construction site.
Its certificate follows the same finite fuel recursion as actual legality,
finished components and charge survival. The old un-certified existential
producer supplies the public position readers only; its chosen tree is not
used as a certificate source.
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

private def emptyCharges {data : MoleculeData} {d : ℕ} (gain : InitialGainSet data)
    (ctx : GoodnessContext d data.incidence) (mol : data.incidence.CutMolecule) : ℕ :=
  (q1217ActualRefinementChargedPositions gain ctx
    (⟨mol, ∅⟩ : OperationTree.State data.incidence (Variables d data))).card

private theorem compose_certified {M : RawIncidence} {V : Type} [MeasurableSpace V] :
    ∀ (tree : OperationTree M V) (next : tree.Branch → OperationTree M V),
      OperationTree.P818.SplitCertified tree →
      (∀ branch, OperationTree.P818.SplitCertified (next branch)) →
      OperationTree.P818.SplitCertified (q1217RefinementTreeCompose tree next)
  | .leaf, _, _, certified => certified .leaf
  | .cut _ _ tree, next, certified, tails =>
      compose_certified tree (fun branch => next (.cut branch)) certified
        (fun branch => tails (.cut branch))
  | .split _ _ trees, next, certified, tails =>
      ⟨certified.1, certified.2.1, fun j =>
        compose_certified (trees j) (fun branch => next (.split j branch))
          (certified.2.2 j) (fun branch => tails (.split j branch))⟩

private theorem mem_goodPositions {data : MoleculeData} {d : ℕ} (gain : InitialGainSet data)
    (ctx : GoodnessContext d data.incidence)
    (s : OperationTree.State data.incidence (Variables d data)) (i : ℕ) :
    i ∈ q1217ActualRefinementGoodPositions gain ctx s ↔ ∃ X, s.molecule[i]? = some X ∧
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
    (q1217ActualRefinementGoodPositions gain ctx s).card ≤ Fintype.card data.incidence.Atom :=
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
    (q1217ActualRefinementGoodPositions gain ctx before).card + 1 ≤ (q1217ActualRefinementGoodPositions gain ctx after).card := by
  have oldAbsent : i ∉ q1217ActualRefinementGoodPositions gain ctx before := by
    intro member
    obtain ⟨Y, atY, good⟩ := (mem_goodPositions gain ctx before i).mp member
    obtain rfl := Option.some.inj (atX.symm.trans atY)
    exact bad good
  have imageSubset : (q1217ActualRefinementGoodPositions gain ctx before).image index ⊆ q1217ActualRefinementGoodPositions gain ctx after := by
    intro k member
    obtain ⟨j, old, rfl⟩ := Finset.mem_image.mp member
    obtain ⟨Y, atY, good⟩ := (mem_goodPositions gain ctx before j).mp old
    exact (mem_goodPositions gain ctx after (index j)).mpr (kept j Y atY good)
  have newAbsent : i ∉ (q1217ActualRefinementGoodPositions gain ctx before).image index := by
    rintro member
    obtain ⟨j, old, same⟩ := Finset.mem_image.mp member
    have equal := increasing.injective (same.trans fixed.symm)
    exact oldAbsent (equal ▸ old)
  have newMember : i ∈ q1217ActualRefinementGoodPositions gain ctx after := by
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

private theorem mem_charges {data : MoleculeData} {d : ℕ} (gain : InitialGainSet data)
    (ctx : GoodnessContext d data.incidence)
    (s : OperationTree.State data.incidence (Variables d data)) (i : ℕ) :
    i ∈ q1217ActualRefinementChargedPositions gain ctx s ↔
      ∃ X, s.molecule[i]? = some X ∧
        (InitialGainGoodness.Component.IsGood gain (stateContext ctx s)
          (s.molecule.take i) X ∨ X.IsThirtyThreeA) := by
  constructor
  · exact fun h => (Finset.mem_filter.mp h).2
  · rintro ⟨X, member, charged⟩
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (List.getElem?_eq_some_iff.mp member).1, X, member, charged⟩

private def finishProperty {data : MoleculeData} {d : ℕ} (gain : InitialGainSet data)
    (ctx : GoodnessContext d data.incidence)
    (s : OperationTree.State data.incidence (Variables d data))
    (tree : OperationTree data.incidence (Variables d data)) : Prop :=
  ∀ branch : tree.Branch, branch.Legal s ∧ (branch.run s).molecule.Sound ∧
    (branch.run s).restriction ⊆ s.restriction ∧
    finished gain ctx (branch.run s) ∧ credits gain ctx s (branch.run s) ∧
    ((∀ Y ∈ s.molecule, Y.IsElementary) → ∀ Y ∈ (branch.run s).molecule, Y.IsElementary) ∧
    GoodnessContext.fourCount (branch.run s).molecule = GoodnessContext.fourCount s.molecule ∧
    (q1217ActualRefinementChargedPositions gain ctx s).card ≤
      (q1217ActualRefinementChargedPositions gain ctx (branch.run s)).card ∧
    (∀ Y ∈ (branch.run s).molecule, 2 ≤ Y.atoms.card → Y ∈ s.molecule) ∧
    emptyCharges gain ctx s.molecule ≤ emptyCharges gain ctx (branch.run s).molecule

private theorem good_restrict {M : RawIncidence} {d : ℕ} {ctx : GoodnessContext d M}
    {R : Set (Definition94Variables d M)} (subset : R ⊆ ctx.restriction)
    {earlier : M.CutMolecule} {Y : M.CutComponent} (good : ctx.IsGood earlier Y) :
    ({ ctx with restriction := R } : GoodnessContext d M).IsGood earlier Y := by
  rcases good with h | h | h | h | h
  · apply Or.inl
    obtain ⟨shape, n, atoms, e1, fixed, owner, cases⟩ := h
    refine ⟨shape, n, atoms, e1, fixed, owner, ?_⟩
    rcases cases with ⟨n', p, prior, time | rest⟩ | ⟨ei, ej, ends, velocity | position | linked⟩
    · exact Or.inl ⟨n', p, prior, Or.inl (fun z hz => time z (subset hz))⟩
    · obtain ⟨e, free, atN, serial, position | linked⟩ := rest
      · exact Or.inl ⟨n', p, prior, Or.inr ⟨e, free, atN, serial,
          Or.inl (fun z hz => position z (subset hz))⟩⟩
      · exact Or.inl ⟨n', p, prior, Or.inr ⟨e, free, atN, serial, Or.inr linked⟩⟩
    · exact Or.inr ⟨ei, ej, ends, Or.inl (fun z hz => velocity z (subset hz))⟩
    · exact Or.inr ⟨ei, ej, ends, Or.inr (Or.inl (fun z hz => position z (subset hz)))⟩
    · exact Or.inr ⟨ei, ej, ends, Or.inr (Or.inr linked)⟩
  · apply Or.inr ∘ Or.inl
    obtain ⟨shape, n, n', diff, atoms, e, e', fixed, owner, fixed', owner', cases⟩ := h
    refine ⟨shape, n, n', diff, atoms, e, e', fixed, owner, fixed', owner', ?_⟩
    rcases cases with position | velocity | time | layers
    · exact Or.inl (fun z hz => position z (subset hz))
    · exact Or.inr (Or.inl (fun z hz => velocity z (subset hz)))
    · exact Or.inr (Or.inr (Or.inl (fun z hz => time z (subset hz))))
    · exact Or.inr (Or.inr (Or.inr layers))
  · apply Or.inr ∘ Or.inr ∘ Or.inl
    obtain ⟨shape, n, n', diff, atoms, kind, kind', ⟨a, member, ei, ej, ends, velocity⟩, time⟩ := h
    exact ⟨shape, n, n', diff, atoms, kind, kind',
      ⟨a, member, ei, ej, ends, fun z hz => velocity z (subset hz)⟩,
      fun z hz => time z (subset hz)⟩
  · apply Or.inr ∘ Or.inr ∘ Or.inr ∘ Or.inl
    obtain ⟨shape, n, n', diff, atoms, e, e', free, owner, free', owner', becomes, position, velocity⟩ := h
    exact ⟨shape, n, n', diff, atoms, e, e', free, owner, free', owner', becomes,
      (fun z hz => position z (subset hz)), fun z hz => velocity z (subset hz)⟩
  · apply Or.inr ∘ Or.inr ∘ Or.inr ∘ Or.inr
    obtain ⟨shape, n, atoms, cases⟩ := h
    refine ⟨shape, n, atoms, ?_⟩
    rcases cases with ⟨n', p, prior, e, free, owner, position | linked⟩ |
      ⟨ei, ej, ends, velocity | position | linked⟩
    · exact Or.inl ⟨n', p, prior, e, free, owner, Or.inl (fun z hz => position z (subset hz))⟩
    · exact Or.inl ⟨n', p, prior, e, free, owner, Or.inr linked⟩
    · exact Or.inr ⟨ei, ej, ends, Or.inl (fun z hz => velocity z (subset hz))⟩
    · exact Or.inr ⟨ei, ej, ends, Or.inr (Or.inl (fun z hz => position z (subset hz)))⟩
    · exact Or.inr ⟨ei, ej, ends, Or.inr (Or.inr linked)⟩

private theorem proper_cut_later {M : RawIncidence} (mol : M.CutMolecule)
    {i j : ℕ} {X : M.CutComponent} (atX : mol[i]? = some X)
    {m : M.Atom} (proper : X.atoms \ {m} ≠ ∅) (later : i < j) :
    mol.take j = mol.take i ++ X :: (mol.drop (i + 1)).take (j - (i + 1)) ∧
    (mol.cutAt i {m}).take (j + 1) =
      mol.take i ++ X.piece {m} :: X.remainder {m} ::
        (mol.drop (i + 1)).take (j - (i + 1)) ∧
    (mol.cutAt i {m})[j + 1]? = mol[j]? := by
  have length := mol.length_take_of_getElem atX
  have drop : mol.drop i = X :: mol.drop (i + 1) := by
    rw [List.drop_eq_getElem?_toList_append, atX]
    rfl
  have old : mol.take j = mol.take i ++ X :: (mol.drop (i + 1)).take (j - (i + 1)) := by
    conv_lhs => rw [show j = i + (j - i) by omega, List.take_add]
    rw [drop, show j - i = (j - (i + 1)) + 1 by omega, List.take_succ_cons]
  have cut := mol.cutAt_eq_append_of_proper atX (Finset.singleton_ne_empty m) proper
  refine ⟨old, ?_, ?_⟩
  · rw [cut, List.append_assoc, List.take_append]
    simp only [length]
    rw [List.take_of_length_le (by omega : (mol.take i).length ≤ j + 1)]
    rw [show j + 1 - i = (j - (i + 1)) + 2 by omega]
    rfl
  · rw [cut, List.append_assoc, List.getElem?_append_right (by omega), length]
    change ((X.piece {m} :: X.remainder {m} :: mol.drop (i + 1))[j + 1 - i]?) = _
    rw [show j + 1 - i = (j - (i + 1)) + 2 by omega]
    simp only [List.getElem?_cons_succ, List.getElem?_drop]
    congr 1
    omega

private theorem restriction_subset {M : RawIncidence} {V : Type} :
    ∀ {tree : OperationTree M V} (branch : tree.Branch) (s : OperationTree.State M V),
      (branch.run s).restriction ⊆ s.restriction
  | _, .leaf, _ => Set.Subset.refl _
  | _, .cut branch, s => restriction_subset branch ⟨_, s.restriction⟩
  | .split _ cells _, .split j branch, s =>
      (restriction_subset branch ⟨s.molecule, s.restriction ∩ cells j⟩).trans Set.inter_subset_left

private theorem proper_cut_earlier {M : RawIncidence} (mol : M.CutMolecule)
    {i j : ℕ} {X : M.CutComponent} (atX : mol[i]? = some X)
    {m : M.Atom} (proper : X.atoms \ {m} ≠ ∅) (earlier : j < i) :
    (mol.cutAt i {m}).take j = mol.take j ∧ (mol.cutAt i {m})[j]? = mol[j]? := by
  have length := mol.length_take_of_getElem atX
  have cut := mol.cutAt_eq_append_of_proper atX (Finset.singleton_ne_empty m) proper
  constructor
  · rw [cut, List.append_assoc, List.take_append, List.take_take]
    simp only [length, show j - i = 0 by omega, List.take_zero, List.append_nil,
      Nat.min_eq_left (Nat.le_of_lt earlier)]
  · rw [cut, List.append_assoc, List.getElem?_append_left (by omega)]
    exact List.getElem?_take_of_lt earlier

private theorem cut_inventory {M : RawIncidence} (mol : M.CutMolecule)
    {i : ℕ} {X : M.CutComponent} (atX : mol[i]? = some X)
    (shape : X.IsThirtyThree) {m : M.Atom}
    (three : (X.piece {m}).IsThree) (two : (X.remainder {m}).IsTwo) :
    ((∀ Y ∈ mol, Y.IsElementary) → ∀ Y ∈ mol.cutAt i {m}, Y.IsElementary) ∧
    GoodnessContext.fourCount (mol.cutAt i {m}) = GoodnessContext.fourCount mol ∧
    (∀ Y ∈ mol.cutAt i {m}, 2 ≤ Y.atoms.card → Y ∈ mol) := by
  have rest : X.atoms \ {m} ≠ ∅ := by
    obtain ⟨a, atoms, _⟩ := two
    change (X.remainder {m}).atoms ≠ ∅
    rw [atoms]
    exact Finset.singleton_ne_empty a
  have cut := mol.cutAt_eq_append_of_proper atX (Finset.singleton_ne_empty m) rest
  have old : mol = mol.take i ++ X :: mol.drop (i + 1) := by
    have drop : mol.drop i = X :: mol.drop (i + 1) := by
      rw [List.drop_eq_getElem?_toList_append, atX]
      rfl
    calc
      mol = mol.take i ++ mol.drop i := (List.take_append_drop i mol).symm
      _ = _ := by rw [drop]
  have noOld : ¬ X.IsFour := by
    obtain ⟨a, b, different, atoms, _, _, _⟩ := shape
    have card : X.atoms.card = 2 := by rw [atoms]; simp [different]
    rintro ⟨c, singleton, _⟩
    rw [singleton, Finset.card_singleton] at card
    omega
  have noThree : ¬ (X.piece {m}).IsFour := by
    obtain ⟨a, atoms, degree⟩ := three
    rintro ⟨b, same, four⟩
    have equal : a = b := Finset.singleton_injective (atoms.symm.trans same)
    subst b
    omega
  have noTwo : ¬ (X.remainder {m}).IsFour := by
    obtain ⟨a, atoms, degree, _, _⟩ := two
    rintro ⟨b, same, four⟩
    have equal : a = b := Finset.singleton_injective (atoms.symm.trans same)
    subst b
    omega
  refine ⟨?_, ?_, ?_⟩
  · intro elementary Y member
    simp only [cut, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with (before | rfl | rfl) | after
    · exact elementary Y (List.mem_of_mem_take before)
    · exact Or.inr (Or.inl three)
    · exact Or.inl two
    · exact elementary Y (List.mem_of_mem_drop after)
  · have oldCount := congrArg GoodnessContext.fourCount old
    rw [cut, oldCount]
    simp [GoodnessContext.fourCount, noOld, noThree, noTwo]
  · intro Y member large
    simp only [cut, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with (before | rfl | rfl) | after
    · exact List.mem_of_mem_take before
    · obtain ⟨a, atoms, _⟩ := three
      rw [atoms, Finset.card_singleton] at large
      omega
    · obtain ⟨a, atoms, _⟩ := two
      rw [atoms, Finset.card_singleton] at large
      omega
    · exact List.mem_of_mem_drop after


private theorem charge_count_of_replacement {data : MoleculeData} {d : ℕ}
    (full : data.incidence.IsFull) (gain : InitialGainSet data)
    (ctx : GoodnessContext d data.incidence)
    (before after : OperationTree.State data.incidence (Variables d data))
    (restricted : after.restriction ⊆ before.restriction)
    (phase : ∀ z ∈ after.restriction, ∀ e f,
      data.incidence.SameMaximalOvSegment e f → z.1 e = z.1 f)
    {i : ℕ} {X : data.incidence.CutComponent} (atX : before.molecule[i]? = some X)
    (newGood : ∃ Y, after.molecule[i]? = some Y ∧
      (stateContext ctx after).IsGood (after.molecule.take i) Y)
    (replacement : after.molecule = before.molecule ∨
      ∃ m, after.molecule = before.molecule.cutAt i {m} ∧
        (X.piece {m}).IsThree ∧ (X.remainder {m}).IsTwo) :
    (q1217ActualRefinementChargedPositions gain ctx before).card ≤
      (q1217ActualRefinementChargedPositions gain ctx after).card := by
  have conclude (index : ℕ → ℕ) (increasing : StrictMono index)
      (kept : ∀ j Y, before.molecule[j]? = some Y →
        (InitialGainGoodness.Component.IsGood gain (stateContext ctx before)
          (before.molecule.take j) Y ∨ Y.IsThirtyThreeA) →
        ∃ Z, after.molecule[index j]? = some Z ∧
          (InitialGainGoodness.Component.IsGood gain (stateContext ctx after)
            (after.molecule.take (index j)) Z ∨ Z.IsThirtyThreeA)) :
      (q1217ActualRefinementChargedPositions gain ctx before).card ≤
        (q1217ActualRefinementChargedPositions gain ctx after).card := by
    have subset : (q1217ActualRefinementChargedPositions gain ctx before).image index ⊆
        q1217ActualRefinementChargedPositions gain ctx after := by
      intro k member
      obtain ⟨j, old, rfl⟩ := Finset.mem_image.mp member
      obtain ⟨Y, atY, charged⟩ := (mem_charges gain ctx before j).mp old
      exact (mem_charges gain ctx after (index j)).mpr (kept j Y atY charged)
    simpa only [Finset.card_image_of_injective _ increasing.injective] using Finset.card_le_card subset
  rcases replacement with same | ⟨m, cut, _three, two⟩
  · apply conclude id strictMono_id
    intro j Y atY charged
    refine ⟨Y, ?_, ?_⟩
    · simpa only [same, id_eq] using atY
    · simp only [id_eq, same]
      rcases charged with good | shape
      · apply Or.inl
        rcases good with old | marked
        · exact Or.inl (good_restrict (ctx := stateContext ctx before) restricted old)
        · exact Or.inr marked
      · exact Or.inr shape
  · have proper : X.atoms \ {m} ≠ ∅ := by
      obtain ⟨a, atoms, _⟩ := two
      change (X.remainder {m}).atoms ≠ ∅
      rw [atoms]
      exact Finset.singleton_ne_empty a
    let index : ℕ → ℕ := fun j => if j ≤ i then j else j + 1
    have increasing : StrictMono index := by
      intro a b ordered
      simp only [index]
      split_ifs <;> omega
    apply conclude index increasing
    intro j Y atY charged
    rcases lt_trichotomy j i with earlier | rfl | later
    · obtain ⟨earlierPrefix, entry⟩ := proper_cut_earlier before.molecule atX proper earlier
      refine ⟨Y, ?_, ?_⟩
      · simp only [index, ite_eq_left (Nat.le_of_lt earlier), cut, entry]
        exact atY
      · simp only [index, ite_eq_left (Nat.le_of_lt earlier), cut, earlierPrefix]
        rcases charged with good | shape
        · apply Or.inl
          rcases good with old | marked
          · exact Or.inl (good_restrict (ctx := stateContext ctx before) restricted old)
          · exact Or.inr marked
        · exact Or.inr shape
    · obtain ⟨Y, atY, good⟩ := newGood
      refine ⟨Y, ?_, ?_⟩
      · simpa only [index, ite_eq_left (le_refl j)] using atY
      · simp only [index, ite_eq_left (le_refl j)]
        exact Or.inl (Or.inl good)
    · obtain ⟨oldPrefix, newPrefix, entry⟩ := proper_cut_later before.molecule atX proper later
      refine ⟨Y, ?_, ?_⟩
      · simp only [index, ite_eq_right (Nat.not_le_of_gt later), cut, entry]
        exact atY
      · simp only [index, ite_eq_right (Nat.not_le_of_gt later), cut, newPrefix]
        rcases charged with good | shape
        · apply Or.inl
          rw [oldPrefix] at good
          apply q1217_refinement_later_initial_gain_good_transport full
            (stateContext ctx after) gain phase _ _ _ _ _ two
          rcases good with old | marked
          · exact Or.inl (good_restrict (ctx := stateContext ctx before) restricted old)
          · exact Or.inr marked
        · exact Or.inr shape

private theorem empty_charge_count_of_replacement {data : MoleculeData} {d : ℕ}
    (full : data.incidence.IsFull) (gain : InitialGainSet data)
    (ctx : GoodnessContext d data.incidence)
    (before after : OperationTree.State data.incidence (Variables d data))
    {i : ℕ} {X : data.incidence.CutComponent} (atX : before.molecule[i]? = some X)
    (newGood : ∃ Y, after.molecule[i]? = some Y ∧
      (stateContext ctx after).IsGood (after.molecule.take i) Y)
    (replacement : after.molecule = before.molecule ∨
      ∃ m, after.molecule = before.molecule.cutAt i {m} ∧
        (X.piece {m}).IsThree ∧ (X.remainder {m}).IsTwo) :
    emptyCharges gain ctx before.molecule ≤ emptyCharges gain ctx after.molecule := by
  apply charge_count_of_replacement full gain ctx
    (⟨before.molecule, ∅⟩ : OperationTree.State data.incidence (Variables d data))
    (⟨after.molecule, ∅⟩ : OperationTree.State data.incidence (Variables d data))
    (Set.Subset.refl _) (fun _z hz => False.elim hz) atX ?_ replacement
  obtain ⟨Y, atY, good⟩ := newGood
  exact ⟨Y, atY, good_restrict (ctx := stateContext ctx after) (Set.empty_subset _) good⟩

private theorem step_good_certified
    (source : MoleculeData) (wf : source.WellFormed) (full : source.IsFull)
    (forest : ∀ layer, source.ExactLayerClusterGraphIsForest wf layer)
    (A : Finset source.incidence.Atom) {d : ℕ} :
    let data := generalCutOutputData source wf A true
    ∀ (_D : data.incidence.SplittingData d) (epsilon : ℝ)
    (R : Set (Definition94Variables d data.incidence))
    (gain : InitialGainSet data)
    (_phase : ∀ z ∈ R, ∀ e f,
      data.incidence.SameMaximalOvSegment e f → z.1 e = z.1 f)
    (_monotone : TimeMonotone data.incidence R)
    (T : data.incidence.proposition1217Tally) (_whole : T.start = Finset.univ)
    (history : OperationTree data.incidence (Definition94Variables d data.incidence))
    (prior : history.Branch) (_legalPrior : prior.Legal ⟨q1217TallyComponents T, R⟩)
    (i : ℕ) (X : data.incidence.CutComponent)
    (_atX : (prior.run ⟨q1217TallyComponents T, R⟩).molecule[i]? = some X)
    (_shape : X.IsThirtyThreeA) (n n' : data.incidence.Atom)
    (_pair : X.atoms = {n, n'}) (_parent : data.incidence.OvParent n n')
    (_nonprimitive : ¬ data.incidence.PrimitivePair data.layers n n'),
    let ctx : GoodnessContext d data.incidence := ⟨epsilon, R, data.links, data.layers⟩
    let current := prior.run ⟨q1217TallyComponents T, R⟩
    let currentCtx : GoodnessContext d data.incidence := { ctx with restriction := current.restriction }
    ∃ tree : OperationTree data.incidence (Definition94Variables d data.incidence),
      tree.subCases = 2 ∧ OperationTree.P818.SplitCertified tree ∧
      ∀ branch : tree.Branch,
        branch.Legal current ∧ (branch.run current).molecule.Sound ∧
        (branch.run current).restriction ⊆ current.restriction ∧
        (∃ Y, (branch.run current).molecule[i]? = some Y ∧
          ({ ctx with restriction := (branch.run current).restriction } :
            GoodnessContext d data.incidence).IsGood ((branch.run current).molecule.take i) Y) ∧
        ((branch.run current).molecule = current.molecule ∨
          ∃ m, (branch.run current).molecule = current.molecule.cutAt i {m} ∧
            (X.piece {m}).IsThree ∧ (X.remainder {m}).IsTwo) ∧
        ∃ index : ℕ → ℕ, StrictMono index ∧ index i = i ∧
          ∀ j Y, current.molecule[j]? = some Y →
            InitialGainGoodness.Component.IsGood gain currentCtx (current.molecule.take j) Y →
            ∃ Z, (branch.run current).molecule[index j]? = some Z ∧
              InitialGainGoodness.Component.IsGood gain
                ({ ctx with restriction := (branch.run current).restriction } :
                  GoodnessContext d data.incidence)
                ((branch.run current).molecule.take (index j)) Z := by
  intro data D epsilon R gain phase monotone T whole history prior legalPrior i X atX
    shape n n' pair parent nonprimitive ctx current currentCtx
  have fullData := ActualGeneralFreeFullness.generalCutOutput_free_isFull source wf A full
  have sound : current.molecule.Sound :=
    (q1217_actual_history_sound D T whole).2 history prior ctx.restriction legalPrior
  have priorSubset : current.restriction ⊆ ctx.restriction := restriction_subset prior _
  have currentTime : TimeMonotone data.incidence current.restriction :=
    fun z hz => monotone z (priorSubset hz)
  obtain ⟨shape33, m, k, different, atoms, two⟩ := shape
  let tree := data.incidence.lemma126Tree d ctx.epsilon current.restriction ctx.links ctx.layers
    X n n' i m
  obtain ⟨count, produced⟩ := q1217_actual_free_history_ov_refinement_tree
    source wf full forest A D epsilon R history prior T whole legalPrior currentTime
    i X atX shape33 m k different atoms two n n' pair parent nonprimitive
  have certified : OperationTree.P818.SplitCertified tree :=
    q1217_actual_lemma126_tree_splitCertified d data.incidence ctx.epsilon
      current.restriction ctx.links ctx.layers X n n' i m
  refine ⟨tree, count, certified, ?_⟩
  intro branch
  obtain ⟨legal, goodAtCut, unchanged | cut⟩ := produced branch
  · change (branch.run current).molecule = current.molecule at unchanged
    have restricted : (branch.run current).restriction ⊆ current.restriction := restriction_subset branch _
    refine ⟨legal, branch.sound_run current legal sound, restricted, goodAtCut, Or.inl unchanged,
      id, strictMono_id, rfl, ?_⟩
    intro j Y atY good
    refine ⟨Y, ?_, ?_⟩
    · rw [unchanged]
      exact atY
    · rw [unchanged]
      rcases good with old | marked
      · exact Or.inl (good_restrict (ctx := currentCtx) restricted old)
      · exact Or.inr marked
  · obtain ⟨cut, Z, atZ, twoZ⟩ := cut
    change (branch.run current).molecule = current.molecule.cutAt i {m} at cut
    have restricted : (branch.run current).restriction ⊆ current.restriction := restriction_subset branch _
    have proper : X.atoms \ {m} ≠ ∅ := by
      intro empty
      have included := Finset.sdiff_eq_empty_iff_subset.mp empty
      have member : k ∈ X.atoms := by rw [atoms]; simp
      have equal : k = m := Finset.mem_singleton.mp (included member)
      exact different equal.symm
    have normal : (X.remainder {m}).IsTwo := by
      have atRemainder := current.molecule.cutAt_getElem_remainder atX
        (Finset.singleton_ne_empty m) proper
      rw [cut] at atZ
      have equal := Option.some.inj (atRemainder.symm.trans atZ)
      exact equal.symm ▸ twoZ
    have three : (X.piece {m}).IsThree := by
      have mem : m ∈ X.atoms := by rw [atoms]; simp
      obtain ⟨a, b, _different, pairAtoms, _bond, atA, atB⟩ := shape33
      have deg : X.degree m = 3 := by
        rw [pairAtoms, Finset.mem_insert, Finset.mem_singleton] at mem
        rcases mem with rfl | rfl
        · exact atA
        · exact atB
      exact ⟨m, rfl, (CutComponent.degree_piece_singleton data.incidence fullData X m).trans deg⟩
    let index : ℕ → ℕ := fun j => if j ≤ i then j else j + 1
    have increasing : StrictMono index := by
      intro a b ordered
      simp only [index]
      split_ifs <;> omega
    refine ⟨legal, branch.sound_run current legal sound, restricted, goodAtCut, Or.inr ⟨m, cut, three, normal⟩,
      index, increasing, by simp [index], ?_⟩
    intro j Y atY good
    rcases lt_trichotomy j i with earlier | rfl | later
    · obtain ⟨samePrefix, entry⟩ := proper_cut_earlier current.molecule atX proper earlier
      refine ⟨Y, ?_, ?_⟩
      · simp only [index, ite_eq_left (Nat.le_of_lt earlier), cut, entry]
        exact atY
      · simp only [index, ite_eq_left (Nat.le_of_lt earlier), cut, samePrefix]
        rcases good with old | marked
        · exact Or.inl (good_restrict (ctx := currentCtx) restricted old)
        · exact Or.inr marked
    · obtain ⟨newY, atNew, newGood⟩ := goodAtCut
      refine ⟨newY, ?_, ?_⟩
      · simpa only [index, ite_eq_left (le_refl j)] using atNew
      · simp only [index, ite_eq_left (le_refl j)]
        exact Or.inl newGood
    · obtain ⟨oldPrefix, newPrefix, entry⟩ := proper_cut_later current.molecule atX proper later
      refine ⟨Y, ?_, ?_⟩
      · simp only [index, ite_eq_right (Nat.not_le_of_gt later), cut, entry]
        exact atY
      · simp only [index, ite_eq_right (Nat.not_le_of_gt later), cut, newPrefix]
        rw [oldPrefix] at good
        refine q1217_refinement_later_initial_gain_good_transport fullData
          ({ ctx with restriction := (branch.run current).restriction } : GoodnessContext d data.incidence) gain
          (fun z hz e f same => phase z (priorSubset (restricted hz)) e f same)
          _ _ _ _ _ normal ?_
        rcases good with old | marked
        · exact Or.inl (good_restrict (ctx := currentCtx) restricted old)
        · exact Or.inr marked


private theorem step_charge_actual
    (source : MoleculeData) (wf : source.WellFormed) (full : source.IsFull)
    (forest : ∀ layer, source.ExactLayerClusterGraphIsForest wf layer)
    (A : Finset source.incidence.Atom) {d : ℕ} :
    let data := generalCutOutputData source wf A true
    ∀ (_D : data.incidence.SplittingData d) (epsilon : ℝ)
    (R : Set (Definition94Variables d data.incidence))
    (gain : InitialGainSet data)
    (_phase : ∀ z ∈ R, ∀ e f,
      data.incidence.SameMaximalOvSegment e f → z.1 e = z.1 f)
    (_monotone : TimeMonotone data.incidence R)
    (T : data.incidence.proposition1217Tally) (_whole : T.start = Finset.univ)
    (history : OperationTree data.incidence (Definition94Variables d data.incidence))
    (prior : history.Branch) (_legalPrior : prior.Legal ⟨q1217TallyComponents T, R⟩)
    (i : ℕ) (X : data.incidence.CutComponent)
    (_atX : (prior.run ⟨q1217TallyComponents T, R⟩).molecule[i]? = some X)
    (_shape : X.IsThirtyThreeA) (n n' : data.incidence.Atom)
    (_pair : X.atoms = {n, n'}) (_parent : data.incidence.OvParent n n')
    (_nonprimitive : ¬ data.incidence.PrimitivePair data.layers n n'),
    let ctx : GoodnessContext d data.incidence := ⟨epsilon, R, data.links, data.layers⟩
    let current := prior.run ⟨q1217TallyComponents T, R⟩
    let currentCtx : GoodnessContext d data.incidence := { ctx with restriction := current.restriction }
    ∃ tree : OperationTree data.incidence (Definition94Variables d data.incidence),
      tree.subCases = 2 ∧ OperationTree.P818.SplitCertified tree ∧
      ∀ branch : tree.Branch,
        branch.Legal current ∧ (branch.run current).molecule.Sound ∧
        (branch.run current).restriction ⊆ current.restriction ∧
        (∃ Y, (branch.run current).molecule[i]? = some Y ∧
          ({ ctx with restriction := (branch.run current).restriction } :
            GoodnessContext d data.incidence).IsGood ((branch.run current).molecule.take i) Y) ∧
        ((∀ Y ∈ current.molecule, Y.IsElementary) →
          ∀ Y ∈ (branch.run current).molecule, Y.IsElementary) ∧
        GoodnessContext.fourCount (branch.run current).molecule =
          GoodnessContext.fourCount current.molecule ∧
        (q1217ActualRefinementChargedPositions gain ctx current).card ≤
          (q1217ActualRefinementChargedPositions gain ctx (branch.run current)).card ∧
        (∀ Y ∈ (branch.run current).molecule, 2 ≤ Y.atoms.card → Y ∈ current.molecule) ∧
        emptyCharges gain ctx current.molecule ≤
          emptyCharges gain ctx (branch.run current).molecule ∧
        ∃ index : ℕ → ℕ, StrictMono index ∧ index i = i ∧
          ∀ j Y, current.molecule[j]? = some Y →
            InitialGainGoodness.Component.IsGood gain currentCtx (current.molecule.take j) Y →
            ∃ Z, (branch.run current).molecule[index j]? = some Z ∧
              InitialGainGoodness.Component.IsGood gain
                ({ ctx with restriction := (branch.run current).restriction } :
                  GoodnessContext d data.incidence)
                ((branch.run current).molecule.take (index j)) Z := by
  intro data D epsilon R gain phase monotone T whole history prior legalPrior i X atX
    shape n n' pair parent nonprimitive ctx current currentCtx
  obtain ⟨tree, count, certified, outputs⟩ := step_good_certified
    source wf full forest A D epsilon R gain phase monotone T whole history prior legalPrior
    i X atX shape n n' pair parent nonprimitive
  have fullData := ActualGeneralFreeFullness.generalCutOutput_free_isFull source wf A full
  have priorSubset : current.restriction ⊆ R := restriction_subset prior _
  refine ⟨tree, count, certified, ?_⟩
  intro branch
  obtain ⟨legal, sound, restricted, good, replacement, index⟩ := outputs branch
  refine ⟨legal, sound, restricted, good, ?_, ?_, ?_, ?_, ?_, index⟩
  · rcases replacement with same | ⟨m, cut, three, two⟩
    · rw [same]
      exact fun elementary => elementary
    · rw [cut]
      exact (cut_inventory current.molecule atX shape.1 three two).1
  · rcases replacement with same | ⟨m, cut, three, two⟩
    · rw [same]
    · rw [cut]
      exact (cut_inventory current.molecule atX shape.1 three two).2.1
  · exact charge_count_of_replacement fullData gain ctx current (branch.run current)
      restricted (fun z hz e f same => phase z (priorSubset (restricted hz)) e f same)
      atX good replacement
  · rcases replacement with same | ⟨m, cut, three, two⟩
    · rw [same]
      exact fun _Y member _large => member
    · rw [cut]
      exact (cut_inventory current.molecule atX shape.1 three two).2.2
  · exact empty_charge_count_of_replacement fullData gain ctx current (branch.run current)
      atX good replacement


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
      Fintype.card data.incidence.Atom ≤ (q1217ActualRefinementGoodPositions gain ctx current).card + fuel →
      ∃ tree : OperationTree data.incidence (Variables d data),
        tree.subCases ≤ 2 ^ fuel ∧ OperationTree.P818.SplitCertified tree ∧
        finishProperty gain ctx current tree := by
  intro data D epsilon R gain phase monotone T whole ctx fuel
  induction fuel with
  | zero =>
      intro history prior legal current capacity
      have sound := (q1217_actual_history_sound D T whole).2 history prior ctx.restriction legal
      have done : finished gain ctx current := by
        intro i X atX shape n n' pair parent nonprimitive
        by_contra bad
        obtain ⟨tree, count, _certified, outputs⟩ := step_charge_actual source wf full forest A D epsilon R
          gain phase monotone T whole history prior legal i X atX shape n n' pair
          parent nonprimitive
        obtain ⟨branch⟩ := positive_branch tree (by omega)
        obtain ⟨_, newSound, _, newGood, _, _, _charge, _origins, _emptyCharge, index, increasing, fixed, kept⟩ := outputs branch
        have improved : (q1217ActualRefinementGoodPositions gain ctx current).card + 1 ≤
            (q1217ActualRefinementGoodPositions gain ctx (branch.run current)).card :=
              new_credit_increases gain ctx atX bad newGood index increasing fixed kept
        have bounded := good_capacity gain ctx (branch.run current) newSound
        omega
      refine ⟨.leaf, by simp [OperationTree.subCases], True.intro, ?_⟩
      intro branch
      cases branch
      exact ⟨True.intro, sound, Set.Subset.refl _, done, credits_refl gain ctx current, fun h => h, rfl, le_rfl, (fun _Y member _large => member), le_rfl⟩
  | succ fuel ih =>
      intro history prior legal current capacity
      have sound := (q1217_actual_history_sound D T whole).2 history prior ctx.restriction legal
      by_cases done : finished gain ctx current
      · refine ⟨.leaf, ?_, True.intro, ?_⟩
        · change 1 ≤ 2 ^ (fuel + 1)
          exact Nat.one_le_pow _ _ (by omega)
        · intro branch
          cases branch
          exact ⟨True.intro, sound, Set.Subset.refl _, done, credits_refl gain ctx current, fun h => h, rfl, le_rfl, (fun _Y member _large => member), le_rfl⟩
      · simp only [finished, not_forall] at done
        obtain ⟨i, X, atX, shape, n, n', pair, parent, nonprimitive, bad⟩ := done
        obtain ⟨step, count, certified, outputs⟩ := step_charge_actual source wf full forest A D epsilon R
          gain phase monotone T whole history prior legal i X atX shape n n' pair
          parent nonprimitive
        let joined := q1217RefinementTreeCompose history (fun _ => step)
        let joinedBranch (branch : step.Branch) : joined.Branch :=
          q1217RefinementBranchCompose (fun _ => step) prior branch
        have next (branch : step.Branch) :
            ∃ tree : OperationTree data.incidence (Variables d data),
              tree.subCases ≤ 2 ^ fuel ∧ OperationTree.P818.SplitCertified tree ∧
              finishProperty gain ctx (branch.run current) tree := by
          obtain ⟨stepLegal, _newSound, _restricted, newGood, _, _, _charge, _origins, _emptyCharge, index, increasing, fixed, kept⟩ := outputs branch
          have improved : (q1217ActualRefinementGoodPositions gain ctx current).card + 1 ≤
            (q1217ActualRefinementGoodPositions gain ctx (branch.run current)).card :=
              new_credit_increases gain ctx atX bad newGood index increasing fixed kept
          have newCapacity : Fintype.card data.incidence.Atom ≤
              (q1217ActualRefinementGoodPositions gain ctx (branch.run current)).card + fuel := by omega
          have joinedLegal : (joinedBranch branch).Legal ⟨q1217TallyComponents T, ctx.restriction⟩ :=
            (q1217_refinement_branch_compose_legal (fun _ => step) prior branch _).mpr ⟨legal, stepLegal⟩
          have same : (joinedBranch branch).run ⟨q1217TallyComponents T, ctx.restriction⟩ =
              branch.run current := q1217_refinement_branch_compose_run (fun _ => step) prior branch _
          simpa only [same] using ih joined (joinedBranch branch) joinedLegal (same.symm ▸ newCapacity)
        choose tails tailBound tailCertified tailDone using next
        refine ⟨q1217RefinementTreeCompose step tails, ?_,
          compose_certified step tails certified tailCertified, ?_⟩
        · calc
            (q1217RefinementTreeCompose step tails).subCases ≤ step.subCases * 2 ^ fuel :=
              q1217_refinement_tree_compose_subCases step tails _ tailBound
            _ = 2 ^ (fuel + 1) := by rw [count, pow_succ, Nat.mul_comm]
        · intro branch
          obtain ⟨b, c, same, legalIff⟩ := q1217_refinement_tree_compose_decode step tails branch current
          obtain ⟨legalStep, _, restricted, _, elementaryStep, fourStep, chargeStep, originsStep, emptyChargeStep, index, increasing, _fixed, kept⟩ := outputs b
          obtain ⟨legalTail, soundTail, subsetTail, doneTail, creditsTail, elementaryTail, fourTail, chargeTail, originsTail, emptyChargeTail⟩ := tailDone b c
          refine ⟨legalIff.mpr ⟨legalStep, legalTail⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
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
          · rw [same]
            exact chargeStep.trans chargeTail
          · rw [same]
            intro Y member large
            exact originsStep Y (originsTail Y member large) large
          · rw [same]
            exact emptyChargeStep.trans emptyChargeTail

/-- The same actual finite Ov refinement carries measurable split certificates
from its Lemma 12.6 trees through every finite composition. Every output is
legal, Sound and elementary; Four is unchanged, charges do not decrease,
and old corrected-good positions survive in order. The finished condition
uses this output's actual earlierPrefix and support. Large final pieces
retain their literal occurrence in the same input component list. -/
theorem q1217_actual_free_finite_ov_certified_charge_refinement_with_occurrences_and_empty_charges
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
      OperationTree.P818.SplitCertified tree ∧
      ∀ branch : tree.Branch,
        branch.Legal ⟨q1217TallyComponents T, ctx.restriction⟩ ∧
        (branch.run ⟨q1217TallyComponents T, ctx.restriction⟩).molecule.Sound ∧
        (branch.run ⟨q1217TallyComponents T, ctx.restriction⟩).restriction ⊆ ctx.restriction ∧
        (∀ Y ∈ (branch.run ⟨q1217TallyComponents T, ctx.restriction⟩).molecule, Y.IsElementary) ∧
        GoodnessContext.fourCount (branch.run ⟨q1217TallyComponents T, ctx.restriction⟩).molecule = T.fourCount ∧
        (q1217ActualRefinementChargedPositions gain ctx ⟨q1217TallyComponents T, ctx.restriction⟩).card ≤
          (q1217ActualRefinementChargedPositions gain ctx
            (branch.run ⟨q1217TallyComponents T, ctx.restriction⟩)).card ∧
        (let output := branch.run ⟨q1217TallyComponents T, ctx.restriction⟩
         let outputCtx : GoodnessContext d data.incidence := { ctx with restriction := output.restriction }
         ((∀ i X, output.molecule[i]? = some X → X.IsThirtyThreeA →
           ∀ n n', X.atoms = {n, n'} → data.incidence.OvParent n n' →
             ¬ data.incidence.PrimitivePair ctx.layers n n' →
             InitialGainGoodness.Component.IsGood gain outputCtx (output.molecule.take i) X) ∧
         ∃ index : ℕ → ℕ, StrictMono index ∧ ∀ j Y,
           (q1217TallyComponents T)[j]? = some Y →
           InitialGainGoodness.Component.IsGood gain ctx ((q1217TallyComponents T).take j) Y →
             ∃ Z, output.molecule[index j]? = some Z ∧
               InitialGainGoodness.Component.IsGood gain outputCtx (output.molecule.take (index j)) Z) ∧
         (∀ Y ∈ output.molecule, 2 ≤ Y.atoms.card → Y ∈ q1217TallyComponents T)) ∧
        (q1217ActualRefinementChargedPositions gain ctx
          ⟨q1217TallyComponents T, ∅⟩).card ≤
          (q1217ActualRefinementChargedPositions gain ctx
            ⟨(branch.run ⟨q1217TallyComponents T, ctx.restriction⟩).molecule, ∅⟩).card := by
  intro data D epsilon R gain phase monotone T whole ctx
  obtain ⟨tree, bound, certified, outputs⟩ := finish_actual source wf full forest A D epsilon R
    gain phase monotone T whole (Fintype.card data.incidence.Atom) .leaf .leaf True.intro
    (by change Fintype.card data.incidence.Atom ≤ _ + Fintype.card data.incidence.Atom; omega)
  have wfF := generalCutOutputData_wellFormed source wf A true
  have regularF := generalCutOutputData_isRegular source wf A regular true
  refine ⟨tree, bound, certified, ?_⟩
  intro branch
  obtain ⟨legal, sound, subset, done, kept, elementary, four, charge, origins, emptyCharge⟩ := outputs branch
  refine ⟨legal, sound, subset, elementary ?_, ?_, charge, ?_, emptyCharge⟩
  · exact fun _ member => q1217_actual_tally_component_elementary wfF.linePathWellFormed
      wfF.parentAcyclic regularF T member
  · exact four.trans (q1217_actual_tally_context_four_count wfF.linePathWellFormed wfF.parentAcyclic regularF T)
  · intro _output _outputCtx
    exact ⟨⟨done, kept⟩, origins⟩


/-- Exact occurrence projection from the same empty-charge-preserving execution. -/
theorem q1217_actual_free_finite_ov_certified_charge_refinement_with_occurrences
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
      OperationTree.P818.SplitCertified tree ∧
      ∀ branch : tree.Branch,
        branch.Legal ⟨q1217TallyComponents T, ctx.restriction⟩ ∧
        (branch.run ⟨q1217TallyComponents T, ctx.restriction⟩).molecule.Sound ∧
        (branch.run ⟨q1217TallyComponents T, ctx.restriction⟩).restriction ⊆ ctx.restriction ∧
        (∀ Y ∈ (branch.run ⟨q1217TallyComponents T, ctx.restriction⟩).molecule, Y.IsElementary) ∧
        GoodnessContext.fourCount (branch.run ⟨q1217TallyComponents T, ctx.restriction⟩).molecule = T.fourCount ∧
        (q1217ActualRefinementChargedPositions gain ctx ⟨q1217TallyComponents T, ctx.restriction⟩).card ≤
          (q1217ActualRefinementChargedPositions gain ctx
            (branch.run ⟨q1217TallyComponents T, ctx.restriction⟩)).card ∧
        (let output := branch.run ⟨q1217TallyComponents T, ctx.restriction⟩
         let outputCtx : GoodnessContext d data.incidence := { ctx with restriction := output.restriction }
         ((∀ i X, output.molecule[i]? = some X → X.IsThirtyThreeA →
           ∀ n n', X.atoms = {n, n'} → data.incidence.OvParent n n' →
             ¬ data.incidence.PrimitivePair ctx.layers n n' →
             InitialGainGoodness.Component.IsGood gain outputCtx (output.molecule.take i) X) ∧
         ∃ index : ℕ → ℕ, StrictMono index ∧ ∀ j Y,
           (q1217TallyComponents T)[j]? = some Y →
           InitialGainGoodness.Component.IsGood gain ctx ((q1217TallyComponents T).take j) Y →
             ∃ Z, output.molecule[index j]? = some Z ∧
               InitialGainGoodness.Component.IsGood gain outputCtx (output.molecule.take (index j)) Z) ∧
         (∀ Y ∈ output.molecule, 2 ≤ Y.atoms.card → Y ∈ q1217TallyComponents T)) := by
  intro _data D epsilon R gain phase monotone T whole _ctx
  obtain ⟨tree, bound, certified, outputs⟩ :=
    q1217_actual_free_finite_ov_certified_charge_refinement_with_occurrences_and_empty_charges source wf regular
      full forest A D epsilon R gain phase monotone T whole
  refine ⟨tree, bound, certified, ?_⟩
  intro branch
  obtain ⟨legal, sound, subset, elementary, four, charge, packet, _emptyCharge⟩ := outputs branch
  exact ⟨legal, sound, subset, elementary, four, charge, packet⟩





end
end Boltzmann.HardSphere
