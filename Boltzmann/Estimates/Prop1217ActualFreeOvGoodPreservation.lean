module

public import Boltzmann.Estimates.Prop1217ActualHistorySound
public import Boltzmann.Estimates.Prop1217RefinementLivePortTransport
public import Boltzmann.Estimates.Prop1217ActualFreeOvRefinement

/-!
# Refining the next nonprimitive pair in the actual legal history

The current list is the literal result of a legal continuation from the
original tally. Sound and support restriction are produced from that
history. The next two-subcase refinement preserves existing corrected
good components through a strictly increasing index map, while creating
a good component at the chosen index. Same initial gain identities remain.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere
open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open MoleculeData.GeneralCutComponents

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

/-- A second or later Lemma 12.6 refinement runs on the actual current
history, produces its legal tree and preserves every prior corrected-good
credit by a strictly increasing index map. No all-good list, Sound target,
or complete cutting conclusion is supplied as an input. -/
theorem q1217_actual_free_history_ov_good_preservation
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
      tree.subCases = 2 ∧ ∀ branch : tree.Branch,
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
  refine ⟨tree, count, ?_⟩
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

end Boltzmann.HardSphere
