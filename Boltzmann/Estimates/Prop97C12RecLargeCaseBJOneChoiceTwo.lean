module

public import Boltzmann.Estimates.Prop97C12RecLargeSameOwnerSmallBottomChoiceTwoRootLedger
public import Boltzmann.Estimates.Prop97ActualSelectedLayerRootPaidCompletion
public import Boltzmann.Estimates.Prop97C12RecLargeChoiceTwoWord

/-!
# Choice 2 for `J_1` in Case B (cc, P12.11 / P12.5)

Locked arXiv:2408.07818v3, proof of Proposition 12.5, Choice 2 (printed
pp. 133-134), applied to the components of the unrefined layer `ℓ1` of
Proposition 12.11 that carry the exceptional `{33A}` pairs `J_1` of
Reduction 1; the cutting of each component is the one of the first case of
Proposition 12.11 (printed pp. 140-141: "we consider all the clusters forming
each component").

Let `selected` be layer components of the deletion target with their complete
owners (`owner`, injective on `selected`, read on every line through their
atoms).  The positive original clusters owned by them form the sub-family; one
root per owner gives one Choice 2 setup per owner that carries a positive
cluster (`C12ChoiceTwo.rootSetups`).  After those components are cut, the rest
of the molecule is cut by the strict-upper UP and fixed DOWN of
`q97_actual_selected_layer_complement_tally`.  The result is one complete
chain on the physical support of the prefix with

* `|Q| + r = Y` certified blocks, where `Y` counts the positive clusters owned
  by `selected` and `r ≤ |selected|` is the number of roots;
* `#{4} ≤ r + #comp(M_{>ℓ1}) + #comp(M)`.

Nonclaims: no Word, comparison of the choices or payment.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Proposition97Qualified

open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open scoped BigOperators

noncomputable section

open C12ChoiceTwo

/-- Every atom of a layer lies on an exact line of that layer. -/
private theorem exists_line_through (N : LabeledMolecule) (layer : AtomLayer N.data.layers.bounds)
    (a : N.data.incidence.Atom) (h : N.data.layers.atomLayer a = layer) :
    ∃ line : N.data.ExactLayerLine layer, N.data.incidence.AtomOnLine a line.1 := by
  let pair := N.data.incidence.bottomPortPair N.wellFormed.atomsHaveTwoBottomPorts a
  have on := N.data.atomOnLine_lineOfEdge_portEdge pair.first_mem
  exact ⟨N.data.exactLayerLineOfAtomOnLine N.wellFormed layer a h _ on, on⟩

/-- A complete owner read on the lines through the atoms of a nonempty layer
component is its raw owner. -/
private theorem owner_eq_raw (N : LabeledMolecule) (layer : AtomLayer N.data.layers.bounds)
    (c : N.data.incidence.BondComponent (N.data.layers.atomsAt layer))
    (o : N.data.ExactLayerComponent layer)
    (lines : ∀ a ∈ N.data.incidence.componentOfClass (N.data.layers.atomsAt layer) c,
      ∀ line : N.data.ExactLayerLine layer, N.data.incidence.AtomOnLine a line.val →
        N.data.exactLayerComponentOfLine layer line = o)
    (nonempty : (N.data.incidence.componentOfClass (N.data.layers.atomsAt layer) c).Nonempty) :
    o = c12_recLarge_same_owner_raw_component_owner N layer c := by
  obtain ⟨a, mem⟩ := nonempty
  obtain ⟨_, _, readLine, _⟩ := c12_recLarge_same_owner_raw_component_owner_readback N layer
  have h : N.data.layers.atomLayer a = layer :=
    (N.data.layers.mem_atomsAt layer a).mp (N.data.incidence.componentOfClass_subset _ _ mem)
  obtain ⟨line, on⟩ := exists_line_through N layer a h
  exact (lines a mem line on).symm.trans (readLine c ⟨a, mem⟩ line on)

/-- One root per value of a map. -/
private theorem roots_of_finset {α β : Type*} [DecidableEq β] (P : Finset α) (f : α → β) :
    ∃ roots : Finset α, roots ⊆ P ∧ Set.InjOn f roots ∧ roots.image f = P.image f ∧
      roots.card = (P.image f).card := by
  let image := P.image f
  have existsRoot (c : {c // c ∈ image}) : ∃ root, root ∈ P ∧ f root = c.val :=
    Finset.mem_image.mp c.property
  choose root member rootValue using existsRoot
  let roots := image.attach.image root
  have subset : roots ⊆ P := by
    intro r mem
    obtain ⟨c, _, same⟩ := Finset.mem_image.mp mem
    exact same ▸ member c
  have rootInjective : Function.Injective root := by
    intro c c' same
    apply Subtype.ext
    exact (rootValue c).symm.trans ((congrArg f same).trans (rootValue c'))
  have valueInjective : Set.InjOn f roots := by
    intro r first r' second same
    obtain ⟨c, _, hr⟩ := Finset.mem_image.mp first
    obtain ⟨c', _, hr'⟩ := Finset.mem_image.mp second
    have equal : c = c' := Subtype.ext
      ((rootValue c).symm.trans ((congrArg f hr).trans
        (same.trans ((congrArg f hr').symm.trans (rootValue c')))))
    rw [← hr, ← hr']
    exact congrArg root equal
  have imageEq : roots.image f = image := by
    ext c
    constructor
    · intro mem
      obtain ⟨r, mem, same⟩ := Finset.mem_image.mp mem
      exact Finset.mem_image.mpr ⟨r, subset mem, same⟩
    · intro mem
      let tagged : {c // c ∈ image} := ⟨c, mem⟩
      exact Finset.mem_image.mpr ⟨root tagged,
        Finset.mem_image.mpr ⟨tagged, Finset.mem_attach _ _, rfl⟩, rootValue tagged⟩
  refine ⟨roots, subset, valueInjective, imageEq, ?_⟩
  change (image.attach.image root).card = image.card
  rw [Finset.card_image_of_injective _ rootInjective, Finset.card_attach]

/-- **Choice 2 on the components carrying `J_1`, completed.** -/
theorem c12_recLarge_jOne_choice_two_chain
    {source : InitialGainMolecule} {family : Family} {d : ℕ} {epsilon : ℝ}
    (input : QualifiedSourceInput source family d epsilon)
    (N : LabeledMolecule) (trace : ODeletionPrefix source.molecule.data N.data)
    (one : AtomLayer source.molecule.data.layers.bounds)
    (sourceNoTwo : source.molecule.data.incidence.NoTwoOvSegments)
    (forest : source.molecule.data.ExactLayerClusterGraphIsForest source.molecule.wellFormed one) :
    let targetOne := AtomLayer.cast trace.bounds_eq one
    let Component := N.data.incidence.BondComponent (N.data.layers.atomsAt targetOne)
    let carrier := fun c : Component =>
      N.data.incidence.componentOfClass (N.data.layers.atomsAt targetOne) c
    let upper := Finset.univ.filter
      (fun a : N.data.incidence.Atom => targetOne.1 < (N.data.layers.atomLayer a).1)
    ∀ (selected : Finset Component) (owner : Component → N.data.ExactLayerComponent targetOne),
      Set.InjOn owner selected →
      (∀ c ∈ selected, ∀ a ∈ carrier c,
        ∀ line : N.data.ExactLayerLine targetOne,
          N.data.incidence.AtomOnLine a line.val →
          N.data.exactLayerComponentOfLine targetOne line = owner c) →
      (∀ c ∈ selected, (carrier c).Nonempty) →
    let Ypos := ∑ c ∈ selected, ((C12ChoiceTwo.positiveClusters source.molecule one).filter
        (fun cluster => C12ChoiceTwo.clusterOwner source.molecule N trace one cluster =
          owner c)).card
    ∃ (r : ℕ) (C : C12ChoiceTwo.Chain N.data epsilon
        (C12ChoiceTwo.physicalSupport input trace) Finset.univ ∅),
      r ≤ selected.card ∧ Fintype.card C.Q + r = Ypos ∧
      C.fourTotal ≤ r + N.data.incidence.bondComponentNumber upper +
        N.data.incidence.bondComponentNumber Finset.univ := by
  classical
  intro targetOne Component carrier upper selected owner injective lines nonempty Ypos
  let M := source.molecule
  let P := positiveClusters M one
  let own := clusterOwner M N trace one
  have full : N.data.IsFull := trace.target_isFull input.full
  have noTwo : N.data.incidence.NoTwoOvSegments := q1218_actual_prefix_noTwo trace sourceNoTwo
  obtain ⟨_rawInjective, rawMember, _, _⟩ :=
    c12_recLarge_same_owner_raw_component_owner_readback N targetOne
  have ownerRaw : ∀ c ∈ selected,
      owner c = c12_recLarge_same_owner_raw_component_owner N targetOne c :=
    fun c member => owner_eq_raw N targetOne c (owner c) (lines c member) (nonempty c member)
  -- The sub-family of positive clusters owned by `selected`.
  let fiber := fun c : Component => P.filter (fun σ => own σ = owner c)
  let sub := selected.biUnion fiber
  have fiberDisjoint : ∀ c ∈ selected, ∀ c' ∈ selected, c ≠ c' →
      Disjoint (fiber c) (fiber c') := by
    intro c cIn c' c'In ne
    rw [Finset.disjoint_left]
    intro σ first second
    obtain ⟨-, firstOwner⟩ := Finset.mem_filter.mp first
    obtain ⟨-, secondOwner⟩ := Finset.mem_filter.mp second
    exact ne (injective cIn c'In (firstOwner.symm.trans secondOwner))
  have subCard : sub.card = Ypos := Finset.card_biUnion fiberDisjoint
  have memSub : ∀ σ, σ ∈ sub ↔ ∃ c ∈ selected, σ ∈ P ∧ own σ = owner c := by
    intro σ
    simp only [sub, fiber, Finset.mem_biUnion, Finset.mem_filter]
  have subP : sub ⊆ P := by
    intro σ member
    obtain ⟨_, _, inP, _⟩ := (memSub σ).mp member
    exact inP
  -- One root per owner.
  obtain ⟨roots, rootsSub, rootsInjective, rootsImage, rootsCard⟩ := roots_of_finset sub own
  have subset : roots ⊆ positiveClusters M one := rootsSub.trans subP
  have imageSelected : sub.image own ⊆ selected.image owner := by
    intro o member
    obtain ⟨σ, σIn, rfl⟩ := Finset.mem_image.mp member
    obtain ⟨c, cIn, _, same⟩ := (memSub σ).mp σIn
    exact Finset.mem_image.mpr ⟨c, cIn, same.symm⟩
  have rootsLe : roots.card ≤ selected.card :=
    rootsCard.le.trans ((Finset.card_le_card imageSelected).trans Finset.card_image_le)
  -- The chain over the root setups.
  let Xs := rootSetups M N trace one forest roots subset
  obtain ⟨C₀, four₀, card₀⟩ := exists_physical_multi_chain input trace noTwo Xs Finset.univ
    (fun _ _ => ⟨fun _ _ _ _ x _ => Finset.mem_univ x, Finset.subset_univ _⟩)
    (rootSetups_pairwise M N trace one forest roots subset rootsInjective)
  -- Its certified blocks are the non-root clusters of the sub-family.
  have cyclicSum : (Xs.map fun X => Fintype.card X.Cyclic).sum = (sub \ roots).card := by
    have perRoot : (Xs.map fun X => Fintype.card X.Cyclic).sum =
        ∑ ρ ∈ roots, (P.filter fun other => own other = own ρ ∧ other ≠ ρ).card := by
      change ((rootSetups M N trace one forest roots subset).map
        fun X => Fintype.card X.Cyclic).sum = _
      unfold rootSetups
      rw [List.map_map, Finset.sum_map_toList]
      rw [Finset.sum_congr rfl fun ρ _ => card_cyclic_rootSetup M N trace one forest ρ.1
        (Finset.mem_filter.mp (subset ρ.2)).2]
      exact Finset.sum_attach roots (fun ρ => (P.filter fun other =>
        own other = own ρ ∧ other ≠ ρ).card)
    rw [perRoot]
    have disjoint : ∀ ρ ∈ roots, ∀ ρ' ∈ roots, ρ ≠ ρ' →
        Disjoint (P.filter fun other => own other = own ρ ∧ other ≠ ρ)
          (P.filter fun other => own other = own ρ' ∧ other ≠ ρ') := by
      intro ρ ρIn ρ' ρ'In ne
      rw [Finset.disjoint_left]
      intro σ first second
      obtain ⟨-, firstOwner, -⟩ := Finset.mem_filter.mp first
      obtain ⟨-, secondOwner, -⟩ := Finset.mem_filter.mp second
      exact ne (rootsInjective ρIn ρ'In (firstOwner.symm.trans secondOwner))
    rw [← Finset.card_biUnion disjoint]
    congr 1
    ext σ
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_sdiff]
    constructor
    · rintro ⟨ρ, ρIn, σP, same, ne⟩
      obtain ⟨c, cIn, _, ρOwner⟩ := (memSub ρ).mp (rootsSub ρIn)
      refine ⟨(memSub σ).mpr ⟨c, cIn, σP, same.trans ρOwner⟩, fun σIn => ?_⟩
      exact ne (rootsInjective σIn ρIn same)
    · rintro ⟨σIn, σNot⟩
      have member : own σ ∈ roots.image own := by
        rw [rootsImage]
        exact Finset.mem_image_of_mem _ σIn
      obtain ⟨ρ, ρIn, same⟩ := Finset.mem_image.mp member
      exact ⟨ρ, ρIn, subP σIn, same.symm, fun eq => σNot (eq ▸ ρIn)⟩
  -- The region of the chain is the union of the selected components that
  -- carry a positive cluster.
  let chosen := selected.filter (fun c => (fiber c).Nonempty)
  let region := (chosen.image carrier).biUnion id
  have regionEq : unionAtoms Xs = region := by
    ext x
    rw [mem_unionAtoms]
    simp only [region, Finset.mem_biUnion, Finset.mem_image, id]
    constructor
    · rintro ⟨X, XIn, xIn⟩
      obtain ⟨ρ, -, rfl⟩ := List.mem_map.mp XIn
      obtain ⟨h, component⟩ := (Setup.mem_atoms_iff _).mp xIn
      have atRoot : atomComponent N.data N.wellFormed targetOne x h = own ρ.1 := component
      obtain ⟨c, cIn, ρP, ρOwner⟩ := (memSub ρ.1).mp (rootsSub ρ.2)
      have cChosen : c ∈ chosen :=
        Finset.mem_filter.mpr ⟨cIn, ⟨ρ.1, Finset.mem_filter.mpr ⟨ρP, ρOwner⟩⟩⟩
      refine ⟨carrier c, ⟨c, cChosen, rfl⟩, ?_⟩
      exact (rawMember c x).mpr ⟨h, atRoot.trans (ρOwner.trans (ownerRaw c cIn))⟩
    · rintro ⟨B, ⟨c, cChosen, rfl⟩, xIn⟩
      obtain ⟨cIn, ⟨σ, σFiber⟩⟩ := Finset.mem_filter.mp cChosen
      obtain ⟨σP, σOwner⟩ := Finset.mem_filter.mp σFiber
      have σSub : σ ∈ sub := (memSub σ).mpr ⟨c, cIn, σP, σOwner⟩
      have member : own σ ∈ roots.image own := by
        rw [rootsImage]
        exact Finset.mem_image_of_mem _ σSub
      obtain ⟨ρ, ρIn, same⟩ := Finset.mem_image.mp member
      obtain ⟨h, atRaw⟩ := (rawMember c x).mp xIn
      refine ⟨rootSetup M N trace one forest ρ (Finset.mem_filter.mp (subset ρIn)).2,
        List.mem_map.mpr ⟨⟨ρ, ρIn⟩, Finset.mem_toList.mpr (Finset.mem_attach _ _), rfl⟩, ?_⟩
      refine (Setup.mem_atoms_iff _).mpr ⟨h, ?_⟩
      change atomComponent N.data N.wellFormed targetOne x h = own ρ
      exact atRaw.trans ((ownerRaw c cIn).symm.trans (σOwner.symm.trans same.symm))
  -- The complement of the region.
  obtain ⟨suffix, suffixStart, suffixBudget, suffixShapes⟩ :=
    q97_actual_selected_layer_complement_tally N full noTwo targetOne chosen
  let S : Finset N.data.incidence.Atom := Finset.univ \ region
  let badFull : Finset (N.data.incidence.BondComponent Finset.univ) :=
    Finset.univ.filter fun c =>
      (∀ a ∈ N.data.incidence.toyBondComponentAtoms Finset.univ c,
        N.data.incidence.degreeIn Finset.univ a = 4) ∧
      N.data.incidence.toyBondComponentAtoms Finset.univ c ⊆ S
  have badFullLe : badFull.card ≤ N.data.incidence.bondComponentNumber Finset.univ := by
    calc
      badFull.card ≤ (Finset.univ : Finset (N.data.incidence.BondComponent Finset.univ)).card :=
        Finset.card_le_card (by intro c _member; exact Finset.mem_univ c)
      _ = N.data.incidence.bondComponentNumber Finset.univ := by
        simp only [Finset.card_univ, bondComponentNumber]
  have suffixFourLe : suffix.fourCount ≤ N.data.incidence.bondComponentNumber upper +
      N.data.incidence.bondComponentNumber Finset.univ :=
    suffixBudget.trans (Nat.add_le_add_left badFullLe _)
  let prefixChain : Chain N.data epsilon (physicalSupport input trace) Finset.univ S :=
    C₀.castTarget (congrArg (fun Z : Finset N.data.incidence.Atom => Finset.univ \ Z) regionEq)
  let suffixRaw : Chain N.data epsilon (physicalSupport input trace)
      suffix.toproposition1217Run.start suffix.toproposition1217Run.remaining :=
    Chain.ofRun suffix.toproposition1217Run suffixShapes
  let suffixChain : Chain N.data epsilon (physicalSupport input trace) S ∅ :=
    (suffixRaw.castSource suffixStart).castTarget suffix.complete
  have suffixChainFour : suffixChain.fourTotal = suffix.fourCount := by
    change suffixRaw.fourTotal = suffix.fourCount
    exact Chain.fourTotal_ofRun suffix.toproposition1217Run suffixShapes
  have suffixChainCard : Fintype.card suffixChain.Q = 0 := by
    change Fintype.card suffixRaw.Q = 0
    exact Chain.card_ofRun suffix.toproposition1217Run suffixShapes
  refine ⟨roots.card, prefixChain.append suffixChain, rootsLe, ?_, ?_⟩
  · rw [Chain.card_append, suffixChainCard, Nat.add_zero]
    change Fintype.card C₀.Q + roots.card = Ypos
    rw [card₀, cyclicSum, Finset.card_sdiff_add_card_eq_card rootsSub, subCard]
  · rw [Chain.fourTotal_append, suffixChainFour]
    have prefixFour : prefixChain.fourTotal ≤ roots.card := by
      change C₀.fourTotal ≤ roots.card
      rw [← rootSetups_length M N trace one forest roots subset]
      exact four₀
    omega

end

end Boltzmann.HardSphere.Proposition97Qualified
