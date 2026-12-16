module

public import Boltzmann.Molecule.ActualOperationLeaves
public import Boltzmann.Molecule.Cutting.OperationSequence

/-!
# Grafting one legacy cut into an actual cut tree

Locked source: arXiv:2408.07818v3, Definition 8.3, Definition 8.10 and
Definition 8.16, printed pages 68, 70 and 74.

The legacy skeleton of `Cutting/OperationSequence.lean` records the current
molecule as the list of its atom-nonempty components in `≺cut` order, and a
cut at position `k` replaces that component in place by its free piece
followed by its fixed remainder, dropping an atom-free side.  The actual cut
tree keeps every leaf.  This file defines the graft of one such cut into an
actual tree, at the `k`-th atom-nonempty leaf in the free-before-fixed order,
with the selection decoded into that leaf's own atoms, and proves that the
atom-nonempty leaf blocks of the grafted tree are exactly the skeleton's
`cutAt`.  Atom-free leaves are retained by the tree and simply do not appear
in the block list; they are where the isolated empty-edge spectators live.

No measure, mask or port statement is made here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualProfileCutTree.P818

open Classical ActualProfileCutTree ActualCutTreeFinalComponentOrder
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open ComponentRestrictionConstruction

noncomputable section

/-! ## Atom-nonempty leaf blocks -/

/-- A block list entry for a possibly empty atom set: the legacy `optional`
read on atom sets. -/
def optionalAtoms {α : Type*} [DecidableEq α] (S : Finset α) : List (Finset α) :=
  if S = ∅ then [] else [S]

theorem optionalAtoms_of_ne {α : Type*} [DecidableEq α] {S : Finset α} (h : S ≠ ∅) :
    optionalAtoms S = [S] := by
  unfold optionalAtoms; rw [ite_eq_right h]

theorem optionalAtoms_of_eq {α : Type*} [DecidableEq α] {S : Finset α} (h : S = ∅) :
    optionalAtoms S = [] := by
  unfold optionalAtoms; rw [ite_eq_left h]

theorem optionalAtoms_map {α β : Type*} [DecidableEq α] [DecidableEq β] (e : α ↪ β) (S : Finset α) :
    (optionalAtoms S).map (Finset.map e) = optionalAtoms (S.map e) := by
  by_cases h : S = ∅
  · subst h
    simp [optionalAtoms]
  · rw [optionalAtoms_of_ne h, optionalAtoms_of_ne (by simpa using h)]
    rfl

/-- The embedding of a standalone output's atoms into the original atoms. -/
def outputAtomEmbedding (data : MoleculeData) (wf : data.WellFormed)
    (selection : Finset data.incidence.Atom) (side : Bool) :
    (generalCutOutputData data wf selection side).incidence.Atom ↪ data.incidence.Atom :=
  (generalCutOutputAtomEquiv data wf selection side).toEmbedding.trans
    (Function.Embedding.subtype _)

theorem outputAtomEmbedding_apply (data : MoleculeData) (wf : data.WellFormed)
    (selection : Finset data.incidence.Atom) (side : Bool)
    (atom : (generalCutOutputData data wf selection side).incidence.Atom) :
    outputAtomEmbedding data wf selection side atom =
      (generalCutOutputAtomEquiv data wf selection side atom).val := rfl

theorem outputAtomEmbedding_mem_iff (data : MoleculeData) (wf : data.WellFormed)
    (selection : Finset data.incidence.Atom) (side : Bool) (atom : data.incidence.Atom) :
    (∃ a, outputAtomEmbedding data wf selection side a = atom) ↔
      decide (atom ∈ selection) = side := by
  constructor
  · rintro ⟨a, rfl⟩
    exact (generalCutOutputAtomEquiv data wf selection side a).property
  · intro h
    exact ⟨(generalCutOutputAtomEquiv data wf selection side).symm ⟨atom, h⟩, by
      simp [outputAtomEmbedding_apply]⟩

/-- The atom-nonempty leaf blocks of an actual tree, in the free-before-fixed
order, each decoded to original atoms. -/
def blocks {data : MoleculeData} {wf : data.WellFormed} :
    CutTree data wf → List (Finset data.incidence.Atom)
  | .leaf data _ => optionalAtoms (Finset.univ : Finset data.incidence.Atom)
  | .cut selection free fixed =>
      (blocks free).map (Finset.map (outputAtomEmbedding _ _ selection true)) ++
        (blocks fixed).map (Finset.map (outputAtomEmbedding _ _ selection false))

/-- Every leaf of an untouched tree carries all original atoms. -/
theorem leafAtoms_leaf {data : MoleculeData} {wf : data.WellFormed}
    (leaf : LeafIndex (.leaf data wf)) : leafAtoms (.leaf data wf) leaf = Finset.univ := by
  ext atom
  simp only [mem_leafAtoms, Finset.mem_univ, iff_true]
  exact ⟨atom, rfl⟩

theorem leafList_leaf {data : MoleculeData} {wf : data.WellFormed} :
    leafList (.leaf data wf) = [()] := rfl

theorem leafList_cut {data : MoleculeData} {wf : data.WellFormed}
    {selection : Finset data.incidence.Atom}
    {free : CutTree (generalCutOutputData data wf selection true)
      (generalCutOutputData_wellFormed data wf selection true)}
    {fixed : CutTree (generalCutOutputData data wf selection false)
      (generalCutOutputData_wellFormed data wf selection false)} :
    leafList (.cut selection free fixed) =
      (leafList free).map Sum.inl ++ (leafList fixed).map Sum.inr := rfl

theorem leafAtoms_comp_inl {data : MoleculeData} {wf : data.WellFormed}
    {selection : Finset data.incidence.Atom}
    {free : CutTree (generalCutOutputData data wf selection true)
      (generalCutOutputData_wellFormed data wf selection true)}
    {fixed : CutTree (generalCutOutputData data wf selection false)
      (generalCutOutputData_wellFormed data wf selection false)} :
    (leafAtoms (.cut selection free fixed) ∘ Sum.inl) =
      Finset.map (outputAtomEmbedding data wf selection true) ∘ leafAtoms free := by
  funext leaf; exact leafAtoms_inl leaf

theorem leafAtoms_comp_inr {data : MoleculeData} {wf : data.WellFormed}
    {selection : Finset data.incidence.Atom}
    {free : CutTree (generalCutOutputData data wf selection true)
      (generalCutOutputData_wellFormed data wf selection true)}
    {fixed : CutTree (generalCutOutputData data wf selection false)
      (generalCutOutputData_wellFormed data wf selection false)} :
    (leafAtoms (.cut selection free fixed) ∘ Sum.inr) =
      Finset.map (outputAtomEmbedding data wf selection false) ∘ leafAtoms fixed := by
  funext leaf; exact leafAtoms_inr leaf

theorem filter_ne_empty_map {α β : Type*} [DecidableEq α] [DecidableEq β] (e : α ↪ β)
    (L : List (Finset α)) :
    (L.map (Finset.map e)).filter (· ≠ ∅) = (L.filter (· ≠ ∅)).map (Finset.map e) := by
  rw [List.filter_map]
  have hpred : ((fun x : Finset β => decide (x ≠ ∅)) ∘ Finset.map e) =
      fun x : Finset α => decide (x ≠ ∅) := by
    funext S
    simp [Function.comp, Finset.map_eq_empty]
  rw [hpred]

/-- The blocks are exactly the atom-nonempty leaf atom sets in leaf order. -/
theorem blocks_eq_filter_leafAtoms {data : MoleculeData} {wf : data.WellFormed} :
    (tree : CutTree data wf) →
      blocks tree = ((leafList tree).map (leafAtoms tree)).filter (· ≠ ∅)
  | .leaf data wf => by
      have hmap : (leafList (.leaf data wf)).map (leafAtoms (.leaf data wf)) =
          [(Finset.univ : Finset data.incidence.Atom)] := by
        have hsingle : (leafList (.leaf data wf)).map (leafAtoms (.leaf data wf)) =
            [leafAtoms (.leaf data wf) ()] := rfl
        rw [hsingle, leafAtoms_leaf]
      rw [hmap]
      by_cases h : (Finset.univ : Finset data.incidence.Atom) = ∅
      · show optionalAtoms _ = _
        rw [optionalAtoms_of_eq h]; simp [h]
      · show optionalAtoms _ = _
        rw [optionalAtoms_of_ne h]; simp [h]
  | .cut selection free fixed => by
      have hmap : (leafList (.cut selection free fixed)).map
          (leafAtoms (.cut selection free fixed)) =
          ((leafList free).map (leafAtoms free)).map
              (Finset.map (outputAtomEmbedding data wf selection true)) ++
            ((leafList fixed).map (leafAtoms fixed)).map
              (Finset.map (outputAtomEmbedding data wf selection false)) := by
        refine (congrArg (List.map (leafAtoms (.cut selection free fixed))) leafList_cut).trans ?_
        refine List.map_append.trans ?_
        refine congrArg₂ (· ++ ·) ?_ ?_
        · exact List.map_map.trans
            ((congrArg (fun f => List.map f (leafList free)) leafAtoms_comp_inl).trans
              List.map_map.symm)
        · exact List.map_map.trans
            ((congrArg (fun f => List.map f (leafList fixed)) leafAtoms_comp_inr).trans
              List.map_map.symm)
      rw [hmap, List.filter_append, filter_ne_empty_map, filter_ne_empty_map,
        ← blocks_eq_filter_leafAtoms free, ← blocks_eq_filter_leafAtoms fixed]
      rfl

/-! ## Decoding a selection into a child -/

/-- The atoms of a standalone output whose original atom lies in `A`. -/
def childSelection (data : MoleculeData) (wf : data.WellFormed)
    (selection : Finset data.incidence.Atom) (side : Bool)
    (A : Finset data.incidence.Atom) :
    Finset (generalCutOutputData data wf selection side).incidence.Atom :=
  Finset.univ.filter fun atom => outputAtomEmbedding data wf selection side atom ∈ A

theorem map_inter_childSelection (data : MoleculeData) (wf : data.WellFormed)
    (selection : Finset data.incidence.Atom) (side : Bool)
    (A : Finset data.incidence.Atom)
    (T : Finset (generalCutOutputData data wf selection side).incidence.Atom) :
    (T ∩ childSelection data wf selection side A).map (outputAtomEmbedding data wf selection side) =
      T.map (outputAtomEmbedding data wf selection side) ∩ A := by
  ext atom
  simp only [Finset.mem_map, Finset.mem_inter, childSelection, Finset.mem_filter,
    Finset.mem_univ, true_and]
  constructor
  · rintro ⟨a, ⟨ha, hA⟩, rfl⟩
    exact ⟨⟨a, ha, rfl⟩, hA⟩
  · rintro ⟨⟨a, ha, rfl⟩, hA⟩
    exact ⟨a, ⟨ha, hA⟩, rfl⟩

theorem map_sdiff_childSelection (data : MoleculeData) (wf : data.WellFormed)
    (selection : Finset data.incidence.Atom) (side : Bool)
    (A : Finset data.incidence.Atom)
    (T : Finset (generalCutOutputData data wf selection side).incidence.Atom) :
    (T \ childSelection data wf selection side A).map (outputAtomEmbedding data wf selection side) =
      T.map (outputAtomEmbedding data wf selection side) \ A := by
  ext atom
  simp only [Finset.mem_map, Finset.mem_sdiff, childSelection, Finset.mem_filter,
    Finset.mem_univ, true_and]
  constructor
  · rintro ⟨a, ⟨ha, hA⟩, rfl⟩
    exact ⟨⟨a, ha, rfl⟩, hA⟩
  · rintro ⟨⟨a, ha, rfl⟩, hA⟩
    exact ⟨a, ⟨ha, hA⟩, rfl⟩

/-- The whole standalone output, read in original atoms. -/
theorem map_univ_output (data : MoleculeData) (wf : data.WellFormed)
    (selection : Finset data.incidence.Atom) (side : Bool) :
    (Finset.univ : Finset (generalCutOutputData data wf selection side).incidence.Atom).map
        (outputAtomEmbedding data wf selection side) =
      Finset.univ.filter fun atom => decide (atom ∈ selection) = side := by
  ext atom
  simp only [Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_filter]
  exact outputAtomEmbedding_mem_iff data wf selection side atom

/-! ## The graft -/

/-- Graft the cut of `A` as free at the `k`-th atom-nonempty leaf, in the
free-before-fixed order; an out-of-range position leaves the tree unchanged. -/
def graftAt {data : MoleculeData} {wf : data.WellFormed} :
    (tree : CutTree data wf) → ℕ → Finset data.incidence.Atom → CutTree data wf
  | .leaf data wf, k, A =>
      if k = 0 ∧ (Finset.univ : Finset data.incidence.Atom) ≠ ∅ then
        .cut (Finset.univ.filter (· ∈ A)) (.leaf _ _) (.leaf _ _)
      else .leaf data wf
  | .cut selection free fixed, k, A =>
      if k < (blocks free).length then
        .cut selection (graftAt free k (childSelection _ _ selection true A)) fixed
      else
        .cut selection free
          (graftAt fixed (k - (blocks free).length) (childSelection _ _ selection false A))

/-- **The graft is the legacy in-place cut on atom-nonempty blocks.** -/
theorem blocks_graftAt {data : MoleculeData} {wf : data.WellFormed} :
    (tree : CutTree data wf) → (k : ℕ) → (A : Finset data.incidence.Atom) →
      (hk : k < (blocks tree).length) →
        blocks (graftAt tree k A) =
          (blocks tree).take k ++ optionalAtoms ((blocks tree)[k] ∩ A) ++
            optionalAtoms ((blocks tree)[k] \ A) ++ (blocks tree).drop (k + 1)
  | .leaf data wf, k, A, hk => by
      have hne : (Finset.univ : Finset data.incidence.Atom) ≠ ∅ := by
        intro h
        have : blocks (.leaf data wf) = [] := by
          show optionalAtoms _ = _
          exact optionalAtoms_of_eq h
        rw [this] at hk
        simp at hk
      have hblocks : blocks (.leaf data wf) = [Finset.univ] := by
        show optionalAtoms _ = _
        rw [optionalAtoms_of_ne hne]
      have hgraft : graftAt (.leaf data wf) k A =
          .cut (Finset.univ.filter (· ∈ A)) (.leaf _ _) (.leaf _ _) := by
        have hk0 : k = 0 := by
          rw [hblocks] at hk
          simpa using hk
        subst hk0
        simp [graftAt, hne]
      generalize hb : blocks (.leaf data wf) = L at hk ⊢
      rw [hb] at hblocks
      subst hblocks
      have hk0 : k = 0 := by simpa using hk
      subst hk0
      rw [hgraft]
      show (blocks (.leaf _ _)).map (Finset.map (outputAtomEmbedding _ _ _ true)) ++
          (blocks (.leaf _ _)).map (Finset.map (outputAtomEmbedding _ _ _ false)) = _
      simp only [List.take_zero, List.getElem_cons_zero, List.drop_succ_cons, List.drop_zero,
        List.nil_append, List.append_nil]
      show (optionalAtoms _).map (Finset.map (outputAtomEmbedding _ _ _ true)) ++
          (optionalAtoms _).map (Finset.map (outputAtomEmbedding _ _ _ false)) = _
      rw [optionalAtoms_map, optionalAtoms_map, map_univ_output, map_univ_output]
      congr 2
      · ext atom; simp
      · ext atom; simp
  | .cut selection free fixed, k, A, hk => by
      have hlen : (blocks (.cut selection free fixed)).length =
          (blocks free).length + (blocks fixed).length := by
        simp [blocks]
      by_cases hfree : k < (blocks free).length
      · have hgraft : graftAt (.cut selection free fixed) k A =
            .cut selection (graftAt free k (childSelection _ _ selection true A)) fixed := by
          simp [graftAt, hfree]
        rw [hgraft]
        show (blocks (graftAt free k (childSelection _ _ selection true A))).map
              (Finset.map (outputAtomEmbedding _ _ selection true)) ++
            (blocks fixed).map (Finset.map (outputAtomEmbedding _ _ selection false)) = _
        rw [blocks_graftAt free k _ hfree]
        simp only [List.map_append, List.map_take, List.map_drop, optionalAtoms_map,
          map_inter_childSelection, map_sdiff_childSelection]
        have hget : (blocks (.cut selection free fixed))[k] =
            (blocks free)[k].map (outputAtomEmbedding _ _ selection true) := by
          show ((blocks free).map (Finset.map (outputAtomEmbedding _ _ selection true)) ++
            (blocks fixed).map (Finset.map (outputAtomEmbedding _ _ selection false)))[k] = _
          rw [List.getElem_append_left (by simpa using hfree)]
          simp
        rw [hget]
        show _ = ((blocks free).map (Finset.map (outputAtomEmbedding _ _ selection true)) ++
            (blocks fixed).map (Finset.map (outputAtomEmbedding _ _ selection false))).take k ++
            _ ++ _ ++ ((blocks free).map (Finset.map (outputAtomEmbedding _ _ selection true)) ++
            (blocks fixed).map (Finset.map (outputAtomEmbedding _ _ selection false))).drop (k + 1)
        rw [List.take_append_of_le_length (by simpa using hfree.le),
          List.drop_append_of_le_length (by simpa using hfree)]
        simp only [List.append_assoc]
      · have hgraft : graftAt (.cut selection free fixed) k A =
            .cut selection free
              (graftAt fixed (k - (blocks free).length)
                (childSelection _ _ selection false A)) := by
          simp [graftAt, hfree]
        rw [hgraft]
        have hfixed : k - (blocks free).length < (blocks fixed).length := by
          rw [hlen] at hk; omega
        show (blocks free).map (Finset.map (outputAtomEmbedding _ _ selection true)) ++
            (blocks (graftAt fixed (k - (blocks free).length)
              (childSelection _ _ selection false A))).map
              (Finset.map (outputAtomEmbedding _ _ selection false)) = _
        rw [blocks_graftAt fixed _ _ hfixed]
        simp only [List.map_append, List.map_take, List.map_drop, optionalAtoms_map,
          map_inter_childSelection, map_sdiff_childSelection]
        have hget : (blocks (.cut selection free fixed))[k] =
            (blocks fixed)[k - (blocks free).length].map
              (outputAtomEmbedding _ _ selection false) := by
          show ((blocks free).map (Finset.map (outputAtomEmbedding _ _ selection true)) ++
            (blocks fixed).map (Finset.map (outputAtomEmbedding _ _ selection false)))[k] = _
          rw [List.getElem_append_right (by simpa using hfree)]
          simp
        rw [hget]
        show _ = ((blocks free).map (Finset.map (outputAtomEmbedding _ _ selection true)) ++
            (blocks fixed).map (Finset.map (outputAtomEmbedding _ _ selection false))).take k ++
            _ ++ _ ++ ((blocks free).map (Finset.map (outputAtomEmbedding _ _ selection true)) ++
            (blocks fixed).map (Finset.map (outputAtomEmbedding _ _ selection false))).drop (k + 1)
        have hle : ((blocks free).map (Finset.map (outputAtomEmbedding _ _ selection true))).length ≤ k := by
          simpa using not_lt.mp hfree
        rw [List.take_append, List.drop_append, List.take_of_length_le hle,
          List.drop_of_length_le (Nat.le_succ_of_le hle)]
        simp only [List.length_map, List.append_assoc, List.nil_append]
        have hidx : k + 1 - (blocks free).length = k - (blocks free).length + 1 := by
          have := not_lt.mp hfree
          omega
        rw [hidx]

/-! ## The legacy skeleton -/

open RawIncidence RawIncidence.CutMolecule in
/-- The legacy `optional` read on atom sets. -/
theorem map_atoms_optional {M : RawIncidence} (C : M.CutComponent) :
    (optional C).map CutComponent.atoms = optionalAtoms C.atoms := by
  by_cases h : C.atoms = ∅
  · rw [optional_of_eq C h, optionalAtoms_of_eq h]; rfl
  · rw [optional_of_ne C h, optionalAtoms_of_ne h]; rfl

open RawIncidence RawIncidence.CutMolecule in
/-- The legacy `cutAt` read on atom sets, at a legal position. -/
theorem map_atoms_cutAt {M : RawIncidence} (mol : M.CutMolecule) {k : ℕ}
    {C : M.CutComponent} (hC : mol[k]? = some C) (A : Finset M.Atom) (hA : A ⊆ C.atoms) :
    (mol.cutAt k A).map CutComponent.atoms =
      (mol.map CutComponent.atoms).take k ++ optionalAtoms (C.atoms ∩ A) ++
        optionalAtoms (C.atoms \ A) ++ (mol.map CutComponent.atoms).drop (k + 1) := by
  rw [mol.cutAt_eq_append hC A]
  simp only [List.map_append, map_atoms_optional, List.map_take, List.map_drop]
  have hpiece : (C.piece A).atoms = C.atoms ∩ A := by
    show A = C.atoms ∩ A
    exact (Finset.inter_eq_right.mpr hA).symm
  have hrem : (C.remainder A).atoms = C.atoms \ A := rfl
  rw [hpiece, hrem]

/-- The correspondence between an actual tree and a legacy molecule: the
atom-nonempty leaf blocks are the legacy components' atom sets, in order. -/
def Corresponds {data : MoleculeData} {wf : data.WellFormed} (tree : CutTree data wf)
    (mol : data.incidence.CutMolecule) : Prop :=
  mol.map RawIncidence.CutComponent.atoms = blocks tree

open RawIncidence RawIncidence.CutMolecule in
/-- **One legal legacy cut is one graft.** -/
theorem corresponds_graftAt {data : MoleculeData} {wf : data.WellFormed}
    {tree : CutTree data wf} {mol : data.incidence.CutMolecule}
    (h : Corresponds tree mol) {k : ℕ} {A : Finset data.incidence.Atom}
    (legal : mol.LegalCut k A) :
    Corresponds (graftAt tree k A) (mol.cutAt k A) := by
  obtain ⟨C, hC, hA⟩ := legal
  have hk : k < mol.length := (List.getElem?_eq_some_iff.mp hC).1
  have hklen : k < (blocks tree).length := by
    unfold Corresponds at h
    rw [← h, List.length_map]; exact hk
  unfold Corresponds
  rw [map_atoms_cutAt mol hC A hA, blocks_graftAt tree k A hklen]
  unfold Corresponds at h
  have hget : (blocks tree)[k] = C.atoms := by
    obtain ⟨hlt, heq⟩ := List.getElem?_eq_some_iff.mp hC
    calc (blocks tree)[k]
        = (mol.map CutComponent.atoms)[k]'(by rw [h]; exact hklen) :=
          List.getElem_of_eq h.symm hklen
      _ = C.atoms := by simp only [List.getElem_map, heq]
  rw [hget, ← h]

/-- The initial correspondence: the untouched tree and the whole molecule,
for a molecule with at least one atom. -/
theorem corresponds_leaf {data : MoleculeData} {wf : data.WellFormed}
    (hne : (Finset.univ : Finset data.incidence.Atom) ≠ ∅) :
    Corresponds (.leaf data wf) [RawIncidence.CutComponent.whole data.incidence] := by
  unfold Corresponds
  show [(RawIncidence.CutComponent.whole data.incidence).atoms] = optionalAtoms Finset.univ
  rw [optionalAtoms_of_ne hne]
  rfl

end

end Boltzmann.Molecule.ActualProfileCutTree.P818
