module

public import Boltzmann.Estimates.Section15QuantitativeTreeNativeGoodness
public import Boltzmann.Estimates.Section15QuantitativeTreeListPositions
public import Boltzmann.Estimates.Section15QuantitativeTreeClassified
public import Boltzmann.Molecule.Cutting.Section15NativeCellGain

/-!
# Section 15 trees: the classification and counts of the native block

Source: arXiv:2408.07818v3, page 178 ("first cut `Mℓ` as free, then cut it
using Proposition 15.1"), Proposition 15.1 and equation (15.1) (printed page
177), Definition 9.4 and Remark 9.5 (printed pages 83--84).

Proposition 15.1 (`Section15NativeCellGain`) supplies, for one support, a
native cutting tree of its source `N`, an inventory of its leaves and their
Definition 9.4 classification.  The Chapter 15 word reads the leaves of that
tree as the legacy components `L = legacyLeaves base hN hC tree (root)` of the
class molecule `data` (`Section15QuantitativeTreeNativeRun`), in a legacy
goodness context whose restriction is read on `N` inside the native support.
This module proves, for this whole block:

* every component of `L`, read among the components listed before it, is
  good, normal or bad with the corrected initial-gain branch
  (`legacyLeaves_listClassified`);
* the native good count is at most the legacy good count of the block
  (`nativeGoodCount_le`), and the legacy `{4}` count of the block is at most
  the native bad count (`fourCount_le_nativeBadCount`).

Nonclaims: the other components of the word (the DOWN pieces of `M<ℓ`), the
word itself, the cells, the support and the estimate are not treated here;
nothing about Proposition 15.1 or 6.3 is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.Section15QuantitativeTree

open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open Boltzmann.Molecule.RawIncidence.CutComponent

noncomputable section
attribute [local instance] Classical.propDecidable

variable {N data : MoleculeData} {T : Finset data.incidence.Atom} {d : ℕ}
  (base : BaseCorrespondence N data.incidence T) (hN : N.WellFormed) (hC : N.IsCMolecule)
  (hdata : data.WellFormed) (hfull : data.IsFull)

/-- The legacy component of a realized leaf, if it has atoms. -/
def legacyOf (ro : RealizedOutput N d) : data.incidence.CutMolecule :=
  CutMolecule.optional (base.legacyState ro.S ro.B)

theorem legacyOf_length_le (ro : RealizedOutput N d) : (legacyOf base ro).length ≤ 1 := by
  unfold legacyOf CutMolecule.optional
  split_ifs <;> simp

theorem legacyOf_eq_of_ne (ro : RealizedOutput N d) (hB : ro.B ≠ ∅) :
    legacyOf base ro = [base.legacyState ro.S ro.B] := by
  apply CutMolecule.optional_of_ne
  rw [BaseCorrespondence.legacyState_atoms]
  intro h
  apply hB
  apply Finset.eq_empty_of_forall_notMem
  intro a ha
  have := (base.mem_image_iff ro.B a).mpr ha
  rw [h] at this
  exact Finset.notMem_empty _ this

theorem legacyOf_eq_singleton {ro : RealizedOutput N d} {x : data.incidence.CutComponent}
    (h : legacyOf base ro = [x]) : ro.B ≠ ∅ ∧ x = base.legacyState ro.S ro.B := by
  unfold legacyOf at h
  by_cases hempty : (base.legacyState ro.S ro.B).atoms = ∅
  · rw [CutMolecule.optional_of_eq _ hempty] at h
    exact absurd h (by simp)
  · rw [CutMolecule.optional_of_ne _ hempty] at h
    refine ⟨fun hB => hempty ?_, (List.singleton_inj.mp h).symm⟩
    rw [BaseCorrespondence.legacyState_atoms, hB]
    rfl

/-- A realized leaf with an output port has atoms. -/
theorem realized_B_ne_of_atom (ro : RealizedOutput N d) (a : ro.output.1.incidence.Atom) :
    ro.B ≠ ∅ :=
  Finset.ne_empty_of_mem (ro.realizes.atomOf_mem a)

include hN hC hdata hfull in
/-- **A native output read through a realized leaf matches its earlier legacy
component**: every free-end-or-bond port is read by a live legacy port. -/
theorem priorMatch_of_realized (ro : RealizedOutput N d) (e : Section15NativeOutput N d)
    (heq : e.1 = ro.output) (p : e.1.1.incidence.Port) (hp : e.IsFreeOrBond p) :
    ∃ p' : data.incidence.Port, (base.legacyState ro.S ro.B).IsLivePort p' ∧
      (∀ z : Definition73AllEdgeRealAssociatedVariables d data.incidence,
        (e.1.2 (base.reader z)).1 (e.1.1.incidence.portEdge p) = z.1 (data.incidence.portEdge p')) ∧
      (∀ z : Definition73AllEdgeRealAssociatedVariables d data.incidence,
        (e.1.2 (base.reader z)).2 (e.1.1.incidence.portAtom p) = z.2 (data.incidence.portAtom p')) := by
  obtain ⟨o, og⟩ := e
  simp only at heq
  subst heq
  have hM := hdata.linePathWellFormed
  have hacyclic := hdata.parentAcyclic
  have hreg := data.incidence.isRegular_of_isFull hfull
  refine ⟨base.portOf (ro.realizes.portOf p), ⟨?_, ?_⟩, fun z => ?_, fun z => ?_⟩
  · rw [portAtom_legacy base ro.realizes]
    exact mem_legacyState_atoms base ro.realizes _
  · rw [legacy_portForm base hN hC ro.realizes hM hacyclic hreg]
    rcases hp with h | h <;> rw [h] <;> exact fun hf => by cases hf
  · exact output_phase (out := ⟨ro.output, og⟩) base ro.realizes z p
  · rw [output_time (out := ⟨ro.output, og⟩) base ro.realizes z, portAtom_legacy base ro.realizes]

/-- A native good output has an atom. -/
theorem exists_atom_of_good {epsilon : ℝ}
    {support : Set (Definition73AllEdgeRealAssociatedVariables d N.incidence)}
    {prior : List (Section15NativeOutput N d)} {out : Section15NativeOutput N d}
    (hnoEmpty : out.1.1.incidence.emptyEndEdges = ∅)
    (good : Section15NativeOutput.Good epsilon support prior out) :
    Nonempty out.1.1.incidence.Atom := by
  obtain ⟨_, h3 | h33A | h33B | h44 | h4 | hE⟩ := good
  · obtain ⟨_, a, _, _⟩ := h3
    exact ⟨a⟩
  · obtain ⟨_, m, _, _, _, _⟩ := h33A
    exact ⟨m⟩
  · obtain ⟨_, m, _, _, _, _⟩ := h33B
    exact ⟨m⟩
  · obtain ⟨⟨m, _, _, _, _⟩, _⟩ := h44
    exact ⟨m⟩
  · obtain ⟨_, a, _, _⟩ := h4
    exact ⟨a⟩
  · obtain ⟨edge, _, hempty, _⟩ := hE
    have hmem : edge ∈ out.1.1.incidence.emptyEndEdges :=
      (mem_emptyEndEdges _ _).mpr hempty
    rw [hnoEmpty] at hmem
    exact absurd hmem (Finset.notMem_empty _)

section Context

variable (gain : InitialGainSet data) (ctx : GoodnessContext d data.incidence)
  (support : Set (Definition73AllEdgeRealAssociatedVariables d N.incidence))
  (hsupp : ∀ z ∈ ctx.restriction, base.reader z ∈ support)
  (hlinks : IsEmpty N.incidence.Link)
  (hshift : ∃ c : ℕ, ∀ a,
    (ctx.layers.atomLayer (base.atomOf a)).1 = (N.layers.atomLayer a).1 + c)

include hN hC hdata hfull hsupp hlinks hshift in
/-- **A native good output is a good legacy component.** -/
theorem legacy_isGood_of_good (ro : RealizedOutput N d) (out : Section15NativeOutput N d)
    (heq : out.1 = ro.output) (prior : List (Section15NativeOutput N d))
    (earlier : data.incidence.CutMolecule) (hprior : PriorMatch base prior earlier)
    (hnoEmpty : out.1.1.incidence.emptyEndEdges = ∅)
    (good : Section15NativeOutput.Good ctx.epsilon support prior out) :
    ctx.IsGood earlier (base.legacyState ro.S ro.B) := by
  obtain ⟨o, og⟩ := out
  simp only at heq
  subst heq
  have hM := hdata.linePathWellFormed
  have hacyclic := hdata.parentAcyclic
  have hreg := data.incidence.isRegular_of_isFull hfull
  obtain ⟨_, h3 | h33A | h33B | h44 | h4 | hE⟩ := good
  · exact Or.inl (legacy_isGoodThree base hN hC hM hacyclic hreg (out := ⟨ro.output, og⟩)
      ro.realizes ctx support hsupp prior earlier hprior hlinks h3)
  · exact Or.inr (Or.inl (legacy_isGoodThirtyThreeA base hN hC ro.realizes hM hacyclic hreg ctx
      support hsupp hshift h33A))
  · exact Or.inr (Or.inr (Or.inl (legacy_isGoodThirtyThreeB base hN hC ro.realizes hM hacyclic
      hreg ctx support hsupp h33B)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (legacy_isGoodFortyFour base hN hC hM hacyclic hreg
      (out := ⟨ro.output, og⟩) ro.realizes ctx support hsupp h44))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (legacy_isGoodFour base hN hC hM hacyclic hreg
      (out := ⟨ro.output, og⟩) ro.realizes ctx support hsupp prior earlier hprior hlinks h4))))
  · obtain ⟨edge, _, hempty, _⟩ := hE
    have hmem : edge ∈ ro.output.1.incidence.emptyEndEdges :=
      (mem_emptyEndEdges _ _).mpr hempty
    rw [hnoEmpty] at hmem
    exact absurd hmem (Finset.notMem_empty _)

include hN hC hdata hfull hsupp hlinks hshift in
/-- **A classified native output gives a classified legacy component.** -/
theorem legacy_classified_of_native (ro : RealizedOutput N d) (out : Section15NativeOutput N d)
    (heq : out.1 = ro.output) (prior : List (Section15NativeOutput N d))
    (earlier : data.incidence.CutMolecule) (hprior : PriorMatch base prior earlier)
    (hnoEmpty : out.1.1.incidence.emptyEndEdges = ∅)
    (hcls : Section15NativeOutput.Good ctx.epsilon support prior out ∨
      Section15NativeOutput.Normal ctx.epsilon support prior out ∨
      Section15NativeOutput.Bad out) :
    InitialGainGoodness.Component.IsGood gain ctx earlier (base.legacyState ro.S ro.B) ∨
      InitialGainGoodness.Component.IsNormal gain ctx earlier (base.legacyState ro.S ro.B) ∨
      GoodnessContext.IsBad (base.legacyState ro.S ro.B) := by
  rcases hcls with good | normal | bad
  · exact Or.inl (InitialGainGoodness.Component.good_of_old gain ctx
      (legacy_isGood_of_good base hN hC hdata hfull ctx support hsupp hlinks hshift ro out heq
        prior earlier hprior hnoEmpty good))
  · obtain ⟨o, og⟩ := out
    simp only at heq
    subst heq
    have hM := hdata.linePathWellFormed
    have hacyclic := hdata.parentAcyclic
    have hreg := data.incidence.isRegular_of_isFull hfull
    apply goodNormalBad_of_allowedShape
    obtain ⟨_, two | ⟨three, _⟩ | ⟨thirtyThreeA, _⟩⟩ := normal
    · exact Or.inl ((legacyState_isTwo_iff base hN hC ro.realizes hM hacyclic hreg).mpr two)
    · exact Or.inr (Or.inl ((legacyState_isThree_iff base hN hC ro.realizes hM hacyclic hreg).mpr
        three))
    · exact Or.inr (Or.inr (Or.inr ((legacyState_isThirtyThreeA_iff base hN hC ro.realizes hM
        hacyclic hreg).mpr thirtyThreeA)))
  · obtain ⟨o, og⟩ := out
    simp only at heq
    subst heq
    have hM := hdata.linePathWellFormed
    have hacyclic := hdata.parentAcyclic
    have hreg := data.incidence.isRegular_of_isFull hfull
    apply goodNormalBad_of_allowedShape
    obtain ⟨_, four | ⟨edge, _, hempty⟩⟩ := bad
    · exact Or.inr (Or.inr (Or.inl ((legacyState_isFour_iff base hN hC ro.realizes hM hacyclic
        hreg).mpr four)))
    · have hmem : edge ∈ ro.output.1.incidence.emptyEndEdges :=
        (mem_emptyEndEdges _ _).mpr hempty
      rw [hnoEmpty] at hmem
      exact absurd hmem (Finset.notMem_empty _)

end Context

/-! ## The whole native block -/

section Block

variable (tree : Section15NativeCutTree N.incidence d ⟨N, id⟩)
  (inventory : Section15QualifiedNativeInventory N d)
  (hleaves : inventory.outputs.map Sigma.fst = tree.leaves)
  (hnoEmpty : ∀ output ∈ inventory.outputs, output.1.1.incidence.emptyEndEdges = ∅)

/-- The realized leaves of the tree from the root. -/
abbrev rootLeaves : List (RealizedOutput N d) :=
  realizedLeaves hN hC tree (NativeRealizes.root N hN d)

include hleaves in
theorem outputs_length_eq : inventory.outputs.length = (rootLeaves hN hC tree).length := by
  have h := congrArg List.length
    (hleaves.trans (realizedLeaves_output hN hC tree (NativeRealizes.root N hN d)).symm)
  simpa only [List.length_map] using h

include hleaves in
theorem outputs_getElem_fst (i : ℕ) (h₁ : i < inventory.outputs.length)
    (h₂ : i < (rootLeaves hN hC tree).length) :
    (inventory.outputs[i]).1 = ((rootLeaves hN hC tree)[i]).output := by
  have h := hleaves.trans (realizedLeaves_output hN hC tree (NativeRealizes.root N hN d)).symm
  have hi := congrArg (fun l => l[i]?) h
  simp only [List.getElem?_map, List.getElem?_eq_getElem h₁, List.getElem?_eq_getElem h₂,
    Option.map_some, Option.some.injEq] at hi
  exact hi

include hN hC hdata hfull hleaves in
/-- **The earlier native outputs match the earlier legacy components.** -/
theorem priorMatch_take (i : ℕ) :
    PriorMatch base (inventory.outputs.take i)
      (((rootLeaves hN hC tree).take i).flatMap (legacyOf base)) := by
  intro e he p hp
  obtain ⟨i', hi', rfl⟩ := List.getElem_of_mem he
  rw [List.length_take] at hi'
  have hi'i : i' < i := lt_of_lt_of_le hi' (min_le_left _ _)
  have hi'n : i' < inventory.outputs.length := lt_of_lt_of_le hi' (min_le_right _ _)
  have hi'r : i' < (rootLeaves hN hC tree).length := by
    rw [← outputs_length_eq hN hC tree inventory hleaves]
    exact hi'n
  have heq : ((inventory.outputs.take i)[i']).1 = ((rootLeaves hN hC tree)[i']).output := by
    rw [List.getElem_take]
    exact outputs_getElem_fst hN hC tree inventory hleaves i' hi'n hi'r
  obtain ⟨p', hlive, hphase, htime⟩ :=
    priorMatch_of_realized base hN hC hdata hfull _ _ heq p hp
  have hB : ((rootLeaves hN hC tree)[i']).B ≠ ∅ := by
    obtain ⟨a, ha, _⟩ := Finset.mem_image.mp hlive.1
    exact Finset.ne_empty_of_mem ha
  refine ⟨base.legacyState ((rootLeaves hN hC tree)[i']).S ((rootLeaves hN hC tree)[i']).B, ?_, p',
    hlive, hphase, htime⟩
  apply List.mem_flatMap.mpr
  refine ⟨(rootLeaves hN hC tree)[i'], ?_, ?_⟩
  · exact List.mem_iff_getElem.mpr ⟨i', by rw [List.length_take]; omega,
      by rw [List.getElem_take]⟩
  · rw [legacyOf_eq_of_ne base _ hB]
    exact List.mem_singleton_self _

include hleaves in
/-- A realized leaf with atoms gives its native output a complete component. -/
theorem nonempty_component (i : ℕ) (h₁ : i < inventory.outputs.length)
    (h₂ : i < (rootLeaves hN hC tree).length) (hB : ((rootLeaves hN hC tree)[i]).B ≠ ∅) :
    Nonempty (inventory.outputs[i]).1.1.incidence.MoleculeComponent := by
  obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hB
  obtain ⟨a, -⟩ := ((rootLeaves hN hC tree)[i]).realizes.atomOf_surjOn x hx
  rw [outputs_getElem_fst hN hC tree inventory hleaves i h₁ h₂]
  exact ⟨((rootLeaves hN hC tree)[i]).output.1.incidence.moleculeComponentOfAtom
    ((rootLeaves hN hC tree)[i]).realizes.wellFormed.atomsHaveTwoBottomPorts a⟩

section Classification

variable (gain : InitialGainSet data) (ctx : GoodnessContext d data.incidence)
  (support : Set (Definition73AllEdgeRealAssociatedVariables d N.incidence))
  (hsupp : ∀ z ∈ ctx.restriction, base.reader z ∈ support)
  (hlinks : IsEmpty N.incidence.Link)
  (hshift : ∃ c : ℕ, ∀ a,
    (ctx.layers.atomLayer (base.atomOf a)).1 = (N.layers.atomLayer a).1 + c)

include hN hC hdata hfull hleaves hnoEmpty hsupp hlinks hshift in
/-- **Every component of the native block is good, normal or bad**, read among
the components listed before it, with the corrected initial-gain branch. -/
theorem legacyLeaves_listClassified
    (hclass : ∀ entry : Section15QualifiedNativeComponentPosition inventory,
      Section15NativeOutput.Good ctx.epsilon support (inventory.outputs.take entry.1.val)
          (inventory.outputs.get entry.1) ∨
        Section15NativeOutput.Normal ctx.epsilon support (inventory.outputs.take entry.1.val)
          (inventory.outputs.get entry.1) ∨
        Section15NativeOutput.Bad (inventory.outputs.get entry.1)) :
    ListClassified gain ctx (legacyLeaves base hN hC tree (NativeRealizes.root N hN d)) := by
  rw [legacyLeaves_eq_flatMap]
  change ListClassified gain ctx ((rootLeaves hN hC tree).flatMap (legacyOf base))
  intro j X hX
  have hj : j < ((rootLeaves hN hC tree).flatMap (legacyOf base)).length :=
    (List.getElem?_eq_some_iff.mp hX).1
  obtain ⟨i, hi, x, hx, hpos⟩ := ListPositions.exists_pos_of_lt (legacyOf base)
    (legacyOf_length_le base) (rootLeaves hN hC tree) hj
  obtain ⟨hB, hxdef⟩ := legacyOf_eq_singleton base hx
  have hXx : X = x := by
    rw [← hpos, ListPositions.getElem?_flatMap_pos (legacyOf base) _ hi hx] at hX
    exact (Option.some.inj hX).symm
  rw [hXx, hxdef, ← hpos, ListPositions.take_flatMap_pos (legacyOf base) _ hi]
  have hin : i < inventory.outputs.length := by
    rw [outputs_length_eq hN hC tree inventory hleaves]
    exact hi
  obtain ⟨c⟩ := nonempty_component hN hC tree inventory hleaves i hin hi hB
  have hcls := hclass ⟨⟨i, hin⟩, c⟩
  exact legacy_classified_of_native base hN hC hdata hfull gain ctx support hsupp hlinks hshift
    _ _ (outputs_getElem_fst hN hC tree inventory hleaves i hin hi) _ _
    (priorMatch_take base hN hC hdata hfull tree inventory hleaves i)
    (hnoEmpty _ (List.getElem_mem _)) hcls

include hN hC hdata hfull hleaves hnoEmpty hsupp hlinks hshift in
/-- **The native good count is at most the legacy good count of the block.** -/
theorem nativeGoodCount_le :
    section15QualifiedNativeGoodCount ctx.epsilon support inventory ≤
      goodPositionCount gain ctx (legacyLeaves base hN hC tree (NativeRealizes.root N hN d)) := by
  rw [legacyLeaves_eq_flatMap]
  change _ ≤ goodPositionCount gain ctx ((rootLeaves hN hC tree).flatMap (legacyOf base))
  set RL := rootLeaves hN hC tree with hRL
  set L := RL.flatMap (legacyOf base) with hL
  have hpos_mem : ∀ (i : ℕ) (hi : i < RL.length), RL[i].B ≠ ∅ →
      L[((RL.take i).flatMap (legacyOf base)).length]? =
        some (base.legacyState RL[i].S RL[i].B) := fun i hi hB =>
    ListPositions.getElem?_flatMap_pos (legacyOf base) RL hi (legacyOf_eq_of_ne base _ hB)
  unfold section15QualifiedNativeGoodCount goodPositionCount
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  refine le_of_le_of_eq ?_ (ListPositions.length_filter_range_eq_card L.length _).symm
  apply Finset.card_le_card_of_injOn
    (fun entry => ((RL.take entry.1.val).flatMap (legacyOf base)).length)
  · intro entry hentry
    have hgood := (Finset.mem_filter.mp hentry).2
    have hin : entry.1.val < inventory.outputs.length := entry.1.isLt
    have hi : entry.1.val < RL.length := by
      rw [← outputs_length_eq hN hC tree inventory hleaves]
      exact hin
    have heq := outputs_getElem_fst hN hC tree inventory hleaves entry.1.val hin hi
    have hB : RL[entry.1.val].B ≠ ∅ := by
      have hne := exists_atom_of_good (hnoEmpty _ (List.getElem_mem _)) hgood
      have ha : Nonempty RL[entry.1.val].output.1.incidence.Atom := by
        rw [← heq]
        exact hne
      obtain ⟨a'⟩ := ha
      exact realized_B_ne_of_atom _ a'
    have hmem := hpos_mem entry.1.val hi hB
    simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq]
    refine ⟨(List.getElem?_eq_some_iff.mp hmem).1,
      base.legacyState RL[entry.1.val].S RL[entry.1.val].B, hmem, ?_⟩
    rw [ListPositions.take_flatMap_pos (legacyOf base) _ hi]
    exact InitialGainGoodness.Component.good_of_old gain ctx
      (legacy_isGood_of_good base hN hC hdata hfull ctx support hsupp hlinks hshift _ _ heq _ _
        (priorMatch_take base hN hC hdata hfull tree inventory hleaves entry.1.val)
        (hnoEmpty _ (List.getElem_mem _)) hgood)
  · intro e₁ he₁ e₂ he₂ hpos
    obtain ⟨⟨i₁, hi₁⟩, c₁⟩ := e₁
    obtain ⟨⟨i₂, hi₂⟩, c₂⟩ := e₂
    have hgood₁ := (Finset.mem_filter.mp (Finset.mem_coe.mp he₁)).2
    have hgood₂ := (Finset.mem_filter.mp (Finset.mem_coe.mp he₂)).2
    have hr₁ : i₁ < RL.length := by
      rw [← outputs_length_eq hN hC tree inventory hleaves]
      exact hi₁
    have hr₂ : i₂ < RL.length := by
      rw [← outputs_length_eq hN hC tree inventory hleaves]
      exact hi₂
    have hB : ∀ (i : ℕ) (hin : i < inventory.outputs.length) (hi : i < RL.length),
        Section15NativeOutput.Good ctx.epsilon support (inventory.outputs.take i)
          (inventory.outputs.get ⟨i, hin⟩) → RL[i].B ≠ ∅ := by
      intro i hin hi hgood
      have hne := exists_atom_of_good (hnoEmpty _ (List.getElem_mem _)) hgood
      have ha : Nonempty RL[i].output.1.incidence.Atom := by
        rw [← outputs_getElem_fst hN hC tree inventory hleaves i hin hi]
        exact hne
      obtain ⟨a'⟩ := ha
      exact realized_B_ne_of_atom _ a'
    have hii : i₁ = i₂ := by
      by_contra hne
      rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
      · have := ListPositions.pos_lt (legacyOf base) RL hlt hr₁
          (legacyOf_eq_of_ne base _ (hB i₁ hi₁ hr₁ hgood₁))
        simp only at hpos
        omega
      · have := ListPositions.pos_lt (legacyOf base) RL hlt hr₂
          (legacyOf_eq_of_ne base _ (hB i₂ hi₂ hr₂ hgood₂))
        simp only at hpos
        omega
    subst hii
    have hc : c₁ = c₂ := inventory.component_unique ⟨i₁, hi₁⟩ c₁ c₂
    subst hc
    rfl

omit hnoEmpty in
include hN hC hleaves hdata hfull in
/-- **The legacy `{4}` count of the block is at most the native bad count.** -/
theorem fourCount_le_nativeBadCount :
    GoodnessContext.fourCount (legacyLeaves base hN hC tree (NativeRealizes.root N hN d)) ≤
      section15QualifiedNativeBadCount inventory := by
  have hM := hdata.linePathWellFormed
  have hacyclic := hdata.parentAcyclic
  have hreg := data.incidence.isRegular_of_isFull hfull
  rw [legacyLeaves_eq_flatMap]
  change GoodnessContext.fourCount ((rootLeaves hN hC tree).flatMap (legacyOf base)) ≤ _
  set RL := rootLeaves hN hC tree with hRL
  unfold GoodnessContext.fourCount section15QualifiedNativeBadCount
  rw [ListPositions.length_filter_flatMap (legacyOf base) (legacyOf_length_le base),
    ListPositions.length_filter_eq_card, ← Fintype.card_subtype, Nat.card_eq_fintype_card]
  -- every legacy four is a native bad entry at the same index
  have hfour : ∀ i : Fin RL.length, (∃ x ∈ legacyOf base RL[i], x.IsFour) →
      ∃ hin : i.val < inventory.outputs.length,
        Nonempty (inventory.outputs[i.val]).1.1.incidence.MoleculeComponent ∧
          Section15NativeOutput.Bad (inventory.outputs.get ⟨i.val, hin⟩) := by
    intro i ⟨x, hx, hxfour⟩
    have hin : i.val < inventory.outputs.length := by
      rw [outputs_length_eq hN hC tree inventory hleaves]
      exact i.isLt
    have hB : RL[i].B ≠ ∅ := by
      intro hB
      unfold legacyOf at hx
      rw [CutMolecule.optional_of_eq _ (by rw [BaseCorrespondence.legacyState_atoms, hB]; rfl)] at hx
      exact absurd hx (List.not_mem_nil)
    have hxeq : x = base.legacyState RL[i].S RL[i].B := by
      rw [legacyOf_eq_of_ne base _ hB, List.mem_singleton] at hx
      exact hx
    rw [hxeq] at hxfour
    have hpiece := (legacyState_isFour_iff base hN hC RL[i].realizes hM hacyclic hreg).mp hxfour
    have heq := outputs_getElem_fst hN hC tree inventory hleaves i.val hin i.isLt
    have hcomp := nonempty_component hN hC tree inventory hleaves i.val hin i.isLt hB
    refine ⟨hin, hcomp, ?_, Or.inl ?_⟩
    · rcases inventory.qualified _ (List.getElem_mem hin) with native | empty
      · exact native
      · obtain ⟨c⟩ := hcomp
        exact (empty.false c).elim
    · change (inventory.outputs[i.val]).1.1.incidence.PieceIsFour Finset.univ Finset.univ
      rw [heq]
      exact hpiece
  let g : {i : Fin RL.length // ∃ x ∈ legacyOf base RL[i], x.IsFour} →
      {entry : Section15QualifiedNativeComponentPosition inventory //
        Section15NativeOutput.Bad (inventory.outputs.get entry.1)} := fun i =>
    ⟨⟨⟨i.1.val, (hfour i.1 i.2).1⟩, (hfour i.1 i.2).2.1.some⟩, (hfour i.1 i.2).2.2⟩
  apply Fintype.card_le_of_injective g
  intro i₁ i₂ h
  have h1 := congrArg (fun e => e.1.1.val) h
  simp only [g] at h1
  exact Subtype.ext (Fin.ext h1)

end Classification

end Block

end
end Boltzmann.Estimates.Section15QuantitativeTree
