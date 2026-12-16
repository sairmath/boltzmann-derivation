module

public import Boltzmann.Molecule.Section14GeneralTreeSteps

/-!
# Section 14: the pinned-line angular identity of the actual backward prefix

Locked arXiv:2408.07818v3, Section 14.3 (the `rho = 0` sub-leading trees,
paid by the time factor), Proposition 14.3 Part 3, Definition 7.3, (7.15)
and Remark 7.7.

For a schedule in which every atom joins two different line classes
(`PrefixTree`, the `rho = 0` case) and a set of pinned lines with exactly one
line in every class after the first `count` atoms (`PrefixTransversal`), the
actual backward prefix kernel integrated over the phases of all unpinned
lines equals `epsilon^((d-1) count)` times the native angular integral of the
pinned-line realization `generalTreeRealize`, with the product of incoming
fluxes as density, for EVERY measurable test of the complete live tuple and
history (`generalTree_pinned_identity`).

The induction removes the highest remaining atom. If one of its owners is
pinned, the free step integrates the other owner's phase. Otherwise the pair
reversal turns the backward step into the forward contact law, the owner not
joined to a pinned line becomes pinned below the atom, and the contact step
integrates its phase at the anchor realized below the atom (locality of the
realization makes that anchor independent of the pinned phase).

No conditional law, physical trajectory or estimate is used.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Section14GeneralTree

open Classical MeasureTheory ProbabilityTheory BackwardPrefixSuccessor BackwardPrefixJoint BackwardPrefixBase
open FixedTopSlotSurface CollisionJointReversal
open scoped ENNReal InnerProductSpace

noncomputable section

variable {M : RawIncidence} {d : ℕ}

local notation "Lines" => Definition73LinePhaseConfiguration d M
local notation "Param" => ℝ × (HardSphere.CollisionNormal d × Velocity d)
local notation "angularVolume" => Measure.prod (volume : Measure ℝ)
  (Measure.prod (HardSphere.collisionSphereMeasure d) (volume : Measure (Velocity d)))

variable (schedule : M.Definition73AtomLinearization) (path : M.LinePathWellFormed)
  (presentations : M.Definition73AtomBranchPresentationFamily)

/-! ## The selected step under a transversal -/

theorem generalTreeSlot_of_first (count : ℕ) (index : Fin M.atomCount) {pins : Finset M.Line}
    (first : (actualBottomOwnerPair schedule presentations index).1 ∈ pins) :
    generalTreeSlot schedule presentations count index pins = 0 := by
  unfold generalTreeSlot
  rw [ite_eq_left first]

theorem generalTreeSlot_of_second (count : ℕ) (index : Fin M.atomCount) {pins : Finset M.Line}
    (first : (actualBottomOwnerPair schedule presentations index).1 ∉ pins)
    (second : (actualBottomOwnerPair schedule presentations index).2 ∈ pins) :
    generalTreeSlot schedule presentations count index pins = 1 := by
  unfold generalTreeSlot
  rw [ite_eq_right first, ite_eq_left second]

theorem generalTreeSlot_of_joined (count : ℕ) (index : Fin M.atomCount) {pins : Finset M.Line}
    (first : (actualBottomOwnerPair schedule presentations index).1 ∉ pins)
    (second : (actualBottomOwnerPair schedule presentations index).2 ∉ pins)
    (joined : ∃ pin ∈ pins, prefixRep schedule presentations count pin =
      prefixRep schedule presentations count (actualBottomOwnerPair schedule presentations index).1) :
    generalTreeSlot schedule presentations count index pins = 0 := by
  unfold generalTreeSlot
  rw [ite_eq_right first, ite_eq_right second, ite_eq_left joined]

theorem generalTreeSlot_of_not_joined (count : ℕ) (index : Fin M.atomCount) {pins : Finset M.Line}
    (first : (actualBottomOwnerPair schedule presentations index).1 ∉ pins)
    (second : (actualBottomOwnerPair schedule presentations index).2 ∉ pins)
    (joined : ¬ ∃ pin ∈ pins, prefixRep schedule presentations count pin =
      prefixRep schedule presentations count (actualBottomOwnerPair schedule presentations index).1) :
    generalTreeSlot schedule presentations count index pins = 1 := by
  unfold generalTreeSlot
  rw [ite_eq_right first, ite_eq_right second, ite_eq_right joined]

theorem generalTreeAnchor_of_slot_zero (count : ℕ) (index : Fin M.atomCount) {pins : Finset M.Line}
    (slot : generalTreeSlot schedule presentations count index pins = 0) :
    generalTreeAnchor schedule presentations count index pins = (actualBottomOwnerPair schedule presentations index).1 ∧
      generalTreeOther schedule presentations count index pins = (actualBottomOwnerPair schedule presentations index).2 := by
  unfold generalTreeAnchor generalTreeOther
  rw [ite_eq_left slot, ite_eq_left slot]
  exact ⟨rfl, rfl⟩

theorem generalTreeAnchor_of_slot_one (count : ℕ) (index : Fin M.atomCount) {pins : Finset M.Line}
    (slot : generalTreeSlot schedule presentations count index pins = 1) :
    generalTreeAnchor schedule presentations count index pins = (actualBottomOwnerPair schedule presentations index).2 ∧
      generalTreeOther schedule presentations count index pins = (actualBottomOwnerPair schedule presentations index).1 := by
  have ne : generalTreeSlot schedule presentations count index pins ≠ 0 := by
    rw [slot]
    decide
  unfold generalTreeAnchor generalTreeOther
  rw [ite_eq_right ne, ite_eq_right ne]
  exact ⟨rfl, rfl⟩

theorem generalTree_free_facts (count : ℕ) (lt : count < M.atomCount)
    (tree : PrefixTree schedule presentations) {pins : Finset M.Line}
    (transversal : PrefixTransversal schedule presentations (count + 1) pins)
    (pinned : (actualBottomOwnerPair schedule presentations ⟨count, lt⟩).1 ∈ pins ∨
      (actualBottomOwnerPair schedule presentations ⟨count, lt⟩).2 ∈ pins) :
    generalTreeAnchor schedule presentations count ⟨count, lt⟩ pins ∈ pins ∧
      generalTreeOther schedule presentations count ⟨count, lt⟩ pins ∉ pins ∧
      PrefixTransversal schedule presentations count
        (insert (generalTreeOther schedule presentations count ⟨count, lt⟩ pins) pins) := by
  have step := prefixTransversal_step schedule presentations count lt (tree ⟨count, lt⟩) transversal
  dsimp only at step
  by_cases first : (actualBottomOwnerPair schedule presentations ⟨count, lt⟩).1 ∈ pins
  · obtain ⟨hanchor, hother⟩ := generalTreeAnchor_of_slot_zero schedule presentations count ⟨count, lt⟩
      (generalTreeSlot_of_first schedule presentations count ⟨count, lt⟩ first)
    rw [hanchor, hother]
    exact ⟨first, (step.1 first).1, (step.1 first).2⟩
  · have second := pinned.resolve_left first
    obtain ⟨hanchor, hother⟩ := generalTreeAnchor_of_slot_one schedule presentations count ⟨count, lt⟩
      (generalTreeSlot_of_second schedule presentations count ⟨count, lt⟩ first second)
    rw [hanchor, hother]
    exact ⟨second, first, step.2.1 first second⟩

theorem generalTree_contact_facts (count : ℕ) (lt : count < M.atomCount)
    (tree : PrefixTree schedule presentations) {pins : Finset M.Line}
    (transversal : PrefixTransversal schedule presentations (count + 1) pins)
    (unpinned : ¬ ((actualBottomOwnerPair schedule presentations ⟨count, lt⟩).1 ∈ pins ∨
      (actualBottomOwnerPair schedule presentations ⟨count, lt⟩).2 ∈ pins)) :
    generalTreeAnchor schedule presentations count ⟨count, lt⟩ pins ∉ pins ∧
      generalTreeOther schedule presentations count ⟨count, lt⟩ pins ∉ pins ∧
      PrefixTransversal schedule presentations count
        (insert (generalTreeOther schedule presentations count ⟨count, lt⟩ pins) pins) ∧
      prefixRep schedule presentations count (generalTreeAnchor schedule presentations count ⟨count, lt⟩ pins) ≠
        prefixRep schedule presentations count (generalTreeOther schedule presentations count ⟨count, lt⟩ pins) := by
  have step := prefixTransversal_step schedule presentations count lt (tree ⟨count, lt⟩) transversal
  dsimp only at step
  have first : (actualBottomOwnerPair schedule presentations ⟨count, lt⟩).1 ∉ pins := fun h => unpinned (Or.inl h)
  have second : (actualBottomOwnerPair schedule presentations ⟨count, lt⟩).2 ∉ pins := fun h => unpinned (Or.inr h)
  have separated := tree ⟨count, lt⟩
  by_cases joined : ∃ pin ∈ pins, prefixRep schedule presentations count pin =
      prefixRep schedule presentations count (actualBottomOwnerPair schedule presentations ⟨count, lt⟩).1
  · obtain ⟨hanchor, hother⟩ := generalTreeAnchor_of_slot_zero schedule presentations count ⟨count, lt⟩
      (generalTreeSlot_of_joined schedule presentations count ⟨count, lt⟩ first second joined)
    rw [hanchor, hother]
    exact ⟨first, second, step.2.2.1 first second joined, separated⟩
  · obtain ⟨hanchor, hother⟩ := generalTreeAnchor_of_slot_one schedule presentations count ⟨count, lt⟩
      (generalTreeSlot_of_not_joined schedule presentations count ⟨count, lt⟩ first second joined)
    rw [hanchor, hother]
    exact ⟨second, first, step.2.2.2 first second joined, Ne.symm separated⟩

/-! ## Pinned readback -/

/-- **Pinned readback.** Under a transversal, the realization keeps every
pinned line at its pinned phase. -/
theorem generalTreeRealize_pinned (tree : PrefixTree schedule presentations) (epsilon : ℝ)
    (count : ℕ) (bound : count ≤ M.atomCount) (pins : Finset M.Line)
    (transversal : PrefixTransversal schedule presentations count pins) (base : Lines)
    (parameters : Fin count → Param) (line : M.Line) (pinned : line ∈ pins) :
    (generalTreeRealize schedule path presentations epsilon count bound pins base parameters).1.1 line =
      base line := by
  induction count generalizing pins base line with
  | zero => rfl
  | succ count ih =>
      have lt : count < M.atomCount := Nat.lt_of_succ_le bound
      have distinct : (actualBottomOwnerPair schedule presentations ⟨count, lt⟩).1 ≠
          (actualBottomOwnerPair schedule presentations ⟨count, lt⟩).2 :=
        actualBottomOwnerPair_distinct schedule path presentations ⟨count, lt⟩
      have order := generalTreeAnchor_other_owners schedule presentations count ⟨count, lt⟩ pins
      rw [generalTreeRealize_succ]
      split_ifs with pinnedOwner
      · obtain ⟨anchorPinned, otherFree, transversal'⟩ :=
          generalTree_free_facts schedule presentations count lt tree transversal pinnedOwner
        rw [generalTreeFreeCore_config]
        by_cases isOwner : line = (actualBottomOwnerPair schedule presentations ⟨count, lt⟩).1 ∨
            line = (actualBottomOwnerPair schedule presentations ⟨count, lt⟩).2
        · -- a pinned owner is the anchor
          have isAnchor : line = generalTreeAnchor schedule presentations count ⟨count, lt⟩ pins := by
            rcases order with ⟨_, hanchor, hother⟩ | ⟨_, hanchor, hother⟩
            · rcases isOwner with h | h
              · exact h.trans hanchor.symm
              · exact False.elim (otherFree (hother ▸ h ▸ pinned))
            · rcases isOwner with h | h
              · exact False.elim (otherFree (hother ▸ h ▸ pinned))
              · exact h.trans hanchor.symm
          rcases order with ⟨hslot, hanchor, hother⟩ | ⟨hslot, hanchor, hother⟩
          · rw [isAnchor, hanchor, Function.update_of_ne distinct, Function.update_self, hslot]
            rfl
          · rw [isAnchor, hanchor, Function.update_self, hslot]
            rfl
        · have n1 : line ≠ (actualBottomOwnerPair schedule presentations ⟨count, lt⟩).1 := fun h => isOwner (Or.inl h)
          have n2 : line ≠ (actualBottomOwnerPair schedule presentations ⟨count, lt⟩).2 := fun h => isOwner (Or.inr h)
          rw [Function.update_of_ne n2, Function.update_of_ne n1,
            ih (Nat.le_of_succ_le bound) _ transversal' _ (fun earlier => parameters earlier.castSucc) line
              (Finset.mem_insert_of_mem pinned),
            Function.update_of_ne n2, Function.update_of_ne n1]
      · obtain ⟨_, otherFree, transversal', _⟩ :=
          generalTree_contact_facts schedule presentations count lt tree transversal pinnedOwner
        rw [generalTreeContactCore_config]
        have n1 : line ≠ (actualBottomOwnerPair schedule presentations ⟨count, lt⟩).1 :=
          fun h => pinnedOwner (Or.inl (h ▸ pinned))
        have n2 : line ≠ (actualBottomOwnerPair schedule presentations ⟨count, lt⟩).2 :=
          fun h => pinnedOwner (Or.inr (h ▸ pinned))
        have nOther : line ≠ generalTreeOther schedule presentations count ⟨count, lt⟩ pins :=
          fun h => otherFree (h ▸ pinned)
        rw [Function.update_of_ne n2, Function.update_of_ne n1,
          ih (Nat.le_of_succ_le bound) _ transversal' _ (fun earlier => parameters earlier.castSucc) line
            (Finset.mem_insert_of_mem pinned),
          Function.update_of_ne nOther]

/-! ## The two sides of the identity -/

/-- The backward prefix integrated over exactly the unpinned lines. -/
def generalTreeHalf (epsilon : ℝ) (count : ℕ) (bound : count ≤ M.atomCount) (pins : Finset M.Line)
    (base : Lines) (F : Lines × Definition73GrowingHistoryPrefix d M count → ℝ≥0∞) : ℝ≥0∞ :=
  lmarginal (fun _ => (volume : Measure (PhasePoint d))) (Finset.univ \ pins)
    (fun Y => ∫⁻ history, F (Y, history) ∂backwardPrefixKernel schedule path presentations epsilon count bound Y)
    base

/-- The native angular side with the realization and its flux density. -/
def generalTreeAngular (epsilon : ℝ) (count : ℕ) (bound : count ≤ M.atomCount) (pins : Finset M.Line)
    (base : Lines) (F : Lines × Definition73GrowingHistoryPrefix d M count → ℝ≥0∞) : ℝ≥0∞ :=
  ENNReal.ofReal (epsilon ^ (d - 1)) ^ count * ∫⁻ parameters,
    (generalTreeRealize schedule path presentations epsilon count bound pins base parameters).2 *
      F (generalTreeRealize schedule path presentations epsilon count bound pins base parameters).1
    ∂Measure.pi (fun _ : Fin count => angularVolume)

private theorem pi_snoc {X : Type*} [MeasurableSpace X] (mu : Measure X) [SigmaFinite mu]
    (count : ℕ) {F : (Fin (count + 1) → X) → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ values, F values ∂Measure.pi (fun _ : Fin (count + 1) => mu)) =
      ∫⁻ last : X, ∫⁻ earlier : Fin count → X, F (Fin.snoc earlier last)
        ∂Measure.pi (fun _ : Fin count => mu) ∂mu := by
  let chart := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (count + 1) => X) (Fin.last count)
  have preserving := (measurePreserving_piFinSuccAbove (fun _ : Fin (count + 1) => mu) (Fin.last count)).symm
  calc
    _ = ∫⁻ pair : X × (Fin count → X), F (chart.symm pair)
        ∂mu.prod (Measure.pi (fun _ : Fin count => mu)) := (preserving.lintegral_comp hF).symm
    _ = ∫⁻ last : X, ∫⁻ earlier : Fin count → X, F (chart.symm (last, earlier))
        ∂Measure.pi (fun _ : Fin count => mu) ∂mu := lintegral_prod _ (hF.comp chart.symm.measurable).aemeasurable
    _ = _ := by
      apply lintegral_congr
      intro last
      apply lintegral_congr
      intro earlier
      exact congrArg F (Fin.insertNth_last' last earlier)

theorem lmarginal_const_mul (S : Finset M.Line) (c : ℝ≥0∞) (finite : c ≠ ⊤) (f : Lines → ℝ≥0∞) (base : Lines) :
    lmarginal (fun _ => (volume : Measure (PhasePoint d))) S (fun Y => c * f Y) base =
      c * lmarginal (fun _ => (volume : Measure (PhasePoint d))) S f base := by
  unfold lmarginal
  exact lintegral_const_mul' _ _ finite

theorem measurable_backward_integrand (epsilon : ℝ) (count : ℕ) (bound : count ≤ M.atomCount)
    {F : Lines × Definition73GrowingHistoryPrefix d M count → ℝ≥0∞} (hF : Measurable F) :
    Measurable (fun Y : Lines => ∫⁻ history, F (Y, history)
      ∂backwardPrefixKernel schedule path presentations epsilon count bound Y) := by
  letI := isSFiniteKernel_backwardPrefixKernel (d := d) schedule path presentations epsilon count bound
  exact hF.lintegral_kernel_prod_right'

/-- Two marginals agree when their integrands agree after integrating two
distinct unpinned coordinates. -/
theorem lmarginal_eq_of_pair (S : Finset M.Line) (first second : M.Line) (distinct : first ≠ second)
    (firstMem : first ∈ S) (secondMem : second ∈ S) {f g : Lines → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g)
    (pair : ∀ Y : Lines, (∫⁻ y1, ∫⁻ y2, f (Function.update (Function.update Y first y1) second y2)) =
      ∫⁻ y1, ∫⁻ y2, g (Function.update (Function.update Y first y1) second y2)) (base : Lines) :
    lmarginal (fun _ => (volume : Measure (PhasePoint d))) S f base =
      lmarginal (fun _ => (volume : Measure (PhasePoint d))) S g base := by
  have firstMem' : first ∈ S.erase second := Finset.mem_erase.mpr ⟨distinct, firstMem⟩
  have inner (h : Lines → ℝ≥0∞) (hh : Measurable h) :
      Measurable (fun x : Lines => ∫⁻ y2, h (Function.update x second y2)) :=
    (hh.comp (measurable_update' (a := second))).lintegral_prod_right'
  rw [lmarginal_erase' _ hf secondMem, lmarginal_erase' _ (inner f hf) firstMem',
    lmarginal_erase' _ hg secondMem, lmarginal_erase' _ (inner g hg) firstMem']
  congr 1
  funext Y
  exact pair Y

theorem update_topAtSlot_eq (Y : Lines) (owners : M.Line × M.Line) (distinct : owners.1 ≠ owners.2)
    (slot : Fin 2) (anchor other : M.Line)
    (order : (slot = 0 ∧ anchor = owners.1 ∧ other = owners.2) ∨ (slot = 1 ∧ anchor = owners.2 ∧ other = owners.1))
    (z a b : PhasePoint d) :
    Function.update (Function.update (Function.update (Function.update Y owners.1 a) owners.2 b)
        owners.1 (topAtSlot slot (Y anchor) z).1) owners.2 (topAtSlot slot (Y anchor) z).2 =
      Function.update Y other z := by
  funext line
  rcases order with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · change Function.update (Function.update (Function.update (Function.update Y owners.1 a) owners.2 b)
      owners.1 (Y owners.1)) owners.2 z line = Function.update Y owners.2 z line
    by_cases h2 : line = owners.2
    · subst h2
      rw [Function.update_self, Function.update_self]
    · by_cases h1 : line = owners.1
      · subst h1
        rw [Function.update_of_ne h2, Function.update_self, Function.update_of_ne h2]
      · rw [Function.update_of_ne h2, Function.update_of_ne h1, Function.update_of_ne h2,
          Function.update_of_ne h1, Function.update_of_ne h2]
  · change Function.update (Function.update (Function.update (Function.update Y owners.1 a) owners.2 b)
      owners.1 z) owners.2 (Y owners.2) line = Function.update Y owners.1 z line
    by_cases h2 : line = owners.2
    · subst h2
      rw [Function.update_self, Function.update_of_ne (Ne.symm distinct)]
    · by_cases h1 : line = owners.1
      · subst h1
        rw [Function.update_of_ne h2, Function.update_self, Function.update_self]
      · rw [Function.update_of_ne h2, Function.update_of_ne h1, Function.update_of_ne h2,
          Function.update_of_ne h1, Function.update_of_ne h1]

theorem section14AngularDraw_flux_ne_top (kind : AtomKind) (slot : Fin 2) (epsilon : ℝ) (anchor : PhasePoint d)
    (parameters : Param) : (section14AngularDraw kind slot epsilon anchor parameters).2.2 ≠ ⊤ := by
  unfold section14AngularDraw
  exact ENNReal.ofReal_ne_top

/-! ## The free step of the induction -/

theorem generalTree_identity_free_step (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon) (count : ℕ)
    (bound : count + 1 ≤ M.atomCount) (pins : Finset M.Line) (base : Lines)
    {F : Lines × Definition73GrowingHistoryPrefix d M (count + 1) → ℝ≥0∞} (hF : Measurable F)
    (pinned : (actualBottomOwnerPair schedule presentations ⟨count, Nat.lt_of_succ_le bound⟩).1 ∈ pins ∨
      (actualBottomOwnerPair schedule presentations ⟨count, Nat.lt_of_succ_le bound⟩).2 ∈ pins)
    (anchorPinned : generalTreeAnchor schedule presentations count ⟨count, Nat.lt_of_succ_le bound⟩ pins ∈ pins)
    (otherFree : generalTreeOther schedule presentations count ⟨count, Nat.lt_of_succ_le bound⟩ pins ∉ pins)
    (ih : ∀ (base' : Lines) (F' : Lines × Definition73GrowingHistoryPrefix d M count → ℝ≥0∞), Measurable F' →
      generalTreeHalf schedule path presentations epsilon count (Nat.le_of_succ_le bound)
          (insert (generalTreeOther schedule presentations count ⟨count, Nat.lt_of_succ_le bound⟩ pins) pins) base' F' =
        generalTreeAngular schedule path presentations epsilon count (Nat.le_of_succ_le bound)
          (insert (generalTreeOther schedule presentations count ⟨count, Nat.lt_of_succ_le bound⟩ pins) pins) base' F') :
    generalTreeHalf schedule path presentations epsilon (count + 1) bound pins base F =
      generalTreeAngular schedule path presentations epsilon (count + 1) bound pins base F := by
  have lt : count < M.atomCount := Nat.lt_of_succ_le bound
  set index : Fin M.atomCount := ⟨count, lt⟩ with hindex
  set o := actualBottomOwnerPair schedule presentations index with ho
  have distinct : o.1 ≠ o.2 := actualBottomOwnerPair_distinct schedule path presentations index
  set kind := M.atomKind (schedule.atomAt index) with hkind
  set slot := generalTreeSlot schedule presentations count index pins with hslot
  set anchor := generalTreeAnchor schedule presentations count index pins with hanchor
  set other := generalTreeOther schedule presentations count index pins with hother
  set pins' := insert other pins with hpins'
  have order : (slot = 0 ∧ anchor = o.1 ∧ other = o.2) ∨ (slot = 1 ∧ anchor = o.2 ∧ other = o.1) :=
    generalTreeAnchor_other_owners schedule presentations count index pins
  have anchorOwner : anchor = o.1 ∨ anchor = o.2 := by
    rcases order with ⟨_, h, _⟩ | ⟨_, h, _⟩
    · exact Or.inl h
    · exact Or.inr h
  have otherOwner : other = o.1 ∨ other = o.2 := by
    rcases order with ⟨_, _, h⟩ | ⟨_, _, h⟩
    · exact Or.inr h
    · exact Or.inl h
  set c := ENNReal.ofReal (epsilon ^ (d - 1)) with hc
  let S := Finset.univ \ pins
  have otherMem : other ∈ S := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, otherFree⟩
  have hS' : S.erase other = Finset.univ \ pins' := sdiff_erase_eq_sdiff_insert pins other
  have anchorOut : anchor ∉ S.erase other := by
    rw [hS']
    intro member
    exact (Finset.mem_sdiff.mp member).2 (Finset.mem_insert_of_mem anchorPinned)
  have firstOut : o.1 ∉ S.erase other := by
    rw [hS']
    intro member
    apply (Finset.mem_sdiff.mp member).2
    rcases anchorOwner with h | h
    · exact Finset.mem_insert_of_mem (h ▸ anchorPinned)
    · rcases otherOwner with h' | h'
      · exact h' ▸ Finset.mem_insert_self _ _
      · exact False.elim (distinct (by
          rcases order with ⟨_, ha, hb⟩ | ⟨_, ha, hb⟩
          · exact False.elim (distinct (ha.symm.trans (h.trans rfl)))
          · exact False.elim (distinct (hb.symm.trans (h'.trans rfl)))))
  have secondOut : o.2 ∉ S.erase other := by
    rw [hS']
    intro member
    apply (Finset.mem_sdiff.mp member).2
    rcases order with ⟨_, ha, hb⟩ | ⟨_, ha, hb⟩
    · exact hb ▸ Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (ha ▸ anchorPinned)
  -- the draw at the pinned anchor phase of the base
  let draw := fun parameters : Param => section14AngularDraw kind slot epsilon (base anchor) parameters
  have hdraw : Measurable draw :=
    measurable_section14AngularDraw_of kind slot epsilon measurable_const measurable_id
  let pairAbove := fun parameters : Param => topAtSlot slot (base anchor) (draw parameters).1
  let below := fun (parameters : Param) (Y : Lines) =>
    Function.update (Function.update Y o.1 (draw parameters).2.1.2.1) o.2 (draw parameters).2.1.2.2
  let test := fun (parameters : Param) (point : Lines × Definition73GrowingHistoryPrefix d M count) =>
    F (Function.update (Function.update point.1 o.1 (pairAbove parameters).1) o.2 (pairAbove parameters).2,
      definition73GrowingHistoryAppend count (point.2, (pairAbove parameters, (draw parameters).2.1.1)))
  have htest (parameters : Param) : Measurable (test parameters) := by
    have hconfig : Measurable (fun point : Lines × Definition73GrowingHistoryPrefix d M count =>
        Function.update (Function.update point.1 o.1 (pairAbove parameters).1) o.2 (pairAbove parameters).2) := by
      fun_prop
    exact hF.comp (hconfig.prodMk ((measurable_definition73GrowingHistoryAppend count).comp
      (measurable_snd.prodMk measurable_const)))
  -- step 1: integrate the free owner innermost
  let G := fun Y : Lines => ∫⁻ history, F (Y, history)
    ∂backwardPrefixKernel schedule path presentations epsilon (count + 1) bound Y
  have hG : Measurable G := measurable_backward_integrand schedule path presentations epsilon (count + 1) bound hF
  have step1 : generalTreeHalf schedule path presentations epsilon (count + 1) bound pins base F =
      lmarginal (fun _ => (volume : Measure (PhasePoint d))) (S.erase other)
        (fun Y => ∫⁻ y, G (Function.update Y other y)) base := by
    unfold generalTreeHalf
    rw [lmarginal_erase' _ hG otherMem]
  -- step 2: the free step at every background, then the pinned anchor phase
  have step2 : lmarginal (fun _ => (volume : Measure (PhasePoint d))) (S.erase other)
        (fun Y => ∫⁻ y, G (Function.update Y other y)) base =
      lmarginal (fun _ => (volume : Measure (PhasePoint d))) (S.erase other)
        (fun Y => c * ∫⁻ parameters, (draw parameters).2.2 *
          ∫⁻ past, test parameters (below parameters Y, past)
            ∂backwardPrefixKernel schedule path presentations epsilon count (Nat.le_of_succ_le bound)
              (below parameters Y) ∂angularVolume) base := by
    apply lmarginal_congr_outside
    intro Y outside
    have anchorSame : Y anchor = base anchor := outside anchor anchorOut
    have free := generalTree_free_step schedule path presentations index hd he slot anchor other order Y hF
    change (∫⁻ y, ∫⁻ history, F (Function.update Y other y, history)
      ∂backwardPrefixKernel schedule path presentations epsilon (count + 1) bound (Function.update Y other y)) = _
    rw [free]
    congr 1
    apply lintegral_congr
    intro parameters
    unfold generalTreeFreeIntegrand
    rw [anchorSame]
    congr 1
    apply lintegral_congr
    intro past
    dsimp only [test, below, pairAbove, draw]
    rw [← anchorSame, update_topAtSlot_eq Y o distinct slot anchor other order]
  -- step 3: constants and Tonelli
  letI := isSFiniteKernel_backwardPrefixKernel (d := d) schedule path presentations epsilon count
    (Nat.le_of_succ_le bound)
  have hbelow : Measurable (fun point : Lines × Param => below point.2 point.1) := by
    have hd1 : Measurable (fun point : Lines × Param => (draw point.2).2.1.2.1) := hdraw.snd.fst.snd.fst.comp measurable_snd
    have hd2 : Measurable (fun point : Lines × Param => (draw point.2).2.1.2.2) := hdraw.snd.fst.snd.snd.comp measurable_snd
    exact (measurable_update' (a := o.2)).comp
      (((measurable_update' (a := o.1)).comp (measurable_fst.prodMk hd1)).prodMk hd2)
  have hpairAbove : Measurable pairAbove := by
    dsimp only [pairAbove]
    unfold topAtSlot
    split_ifs
    · exact measurable_const.prodMk hdraw.fst
    · exact hdraw.fst.prodMk measurable_const
  let Φ := fun point : Lines × Param => (draw point.2).2.2 *
    ∫⁻ past, test point.2 (below point.2 point.1, past)
      ∂backwardPrefixKernel schedule path presentations epsilon count (Nat.le_of_succ_le bound)
        (below point.2 point.1)
  have hΦ : Measurable Φ := by
    have hjoint : Measurable (fun pair : (Lines × Param) × Definition73GrowingHistoryPrefix d M count =>
        test pair.1.2 (below pair.1.2 pair.1.1, pair.2)) := by
      have hconfig : Measurable (fun pair : (Lines × Param) × Definition73GrowingHistoryPrefix d M count =>
          Function.update (Function.update (below pair.1.2 pair.1.1) o.1 (pairAbove pair.1.2).1) o.2
            (pairAbove pair.1.2).2) :=
        (measurable_update' (a := o.2)).comp
          (((measurable_update' (a := o.1)).comp ((hbelow.comp measurable_fst).prodMk
            (hpairAbove.fst.comp (measurable_snd.comp measurable_fst)))).prodMk
            (hpairAbove.snd.comp (measurable_snd.comp measurable_fst)))
      exact hF.comp (hconfig.prodMk ((measurable_definition73GrowingHistoryAppend count).comp
        (measurable_snd.prodMk ((hpairAbove.comp (measurable_snd.comp measurable_fst)).prodMk
          (hdraw.snd.fst.fst.comp (measurable_snd.comp measurable_fst))))))
    exact (hdraw.snd.snd.comp measurable_snd).mul
      (hjoint.lintegral_kernel_prod_right' (κ := (backwardPrefixKernel schedule path presentations epsilon count
        (Nat.le_of_succ_le bound)).comap (fun point : Lines × Param => below point.2 point.1) hbelow))
  have step3 : lmarginal (fun _ => (volume : Measure (PhasePoint d))) (S.erase other)
        (fun Y => c * ∫⁻ parameters, (draw parameters).2.2 *
          ∫⁻ past, test parameters (below parameters Y, past)
            ∂backwardPrefixKernel schedule path presentations epsilon count (Nat.le_of_succ_le bound)
              (below parameters Y) ∂angularVolume) base =
      c * ∫⁻ parameters, (draw parameters).2.2 *
        lmarginal (fun _ => (volume : Measure (PhasePoint d))) (S.erase other)
          (fun Z => ∫⁻ past, test parameters (Z, past)
            ∂backwardPrefixKernel schedule path presentations epsilon count (Nat.le_of_succ_le bound) Z)
          (below parameters base) ∂angularVolume := by
    rw [lmarginal_const_mul _ c ENNReal.ofReal_ne_top]
    congr 1
    rw [lmarginal_lintegral_swap angularVolume (S.erase other) hΦ base]
    apply lintegral_congr
    intro parameters
    refine (lmarginal_const_mul (S.erase other) ((draw parameters).2.2)
      (section14AngularDraw_flux_ne_top kind slot epsilon (base anchor) parameters)
      (fun Y => ∫⁻ past, test parameters (below parameters Y, past)
        ∂backwardPrefixKernel schedule path presentations epsilon count (Nat.le_of_succ_le bound)
          (below parameters Y)) base).trans ?_
    congr 1
    have hΨ : Measurable (fun Z : Lines => ∫⁻ past, test parameters (Z, past)
        ∂backwardPrefixKernel schedule path presentations epsilon count (Nat.le_of_succ_le bound) Z) :=
      (htest parameters).lintegral_kernel_prod_right'
    have hΨ2 : Measurable (fun Z : Lines => ∫⁻ past, test parameters (Function.update Z o.2 (draw parameters).2.1.2.2, past)
        ∂backwardPrefixKernel schedule path presentations epsilon count (Nat.le_of_succ_le bound)
          (Function.update Z o.2 (draw parameters).2.1.2.2)) :=
      hΨ.comp (measurable_update_left (a := o.2))
    rw [show (fun Y : Lines => ∫⁻ past, test parameters (below parameters Y, past)
        ∂backwardPrefixKernel schedule path presentations epsilon count (Nat.le_of_succ_le bound) (below parameters Y)) =
        (fun Y : Lines => (fun Z : Lines => ∫⁻ past, test parameters (Function.update Z o.2 (draw parameters).2.1.2.2, past)
          ∂backwardPrefixKernel schedule path presentations epsilon count (Nat.le_of_succ_le bound)
            (Function.update Z o.2 (draw parameters).2.1.2.2)) (Function.update Y o.1 (draw parameters).2.1.2.1)) from rfl]
    rw [lmarginal_comp_update (S.erase other) hΨ2 o.1 firstOut _ base,
      lmarginal_comp_update (S.erase other) hΨ o.2 secondOut _ _]
  -- step 4: the induction hypothesis below the atom
  have step4 (parameters : Param) :
      lmarginal (fun _ => (volume : Measure (PhasePoint d))) (S.erase other)
          (fun Z => ∫⁻ past, test parameters (Z, past)
            ∂backwardPrefixKernel schedule path presentations epsilon count (Nat.le_of_succ_le bound) Z)
          (below parameters base) =
        generalTreeAngular schedule path presentations epsilon count (Nat.le_of_succ_le bound) pins'
          (below parameters base) (test parameters) := by
    rw [← ih (below parameters base) (test parameters) (htest parameters)]
    unfold generalTreeHalf
    rw [hS']
  -- step 5: assemble with the realization
  have realizeEq (earlier : Fin count → Param) (last : Param) :
      generalTreeRealize schedule path presentations epsilon (count + 1) bound pins base (Fin.snoc earlier last) =
        generalTreeAssemble o (pairAbove last) (draw last).2.1.1 (draw last).2.2
          (generalTreeRealize schedule path presentations epsilon count (Nat.le_of_succ_le bound) pins'
            (below last base) earlier) := by
    rw [generalTreeRealize_succ, ite_eq_left pinned]
    simp only [Fin.snoc_castSucc, Fin.snoc_last]
    rfl
  have hrealizeAll : Measurable (fun input : Lines × (Fin (count + 1) → Param) =>
      generalTreeRealize schedule path presentations epsilon (count + 1) bound pins input.1 input.2) :=
    measurable_generalTreeRealize schedule path presentations epsilon (count + 1) bound pins
  have hsum : Measurable (fun parameters : Fin (count + 1) → Param =>
      (generalTreeRealize schedule path presentations epsilon (count + 1) bound pins base parameters).2 *
        F (generalTreeRealize schedule path presentations epsilon (count + 1) bound pins base parameters).1) := by
    have hr := hrealizeAll.comp ((measurable_const : Measurable (fun _ : Fin (count + 1) → Param => base)).prodMk
      measurable_id)
    exact hr.snd.mul (hF.comp hr.fst)
  rw [step1, step2, step3]
  simp only [step4]
  unfold generalTreeAngular
  rw [pi_snoc angularVolume count hsum, pow_succ', mul_assoc]
  congr 1
  rw [← lintegral_const_mul' _ _ (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)]
  apply lintegral_congr
  intro last
  rw [← lintegral_const_mul' _ _ (ENNReal.pow_ne_top ENNReal.ofReal_ne_top),
    ← lintegral_const_mul' _ _ (section14AngularDraw_flux_ne_top kind slot epsilon (base anchor) last),
    ← lintegral_const_mul' _ _ (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)]
  apply lintegral_congr
  intro earlier
  rw [realizeEq]
  simp only [generalTreeAssemble]
  dsimp only [test]
  ring

private theorem pi_snoc' {X : Type*} [MeasurableSpace X] (mu : Measure X) [SigmaFinite mu]
    (count : ℕ) {F : (Fin (count + 1) → X) → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ values, F values ∂Measure.pi (fun _ : Fin (count + 1) => mu)) =
      ∫⁻ earlier : Fin count → X, ∫⁻ last : X, F (Fin.snoc earlier last)
        ∂mu ∂Measure.pi (fun _ : Fin count => mu) := by
  rw [pi_snoc mu count hF]
  have hjoint : Measurable (Function.uncurry (fun (last : X) (earlier : Fin count → X) => F (Fin.snoc earlier last))) := by
    change Measurable (fun pair : X × (Fin count → X) => F (Fin.snoc pair.2 pair.1))
    exact hF.comp (Measurable.of_eval fun index => by
      refine Fin.lastCases ?_ (fun earlier => ?_) index
      · simp only [Fin.snoc_last]
        exact measurable_fst
      · simp only [Fin.snoc_castSucc]
        exact (measurable_pi_apply earlier).comp measurable_snd)
  exact lintegral_lintegral_swap hjoint.aemeasurable

/-! ## The contact step of the induction -/

theorem generalTree_identity_contact_step (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon)
    (tree : PrefixTree schedule presentations) (count : ℕ)
    (bound : count + 1 ≤ M.atomCount) (pins : Finset M.Line) (base : Lines)
    {F : Lines × Definition73GrowingHistoryPrefix d M (count + 1) → ℝ≥0∞} (hF : Measurable F)
    (unpinned : ¬ ((actualBottomOwnerPair schedule presentations ⟨count, Nat.lt_of_succ_le bound⟩).1 ∈ pins ∨
      (actualBottomOwnerPair schedule presentations ⟨count, Nat.lt_of_succ_le bound⟩).2 ∈ pins))
    (otherFree : generalTreeOther schedule presentations count ⟨count, Nat.lt_of_succ_le bound⟩ pins ∉ pins)
    (transversal' : PrefixTransversal schedule presentations count
      (insert (generalTreeOther schedule presentations count ⟨count, Nat.lt_of_succ_le bound⟩ pins) pins))
    (separated : prefixRep schedule presentations count
        (generalTreeAnchor schedule presentations count ⟨count, Nat.lt_of_succ_le bound⟩ pins) ≠
      prefixRep schedule presentations count
        (generalTreeOther schedule presentations count ⟨count, Nat.lt_of_succ_le bound⟩ pins))
    (ih : ∀ (base' : Lines) (F' : Lines × Definition73GrowingHistoryPrefix d M count → ℝ≥0∞), Measurable F' →
      generalTreeHalf schedule path presentations epsilon count (Nat.le_of_succ_le bound)
          (insert (generalTreeOther schedule presentations count ⟨count, Nat.lt_of_succ_le bound⟩ pins) pins) base' F' =
        generalTreeAngular schedule path presentations epsilon count (Nat.le_of_succ_le bound)
          (insert (generalTreeOther schedule presentations count ⟨count, Nat.lt_of_succ_le bound⟩ pins) pins) base' F') :
    generalTreeHalf schedule path presentations epsilon (count + 1) bound pins base F =
      generalTreeAngular schedule path presentations epsilon (count + 1) bound pins base F := by
  have lt : count < M.atomCount := Nat.lt_of_succ_le bound
  set index : Fin M.atomCount := ⟨count, lt⟩ with hindex
  set o := actualBottomOwnerPair schedule presentations index with ho
  have distinct : o.1 ≠ o.2 := actualBottomOwnerPair_distinct schedule path presentations index
  set kind := M.atomKind (schedule.atomAt index) with hkind
  set slot := generalTreeSlot schedule presentations count index pins with hslot
  set anchor := generalTreeAnchor schedule presentations count index pins with hanchor
  set other := generalTreeOther schedule presentations count index pins with hother
  set pins' := insert other pins with hpins'
  have order : (slot = 0 ∧ anchor = o.1 ∧ other = o.2) ∨ (slot = 1 ∧ anchor = o.2 ∧ other = o.1) :=
    generalTreeAnchor_other_owners schedule presentations count index pins
  set c := ENNReal.ofReal (epsilon ^ (d - 1)) with hc
  let S := Finset.univ \ pins
  have firstMem : o.1 ∈ S := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h => unpinned (Or.inl h)⟩
  have secondMem : o.2 ∈ S := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h => unpinned (Or.inr h)⟩
  have otherMem : other ∈ S := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, otherFree⟩
  have hS' : S.erase other = Finset.univ \ pins' := sdiff_erase_eq_sdiff_insert pins other
  letI := isSFiniteKernel_backwardPrefixKernel (d := d) schedule path presentations epsilon count
    (Nat.le_of_succ_le bound)
  -- the forward test below the atom
  let Ftilde := fun point : Lines × Definition73GrowingHistoryPrefix d M count =>
    ∫⁻ out, F (Function.update (Function.update point.1 o.1 out.2.1) o.2 out.2.2,
        definition73GrowingHistoryAppend count (point.2, (out.2, out.1)))
      ∂generalTreeForward d kind epsilon (point.1 o.1, point.1 o.2)
  have hFtilde : Measurable Ftilde := by
    have hinner : Measurable (fun pair : (Lines × Definition73GrowingHistoryPrefix d M count) ×
        (ℝ × (PhasePoint d × PhasePoint d)) =>
          F (Function.update (Function.update pair.1.1 o.1 pair.2.2.1) o.2 pair.2.2.2,
            definition73GrowingHistoryAppend count (pair.1.2, (pair.2.2, pair.2.1)))) := by
      have hconfig : Measurable (fun pair : (Lines × Definition73GrowingHistoryPrefix d M count) ×
          (ℝ × (PhasePoint d × PhasePoint d)) =>
            Function.update (Function.update pair.1.1 o.1 pair.2.2.1) o.2 pair.2.2.2) := by
        fun_prop
      exact hF.comp (hconfig.prodMk ((measurable_definition73GrowingHistoryAppend count).comp
        ((measurable_snd.comp measurable_fst).prodMk ((measurable_snd.comp measurable_snd).prodMk
          (measurable_fst.comp measurable_snd)))))
    exact hinner.lintegral_kernel_prod_right' (κ := (generalTreeForward d kind epsilon).comap
      (fun point : Lines × Definition73GrowingHistoryPrefix d M count => (point.1 o.1, point.1 o.2))
      (by fun_prop))
  let G := fun Y : Lines => ∫⁻ history, F (Y, history)
    ∂backwardPrefixKernel schedule path presentations epsilon (count + 1) bound Y
  have hG : Measurable G := measurable_backward_integrand schedule path presentations epsilon (count + 1) bound hF
  let Gtilde := fun Z : Lines => ∫⁻ past, Ftilde (Z, past)
    ∂backwardPrefixKernel schedule path presentations epsilon count (Nat.le_of_succ_le bound) Z
  have hGtilde : Measurable Gtilde :=
    measurable_backward_integrand schedule path presentations epsilon count (Nat.le_of_succ_le bound) hFtilde
  -- step 1: the pair reversal inside the marginal
  have levelRead (Y : Lines) (pair : PhasePoint d × PhasePoint d) :
      (Function.update (Function.update Y o.1 pair.1) o.2 pair.2 o.1,
        Function.update (Function.update Y o.1 pair.1) o.2 pair.2 o.2) = pair := by
    rw [Function.update_of_ne distinct, Function.update_self, Function.update_self]
  have levelOverwrite (Y : Lines) (pair out : PhasePoint d × PhasePoint d) :
      Function.update (Function.update (Function.update (Function.update Y o.1 pair.1) o.2 pair.2) o.1 out.1) o.2 out.2 =
        Function.update (Function.update Y o.1 out.1) o.2 out.2 := by
    funext line
    simp only [Function.update_apply]
    split_ifs <;> rfl
  have step1 : generalTreeHalf schedule path presentations epsilon (count + 1) bound pins base F =
      lmarginal (fun _ => (volume : Measure (PhasePoint d))) S Gtilde base := by
    unfold generalTreeHalf
    apply lmarginal_eq_of_pair S o.1 o.2 distinct firstMem secondMem hG hGtilde
    intro Y
    have hlevel : Measurable (fun pair : PhasePoint d × PhasePoint d =>
        Function.update (Function.update Y o.1 pair.1) o.2 pair.2) := by
      fun_prop
    have prodG : (∫⁻ y1, ∫⁻ y2, G (Function.update (Function.update Y o.1 y1) o.2 y2)) =
        ∫⁻ pair : PhasePoint d × PhasePoint d, G (Function.update (Function.update Y o.1 pair.1) o.2 pair.2) :=
      (lintegral_prod (μ := (volume : Measure (PhasePoint d))) (ν := (volume : Measure (PhasePoint d)))
        _ (hG.comp hlevel).aemeasurable).symm
    have prodGtilde : (∫⁻ y1, ∫⁻ y2, Gtilde (Function.update (Function.update Y o.1 y1) o.2 y2)) =
        ∫⁻ pair : PhasePoint d × PhasePoint d, Gtilde (Function.update (Function.update Y o.1 pair.1) o.2 pair.2) :=
      (lintegral_prod (μ := (volume : Measure (PhasePoint d))) (ν := (volume : Measure (PhasePoint d)))
        _ (hGtilde.comp hlevel).aemeasurable).symm
    rw [prodG, prodGtilde]
    have reversal := generalTree_pair_reversal schedule path presentations index hd he Y hF
    refine (Eq.trans ?_ reversal).trans ?_
    · rfl
    · apply lintegral_congr
      intro pair
      apply lintegral_congr
      intro past
      dsimp only [Ftilde]
      rw [levelRead Y pair]
      apply lintegral_congr
      intro out
      rw [levelOverwrite Y pair (out.2.1, out.2.2)]
  -- step 2: pin the other owner and apply the induction hypothesis
  have step2 : lmarginal (fun _ => (volume : Measure (PhasePoint d))) S Gtilde base =
      ∫⁻ y, generalTreeAngular schedule path presentations epsilon count (Nat.le_of_succ_le bound) pins'
        (Function.update base other y) Ftilde := by
    rw [lmarginal_erase Gtilde hGtilde otherMem base]
    apply lintegral_congr
    intro y
    rw [← ih (Function.update base other y) Ftilde hFtilde]
    unfold generalTreeHalf
    rw [hS']
  -- the realization below the atom as a function of the pinned phase of `other`
  have bound' : count ≤ M.atomCount := Nat.le_of_succ_le bound
  let R := fun (earlier : Fin count → Param) (y : PhasePoint d) =>
    generalTreeRealize schedule path presentations epsilon count bound' pins' (Function.update base other y) earlier
  have hRjoint : Measurable (fun pair : PhasePoint d × (Fin count → Param) => R pair.2 pair.1) := by
    have hinput : Measurable (fun pair : PhasePoint d × (Fin count → Param) =>
        (Function.update base other pair.1, pair.2)) :=
      ((measurable_update' (a := other)).comp (measurable_const.prodMk measurable_fst)).prodMk measurable_snd
    exact (measurable_generalTreeRealize schedule path presentations epsilon count bound' pins').comp hinput
  have hR (earlier : Fin count → Param) : Measurable (R earlier) :=
    hRjoint.comp (measurable_id.prodMk measurable_const)
  -- the anchor realized below the atom does not see the pinned phase of `other`
  let A := fun earlier : Fin count → Param =>
    (generalTreeRealize schedule path presentations epsilon count bound' pins' base earlier).1.1 anchor
  have readPair (earlier : Fin count → Param) (y : PhasePoint d) :
      ((R earlier y).1.1 o.1, (R earlier y).1.1 o.2) = topAtSlot slot (A earlier) y := by
    have hpin : (R earlier y).1.1 other = y := by
      rw [generalTreeRealize_pinned schedule path presentations tree epsilon count bound' pins' transversal'
        (Function.update base other y) earlier other (Finset.mem_insert_self _ _)]
      exact Function.update_self other y base
    have hloc : (R earlier y).1.1 anchor = A earlier := by
      apply generalTreeRealize_local schedule path presentations epsilon count bound' pins'
      intro line same
      have different : line ≠ other := by
        intro equal
        exact separated (equal ▸ same).symm
      exact Function.update_of_ne different y base
    rcases order with ⟨hs, ha, hb⟩ | ⟨hs, ha, hb⟩
    · rw [hs, ← ha, ← hb, hloc, hpin]
      rfl
    · rw [hs, ← ha, ← hb, hloc, hpin]
      rfl
  -- the contact test of one pinned phase and one forward output
  let T := fun (earlier : Fin count → Param) (point : PhasePoint d × (ℝ × (PhasePoint d × PhasePoint d))) =>
    (R earlier point.1).2 *
      F (Function.update (Function.update (R earlier point.1).1.1 o.1 point.2.2.1) o.2 point.2.2.2,
        definition73GrowingHistoryAppend count ((R earlier point.1).1.2, (point.2.2, point.2.1)))
  have hT (earlier : Fin count → Param) : Measurable (T earlier) := by
    have hr := (hR earlier).comp (measurable_fst : Measurable (fun point : PhasePoint d × (ℝ × (PhasePoint d × PhasePoint d)) =>
      point.1))
    have hconfig : Measurable (fun point : PhasePoint d × (ℝ × (PhasePoint d × PhasePoint d)) =>
        Function.update (Function.update (R earlier point.1).1.1 o.1 point.2.2.1) o.2 point.2.2.2) :=
      (measurable_update' (a := o.2)).comp
        (((measurable_update' (a := o.1)).comp (hr.fst.fst.prodMk
          (measurable_fst.comp (measurable_snd.comp measurable_snd)))).prodMk
          (measurable_snd.comp (measurable_snd.comp measurable_snd)))
    exact hr.snd.mul (hF.comp (hconfig.prodMk ((measurable_definition73GrowingHistoryAppend count).comp
      (hr.fst.snd.prodMk ((measurable_snd.comp measurable_snd).prodMk (measurable_fst.comp measurable_snd))))))
  have contact (earlier : Fin count → Param) :
      (∫⁻ y, (R earlier y).2 * Ftilde (R earlier y).1) =
        c * ∫⁻ parameters, generalTreeContactFlux (A earlier) parameters *
          T earlier (generalTreeContactSecond epsilon (generalTreeSignedClock kind parameters.1) (A earlier) parameters,
            generalTreeContactOutput kind slot epsilon (A earlier) parameters) ∂angularVolume := by
    rw [← generalTree_contact_step hd he kind slot (A earlier) (hT earlier)]
    apply lintegral_congr
    intro y
    dsimp only [Ftilde]
    rw [readPair earlier y]
    have hconfig : Measurable (fun out : ℝ × (PhasePoint d × PhasePoint d) =>
        Function.update (Function.update (R earlier y).1.1 o.1 out.2.1) o.2 out.2.2) := by
      fun_prop
    have hout : Measurable (fun out : ℝ × (PhasePoint d × PhasePoint d) =>
        F (Function.update (Function.update (R earlier y).1.1 o.1 out.2.1) o.2 out.2.2,
          definition73GrowingHistoryAppend count ((R earlier y).1.2, (out.2, out.1)))) :=
      hF.comp (hconfig.prodMk ((measurable_definition73GrowingHistoryAppend count).comp
        (measurable_const.prodMk (measurable_snd.prodMk measurable_fst))))
    rw [← lintegral_const_mul _ hout]
  -- the realization above the atom in the contact case
  have realizeEq (earlier : Fin count → Param) (last : Param) :
      generalTreeRealize schedule path presentations epsilon (count + 1) bound pins base (Fin.snoc earlier last) =
        generalTreeAssemble o (generalTreeContactOutput kind slot epsilon (A earlier) last).2
          (generalTreeContactOutput kind slot epsilon (A earlier) last).1
          (generalTreeContactFlux (A earlier) last)
          (R earlier (generalTreeContactSecond epsilon (generalTreeSignedClock kind last.1) (A earlier) last)) := by
    rw [generalTreeRealize_succ, ite_eq_right unpinned]
    simp only [Fin.snoc_castSucc, Fin.snoc_last]
    rfl
  have hsum : Measurable (fun parameters : Fin (count + 1) → Param =>
      (generalTreeRealize schedule path presentations epsilon (count + 1) bound pins base parameters).2 *
        F (generalTreeRealize schedule path presentations epsilon (count + 1) bound pins base parameters).1) := by
    have hr := (measurable_generalTreeRealize schedule path presentations epsilon (count + 1) bound pins).comp
      ((measurable_const : Measurable (fun _ : Fin (count + 1) → Param => base)).prodMk measurable_id)
    exact hr.snd.mul (hF.comp hr.fst)
  have hH : Measurable (Function.uncurry (fun (y : PhasePoint d) (earlier : Fin count → Param) =>
      (R earlier y).2 * Ftilde (R earlier y).1)) := by
    change Measurable (fun pair : PhasePoint d × (Fin count → Param) =>
      (R pair.2 pair.1).2 * Ftilde (R pair.2 pair.1).1)
    exact hRjoint.snd.mul (hFtilde.comp hRjoint.fst)
  have cpow : c ^ count ≠ ⊤ := ENNReal.pow_ne_top ENNReal.ofReal_ne_top
  haveI angularFinite : SigmaFinite (angularVolume : Measure Param) := by
    haveI : SigmaFinite ((HardSphere.collisionSphereMeasure d).prod (volume : Measure (Velocity d))) := by
      infer_instance
    infer_instance
  haveI : SFinite (Measure.pi (fun _ : Fin count => (angularVolume : Measure Param))) := by
    haveI : ∀ _ : Fin count, SigmaFinite (angularVolume : Measure Param) := fun _ => angularFinite
    infer_instance
  rw [step1, step2]
  calc
    _ = ∫⁻ y, c ^ count * ∫⁻ earlier, (R earlier y).2 * Ftilde (R earlier y).1
          ∂Measure.pi (fun _ : Fin count => angularVolume) := rfl
    _ = c ^ count * ∫⁻ y, ∫⁻ earlier, (R earlier y).2 * Ftilde (R earlier y).1
          ∂Measure.pi (fun _ : Fin count => angularVolume) := lintegral_const_mul' _ _ cpow
    _ = c ^ count * ∫⁻ earlier, (∫⁻ y, (R earlier y).2 * Ftilde (R earlier y).1)
          ∂Measure.pi (fun _ : Fin count => angularVolume) := by
      rw [lintegral_lintegral_swap hH.aemeasurable]
    _ = c ^ count * ∫⁻ earlier, c * ∫⁻ last, generalTreeContactFlux (A earlier) last *
          T earlier (generalTreeContactSecond epsilon (generalTreeSignedClock kind last.1) (A earlier) last,
            generalTreeContactOutput kind slot epsilon (A earlier) last) ∂angularVolume
          ∂Measure.pi (fun _ : Fin count => angularVolume) := by
      congr 1
      exact lintegral_congr contact
    _ = c ^ (count + 1) * ∫⁻ earlier, ∫⁻ last,
          (generalTreeRealize schedule path presentations epsilon (count + 1) bound pins base (Fin.snoc earlier last)).2 *
            F (generalTreeRealize schedule path presentations epsilon (count + 1) bound pins base
              (Fin.snoc earlier last)).1 ∂angularVolume ∂Measure.pi (fun _ : Fin count => angularVolume) := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← mul_assoc, ← pow_succ]
      congr 1
      apply lintegral_congr
      intro earlier
      apply lintegral_congr
      intro last
      rw [realizeEq]
      simp only [generalTreeAssemble]
      dsimp only [T]
      ring
    _ = _ := by
      unfold generalTreeAngular
      rw [pi_snoc' angularVolume count hsum]

/-! ## The identity -/

/-- **The pinned-line angular identity of the actual backward prefix.** For a
schedule in which every atom joins two different line classes and a pinned
set meeting every class after `count` atoms exactly once, integrating the
actual backward prefix over the phases of all unpinned lines is
`epsilon^((d-1) count)` times the native angular integral of the
realization, for every measurable test of the live tuple and history. -/
theorem generalTree_pinned_identity (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon)
    (tree : PrefixTree schedule presentations) (count : ℕ) (bound : count ≤ M.atomCount)
    (pins : Finset M.Line) (transversal : PrefixTransversal schedule presentations count pins) (base : Lines)
    {F : Lines × Definition73GrowingHistoryPrefix d M count → ℝ≥0∞} (hF : Measurable F) :
    generalTreeHalf schedule path presentations epsilon count bound pins base F =
      generalTreeAngular schedule path presentations epsilon count bound pins base F := by
  induction count generalizing pins base with
  | zero =>
      have all : Finset.univ \ pins = ∅ := by
        ext line
        simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false, not_not]
        exact prefixTransversal_zero_mem schedule presentations transversal line
      unfold generalTreeHalf generalTreeAngular
      rw [all, lmarginal_empty]
      have source : (∫⁻ history, F (base, history)
          ∂backwardPrefixKernel schedule path presentations epsilon 0 bound base) =
            F (base, backwardZeroHistory path base) :=
        Kernel.lintegral_deterministic' (measurable_backwardZeroHistory path) (hF.comp measurable_prodMk_left)
      rw [source]
      simp only [generalTreeRealize_zero, pow_zero, one_mul, lintegral_const, Measure.pi_empty_univ, mul_one]
  | succ count ih =>
      have lt : count < M.atomCount := Nat.lt_of_succ_le bound
      by_cases pinned : (actualBottomOwnerPair schedule presentations ⟨count, lt⟩).1 ∈ pins ∨
          (actualBottomOwnerPair schedule presentations ⟨count, lt⟩).2 ∈ pins
      · obtain ⟨anchorPinned, otherFree, transversal'⟩ :=
          generalTree_free_facts schedule presentations count lt tree transversal pinned
        exact generalTree_identity_free_step schedule path presentations hd he count bound pins base hF
          pinned anchorPinned otherFree
          (fun base' F' hF' => ih (Nat.le_of_succ_le bound) _ transversal' base' (F := F') hF')
      · obtain ⟨_, otherFree, transversal', separated⟩ :=
          generalTree_contact_facts schedule presentations count lt tree transversal pinned
        exact generalTree_identity_contact_step schedule path presentations hd he tree count bound pins base hF
          pinned otherFree transversal' separated
          (fun base' F' hF' => ih (Nat.le_of_succ_le bound) _ transversal' base' (F := F') hF')

end

end Boltzmann.Molecule.Section14GeneralTree
