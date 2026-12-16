module

public import Boltzmann.Molecule.Section14GeneralTreePinnedIdentity
public import Boltzmann.Molecule.Section14AngularFluxBound
public import Boltzmann.Molecule.Section14SignedAngularClocks
public import Boltzmann.Molecule.Section14OriginalTreeAngularRawReaders

/-!
# Section 14: clock, energy and flux readers of the pinned-line realization

Locked arXiv:2408.07818v3, Section 14.3 (`rho = 0` sub-leading trees),
Proposition 14.3 Part 3 and Proposition 9.8.

For the realization `generalTreeRealize` of the previous module:

* `generalTreeRealize_clock`: every recorded time is the signed angular time
  of its atom kind (`C` reverses the angular time), at every index;
* `generalTreeRealize_flux_le`: the flux density is at most the product over
  the recorded outgoing pairs of `1 + |relative velocity|` (the forward
  contact preserves the relative speed; the unit normal is the angular one);
* `generalTreeRealize_free_energy`: under a transversal of a tree schedule,
  the squared velocities of all unpinned lines at the level add up to the
  squared angular velocities, at every input.

The terminal chart then reads these at the original atoms and top edges.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Section14GeneralTree

open Classical MeasureTheory BackwardPrefixSuccessor RegularJointBackwardAssembly FixedTopSlotSurface
open scoped ENNReal BigOperators InnerProductSpace

noncomputable section

variable {M : RawIncidence} {d : ℕ}

local notation "Lines" => Definition73LinePhaseConfiguration d M
local notation "Param" => ℝ × (HardSphere.CollisionNormal d × Velocity d)

variable (schedule : M.Definition73AtomLinearization) (path : M.LinePathWellFormed)
  (presentations : M.Definition73AtomBranchPresentationFamily)

/-! ## Clocks -/

theorem generalTreeRealize_clock (epsilon : ℝ) (count : ℕ) (bound : count ≤ M.atomCount)
    (pins : Finset M.Line) (base : Lines) (parameters : Fin count → Param) (index : Fin count) :
    ((generalTreeRealize schedule path presentations epsilon count bound pins base parameters).1.2.2 index).2 =
      generalTreeSignedClock (M.atomKind (schedule.atomAt ⟨index.val, Nat.lt_of_lt_of_le index.isLt bound⟩))
        (parameters index).1 := by
  induction count generalizing pins base with
  | zero => exact Fin.elim0 index
  | succ count ih =>
      rw [generalTreeRealize_succ]
      refine Fin.lastCases ?_ (fun earlier => ?_) index
      · split_ifs
        · rw [generalTreeFreeCore]
          simp only [generalTreeAssemble, definition73GrowingHistoryAppend, Fin.snoc_last]
          rw [section14AngularDraw_time]
          show _ = generalTreeSignedClock (M.atomKind (schedule.atomAt ⟨count, Nat.lt_of_succ_le bound⟩))
            (parameters (Fin.last count)).1
          cases M.atomKind (schedule.atomAt ⟨count, Nat.lt_of_succ_le bound⟩) <;> rfl
        · rw [generalTreeContactCore]
          simp only [generalTreeAssemble, definition73GrowingHistoryAppend, Fin.snoc_last]
          unfold generalTreeContactOutput
          split_ifs <;> rfl
      · split_ifs
        · rw [generalTreeFreeCore]
          simp only [generalTreeAssemble, definition73GrowingHistoryAppend, Fin.snoc_castSucc]
          exact ih (Nat.le_of_succ_le bound) _ _ _ earlier
        · rw [generalTreeContactCore]
          simp only [generalTreeAssemble, definition73GrowingHistoryAppend, Fin.snoc_castSucc]
          exact ih (Nat.le_of_succ_le bound) _ _ _ earlier

/-- The whole raw clock tuple of the terminal realization is the signed
angular clock tuple in the original atom labels. -/
theorem generalTreeRealize_raw_clocks (epsilon : ℝ) (pins : Finset M.Line) (base : Lines)
    (parameters : Fin M.atomCount → Param) :
    (terminalStateMeasurableEquiv schedule path presentations
      (generalTreeRealize schedule path presentations epsilon M.atomCount le_rfl pins base parameters).1.2).2 =
      section14SignedAngularAtomTimes schedule (fun index => (parameters index).1) := by
  funext atom
  obtain ⟨index, rfl⟩ := schedule.atomAt.surjective atom
  have native := congrArg Prod.snd (section14_terminal_raw_output schedule path presentations
    (generalTreeRealize schedule path presentations epsilon M.atomCount le_rfl pins base parameters).1.2 index)
  have clock := generalTreeRealize_clock schedule path presentations epsilon M.atomCount le_rfl pins base
    parameters index
  refine (native.trans clock).trans ?_
  rw [section14SignedAngularAtomTimes_read]
  change generalTreeSignedClock (M.atomKind (schedule.atomAt index)) (parameters index).1 = _
  cases M.atomKind (schedule.atomAt index) <;> rfl

/-! ## Fluxes -/

private def pairMajorant (pair : PhasePoint d × PhasePoint d) : ℝ≥0∞ :=
  ENNReal.ofReal (1 + ‖pair.1.2 - pair.2.2‖)

private theorem append_majorants {N : RawIncidence} {count : ℕ}
    (past : Definition73GrowingHistoryPrefix d N count) (pair : PhasePoint d × PhasePoint d) (time : ℝ) :
    (∏ index : Fin (count + 1), pairMajorant (((definition73GrowingHistoryAppend count (past, (pair, time))).2 index).1)) =
      pairMajorant pair * ∏ index : Fin count, pairMajorant ((past.2 index).1) := by
  rw [Fin.prod_univ_castSucc]
  simp only [definition73GrowingHistoryAppend, Fin.snoc_castSucc, Fin.snoc_last]
  ac_rfl

private theorem inner_flux_le (velocity : Velocity d) (omega : HardSphere.CollisionNormal d) :
    -min (⟪velocity, (omega : Velocity d)⟫_ℝ) 0 ≤ ‖velocity‖ := by
  have scalar : -min (⟪velocity, (omega : Velocity d)⟫_ℝ) 0 ≤ |⟪velocity, (omega : Velocity d)⟫_ℝ| := by
    rcases le_total (⟪velocity, (omega : Velocity d)⟫_ℝ) 0 with negative | positive
    · rw [min_eq_left negative]
      exact neg_le_abs _
    · rw [min_eq_right positive, neg_zero]
      exact abs_nonneg _
  have bound := abs_real_inner_le_norm velocity (omega : Velocity d)
  rw [HardSphere.CollisionNormal.norm_coe, mul_one] at bound
  exact scalar.trans bound

private theorem relative_speed (first second normal : Velocity d) (unit : ‖normal‖ = 1) :
    ‖HardSphere.postVelocity first second normal - HardSphere.postPartnerVelocity first second normal‖ =
      ‖first - second‖ := by
  have energy := HardSphere.postCollision_energy first second normal unit
  have momentum := congrArg (fun velocity : Velocity d => ‖velocity‖ ^ 2)
    (HardSphere.postCollision_momentum first second normal)
  rw [norm_add_sq_real, norm_add_sq_real] at momentum
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [norm_sub_sq_real, norm_sub_sq_real]
  linarith

/-- The contact normal at the angular contact phase is the angular normal. -/
theorem generalTreeContact_normal {epsilon : ℝ} (he : 0 < epsilon) (time : ℝ) (anchor : PhasePoint d)
    (parameters : Param) :
    definition73ContactNormal epsilon (time, (anchor, generalTreeContactSecond epsilon time anchor parameters)) =
      (parameters.2.1 : Velocity d) := by
  unfold definition73ContactNormal generalTreeContactSecond
  dsimp only
  have inner : anchor.1 - (anchor.1 + time • (anchor.2 - parameters.2.2) - epsilon • (parameters.2.1 : Velocity d)) +
      time • (anchor.2 - parameters.2.2) = epsilon • (parameters.2.1 : Velocity d) := by
    abel
  rw [inner, smul_smul, inv_mul_cancel₀ he.ne', one_smul]

/-- The forward contact preserves the relative speed of the pair. -/
theorem generalTreeContact_relative_speed {epsilon : ℝ} (he : 0 < epsilon) (kind : AtomKind) (slot : Fin 2)
    (anchor : PhasePoint d) (parameters : Param) :
    ‖(generalTreeContactOutput kind slot epsilon anchor parameters).2.1.2 -
        (generalTreeContactOutput kind slot epsilon anchor parameters).2.2.2‖ =
      ‖anchor.2 - parameters.2.2‖ := by
  have forwardSpeed : ‖(definition73SerialOutput kind epsilon (generalTreeSignedClock kind parameters.1,
        (anchor, generalTreeContactSecond epsilon (generalTreeSignedClock kind parameters.1) anchor parameters))).1.2 -
      (definition73SerialOutput kind epsilon (generalTreeSignedClock kind parameters.1,
        (anchor, generalTreeContactSecond epsilon (generalTreeSignedClock kind parameters.1) anchor parameters))).2.2‖ =
      ‖anchor.2 - parameters.2.2‖ := by
    cases kind with
    | C =>
        unfold definition73SerialOutput
        dsimp only
        rw [generalTreeContact_normal he]
        exact relative_speed anchor.2 parameters.2.2 (parameters.2.1 : Velocity d)
          (HardSphere.CollisionNormal.norm_coe _)
    | O => rfl
  unfold generalTreeContactOutput
  dsimp only
  split_ifs
  · exact forwardSpeed
  · rw [definition73LocalTimePhaseBranchSwap_apply]
    dsimp only [Prod.swap]
    rw [norm_sub_rev]
    exact forwardSpeed

theorem generalTreeContactFlux_le {epsilon : ℝ} (he : 0 < epsilon) (kind : AtomKind) (slot : Fin 2)
    (anchor : PhasePoint d) (parameters : Param) :
    generalTreeContactFlux anchor parameters ≤
      ENNReal.ofReal (1 + ‖(generalTreeContactOutput kind slot epsilon anchor parameters).2.1.2 -
        (generalTreeContactOutput kind slot epsilon anchor parameters).2.2.2‖) := by
  rw [generalTreeContact_relative_speed he]
  unfold generalTreeContactFlux
  exact ENNReal.ofReal_le_ofReal ((inner_flux_le (anchor.2 - parameters.2.2) parameters.2.1).trans (by linarith))

/-- The flux density is bounded by the recorded outgoing pairs. -/
theorem generalTreeRealize_flux_le {epsilon : ℝ} (he : 0 < epsilon) (count : ℕ) (bound : count ≤ M.atomCount)
    (pins : Finset M.Line) (base : Lines) (parameters : Fin count → Param) :
    (generalTreeRealize schedule path presentations epsilon count bound pins base parameters).2 ≤
      ∏ index : Fin count, ENNReal.ofReal (1 +
        ‖((generalTreeRealize schedule path presentations epsilon count bound pins base parameters).1.2.2 index).1.1.2 -
          ((generalTreeRealize schedule path presentations epsilon count bound pins base parameters).1.2.2 index).1.2.2‖) := by
  induction count generalizing pins base with
  | zero => simp only [generalTreeRealize_zero, Finset.univ_eq_empty, Finset.prod_empty, le_refl]
  | succ count ih =>
      rw [generalTreeRealize_succ]
      split_ifs
      · rw [generalTreeFreeCore]
        change _ ≤ ∏ index : Fin (count + 1), pairMajorant (((definition73GrowingHistoryAppend count (_, (_, _))).2 index).1)
        rw [append_majorants]
        exact mul_le_mul' (section14AngularDraw_flux_le _ _ epsilon _ _) (ih (Nat.le_of_succ_le bound) _ _ _)
      · rw [generalTreeContactCore]
        change _ ≤ ∏ index : Fin (count + 1), pairMajorant (((definition73GrowingHistoryAppend count (_, (_, _))).2 index).1)
        rw [append_majorants]
        exact mul_le_mul' (generalTreeContactFlux_le he _ _ _ _) (ih (Nat.le_of_succ_le bound) _ _ _)

/-- The terminal flux density is bounded by the product over every original
atom of its actual ordered outgoing pair speed in the raw state. -/
theorem generalTreeRealize_raw_flux_le {epsilon : ℝ} (he : 0 < epsilon) (pins : Finset M.Line) (base : Lines)
    (parameters : Fin M.atomCount → Param) :
    (generalTreeRealize schedule path presentations epsilon M.atomCount le_rfl pins base parameters).2 ≤
      ∏ atom : M.Atom,
        ENNReal.ofReal (1 + ‖((terminalStateMeasurableEquiv schedule path presentations
          (generalTreeRealize schedule path presentations epsilon M.atomCount le_rfl pins base parameters).1.2).1
            ((presentations atom).topEdgeAtSlot 0)).2 -
          ((terminalStateMeasurableEquiv schedule path presentations
            (generalTreeRealize schedule path presentations epsilon M.atomCount le_rfl pins base parameters).1.2).1
            ((presentations atom).topEdgeAtSlot 1)).2‖) := by
  let realized := generalTreeRealize schedule path presentations epsilon M.atomCount le_rfl pins base parameters
  let state := terminalStateMeasurableEquiv schedule path presentations realized.1.2
  let atAtom := fun atom : M.Atom => pairMajorant ((presentations atom).kernelOutputCoordinates state).1
  have coordinates : (∏ index : Fin M.atomCount, pairMajorant ((realized.1.2.2 index).1)) =
      ∏ index : Fin M.atomCount, atAtom (schedule.atomAt index) := by
    apply Finset.prod_congr rfl
    intro index _
    exact (congrArg (fun output : Definition73LocalPhaseTimeOutput d => pairMajorant output.1)
      (section14_terminal_raw_output schedule path presentations realized.1.2 index)).symm
  exact (generalTreeRealize_flux_le schedule path presentations he M.atomCount le_rfl pins base parameters).trans_eq
    (coordinates.trans (schedule.atomAt.prod_comp atAtom))

/-! ## Energy -/

/-- The forward contact conserves the pair energy. -/
theorem generalTreeContact_energy {epsilon : ℝ} (he : 0 < epsilon) (kind : AtomKind) (slot : Fin 2)
    (anchor : PhasePoint d) (parameters : Param) :
    ‖(generalTreeContactOutput kind slot epsilon anchor parameters).2.1.2‖ ^ 2 +
        ‖(generalTreeContactOutput kind slot epsilon anchor parameters).2.2.2‖ ^ 2 =
      ‖anchor.2‖ ^ 2 + ‖parameters.2.2‖ ^ 2 := by
  have forwardEnergy : ‖(definition73SerialOutput kind epsilon (generalTreeSignedClock kind parameters.1,
        (anchor, generalTreeContactSecond epsilon (generalTreeSignedClock kind parameters.1) anchor parameters))).1.2‖ ^ 2 +
      ‖(definition73SerialOutput kind epsilon (generalTreeSignedClock kind parameters.1,
        (anchor, generalTreeContactSecond epsilon (generalTreeSignedClock kind parameters.1) anchor parameters))).2.2‖ ^ 2 =
      ‖anchor.2‖ ^ 2 + ‖parameters.2.2‖ ^ 2 := by
    cases kind with
    | C =>
        unfold definition73SerialOutput
        dsimp only
        rw [generalTreeContact_normal he]
        exact HardSphere.postCollision_energy anchor.2 parameters.2.2 (parameters.2.1 : Velocity d)
          (HardSphere.CollisionNormal.norm_coe _)
    | O => rfl
  unfold generalTreeContactOutput
  dsimp only
  split_ifs
  · exact forwardEnergy
  · rw [definition73LocalTimePhaseBranchSwap_apply]
    dsimp only [Prod.swap]
    rw [add_comm]
    exact forwardEnergy

theorem update_topAtSlot_other (f : Lines) (owners : M.Line × M.Line) (distinct : owners.1 ≠ owners.2)
    (slot : Fin 2) (anchor other : M.Line)
    (order : (slot = 0 ∧ anchor = owners.1 ∧ other = owners.2) ∨ (slot = 1 ∧ anchor = owners.2 ∧ other = owners.1))
    (a z : PhasePoint d) :
    Function.update (Function.update f owners.1 (topAtSlot slot a z).1) owners.2 (topAtSlot slot a z).2 other = z := by
  rcases order with ⟨rfl, _, rfl⟩ | ⟨rfl, _, rfl⟩
  · rw [Function.update_self]
    rfl
  · rw [Function.update_of_ne distinct, Function.update_self]
    rfl

/-- **Free energy.** Under a transversal of a tree schedule, the unpinned
realized squared velocities add up to the angular squared velocities. -/
theorem generalTreeRealize_free_energy (tree : PrefixTree schedule presentations) {epsilon : ℝ}
    (he : 0 < epsilon) (count : ℕ) (bound : count ≤ M.atomCount) (pins : Finset M.Line)
    (transversal : PrefixTransversal schedule presentations count pins) (base : Lines)
    (parameters : Fin count → Param) :
    ∑ line ∈ Finset.univ \ pins,
        ‖((generalTreeRealize schedule path presentations epsilon count bound pins base parameters).1.1 line).2‖ ^ 2 =
      ∑ index : Fin count, ‖(parameters index).2.2‖ ^ 2 := by
  induction count generalizing pins base with
  | zero =>
      have all : Finset.univ \ pins = ∅ := by
        ext line
        simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false, not_not]
        exact prefixTransversal_zero_mem schedule presentations transversal line
      rw [all, Finset.sum_empty, Finset.univ_eq_empty, Finset.sum_empty]
  | succ count ih =>
      have lt : count < M.atomCount := Nat.lt_of_succ_le bound
      have distinct : (actualBottomOwnerPair schedule presentations ⟨count, lt⟩).1 ≠
          (actualBottomOwnerPair schedule presentations ⟨count, lt⟩).2 :=
        actualBottomOwnerPair_distinct schedule path presentations ⟨count, lt⟩
      have order := generalTreeAnchor_other_owners schedule presentations count ⟨count, lt⟩ pins
      rw [Fin.sum_univ_castSucc]
      rw [generalTreeRealize_succ]
      split_ifs with pinned
      · obtain ⟨anchorPinned, otherFree, transversal'⟩ :=
          generalTree_free_facts schedule presentations count lt tree transversal pinned
        have split : Finset.univ \ pins = insert (generalTreeOther schedule presentations count ⟨count, lt⟩ pins)
            (Finset.univ \ insert (generalTreeOther schedule presentations count ⟨count, lt⟩ pins) pins) := by
          rw [← sdiff_erase_eq_sdiff_insert, Finset.insert_erase
            (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, otherFree⟩)]
        have notIn : generalTreeOther schedule presentations count ⟨count, lt⟩ pins ∉
            Finset.univ \ insert (generalTreeOther schedule presentations count ⟨count, lt⟩ pins) pins := by
          simp
        rw [split, Finset.sum_insert notIn, generalTreeFreeCore_config]
        have ownersIn (line : M.Line)
            (member : line ∈ Finset.univ \ insert (generalTreeOther schedule presentations count ⟨count, lt⟩ pins) pins) :
            line ≠ (actualBottomOwnerPair schedule presentations ⟨count, lt⟩).1 ∧
              line ≠ (actualBottomOwnerPair schedule presentations ⟨count, lt⟩).2 := by
          have outside := (Finset.mem_sdiff.mp member).2
          rcases order with ⟨_, ha, hb⟩ | ⟨_, ha, hb⟩
          · refine ⟨fun h => outside (Finset.mem_insert_of_mem (h ▸ ha ▸ anchorPinned)),
              fun h => outside (h ▸ hb ▸ Finset.mem_insert_self _ _)⟩
          · refine ⟨fun h => outside (h ▸ hb ▸ Finset.mem_insert_self _ _),
              fun h => outside (Finset.mem_insert_of_mem (h ▸ ha ▸ anchorPinned))⟩
        rw [Finset.sum_congr rfl (fun line member => by
          rw [Function.update_of_ne (ownersIn line member).2, Function.update_of_ne (ownersIn line member).1])]
        rw [ih (Nat.le_of_succ_le bound) _ transversal' _ _]
        rw [update_topAtSlot_other _ _ distinct _ _ _ order, section14AngularDraw_free_velocity_norm]
        ring
      · obtain ⟨anchorFree, otherFree, transversal', separated⟩ :=
          generalTree_contact_facts schedule presentations count lt tree transversal pinned
        rw [generalTreeContactCore_config]
        set o := actualBottomOwnerPair schedule presentations ⟨count, lt⟩ with ho
        set other := generalTreeOther schedule presentations count ⟨count, lt⟩ pins with hother
        set anchor := generalTreeAnchor schedule presentations count ⟨count, lt⟩ pins with hanchor
        set A := (generalTreeRealize schedule path presentations epsilon count (Nat.le_of_succ_le bound)
          (insert other pins) base (fun earlier => parameters earlier.castSucc)).1.1 anchor with hA
        set kind := M.atomKind (schedule.atomAt ⟨count, Nat.lt_of_succ_le bound⟩) with hkind
        set slot := generalTreeSlot schedule presentations count ⟨count, Nat.lt_of_succ_le bound⟩ pins with hslot
        set out := generalTreeContactOutput kind slot epsilon A (parameters (Fin.last count)) with hout
        set second := generalTreeContactSecond epsilon (generalTreeSignedClock kind (parameters (Fin.last count)).1)
          A (parameters (Fin.last count)) with hsecond
        set R1 := (generalTreeRealize schedule path presentations epsilon count (Nat.le_of_succ_le bound)
          (insert other pins) (Function.update base other second) (fun earlier => parameters earlier.castSucc)).1.1
          with hR1
        have order' : (slot = 0 ∧ anchor = o.1 ∧ other = o.2) ∨ (slot = 1 ∧ anchor = o.2 ∧ other = o.1) := order
        have anchorNe : anchor ≠ other := by
          rcases order' with ⟨_, ha, hb⟩ | ⟨_, ha, hb⟩
          · rw [ha, hb]
            exact distinct
          · rw [ha, hb]
            exact distinct.symm
        have split : Finset.univ \ pins = insert other (insert anchor
            ((Finset.univ \ insert other pins).erase anchor)) := by
          rw [Finset.insert_erase (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h =>
              (Finset.mem_insert.mp h).elim (fun e => anchorNe e) (fun e => anchorFree e)⟩),
            ← sdiff_erase_eq_sdiff_insert, Finset.insert_erase
              (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, otherFree⟩)]
        have otherOut : other ∉ insert anchor ((Finset.univ \ insert other pins).erase anchor) := by
          intro member
          rcases Finset.mem_insert.mp member with h | h
          · exact anchorNe h.symm
          · exact (Finset.mem_sdiff.mp (Finset.mem_erase.mp h).2).2 (Finset.mem_insert_self _ _)
        have anchorOut : anchor ∉ (Finset.univ \ insert other pins).erase anchor := by
          simp
        have restOwners (line : M.Line) (member : line ∈ (Finset.univ \ insert other pins).erase anchor) :
            line ≠ o.1 ∧ line ≠ o.2 := by
          have h1 := (Finset.mem_erase.mp member).1
          have h2 : line ≠ other := fun e => (Finset.mem_sdiff.mp (Finset.mem_erase.mp member).2).2
            (e ▸ Finset.mem_insert_self _ _)
          rcases order' with ⟨_, ha, hb⟩ | ⟨_, ha, hb⟩
          · exact ⟨ha ▸ h1, hb ▸ h2⟩
          · exact ⟨hb ▸ h2, ha ▸ h1⟩
        rw [split, Finset.sum_insert otherOut, Finset.sum_insert anchorOut]
        rw [Finset.sum_congr rfl (fun line member => by
          rw [Function.update_of_ne (restOwners line member).2, Function.update_of_ne (restOwners line member).1])]
        -- the two owners after the contact
        have pairEnergy : ‖(Function.update (Function.update R1 o.1 out.2.1) o.2 out.2.2 other).2‖ ^ 2 +
            ‖(Function.update (Function.update R1 o.1 out.2.1) o.2 out.2.2 anchor).2‖ ^ 2 =
            ‖A.2‖ ^ 2 + ‖(parameters (Fin.last count)).2.2‖ ^ 2 := by
          rw [← generalTreeContact_energy he kind slot A (parameters (Fin.last count))]
          rcases order' with ⟨_, ha, hb⟩ | ⟨_, ha, hb⟩
          · rw [ha, hb, Function.update_self, Function.update_of_ne distinct, Function.update_self, add_comm]
          · rw [ha, hb, Function.update_self, Function.update_of_ne distinct, Function.update_self]
        -- the anchor below the atom does not see the pinned contact phase
        have anchorBelow : R1 anchor = A := by
          rw [hR1, hA]
          apply generalTreeRealize_local schedule path presentations epsilon count (Nat.le_of_succ_le bound)
          intro line same
          have different : line ≠ other := by
            intro equal
            exact separated (equal ▸ same).symm
          exact Function.update_of_ne different second base
        -- the induction hypothesis below the atom
        have below := ih (Nat.le_of_succ_le bound) (insert other pins) transversal'
          (Function.update base other second) (fun earlier => parameters earlier.castSucc)
        have belowSplit : Finset.univ \ insert other pins =
            insert anchor ((Finset.univ \ insert other pins).erase anchor) :=
          (Finset.insert_erase (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h =>
            (Finset.mem_insert.mp h).elim (fun e => anchorNe e) (fun e => anchorFree e)⟩)).symm
        rw [belowSplit, Finset.sum_insert anchorOut] at below
        change ‖(R1 anchor).2‖ ^ 2 + ∑ line ∈ (Finset.univ \ insert other pins).erase anchor, ‖(R1 line).2‖ ^ 2 =
          ∑ index : Fin count, ‖(parameters index.castSucc).2.2‖ ^ 2 at below
        rw [anchorBelow] at below
        rw [← below, ← add_assoc, pairEnergy]
        ring

end

end Boltzmann.Molecule.Section14GeneralTree
