module

public import Boltzmann.Estimates.Section92ActualOriginalPrefixTransitionReadbackB
public import Boltzmann.Estimates.Section92ActualCanonicalCThreeNativeEvent
public import Boltzmann.Estimates.Section92ActualSelectedAtomsB

/-!
# The same-current Gaussian inventory steps on the extended co-spine

The one-node steps of the actual Gaussian inventory fold
(`Section92ActualCanonicalCThreeNativeEvent`) for words whose leaves may carry
`{33B}` components. The inventory of a current on the extended co-spine is

  `lift ≤ C · exp(-γ · E_bottom) / nativeUnpaidSpeedB`,

with the unpaid speed product over the atoms NOT selected by the extended
spine (`selectedAtomsB`).

* Kept and selected nodes reuse the published one-node steps VERBATIM through
  a stand-in head: the same lift divided by the paid speed product of the
  actual tail, on the leaf tail. The leaf tail's unpaid product is the full
  product, which is the actual unpaid product times the paid one; the stand-in
  step is then read back by multiplying with the paid product of the free
  state (`kept_stand_inventoryB`, `selected_o_inventoryB`,
  `selected_c_inventoryB`).
* A `{33B}` node (`thirtyThreeB_inventory_stepB`) is integrated against its
  own step kernel. Its fixed output may carry bottom energy THROUGH the leaf
  (fixed top and fixed bottom end), so the bottom energy of the free output
  exceeds the parent's by at most the fixed-end energy of the leaf; on the
  velocity-capped sector this is at most `card(fixed ends) · cap²`. The mass
  of the step kernel on the support is the node's own hypothesis `M`, supplied
  by the pointwise Proposition 9.3(2) bound.

Nonclaims: no fold, no Proposition 9.3(2) producer, no rate.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.Section92ActualCanonicalNodeStepsB

open Classical MeasureTheory ProbabilityTheory Boltzmann.Molecule
open MixedFixedRootComposition MixedFixedRootComposition.Blocks
open MixedFixedRootComposition.ThirtyThreeB (CoSpineB CoSpineBOn TwoSidedLeaf ChoicesB AnglesB)
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents ActualNativeFreeSpine
open ActualProfileCutTree ActualProfileCutTree.P818
open Section92ActualWordBuildPrefixB Section92ActualCanonicalPrefixJointB
open Section92ActualCanonicalPrefixJoint
open Section92ActualSelectedAtomsB
open scoped ENNReal BigOperators

noncomputable section

/-! ## Unpaid and paid speed on the extended co-spine -/

section Speed

variable {data : MoleculeData} {wf : data.WellFormed}

/-- One positive original speed factor of an atom. -/
def atomSpeed (wf : data.WellFormed) (dimension : ℕ)
    (state : Definition73AllEdgeRealAssociatedVariables dimension data.incidence)
    (atom : data.incidence.Atom) : ℝ :=
  1 + ‖((canonicalFamily wf atom).incomingPhasePair state.1).1.2 -
    ((canonicalFamily wf atom).incomingPhasePair state.1).2.2‖

theorem atomSpeed_one (wf : data.WellFormed) (dimension : ℕ)
    (state : Definition73AllEdgeRealAssociatedVariables dimension data.incidence)
    (atom : data.incidence.Atom) : 1 ≤ atomSpeed wf dimension state atom :=
  le_add_of_nonneg_right (norm_nonneg _)

theorem measurable_atomSpeed (wf : data.WellFormed) (dimension : ℕ)
    (atom : data.incidence.Atom) :
    Measurable (fun state : Definition73AllEdgeRealAssociatedVariables dimension data.incidence =>
      atomSpeed wf dimension state atom) := by
  unfold atomSpeed RawIncidence.Definition73AtomBranchPresentation.incomingPhasePair
  fun_prop

/-- **The unpaid speed product of the extended co-spine.** -/
def nativeUnpaidSpeedB {tree : CutTree data wf} (spine : CoSpineB tree) (dimension : ℕ)
    (state : Definition73AllEdgeRealAssociatedVariables dimension data.incidence) : ℝ :=
  ∏ atom ∈ Finset.univ \ selectedAtomsB spine, atomSpeed wf dimension state atom

/-- The speed product the extended co-spine pays by its selected flux. -/
def paidSpeedB {tree : CutTree data wf} (spine : CoSpineB tree) (dimension : ℕ)
    (state : Definition73AllEdgeRealAssociatedVariables dimension data.incidence) : ℝ :=
  ∏ atom ∈ selectedAtomsB spine, atomSpeed wf dimension state atom

theorem native_unpaid_speed_oneB {tree : CutTree data wf} (spine : CoSpineB tree)
    (dimension : ℕ) (state : Definition73AllEdgeRealAssociatedVariables dimension data.incidence) :
    1 ≤ nativeUnpaidSpeedB spine dimension state :=
  Finset.one_le_prod₀ fun atom _ => atomSpeed_one wf dimension state atom

theorem paid_speed_oneB {tree : CutTree data wf} (spine : CoSpineB tree)
    (dimension : ℕ) (state : Definition73AllEdgeRealAssociatedVariables dimension data.incidence) :
    1 ≤ paidSpeedB spine dimension state :=
  Finset.one_le_prod₀ fun atom _ => atomSpeed_one wf dimension state atom

theorem measurable_paidSpeedB {tree : CutTree data wf} (spine : CoSpineB tree)
    (dimension : ℕ) : Measurable (paidSpeedB spine dimension) :=
  Finset.measurable_prod _ fun atom _ => measurable_atomSpeed wf dimension atom

/-- The published unpaid product of a LEAF is the full product: the unpaid
product of any extended spine on the same molecule times its paid product. -/
theorem native_unpaid_speed_leaf_eq {tree : CutTree data wf} (spine : CoSpineB tree)
    (dimension : ℕ) (state : Definition73AllEdgeRealAssociatedVariables dimension data.incidence) :
    nativeUnpaidSpeed (CoSpine.leaf data wf) dimension state =
      nativeUnpaidSpeedB spine dimension state * paidSpeedB spine dimension state := by
  have full : nativeUnpaidSpeed (CoSpine.leaf data wf) dimension state =
      ∏ atom : data.incidence.Atom, atomSpeed wf dimension state atom := by
    unfold nativeUnpaidSpeed
    simp only [MixedFixedRootComposition.Reorder.selectedAtoms, Finset.sdiff_empty]
    rfl
  rw [full]
  exact (Finset.prod_sdiff (Finset.subset_univ (selectedAtomsB spine))).symm

end Speed

/-! ## Reading the paid product of the tail at the parent -/

section ParentProduct

variable {data : MoleculeData} {wf : data.WellFormed}

/-- On a regular parent the paid product of the free tail, read on the
free output, is the parent's product over the embedded tail atoms. -/
theorem paid_speed_freeReader (selection : Finset data.incidence.Atom)
    {tree : CutTree (generalCutOutputData data wf selection true)
      (generalCutOutputData_wellFormed data wf selection true)}
    (next : CoSpineB tree) (dimension : ℕ) (epsilon : ℝ)
    (parent : Definition73AllEdgeRealAssociatedVariables dimension data.incidence)
    (regular : ∀ atom, parent ∈ (canonicalFamily wf atom).definition73RegularContactStateSet epsilon) :
    paidSpeedB next dimension
        (ActualNativeKeptFreeReadback.freeReader data wf selection dimension parent) =
      ∏ atom ∈ (selectedAtomsB next).map (outputAtomEmbedding data wf selection true),
        atomSpeed wf dimension parent atom := by
  unfold paidSpeedB
  rw [Finset.prod_map]
  apply Finset.prod_congr rfl
  intro atom _
  exact congrArg (fun r : ℝ => 1 + r)
    (Section92ActualCanonicalOriginalHeadSpeed.actual_free_reader_incoming_relative_norm
      data wf selection dimension epsilon parent regular atom)

/-- A node that selects no atom: the full product at the parent is the
node's unpaid product times the tail's paid product at the free output. -/
theorem full_speed_eq_of_unselected (selection : Finset data.incidence.Atom)
    {tree : CutTree (generalCutOutputData data wf selection true)
      (generalCutOutputData_wellFormed data wf selection true)}
    (next : CoSpineB tree) (dimension : ℕ) (epsilon : ℝ)
    (parent : Definition73AllEdgeRealAssociatedVariables dimension data.incidence)
    (regular : ∀ atom, parent ∈ (canonicalFamily wf atom).definition73RegularContactStateSet epsilon) :
    (∏ atom : data.incidence.Atom, atomSpeed wf dimension parent atom) =
      (∏ atom ∈ Finset.univ \
          (selectedAtomsB next).map (outputAtomEmbedding data wf selection true),
        atomSpeed wf dimension parent atom) *
        paidSpeedB next dimension
          (ActualNativeKeptFreeReadback.freeReader data wf selection dimension parent) := by
  rw [paid_speed_freeReader selection next dimension epsilon parent regular]
  exact (Finset.prod_sdiff (Finset.subset_univ _)).symm

/-- A selected node: the product over all atoms but the selected head is the
node's unpaid product times the tail's paid product at the free output. -/
theorem erased_speed_eq_of_selected (head : data.incidence.Atom)
    {tree : CutTree (generalCutOutputData data wf (Finset.univ.erase head) true)
      (generalCutOutputData_wellFormed data wf (Finset.univ.erase head) true)}
    (next : CoSpineB tree) (dimension : ℕ) (epsilon : ℝ)
    (parent : Definition73AllEdgeRealAssociatedVariables dimension data.incidence)
    (regular : ∀ atom, parent ∈ (canonicalFamily wf atom).definition73RegularContactStateSet epsilon) :
    (∏ atom ∈ Finset.univ \ {head}, atomSpeed wf dimension parent atom) =
      (∏ atom ∈ Finset.univ \ insert head ((selectedAtomsB next).map
          (outputAtomEmbedding data wf (Finset.univ.erase head) true)),
        atomSpeed wf dimension parent atom) *
        paidSpeedB next dimension
          (ActualNativeKeptFreeReadback.freeReader data wf (Finset.univ.erase head) dimension
            parent) := by
  let e := outputAtomEmbedding data wf (Finset.univ.erase head) true
  have avoid : ∀ site, e site ≠ head := by
    intro site same
    have member := (generalCutOutputAtomEquiv data wf (Finset.univ.erase head) true site).property
    change decide (e site ∈ Finset.univ.erase head) = true at member
    exact (Finset.mem_erase.mp (of_decide_eq_true member)).1 same
  have subset : (selectedAtomsB next).map e ⊆ Finset.univ \ {head} := by
    intro atom member
    obtain ⟨site, _, rfl⟩ := Finset.mem_map.mp member
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by
      rw [Finset.mem_singleton]; exact avoid site⟩
  have sdiff : (Finset.univ \ {head}) \ (selectedAtomsB next).map e =
      Finset.univ \ insert head ((selectedAtomsB next).map e) := by
    ext atom
    simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_singleton, Finset.mem_insert,
      true_and, not_or]
  rw [paid_speed_freeReader (Finset.univ.erase head) next dimension epsilon parent regular,
    ← sdiff]
  exact (Finset.prod_sdiff subset).symm

/-- The unpaid product cannot increase through a node that selects no atom. -/
theorem unpaid_speed_after_unselected_le (selection : Finset data.incidence.Atom)
    {tree : CutTree (generalCutOutputData data wf selection true)
      (generalCutOutputData_wellFormed data wf selection true)}
    (next : CoSpineB tree) (dimension : ℕ) (epsilon : ℝ)
    (parent : Definition73AllEdgeRealAssociatedVariables dimension data.incidence)
    (regular : ∀ atom, parent ∈ (canonicalFamily wf atom).definition73RegularContactStateSet epsilon) :
    nativeUnpaidSpeedB next dimension
        (ActualNativeKeptFreeReadback.freeReader data wf selection dimension parent) ≤
      ∏ atom ∈ Finset.univ \
          (selectedAtomsB next).map (outputAtomEmbedding data wf selection true),
        atomSpeed wf dimension parent atom := by
  let e := outputAtomEmbedding data wf selection true
  let inventory := (Finset.univ \ selectedAtomsB next).map e
  have subset : inventory ⊆ Finset.univ \ (selectedAtomsB next).map e := by
    intro original member
    obtain ⟨atom, unpaid, rfl⟩ := Finset.mem_map.mp member
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩
    intro selected
    obtain ⟨other, paid, same⟩ := Finset.mem_map.mp selected
    have sameAtom : other = atom := e.injective same
    exact (Finset.mem_sdiff.mp unpaid).2 (sameAtom ▸ paid)
  calc
    _ = ∏ atom ∈ inventory, atomSpeed wf dimension parent atom := by
      dsimp only [nativeUnpaidSpeedB, inventory]
      rw [Finset.prod_map]
      apply Finset.prod_congr rfl
      intro atom _
      exact congrArg (fun r : ℝ => 1 + r)
        (Section92ActualCanonicalOriginalHeadSpeed.actual_free_reader_incoming_relative_norm
          data wf selection dimension epsilon parent regular atom)
    _ ≤ _ := Finset.prod_le_prod_of_subset_of_one_le₀ subset
      (fun _ _ => zero_le_one.trans (atomSpeed_one wf dimension parent _))
      (fun _ _ _ => atomSpeed_one wf dimension parent _)

end ParentProduct

/-! ## ENNReal bookkeeping -/

/-- Reading a stand-in bound back: if `x · a⁻¹ ≤ y / (u · a)` with a finite
positive `a`, then `x ≤ y / u`. -/
theorem le_div_of_mul_inv_le_div_mul {x y u a : ℝ≥0∞} (aZero : a ≠ 0) (aTop : a ≠ ⊤)
    (uZero : u ≠ 0) (uTop : u ≠ ⊤)
    (bound : x * a⁻¹ ≤ y / (u * a)) : x ≤ y / u := by
  have split : y / (u * a) = y / u * a⁻¹ := by
    rw [div_eq_mul_inv, div_eq_mul_inv, ENNReal.mul_inv (Or.inl uZero) (Or.inl uTop), mul_assoc]
  rw [split] at bound
  exact (ENNReal.mul_le_mul_iff_left (ENNReal.inv_ne_zero.mpr aTop)
    (ENNReal.inv_ne_top.mpr aZero)).mp bound

/-- The converse bookkeeping for a stand-in hypothesis. -/
theorem mul_inv_le_div_mul_of_le_div {x y u a : ℝ≥0∞}
    (uZero : u ≠ 0) (uTop : u ≠ ⊤)
    (bound : x ≤ y / u) : x * a⁻¹ ≤ y / (u * a) := by
  have split : y / (u * a) = y / u * a⁻¹ := by
    rw [div_eq_mul_inv, div_eq_mul_inv, ENNReal.mul_inv (Or.inl uZero) (Or.inl uTop), mul_assoc]
  rw [split]
  exact mul_le_mul_left bound _

/-! ## The stand-in heads -/

section Stand

open ActualNormalThreeAngularChart

variable {target : MoleculeData} {dimension : ℕ}

/-- The leaf tail of a node: the published continuation with no further node. -/
abbrev leafTail (R : FreeRemainder target) (selection : Finset R.data.incidence.Atom) :
    CoSpineOn (R.peel selection).data (R.peel selection).wf :=
  ⟨.leaf _ _, .leaf _ _⟩

/-- The paid-speed weight of the actual tail, read at the free output. -/
def paidWeight (R : FreeRemainder target) (selection : Finset R.data.incidence.Atom)
    (next : CoSpineBOn (R.peel selection).data (R.peel selection).wf)
    (parent : Definition73AllEdgeRealAssociatedVariables dimension R.data.incidence) : ℝ≥0∞ :=
  (ENNReal.ofReal (paidSpeedB next.2 dimension
    (ActualNativeKeptFreeReadback.freeReader R.data R.wf selection dimension parent)))⁻¹

theorem ofReal_paid_ne_zero (R : FreeRemainder target) (selection : Finset R.data.incidence.Atom)
    (next : CoSpineBOn (R.peel selection).data (R.peel selection).wf)
    (free : Definition73AllEdgeRealAssociatedVariables dimension (R.peel selection).data.incidence) :
    ENNReal.ofReal (paidSpeedB next.2 dimension free) ≠ 0 :=
  ne_of_gt (ENNReal.ofReal_pos.mpr (zero_lt_one.trans_le (paid_speed_oneB next.2 dimension free)))

theorem measurable_paidWeight (R : FreeRemainder target)
    (selection : Finset R.data.incidence.Atom)
    (next : CoSpineBOn (R.peel selection).data (R.peel selection).wf) :
    Measurable (paidWeight (dimension := dimension) R selection next) :=
  (ENNReal.measurable_ofReal.comp ((measurable_paidSpeedB next.2 dimension).comp
    (ActualNativeKeptFreeReadback.measurable_freeReader R.data R.wf selection dimension))).inv

/-- **The stand-in head of a kept node**: the same lift divided by the paid
speed product of the actual tail, on the leaf tail. -/
def standKept (R : FreeRemainder target) (selection : Finset R.data.incidence.Atom)
    (step : KeptStep R.data R.wf selection)
    (next : CoSpineBOn (R.peel selection).data (R.peel selection).wf)
    (current : CPSAtB dimension R
      ⟨.cut selection next.1 (.leaf _ _), .kept selection step next.1 next.2⟩) :
    CPSAt dimension R ⟨.cut selection (leafTail R selection).1 (.leaf _ _),
      .kept selection step (leafTail R selection).1 (leafTail R selection).2⟩ where
  choices := PUnit.unit
  theta := PUnit.unit
  lift F scalar parent := current.lift F scalar parent * paidWeight R selection next parent

/-- **The stand-in head of a `{33B}` node**, with the same lift weight; it is
only used for its support and measurability. -/
def standLift (R : FreeRemainder target) (selection : Finset R.data.incidence.Atom)
    (next : CoSpineBOn (R.peel selection).data (R.peel selection).wf)
    (lift : (ℝ≥0∞ → Definition73AllEdgeRealAssociatedVariables dimension target.incidence → ℝ≥0∞) →
      ℝ≥0∞ → Definition73AllEdgeRealAssociatedVariables dimension R.data.incidence → ℝ≥0∞) :
    (ℝ≥0∞ → Definition73AllEdgeRealAssociatedVariables dimension target.incidence → ℝ≥0∞) →
      ℝ≥0∞ → Definition73AllEdgeRealAssociatedVariables dimension R.data.incidence → ℝ≥0∞ :=
  fun F scalar parent => lift F scalar parent * paidWeight R selection next parent

theorem standKept_after_lift (R : FreeRemainder target)
    (selection : Finset R.data.incidence.Atom) (step : KeptStep R.data R.wf selection)
    (next : CoSpineBOn (R.peel selection).data (R.peel selection).wf)
    (current : CPSAtB dimension R
      ⟨.cut selection next.1 (.leaf _ _), .kept selection step next.1 next.2⟩)
    (epsilon : ℝ)
    (F : ℝ≥0∞ → Definition73AllEdgeRealAssociatedVariables dimension target.incidence → ℝ≥0∞)
    (scalar : ℝ≥0∞)
    (free : Definition73AllEdgeRealAssociatedVariables dimension (R.peel selection).data.incidence) :
    (CPSAt.afterKept R selection step (leafTail R selection) epsilon
        (standKept R selection step next current)).lift F scalar free =
      (current.afterKept R selection step next epsilon).lift F scalar free *
        (ENNReal.ofReal (paidSpeedB next.2 dimension free))⁻¹ := by
  dsimp only [CPSAt.afterKept, CPSAtB.afterKept, standKept]
  have same : (∫⁻ parent, current.lift F scalar parent * paidWeight R selection next parent
      ∂step.kernel R.full dimension epsilon free) =
      ∫⁻ parent, current.lift F scalar parent *
        (ENNReal.ofReal (paidSpeedB next.2 dimension free))⁻¹
          ∂step.kernel R.full dimension epsilon free := by
    apply lintegral_congr_ae
    filter_upwards [step.ae_kernel_freeReader R.full dimension epsilon free] with parent read
    simp only [paidWeight, read]
  rw [same, lintegral_mul_const' _ _
    (ENNReal.inv_ne_top.mpr (ofReal_paid_ne_zero R selection next free)), mul_assoc]

theorem standKept_jointMeasurable (R : FreeRemainder target)
    (selection : Finset R.data.incidence.Atom) (step : KeptStep R.data R.wf selection)
    (next : CoSpineBOn (R.peel selection).data (R.peel selection).wf)
    (current : CPSAtB dimension R
      ⟨.cut selection next.1 (.leaf _ _), .kept selection step next.1 next.2⟩)
    (measurable : current.JointMeasurable) :
    (standKept R selection step next current).JointMeasurable := by
  intro F hF
  exact (measurable F hF).mul ((measurable_paidWeight R selection next).comp measurable_snd)

/-- The full product of a regular parent splits as the node's extended
unpaid product times the tail's paid product at the free output. -/
theorem kept_unpaid_split (R : FreeRemainder target)
    (selection : Finset R.data.incidence.Atom) (step : KeptStep R.data R.wf selection)
    (next : CoSpineBOn (R.peel selection).data (R.peel selection).wf) (epsilon : ℝ)
    (parent : Definition73AllEdgeRealAssociatedVariables dimension R.data.incidence)
    (regular : ∀ atom, parent ∈ (canonicalFamily R.wf atom).definition73RegularContactStateSet
      epsilon) :
    ENNReal.ofReal (nativeUnpaidSpeed (CoSpine.kept selection step (leafTail R selection).1
        (leafTail R selection).2) dimension parent) =
      ENNReal.ofReal (nativeUnpaidSpeedB (CoSpineB.kept selection step next.1 next.2)
        dimension parent) *
        ENNReal.ofReal (paidSpeedB next.2 dimension
          (ActualNativeKeptFreeReadback.freeReader R.data R.wf selection dimension parent)) := by
  have full : nativeUnpaidSpeed (CoSpine.kept selection step (leafTail R selection).1
      (leafTail R selection).2) dimension parent =
      ∏ atom : R.data.incidence.Atom, atomSpeed R.wf dimension parent atom := by
    unfold nativeUnpaidSpeed
    simp only [MixedFixedRootComposition.Reorder.selectedAtoms, Finset.map_empty,
      Finset.sdiff_empty]
    rfl
  rw [full, full_speed_eq_of_unselected selection next.2 dimension epsilon parent regular,
    ENNReal.ofReal_mul (Finset.prod_nonneg fun atom _ =>
      zero_le_one.trans (atomSpeed_one R.wf dimension parent atom))]
  rfl

/-- The stand-in head inherits the previous inventory. -/
theorem standKept_previous (R : FreeRemainder target)
    (selection : Finset R.data.incidence.Atom) (step : KeptStep R.data R.wf selection)
    (next : CoSpineBOn (R.peel selection).data (R.peel selection).wf)
    (current : CPSAtB dimension R
      ⟨.cut selection next.1 (.leaf _ _), .kept selection step next.1 next.2⟩)
    (epsilon gamma : ℝ) (C : ℝ≥0∞)
    (G : Definition73AllEdgeRealAssociatedVariables dimension target.incidence → ℝ≥0∞)
    (supported : ∀ scalar parent, current.lift (fun _ original => G original) scalar parent ≠ 0 →
      ∀ atom, parent ∈ (canonicalFamily R.wf atom).definition73RegularContactStateSet epsilon)
    (previous : ∀ scalar parent, current.lift (fun _ original => G original) scalar parent ≤
      (C * ENNReal.ofReal (Real.exp (-gamma * ∑ edge ∈ R.data.incidence.bottomEndEdges,
        ‖(parent.1 edge).2‖ ^ 2))) /
        ENNReal.ofReal (nativeUnpaidSpeedB (CoSpineB.kept selection step next.1 next.2)
          dimension parent)) :
    ∀ scalar parent, (standKept R selection step next current).lift
        (fun _ original => G original) scalar parent ≤
      (C * ENNReal.ofReal (Real.exp (-gamma * ∑ edge ∈ R.data.incidence.bottomEndEdges,
        ‖(parent.1 edge).2‖ ^ 2))) /
        ENNReal.ofReal (nativeUnpaidSpeed (CoSpine.kept selection step (leafTail R selection).1
          (leafTail R selection).2) dimension parent) := by
  intro scalar parent
  change current.lift (fun _ original => G original) scalar parent *
      paidWeight R selection next parent ≤ _
  by_cases nonzero : current.lift (fun _ original => G original) scalar parent = 0
  · rw [nonzero, zero_mul]
    exact bot_le
  · have regular := supported scalar parent nonzero
    rw [kept_unpaid_split R selection step next epsilon parent regular]
    exact mul_inv_le_div_mul_of_le_div
      (ne_of_gt (ENNReal.ofReal_pos.mpr (zero_lt_one.trans_le
        (native_unpaid_speed_oneB _ dimension parent)))) ENNReal.ofReal_ne_top
      (previous scalar parent)

/-- A stand-in bound on the leaf tail reads back as the actual bound. -/
theorem stand_readback (R : FreeRemainder target) (selection : Finset R.data.incidence.Atom)
    (next : CoSpineBOn (R.peel selection).data (R.peel selection).wf)
    (free : Definition73AllEdgeRealAssociatedVariables dimension (R.peel selection).data.incidence)
    (x y : ℝ≥0∞)
    (bound : x * (ENNReal.ofReal (paidSpeedB next.2 dimension free))⁻¹ ≤
      y / ENNReal.ofReal (nativeUnpaidSpeed (leafTail R selection).2 dimension free)) :
    x ≤ y / ENNReal.ofReal (nativeUnpaidSpeedB next.2 dimension free) := by
  rw [native_unpaid_speed_leaf_eq next.2 dimension free,
    ENNReal.ofReal_mul (zero_le_one.trans (native_unpaid_speed_oneB next.2 dimension free))]
    at bound
  exact le_div_of_mul_inv_le_div_mul (ofReal_paid_ne_zero R selection next free)
    ENNReal.ofReal_ne_top
    (ne_of_gt (ENNReal.ofReal_pos.mpr (zero_lt_one.trans_le
      (native_unpaid_speed_oneB next.2 dimension free)))) ENNReal.ofReal_ne_top bound

end Stand

/-! ## Selected stand-in heads -/

section StandSelected

open ActualNormalThreeAngularChart

variable {target : MoleculeData} {dimension : ℕ}

/-- **The stand-in head of a selected O node**, with the SAME head choice
and angle. -/
def standSelectedO (R : FreeRemainder target) {child : MoleculeData}
    (deletion : ODeletion R.data child)
    (shape : (generalCutOutputData R.data R.wf (Finset.univ.erase deletion.site.atom)
      false).incidence.PieceIsThree Finset.univ Finset.univ)
    (next : CoSpineBOn (R.peel (Finset.univ.erase deletion.site.atom)).data
      (R.peel (Finset.univ.erase deletion.site.atom)).wf)
    (current : CPSAtB dimension R
      ⟨.cut (Finset.univ.erase deletion.site.atom) next.1 (.leaf _ _),
        .normalSelect deletion shape next.1 next.2⟩) :
    CPSAt dimension R
      ⟨.cut (Finset.univ.erase deletion.site.atom)
          (leafTail R (Finset.univ.erase deletion.site.atom)).1 (.leaf _ _),
        .normalSelect deletion shape (leafTail R (Finset.univ.erase deletion.site.atom)).1
          (leafTail R (Finset.univ.erase deletion.site.atom)).2⟩ where
  choices := (current.choices.1, PUnit.unit)
  theta := (current.theta.1, PUnit.unit)
  lift F scalar parent := current.lift F scalar parent *
    paidWeight R (Finset.univ.erase deletion.site.atom) next parent

/-- **The stand-in head of a selected C node**, with the SAME head geometry
and angle. -/
def standSelectedC (R : FreeRemainder target) (site : R.data.incidence.Atom)
    (kind : R.data.incidence.atomKind site = .C)
    (shape : (generalCutOutputData R.data R.wf (Finset.univ.erase site) false).incidence.PieceIsThree
      Finset.univ Finset.univ)
    (next : CoSpineBOn (R.peel (Finset.univ.erase site)).data
      (R.peel (Finset.univ.erase site)).wf)
    (current : CPSAtB dimension R
      ⟨.cut (Finset.univ.erase site) next.1 (.leaf _ _),
        .collisionSelect R.wf site kind shape next.1 next.2⟩) :
    CPSAt dimension R
      ⟨.cut (Finset.univ.erase site) (leafTail R (Finset.univ.erase site)).1 (.leaf _ _),
        .collisionSelect R.wf site kind shape (leafTail R (Finset.univ.erase site)).1
          (leafTail R (Finset.univ.erase site)).2⟩ where
  choices := (current.choices.1, PUnit.unit)
  theta := (current.theta.1, PUnit.unit)
  lift F scalar parent := current.lift F scalar parent *
    paidWeight R (Finset.univ.erase site) next parent

/-- The full product but the selected head splits as the extended unpaid
product times the tail's paid product at the free output. -/
theorem selected_unpaid_split (R : FreeRemainder target) (head : R.data.incidence.Atom)
    {tree : CutTree (generalCutOutputData R.data R.wf (Finset.univ.erase head) true)
      (generalCutOutputData_wellFormed R.data R.wf (Finset.univ.erase head) true)}
    (next : CoSpineB tree)
    (stand : CoSpine (CutTree.cut (data := R.data) (wellFormed := R.wf) (Finset.univ.erase head)
      (CutTree.leaf (generalCutOutputData R.data R.wf (Finset.univ.erase head) true)
        (generalCutOutputData_wellFormed R.data R.wf (Finset.univ.erase head) true))
      (CutTree.leaf (generalCutOutputData R.data R.wf (Finset.univ.erase head) false)
        (generalCutOutputData_wellFormed R.data R.wf (Finset.univ.erase head) false))))
    (standSelected : MixedFixedRootComposition.Reorder.selectedAtoms stand = {head})
    (actual : CoSpineB (CutTree.cut (data := R.data) (wellFormed := R.wf)
      (Finset.univ.erase head) tree
      (CutTree.leaf (generalCutOutputData R.data R.wf (Finset.univ.erase head) false)
        (generalCutOutputData_wellFormed R.data R.wf (Finset.univ.erase head) false))))
    (actualSelected : selectedAtomsB actual = insert head ((selectedAtomsB next).map
      (outputAtomEmbedding R.data R.wf (Finset.univ.erase head) true)))
    (epsilon : ℝ)
    (parent : Definition73AllEdgeRealAssociatedVariables dimension R.data.incidence)
    (regular : ∀ atom, parent ∈ (canonicalFamily R.wf atom).definition73RegularContactStateSet
      epsilon) :
    ENNReal.ofReal (nativeUnpaidSpeed stand dimension parent) =
      ENNReal.ofReal (nativeUnpaidSpeedB actual dimension parent) *
        ENNReal.ofReal (paidSpeedB next dimension
          (ActualNativeKeptFreeReadback.freeReader R.data R.wf (Finset.univ.erase head)
            dimension parent)) := by
  have erased : nativeUnpaidSpeed stand dimension parent =
      ∏ atom ∈ Finset.univ \ {head}, atomSpeed R.wf dimension parent atom := by
    unfold nativeUnpaidSpeed
    rw [standSelected]
    rfl
  have actualEq : nativeUnpaidSpeedB actual dimension parent =
      ∏ atom ∈ Finset.univ \ insert head ((selectedAtomsB next).map
        (outputAtomEmbedding R.data R.wf (Finset.univ.erase head) true)),
        atomSpeed R.wf dimension parent atom := by
    unfold nativeUnpaidSpeedB
    rw [actualSelected]
  rw [erased, erased_speed_eq_of_selected head next dimension epsilon parent regular,
    ENNReal.ofReal_mul (Finset.prod_nonneg fun atom _ =>
      zero_le_one.trans (atomSpeed_one R.wf dimension parent atom)), actualEq]

theorem standSelectedO_jointMeasurable (R : FreeRemainder target) {child : MoleculeData}
    (deletion : ODeletion R.data child)
    (shape : (generalCutOutputData R.data R.wf (Finset.univ.erase deletion.site.atom)
      false).incidence.PieceIsThree Finset.univ Finset.univ)
    (next : CoSpineBOn (R.peel (Finset.univ.erase deletion.site.atom)).data
      (R.peel (Finset.univ.erase deletion.site.atom)).wf)
    (current : CPSAtB dimension R
      ⟨.cut (Finset.univ.erase deletion.site.atom) next.1 (.leaf _ _),
        .normalSelect deletion shape next.1 next.2⟩)
    (measurable : current.JointMeasurable) :
    (standSelectedO R deletion shape next current).JointMeasurable := by
  intro F hF
  exact (measurable F hF).mul ((measurable_paidWeight R _ next).comp measurable_snd)

theorem standSelectedC_jointMeasurable (R : FreeRemainder target) (site : R.data.incidence.Atom)
    (kind : R.data.incidence.atomKind site = .C)
    (shape : (generalCutOutputData R.data R.wf (Finset.univ.erase site) false).incidence.PieceIsThree
      Finset.univ Finset.univ)
    (next : CoSpineBOn (R.peel (Finset.univ.erase site)).data
      (R.peel (Finset.univ.erase site)).wf)
    (current : CPSAtB dimension R
      ⟨.cut (Finset.univ.erase site) next.1 (.leaf _ _),
        .collisionSelect R.wf site kind shape next.1 next.2⟩)
    (measurable : current.JointMeasurable) :
    (standSelectedC R site kind shape next current).JointMeasurable := by
  intro F hF
  exact (measurable F hF).mul ((measurable_paidWeight R _ next).comp measurable_snd)

end StandSelected

/-! ## The `{33B}` node -/

section ThirtyThreeB

open MoleculeData.GeneralCutOutputCarriers GeneralCutOutputRegular
open MoleculeData.GeneralCutOutputFactors RawIncidence.OvSegment.GeneralCutOriginalFactors
open RawIncidence.OvSegment.GeneralCutPhaseReader
open RawIncidence.OvSegment.GeneralCutRegularContactSupport

-- copy of the private cut_reader_port_phaseB in Section92ActualWordBuildPrefixB
private theorem cut_reader_port_phase (target : MoleculeData) (wf : target.WellFormed)
    (selection : Finset target.incidence.Atom) (side : Bool) (dimension : ℕ)
    (state : Definition73AllEdgeRealAssociatedVariables dimension target.incidence)
    (threshold : ℝ)
    (regular : ∀ atom, state ∈
      (ActualNativeFreeSpine.canonicalFamily wf atom).definition73RegularContactStateSet threshold)
    (p : (generalCutOutputData target wf selection side).incidence.Port) :
    (generalCutOutputState target wf selection side
      (generalCutOriginalState wf.linePathWellFormed wf.parentAcyclic selection state)).1
        ((generalCutOutputData target wf selection side).incidence.portEdge p) =
      state.1 (target.incidence.portEdge
        (generalCutOutputPortEquiv target wf selection side p).val) := by
  let restriction := generalCutOutputRealization target wf selection side
  have mapped := restriction.portEdge_map (restriction.portEquiv.symm p)
  have edgeRead := congrArg (fun edge => (restriction.edgeEquiv.symm edge).val) mapped
  simp only [Equiv.symm_apply_apply, Equiv.apply_symm_apply] at edgeRead
  change (generalCutOutputEdgeEquiv target wf selection side
    ((generalCutOutputData target wf selection side).incidence.portEdge p)).val =
      (generalCutData target wf selection).incidence.portEdge
        (generalCutOutputPortEquiv target wf selection side p).val at edgeRead
  rw [generalCutOutputState_phase, edgeRead]
  exact generalCutPhaseReader_port wf.linePathWellFormed wf.parentAcyclic selection dimension
    state.1 (originalAffectedBondDiagonal_of_regularContact wf.linePathWellFormed selection
      dimension (ActualNativeFreeSpine.canonicalFamily wf) threshold state regular) _

/-- Every nonempty edge of an actual cut output carries a parent velocity,
so it is capped with the parent. -/
theorem output_edge_capped (data : MoleculeData) (wf : data.WellFormed)
    (selection : Finset data.incidence.Atom) (side : Bool) (dimension : ℕ) (epsilon cap : ℝ)
    (state : Definition73AllEdgeRealAssociatedVariables dimension data.incidence)
    (regular : ∀ atom, state ∈ (canonicalFamily wf atom).definition73RegularContactStateSet epsilon)
    (capped : ∀ edge, ‖(state.1 edge).2‖ ≤ cap)
    (edge : (generalCutOutputData data wf selection side).incidence.Edge)
    (notEmpty : (generalCutOutputData data wf selection side).incidence.edgeForm edge ≠
      .emptyEnd) :
    ‖((generalCutOutputState data wf selection side
      (generalCutOriginalState wf.linePathWellFormed wf.parentAcyclic selection state)).1
        edge).2‖ ≤ cap := by
  obtain ⟨port, portEdge⟩ := ((generalCutOutputData data wf selection side).incidence.edge_ne_emptyEnd_iff_exists_port
    (generalCutOutputData_wellFormed data wf selection side).linePathWellFormed edge).mp notEmpty
  rw [← portEdge, cut_reader_port_phase data wf selection side dimension state epsilon regular port]
  exact capped _

/-- Every fixed end of an actual fixed output carries a parent velocity, so
it is capped with the parent. -/
theorem fixed_output_fixed_end_capped (data : MoleculeData) (wf : data.WellFormed)
    (selection : Finset data.incidence.Atom) (dimension : ℕ) (epsilon cap : ℝ)
    (state : Definition73AllEdgeRealAssociatedVariables dimension data.incidence)
    (regular : ∀ atom, state ∈ (canonicalFamily wf atom).definition73RegularContactStateSet epsilon)
    (capped : ∀ edge, ‖(state.1 edge).2‖ ≤ cap)
    (edge : (generalCutOutputData data wf selection false).incidence.Edge)
    (fixed : edge ∈ (generalCutOutputData data wf selection false).incidence.fixedEndEdges) :
    ‖((generalCutOutputState data wf selection false
      (generalCutOriginalState wf.linePathWellFormed wf.parentAcyclic selection state)).1
        edge).2‖ ≤ cap := by
  have notEmpty : (generalCutOutputData data wf selection false).incidence.edgeForm edge ≠
      .emptyEnd := by
    rw [(RawIncidence.mem_fixedEndEdges _ edge).mp fixed]
    exact fun same => by cases same
  exact output_edge_capped data wf selection false dimension epsilon cap state regular capped
    edge notEmpty

/-- **The bottom energy through an actual cut, on the capped sector**: the
free output's bottom energy exceeds the parent's by at most the energy of the
fixed output's fixed ends, each capped. No sign of the fixed output's signed
energy is assumed. -/
theorem free_bottom_energy_le_add_fixed (data : MoleculeData) (wf : data.WellFormed)
    (full : data.IsFull) (selection : Finset data.incidence.Atom) (dimension : ℕ)
    (epsilon cap : ℝ)
    (state : Definition73AllEdgeRealAssociatedVariables dimension data.incidence)
    (regular : ∀ atom, state ∈ (canonicalFamily wf atom).definition73RegularContactStateSet epsilon)
    (capped : ∀ edge, ‖(state.1 edge).2‖ ≤ cap) :
    (∑ edge ∈ (generalCutOutputData data wf selection true).incidence.bottomEndEdges,
      ‖((ActualNativeKeptFreeReadback.freeReader data wf selection dimension state).1 edge).2‖ ^ 2) ≤
      (∑ edge ∈ data.incidence.bottomEndEdges, ‖(state.1 edge).2‖ ^ 2) +
        ((generalCutOutputData data wf selection false).incidence.fixedEndEdges.card : ℝ) *
          cap ^ 2 := by
  have balance := Section92ActualOriginalPrefixBottomEnergy.actual_cut_signed_end_energy_add
    data wf selection dimension epsilon (canonicalFamily wf) state regular
  have sourceFixed : data.incidence.fixedEndEdges = ∅ := full
  have freeFixed : (generalCutOutputData data wf selection true).incidence.fixedEndEdges = ∅ :=
    ActualGeneralFreeFullness.generalCutOutput_free_isFull data wf selection full
  simp only [sourceFixed, freeFixed, Finset.sum_empty, sub_zero] at balance
  let fixedState := generalCutOutputState data wf selection false
    (generalCutOriginalState wf.linePathWellFormed wf.parentAcyclic selection state)
  have bottomNonnegative : 0 ≤
      ∑ edge ∈ (generalCutOutputData data wf selection false).incidence.bottomEndEdges,
        ‖(fixedState.1 edge).2‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have fixedBound :
      ∑ edge ∈ (generalCutOutputData data wf selection false).incidence.fixedEndEdges,
        ‖(fixedState.1 edge).2‖ ^ 2 ≤
      ((generalCutOutputData data wf selection false).incidence.fixedEndEdges.card : ℝ) *
        cap ^ 2 := by
    have each : ∀ edge ∈ (generalCutOutputData data wf selection false).incidence.fixedEndEdges,
        ‖(fixedState.1 edge).2‖ ^ 2 ≤ cap ^ 2 := by
      intro edge member
      have bound := fixed_output_fixed_end_capped data wf selection dimension epsilon cap state
        regular capped edge member
      exact pow_le_pow_left₀ (norm_nonneg _) bound 2
    calc
      _ ≤ ∑ _edge ∈ (generalCutOutputData data wf selection false).incidence.fixedEndEdges,
          cap ^ 2 := Finset.sum_le_sum each
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  change (∑ edge ∈ (generalCutOutputData data wf selection true).incidence.bottomEndEdges,
      ‖((ActualNativeKeptFreeReadback.freeReader data wf selection dimension state).1 edge).2‖ ^ 2) +
    ((∑ edge ∈ (generalCutOutputData data wf selection false).incidence.bottomEndEdges,
        ‖(fixedState.1 edge).2‖ ^ 2) -
      ∑ edge ∈ (generalCutOutputData data wf selection false).incidence.fixedEndEdges,
        ‖(fixedState.1 edge).2‖ ^ 2) =
    ∑ edge ∈ data.incidence.bottomEndEdges, ‖(state.1 edge).2‖ ^ 2 at balance
  linarith

variable {target : MoleculeData} {dimension : ℕ}

/-- **The `{33B}` node of the same-current Gaussian inventory.** The parent
is integrated against the node's own step kernel at the current free state.
On the support the parent is regular and capped; the free bottom energy then
exceeds the parent's by at most `card(fixed ends) · cap²`, the unpaid product
cannot increase (the node selects no atom), and the step kernel's mass on the
support set, with the fixed output's epsilon factor, is the node's own
Proposition 9.3(2) bound `M`. -/
theorem thirtyThreeB_inventory_stepB (R : FreeRemainder target)
    (selection : Finset R.data.incidence.Atom)
    (leaf : TwoSidedLeaf (generalCutOutputData R.data R.wf selection false)
      (generalCutOutputData_wellFormed R.data R.wf selection false))
    (next : CoSpineBOn (R.peel selection).data (R.peel selection).wf)
    (current : CPSAtB dimension R
      ⟨.cut selection next.1 (.leaf _ _), .thirtyThreeB selection leaf next.1 next.2⟩)
    (epsilon gamma cap : ℝ) (gammaNonnegative : 0 ≤ gamma) (C : ℝ≥0∞)
    (G : Definition73AllEdgeRealAssociatedVariables dimension target.incidence → ℝ≥0∞)
    (supported : ∀ scalar parent, current.lift (fun _ original => G original) scalar parent ≠ 0 →
      ∀ atom, parent ∈ (canonicalFamily R.wf atom).definition73RegularContactStateSet epsilon)
    (capped : ∀ scalar parent, current.lift (fun _ original => G original) scalar parent ≠ 0 →
      ∀ edge, ‖(parent.1 edge).2‖ ≤ cap)
    (S : Set (Definition73AllEdgeRealAssociatedVariables dimension R.data.incidence))
    (measurableS : MeasurableSet S)
    (inS : ∀ scalar parent, current.lift (fun _ original => G original) scalar parent ≠ 0 →
      parent ∈ S)
    (M : ℝ≥0∞)
    (mass : ∀ free, ENNReal.ofReal (definition73AssociatedEpsilonFactor dimension
        (generalCutOutputData R.data R.wf selection false).incidence epsilon) *
      leaf.stepKernel R.full dimension epsilon free S ≤ M)
    (previous : ∀ scalar parent, current.lift (fun _ original => G original) scalar parent ≤
      (C * ENNReal.ofReal (Real.exp (-gamma * ∑ edge ∈ R.data.incidence.bottomEndEdges,
        ‖(parent.1 edge).2‖ ^ 2))) /
        ENNReal.ofReal (nativeUnpaidSpeedB (CoSpineB.thirtyThreeB selection leaf next.1 next.2)
          dimension parent))
    (scalar : ℝ≥0∞)
    (free : Definition73AllEdgeRealAssociatedVariables dimension (R.peel selection).data.incidence) :
    (current.afterThirtyThreeB R selection leaf next epsilon).lift
        (fun _ original => G original) scalar free ≤
      (M * ENNReal.ofReal (Real.exp (gamma *
          (((generalCutOutputData R.data R.wf selection false).incidence.fixedEndEdges.card : ℝ) *
            cap ^ 2))) *
        (C * ENNReal.ofReal (Real.exp (-gamma *
          ∑ edge ∈ (R.peel selection).data.incidence.bottomEndEdges, ‖(free.1 edge).2‖ ^ 2)))) /
        ENNReal.ofReal (nativeUnpaidSpeedB next.2 dimension free) := by
  let U := fun parent => current.lift (fun _ original => G original) scalar parent
  let k : ℝ := ((generalCutOutputData R.data R.wf selection false).incidence.fixedEndEdges.card : ℝ)
  let debt := ENNReal.ofReal (Real.exp (gamma * (k * cap ^ 2)))
  let freeGaussian := ENNReal.ofReal (Real.exp (-gamma *
    ∑ edge ∈ (R.peel selection).data.incidence.bottomEndEdges, ‖(free.1 edge).2‖ ^ 2))
  let tail := ENNReal.ofReal (nativeUnpaidSpeedB next.2 dimension free)
  let D := (debt * (C * freeGaussian)) / tail
  have pointwise : ∀ᵐ parent ∂leaf.stepKernel R.full dimension epsilon free,
      U parent ≤ S.indicator (fun _ => D) parent := by
    filter_upwards [TwoSidedLeaf.ae_stepKernel_freeReader leaf R.full dimension epsilon free]
      with parent read
    by_cases nonzero : U parent = 0
    · rw [nonzero]
      exact bot_le
    · have regular := supported scalar parent nonzero
      have cap' := capped scalar parent nonzero
      rw [Set.indicator_of_mem (inS scalar parent nonzero)]
      have energy := free_bottom_energy_le_add_fixed R.data R.wf R.full selection dimension
        epsilon cap parent regular cap'
      rw [read] at energy
      have energy' : (∑ edge ∈ (R.peel selection).data.incidence.bottomEndEdges,
            ‖(free.1 edge).2‖ ^ 2) ≤
          (∑ edge ∈ R.data.incidence.bottomEndEdges, ‖(parent.1 edge).2‖ ^ 2) + k * cap ^ 2 :=
        energy
      have gaussian : ENNReal.ofReal (Real.exp (-gamma *
          ∑ edge ∈ R.data.incidence.bottomEndEdges, ‖(parent.1 edge).2‖ ^ 2)) ≤
          debt * freeGaussian := by
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
        apply ENNReal.ofReal_le_ofReal
        apply Real.exp_le_exp.mpr
        have scaled := mul_le_mul_of_nonneg_left energy' gammaNonnegative
        rw [mul_add] at scaled
        change -gamma * _ ≤ gamma * (k * cap ^ 2) + -gamma * _
        linarith
      have unpaid := unpaid_speed_after_unselected_le selection next.2 dimension epsilon
        parent regular
      rw [read] at unpaid
      have unpaidEq : nativeUnpaidSpeedB (CoSpineB.thirtyThreeB selection leaf next.1 next.2)
          dimension parent = ∏ atom ∈ Finset.univ \ (selectedAtomsB next.2).map
            (outputAtomEmbedding R.data R.wf selection true), atomSpeed R.wf dimension parent atom :=
        rfl
      calc
        U parent ≤ (C * ENNReal.ofReal (Real.exp (-gamma *
            ∑ edge ∈ R.data.incidence.bottomEndEdges, ‖(parent.1 edge).2‖ ^ 2))) /
            ENNReal.ofReal (nativeUnpaidSpeedB
              (CoSpineB.thirtyThreeB selection leaf next.1 next.2) dimension parent) :=
          previous scalar parent
        _ ≤ (C * (debt * freeGaussian)) / tail := by
          apply ENNReal.div_le_div (mul_le_mul_right gaussian C)
          rw [unpaidEq]
          exact ENNReal.ofReal_le_ofReal unpaid
        _ = D := by
          dsimp only [D]
          rw [div_eq_mul_inv, div_eq_mul_inv]
          ac_rfl
  have integral : (∫⁻ parent, U parent ∂leaf.stepKernel R.full dimension epsilon free) ≤
      D * leaf.stepKernel R.full dimension epsilon free S := by
    calc
      _ ≤ ∫⁻ parent, S.indicator (fun _ => D) parent
          ∂leaf.stepKernel R.full dimension epsilon free := lintegral_mono_ae pointwise
      _ = D * leaf.stepKernel R.full dimension epsilon free S :=
        lintegral_indicator_const measurableS D
  change ENNReal.ofReal (definition73AssociatedEpsilonFactor dimension
      (generalCutOutputData R.data R.wf selection false).incidence epsilon) *
      (∫⁻ parent, U parent ∂leaf.stepKernel R.full dimension epsilon free) ≤ _
  calc
    _ ≤ ENNReal.ofReal (definition73AssociatedEpsilonFactor dimension
          (generalCutOutputData R.data R.wf selection false).incidence epsilon) *
        (D * leaf.stepKernel R.full dimension epsilon free S) := mul_le_mul_right integral _
    _ = D * (ENNReal.ofReal (definition73AssociatedEpsilonFactor dimension
          (generalCutOutputData R.data R.wf selection false).incidence epsilon) *
        leaf.stepKernel R.full dimension epsilon free S) := by ac_rfl
    _ ≤ D * M := mul_le_mul_right (mass free) D
    _ = _ := by
      dsimp only [D, debt, freeGaussian, tail, k]
      rw [div_eq_mul_inv, div_eq_mul_inv]
      ac_rfl

end ThirtyThreeB

/-! ## The inventory of a current and its kept/selected steps -/

section Inventory

open ActualNormalThreeAngularChart Section92ActualCanonicalCThreeNativeEvent

variable {target : MoleculeData} {dimension : ℕ}

/-- **A numerical inventory of THIS extended current**, with a specified
scalar cost. -/
def GaussianInventoryAtB {R : FreeRemainder target} {spine : CoSpineBOn R.data R.wf}
    (current : CPSAtB dimension R spine) (gamma : ℝ)
    (G : Definition73AllEdgeRealAssociatedVariables dimension target.incidence → ℝ≥0∞)
    (C : ℝ≥0∞) : Prop :=
  C ≠ ⊤ ∧ ∀ scalar state,
    current.lift (fun _ original => G original) scalar state ≤
      (C * ENNReal.ofReal (Real.exp (-gamma *
        ∑ edge ∈ R.data.incidence.bottomEndEdges, ‖(state.1 edge).2‖ ^ 2))) /
          ENNReal.ofReal (nativeUnpaidSpeedB spine.2 dimension state)

theorem gaussian_inventory_at_reindexB {R : FreeRemainder target}
    {spine spine' : CoSpineBOn R.data R.wf}
    (same : spine = spine') (current : CPSAtB dimension R spine) (gamma : ℝ)
    (G : Definition73AllEdgeRealAssociatedVariables dimension target.incidence → ℝ≥0∞)
    (C : ℝ≥0∞) (inventory : GaussianInventoryAtB current gamma G C) :
    GaussianInventoryAtB (current.reindexSpine same) gamma G C := by
  cases same
  exact inventory

theorem gaussian_inventory_at_transportB {R R' : FreeRemainder target}
    {spine : CoSpineBOn R.data R.wf} {spine' : CoSpineBOn R'.data R'.wf}
    {current : CPSAtB dimension R spine} {current' : CPSAtB dimension R' spine'}
    (sameR : R = R') (sameSpine : HEq spine spine') (same : HEq current current')
    (gamma : ℝ)
    (G : Definition73AllEdgeRealAssociatedVariables dimension target.incidence → ℝ≥0∞)
    (C : ℝ≥0∞) (inventory : GaussianInventoryAtB current gamma G C) :
    GaussianInventoryAtB current' gamma G C := by
  cases sameR
  cases (eq_of_heq sameSpine)
  cases (eq_of_heq same)
  exact inventory

-- copy of the private keptGaussianCost in Section92ActualCanonicalCThreeNativeEvent
/-- The per-node cost of a kept node (unchanged from the published fold). -/
def keptGaussianCostB (R : FreeRemainder target) (selection : Finset R.data.incidence.Atom)
    (step : KeptStep R.data R.wf selection) (epsilon gamma : ℝ)
    (a b : R.data.incidence.Atom → ℝ)
    (center : R.data.incidence.Edge → Position dimension)
    (radius : R.data.incidence.Edge → ℝ) : ℝ≥0∞ :=
  match step with
  | .normalThree deletion _ =>
      volume (Set.Ioo (a deletion.site.atom) (b deletion.site.atom)) *
        collisionLocalizationMass gamma dimension
  | .normalC site _ _ _ =>
      volume (Set.Ioo (a site) (b site)) * collisionLocalizationMass gamma dimension
  | .sameSideTwo _ _ _ => 1
  | .mixedTwo _ _ _ _ _ _ _ _ => 1
  | .twoC _ _ _ _ _ => 1
  | .isolated selected unaffected =>
      let B := generalCutOutputData R.data R.wf selected false
      let edgeOf := fun edge : B.incidence.Edge =>
        (MixedFixedRootComposition.unaffectedEdgeEquiv R.data R.wf selected unaffected).symm
          (generalCutOutputEdgeEquiv R.data R.wf selected false edge).val
      ENNReal.ofReal (definition73AssociatedEpsilonFactor dimension B.incidence epsilon) *
        ∏ edge : B.incidence.BottomEnd,
          (volume : Measure (Position dimension))
            (Metric.closedBall (center (edgeOf edge.1)) (radius (edgeOf edge.1))) *
              gaussianMass gamma dimension

-- copy of the private keptGaussianCost_ne_top in Section92ActualCanonicalCThreeNativeEvent
theorem keptGaussianCostB_ne_top (R : FreeRemainder target)
    (selection : Finset R.data.incidence.Atom)
    (step : KeptStep R.data R.wf selection) (epsilon gamma : ℝ)
    (gammaPositive : 0 < gamma) (a b : R.data.incidence.Atom → ℝ)
    (center : R.data.incidence.Edge → Position dimension)
    (radius : R.data.incidence.Edge → ℝ) :
    keptGaussianCostB R selection step epsilon gamma a b center radius ≠ ⊤ := by
  cases step with
  | normalThree deletion shape =>
      exact ENNReal.mul_ne_top (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
        (collisionLocalizationMass_ne_top gammaPositive)
  | normalC site kind shape geometry =>
      exact ENNReal.mul_ne_top (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
        (collisionLocalizationMass_ne_top gammaPositive)
  | sameSideTwo deletion shape sameSide => exact ENNReal.one_ne_top
  | mixedTwo deletion shape upper lower upperSide lowerSide upperFixed lowerFixed =>
      exact ENNReal.one_ne_top
  | twoC site kind shape side sideShape => exact ENNReal.one_ne_top
  | isolated selected unaffected =>
      apply ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      apply ENNReal.prod_ne_top
      intro edge _
      exact ENNReal.mul_ne_top (isCompact_closedBall _ _).measure_lt_top.ne
        (gaussianMass_ne_top gammaPositive dimension)

private theorem left_nonzero {x w : ℝ≥0∞} (nonzero : x * w ≠ 0) : x ≠ 0 :=
  fun zero => nonzero (by rw [zero, zero_mul])

/-- **A kept node of the extended co-spine**, through the published one-node
steps applied to the stand-in head. -/
theorem kept_gaussian_inventory_at_costB (R : FreeRemainder target)
    (selection : Finset R.data.incidence.Atom) (step : KeptStep R.data R.wf selection)
    (next : CoSpineBOn (R.peel selection).data (R.peel selection).wf)
    (current : CPSAtB dimension R
      ⟨.cut selection next.1 (.leaf _ _), .kept selection step next.1 next.2⟩)
    (positiveDimension : 0 < dimension) (epsilon gamma : ℝ)
    (positive : 0 < epsilon) (gammaPositive : 0 < gamma)
    (G : Definition73AllEdgeRealAssociatedVariables dimension target.incidence → ℝ≥0∞)
    (measurableG : Measurable G) (measurableCurrent : current.JointMeasurable)
    (supported : ∀ scalar parent, current.lift (fun _ original => G original) scalar parent ≠ 0 →
      ∀ atom, parent ∈ (canonicalFamily R.wf atom).definition73RegularContactStateSet epsilon)
    (a b : R.data.incidence.Atom → ℝ)
    (clock : ∀ scalar parent, current.lift (fun _ original => G original) scalar parent ≠ 0 →
      ∀ atom, parent.2 atom ∈ Set.Ioo (a atom) (b atom))
    (center : R.data.incidence.Edge → Position dimension)
    (radius : R.data.incidence.Edge → ℝ)
    (boxed : ∀ scalar parent, current.lift (fun _ original => G original) scalar parent ≠ 0 →
      parent ∈ ActualFreeSpatialBoxDescent.edgePositionBox R.data.incidence center radius)
    (C : ℝ≥0∞) (previous : GaussianInventoryAtB current gamma G C) :
    GaussianInventoryAtB (current.afterKept R selection step next epsilon) gamma G
      (keptGaussianCostB R selection step epsilon gamma a b center radius * C) := by
  have finiteCost := keptGaussianCostB_ne_top R selection step epsilon gamma gammaPositive
    a b center radius
  refine ⟨ENNReal.mul_ne_top finiteCost previous.1, ?_⟩
  intro scalar state
  have standMeasurable := standKept_jointMeasurable R selection step next current
    measurableCurrent
  have standSupported : ∀ scalar parent, (standKept R selection step next current).lift
      (fun _ original => G original) scalar parent ≠ 0 →
      ∀ atom, parent ∈ (canonicalFamily R.wf atom).definition73RegularContactStateSet epsilon :=
    fun scalar parent nonzero => supported scalar parent (left_nonzero nonzero)
  have standClock : ∀ scalar parent, (standKept R selection step next current).lift
      (fun _ original => G original) scalar parent ≠ 0 →
      ∀ atom, parent.2 atom ∈ Set.Ioo (a atom) (b atom) :=
    fun scalar parent nonzero => clock scalar parent (left_nonzero nonzero)
  have standBoxed : ∀ scalar parent, (standKept R selection step next current).lift
      (fun _ original => G original) scalar parent ≠ 0 →
      parent ∈ ActualFreeSpatialBoxDescent.edgePositionBox R.data.incidence center radius :=
    fun scalar parent nonzero => boxed scalar parent (left_nonzero nonzero)
  have standPrevious := standKept_previous R selection step next current epsilon gamma C G
    supported previous.2
  apply stand_readback R selection next state
  rw [← standKept_after_lift R selection step next current epsilon]
  cases step with
  | normalThree deletion shape =>
      exact (normal_o_three_kept_gaussian_inventory_step R deletion shape (leafTail R _)
        (standKept R _ _ next current) positiveDimension epsilon gamma (a deletion.site.atom)
          (b deletion.site.atom) positive gammaPositive C previous.1 G measurableG standMeasurable
            standSupported standPrevious
              (fun scalar parent nonzero => standClock scalar parent nonzero deletion.site.atom)
                scalar state).1
  | normalC site kind shape geometry =>
      exact (normal_c_kept_gaussian_inventory_step R site kind shape geometry (leafTail R _)
        (standKept R _ _ next current) positiveDimension epsilon gamma (a site) (b site) positive
          gammaPositive C previous.1 G measurableG standMeasurable standSupported standPrevious
            (fun scalar parent nonzero => standClock scalar parent nonzero site) scalar state).1
  | sameSideTwo deletion shape sameSide =>
      simpa only [keptGaussianCostB, one_mul] using
        (two_kept_gaussian_inventory_step R _ (.sameSideTwo deletion shape sameSide)
          (by trivial) (leafTail R _) (standKept R _ _ next current) epsilon gamma
            gammaPositive.le C previous.1 G standSupported standPrevious scalar state).1
  | mixedTwo deletion shape upper lower upperSide lowerSide upperFixed lowerFixed =>
      simpa only [keptGaussianCostB, one_mul] using
        (two_kept_gaussian_inventory_step R _
          (.mixedTwo deletion shape upper lower upperSide lowerSide upperFixed lowerFixed)
            (by trivial) (leafTail R _) (standKept R _ _ next current) epsilon gamma
              gammaPositive.le C previous.1 G standSupported standPrevious scalar state).1
  | twoC site kind shape side sideShape =>
      simpa only [keptGaussianCostB, one_mul] using
        (two_kept_gaussian_inventory_step R _ (.twoC site kind shape side sideShape)
          (by trivial) (leafTail R _) (standKept R _ _ next current) epsilon gamma
            gammaPositive.le C previous.1 G standSupported standPrevious scalar state).1
  | isolated selected unaffected =>
      refine (isolated_kept_gaussian_inventory_step R selection unaffected (leafTail R _)
        (standKept R _ _ next current) epsilon gamma gammaPositive C previous.1 G measurableG
          standMeasurable center radius standSupported standBoxed standPrevious
            scalar state).1.trans_eq ?_
      dsimp only [keptGaussianCostB]
      simp only [div_eq_mul_inv]
      ac_rfl

end Inventory

/-! ## Selected nodes of the extended co-spine -/

section SelectedSteps

open ActualNormalThreeAngularChart Section92ActualCanonicalCThreeNativeEvent

variable {target : MoleculeData} {dimension : ℕ}

private theorem left_nonzero' {x w : ℝ≥0∞} (nonzero : x * w ≠ 0) : x ≠ 0 :=
  fun zero => nonzero (by rw [zero, zero_mul])

/-- **A selected O node of the extended co-spine**: the published selected
step applied to the stand-in head, read back. The cost is unchanged. -/
theorem selected_o_gaussian_inventory_at_costB (R : FreeRemainder target) {child : MoleculeData}
    (deletion : ODeletion R.data child)
    (shape : (generalCutOutputData R.data R.wf (Finset.univ.erase deletion.site.atom)
      false).incidence.PieceIsThree Finset.univ Finset.univ)
    (next : CoSpineBOn (R.peel (Finset.univ.erase deletion.site.atom)).data
      (R.peel (Finset.univ.erase deletion.site.atom)).wf)
    (current : CPSAtB dimension R
      ⟨.cut (Finset.univ.erase deletion.site.atom) next.1 (.leaf _ _),
        .normalSelect deletion shape next.1 next.2⟩)
    (epsilon gamma : ℝ) (gammaNonnegative : 0 ≤ gamma)
    (G : Definition73AllEdgeRealAssociatedVariables dimension target.incidence → ℝ≥0∞)
    (supported : ∀ scalar parent, current.lift (fun _ original => G original) scalar parent ≠ 0 →
      ∀ atom, parent ∈ (canonicalFamily R.wf atom).definition73RegularContactStateSet epsilon)
    (C : ℝ≥0∞) (previous : GaussianInventoryAtB current gamma G C) :
    GaussianInventoryAtB (current.afterSelectedO R deletion shape next epsilon) gamma G C := by
  let head := deletion.site.atom
  let stand := standSelectedO R deletion shape next current
  have standSupported : ∀ scalar parent, stand.lift (fun _ original => G original) scalar parent ≠ 0 →
      ∀ atom, parent ∈ (canonicalFamily R.wf atom).definition73RegularContactStateSet epsilon :=
    fun scalar parent nonzero => supported scalar parent (left_nonzero' nonzero)
  have standPrevious : ∀ scalar parent, stand.lift (fun _ original => G original) scalar parent ≤
      (C * ENNReal.ofReal (Real.exp (-gamma * ∑ edge ∈ R.data.incidence.bottomEndEdges,
        ‖(parent.1 edge).2‖ ^ 2))) / ENNReal.ofReal (nativeUnpaidSpeed
          (.normalSelect deletion shape (leafTail R (Finset.univ.erase head)).1
            (leafTail R (Finset.univ.erase head)).2) dimension parent) := by
    intro scalar parent
    change current.lift (fun _ original => G original) scalar parent *
        paidWeight R (Finset.univ.erase head) next parent ≤ _
    by_cases nonzero : current.lift (fun _ original => G original) scalar parent = 0
    · rw [nonzero, zero_mul]
      exact bot_le
    · have regular := supported scalar parent nonzero
      have split := selected_unpaid_split R head next.2
        (.normalSelect deletion shape (leafTail R (Finset.univ.erase head)).1
          (leafTail R (Finset.univ.erase head)).2)
        (by simp [MixedFixedRootComposition.Reorder.selectedAtoms, head])
        (CoSpineB.normalSelect deletion shape next.1 next.2) rfl epsilon parent regular
      have bound := mul_inv_le_div_mul_of_le_div
        (a := ENNReal.ofReal (paidSpeedB next.2 dimension
          (ActualNativeKeptFreeReadback.freeReader R.data R.wf (Finset.univ.erase head)
            dimension parent)))
        (ne_of_gt (ENNReal.ofReal_pos.mpr (zero_lt_one.trans_le
          (native_unpaid_speed_oneB _ dimension parent)))) ENNReal.ofReal_ne_top
        (previous.2 scalar parent)
      exact bound.trans_eq (congrArg (fun t => (C * ENNReal.ofReal (Real.exp (-gamma *
        ∑ edge ∈ R.data.incidence.bottomEndEdges, ‖(parent.1 edge).2‖ ^ 2))) / t) split.symm)
  refine ⟨previous.1, ?_⟩
  intro scalar free
  have published := selected_o_gaussian_inventory_step R deletion shape
    (leafTail R (Finset.univ.erase head)) stand epsilon gamma gammaNonnegative C G
      standSupported standPrevious scalar free
  apply stand_readback R (Finset.univ.erase head) next free
  refine le_trans ?_ published
  change (current.afterSelectedO R deletion shape next epsilon).lift
      (fun _ original => G original) scalar free *
        (ENNReal.ofReal (paidSpeedB next.2 dimension free))⁻¹ ≤
    current.lift (fun _ original => G original)
      (flux deletion current.choices.1 free current.theta.1 * scalar)
      (restore deletion current.choices.1 epsilon free current.theta.1) *
        paidWeight R (Finset.univ.erase head) next
          (restore deletion current.choices.1 epsilon free current.theta.1)
  by_cases nonzero : current.lift (fun _ original => G original)
      (flux deletion current.choices.1 free current.theta.1 * scalar)
      (restore deletion current.choices.1 epsilon free current.theta.1) = 0
  · change current.lift (fun _ original => G original)
        (flux deletion current.choices.1 free current.theta.1 * scalar)
        (restore deletion current.choices.1 epsilon free current.theta.1) *
          (ENNReal.ofReal (paidSpeedB next.2 dimension free))⁻¹ ≤ _
    rw [nonzero, zero_mul]
    exact bot_le
  · have regular := supported _ _ nonzero
    have read := ActualSelectedOReadback.freeReader_restore_of_original_regular deletion
      (canonicalFamily R.wf) current.choices.1 epsilon free current.theta.1 regular
    have weight : paidWeight R (Finset.univ.erase head) next
        (restore deletion current.choices.1 epsilon free current.theta.1) =
        (ENNReal.ofReal (paidSpeedB next.2 dimension free))⁻¹ := by
      unfold paidWeight
      rw [read]
    rw [weight]
    exact le_rfl

/-- **A selected C node of the extended co-spine**, likewise. -/
theorem selected_c_gaussian_inventory_at_costB (R : FreeRemainder target)
    (site : R.data.incidence.Atom) (kind : R.data.incidence.atomKind site = .C)
    (shape : (generalCutOutputData R.data R.wf (Finset.univ.erase site) false).incidence.PieceIsThree
      Finset.univ Finset.univ)
    (next : CoSpineBOn (R.peel (Finset.univ.erase site)).data
      (R.peel (Finset.univ.erase site)).wf)
    (current : CPSAtB dimension R
      ⟨.cut (Finset.univ.erase site) next.1 (.leaf _ _),
        .collisionSelect R.wf site kind shape next.1 next.2⟩)
    (epsilon gamma : ℝ) (gammaNonnegative : 0 ≤ gamma)
    (G : Definition73AllEdgeRealAssociatedVariables dimension target.incidence → ℝ≥0∞)
    (supported : ∀ scalar parent, current.lift (fun _ original => G original) scalar parent ≠ 0 →
      ∀ atom, parent ∈ (canonicalFamily R.wf atom).definition73RegularContactStateSet epsilon)
    (C : ℝ≥0∞) (previous : GaussianInventoryAtB current gamma G C) :
    GaussianInventoryAtB (current.afterSelectedC R site kind shape next epsilon) gamma G C := by
  let stand := standSelectedC R site kind shape next current
  have standSupported : ∀ scalar parent, stand.lift (fun _ original => G original) scalar parent ≠ 0 →
      ∀ atom, parent ∈ (canonicalFamily R.wf atom).definition73RegularContactStateSet epsilon :=
    fun scalar parent nonzero => supported scalar parent (left_nonzero' nonzero)
  have standPrevious : ∀ scalar parent, stand.lift (fun _ original => G original) scalar parent ≤
      (C * ENNReal.ofReal (Real.exp (-gamma * ∑ edge ∈ R.data.incidence.bottomEndEdges,
        ‖(parent.1 edge).2‖ ^ 2))) / ENNReal.ofReal (nativeUnpaidSpeed
          (.collisionSelect R.wf site kind shape (leafTail R (Finset.univ.erase site)).1
            (leafTail R (Finset.univ.erase site)).2) dimension parent) := by
    intro scalar parent
    change current.lift (fun _ original => G original) scalar parent *
        paidWeight R (Finset.univ.erase site) next parent ≤ _
    by_cases nonzero : current.lift (fun _ original => G original) scalar parent = 0
    · rw [nonzero, zero_mul]
      exact bot_le
    · have regular := supported scalar parent nonzero
      have split := selected_unpaid_split R site next.2
        (.collisionSelect R.wf site kind shape (leafTail R (Finset.univ.erase site)).1
          (leafTail R (Finset.univ.erase site)).2)
        (by simp [MixedFixedRootComposition.Reorder.selectedAtoms])
        (CoSpineB.collisionSelect R.wf site kind shape next.1 next.2) rfl epsilon parent regular
      have bound := mul_inv_le_div_mul_of_le_div
        (a := ENNReal.ofReal (paidSpeedB next.2 dimension
          (ActualNativeKeptFreeReadback.freeReader R.data R.wf (Finset.univ.erase site)
            dimension parent)))
        (ne_of_gt (ENNReal.ofReal_pos.mpr (zero_lt_one.trans_le
          (native_unpaid_speed_oneB _ dimension parent)))) ENNReal.ofReal_ne_top
        (previous.2 scalar parent)
      exact bound.trans_eq (congrArg (fun t => (C * ENNReal.ofReal (Real.exp (-gamma *
        ∑ edge ∈ R.data.incidence.bottomEndEdges, ‖(parent.1 edge).2‖ ^ 2))) / t) split.symm)
  refine ⟨previous.1, ?_⟩
  intro scalar free
  have published := selected_c_gaussian_inventory_step R site kind shape
    (leafTail R (Finset.univ.erase site)) stand epsilon gamma gammaNonnegative C G
      standSupported standPrevious scalar free
  apply stand_readback R (Finset.univ.erase site) next free
  refine le_trans ?_ published
  change (current.afterSelectedC R site kind shape next epsilon).lift
      (fun _ original => G original) scalar free *
        (ENNReal.ofReal (paidSpeedB next.2 dimension free))⁻¹ ≤
    current.lift (fun _ original => G original)
      (ActualNormalCStepAngular.flux R.data R.wf site R.full kind shape current.choices.1
        free current.theta.1 * scalar)
      (ActualNormalCStepAngular.restore R.data R.wf site R.full kind shape current.choices.1
        epsilon free current.theta.1) *
        paidWeight R (Finset.univ.erase site) next
          (ActualNormalCStepAngular.restore R.data R.wf site R.full kind shape current.choices.1
            epsilon free current.theta.1)
  by_cases nonzero : current.lift (fun _ original => G original)
      (ActualNormalCStepAngular.flux R.data R.wf site R.full kind shape current.choices.1
        free current.theta.1 * scalar)
      (ActualNormalCStepAngular.restore R.data R.wf site R.full kind shape current.choices.1
        epsilon free current.theta.1) = 0
  · change current.lift (fun _ original => G original)
        (ActualNormalCStepAngular.flux R.data R.wf site R.full kind shape current.choices.1
          free current.theta.1 * scalar)
        (ActualNormalCStepAngular.restore R.data R.wf site R.full kind shape current.choices.1
          epsilon free current.theta.1) *
          (ENNReal.ofReal (paidSpeedB next.2 dimension free))⁻¹ ≤ _
    rw [nonzero, zero_mul]
    exact bot_le
  · have regular := supported _ _ nonzero
    have read := Section92ActualCanonicalPrefixJoint.selected_c_restore_reader R.data R.wf site
      R.full kind shape current.choices.1 epsilon free current.theta.1 regular
    have weight : paidWeight R (Finset.univ.erase site) next
        (ActualNormalCStepAngular.restore R.data R.wf site R.full kind shape current.choices.1
          epsilon free current.theta.1) =
        (ENNReal.ofReal (paidSpeedB next.2 dimension free))⁻¹ := by
      unfold paidWeight
      rw [read]
    rw [weight]
    exact le_rfl

end SelectedSteps

/-! ## The `{33B}` node at a fixed cost, and the node dispatch -/

section Dispatch

open ActualNormalThreeAngularChart Section92ActualCanonicalCThreeNativeEvent
open Section92ActualOriginalPrefixTransitionReadbackB

variable {target : MoleculeData} {dimension : ℕ}

/-- A `{33B}` leaf has at most two fixed ends: its fixed top and its fixed
bottom. -/
theorem twoSidedLeaf_fixedEnd_card_le {L : MoleculeData} {lwf : L.WellFormed}
    (leaf : TwoSidedLeaf L lwf) : L.incidence.fixedEndEdges.card ≤ 2 := by
  have sub : L.incidence.fixedEndEdges ⊆ {leaf.topEdge, leaf.bottomEdge.1} := by
    intro edge member
    rcases leaf.fixed_cases edge member with same | same <;> simp [same]
  exact (Finset.card_le_card sub).trans (Finset.card_le_two)

/-- **The `{33B}` node as one inventory step at the fixed cost**
`M · exp(2γ · cap²)`. -/
theorem thirtyThreeB_gaussian_inventory_at_costB (R : FreeRemainder target)
    (selection : Finset R.data.incidence.Atom)
    (leaf : TwoSidedLeaf (generalCutOutputData R.data R.wf selection false)
      (generalCutOutputData_wellFormed R.data R.wf selection false))
    (next : CoSpineBOn (R.peel selection).data (R.peel selection).wf)
    (current : CPSAtB dimension R
      ⟨.cut selection next.1 (.leaf _ _), .thirtyThreeB selection leaf next.1 next.2⟩)
    (epsilon gamma cap : ℝ) (gammaNonnegative : 0 ≤ gamma)
    (G : Definition73AllEdgeRealAssociatedVariables dimension target.incidence → ℝ≥0∞)
    (supported : ∀ scalar parent, current.lift (fun _ original => G original) scalar parent ≠ 0 →
      ∀ atom, parent ∈ (canonicalFamily R.wf atom).definition73RegularContactStateSet epsilon)
    (capped : ∀ scalar parent, current.lift (fun _ original => G original) scalar parent ≠ 0 →
      ∀ edge, ‖(parent.1 edge).2‖ ≤ cap)
    (S : Set (Definition73AllEdgeRealAssociatedVariables dimension R.data.incidence))
    (measurableS : MeasurableSet S)
    (inS : ∀ scalar parent, current.lift (fun _ original => G original) scalar parent ≠ 0 →
      parent ∈ S)
    (M : ℝ≥0∞) (finiteM : M ≠ ⊤)
    (mass : ∀ free, ENNReal.ofReal (definition73AssociatedEpsilonFactor dimension
        (generalCutOutputData R.data R.wf selection false).incidence epsilon) *
      leaf.stepKernel R.full dimension epsilon free S ≤ M)
    (C : ℝ≥0∞) (previous : GaussianInventoryAtB current gamma G C) :
    GaussianInventoryAtB (current.afterThirtyThreeB R selection leaf next epsilon) gamma G
      (M * ENNReal.ofReal (Real.exp (gamma * (2 * cap ^ 2))) * C) := by
  refine ⟨ENNReal.mul_ne_top (ENNReal.mul_ne_top finiteM ENNReal.ofReal_ne_top) previous.1, ?_⟩
  intro scalar free
  refine (thirtyThreeB_inventory_stepB R selection leaf next current epsilon gamma cap
    gammaNonnegative C G supported capped S measurableS inS M mass previous.2 scalar free).trans ?_
  apply ENNReal.div_le_div_right
  have card := twoSidedLeaf_fixedEnd_card_le leaf
  have exponent : gamma *
      (((generalCutOutputData R.data R.wf selection false).incidence.fixedEndEdges.card : ℝ) *
        cap ^ 2) ≤ gamma * (2 * cap ^ 2) := by
    apply mul_le_mul_of_nonneg_left _ gammaNonnegative
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast card) (sq_nonneg cap)
  calc
    _ ≤ M * ENNReal.ofReal (Real.exp (gamma * (2 * cap ^ 2))) *
        (C * ENNReal.ofReal (Real.exp (-gamma *
          ∑ edge ∈ (R.peel selection).data.incidence.bottomEndEdges, ‖(free.1 edge).2‖ ^ 2))) :=
      mul_le_mul_left (mul_le_mul_right
        (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr exponent)) M) _
    _ = _ := by ac_rfl

/-- The continuation readback of an actual node (copy of the private
`node_spine_readback` in `Section92ActualCanonicalCThreeNativeEvent`, on the
extended co-spine). -/
private theorem node_spine_readbackB (R : FreeRemainder target)
    (node' node : PeelNodeB R.data R.wf) (sameNode : node' = node)
    (next' : CoSpineBOn (R.peel node'.selection).data (R.peel node'.selection).wf)
    (next : CoSpineBOn (R.peel node.selection).data (R.peel node.selection).wf)
    (sameNext : HEq next' next) :
    HEq (⟨.cut node'.selection next'.1 (.leaf _ _), node'.node next'.1 next'.2⟩ :
      CoSpineBOn R.data R.wf)
      (⟨.cut node.selection next.1 (.leaf _ _), node.node next.1 next.2⟩ :
        CoSpineBOn R.data R.wf) := by
  cases sameNode
  have nextEq : next' = next := eq_of_heq sameNext
  cases nextEq
  exact HEq.rfl

-- copy of the private same_head_lift in Section92ActualCanonicalCThreeNativeEvent (extended)
private theorem same_head_liftB {R : FreeRemainder target}
    {spine' spine : CoSpineBOn R.data R.wf}
    (head' : CPSAtB dimension R spine') (head : CPSAtB dimension R spine)
    (sameSpine : HEq spine' spine) (sameHead : HEq head' head) :
    head'.lift = head.lift := by
  have spineEq : spine' = spine := eq_of_heq sameSpine
  cases spineEq
  have headEq : head' = head := eq_of_heq sameHead
  cases headEq
  rfl

/-- The per-node cost of the extended fold: the published kept cost, the
`{33B}` cost `M · exp(2γ · cap²)`, and one for a selected node. -/
def nodeGaussianCostB (R : FreeRemainder target) (node : PeelNodeB R.data R.wf)
    (epsilon gamma : ℝ) (a b : R.data.incidence.Atom → ℝ)
    (center : R.data.incidence.Edge → Position dimension)
    (radius : R.data.incidence.Edge → ℝ) (M cap : ℝ) : ℝ≥0∞ :=
  if kept : ∃ (selection : Finset R.data.incidence.Atom)
      (step : KeptStep R.data R.wf selection), node = PeelNodeB.ofKept selection step then
    keptGaussianCostB R (Classical.choose kept) (Classical.choose (Classical.choose_spec kept))
      epsilon gamma a b center radius
  else if ∃ (selection : Finset R.data.incidence.Atom)
      (leaf : TwoSidedLeaf (generalCutOutputData R.data R.wf selection false)
        (generalCutOutputData_wellFormed R.data R.wf selection false)),
      node = ⟨selection, fun free next => .thirtyThreeB selection leaf free next⟩ then
    ENNReal.ofReal M * ENNReal.ofReal (Real.exp (gamma * (2 * cap ^ 2)))
  else 1

theorem nodeGaussianCostB_ne_top (R : FreeRemainder target) (node : PeelNodeB R.data R.wf)
    (epsilon gamma : ℝ) (gammaPositive : 0 < gamma) (a b : R.data.incidence.Atom → ℝ)
    (center : R.data.incidence.Edge → Position dimension)
    (radius : R.data.incidence.Edge → ℝ) (M cap : ℝ) :
    nodeGaussianCostB R node epsilon gamma a b center radius M cap ≠ ⊤ := by
  unfold nodeGaussianCostB
  split_ifs with kept thirtyThreeB
  · exact keptGaussianCostB_ne_top R _ _ epsilon gamma gammaPositive a b center radius
  · exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  · exact ENNReal.one_ne_top

/-- **One actual node of the extended fold**, read from the original chosen
operation: kept and selected nodes through the published steps on the
stand-in head, a `{33B}` node through its own step with the node's
Proposition 9.3(2) mass `M` on the support set `S`. -/
theorem actual_node_gaussian_inventory_at_costB
    (R : FreeRemainder target) (node : PeelNodeB R.data R.wf)
    (next : CoSpineBOn (R.peel node.selection).data (R.peel node.selection).wf)
    (current : CPSAtB dimension R
      ⟨.cut node.selection next.1 (.leaf _ _), node.node next.1 next.2⟩)
    {afterR : FreeRemainder target} {afterSpine : CoSpineBOn afterR.data afterR.wf}
    (after : CPSAtB dimension afterR afterSpine)
    (sameR : afterR = R.peel node.selection) (sameNext : HEq next afterSpine)
    (positiveDimension : 0 < dimension) (epsilon gamma : ℝ)
    (positive : 0 < epsilon) (gammaPositive : 0 < gamma)
    (G : Definition73AllEdgeRealAssociatedVariables dimension target.incidence → ℝ≥0∞)
    (measurableG : Measurable G) (measurableCurrent : current.JointMeasurable)
    (supported : ∀ scalar parent, current.lift (fun _ original => G original) scalar parent ≠ 0 →
      ∀ atom, parent ∈ (canonicalFamily R.wf atom).definition73RegularContactStateSet epsilon)
    (a b : R.data.incidence.Atom → ℝ)
    (clock : ∀ scalar parent, current.lift (fun _ original => G original) scalar parent ≠ 0 →
      ∀ atom, parent.2 atom ∈ Set.Ioo (a atom) (b atom))
    (center : R.data.incidence.Edge → Position dimension)
    (radius : R.data.incidence.Edge → ℝ)
    (boxed : ∀ scalar parent, current.lift (fun _ original => G original) scalar parent ≠ 0 →
      parent ∈ ActualFreeSpatialBoxDescent.edgePositionBox R.data.incidence center radius)
    (cap : ℝ)
    (capped : ∀ scalar parent, current.lift (fun _ original => G original) scalar parent ≠ 0 →
      ∀ edge, ‖(parent.1 edge).2‖ ≤ cap)
    (M : ℝ) (thirtyThreeBMass : ∀ (selection : Finset R.data.incidence.Atom)
      (leaf : TwoSidedLeaf (generalCutOutputData R.data R.wf selection false)
        (generalCutOutputData_wellFormed R.data R.wf selection false)),
      node = ⟨selection, fun free next => .thirtyThreeB selection leaf free next⟩ →
      ∃ S : Set (Definition73AllEdgeRealAssociatedVariables dimension R.data.incidence),
        MeasurableSet S ∧
        (∀ scalar parent, current.lift (fun _ original => G original) scalar parent ≠ 0 →
          parent ∈ S) ∧
        ∀ free, ENNReal.ofReal (definition73AssociatedEpsilonFactor dimension
            (generalCutOutputData R.data R.wf selection false).incidence epsilon) *
          leaf.stepKernel R.full dimension epsilon free S ≤ ENNReal.ofReal M)
    (C : ℝ≥0∞) (previous : GaussianInventoryAtB current gamma G C)
    (readback : AfterActualNodeReadbackB R node next epsilon current after) :
    GaussianInventoryAtB after gamma G
      (nodeGaussianCostB R node epsilon gamma a b center radius M cap * C) := by
  classical
  unfold AfterActualNodeReadbackB at readback
  rcases readback with kept | thirtyThreeB | selectedO | selectedC
  · rcases kept with ⟨certificate, nodeEq, next', head', nextRead, headRead, afterRead⟩
    let selection := Classical.choose certificate
    let step : KeptStep R.data R.wf selection :=
      Classical.choose (Classical.choose_spec certificate)
    change node = PeelNodeB.ofKept selection step at nodeEq
    have spineRead := node_spine_readbackB R _ node nodeEq.symm next' next nextRead
    have liftEq := same_head_liftB head' current spineRead headRead
    have headMeasurable : head'.JointMeasurable := by
      intro F measurableF
      change Measurable (fun state : ℝ≥0∞ ×
          Definition73AllEdgeRealAssociatedVariables dimension R.data.incidence =>
        head'.lift F state.1 state.2)
      rw [liftEq]
      exact measurableCurrent F measurableF
    have headInventory : GaussianInventoryAtB head' gamma G C :=
      gaussian_inventory_at_transportB rfl spineRead.symm headRead.symm gamma G C previous
    have remainderEq : R.peel _ = afterR :=
      (congrArg (fun n : PeelNodeB R.data R.wf => R.peel n.selection) nodeEq).symm.trans
        sameR.symm
    have bound := kept_gaussian_inventory_at_costB R selection step next' head'
      positiveDimension epsilon gamma positive gammaPositive G measurableG headMeasurable
        (by simpa only [liftEq] using supported) a b (by simpa only [liftEq] using clock)
          center radius (by simpa only [liftEq] using boxed) C headInventory
    have transported := gaussian_inventory_at_transportB remainderEq (nextRead.trans sameNext)
      afterRead.symm gamma G _ bound
    simpa only [nodeGaussianCostB, dite_eq_left certificate, selection, step] using transported
  · rcases thirtyThreeB with
      ⟨notKept, certificate, nodeEq, next', head', nextRead, headRead, afterRead⟩
    let selection := Classical.choose certificate
    let leaf : TwoSidedLeaf (generalCutOutputData R.data R.wf selection false)
        (generalCutOutputData_wellFormed R.data R.wf selection false) :=
      Classical.choose (Classical.choose_spec certificate)
    change node = ⟨selection, fun free next => .thirtyThreeB selection leaf free next⟩ at nodeEq
    have spineRead := node_spine_readbackB R _ node nodeEq.symm next' next nextRead
    have liftEq := same_head_liftB head' current spineRead headRead
    have headInventory : GaussianInventoryAtB head' gamma G C :=
      gaussian_inventory_at_transportB rfl spineRead.symm headRead.symm gamma G C previous
    have remainderEq : R.peel _ = afterR :=
      (congrArg (fun n : PeelNodeB R.data R.wf => R.peel n.selection) nodeEq).symm.trans
        sameR.symm
    obtain ⟨S, measurableS, inS, mass⟩ := thirtyThreeBMass selection leaf nodeEq
    have bound := thirtyThreeB_gaussian_inventory_at_costB R selection leaf next' head'
      epsilon gamma cap gammaPositive.le G (by simpa only [liftEq] using supported)
        (by simpa only [liftEq] using capped) S measurableS (by simpa only [liftEq] using inS)
          (ENNReal.ofReal M) ENNReal.ofReal_ne_top mass C headInventory
    have transported := gaussian_inventory_at_transportB remainderEq (nextRead.trans sameNext)
      afterRead.symm gamma G _ bound
    simpa only [nodeGaussianCostB, dite_eq_right notKept, ite_eq_left certificate] using transported
  · rcases selectedO with
      ⟨notKept, notThirtyThreeB, certificate, nodeEq, next', head', nextRead, headRead,
        afterRead⟩
    let child := Classical.choose certificate
    let deletion : ODeletion R.data child := Classical.choose (Classical.choose_spec certificate)
    let shape : (generalCutOutputData R.data R.wf (Finset.univ.erase deletion.site.atom)
        false).incidence.PieceIsThree Finset.univ Finset.univ :=
      Classical.choose (Classical.choose_spec (Classical.choose_spec certificate))
    change node = ⟨Finset.univ.erase deletion.site.atom,
      fun free tail => .normalSelect deletion shape free tail⟩ at nodeEq
    have spineRead := node_spine_readbackB R _ node nodeEq.symm next' next nextRead
    have liftEq := same_head_liftB head' current spineRead headRead
    have headInventory : GaussianInventoryAtB head' gamma G C :=
      gaussian_inventory_at_transportB rfl spineRead.symm headRead.symm gamma G C previous
    have remainderEq : R.peel _ = afterR :=
      (congrArg (fun n : PeelNodeB R.data R.wf => R.peel n.selection) nodeEq).symm.trans
        sameR.symm
    have bound := selected_o_gaussian_inventory_at_costB R deletion shape next' head' epsilon
      gamma gammaPositive.le G (by simpa only [liftEq] using supported) C headInventory
    have transported := gaussian_inventory_at_transportB remainderEq (nextRead.trans sameNext)
      afterRead.symm gamma G C bound
    simpa only [nodeGaussianCostB, dite_eq_right notKept, ite_eq_right notThirtyThreeB, one_mul]
      using transported
  · rcases selectedC with
      ⟨notKept, notThirtyThreeB, notSelectedO, certificate, nodeEq, next', head', nextRead,
        headRead, afterRead⟩
    let site := Classical.choose certificate
    let kind : R.data.incidence.atomKind site = .C :=
      Classical.choose (Classical.choose_spec certificate)
    let shape : (generalCutOutputData R.data R.wf (Finset.univ.erase site)
        false).incidence.PieceIsThree Finset.univ Finset.univ :=
      Classical.choose (Classical.choose_spec (Classical.choose_spec certificate))
    change node = ⟨Finset.univ.erase site,
      fun free tail => .collisionSelect R.wf site kind shape free tail⟩ at nodeEq
    have spineRead := node_spine_readbackB R _ node nodeEq.symm next' next nextRead
    have liftEq := same_head_liftB head' current spineRead headRead
    have headInventory : GaussianInventoryAtB head' gamma G C :=
      gaussian_inventory_at_transportB rfl spineRead.symm headRead.symm gamma G C previous
    have remainderEq : R.peel _ = afterR :=
      (congrArg (fun n : PeelNodeB R.data R.wf => R.peel n.selection) nodeEq).symm.trans
        sameR.symm
    have bound := selected_c_gaussian_inventory_at_costB R site kind shape next' head' epsilon
      gamma gammaPositive.le G (by simpa only [liftEq] using supported) C headInventory
    have transported := gaussian_inventory_at_transportB remainderEq (nextRead.trans sameNext)
      afterRead.symm gamma G C bound
    simpa only [nodeGaussianCostB, dite_eq_right notKept, ite_eq_right notThirtyThreeB, one_mul]
      using transported

end Dispatch

end

end Boltzmann.Estimates.Section92ActualCanonicalNodeStepsB
