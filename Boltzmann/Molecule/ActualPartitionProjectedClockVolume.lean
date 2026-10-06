module

public import Boltzmann.Molecule.ActualProjectedClockDomain
public import Boltzmann.Molecule.ActualRootClockFubini

/-!
# Original projected clocks over a finite atom partition

Locked arXiv:2408.07818v3, printed92--93, equation(9.97).
Every block keeps the original atom labels, layer windows and Parent
constraints between its atoms. Its projection is the literal IMAGE under
restriction, witnessed by a full real clock, not an omitted-clock fiber
or an integral over the omitted coordinates.

A witness for the original projected domain witnesses every block image.
The pulled-back indicators therefore satisfy a pointwise product bound.
The already proved finite-coordinate Tonelli identity gives the product
of their native Lebesgue volumes, including empty retained blocks and
infinite masses. No independence of the original constraints is assumed:
cross-block constraints are discarded only in the proved upper bound.

The partition remains an explicit structural input to this implication;
the actual alternating forest partition is constructed separately. This
does not assume a block-volume estimate or close general Proposition9.8.
Original empty edges and fixed/free statuses are untouched by atom clocks.

-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualPartitionProjectedClockVolume

open Classical MeasureTheory Set
open scoped ENNReal BigOperators

noncomputable section

/-- The exact original clock constraints internal to a displayed atom block. -/
def blockClockDomain
    {M : RawIncidence} (layers : LayerData M) (tau : PositiveLayerWidth)
    (block : Finset M.Atom) : Set (Definition73RealAtomTimes M) :=
  {times |
    (∀ atom ∈ block,
      (((layers.atomLayer atom).1 : ℝ) - 1) * (tau.1 : ℝ) < times atom ∧
        times atom < ((layers.atomLayer atom).1 : ℝ) * (tau.1 : ℝ)) ∧
      ∀ parent ∈ block, ∀ child ∈ block,
        M.Parent parent child → times child < times parent}

/-- Literal projected block constraints retain the original omitted labels. -/
def projectedBlockClockDomain
    {M : RawIncidence} (layers : LayerData M) (tau : PositiveLayerWidth)
    (block omitted : Finset M.Atom) : Set (↥(block \ omitted) → ℝ) :=
  (block \ omitted).restrict (π := fun _ : M.Atom => ℝ) ''
    blockClockDomain layers tau block

theorem isOpen_blockClockDomain
    {M : RawIncidence} (layers : LayerData M) (tau : PositiveLayerWidth)
    (block : Finset M.Atom) : IsOpen (blockClockDomain layers tau block) := by
  unfold blockClockDomain
  simp only [Set.ofPred_and, Set.ofPred_forall]
  refine (isOpen_iInter_of_finite fun atom =>
    isOpen_iInter_of_finite fun _ => ?_).inter ?_
  · exact (isOpen_lt continuous_const (continuous_apply atom)).inter
      (isOpen_lt (continuous_apply atom) continuous_const)
  · exact isOpen_iInter_of_finite fun parent =>
      isOpen_iInter_of_finite fun _ =>
      isOpen_iInter_of_finite fun child =>
      isOpen_iInter_of_finite fun _ =>
      isOpen_iInter_of_finite fun _ =>
      isOpen_lt (continuous_apply child) (continuous_apply parent)

theorem isOpen_projectedBlockClockDomain
    {M : RawIncidence} (layers : LayerData M) (tau : PositiveLayerWidth)
    (block omitted : Finset M.Atom) :
    IsOpen (projectedBlockClockDomain layers tau block omitted) := by
  have openRestriction : IsOpenMap
      ((block \ omitted).restrict (π := fun _ : M.Atom => ℝ)) :=
    isOpenMap_fst.comp
      (Homeomorph.piEquivPiSubtypeProd
        (fun atom : M.Atom => atom ∈ block \ omitted)
        (fun _ : M.Atom => ℝ)).isOpenMap
  exact openRestriction _ (isOpen_blockClockDomain layers tau block)

private theorem marginal_indicator_volume
    {I : Type*} [DecidableEq I] (coordinates : Finset I)
    (domain : Set (↥coordinates → ℝ)) (measurable : MeasurableSet domain)
    (base : I → ℝ) :
    lmarginal (fun _ : I => (volume : Measure ℝ)) coordinates
        (fun times => domain.indicator (fun _ => (1 : ℝ≥0∞))
          (coordinates.restrict times)) base = volume domain := by
  change (∫⁻ times : ↥coordinates → ℝ,
    domain.indicator (fun _ => (1 : ℝ≥0∞))
      (coordinates.restrict (Function.updateFinset base coordinates times))) = _
  simp only [Function.restrict_updateFinset]
  exact lintegral_indicator_one measurable

/-- Equation(9.97)'s actual projection-to-block-volume inequality.
The only decomposition premises describe literal atom sets. All domains,
projection witnesses and Lebesgue factorization are supplied by the proof. -/
theorem volume_projectedDomain_le_block_product
    {M : RawIncidence} (layers : LayerData M) (tau : PositiveLayerWidth)
    {J : Type*} [DecidableEq J] (indices : Finset J)
    (block : J → Finset M.Atom)
    (partition : indices.biUnion block = Finset.univ)
    (disjoint : Set.PairwiseDisjoint (↑indices) block)
    (omitted : Finset M.Atom) :
    volume (ActualProjectedClockDomain.projectedDomain layers tau omitted) ≤
      ∏ index ∈ indices,
        volume (projectedBlockClockDomain layers tau (block index) omitted) := by
  let retained := (Finset.univ : Finset M.Atom) \ omitted
  let kept (index : J) := block index \ omitted
  let original := ActualProjectedClockDomain.projectedDomain layers tau omitted
  let test (times : Definition73RealAtomTimes M) : ℝ≥0∞ :=
    original.indicator (fun _ => 1) (retained.restrict times)
  let localTest (index : J) (times : Definition73RealAtomTimes M) : ℝ≥0∞ :=
    (projectedBlockClockDomain layers tau (block index) omitted).indicator
      (fun _ => 1) ((kept index).restrict times)
  have measurableLocal (index : J) : Measurable (localTest index) :=
    (measurable_const.indicator
      (isOpen_projectedBlockClockDomain layers tau (block index) omitted).measurableSet).comp
        (Finset.measurable_restrict (kept index))
  have depends (index : J) : DependsOn (localTest index) (kept index) := by
    intro first second same
    have equal : (kept index).restrict first = (kept index).restrict second := by
      funext atom
      exact same atom.1 atom.2
    exact congrArg ((projectedBlockClockDomain layers tau (block index) omitted).indicator
      (fun _ => (1 : ℝ≥0∞))) equal
  have retainedPartition : retained = indices.biUnion kept := by
    change Finset.univ \ omitted = indices.biUnion (fun index => block index \ omitted)
    rw [← partition]
    ext atom
    simp only [Finset.mem_sdiff, Finset.mem_biUnion]
    constructor
    · rintro ⟨⟨index, member, inside⟩, notOmitted⟩
      exact ⟨index, member, inside, notOmitted⟩
    · rintro ⟨index, member, inside, notOmitted⟩
      exact ⟨⟨index, member, inside⟩, notOmitted⟩
  have keptDisjoint : Set.PairwiseDisjoint (↑indices) kept :=
    disjoint.mono (fun _ => Finset.sdiff_subset)
  have factor (times : Definition73RealAtomTimes M) :
      test times ≤ ∏ index ∈ indices, localTest index times := by
    by_cases member : retained.restrict times ∈ original
    · change original.indicator (fun _ => (1 : ℝ≥0∞)) (retained.restrict times) ≤ _
      rw [Set.indicator_of_mem member]
      obtain ⟨witness, fullMember, equal⟩ := member
      have localOne (index : J) (_ : index ∈ indices) : localTest index times = 1 := by
        have projected : (kept index).restrict times ∈
            projectedBlockClockDomain layers tau (block index) omitted := by
          refine ⟨witness, ⟨?_, ?_⟩, ?_⟩
          · intro atom _
            exact fullMember.1 atom
          · intro parent _ child _ related
            exact fullMember.2 parent child related
          · funext atom
            exact congrFun equal ⟨atom.1,
              Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (Finset.mem_sdiff.mp atom.2).2⟩⟩
        exact Set.indicator_of_mem projected _
      exact le_of_eq (Finset.prod_eq_one localOne).symm
    · change original.indicator (fun _ => (1 : ℝ≥0∞)) (retained.restrict times) ≤ _
      rw [Set.indicator_of_notMem member]
      exact bot_le
  calc
    _ = lmarginal (fun _ : M.Atom => (volume : Measure ℝ)) retained test (fun _ => 0) :=
      (marginal_indicator_volume retained original
        (ActualProjectedClockDomain.measurableSet_projectedDomain layers tau omitted)
        (fun _ => 0)).symm
    _ ≤ lmarginal (fun _ : M.Atom => (volume : Measure ℝ)) retained
        (fun times => ∏ index ∈ indices, localTest index times) (fun _ => 0) :=
      lmarginal_mono factor (fun _ => 0)
    _ = ∏ index ∈ indices,
        lmarginal (fun _ : M.Atom => (volume : Measure ℝ)) (kept index)
          (localTest index) (fun _ => 0) := by
      rw [retainedPartition]
      exact ActualRootClockFubini.lmarginal_product_disjoint_blocks
        indices kept localTest measurableLocal depends keptDisjoint (fun _ => 0)
    _ = _ := by
      apply Finset.prod_congr rfl
      intro index _
      exact marginal_indicator_volume (kept index)
        (projectedBlockClockDomain layers tau (block index) omitted)
        (isOpen_projectedBlockClockDomain layers tau (block index) omitted).measurableSet
        (fun _ => 0)

end

end Boltzmann.Molecule.ActualPartitionProjectedClockVolume
