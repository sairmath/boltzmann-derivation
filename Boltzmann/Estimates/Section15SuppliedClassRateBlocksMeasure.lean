module

public import Boltzmann.Estimates.Section15SuppliedClassRateBlocksCarrier
public import Boltzmann.Estimates.ActualFullLeafComponentMeasure

/-!
# Native canonical full-leaf measure on a block partition of the components

Block generalization of `ActualFullLeafComponentMeasure` (locked
arXiv:2408.07818v3, Definition 8.16 and (8.7), printed page 74). The actual
complete components are grouped by an arbitrary finite block partition
(`c ∈ blocks i ↔ owner c = i`); block `i` is the canonical restriction
`componentRestrictionData data wf (blocks i)`.

The independently defined canonical regular sources are compared on
measurable rectangles. Zero-or-Dirac bottom fibers and exact block gluing
prove the fiber identity; ordinary bottom volume factors by its literal
coordinate partition. Empty blocks and atom-free components remain. The
original epsilon factor is distributed once over the blocks.

No factorization, source matching, nonzero mass or finite continuation is
assumed. This is a joint measure identity only.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.Section15SuppliedClassRateBlocks

open Classical MeasureTheory Boltzmann.Molecule
open ActualNativeFreeSpine ComponentRestrictionConstruction
open scoped ENNReal BigOperators

noncomputable section

attribute [local instance 2000] Fintype.ofFinite

/-- Every original atom keeps its literal signed time in its block. -/
def blockTimeMeasurableEquiv (data : MoleculeData) (wf : data.WellFormed)
    {ι : Type*} (blocks : ι → Finset data.incidence.MoleculeComponent)
    (owner : data.incidence.MoleculeComponent → ι)
    (mem_blocks : ∀ c i, c ∈ blocks i ↔ owner c = i) :
    Definition73RealAtomTimes data.incidence ≃ᵐ
      (∀ i : ι, Definition73RealAtomTimes (componentRestrictionData data wf (blocks i)).incidence) :=
  (MeasurableEquiv.piCongrLeft (fun _ : data.incidence.Atom => ℝ)
    (blockAtomSigmaEquiv data wf blocks owner mem_blocks)).symm.trans
      (MeasurableEquiv.piCurry (fun i (_ : (componentRestrictionData data wf (blocks i)).incidence.Atom) => ℝ))

/-- The literal block chart of the all-edge/real-time state. -/
def blockStateChart (data : MoleculeData) (wf : data.WellFormed)
    {ι : Type*} (blocks : ι → Finset data.incidence.MoleculeComponent)
    (owner : data.incidence.MoleculeComponent → ι)
    (mem_blocks : ∀ c i, c ∈ blocks i ↔ owner c = i) (d : ℕ) :
    Definition73AllEdgeRealAssociatedVariables d data.incidence ≃ᵐ
      (∀ i : ι, Definition73AllEdgeRealAssociatedVariables d (componentRestrictionData data wf (blocks i)).incidence) :=
  (MeasurableEquiv.prodCongr
    ((MeasurableEquiv.piCongrLeft (fun _ : data.incidence.Edge => PhasePoint d)
      (blockEdgeSigmaEquiv data wf blocks owner mem_blocks)).symm.trans
        (MeasurableEquiv.piCurry
          (fun i (_ : (componentRestrictionData data wf (blocks i)).incidence.Edge) => PhasePoint d)))
    (blockTimeMeasurableEquiv data wf blocks owner mem_blocks)).trans
      (ActualComponentProductCoordinates.dependentPiProdMeasurableEquiv
        (fun i : ι => Definition73AllEdgePhaseConfiguration d (componentRestrictionData data wf (blocks i)).incidence)
        (fun i : ι => Definition73RealAtomTimes (componentRestrictionData data wf (blocks i)).incidence))

/-- The block chart is the literal canonical block pullback. -/
theorem blockStateChart_apply (data : MoleculeData) (wf : data.WellFormed)
    {ι : Type*} (blocks : ι → Finset data.incidence.MoleculeComponent)
    (owner : data.incidence.MoleculeComponent → ι)
    (mem_blocks : ∀ c i, c ∈ blocks i ↔ owner c = i) (d : ℕ)
    (state : Definition73AllEdgeRealAssociatedVariables d data.incidence) (i : ι) :
    blockStateChart data wf blocks owner mem_blocks d state i =
      (canonicalComponentRestrictionRealization wf (blocks i)).pullbackAllEdgeRealAssociatedState state := rfl

/-- The block pullback reader is measurable (it is the block chart). -/
theorem measurable_blockRead (data : MoleculeData) (wf : data.WellFormed)
    {ι : Type*} (blocks : ι → Finset data.incidence.MoleculeComponent)
    (owner : data.incidence.MoleculeComponent → ι)
    (mem_blocks : ∀ c i, c ∈ blocks i ↔ owner c = i) (d : ℕ) :
    Measurable (fun (state : Definition73AllEdgeRealAssociatedVariables d data.incidence)
        (i : ι) => (canonicalComponentRestrictionRealization wf (blocks i)).pullbackAllEdgeRealAssociatedState state) :=
  (blockStateChart data wf blocks owner mem_blocks d).measurable

private def bottomSigmaEquiv (data : MoleculeData) (wf : data.WellFormed)
    {ι : Type*} (blocks : ι → Finset data.incidence.MoleculeComponent)
    (owner : data.incidence.MoleculeComponent → ι)
    (mem_blocks : ∀ c i, c ∈ blocks i ↔ owner c = i) :
    (Σ i : ι, (componentRestrictionData data wf (blocks i)).incidence.BottomEnd) ≃ data.incidence.BottomEnd :=
  (Equiv.sigmaCongrRight fun i =>
    (canonicalComponentRestrictionRealization wf (blocks i)).bottomEndEquiv.symm.trans
      (Equiv.subtypeEquivRight fun bottom => by
        change data.incidence.moleculeComponentOfEdge bottom.1 ∈ blocks i ↔
          owner (data.incidence.moleculeComponentOfEdge bottom.1) = i
        exact mem_blocks _ _)).trans
    (Equiv.sigmaFiberEquiv
      (fun bottom : data.incidence.BottomEnd =>
        owner (data.incidence.moleculeComponentOfEdge bottom.1)))

private theorem bottomSigmaEquiv_edge (data : MoleculeData) (wf : data.WellFormed)
    {ι : Type*} (blocks : ι → Finset data.incidence.MoleculeComponent)
    (owner : data.incidence.MoleculeComponent → ι)
    (mem_blocks : ∀ c i, c ∈ blocks i ↔ owner c = i)
    (i : ι) (bottom : (componentRestrictionData data wf (blocks i)).incidence.BottomEnd) :
    (bottomSigmaEquiv data wf blocks owner mem_blocks ⟨i, bottom⟩).1 =
      blockEdgeSigmaEquiv data wf blocks owner mem_blocks ⟨i, bottom.1⟩ := by
  change ((canonicalComponentRestrictionRealization wf (blocks i)).bottomEndEquiv.symm bottom).1.1 =
    ((canonicalComponentRestrictionRealization wf (blocks i)).edgeEquiv.symm bottom.1).1
  have read := (canonicalComponentRestrictionRealization wf (blocks i)).bottomEndEquiv_edge
    ((canonicalComponentRestrictionRealization wf (blocks i)).bottomEndEquiv.symm bottom)
  rw [Equiv.apply_symm_apply] at read
  have decoded := congrArg (fun edge => ((canonicalComponentRestrictionRealization wf (blocks i)).edgeEquiv.symm edge).1) read
  simpa only [Equiv.symm_apply_apply] using decoded.symm

private def bottomChart (data : MoleculeData) (wf : data.WellFormed)
    {ι : Type*} (blocks : ι → Finset data.incidence.MoleculeComponent)
    (owner : data.incidence.MoleculeComponent → ι)
    (mem_blocks : ∀ c i, c ∈ blocks i ↔ owner c = i) (d : ℕ) :
    Definition73BottomEndPhaseConfiguration d data.incidence ≃ᵐ
      (∀ i : ι, Definition73BottomEndPhaseConfiguration d (componentRestrictionData data wf (blocks i)).incidence) :=
  (MeasurableEquiv.piCongrLeft
    (fun _ : data.incidence.BottomEnd => PhasePoint d)
      (bottomSigmaEquiv data wf blocks owner mem_blocks)).symm.trans
      (MeasurableEquiv.piCurry
        (fun i (_ : (componentRestrictionData data wf (blocks i)).incidence.BottomEnd) => PhasePoint d))

private theorem bottomChart_preserving (data : MoleculeData) (wf : data.WellFormed)
    {ι : Type*} [Fintype ι] (blocks : ι → Finset data.incidence.MoleculeComponent)
    (owner : data.incidence.MoleculeComponent → ι)
    (mem_blocks : ∀ c i, c ∈ blocks i ↔ owner c = i) (d : ℕ) :
    MeasurePreserving (bottomChart data wf blocks owner mem_blocks d)
      (volume : Measure (Definition73BottomEndPhaseConfiguration d data.incidence))
      (Measure.pi fun i : ι =>
        (volume : Measure (Definition73BottomEndPhaseConfiguration d (componentRestrictionData data wf (blocks i)).incidence))) := by
  letI : Fintype (Σ i : ι, (componentRestrictionData data wf (blocks i)).incidence.BottomEnd) := Sigma.instFintype
  have reindex := volume_measurePreserving_piCongrLeft
    (fun _ : data.incidence.BottomEnd => PhasePoint d)
    (bottomSigmaEquiv data wf blocks owner mem_blocks)
  have curry := measurePreserving_finitePiCurry
    (fun i (_ : (componentRestrictionData data wf (blocks i)).incidence.BottomEnd) => (volume : Measure (PhasePoint d)))
  exact curry.comp (MeasurePreserving.symm _ reindex)

private theorem bottomChart_read (data : MoleculeData) (wf : data.WellFormed)
    {ι : Type*} (blocks : ι → Finset data.incidence.MoleculeComponent)
    (owner : data.incidence.MoleculeComponent → ι)
    (mem_blocks : ∀ c i, c ∈ blocks i ↔ owner c = i) (d : ℕ)
    (state : Definition73AllEdgeRealAssociatedVariables d data.incidence) (i : ι) :
    bottomChart data wf blocks owner mem_blocks d
        (definition73BottomEndPhaseRestriction state.1) i =
      definition73BottomEndPhaseRestriction
        (blockStateChart data wf blocks owner mem_blocks d state i).1 := by
  funext bottom
  change state.1 (bottomSigmaEquiv data wf blocks owner mem_blocks ⟨i, bottom⟩).1 =
    state.1 (blockEdgeSigmaEquiv data wf blocks owner mem_blocks ⟨i, bottom.1⟩)
  rw [bottomSigmaEquiv_edge]

private theorem regular_iff (data : MoleculeData) (wf : data.WellFormed)
    {ι : Type*} (blocks : ι → Finset data.incidence.MoleculeComponent)
    (owner : data.incidence.MoleculeComponent → ι)
    (mem_blocks : ∀ c i, c ∈ blocks i ↔ owner c = i) (d : ℕ) (epsilon : ℝ)
    (state : Definition73AllEdgeRealAssociatedVariables d data.incidence) :
    (∀ atom : data.incidence.Atom,
      state ∈ (canonicalFamily wf atom).definition73RegularContactStateSet epsilon) ↔
    ∀ (i : ι) (atom : (componentRestrictionData data wf (blocks i)).incidence.Atom),
      blockStateChart data wf blocks owner mem_blocks d state i ∈
        (canonicalFamily (canonicalRestrictionWellFormed wf (blocks i)) atom).definition73RegularContactStateSet epsilon := by
  constructor
  · intro regular i atom
    rw [blockStateChart_apply]
    exact ((canonicalComponentRestrictionRealization wf (blocks i)).definition73RegularContactStateSet_pullback_iff
      (canonicalFamily (canonicalRestrictionWellFormed wf (blocks i)) atom)
      (canonicalFamily wf ((canonicalComponentRestrictionRealization wf (blocks i)).atomEquiv.symm atom).1)
      state epsilon).mpr (regular _)
  · intro regular atom
    obtain ⟨⟨i, targetAtom⟩, rfl⟩ :=
      (blockAtomSigmaEquiv data wf blocks owner mem_blocks).surjective atom
    exact ((canonicalComponentRestrictionRealization wf (blocks i)).definition73RegularContactStateSet_pullback_iff
      (canonicalFamily (canonicalRestrictionWellFormed wf (blocks i)) targetAtom)
      (canonicalFamily wf ((canonicalComponentRestrictionRealization wf (blocks i)).atomEquiv.symm targetAtom).1)
      state epsilon).mp (regular i targetAtom)

private theorem extension_iff (data : MoleculeData) (wf : data.WellFormed)
    {ι : Type*} (blocks : ι → Finset data.incidence.MoleculeComponent)
    (owner : data.incidence.MoleculeComponent → ι)
    (mem_blocks : ∀ c i, c ∈ blocks i ↔ owner c = i) (d : ℕ) (epsilon : ℝ)
    (bottom : Definition73BottomEndPhaseConfiguration d data.incidence) :
    (∃ state : Definition73AllEdgeRealAssociatedVariables d data.incidence,
      definition73BottomEndPhaseRestriction state.1 = bottom ∧
        ∀ atom : data.incidence.Atom,
          state ∈ (canonicalFamily wf atom).definition73RegularContactStateSet epsilon) ↔
    ∀ i : ι, ∃ state : Definition73AllEdgeRealAssociatedVariables d (componentRestrictionData data wf (blocks i)).incidence,
      definition73BottomEndPhaseRestriction state.1 =
          bottomChart data wf blocks owner mem_blocks d bottom i ∧
        ∀ atom : (componentRestrictionData data wf (blocks i)).incidence.Atom,
          state ∈ (canonicalFamily (canonicalRestrictionWellFormed wf (blocks i)) atom).definition73RegularContactStateSet
            epsilon := by
  constructor
  · rintro ⟨state, sameBottom, regular⟩ i
    refine ⟨blockStateChart data wf blocks owner mem_blocks d state i, ?_,
      (regular_iff data wf blocks owner mem_blocks d epsilon state).mp regular i⟩
    rw [← bottomChart_read, sameBottom]
  · intro components
    choose states sameBottom regular using components
    let state := (blockStateChart data wf blocks owner mem_blocks d).symm states
    have read (i : ι) : blockStateChart data wf blocks owner mem_blocks d state i =
        states i :=
      congrFun ((blockStateChart data wf blocks owner mem_blocks d).apply_symm_apply states) i
    refine ⟨state, ?_, (regular_iff data wf blocks owner mem_blocks d epsilon state).mpr ?_⟩
    · apply (bottomChart data wf blocks owner mem_blocks d).injective
      funext i
      rw [bottomChart_read, read]
      exact sameBottom i
    · intro i atom
      rw [read]
      exact regular i atom

private theorem fiber_rectangle (data : MoleculeData) (wf : data.WellFormed)
    {ι : Type*} [Fintype ι] (blocks : ι → Finset data.incidence.MoleculeComponent)
    (owner : data.incidence.MoleculeComponent → ι)
    (mem_blocks : ∀ c i, c ∈ blocks i ↔ owner c = i) (d : ℕ) (epsilon : ℝ)
    (bottom : Definition73BottomEndPhaseConfiguration d data.incidence)
    (sets : ∀ i : ι, Set (Definition73AllEdgeRealAssociatedVariables d (componentRestrictionData data wf (blocks i)).incidence))
    (measurableSets : ∀ i, MeasurableSet (sets i)) :
    (canonicalSchedule wf).definition73RawBottomBoundaryKernel (canonicalFamily wf) epsilon bottom
        ((blockStateChart data wf blocks owner mem_blocks d) ⁻¹' Set.univ.pi sets) =
      ∏ i : ι, (canonicalSchedule (canonicalRestrictionWellFormed wf (blocks i))).definition73RawBottomBoundaryKernel
        (canonicalFamily (canonicalRestrictionWellFormed wf (blocks i))) epsilon
          (bottomChart data wf blocks owner mem_blocks d bottom i) (sets i) := by
  by_cases existsState : ∃ state : Definition73AllEdgeRealAssociatedVariables d data.incidence,
      definition73BottomEndPhaseRestriction state.1 = bottom ∧
        ∀ atom : data.incidence.Atom,
          state ∈ (canonicalFamily wf atom).definition73RegularContactStateSet epsilon
  · obtain ⟨state, sameBottom, regular⟩ := existsState
    have componentFiber (i : ι) :
        (canonicalSchedule (canonicalRestrictionWellFormed wf (blocks i))).definition73RawBottomBoundaryKernel
            (canonicalFamily (canonicalRestrictionWellFormed wf (blocks i))) epsilon
              (bottomChart data wf blocks owner mem_blocks d bottom i) =
          Measure.dirac (blockStateChart data wf blocks owner mem_blocks d state i) := by
      apply (canonicalSchedule (canonicalRestrictionWellFormed wf (blocks i))).definition73RawBottomBoundaryKernel_eq_dirac_of_regularContact
        (canonicalRestrictionWellFormed wf (blocks i)).linePathWellFormed (canonicalFamily (canonicalRestrictionWellFormed wf (blocks i))) epsilon
      · rw [← bottomChart_read, sameBottom]
      · exact (regular_iff data wf blocks owner mem_blocks d epsilon state).mp regular i
    rw [(canonicalSchedule wf).definition73RawBottomBoundaryKernel_eq_dirac_of_regularContact
      wf.linePathWellFormed (canonicalFamily wf) epsilon bottom state sameBottom regular,
      Measure.dirac_apply' state
        ((MeasurableSet.univ_pi measurableSets).preimage
          (blockStateChart data wf blocks owner mem_blocks d).measurable)]
    simp_rw [componentFiber]
    by_cases member : blockStateChart data wf blocks owner mem_blocks d state ∈
        Set.univ.pi sets
    · have preimageMember : state ∈ (blockStateChart data wf blocks owner mem_blocks d) ⁻¹'
          Set.univ.pi sets := member
      rw [Set.indicator_of_mem preimageMember]
      symm
      apply Finset.prod_eq_one
      intro i _
      exact Measure.dirac_apply_of_mem (member i (Set.mem_univ i))
    · have preimageOutside : state ∉ (blockStateChart data wf blocks owner mem_blocks d) ⁻¹'
          Set.univ.pi sets := member
      rw [Set.indicator_of_notMem preimageOutside]
      have absent : ∃ i : ι, blockStateChart data wf blocks owner mem_blocks d state i ∉
          sets i := by
        by_contra none
        push Not at none
        exact member (fun i _ => none i)
      obtain ⟨i, outside⟩ := absent
      symm
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      rw [Measure.dirac_apply' _ (measurableSets i), Set.indicator_of_notMem outside]
  · have absent := not_forall.mp
      (fun components => existsState
        ((extension_iff data wf blocks owner mem_blocks d epsilon bottom).mpr components))
    obtain ⟨i, noExtension⟩ := absent
    rw [(canonicalSchedule wf).definition73RawBottomBoundaryKernel_eq_zero_of_no_regularContact
      wf.linePathWellFormed (canonicalFamily wf) epsilon bottom existsState, Measure.coe_zero,
      Pi.zero_apply]
    symm
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    rw [(canonicalSchedule (canonicalRestrictionWellFormed wf (blocks i))).definition73RawBottomBoundaryKernel_eq_zero_of_no_regularContact
      (canonicalRestrictionWellFormed wf (blocks i)).linePathWellFormed (canonicalFamily (canonicalRestrictionWellFormed wf (blocks i))) epsilon
      (bottomChart data wf blocks owner mem_blocks d bottom i) noExtension, Measure.coe_zero,
      Pi.zero_apply]

/-- The canonical source pushed through the block chart is the product of the
canonical block sources (unnormalized form). -/
theorem map_actualSource_blocks (data : MoleculeData) (wf : data.WellFormed)
    {ι : Type*} [Fintype ι] (blocks : ι → Finset data.incidence.MoleculeComponent)
    (owner : data.incidence.MoleculeComponent → ι)
    (mem_blocks : ∀ c i, c ∈ blocks i ↔ owner c = i) (d : ℕ) (epsilon : ℝ) :
    (actualSource data wf d epsilon).map (blockStateChart data wf blocks owner mem_blocks d) =
      Measure.pi (fun i : ι => actualSource (componentRestrictionData data wf (blocks i)) (canonicalRestrictionWellFormed wf (blocks i)) d epsilon) := by
  letI : ∀ i : ι, SigmaFinite (actualSource (componentRestrictionData data wf (blocks i)) (canonicalRestrictionWellFormed wf (blocks i)) d epsilon) := fun i =>
    (canonicalSchedule (canonicalRestrictionWellFormed wf (blocks i))).sigmaFinite_definition73ScheduledRegularJointMeasure
      (canonicalRestrictionWellFormed wf (blocks i)).linePathWellFormed (canonicalFamily (canonicalRestrictionWellFormed wf (blocks i))) epsilon
  refine (Measure.pi_eq ?_).symm
  intro sets measurableSets
  rw [Measure.map_apply (blockStateChart data wf blocks owner mem_blocks d).measurable
    (MeasurableSet.univ_pi measurableSets)]
  rw [actualSource,
    RawIncidence.Definition73AtomLinearization.definition73ScheduledRegularJointMeasure]
  rw [Measure.bind_apply
    ((MeasurableSet.univ_pi measurableSets).preimage
      (blockStateChart data wf blocks owner mem_blocks d).measurable)
    ((canonicalSchedule wf).definition73RawBottomBoundaryKernel (canonicalFamily wf)
      epsilon).aemeasurable]
  simp_rw [fiber_rectangle data wf blocks owner mem_blocks d epsilon _ sets measurableSets]
  let f (i : ι) (b : Definition73BottomEndPhaseConfiguration d (componentRestrictionData data wf (blocks i)).incidence) : ℝ≥0∞ :=
    (canonicalSchedule (canonicalRestrictionWellFormed wf (blocks i))).definition73RawBottomBoundaryKernel
      (canonicalFamily (canonicalRestrictionWellFormed wf (blocks i))) epsilon b (sets i)
  have measurableF (i : ι) : Measurable (f i) :=
    ((canonicalSchedule (canonicalRestrictionWellFormed wf (blocks i))).definition73RawBottomBoundaryKernel
      (canonicalFamily (canonicalRestrictionWellFormed wf (blocks i))) epsilon).measurable_coe (measurableSets i)
  calc
    _ = ∫⁻ b : ∀ i : ι, Definition73BottomEndPhaseConfiguration d (componentRestrictionData data wf (blocks i)).incidence,
        ∏ i : ι, f i (b i)
        ∂Measure.pi (fun i : ι =>
          (volume : Measure (Definition73BottomEndPhaseConfiguration d (componentRestrictionData data wf (blocks i)).incidence))) :=
      (bottomChart_preserving data wf blocks owner mem_blocks d).lintegral_comp
        (Finset.measurable_prod Finset.univ
          (fun i _ => (measurableF i).comp (measurable_pi_apply i)))
    _ = ∏ i : ι, ∫⁻ b, f i b
        ∂(volume : Measure (Definition73BottomEndPhaseConfiguration d (componentRestrictionData data wf (blocks i)).incidence)) :=
      FinitePiDensity.lintegral_pi_prod _ f measurableF
    _ = _ := by
      apply Finset.prod_congr rfl
      intro i _
      exact (Measure.bind_apply (measurableSets i)
        ((canonicalSchedule (canonicalRestrictionWellFormed wf (blocks i))).definition73RawBottomBoundaryKernel
          (canonicalFamily (canonicalRestrictionWellFormed wf (blocks i))) epsilon).aemeasurable).symm

private theorem pi_smul_finite {κ : Type*} [Fintype κ] {X : κ → Type*}
    [∀ k, MeasurableSpace (X k)] (mu : ∀ k, Measure (X k))
    [∀ k, SigmaFinite (mu k)] (coefficient : κ → ℝ≥0∞)
    (finite : ∀ k, coefficient k ≠ ∞) :
    (Measure.pi fun k => coefficient k • mu k) =
      (∏ k, coefficient k) • Measure.pi mu := by
  letI : ∀ k, SigmaFinite (coefficient k • mu k) := fun k => by
    rw [← withDensity_const]
    exact SigmaFinite.withDensity_of_ne_top' (fun _ => finite k)
  apply Measure.pi_eq
  intro sets _
  simp only [Measure.smul_apply, Measure.pi_pi, smul_eq_mul, Finset.prod_mul_distrib]

/-- The SAME full leaf's normalized canonical native source becomes the
product of the normalized canonical native sources of an arbitrary block
partition of its actual complete components. Every block keeps its own
original epsilon normalization. -/
theorem map_normalized_actualSource_blocks (data : MoleculeData) (wf : data.WellFormed)
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (blocks : ι → Finset data.incidence.MoleculeComponent)
    (owner : data.incidence.MoleculeComponent → ι)
    (mem_blocks : ∀ c i, c ∈ blocks i ↔ owner c = i)
    (d : ℕ) (epsilon : ℝ) (he : 0 < epsilon) :
    (ENNReal.ofReal (definition73AssociatedEpsilonFactor d data.incidence epsilon) •
        actualSource data wf d epsilon).map
      (fun state i => (canonicalComponentRestrictionRealization wf (blocks i)).pullbackAllEdgeRealAssociatedState state) =
    Measure.pi (fun i =>
      ENNReal.ofReal (definition73AssociatedEpsilonFactor d
          (componentRestrictionData data wf (blocks i)).incidence epsilon) •
        actualSource (componentRestrictionData data wf (blocks i))
          (canonicalRestrictionWellFormed wf (blocks i)) d epsilon) := by
  change (ENNReal.ofReal (definition73AssociatedEpsilonFactor d data.incidence epsilon) •
      actualSource data wf d epsilon).map (blockStateChart data wf blocks owner mem_blocks d) = _
  rw [Measure.map_smul _ (blockStateChart data wf blocks owner mem_blocks d).measurable.aemeasurable,
    map_actualSource_blocks]
  letI : ∀ i : ι, SigmaFinite (actualSource (componentRestrictionData data wf (blocks i)) (canonicalRestrictionWellFormed wf (blocks i)) d epsilon) := fun i =>
    (canonicalSchedule (canonicalRestrictionWellFormed wf (blocks i))).sigmaFinite_definition73ScheduledRegularJointMeasure
      (canonicalRestrictionWellFormed wf (blocks i)).linePathWellFormed (canonicalFamily (canonicalRestrictionWellFormed wf (blocks i))) epsilon
  rw [pi_smul_finite _ _ (fun _ => ENNReal.ofReal_ne_top)]
  congr 1
  rw [← associatedEpsilonFactor_blocks_prod data wf blocks owner mem_blocks d he.ne']
  dsimp only [definition73AssociatedEpsilonFactor]
  rw [ENNReal.ofReal_prod_of_nonneg
    (fun i _ => (zpow_pos he
      (definition73AssociatedEpsilonExponent d (componentRestrictionData data wf (blocks i)).incidence)).le)]

end

end Boltzmann.Estimates.Section15SuppliedClassRateBlocks
