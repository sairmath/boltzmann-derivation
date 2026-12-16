module

public import Boltzmann.Molecule.ActualNativeFreeSpine
public import Boltzmann.Molecule.Definition818ActualComponentProductCoordinates
public import Boltzmann.Molecule.Definition818ActualComponentNormalization
public import Boltzmann.Molecule.Definition818FinitePiDensity
public import Boltzmann.Molecule.ComponentRestrictionContactCovariance
public import Boltzmann.Molecule.Definition73RegularConstructionChoiceIndependence
public import Boltzmann.Molecule.Definition73RegularJointSigmaFinite

/-!
# Native canonical full-leaf measure on every actual complete component

UNCOMPILED scratch prototype. The independently defined canonical regular
sources are compared on measurable rectangles. Actual zero-or-Dirac bottom
fibers and exact component gluing prove the fiber identity; ordinary bottom
volume then factors by its literal coordinate partition. All empty components
and empty products remain. The original epsilon factor is distributed once.

No factorization, source matching, nonzero mass, or finite continuation is
assumed. This is a joint measure identity, not an initial-link factorization,
terminal classification, sharp bound, arbitrary fixed-end law or Delta claim.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.ActualFullLeafComponentMeasure

open Classical MeasureTheory Boltzmann.Molecule
open ActualNativeFreeSpine ActualComponentCarrierPartition
open ComponentRestrictionConstruction
open scoped ENNReal BigOperators

noncomputable section

attribute [local instance 2000] Fintype.ofFinite

variable (data : MoleculeData) (wf : data.WellFormed)

local notation "C" => data.incidence.MoleculeComponent
local notation "Part" c => componentRestrictionData data wf {c}
local notation "partWf" c => canonicalRestrictionWellFormed wf {c}
local notation "restriction" c => canonicalComponentRestrictionRealization wf {c}

private def stateChart (d : ℕ) :
    Definition73AllEdgeRealAssociatedVariables d data.incidence ≃ᵐ
      (∀ c : C, Definition73AllEdgeRealAssociatedVariables d (Part c).incidence) :=
  (MeasurableEquiv.prodCongr
    ((MeasurableEquiv.piCongrLeft (fun _ : data.incidence.Edge => PhasePoint d)
      (edgeSigmaEquiv data wf)).symm.trans
        (MeasurableEquiv.piCurry
          (fun c (_ : (Part c).incidence.Edge) => PhasePoint d)))
    (ActualComponentCoordinates.timeMeasurableEquiv data wf)).trans
      (ActualComponentProductCoordinates.dependentPiProdMeasurableEquiv
        (fun c : C => Definition73AllEdgePhaseConfiguration d (Part c).incidence)
        (fun c : C => Definition73RealAtomTimes (Part c).incidence))

private theorem stateChart_apply (d : ℕ)
    (state : Definition73AllEdgeRealAssociatedVariables d data.incidence) (c : C) :
    stateChart data wf d state c =
      (restriction c).pullbackAllEdgeRealAssociatedState state := rfl

private def bottomSigmaEquiv :
    (Σ c : C, (Part c).incidence.BottomEnd) ≃ data.incidence.BottomEnd :=
  (Equiv.sigmaCongrRight fun c =>
    (restriction c).bottomEndEquiv.symm.trans
      (Equiv.subtypeEquivRight fun bottom => by
        change data.incidence.moleculeComponentOfEdge bottom.1 ∈ {c} ↔
          data.incidence.moleculeComponentOfEdge bottom.1 = c
        exact Finset.mem_singleton)).trans
    (Equiv.sigmaFiberEquiv
      (fun bottom : data.incidence.BottomEnd =>
        data.incidence.moleculeComponentOfEdge bottom.1))

private theorem bottomSigmaEquiv_edge (c : C) (bottom : (Part c).incidence.BottomEnd) :
    (bottomSigmaEquiv data wf ⟨c, bottom⟩).1 =
      edgeSigmaEquiv data wf ⟨c, bottom.1⟩ := by
  change ((restriction c).bottomEndEquiv.symm bottom).1.1 =
    ((restriction c).edgeEquiv.symm bottom.1).1
  have read := (restriction c).bottomEndEquiv_edge
    ((restriction c).bottomEndEquiv.symm bottom)
  rw [Equiv.apply_symm_apply] at read
  have decoded := congrArg (fun edge => ((restriction c).edgeEquiv.symm edge).1) read
  simpa only [Equiv.symm_apply_apply] using decoded.symm

private def bottomChart (d : ℕ) :
    Definition73BottomEndPhaseConfiguration d data.incidence ≃ᵐ
      (∀ c : C, Definition73BottomEndPhaseConfiguration d (Part c).incidence) :=
  (MeasurableEquiv.piCongrLeft
    (fun _ : data.incidence.BottomEnd => PhasePoint d) (bottomSigmaEquiv data wf)).symm.trans
      (MeasurableEquiv.piCurry
        (fun c (_ : (Part c).incidence.BottomEnd) => PhasePoint d))

private theorem bottomChart_preserving (d : ℕ) :
    MeasurePreserving (bottomChart data wf d)
      (volume : Measure (Definition73BottomEndPhaseConfiguration d data.incidence))
      (Measure.pi fun c : C =>
        (volume : Measure (Definition73BottomEndPhaseConfiguration d (Part c).incidence))) := by
  letI : Fintype (Σ c : C, (Part c).incidence.BottomEnd) := Sigma.instFintype
  have reindex := volume_measurePreserving_piCongrLeft
    (fun _ : data.incidence.BottomEnd => PhasePoint d) (bottomSigmaEquiv data wf)
  have curry := measurePreserving_finitePiCurry
    (fun c (_ : (Part c).incidence.BottomEnd) => (volume : Measure (PhasePoint d)))
  exact curry.comp (MeasurePreserving.symm _ reindex)

private theorem bottomChart_read (d : ℕ)
    (state : Definition73AllEdgeRealAssociatedVariables d data.incidence) (c : C) :
    bottomChart data wf d (definition73BottomEndPhaseRestriction state.1) c =
      definition73BottomEndPhaseRestriction (stateChart data wf d state c).1 := by
  funext bottom
  change state.1 (bottomSigmaEquiv data wf ⟨c, bottom⟩).1 =
    state.1 (edgeSigmaEquiv data wf ⟨c, bottom.1⟩)
  rw [bottomSigmaEquiv_edge]

private theorem regular_iff (d : ℕ) (epsilon : ℝ)
    (state : Definition73AllEdgeRealAssociatedVariables d data.incidence) :
    (∀ atom : data.incidence.Atom,
      state ∈ (canonicalFamily wf atom).definition73RegularContactStateSet epsilon) ↔
    ∀ (c : C) (atom : (Part c).incidence.Atom),
      stateChart data wf d state c ∈
        (canonicalFamily (partWf c) atom).definition73RegularContactStateSet epsilon := by
  constructor
  · intro regular c atom
    rw [stateChart_apply]
    exact ((restriction c).definition73RegularContactStateSet_pullback_iff
      (canonicalFamily (partWf c) atom)
      (canonicalFamily wf ((restriction c).atomEquiv.symm atom).1)
      state epsilon).mpr (regular _)
  · intro regular atom
    obtain ⟨⟨c, targetAtom⟩, rfl⟩ := (atomSigmaEquiv data wf).surjective atom
    exact ((restriction c).definition73RegularContactStateSet_pullback_iff
      (canonicalFamily (partWf c) targetAtom)
      (canonicalFamily wf ((restriction c).atomEquiv.symm targetAtom).1)
      state epsilon).mp (regular c targetAtom)

private theorem extension_iff (d : ℕ) (epsilon : ℝ)
    (bottom : Definition73BottomEndPhaseConfiguration d data.incidence) :
    (∃ state : Definition73AllEdgeRealAssociatedVariables d data.incidence,
      definition73BottomEndPhaseRestriction state.1 = bottom ∧
        ∀ atom : data.incidence.Atom,
          state ∈ (canonicalFamily wf atom).definition73RegularContactStateSet epsilon) ↔
    ∀ c : C, ∃ state : Definition73AllEdgeRealAssociatedVariables d (Part c).incidence,
      definition73BottomEndPhaseRestriction state.1 = bottomChart data wf d bottom c ∧
        ∀ atom : (Part c).incidence.Atom,
          state ∈ (canonicalFamily (partWf c) atom).definition73RegularContactStateSet epsilon := by
  constructor
  · rintro ⟨state, sameBottom, regular⟩ c
    refine ⟨stateChart data wf d state c, ?_, (regular_iff data wf d epsilon state).mp regular c⟩
    rw [← bottomChart_read, sameBottom]
  · intro components
    choose states sameBottom regular using components
    let state := (stateChart data wf d).symm states
    have read (c : C) : stateChart data wf d state c = states c :=
      congrFun ((stateChart data wf d).apply_symm_apply states) c
    refine ⟨state, ?_, (regular_iff data wf d epsilon state).mpr ?_⟩
    · apply (bottomChart data wf d).injective
      funext c
      rw [bottomChart_read, read]
      exact sameBottom c
    · intro c atom
      rw [read]
      exact regular c atom

private theorem fiber_rectangle (d : ℕ) (epsilon : ℝ)
    (bottom : Definition73BottomEndPhaseConfiguration d data.incidence)
    (sets : ∀ c : C, Set (Definition73AllEdgeRealAssociatedVariables d (Part c).incidence))
    (measurableSets : ∀ c, MeasurableSet (sets c)) :
    (canonicalSchedule wf).definition73RawBottomBoundaryKernel (canonicalFamily wf) epsilon bottom
        ((stateChart data wf d) ⁻¹' Set.univ.pi sets) =
      ∏ c : C, (canonicalSchedule (partWf c)).definition73RawBottomBoundaryKernel
        (canonicalFamily (partWf c)) epsilon (bottomChart data wf d bottom c) (sets c) := by
  by_cases existsState : ∃ state : Definition73AllEdgeRealAssociatedVariables d data.incidence,
      definition73BottomEndPhaseRestriction state.1 = bottom ∧
        ∀ atom : data.incidence.Atom,
          state ∈ (canonicalFamily wf atom).definition73RegularContactStateSet epsilon
  · obtain ⟨state, sameBottom, regular⟩ := existsState
    have componentFiber (c : C) :
        (canonicalSchedule (partWf c)).definition73RawBottomBoundaryKernel
            (canonicalFamily (partWf c)) epsilon (bottomChart data wf d bottom c) =
          Measure.dirac (stateChart data wf d state c) := by
      apply (canonicalSchedule (partWf c)).definition73RawBottomBoundaryKernel_eq_dirac_of_regularContact
        (partWf c).linePathWellFormed (canonicalFamily (partWf c)) epsilon
      · rw [← bottomChart_read, sameBottom]
      · exact (regular_iff data wf d epsilon state).mp regular c
    rw [(canonicalSchedule wf).definition73RawBottomBoundaryKernel_eq_dirac_of_regularContact
      wf.linePathWellFormed (canonicalFamily wf) epsilon bottom state sameBottom regular,
      Measure.dirac_apply' state
        ((MeasurableSet.univ_pi measurableSets).preimage (stateChart data wf d).measurable)]
    simp_rw [componentFiber]
    by_cases member : stateChart data wf d state ∈ Set.univ.pi sets
    · have preimageMember : state ∈ (stateChart data wf d) ⁻¹' Set.univ.pi sets := member
      rw [Set.indicator_of_mem preimageMember]
      symm
      apply Finset.prod_eq_one
      intro c _
      exact Measure.dirac_apply_of_mem (member c (Set.mem_univ c))
    · have preimageOutside : state ∉ (stateChart data wf d) ⁻¹' Set.univ.pi sets := member
      rw [Set.indicator_of_notMem preimageOutside]
      have absent : ∃ c : C, stateChart data wf d state c ∉ sets c := by
        by_contra none
        push Not at none
        exact member (fun c _ => none c)
      obtain ⟨c, outside⟩ := absent
      symm
      apply Finset.prod_eq_zero (Finset.mem_univ c)
      rw [Measure.dirac_apply' _ (measurableSets c), Set.indicator_of_notMem outside]
  · have absent := not_forall.mp
      (fun components => existsState ((extension_iff data wf d epsilon bottom).mpr components))
    obtain ⟨c, noExtension⟩ := absent
    rw [(canonicalSchedule wf).definition73RawBottomBoundaryKernel_eq_zero_of_no_regularContact
      wf.linePathWellFormed (canonicalFamily wf) epsilon bottom existsState, Measure.coe_zero, Pi.zero_apply]
    symm
    apply Finset.prod_eq_zero (Finset.mem_univ c)
    rw [(canonicalSchedule (partWf c)).definition73RawBottomBoundaryKernel_eq_zero_of_no_regularContact
      (partWf c).linePathWellFormed (canonicalFamily (partWf c)) epsilon
      (bottomChart data wf d bottom c) noExtension, Measure.coe_zero, Pi.zero_apply]

private theorem map_actualSource_components (d : ℕ) (epsilon : ℝ) :
    (actualSource data wf d epsilon).map (stateChart data wf d) =
      Measure.pi (fun c : C => actualSource (Part c) (partWf c) d epsilon) := by
  letI : ∀ c : C, SigmaFinite (actualSource (Part c) (partWf c) d epsilon) := fun c =>
    (canonicalSchedule (partWf c)).sigmaFinite_definition73ScheduledRegularJointMeasure
      (partWf c).linePathWellFormed (canonicalFamily (partWf c)) epsilon
  refine (Measure.pi_eq ?_).symm
  intro sets measurableSets
  rw [Measure.map_apply (stateChart data wf d).measurable (MeasurableSet.univ_pi measurableSets)]
  rw [actualSource, RawIncidence.Definition73AtomLinearization.definition73ScheduledRegularJointMeasure]
  rw [Measure.bind_apply
    ((MeasurableSet.univ_pi measurableSets).preimage (stateChart data wf d).measurable)
    ((canonicalSchedule wf).definition73RawBottomBoundaryKernel (canonicalFamily wf) epsilon).aemeasurable]
  simp_rw [fiber_rectangle data wf d epsilon _ sets measurableSets]
  let f (c : C) (b : Definition73BottomEndPhaseConfiguration d (Part c).incidence) : ℝ≥0∞ :=
    (canonicalSchedule (partWf c)).definition73RawBottomBoundaryKernel
      (canonicalFamily (partWf c)) epsilon b (sets c)
  have measurableF (c : C) : Measurable (f c) :=
    ((canonicalSchedule (partWf c)).definition73RawBottomBoundaryKernel
      (canonicalFamily (partWf c)) epsilon).measurable_coe (measurableSets c)
  calc
    _ = ∫⁻ b : ∀ c : C, Definition73BottomEndPhaseConfiguration d (Part c).incidence,
        ∏ c : C, f c (b c)
        ∂Measure.pi (fun c : C =>
          (volume : Measure (Definition73BottomEndPhaseConfiguration d (Part c).incidence))) :=
      (bottomChart_preserving data wf d).lintegral_comp
        (Finset.measurable_prod Finset.univ
          (fun c _ => (measurableF c).comp (measurable_pi_apply c)))
    _ = ∏ c : C, ∫⁻ b, f c b
        ∂(volume : Measure (Definition73BottomEndPhaseConfiguration d (Part c).incidence)) :=
      FinitePiDensity.lintegral_pi_prod _ f measurableF
    _ = _ := by
      apply Finset.prod_congr rfl
      intro c _
      exact (Measure.bind_apply (measurableSets c)
        ((canonicalSchedule (partWf c)).definition73RawBottomBoundaryKernel
          (canonicalFamily (partWf c)) epsilon).aemeasurable).symm

private theorem pi_smul_finite {ι : Type*} [Fintype ι] {X : ι → Type*}
    [∀ i, MeasurableSpace (X i)] (mu : ∀ i, Measure (X i))
    [∀ i, SigmaFinite (mu i)] (coefficient : ι → ℝ≥0∞)
    (finite : ∀ i, coefficient i ≠ ∞) :
    (Measure.pi fun i => coefficient i • mu i) =
      (∏ i, coefficient i) • Measure.pi mu := by
  letI : ∀ i, SigmaFinite (coefficient i • mu i) := fun i => by
    rw [← withDensity_const]
    exact SigmaFinite.withDensity_of_ne_top' (fun _ => finite i)
  apply Measure.pi_eq
  intro sets _
  simp only [Measure.smul_apply, Measure.pi_pi, smul_eq_mul, Finset.prod_mul_distrib]

/-- The SAME full leaf's canonical native source becomes the product of
ALL canonical complete-component native sources. Every component keeps its
own original epsilon normalization. Neither a product law nor matching
presentation, regular-support, finite-mass or physical-link premise is input. -/
theorem map_normalized_actualSource_components
    (_full : data.IsFull) (d : ℕ) (epsilon : ℝ) (he : 0 < epsilon) :
    (ENNReal.ofReal (definition73AssociatedEpsilonFactor d data.incidence epsilon) •
        actualSource data wf d epsilon).map
      (fun state c => (restriction c).pullbackAllEdgeRealAssociatedState state) =
    Measure.pi (fun c : C =>
      ENNReal.ofReal (definition73AssociatedEpsilonFactor d (Part c).incidence epsilon) •
        actualSource (Part c) (partWf c) d epsilon) := by
  change (ENNReal.ofReal (definition73AssociatedEpsilonFactor d data.incidence epsilon) •
      actualSource data wf d epsilon).map (stateChart data wf d) = _
  rw [Measure.map_smul _ (stateChart data wf d).measurable.aemeasurable,
    map_actualSource_components]
  letI : ∀ c : C, SigmaFinite (actualSource (Part c) (partWf c) d epsilon) := fun c =>
    (canonicalSchedule (partWf c)).sigmaFinite_definition73ScheduledRegularJointMeasure
      (partWf c).linePathWellFormed (canonicalFamily (partWf c)) epsilon
  rw [pi_smul_finite _ _ (fun _ => ENNReal.ofReal_ne_top)]
  congr 1
  rw [← ActualComponentNormalization.associatedEpsilonFactor_prod data wf d he.ne']
  dsimp only [definition73AssociatedEpsilonFactor]
  rw [ENNReal.ofReal_prod_of_nonneg
    (fun c _ => (zpow_pos he
      (definition73AssociatedEpsilonExponent d (Part c).incidence)).le)]
  apply Finset.prod_congr
  · ext c
    simp only [Finset.mem_univ]
  · intro c _
    rfl

end

end Boltzmann.Estimates.ActualFullLeafComponentMeasure
