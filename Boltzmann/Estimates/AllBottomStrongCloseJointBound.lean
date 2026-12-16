module

public import Boltzmann.Estimates.OutgoingAllBottomCrudeSourceBound
public import Boltzmann.Molecule.Definition93OutgoingOriginalBoundaryDensity
public import Boltzmann.Estimates.StrongClosePhasePairVolume

/-!
# Literal all-bottom strong-close joint integration

Locked arXiv:2408.07818v3, Proposition9.3(3), printed78--79/83.
The original F.bottom0/G.bottom1 native fixed tuple is identified with
the ordered phase pair by scalar-one volume transport. The actual
retained-bottom joint identity applies to the SAME Q and the indicator
of the close-pair region. Its crude actual fiber bound then supplies
the finite joint estimate and raw L1. Both kinds and F outgoing slots
are unrestricted; no conditional measure or integrability is assumed.
Marking whole44, physical Delta and other orientations are separate.

-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.AllBottomStrongCloseJointBound

open Classical MeasureTheory
open RetainedFixedBottomDisintegration OutgoingOriginalFixedBottomVolume
open StrongClosePhasePairVolume
open scoped ENNReal

noncomputable section

attribute [local instance 2000] Fintype.ofFinite

private def fixedSlotEquiv {M : RawIncidence} (first last : M.Edge)
    (different : first ≠ last)
    (shape : ∀ edge : M.Edge, edge ∈ M.fixedEndEdges ↔ edge = first ∨ edge = last) :
    Fin 2 ≃ Definition73FixedEdge M := by
  let left : Definition73FixedEdge M := ⟨first, (shape _).mpr (Or.inl rfl)⟩
  let right : Definition73FixedEdge M := ⟨last, (shape _).mpr (Or.inr rfl)⟩
  have distinct : left ≠ right := fun equal => different (congrArg Subtype.val equal)
  exact Equiv.ofBijective (fun slot : Fin 2 => if slot = 0 then left else right)
    ⟨by intro a b equal; fin_cases a <;> fin_cases b <;> simp_all,
      by
      intro edge
      rcases (shape edge.val).mp edge.property with hleft | hright
      · exact ⟨0, by simpa only [ite_true] using (Subtype.ext hleft.symm : left = edge)⟩
      · exact ⟨1, by simpa only [show (1 : Fin 2) ≠ 0 from by decide, ite_false]
          using (Subtype.ext hright.symm : right = edge)⟩⟩

private def pairChart {M : RawIncidence} (first last : M.Edge)
    (different : first ≠ last)
    (shape : ∀ edge : M.Edge, edge ∈ M.fixedEndEdges ↔ edge = first ∨ edge = last)
    (d : ℕ) : Definition73FixedPhaseConfiguration d M ≃ᵐ PhasePoint d × PhasePoint d :=
  (MeasurableEquiv.piCongrLeft
    (fun _ : Definition73FixedEdge M => PhasePoint d)
    (fixedSlotEquiv first last different shape)).symm.trans
      (MeasurableEquiv.piFinTwo (fun _ : Fin 2 => PhasePoint d))

private theorem measurePreserving_pairChart {M : RawIncidence} (first last : M.Edge)
    (different : first ≠ last)
    (shape : ∀ edge : M.Edge, edge ∈ M.fixedEndEdges ↔ edge = first ∨ edge = last)
    (d : ℕ) : MeasurePreserving (pairChart first last different shape d)
      (volume : Measure (Definition73FixedPhaseConfiguration d M))
      (volume : Measure (PhasePoint d × PhasePoint d)) := by
  letI : SigmaFinite (volume : Measure (PhasePoint d)) := by
    change SigmaFinite ((volume : Measure (Position d)).prod (volume : Measure (Velocity d)))
    infer_instance
  have reindex := (volume_measurePreserving_piCongrLeft
    (fun _ : Definition73FixedEdge M => PhasePoint d)
    (fixedSlotEquiv first last different shape)).symm
      (MeasurableEquiv.piCongrLeft
        (fun _ : Definition73FixedEdge M => PhasePoint d)
        (fixedSlotEquiv first last different shape))
  exact (volume_preserving_piFinTwo (fun _ : Fin 2 => PhasePoint d)).comp reindex

/-- The actual all-bottom JOINT source is integrable with the scalar-one
strong-close pair-volume coefficient, for both original atom kinds. -/
theorem integrable_and_abs_normalized_jointIntegral_le_pair_volume
    {d : ℕ} (data : MoleculeData) (wellFormed : data.WellFormed)
    (F G : data.incidence.Atom) (different : F ≠ G)
    (exhaustive : ∀ atom : data.incidence.Atom, atom = F ∨ atom = G)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (slot : Fin 2) (bond : data.incidence.Edge)
    (bondForm : data.incidence.edgeForm bond = .bond)
    (uniqueBond : ∀ edge : data.incidence.Edge,
      data.incidence.edgeForm edge = .bond → edge = bond)
    (firstBond : (presentations F).topEdgeAtSlot slot = bond)
    (secondBond : (presentations G).bottomEdgeAtSlot 0 = bond)
    (fixed_shape : ∀ edge : data.incidence.Edge,
      edge ∈ data.incidence.fixedEndEdges ↔
        edge = (presentations F).bottomEdgeAtSlot 0 ∨
        edge = (presentations G).bottomEdgeAtSlot 1)
    (noEmpty : ∀ edge : data.incidence.Edge, data.incidence.edgeForm edge ≠ .emptyEnd)
    (schedule : data.incidence.Definition73AtomLinearization)
    (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon)
    (tau : PositiveLayerWidth) (center : Position d) (Rbox r Rv B : ℝ)
    (hRv : 0 ≤ Rv)
    (Q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ)
    (hQ : Measurable Q) (bound : ∀ state, |Q state| ≤ B)
    (support : ∀ state, Q state ≠ 0 →
      (∀ edge : data.incidence.Edge, ‖(state.1 edge).2‖ ≤ Rv) ∧
        state.2 ∈ definition73RealAssociatedTimeDomain data.layers tau)
    (pairSupport : ∀ state, Q state ≠ 0 →
      (state.1 ((presentations F).bottomEdgeAtSlot 0),
        state.1 ((presentations G).bottomEdgeAtSlot 1)) ∈ pairRegion d center Rbox r) :
    let source := schedule.definition73ScheduledRegularJointMeasure presentations epsilon
    let factor := definition73AssociatedEpsilonFactor d data.incidence epsilon
    let K := (ENNReal.ofReal (2 * Rv) * ENNReal.ofReal B) *
      (HardSphere.collisionSphereMeasure d Set.univ *
        volume (Metric.closedBall (0 : Velocity d) Rv)) * ENNReal.ofReal (tau.1 : ℝ)
    let regionVolume := (volume : Measure (PhasePoint d × PhasePoint d))
      (pairRegion d center Rbox r)
    Integrable Q source ∧
      ENNReal.ofReal factor * (∫⁻ state, ENNReal.ofReal |Q state| ∂source) ≤
        K * regionVolume ∧
      |factor * ∫ state, Q state ∂source| ≤ (K * regionVolume).toReal := by
  have edgeDifferent : (presentations F).bottomEdgeAtSlot 0 ≠
      (presentations G).bottomEdgeAtSlot 1 := by
    intro equal
    have incident := (presentations F).bottomEdgeAtSlot_incidence (0 : Fin 2)
    rw [equal] at incident
    exact different (wellFormed.linePathWellFormed.eq_atom_of_edgeAtAtomOnSide
      incident ((presentations G).bottomEdgeAtSlot_incidence 1))
  let chart := pairChart ((presentations F).bottomEdgeAtSlot 0)
    ((presentations G).bottomEdgeAtSlot 1) edgeDifferent fixed_shape d
  let bottomChart := fixedBottomChart data F G presentations fixed_shape d
  let source := schedule.definition73ScheduledRegularJointMeasure (d := d) presentations epsilon
  let factor := definition73AssociatedEpsilonFactor d data.incidence epsilon
  let K := (ENNReal.ofReal (2 * Rv) * ENNReal.ofReal B) *
    (HardSphere.collisionSphereMeasure d Set.univ *
      volume (Metric.closedBall (0 : Velocity d) Rv)) * ENNReal.ofReal (tau.1 : ℝ)
  let P := fun state => ENNReal.ofReal |Q state|
  have hP : Measurable P := hQ.abs.ennreal_ofReal
  let density := fun fixed : Definition73FixedPhaseConfiguration d data.incidence =>
    ∫⁻ state, P state ∂retainedFixedBottomKernel schedule presentations epsilon (bottomChart fixed)
  have densityMeasurable : Measurable density :=
    (OutgoingOriginalBoundaryDensity.measurable_map_withDensity_and_rnDeriv_eq_retainedBottom_density
      data F G presentations fixed_shape schedule wellFormed.linePathWellFormed epsilon hP).1
  have densityBound (fixed : Definition73FixedPhaseConfiguration d data.incidence) :
      ENNReal.ofReal factor * density fixed ≤ K :=
    (OutgoingAllBottomCrudeSourceBound.integrable_and_abs_normalizedIntegral_le_original_layer
      data wellFormed F G different exhaustive presentations slot bond bondForm uniqueBond
      firstBond secondBond fixed_shape noEmpty schedule hd he tau (bottomChart fixed)
      Q hQ B Rv hRv bound support).2.1
  let region := pairRegion d center Rbox r
  let regionVolume := (volume : Measure (PhasePoint d × PhasePoint d)) region
  let fixedRegion := chart ⁻¹' region
  have regionMeasurable : MeasurableSet region := measurableSet_pairRegion d center Rbox r
  have fixedRegionMeasurable : MeasurableSet fixedRegion :=
    regionMeasurable.preimage chart.measurable
  let W := fixedRegion.indicator (fun _ => (1 : ℝ≥0∞))
  have hW : Measurable W := measurable_const.indicator fixedRegionMeasurable
  let reader := fun state : Definition73AllEdgeRealAssociatedVariables d data.incidence =>
    definition73RestrictFixedPhase d data.incidence state.1
  have pairRead (state : Definition73AllEdgeRealAssociatedVariables d data.incidence) :
      chart (reader state) = (state.1 ((presentations F).bottomEdgeAtSlot 0),
        state.1 ((presentations G).bottomEdgeAtSlot 1)) := rfl
  have weightedEq : (∫⁻ state, P state ∂source) =
      ∫⁻ state, W (reader state) * P state ∂source := by
    apply lintegral_congr
    intro state
    by_cases zero : Q state = 0
    · simp only [P, zero, abs_zero, ENNReal.ofReal_zero, mul_zero]
    · have inside : reader state ∈ fixedRegion := by
        change chart (reader state) ∈ region
        rw [pairRead]
        exact pairSupport state zero
      rw [show W (reader state) = 1 from Set.indicator_of_mem inside _, one_mul]
  have jointLaw := lintegral_joint_allFixed_retainedBottom_test
    data F G presentations fixed_shape schedule wellFormed.linePathWellFormed epsilon
    ((hW.comp measurable_fst).mul (hP.comp measurable_snd))
  have jointDensity : (∫⁻ state, W (reader state) * P state ∂source) =
      ∫⁻ fixed : Definition73FixedPhaseConfiguration d data.incidence,
        W fixed * density fixed ∂volume := by
    apply jointLaw.trans
    simpa only [Function.comp_apply, Pi.mul_apply, density, bottomChart] using
      (lintegral_congr (μ := (volume : Measure (Definition73FixedPhaseConfiguration d data.incidence)))
      (fun fixed : Definition73FixedPhaseConfiguration d data.incidence =>
      lintegral_const_mul
        (μ := retainedFixedBottomKernel schedule presentations epsilon (bottomChart fixed))
        (W fixed) hP))
  have pointwise (fixed : Definition73FixedPhaseConfiguration d data.incidence) :
      ENNReal.ofReal factor * (W fixed * density fixed) ≤
        fixedRegion.indicator (fun _ => K) fixed := by
    by_cases inside : fixed ∈ fixedRegion
    · rw [show fixedRegion.indicator (fun _ => K) fixed = K from Set.indicator_of_mem inside _]
      rw [show W fixed = 1 from Set.indicator_of_mem inside _, one_mul]
      exact densityBound fixed
    · rw [show fixedRegion.indicator (fun _ => K) fixed = 0 from Set.indicator_of_notMem inside _]
      rw [show W fixed = 0 from Set.indicator_of_notMem inside _, zero_mul, mul_zero]
  have fixedRegionVolume :
      (volume : Measure (Definition73FixedPhaseConfiguration d data.incidence)) fixedRegion =
        regionVolume :=
    (measurePreserving_pairChart ((presentations F).bottomEdgeAtSlot 0)
      ((presentations G).bottomEdgeAtSlot 1) edgeDifferent fixed_shape d).measure_preimage
        regionMeasurable.nullMeasurableSet
  have jointBound : ENNReal.ofReal factor * (∫⁻ state, P state ∂source) ≤
      K * regionVolume := by
    rw [weightedEq, jointDensity]
    calc
      _ = ∫⁻ fixed : Definition73FixedPhaseConfiguration d data.incidence,
          ENNReal.ofReal factor * (W fixed * density fixed) ∂volume :=
        (lintegral_const_mul (ENNReal.ofReal factor) (hW.mul densityMeasurable)).symm
      _ ≤ ∫⁻ fixed : Definition73FixedPhaseConfiguration d data.incidence,
          fixedRegion.indicator (fun _ => K) fixed ∂volume := lintegral_mono pointwise
      _ = K * (volume : Measure (Definition73FixedPhaseConfiguration d data.incidence))
          fixedRegion := lintegral_indicator_const fixedRegionMeasurable K
      _ = K * regionVolume := by rw [fixedRegionVolume]
  have coefficientFinite : K ≠ ∞ :=
    ENNReal.mul_ne_top
      (ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
        (ENNReal.mul_ne_top (measure_ne_top _ _) measure_closedBall_lt_top.ne))
      ENNReal.ofReal_ne_top
  have boundFinite : K * regionVolume ≠ ∞ :=
    ENNReal.mul_ne_top coefficientFinite (volume_pairRegion_ne_top d center Rbox r)
  have positiveFactor : 0 < factor := zpow_pos he _
  have normalizedFinite := lt_of_le_of_lt jointBound (lt_top_iff_ne_top.mpr boundFinite)
  have rawFinite : (∫⁻ state, ENNReal.ofReal |Q state| ∂source) < ∞ :=
    ENNReal.lt_top_of_mul_ne_top_right normalizedFinite.ne
      (ENNReal.ofReal_ne_zero_iff.mpr positiveFactor)
  have integrable : Integrable Q source := by
    refine ⟨hQ.aestronglyMeasurable, (hasFiniteIntegral_iff_norm Q).mpr ?_⟩
    simpa only [Real.norm_eq_abs] using rawFinite
  refine ⟨integrable, jointBound, ?_⟩
  calc
    _ ≤ (ENNReal.ofReal factor * (∫⁻ state, ENNReal.ofReal |Q state| ∂source)).toReal := by
      rw [abs_mul, abs_of_pos positiveFactor, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal positiveFactor.le]
      apply mul_le_mul_of_nonneg_left _ positiveFactor.le
      simpa only [Real.norm_eq_abs] using (norm_integral_le_lintegral_norm (μ := source) Q)
    _ ≤ (K * regionVolume).toReal := ENNReal.toReal_mono boundFinite jointBound

end

end Boltzmann.Molecule.AllBottomStrongCloseJointBound
