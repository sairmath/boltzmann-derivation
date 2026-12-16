module

public import Boltzmann.Molecule.Definition93OutgoingOMixedNormalization
public import Boltzmann.Molecule.Definition93OutgoingOMixedSupportTransport
public import Boltzmann.Molecule.Definition93OutgoingOMixedSignedSource
public import Boltzmann.Molecule.Definition92ActualOneFixedTimeWindowBound
public import Boltzmann.Molecule.Definition91ActualOneFixedBottomNormalization

/-!
# Crude actual outgoing mixed source bound from the original layer

Locked arXiv:2408.07818v3, Proposition 9.3(3), printed page 83,
with the original {33A} source calculation on printed pages 78--79.

The literal bond is F.top(slot)=G.bottom0 and the original fixed labels
are F.bottom0/G.top1. G is O and F may have either kind. The source is
the actual scheduled raw-bottom kernel after native integration of the
free second bottom phase through the original three-bottom chart.

The SAME signed Q defines the existing equality-cutoff profile. Its
nonzero support gives one genuine original state, both free input speeds,
and the unchanged F clock in the original layer interval. The existing
one-fixed-bottom time-window estimate applies with midpoint
(layer(F)-1/2)*tau, half-width tau/2, and both speed radii R.
The exact actual signed-source transport gives raw Q integrability and
the normalized lower absolute bound before deriving the signed bound.

The finite coefficient is (2R)*B*sphereMass*velocityBallVolume(R)*tau.
No gained far-end/time-gap alternative, distinct layers, small-scale,
upsilon, fixed-speed, source-law or integrability premise is introduced.
No original fixed label is retagged and no retained-top source is used.
This is a native mixed slice, not yet an all-fixed joint integral bound,
a whole-{44} transfer, physical Delta or full Proposition 9.3.

-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.OutgoingMixedCrudeSourceBound

open Classical MeasureTheory ProbabilityTheory
open RetainedFixedBottomDisintegration OutgoingOMixedBottomChart
open OutgoingOMixedOriginalMiddleLift OutgoingOMixedCutoffProfile
open OutgoingOMixedSupportTransport OrientedTwoAtomCutCarriers OrientedTwoAtomFixedEnds
open RawIncidence.OvSegment.GeneralCutOriginalFactors
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutOutputFactors
open GeneralCutOutputScheduleAlignment TerminalCutSchedule
open scoped ENNReal ProbabilityTheory

noncomputable section

/-- The original domain and speed support give raw L1, a finite normalized
lower absolute bound and its signed consequence for the SAME actual native
mixed slice at every supplied original boundary pair. -/
theorem integrable_and_abs_normalizedIntegral_le_original_layer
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
        edge = (presentations G).topEdgeAtSlot 1)
    (noEmpty : ∀ edge : data.incidence.Edge, data.incidence.edgeForm edge ≠ .emptyEnd)
    (schedule : data.incidence.Definition73AtomLinearization)
    (hO : data.incidence.atomKind G = .O) (hd : 0 < d)
    {epsilon : ℝ} (he : 0 < epsilon)
    (tau : PositiveLayerWidth) (boundary : PhasePoint d × PhasePoint d)
    (Q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ)
    (hQ : Measurable Q) (B R : ℝ) (hR : 0 ≤ R)
    (bound : ∀ originalState, |Q originalState| ≤ B)
    (support : ∀ originalState, Q originalState ≠ 0 →
      (∀ edge : data.incidence.Edge, ‖(originalState.1 edge).2‖ ≤ R) ∧
        originalState.2 ∈ definition73RealAssociatedTimeDomain data.layers tau) :
    let chart := originalBottomTripleChart data wellFormed F G different exhaustive presentations
      bond bondForm uniqueBond secondBond noEmpty d
    let bottom := fun second : PhasePoint d => chart.symm (boundary.1, (second, boundary.2))
    let originalSlice := schedule.definition73RawBottomBoundaryKernel presentations epsilon ∘ₘ
      (volume : Measure (PhasePoint d)).map bottom
    let factor := definition73AssociatedEpsilonFactor d data.incidence epsilon
    let K := (ENNReal.ofReal (2 * R) * ENNReal.ofReal B) *
      (HardSphere.collisionSphereMeasure d Set.univ *
        volume (Metric.closedBall (0 : Velocity d) R)) * ENNReal.ofReal (tau.1 : ℝ)
    Integrable Q originalSlice ∧
      ENNReal.ofReal factor * (∫⁻ state, ENNReal.ofReal |Q state| ∂originalSlice) ≤ K ∧
      |factor * ∫ state, Q state ∂originalSlice| ≤ K.toReal := by
  let chart := originalBottomTripleChart data wellFormed F G different exhaustive presentations
    bond bondForm uniqueBond secondBond noEmpty d
  let bottom := fun second : PhasePoint d => chart.symm (boundary.1, (second, boundary.2))
  let originalSlice := schedule.definition73RawBottomBoundaryKernel presentations epsilon ∘ₘ
    (volume : Measure (PhasePoint d)).map bottom
  let factor := definition73AssociatedEpsilonFactor d data.incidence epsilon
  let K := (ENNReal.ofReal (2 * R) * ENNReal.ofReal B) *
    (HardSphere.collisionSphereMeasure d Set.univ *
      volume (Metric.closedBall (0 : Velocity d) R)) * ENNReal.ofReal (tau.1 : ℝ)
  let free := (generalCutOutputData data wellFormed {F} true).incidence
  let freePath := (generalCutOutputData_wellFormed data wellFormed {F} true).linePathWellFormed
  let wholePresentations := generalCutOriginalBranchPresentationFamily
    wellFormed.linePathWellFormed wellFormed.parentAcyclic {F} presentations
  let freePresentations := generalCutOutputBranchPresentationFamily
    data wellFormed {F} true wholePresentations
  let freeSchedule := generalCutOutputSchedule data wellFormed {F} true
    (originalRankWholeCutSchedule data wellFormed {F} schedule)
  let one := actual_output_atomCount data wellFormed F G different exhaustive true
  let freeAtom := freeSchedule.atomAt (Fin.cast one.symm (0 : Fin 1))
  let freePresentation := freePresentations freeAtom
  let freeFixed : FixedBottomPhase d free := fun _ => boundary.1
  let mu := retainedFixedBottomKernel freeSchedule freePresentations epsilon freeFixed
  let H : Definition73AllEdgeRealAssociatedVariables d free → ℝ :=
    signedProfile data wellFormed F G different exhaustive presentations bond bondForm
      uniqueBond secondBond noEmpty freePresentation boundary epsilon Q
  have hH : Measurable H := measurable_signedProfile
    data wellFormed F G different exhaustive presentations bond bondForm uniqueBond
    secondBond noEmpty freePresentation boundary epsilon Q hQ
  have boundH (state : Definition73AllEdgeRealAssociatedVariables d free) : |H state| ≤ B :=
    abs_signedProfile_le data wellFormed F G different exhaustive presentations bond bondForm
      uniqueBond secondBond noEmpty freePresentation boundary epsilon Q hQ B bound state
  have hB : 0 ≤ B := (abs_nonneg (Q (0, 0))).trans (bound (0, 0))
  have bottomShape : ∀ edge : free.Edge, free.IsBottomEnd edge ↔
      edge = freePresentation.bottomEdgeAtSlot 0 ∨
        edge = freePresentation.bottomEdgeAtSlot 1 :=
    actual_output_bottom_shape data wellFormed F G exhaustive noEmpty true
      freeAtom freePresentation
  have fixedShape : ∀ edge : free.Edge, edge ∈ free.fixedEndEdges ↔
      edge = freePresentation.bottomEdgeAtSlot 0 :=
    OrientedTwoAtomFixedEnds.free_output_fixed_iff_bottom_zero
      data wellFormed F G different presentations 1 fixed_shape freeAtom
  let timeCenter := (((data.layers.atomLayer F).1 : ℝ) - 1 / 2) * (tau.1 : ℝ)
  have lower : timeCenter - (tau.1 : ℝ) / 2 =
      (((data.layers.atomLayer F).1 : ℝ) - 1) * (tau.1 : ℝ) := by
    dsimp only [timeCenter]
    ring
  have upper : timeCenter + (tau.1 : ℝ) / 2 =
      ((data.layers.atomLayer F).1 : ℝ) * (tau.1 : ℝ) := by
    dsimp only [timeCenter]
    ring
  have absoluteSupport (originalState : Definition73AllEdgeRealAssociatedVariables d data.incidence)
      (nonzero : ENNReal.ofReal |Q originalState| ≠ 0) :
      (∀ edge : data.incidence.Edge, ‖(originalState.1 edge).2‖ ≤ R) ∧
        originalState.2 ∈ definition73RealAssociatedTimeDomain data.layers tau := by
    apply support originalState
    intro zero
    exact nonzero (by simp only [zero, abs_zero, ENNReal.ofReal_zero])
  have supportH (state : Definition73AllEdgeRealAssociatedVariables d free)
      (nonzero : H state ≠ 0) :
      state.2 freeAtom ∈ Set.Icc
        (timeCenter - (tau.1 : ℝ) / 2) (timeCenter + (tau.1 : ℝ) / 2) ∧
      (state.1 (freePresentation.bottomEdgeAtSlot 0)).2 ∈ Metric.closedBall 0 R ∧
      (state.1 (freePresentation.bottomEdgeAtSlot 1)).2 ∈ Metric.closedBall 0 R := by
    obtain ⟨cutoff, _signedNonzero, absoluteNonzero⟩ := signedProfile_ne_zero_support
      data wellFormed F G different exhaustive presentations bond bondForm uniqueBond
      secondBond noEmpty freePresentation boundary epsilon Q hQ state nonzero
    obtain ⟨_outputG, _originalNonzero, _firstInput, _firstOutput, _lastRead,
        firstClock, _secondClock, domain, firstSpeed, secondSpeed, _selectedSpeed,
        _strictContact, _contactRadius⟩ :=
      exists_original_support_witness data wellFormed F G different exhaustive
        presentations slot bond bondForm uniqueBond firstBond secondBond hO
        noEmpty freeAtom boundary state epsilon tau R
        (fun originalState => ENNReal.ofReal |Q originalState|) hQ.abs.ennreal_ofReal
        absoluteSupport cutoff absoluteNonzero
    have window := (mem_definition73RealAssociatedTimeDomain_iff.mp domain).1 F
    rw [firstClock] at window
    refine ⟨?_, ?_, ?_⟩
    · rw [lower, upper]
      exact ⟨window.1.le, window.2.le⟩
    · simpa only [Metric.mem_closedBall, dist_zero_right] using firstSpeed
    · simpa only [Metric.mem_closedBall, dist_zero_right] using secondSpeed
  have low := ActualOneFixedTimeWindowBound.retainedFixedBottom_bound_of_original_time_support
    hd freeSchedule freePath freePresentations one bottomShape fixedShape he freeFixed
    H hH B timeCenter ((tau.1 : ℝ) / 2) R R hB
    (div_nonneg (NNReal.coe_nonneg tau.1) (by norm_num)) hR hR boundH supportH
  have windowVolume : volume (Set.Icc
      (timeCenter - (tau.1 : ℝ) / 2) (timeCenter + (tau.1 : ℝ) / 2)) =
      ENNReal.ofReal (tau.1 : ℝ) := by
    rw [Real.volume_Icc]
    congr 1
    ring
  have coefficient : ENNReal.ofReal B * ENNReal.ofReal (R + R) *
      volume (Set.Icc (timeCenter - (tau.1 : ℝ) / 2) (timeCenter + (tau.1 : ℝ) / 2)) *
      HardSphere.collisionSphereMeasure d Set.univ *
      volume (Metric.closedBall (0 : Velocity d) R) = K := by
    rw [windowVolume, show R + R = 2 * R by ring]
    dsimp only [K]
    ac_rfl
  have transported :=
    OutgoingOMixedSignedSource.integrable_iff_and_integral_eq_actualFree_profile
      data wellFormed F G different exhaustive presentations slot bond bondForm uniqueBond
      firstBond secondBond fixed_shape noEmpty schedule epsilon boundary Q hQ
  have originalIntegrable : Integrable Q originalSlice := transported.1.mpr low.2.1
  have originalAbsolute :
      (∫⁻ state, ENNReal.ofReal |Q state| ∂originalSlice) =
        ∫⁻ state, ENNReal.ofReal |H state| ∂mu := transported.2.2
  have originalFactor := OutgoingOMixedNormalization.associatedEpsilonFactor_eq_inv_pow
    d data wellFormed F G different exhaustive presentations bond bondForm uniqueBond
    secondBond fixed_shape noEmpty epsilon
  have freeFactor := ActualOneFixedBottomNormalization.associatedEpsilonFactor_eq_inv_pow
    (d := d) freeSchedule freePresentations one freePath bottomShape fixedShape epsilon
  have sameFactor : definition73AssociatedEpsilonFactor d free epsilon = factor :=
    freeFactor.trans originalFactor.symm
  have lowerBound : ENNReal.ofReal factor *
      (∫⁻ state, ENNReal.ofReal |Q state| ∂originalSlice) ≤ K := by
    rw [originalAbsolute, ← sameFactor]
    exact low.1.trans_eq coefficient
  have finiteBound : K ≠ ∞ := by
    have sphereFinite : HardSphere.collisionSphereMeasure d Set.univ ≠ ∞ :=
      measure_ne_top _ _
    have ballFinite : volume (Metric.closedBall (0 : Velocity d) R) ≠ ∞ :=
      measure_closedBall_lt_top.ne
    exact ENNReal.mul_ne_top
      (ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
        (ENNReal.mul_ne_top sphereFinite ballFinite)) ENNReal.ofReal_ne_top
  have positiveFactor : 0 < factor := zpow_pos he _
  refine ⟨originalIntegrable, lowerBound, ?_⟩
  change |factor * ∫ state, Q state ∂originalSlice| ≤ K.toReal
  calc
    _ ≤ (ENNReal.ofReal factor *
        (∫⁻ state, ENNReal.ofReal |Q state| ∂originalSlice)).toReal := by
      rw [abs_mul, abs_of_pos positiveFactor, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal positiveFactor.le]
      apply mul_le_mul_of_nonneg_left _ positiveFactor.le
      simpa only [Real.norm_eq_abs] using
        (norm_integral_le_lintegral_norm (μ := originalSlice) Q)
    _ ≤ K.toReal := ENNReal.toReal_mono finiteBound lowerBound

end

end Boltzmann.Molecule.OutgoingMixedCrudeSourceBound
