module

public import Boltzmann.Molecule.Definition93OutgoingOriginalCAlternativeGain
public import Boltzmann.Molecule.Definition92ActualOneFixedTimeWindowBound
public import Boltzmann.Molecule.Definition75ChronologicalTimeSector

/-!
# Actual outgoing all-bottom crude source bound

Locked arXiv:2408.07818v3, Proposition 9.3(3), printed83, using the
original source integration in (1), printed78--79. With both selected
ends fixed at F.bottom0/G.bottom1 and F.top(slot)=G.bottom0, the actual
G zero/unit-Dirac fiber gives a bounded profile on the actual F source.
One SAME-Q witness transports the original layer and bottom speed bounds.
The existing actual time-window theorem supplies the crude coefficient;
no far-end/time-gap alternative or atom-kind restriction is needed.
The exact original epsilon factor is retained. Source L1, the normalized
absolute lower integral and the signed bound are conclusions, not inputs.
This is this literal regular retained source, not physical Delta or all P9.3.

-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.OutgoingAllBottomCrudeSourceBound

open Classical MeasureTheory
open RetainedFixedBottomDisintegration OutgoingTwoAtomBottomCarriers
open OutgoingOriginalMiddleLift OutgoingOriginalCutoffProfile
open OutgoingOriginalSupportTransport OrientedTwoAtomCutCarriers
open OutgoingActualFreeFixedEnd
open RawIncidence.OvSegment.GeneralCutOriginalFactors
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutOutputCarriers MoleculeData.GeneralCutOutputFactors
open GeneralCutOutputScheduleAlignment TerminalCutSchedule
open scoped ENNReal

noncomputable section

/-- Every literal fixed-bottom tuple has the original normalized crude
bound, with raw L1 derived and no gained-case or fixed-speed premise. -/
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
        edge = (presentations G).bottomEdgeAtSlot 1)
    (noEmpty : ∀ edge : data.incidence.Edge, data.incidence.edgeForm edge ≠ .emptyEnd)
    (schedule : data.incidence.Definition73AtomLinearization)
    (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon)
    (tau : PositiveLayerWidth) (originalFixed : FixedBottomPhase d data.incidence)
    (Q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ)
    (hQ : Measurable Q) (B R : ℝ) (hR : 0 ≤ R)
    (bound : ∀ state, |Q state| ≤ B)
    (support : ∀ state, Q state ≠ 0 →
      (∀ edge : data.incidence.Edge, ‖(state.1 edge).2‖ ≤ R) ∧
        state.2 ∈ definition73RealAssociatedTimeDomain data.layers tau) :
    let source := retainedFixedBottomKernel schedule presentations epsilon originalFixed
    let factor := definition73AssociatedEpsilonFactor d data.incidence epsilon
    let K := (ENNReal.ofReal (2 * R) * ENNReal.ofReal B) *
      (HardSphere.collisionSphereMeasure d Set.univ *
        volume (Metric.closedBall (0 : Velocity d) R)) * ENNReal.ofReal (tau.1 : ℝ)
    Integrable Q source ∧
      ENNReal.ofReal factor * (∫⁻ state, ENNReal.ofReal |Q state| ∂source) ≤ K ∧
      |factor * ∫ state, Q state ∂source| ≤ K.toReal := by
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
  let first : FixedBottomEdge data.incidence :=
    ⟨⟨(presentations F).bottomEdgeAtSlot 0,
      fixedEnd_isBottomEnd data F G presentations fixed_shape _
        ((fixed_shape _).mpr (Or.inl rfl))⟩, (fixed_shape _).mpr (Or.inl rfl)⟩
  let freeFixed : FixedBottomPhase d free := fun _ => originalFixed first
  let mu := retainedFixedBottomKernel freeSchedule freePresentations epsilon freeFixed
  let H : Definition73AllEdgeRealAssociatedVariables d free → ℝ :=
    signedProfile (presentations F) (presentations G) freePresentation
      originalFixed first epsilon Q
  have hH : Measurable H := measurable_signedProfile (presentations F) (presentations G)
    freePresentation originalFixed first epsilon Q hQ
  have boundH (state : Definition73AllEdgeRealAssociatedVariables d free) : |H state| ≤ B :=
    abs_signedProfile_le (presentations F) (presentations G) freePresentation
      originalFixed first epsilon Q hQ B bound state
  have hB : 0 ≤ B := (abs_nonneg (Q (0, 0))).trans (bound (0, 0))
  have bottomShape : ∀ edge : free.Edge, free.IsBottomEnd edge ↔
      edge = freePresentation.bottomEdgeAtSlot 0 ∨
        edge = freePresentation.bottomEdgeAtSlot 1 :=
    actual_output_bottom_shape data wellFormed F G exhaustive noEmpty true
      freeAtom freePresentation
  have fixedShape : ∀ edge : free.Edge, edge ∈ free.fixedEndEdges ↔
      edge = freePresentation.bottomEdgeAtSlot 0 :=
    free_output_fixed_iff_bottom_zero data wellFormed F G different
      presentations fixed_shape freeAtom
  let center := (((data.layers.atomLayer F).1 : ℝ) - 1 / 2) * (tau.1 : ℝ)
  have lower : center - (tau.1 : ℝ) / 2 =
      (((data.layers.atomLayer F).1 : ℝ) - 1) * (tau.1 : ℝ) := by
    dsimp only [center]
    ring
  have upper : center + (tau.1 : ℝ) / 2 =
      ((data.layers.atomLayer F).1 : ℝ) * (tau.1 : ℝ) := by
    dsimp only [center]
    ring
  have absoluteSupport (state : Definition73AllEdgeRealAssociatedVariables d data.incidence)
      (nonzero : ENNReal.ofReal |Q state| ≠ 0) :
      (∀ edge : data.incidence.Edge, ‖(state.1 edge).2‖ ≤ R) ∧
        state.2 ∈ definition73RealAssociatedTimeDomain data.layers tau := by
    apply support state
    intro zero
    exact nonzero (by simp only [zero, abs_zero, ENNReal.ofReal_zero])
  have supportH (state : Definition73AllEdgeRealAssociatedVariables d free)
      (nonzero : H state ≠ 0) :
      state.2 freeAtom ∈ Set.Icc (center - (tau.1 : ℝ) / 2) (center + (tau.1 : ℝ) / 2) ∧
      (state.1 (freePresentation.bottomEdgeAtSlot 0)).2 ∈ Metric.closedBall 0 R ∧
      (state.1 (freePresentation.bottomEdgeAtSlot 1)).2 ∈ Metric.closedBall 0 R := by
    obtain ⟨cutoff, _signedNonzero, absoluteNonzero⟩ := signedProfile_ne_zero_support
      (presentations F) (presentations G) freePresentation originalFixed first epsilon
      Q hQ state nonzero
    obtain ⟨outputG, _originalNonzero, _firstInput, _firstOutput, _lastRead,
      firstClock, _secondClock, domain, firstSpeed, secondSpeed, _selectedSpeed,
      _strictContact, _contactRadius⟩ :=
      exists_original_support_witness data wellFormed F G different exhaustive
        presentations slot bond bondForm uniqueBond firstBond secondBond fixed_shape
        noEmpty freeAtom originalFixed state epsilon tau R
        (fun originalState => ENNReal.ofReal |Q originalState|) hQ.abs.ennreal_ofReal
        absoluteSupport cutoff absoluteNonzero
    have window := (mem_definition73RealAssociatedTimeDomain_iff.mp domain).1 F
    refine ⟨?_, ?_, ?_⟩
    · rw [lower, upper]
      rw [firstClock] at window
      exact ⟨window.1.le, window.2.le⟩
    · simpa only [Metric.mem_closedBall, dist_zero_right] using firstSpeed
    · simpa only [Metric.mem_closedBall, dist_zero_right] using secondSpeed
  have low := ActualOneFixedTimeWindowBound.retainedFixedBottom_bound_of_original_time_support
    hd freeSchedule freePath freePresentations one bottomShape fixedShape he freeFixed H hH
    B center ((tau.1 : ℝ) / 2) R R hB
    (div_nonneg (NNReal.coe_nonneg tau.1) (by norm_num)) hR hR boundH supportH
  have actualAE := signedProfile_ae_eq_actualFree data wellFormed F G different exhaustive
    presentations fixed_shape noEmpty schedule epsilon originalFixed Q hQ
  have transported := OutgoingOriginalSignedSource.integrable_iff_and_integral_eq_actualFree_rawG
    data wellFormed F G different exhaustive presentations slot bond bondForm uniqueBond
    firstBond secondBond fixed_shape noEmpty schedule epsilon originalFixed Q hQ
  have originalIntegrable :
      Integrable Q (retainedFixedBottomKernel schedule presentations epsilon originalFixed) :=
    transported.1.mpr (low.2.1.congr actualAE.1)
  have absoluteSource :
      (∫⁻ state, ENNReal.ofReal |Q state|
        ∂retainedFixedBottomKernel schedule presentations epsilon originalFixed) =
      ∫⁻ state, ENNReal.ofReal |H state| ∂mu := by
    exact (OutgoingOriginalActualFreeSource.lintegral_retainedOriginal_eq_actualFree_rawG
      data wellFormed F G different exhaustive presentations slot bond bondForm uniqueBond
      firstBond secondBond fixed_shape noEmpty schedule epsilon originalFixed hQ.abs.ennreal_ofReal).trans
        (lintegral_congr_ae actualAE.2).symm
  have originalFactor := OutgoingOriginalNormalization.associatedEpsilonFactor_eq_inv_pow
    d data wellFormed F G different exhaustive presentations bond bondForm uniqueBond
    secondBond fixed_shape noEmpty epsilon
  have freeFactor := ActualOneFixedBottomNormalization.associatedEpsilonFactor_eq_inv_pow
    (d := d) freeSchedule freePresentations one freePath bottomShape fixedShape epsilon
  have sameFactor : definition73AssociatedEpsilonFactor d free epsilon =
      definition73AssociatedEpsilonFactor d data.incidence epsilon :=
    freeFactor.trans originalFactor.symm
  let K := (ENNReal.ofReal (2 * R) * ENNReal.ofReal B) *
    (HardSphere.collisionSphereMeasure d Set.univ *
      volume (Metric.closedBall (0 : Velocity d) R)) * ENNReal.ofReal (tau.1 : ℝ)
  have windowVolume :
      volume (Set.Icc (center - (tau.1 : ℝ) / 2) (center + (tau.1 : ℝ) / 2)) =
      ENNReal.ofReal (tau.1 : ℝ) := by
    rw [Real.volume_Icc]
    congr 1
    ring
  have lowerBound :
      ENNReal.ofReal (definition73AssociatedEpsilonFactor d data.incidence epsilon) *
        (∫⁻ state, ENNReal.ofReal |Q state|
          ∂retainedFixedBottomKernel schedule presentations epsilon originalFixed) ≤ K := by
    rw [absoluteSource, ← sameFactor]
    apply low.1.trans_eq
    rw [windowVolume, ← two_mul R]
    dsimp only [K]
    ac_rfl
  have finiteBound : K ≠ ∞ :=
    ENNReal.mul_ne_top
      (ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
        (ENNReal.mul_ne_top (measure_ne_top _ _) measure_closedBall_lt_top.ne))
      ENNReal.ofReal_ne_top
  have positiveFactor : 0 < definition73AssociatedEpsilonFactor d data.incidence epsilon :=
    zpow_pos he _
  refine ⟨originalIntegrable, lowerBound, ?_⟩
  calc
    _ ≤ (ENNReal.ofReal (definition73AssociatedEpsilonFactor d data.incidence epsilon) *
        (∫⁻ state, ENNReal.ofReal |Q state|
          ∂retainedFixedBottomKernel schedule presentations epsilon originalFixed)).toReal := by
      rw [abs_mul, abs_of_pos positiveFactor, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal positiveFactor.le]
      apply mul_le_mul_of_nonneg_left _ positiveFactor.le
      simpa only [Real.norm_eq_abs] using
        (norm_integral_le_lintegral_norm
          (μ := retainedFixedBottomKernel schedule presentations epsilon originalFixed) Q)
    _ ≤ K.toReal := ENNReal.toReal_mono finiteBound lowerBound

end

end Boltzmann.Molecule.OutgoingAllBottomCrudeSourceBound
