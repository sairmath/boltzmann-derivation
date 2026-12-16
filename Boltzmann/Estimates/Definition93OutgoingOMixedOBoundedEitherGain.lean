module

public import Boltzmann.Molecule.Definition93OutgoingOMixedOAlternativeGain
public import Boltzmann.Molecule.Definition93OutgoingOMixedODistinctLayerGain
public import Boltzmann.HardSphere.OriginalAlternativeLogCoefficient
public import Boltzmann.HardSphere.OriginalShortTimeLogCoefficient
public import Boltzmann.Estimates.ActualSupportLogPowers

/-!
# Uniform bounded O gain for either original mixed-boundary alternative

Locked arXiv:2408.07818v3, Proposition 9.3(1),
printed pages 78--79, with the fixed-threshold convention on printed page 14.
The original fixed labels are F.bottom0 and G.top1, the bond is F.top1=G.bottom0,
and both atoms have kind O. The source is the independent original raw-bottom
kernel after the native second-phase volume in the original three-bottom chart.

The two finite-coefficient estimates share the larger distinct-layer bound.
Only when the original signed integral is nonzero is one nonzero actual
cutoff-profile state selected. ONE original G witness then gives the two
boundary speed bounds, using the first-phase cutoff and the actual O top1
readback. These bounds are derived, not assumptions on arbitrary boundaries.
The existing three-term and short-window numerical bounds and coefficient
absorption give the unit-test logarithmic gain without a new analytic estimate.

For positive finite B, the SAME original test Q/B has unit bound and the
same nonzero support; scalar multiplication restores genuine original Q L1
and its signed integral. For B=0, Q is zero and no division is used. The
threshold depends only on d, original ellHi and tau, before varying B,
boundary phases, Q, upsilon or the arbitrary real velocity-support exponent.

Original mixed flags, all original coordinates, signed clocks and the
original epsilon factor remain unchanged. No source-law, endpoint-speed,
profile-L1, ambient-AE or every-physical-fiber premise is added. This is a
native-slice estimate, not unrestricted Delta or complete Proposition 9.3.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.OutgoingOMixedOBoundedEitherGain

open Classical MeasureTheory ProbabilityTheory
open RetainedFixedBottomDisintegration OutgoingOMixedBottomChart
open OutgoingOMixedCutoffProfile OutgoingOMixedSupportTransport OutgoingOMixedOriginalMiddleLift
open OrientedTwoAtomCutCarriers
open RawIncidence.OvSegment.GeneralCutOriginalFactors
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutOutputFactors
open GeneralCutOutputScheduleAlignment TerminalCutSchedule
open scoped ENNReal ProbabilityTheory

noncomputable section

/-- Either literal original paper condition yields original-slice L1 and
a finite-B coefficient-one logarithmic gain at a boundary-independent threshold. -/
theorem integrable_and_abs_normalizedIntegral_le_original_bounded_either_O_log
    {d : ℕ} (data : MoleculeData) (wellFormed : data.WellFormed)
    (F G : data.incidence.Atom) (different : F ≠ G)
    (exhaustive : ∀ atom : data.incidence.Atom, atom = F ∨ atom = G)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (bond : data.incidence.Edge)
    (bondForm : data.incidence.edgeForm bond = .bond)
    (uniqueBond : ∀ edge : data.incidence.Edge,
      data.incidence.edgeForm edge = .bond → edge = bond)
    (firstBond : (presentations F).topEdgeAtSlot 1 = bond)
    (secondBond : (presentations G).bottomEdgeAtSlot 0 = bond)
    (fixed_shape : ∀ edge : data.incidence.Edge,
      edge ∈ data.incidence.fixedEndEdges ↔
        edge = (presentations F).bottomEdgeAtSlot 0 ∨
        edge = (presentations G).topEdgeAtSlot 1)
    (noEmpty : ∀ edge : data.incidence.Edge, data.incidence.edgeForm edge ≠ .emptyEnd)
    (schedule : data.incidence.Definition73AtomLinearization)
    (hO : data.incidence.atomKind F = .O) (hOG : data.incidence.atomKind G = .O)
    (hd2 : 2 ≤ d) {epsilon : ℝ} (he : 0 < epsilon)
    (tau : PositiveLayerWidth)
    (hsmall :
      let T : ℝ := max 1 (data.layers.bounds.ellHi : ℝ) * (tau.1 : ℝ)
      let kappa : ℝ := 2 * max 1 T
      let q : ℝ := 1 + 1 / Real.log 2
      let Kbox : ℝ := (HardSphere.collisionSphereMeasure d Set.univ).toReal *
        ((2 : ℝ) ^ (d + 1) * (2 * kappa + 16 * kappa * q + 4 * (tau.1 : ℝ)) +
          4 * (tau.1 : ℝ) * (16 : ℝ) ^ (d - 1) +
          (tau.1 : ℝ) * (3 + T) * (2 * (3 + T)) ^ d)
      let Ktotal : ℝ := Kbox +
        (HardSphere.collisionSphereMeasure d Set.univ).toReal * (2 : ℝ) ^ (d + 1)
      epsilon ≤ Real.exp (-(max 1 Ktotal)))
    (upsilon : ℝ) (hupsilon : 0 < upsilon ∧ upsilon < 1 / 3)
    (boundary : PhasePoint d × PhasePoint d) (Cstar : ℝ)
    (Q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ)
    (hQ : Measurable Q) (B : ℝ) (hB : 0 ≤ B) (bound : ∀ state, |Q state| ≤ B)
    (support : ∀ originalState, Q originalState ≠ 0 →
      (∀ edge : data.incidence.Edge,
        ‖(originalState.1 edge).2‖ ≤ |Real.log epsilon| ^ Cstar) ∧
      originalState.2 ∈ definition73RealAssociatedTimeDomain data.layers tau)
    (paperCases : data.layers.atomLayer F ≠ data.layers.atomLayer G ∨
      ∀ originalState, Q originalState ≠ 0 →
        (epsilon ^ (1 - upsilon) ≤
          max ‖(originalState.1 ((presentations F).bottomEdgeAtSlot 0)).1 -
              (originalState.1 ((presentations G).topEdgeAtSlot 1)).1‖
            ‖(originalState.1 ((presentations F).bottomEdgeAtSlot 0)).2 -
              (originalState.1 ((presentations G).topEdgeAtSlot 1)).2‖ ∨
          epsilon ^ upsilon ≤ |originalState.2 F - originalState.2 G|)) :
    let chart := originalBottomTripleChart data wellFormed F G different exhaustive presentations
      bond bondForm uniqueBond secondBond noEmpty d
    let bottom := fun second : PhasePoint d => chart.symm (boundary.1, (second, boundary.2))
    let source := schedule.definition73RawBottomBoundaryKernel presentations epsilon ∘ₘ
      (volume : Measure (PhasePoint d)).map bottom
    Integrable Q source ∧
      |definition73AssociatedEpsilonFactor d data.incidence epsilon *
          ∫ originalState, Q originalState ∂source| ≤
        B * epsilon ^ upsilon *
          |Real.log epsilon| ^ (((d : ℝ) + 1) * max 0 Cstar + 2) := by
  let chart := originalBottomTripleChart data wellFormed F G different exhaustive presentations
    bond bondForm uniqueBond secondBond noEmpty d
  let bottom := fun second : PhasePoint d => chart.symm (boundary.1, (second, boundary.2))
  let source := schedule.definition73RawBottomBoundaryKernel presentations epsilon ∘ₘ
    (volume : Measure (PhasePoint d)).map bottom
  let factor := definition73AssociatedEpsilonFactor d data.incidence epsilon
  let z₁ := boundary.1
  let z₇ := boundary.2
  let L := |Real.log epsilon|
  let R := L ^ Cstar
  let T : ℝ := max 1 (data.layers.bounds.ellHi : ℝ) * (tau.1 : ℝ)
  let kappa : ℝ := 2 * max 1 T
  let sigma : ℝ≥0∞ := HardSphere.collisionSphereMeasure d Set.univ
  let q : ℝ := 1 + 1 / Real.log 2
  let Kbox : ℝ := sigma.toReal *
    ((2 : ℝ) ^ (d + 1) * (2 * kappa + 16 * kappa * q + 4 * (tau.1 : ℝ)) +
      4 * (tau.1 : ℝ) * (16 : ℝ) ^ (d - 1) +
      (tau.1 : ℝ) * (3 + T) * (2 * (3 + T)) ^ d)
  let Ktotal : ℝ := Kbox + sigma.toReal * (2 : ℝ) ^ (d + 1)
  let p : ℝ := ((d : ℝ) + 1) * max 0 Cstar
  change epsilon ≤ Real.exp (-(max 1 Ktotal)) at hsmall
  have heOne : epsilon ≤ 1 := hsmall.trans
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (zero_le_one.trans (le_max_left 1 Ktotal))))
  have log_le : Real.log epsilon ≤ -(max 1 Ktotal) :=
    (Real.log_le_iff_le_exp he).mpr hsmall
  have hLogOne : 1 ≤ |Real.log epsilon| :=
    (le_max_left 1 Ktotal).trans
      ((by linarith : max 1 Ktotal ≤ -Real.log epsilon).trans (neg_le_abs _))
  have hR : 0 ≤ R := Real.rpow_nonneg (abs_nonneg _) Cstar
  let V : ℝ≥0∞ := volume (Metric.closedBall (0 : Velocity d) R)
  let C : ℝ≥0∞ := 4 * ENNReal.ofReal (R + ‖z₇.2‖) *
    ENNReal.ofReal (2 * R) ^ (d - 1)
  let N : ℝ := 1 + L / Real.log 2
  let c : ℝ≥0∞ := ENNReal.ofReal (‖z₁.2‖ + R) * ENNReal.ofReal (1 : ℝ)
  let Khigh : ℝ≥0∞ := c *
    (2 * ENNReal.ofReal kappa * V + 4 * ENNReal.ofReal N * ENNReal.ofReal kappa * C +
      C * ENNReal.ofReal (tau.1 : ℝ)) * sigma
  let Khalf : ℝ≥0∞ := c *
    ENNReal.ofReal ((2 * R) * (8 * (R + ‖z₇.2‖)) ^ (d - 1)) *
    ENNReal.ofReal (tau.1 : ℝ) * sigma
  let Ksmall : ℝ := (1 : ℝ) * (3 + T) * (tau.1 : ℝ) * sigma.toReal *
    (volume (Metric.closedBall (0 : Velocity d) (3 + T))).toReal
  let Kshort : ℝ := (1 : ℝ) * (2 * R) * sigma.toReal * V.toReal
  have shortNonnegative : 0 ≤ Kshort := by
    dsimp only [Kshort]
    positivity
  have unitGain
      (P : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ)
      (hP : Measurable P) (unitBound : ∀ state, |P state| ≤ 1)
      (unitSupport : ∀ originalState, P originalState ≠ 0 →
        (∀ edge : data.incidence.Edge, ‖(originalState.1 edge).2‖ ≤ R) ∧
        originalState.2 ∈ definition73RealAssociatedTimeDomain data.layers tau)
      (unitCases : data.layers.atomLayer F ≠ data.layers.atomLayer G ∨
        ∀ originalState, P originalState ≠ 0 →
          (epsilon ^ (1 - upsilon) ≤
            max ‖(originalState.1 ((presentations F).bottomEdgeAtSlot 0)).1 -
                (originalState.1 ((presentations G).topEdgeAtSlot 1)).1‖
              ‖(originalState.1 ((presentations F).bottomEdgeAtSlot 0)).2 -
                (originalState.1 ((presentations G).topEdgeAtSlot 1)).2‖ ∨
            epsilon ^ upsilon ≤ |originalState.2 F - originalState.2 G|)) :
      Integrable P source ∧ |factor * ∫ state, P state ∂source| ≤
        epsilon ^ upsilon * L ^ (p + 2) := by
    have finiteGain : Integrable P source ∧ |factor * ∫ state, P state ∂source| ≤
        epsilon ^ upsilon * (Kshort + Khigh.toReal + Khalf.toReal + Ksmall) := by
      rcases unitCases with differentLayers | separated
      · exact OutgoingOMixedODistinctLayerGain.integrable_and_abs_normalizedIntegral_le_distinct_layers_O
          data wellFormed F G different exhaustive presentations bond bondForm uniqueBond
          firstBond secondBond fixed_shape noEmpty schedule hO hOG differentLayers hd2 he heOne tau
          upsilon hupsilon boundary P hP 1 R zero_le_one hR unitBound unitSupport
      · have gain := OutgoingOMixedOAlternativeGain.integrable_and_abs_normalizedIntegral_le_original_alternative_O
          data wellFormed F G different exhaustive presentations bond bondForm uniqueBond
          firstBond secondBond fixed_shape noEmpty schedule hO hOG hd2 he heOne tau
          upsilon hupsilon boundary P hP 1 R zero_le_one hR unitBound
          (fun state nonzero => ⟨(unitSupport state nonzero).1,
            (unitSupport state nonzero).2, separated state nonzero⟩)
        refine ⟨gain.1, gain.2.trans ?_⟩
        apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg he.le upsilon)
        change Khigh.toReal + Khalf.toReal + Ksmall ≤
          Kshort + Khigh.toReal + Khalf.toReal + Ksmall
        linarith only [shortNonnegative]
    refine ⟨finiteGain.1, ?_⟩
    by_cases zero : (∫ state, P state ∂source) = 0
    · rw [zero, mul_zero, abs_zero]
      exact mul_nonneg (Real.rpow_nonneg he.le upsilon)
        (Real.rpow_nonneg (abs_nonneg _) (p + 2))
    · let free := (generalCutOutputData data wellFormed {F} true).incidence
      let wholePresentations := generalCutOriginalBranchPresentationFamily
        wellFormed.linePathWellFormed wellFormed.parentAcyclic {F} presentations
      let freePresentations := generalCutOutputBranchPresentationFamily
        data wellFormed {F} true wholePresentations
      let freeSchedule := generalCutOutputSchedule data wellFormed {F} true
        (originalRankWholeCutSchedule data wellFormed {F} schedule)
      let one := actual_output_atomCount data wellFormed F G different exhaustive true
      let freeAtom := freeSchedule.atomAt (Fin.cast one.symm (0 : Fin 1))
      let freePresentation := freePresentations freeAtom
      let mu := retainedFixedBottomKernel freeSchedule freePresentations epsilon
        (fun _ : FixedBottomEdge free => boundary.1)
      let H : Definition73AllEdgeRealAssociatedVariables d free → ℝ :=
        signedProfile data wellFormed F G different exhaustive presentations
          bond bondForm uniqueBond secondBond noEmpty freePresentation boundary epsilon P
      have transport := OutgoingOMixedSignedSource.integrable_iff_and_integral_eq_actualFree_profile
        data wellFormed F G different exhaustive presentations 1 bond bondForm uniqueBond
        firstBond secondBond fixed_shape noEmpty schedule epsilon boundary P hP
      have signedIdentity : (∫ state, P state ∂source) = ∫ state, H state ∂mu :=
        transport.2.1
      have profileNonzero : (∫ state, H state ∂mu) ≠ 0 := by
        intro vanishes
        exact zero (signedIdentity.trans vanishes)
      obtain ⟨state, nonzero⟩ := exists_ne_zero_of_integral_ne_zero profileNonzero
      obtain ⟨cutoff, _signedNonzero, absoluteNonzero⟩ := signedProfile_ne_zero_support
        data wellFormed F G different exhaustive presentations bond bondForm uniqueBond secondBond
        noEmpty freePresentation boundary epsilon P hP state nonzero
      have absoluteSupport (original : Definition73AllEdgeRealAssociatedVariables d data.incidence)
          (absNonzero : ENNReal.ofReal |P original| ≠ 0) :
          (∀ edge : data.incidence.Edge, ‖(original.1 edge).2‖ ≤ R) ∧
            original.2 ∈ definition73RealAssociatedTimeDomain data.layers tau := by
        apply unitSupport original
        intro vanishes
        exact absNonzero (by simp only [vanishes, abs_zero, ENNReal.ofReal_zero])
      obtain ⟨outputG, originalNonzero, _incomingRead, _outputRead, lastRead,
          _firstClock, _secondClock, _domain, firstSpeedRead, _secondSpeed,
          _selectedSpeed, _strictContact, _contactRadius⟩ :=
        exists_original_support_witness data wellFormed F G different exhaustive
          presentations 1 bond bondForm uniqueBond firstBond secondBond hOG
          noEmpty freeAtom boundary state epsilon tau R
          (fun original => ENNReal.ofReal |P original|) hP.abs.ennreal_ofReal
          absoluteSupport cutoff absoluteNonzero
      let originalState := (presentations G).updateAllEdgePhaseTimeState
        (originalMiddleLift data wellFormed F G different exhaustive presentations
          bond bondForm uniqueBond secondBond noEmpty freePresentation boundary state) outputG
      have originalPNonzero : P originalState ≠ 0 := by
        intro vanishes
        apply originalNonzero
        change ENNReal.ofReal |P originalState| = 0
        exact (congrArg (fun value : ℝ => ENNReal.ofReal |value|) vanishes).trans
          (by simp only [abs_zero, ENNReal.ofReal_zero])
      have firstSpeed : ‖z₁.2‖ ≤ R := by
        change ‖boundary.1.2‖ ≤ R
        rw [← cutoff]
        exact firstSpeedRead
      have lastSpeed : ‖z₇.2‖ ≤ R := by
        have speed := (unitSupport originalState originalPNonzero).1
          ((presentations G).topEdgeAtSlot 1)
        change ‖(originalState.1 ((presentations G).topEdgeAtSlot 1)).2‖ ≤ R at speed
        rw [lastRead] at speed
        exact speed
      have coefficient :=
        HardSphere.OriginalAlternativeLogCoefficient.original_alternative_coefficient_toReal_le_log
          hd2 he hLogOne data.layers.bounds.ellHi (tau.1 : ℝ) Cstar
          (NNReal.coe_nonneg tau.1) z₁ z₇ firstSpeed lastSpeed
      change Khigh.toReal + Khalf.toReal + Ksmall ≤ Kbox * L ^ (p + 1) at coefficient
      have shortCoefficient :=
        HardSphere.OriginalShortTimeLogCoefficient.original_short_time_coefficient_le_log
          d epsilon Cstar hLogOne
      change Kshort ≤ (sigma.toReal * (2 : ℝ) ^ (d + 1)) * L ^ (p + 1) at shortCoefficient
      have totalCoefficient :
          Kshort + Khigh.toReal + Khalf.toReal + Ksmall ≤ Ktotal * L ^ (p + 1) := by
        calc
          _ = Kshort + (Khigh.toReal + Khalf.toReal + Ksmall) := by ring
          _ ≤ (sigma.toReal * (2 : ℝ) ^ (d + 1)) * L ^ (p + 1) +
              Kbox * L ^ (p + 1) := add_le_add shortCoefficient coefficient
          _ = Ktotal * L ^ (p + 1) := by dsimp only [Ktotal]; ring
      have absorbed := ActualSupportLogPowers.same_epsilon_factor_log_coefficient_absorption
        (d := 1) (B := epsilon ^ upsilon) (K := Ktotal) (p := p + 1)
        he (Real.rpow_nonneg he.le upsilon) hsmall
      have exponent : p + 1 + 1 = p + 2 := by ring
      have absorption : epsilon ^ upsilon * Ktotal * L ^ (p + 1) ≤
          epsilon ^ upsilon * L ^ (p + 2) := by
        simpa only [Nat.sub_self, pow_zero, inv_one, one_mul, exponent] using absorbed
      calc
        _ ≤ epsilon ^ upsilon * (Kshort + Khigh.toReal + Khalf.toReal + Ksmall) := finiteGain.2
        _ ≤ epsilon ^ upsilon * (Ktotal * L ^ (p + 1)) :=
          mul_le_mul_of_nonneg_left totalCoefficient (Real.rpow_nonneg he.le upsilon)
        _ = epsilon ^ upsilon * Ktotal * L ^ (p + 1) := (mul_assoc _ _ _).symm
        _ ≤ _ := absorption
  change Integrable Q source ∧
    |factor * ∫ state, Q state ∂source| ≤ B * epsilon ^ upsilon * L ^ (p + 2)
  by_cases zeroBound : B = 0
  · have zeroTest : Q = fun _ => 0 := by
      funext state
      have absolute : |Q state| ≤ 0 := by simpa only [zeroBound] using bound state
      exact abs_eq_zero.mp (le_antisymm absolute (abs_nonneg _))
    refine ⟨?_, ?_⟩
    · rw [zeroTest]
      exact integrable_zero _ ℝ source
    · simp only [zeroTest, integral_zero, mul_zero, abs_zero, zeroBound, zero_mul, le_refl]
  · have positiveBound : 0 < B := lt_of_le_of_ne hB (Ne.symm zeroBound)
    let unitTest := fun state : Definition73AllEdgeRealAssociatedVariables d data.incidence =>
      Q state / B
    have measurableUnit : Measurable unitTest := hQ.div_const B
    have unitBound : ∀ state, |unitTest state| ≤ 1 := by
      intro state
      change |Q state / B| ≤ 1
      rw [abs_div, abs_of_pos positiveBound]
      exact (div_le_one positiveBound).mpr (bound state)
    have originalNonzero (state : Definition73AllEdgeRealAssociatedVariables d data.incidence)
        (nonzero : unitTest state ≠ 0) : Q state ≠ 0 := by
      intro vanishes
      exact nonzero (by simp only [unitTest, vanishes, zero_div])
    have unitCases : data.layers.atomLayer F ≠ data.layers.atomLayer G ∨
        ∀ originalState, unitTest originalState ≠ 0 →
          (epsilon ^ (1 - upsilon) ≤
            max ‖(originalState.1 ((presentations F).bottomEdgeAtSlot 0)).1 -
                (originalState.1 ((presentations G).topEdgeAtSlot 1)).1‖
              ‖(originalState.1 ((presentations F).bottomEdgeAtSlot 0)).2 -
                (originalState.1 ((presentations G).topEdgeAtSlot 1)).2‖ ∨
            epsilon ^ upsilon ≤ |originalState.2 F - originalState.2 G|) := by
      rcases paperCases with differentLayers | separated
      · exact Or.inl differentLayers
      · exact Or.inr (fun state nonzero => separated state (originalNonzero state nonzero))
    have gain := unitGain unitTest measurableUnit unitBound
      (fun state nonzero => support state (originalNonzero state nonzero)) unitCases
    have testScaling : Q = fun state => unitTest state * B := by
      funext state
      exact (div_mul_cancel₀ (Q state) zeroBound).symm
    have integralScaling : (∫ state, Q state ∂source) =
        (∫ state, unitTest state ∂source) * B := by
      rw [testScaling]
      exact integral_mul_const B unitTest
    refine ⟨?_, ?_⟩
    · rw [testScaling]
      exact gain.1.mul_const B
    · calc
        |factor * ∫ state, Q state ∂source| =
            B * |factor * ∫ state, unitTest state ∂source| := by
          rw [integralScaling]
          have product : factor * ((∫ state, unitTest state ∂source) * B) =
              B * (factor * ∫ state, unitTest state ∂source) := by ring
          rw [product, abs_mul, abs_of_nonneg hB]
        _ ≤ B * (epsilon ^ upsilon * L ^ (p + 2)) :=
          mul_le_mul_of_nonneg_left gain.2 hB
        _ = B * epsilon ^ upsilon * L ^ (p + 2) := (mul_assoc _ _ _).symm

end

end Boltzmann.Molecule.OutgoingOMixedOBoundedEitherGain
