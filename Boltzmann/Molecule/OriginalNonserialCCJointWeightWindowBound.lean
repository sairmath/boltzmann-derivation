module

public import Boltzmann.Molecule.OriginalNonserialCCJointParameterSource
public import Boltzmann.Molecule.OriginalNonserialCCWindowFluxSupport
public import Boltzmann.Molecule.OriginalNonserialCCActualSupport
public import Boltzmann.Molecule.Cutting.Good
public import Boltzmann.HardSphere.NativeScalarFluxWindow

/-!
# The actual original nonserial joint weight has bounded clock support


Locked arXiv:2408.07818v3, Proposition 9.3(2), printed pages 78--82,
(9.23) and (9.43)--(9.45). A nonzero value of the SAME decoded raw
branch test supplies both original closed layer windows, both scalar
flux cutoffs, and both actual relative-speed lower bounds. Pointwise
domination is proved before either scalar integral is taken.

The strict-positive/nonpositive raw branch indicator is retained inside
the test. The actual two scalar fluxes contribute (ofReal (2R))^4, and
the two reciprocal speeds contribute (ofReal gamma⁻¹)^2. The bound is
valid for every real R, without measurable-test, finite-profile, atom-kind,
dimension, small-epsilon or transformed-support assumptions. It is a
pointwise weight estimate, not a source or physical conditional identity.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.OriginalNonserialCCJointWeightWindowBound

open MeasureTheory HardSphere NativePositionResidualReadback NativeTerminalPositionMap
open NativeTerminalPositionJointInverse NativeTwoPartnerFixedFrameSource
open OriginalNonserialCCJointParameterSource OriginalNonserialCCRawHemispherePartition
open OpposedCCJointPairSource NativeScalarFluxWindow
open scoped ENNReal

noncomputable section

private theorem lintegral_two_flux_envelope_le
    (R : ℝ) (C : ℝ≥0∞) (f : ℝ → ℝ → ℝ≥0∞)
    (bound : ∀ a b, f a b ≤
      C * ({a : ℝ | |a| ≤ 2 * R}).indicator (fun a => ENNReal.ofReal a) a *
        ({b : ℝ | |b| ≤ 2 * R}).indicator (fun b => ENNReal.ofReal b) b) :
    (∫⁻ a : ℝ, ∫⁻ b : ℝ, f a b) ≤ C * ENNReal.ofReal (2 * R) ^ 4 := by
  let window : Set ℝ := {a | |a| ≤ 2 * R}
  let flux := window.indicator (fun a : ℝ => ENNReal.ofReal a)
  let I := ∫⁻ a : ℝ, flux a
  let U := ENNReal.ofReal (2 * R)
  have measurableWindow : MeasurableSet window :=
    measurableSet_le measurable_id.abs measurable_const
  have measurableFlux : Measurable flux :=
    measurable_id.ennreal_ofReal.indicator measurableWindow
  have measurableScaledFlux : Measurable (fun a : ℝ => C * flux a) :=
    measurable_const.mul measurableFlux
  have scalarBound : I ≤ U ^ 2 := by
    rw [show I = ∫⁻ a : ℝ in window, ENNReal.ofReal a from
      lintegral_indicator measurableWindow _]
    exact lintegral_ofReal_on_abs_window_le_square R
  calc
    _ ≤ ∫⁻ a : ℝ, ∫⁻ b : ℝ, C * flux a * flux b := by
      apply lintegral_mono
      intro a
      exact lintegral_mono (bound a)
    _ = ∫⁻ a : ℝ, (C * flux a) * I := by
      apply lintegral_congr
      intro a
      exact lintegral_const_mul (C * flux a) measurableFlux
    _ = (C * I) * I := by
      rw [lintegral_mul_const I measurableScaledFlux,
        lintegral_const_mul C measurableFlux]
    _ ≤ (C * U ^ 2) * U ^ 2 :=
      mul_le_mul' (mul_le_mul' le_rfl scalarBound) scalarBound
    _ = C * U ^ 4 := by rw [mul_assoc, ← pow_add]

/-- The actual parameter weight is bounded by the two original clock
windows and the exact two-speed/two-flux coefficient. All cutoffs are
derived from the SAME original raw test; no measurability is required. -/
theorem parameterWeight_le_original_clock_window
    {d : ℕ} (data : MoleculeData) (wellFormed : data.WellFormed)
    (F G : data.incidence.Atom) (different : F ≠ G)
    (exhaustive : ∀ atom : data.incidence.Atom, atom = F ∨ atom = G)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (bond : data.incidence.Edge)
    (bondForm : data.incidence.edgeForm bond = .bond)
    (uniqueBond : ∀ edge : data.incidence.Edge,
      data.incidence.edgeForm edge = .bond → edge = bond)
    (firstBond : (presentations F).bottomEdgeAtSlot 1 = bond)
    (secondBond : (presentations G).topEdgeAtSlot 0 = bond)
    (fixed_shape : ∀ edge : data.incidence.Edge,
      edge ∈ data.incidence.fixedEndEdges ↔
        edge = (presentations F).topEdgeAtSlot 0 ∨
        edge = (presentations G).bottomEdgeAtSlot 1)
    (noEmpty : ∀ edge : data.incidence.Edge, data.incidence.edgeForm edge ≠ .emptyEnd)
    (schedule : data.incidence.Definition73AtomLinearization)
    {epsilon : ℝ} (he : 0 < epsilon) (R : ℝ) (tau : PositiveLayerWidth)
    (Q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞)
    (bound : ∀ state, Q state ≤ 1)
    (support : ∀ state, Q state ≠ 0 →
      state.2 ∈ definition73RealAssociatedTimeDomain data.layers tau ∧
      (∀ edge : data.incidence.Edge, ‖(state.1 edge).2‖ ≤ R) ∧
      epsilon ^ RawIncidence.upsilon d ≤ |state.2 F - state.2 G| ∧
      (∀ (atom : data.incidence.Atom) (edge edge' : data.incidence.Edge),
        edge ≠ edge' →
        (∃ side, data.incidence.EdgeAtAtomOnSide atom side edge) →
        (∃ side, data.incidence.EdgeAtAtomOnSide atom side edge') →
        epsilon ^ RawIncidence.upsilon d ≤ ‖(state.1 edge).2 - (state.1 edge').2‖))
    (n0 : CollisionNormal d) (choice : Bool × Bool) :
    let refF := if choice.1 then collisionNormalNeg n0 else n0
    let refG := if choice.2 then collisionNormalNeg n0 else n0
    let branch := rawHemisphereBranch data F G presentations bond n0 choice
    let J := fun joints => branch.indicator Q
      (terminalPairDecoder data wellFormed F G different exhaustive presentations
        bond bondForm uniqueBond secondBond noEmpty schedule joints)
    let gamma := epsilon ^ RawIncidence.upsilon d
    let clockWindow : Set (ℝ × ℝ) := {times |
      times.1 ∈ Set.Icc
        ((((data.layers.atomLayer F).1 : ℝ) - 1) * (tau.1 : ℝ))
        (((data.layers.atomLayer F).1 : ℝ) * (tau.1 : ℝ)) ∧
      times.2 ∈ Set.Icc
        ((((data.layers.atomLayer G).1 : ℝ) - 1) * (tau.1 : ℝ))
        (((data.layers.atomLayer G).1 : ℝ) * (tau.1 : ℝ))}
    ∀ (p : Parameters refF refG) (v : Velocity d),
      parameterWeight epsilon n0 refF refG J (p, v) ≤
        clockWindow.indicator (fun _ =>
          ENNReal.ofReal (gamma⁻¹) ^ 2 * ENNReal.ofReal (2 * R) ^ 4) p.2.1 := by
  classical
  let refF := if choice.1 then collisionNormalNeg n0 else n0
  let refG := if choice.2 then collisionNormalNeg n0 else n0
  let branch := rawHemisphereBranch data F G presentations bond n0 choice
  let decode := terminalPairDecoder data wellFormed F G different exhaustive presentations
    bond bondForm uniqueBond secondBond noEmpty schedule (d := d)
  let J := fun joints => branch.indicator Q (decode joints)
  let gamma := epsilon ^ RawIncidence.upsilon d
  let clockWindow : Set (ℝ × ℝ) := {times |
    times.1 ∈ Set.Icc
      ((((data.layers.atomLayer F).1 : ℝ) - 1) * (tau.1 : ℝ))
      (((data.layers.atomLayer F).1 : ℝ) * (tau.1 : ℝ)) ∧
    times.2 ∈ Set.Icc
      ((((data.layers.atomLayer G).1 : ℝ) - 1) * (tau.1 : ℝ))
      (((data.layers.atomLayer G).1 : ℝ) * (tau.1 : ℝ))}
  change ∀ (p : Parameters refF refG) (v : Velocity d),
    parameterWeight epsilon n0 refF refG J (p, v) ≤
      clockWindow.indicator (fun _ =>
        ENNReal.ofReal (gamma⁻¹) ^ 2 * ENNReal.ofReal (2 * R) ^ 4) p.2.1
  intro p v
  let inputs : ℝ → ℝ → FixedFrameParameters refF refG := fun a b =>
    (p.1, p.2.1, (v - p.1.2, p.2.2.1 - v), p.2.2.2, (a, b))
  let joints := fun a b : ℝ => fixedFrameJoints epsilon n0 refF refG (inputs a b)
  let f := fun a b : ℝ => J (joints a b)
  let coefficient := ENNReal.ofReal (‖v - p.1.2‖⁻¹) *
    ENNReal.ofReal (‖p.2.2.1 - v‖⁻¹)
  let C := ENNReal.ofReal (gamma⁻¹) ^ 2
  have gammaPositive : 0 < gamma := Real.rpow_pos_of_pos he _
  have coefficientFinite : coefficient ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  have bounded (a b : ℝ) : f a b ≤ 1 := by
    change branch.indicator Q (decode (joints a b)) ≤ 1
    by_cases member : decode (joints a b) ∈ branch
    · rw [Set.indicator_of_mem member]
      exact bound _
    · rw [Set.indicator_of_notMem member]
      exact bot_le
  have supported (a b : ℝ) (nonzero : f a b ≠ 0) :
      p.2.1 ∈ clockWindow ∧ |a| ≤ 2 * R ∧ |b| ≤ 2 * R ∧
        gamma ≤ ‖v - p.1.2‖ ∧ gamma ≤ ‖p.2.2.1 - v‖ := by
    let state := decode (joints a b)
    have member : state ∈ branch := by
      by_contra outside
      exact nonzero (Set.indicator_of_notMem outside Q)
    have nonzeroQ : Q state ≠ 0 := by
      change branch.indicator Q state ≠ 0 at nonzero
      simpa only [Set.indicator_of_mem member] using nonzero
    have windows :=
      OriginalNonserialCCWindowFluxSupport.original_support_implies_fixed_frame_windows_and_flux_bounds
        data wellFormed F G different exhaustive presentations bond bondForm uniqueBond
        firstBond secondBond noEmpty schedule epsilon R tau Q
        (fun originalState h => ⟨(support originalState h).1, (support originalState h).2.1⟩)
        n0 refF refG (inputs a b) nonzeroQ
    let omegaF := frameNormal n0 refF (v - p.1.2) p.2.2.2.1
    let omegaG := frameNormal n0 refG (p.2.2.1 - v) p.2.2.2.2
    have gaps :=
      OriginalNonserialCCActualSupport.original_support_implies_clock_and_partner_velocity_gaps
        data wellFormed F G different exhaustive presentations bond bondForm uniqueBond
        firstBond secondBond fixed_shape noEmpty schedule he (RawIncidence.upsilon d) Q
        (fun originalState h => (support originalState h).2.2)
        p.1 p.2.1.1 p.2.1.2 omegaF omegaG a b (v - p.1.2) (p.2.2.1 - v) nonzeroQ
    have boundaryReads := two_outputJoint_partner_boundary_readback n0 refF refG
      epsilon p.2.1.1 p.2.1.2 p.1 v p.2.2.1 p.2.2.2.1 p.2.2.2.2 a b
    have sharedRead : (joints a b).1.2.1.2.2 = v := boundaryReads.1
    have terminalRead : (joints a b).2.2.1.2.2 = p.2.2.1 :=
      congrArg (fun phase : PhasePoint d => phase.2) boundaryReads.2
    have firstGap : gamma ≤ ‖(joints a b).1.2.1.2.2 - p.1.2‖ := gaps.2.1
    have secondGap : gamma ≤ ‖(joints a b).2.2.1.2.2 - (joints a b).1.2.1.2.2‖ :=
      gaps.2.2.1
    rw [sharedRead] at firstGap
    rw [sharedRead, terminalRead] at secondGap
    exact ⟨⟨windows.1, windows.2.1⟩, windows.2.2.1, windows.2.2.2, firstGap, secondGap⟩
  have weightEq : parameterWeight epsilon n0 refF refG J (p, v) =
      ∫⁻ a : ℝ, ∫⁻ b : ℝ,
        coefficient * (ENNReal.ofReal a * ENNReal.ofReal b * f a b) := by
    change coefficient * (∫⁻ a : ℝ, ∫⁻ b : ℝ,
      ENNReal.ofReal a * ENNReal.ofReal b * f a b) = _
    simp_rw [lintegral_const_mul' coefficient _ coefficientFinite]
  by_cases inWindow : p.2.1 ∈ clockWindow
  · rw [Set.indicator_of_mem inWindow, weightEq]
    apply lintegral_two_flux_envelope_le R C
    intro a b
    by_cases zero : f a b = 0
    · simpa only [zero, mul_zero] using
        (show (0 : ℝ≥0∞) ≤ C * ({a : ℝ | |a| ≤ 2 * R}).indicator (fun a => ENNReal.ofReal a) a *
          ({b : ℝ | |b| ≤ 2 * R}).indicator (fun b => ENNReal.ofReal b) b from bot_le)
    · have cutoffs := supported a b zero
      have firstMember : a ∈ {a : ℝ | |a| ≤ 2 * R} := cutoffs.2.1
      have secondMember : b ∈ {b : ℝ | |b| ≤ 2 * R} := cutoffs.2.2.1
      rw [Set.indicator_of_mem firstMember, Set.indicator_of_mem secondMember]
      have coefficientBound : coefficient ≤ C := by
        change ENNReal.ofReal (‖v - p.1.2‖⁻¹) *
          ENNReal.ofReal (‖p.2.2.1 - v‖⁻¹) ≤ ENNReal.ofReal (gamma⁻¹) ^ 2
        rw [pow_two]
        exact mul_le_mul'
          (ENNReal.ofReal_le_ofReal (inv_anti₀ gammaPositive cutoffs.2.2.2.1))
          (ENNReal.ofReal_le_ofReal (inv_anti₀ gammaPositive cutoffs.2.2.2.2))
      calc
        _ ≤ C * (ENNReal.ofReal a * ENNReal.ofReal b * 1) :=
          mul_le_mul' coefficientBound (mul_le_mul' le_rfl (bounded a b))
        _ = _ := by simp only [mul_one, mul_assoc]
  · have zero (a b : ℝ) : f a b = 0 := by
      by_contra nonzero
      exact inWindow (supported a b nonzero).1
    have zeroWeight : parameterWeight epsilon n0 refF refG J (p, v) = 0 := by
      rw [weightEq]
      simp only [zero, mul_zero, lintegral_zero]
    rw [Set.indicator_of_notMem inWindow]
    exact zeroWeight.le

end

end Boltzmann.Molecule.OriginalNonserialCCJointWeightWindowBound
