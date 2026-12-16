module

public import Boltzmann.Molecule.Definition93OpposedCCJointBoundaryPhase
public import Boltzmann.Molecule.Definition93OpposedCCBoundaryReadback

/-!
# The original opposed C/C source with a joint fixed-boundary test



Locked arXiv:2408.07818v3, Proposition 9.3(2), Case 1, printed pages
79--80, (9.30)--(9.34). An arbitrary measurable joint test retains both
the original ALL-fixed tuple and the SAME complete original raw state.
The fixed flags are literally F.top0/G.bottom0. The existing native
fixed-pair chart is used with arguments G,F and then product swap; no
presentation, fixed designation or original signed clock is changed.

The source identity is the proved original whole-joint boundary formula.
Only its test's fixed-coordinate argument is replaced, using the exact
decoder readback at unequal clocks. The diagonal is discarded under
ordinary real time volume, not by restricting ambient AE to a contact
source. Both native perpendicular integrals, radius factors, inverse
time-gap and real velocity powers remain unchanged. No finite-test,
measurable-profile, alignment or source-law premise is supplied. This is
an integrated joint-test identity, not an every-fixed conditional law.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.OpposedCCBoundaryWeightedTest

open MeasureTheory FixedTopContactSurface OpposedCCJointPairSource
open SlotZeroOutputJoint SerialOutputBoundaryChart HardSphere.ActualOutputNormal
open scoped ENNReal

noncomputable section

/-- The SAME original ALL-fixed/raw-state joint test under the actual
scheduled source, with literal boundary coordinates in the native formula. -/
theorem lintegral_joint_fixed_boundary_test
    {d : ℕ} (data : MoleculeData) (wellFormed : data.WellFormed)
    (F G : data.incidence.Atom) (different : F ≠ G)
    (exhaustive : ∀ atom : data.incidence.Atom, atom = F ∨ atom = G)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (bond : data.incidence.Edge)
    (bondForm : data.incidence.edgeForm bond = .bond)
    (uniqueBond : ∀ edge : data.incidence.Edge,
      data.incidence.edgeForm edge = .bond → edge = bond)
    (firstBond : (presentations F).bottomEdgeAtSlot 0 = bond)
    (secondBond : (presentations G).topEdgeAtSlot 0 = bond)
    (fixed_shape : ∀ edge : data.incidence.Edge,
      edge ∈ data.incidence.fixedEndEdges ↔
        edge = (presentations F).topEdgeAtSlot 0 ∨
        edge = (presentations G).bottomEdgeAtSlot 0)
    (noEmpty : ∀ edge : data.incidence.Edge, data.incidence.edgeForm edge ≠ .emptyEnd)
    (schedule : data.incidence.Definition73AtomLinearization)
    (hCF : data.incidence.atomKind F = .C) (hCG : data.incidence.atomKind G = .C)
    (hd : 2 ≤ d) {epsilon : ℝ} (he : 0 < epsilon)
    (omega0 : HardSphere.CollisionNormal d)
    {H : Definition73FixedPhaseConfiguration d data.incidence ×
      Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞}
    (hH : Measurable H) :
    let reversedShape := fun edge => (fixed_shape edge).trans or_comm
    let chart := (OrientedOriginalFixedPairVolume.fixedPairChart
      data wellFormed G F presentations 0 reversedShape d).trans
        (MeasurableEquiv.prodComm :
          (PhasePoint d × PhasePoint d) ≃ᵐ (PhasePoint d × PhasePoint d))
    (∫⁻ state, H (definition73RestrictFixedPhase d data.incidence state.1, state)
      ∂schedule.definition73ScheduledRegularJointMeasure presentations epsilon) =
    ∫⁻ anchor : PhasePoint d, ∫⁻ boundary : PhasePoint d,
      ENNReal.ofReal (epsilon ^ (d - 1)) * ENNReal.ofReal (epsilon ^ (d - 1)) *
        ∫⁻ timeF : ℝ, ∫⁻ timeG : ℝ,
          let yF := recoverFirstOutput timeF timeG anchor boundary.2 boundary.1
          (ENNReal.ofReal (|timeG - timeF| ^ d))⁻¹ *
            (ENNReal.ofReal (‖yF - anchor.2‖ ^ (-((d : ℝ) - 2))) *
              ENNReal.ofReal (‖boundary.2 - yF‖ ^ (-((d : ℝ) - 2))) *
                ∫⁻ wF : (Submodule.span ℝ
                    {(outputNormal omega0 anchor.2 yF : Velocity d)})ᗮ,
                  let jointF := outputJoint epsilon anchor timeF
                    (outputNormal omega0 anchor.2 yF) (yF + (wF : Velocity d)) yF
                  ∫⁻ wG : (Submodule.span ℝ
                      {(outputNormal omega0 yF boundary.2 : Velocity d)})ᗮ,
                    H (chart.symm (anchor, boundary),
                      terminalPairDecoder data wellFormed F G different exhaustive
                        presentations bond bondForm uniqueBond secondBond noEmpty schedule
                        (jointF, outputJoint epsilon jointF.2.1.1 timeG
                          (outputNormal omega0 yF boundary.2)
                          (boundary.2 + (wG : Velocity d)) boundary.2))) := by
  let reversedShape := fun edge => (fixed_shape edge).trans or_comm
  let chart := (OrientedOriginalFixedPairVolume.fixedPairChart
    data wellFormed G F presentations 0 reversedShape d).trans
      (MeasurableEquiv.prodComm :
        (PhasePoint d × PhasePoint d) ≃ᵐ (PhasePoint d × PhasePoint d))
  let test : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞ :=
    fun state => H (definition73RestrictFixedPhase d data.incidence state.1, state)
  have readerMeasurable : Measurable (fun state :
      Definition73AllEdgeRealAssociatedVariables d data.incidence =>
      definition73RestrictFixedPhase d data.incidence state.1) :=
    (measurable_definition73RestrictFixedPhase d data.incidence).comp measurable_fst
  have htest : Measurable test := hH.comp (readerMeasurable.prodMk measurable_id)
  have source := OpposedCCJointBoundaryPhase.lintegral_joint_eq_boundary_phase
    data wellFormed F G different exhaustive presentations bond bondForm uniqueBond
    firstBond secondBond noEmpty schedule hCF hCG hd he omega0 htest
  refine source.trans ?_
  apply lintegral_congr
  intro anchor
  apply lintegral_congr
  intro boundary
  congr 1
  apply lintegral_congr
  intro timeF
  apply lintegral_congr_ae
  filter_upwards [(volume : Measure ℝ).ae_ne timeF] with timeG differentTimes
  dsimp only
  apply congrArg (fun value : ℝ≥0∞ =>
    (ENNReal.ofReal (|timeG - timeF| ^ d))⁻¹ * value)
  apply congrArg (fun value : ℝ≥0∞ =>
    (ENNReal.ofReal (‖recoverFirstOutput timeF timeG anchor boundary.2 boundary.1 -
        anchor.2‖ ^ (-((d : ℝ) - 2))) *
      ENNReal.ofReal (‖boundary.2 -
        recoverFirstOutput timeF timeG anchor boundary.2 boundary.1‖ ^
          (-((d : ℝ) - 2))) * value))
  apply lintegral_congr
  intro wF
  apply lintegral_congr
  intro wG
  let yF := recoverFirstOutput timeF timeG anchor boundary.2 boundary.1
  let jointF := outputJoint epsilon anchor timeF
    (outputNormal omega0 anchor.2 yF) (yF + (wF : Velocity d)) yF
  let jointG := outputJoint epsilon jointF.2.1.1 timeG
    (outputNormal omega0 yF boundary.2) (boundary.2 + (wG : Velocity d)) boundary.2
  let state := terminalPairDecoder data wellFormed F G different exhaustive
    presentations bond bondForm uniqueBond secondBond noEmpty schedule (jointF, jointG)
  change H (definition73RestrictFixedPhase d data.incidence state.1, state) =
    H (chart.symm (anchor, boundary), state)
  have reads := OpposedCCBoundaryReadback.terminalPairDecoder_restrictFixed_eq_boundary
    data wellFormed F G different exhaustive presentations bond bondForm uniqueBond
    firstBond secondBond fixed_shape noEmpty schedule epsilon timeF timeG
    differentTimes.symm anchor boundary.2 boundary.1
    (outputNormal omega0 anchor.2 yF) (outputNormal omega0 yF boundary.2)
    (yF + (wF : Velocity d)) (boundary.2 + (wG : Velocity d))
  exact congrArg (fun fixed => H (fixed, state)) reads.2

end

end Boltzmann.Molecule.OpposedCCBoundaryWeightedTest
