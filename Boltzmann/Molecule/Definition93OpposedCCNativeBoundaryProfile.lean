module

public import Boltzmann.Molecule.Definition73SerialBoundaryProfileMeasurable
public import Boltzmann.Molecule.Definition93OpposedCCJointPairSource
public import Boltzmann.Molecule.Definition93OrientedOriginalFixedPairVolume

/-!
# The actual opposed C/C profile on the original native fixed boundary



Locked arXiv:2408.07818v3, Proposition 9.3(2), Case 1, printed pages
79--80, (9.33)--(9.34). The ordered boundary consists of the original
F.top0 anchor and G.bottom0 final phase. The displayed profile retains
both radius factors, both signed clocks, the native inverse time-gap
Jacobian, both real inverse velocity powers, and both intrinsic native
perpendicular integrals of the SAME complete original raw-state test.

The native ALL-fixed version uses the existing literal fixed-pair chart
at G,F, top slot zero, followed by product swap. No presentation or fixed
flag is changed. Measurability is derived from the actual terminal
decoder and the proved passive-parameter serial profile theorem.

These definitions are total on the clock diagonal and allow infinite
profiles. No diagonal recovery, source or marginal identity, RN formula,
finite-profile assumption, positivity or every-fixed physical law is
asserted here. In particular, this file inserts no associated epsilon
normalization: both unnormalized surface-radius factors are retained.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.OpposedCCNativeBoundaryProfile

open MeasureTheory FixedTopContactSurface OpposedCCJointPairSource
open SlotZeroOutputJoint SerialOutputBoundaryChart HardSphere.ActualOutputNormal
open scoped ENNReal

noncomputable section

variable {d : ℕ} (data : MoleculeData) (wellFormed : data.WellFormed)
  (F G : data.incidence.Atom) (different : F ≠ G)
  (exhaustive : ∀ atom : data.incidence.Atom, atom = F ∨ atom = G)
  (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
  (bond : data.incidence.Edge)
  (bondForm : data.incidence.edgeForm bond = .bond)
  (uniqueBond : ∀ edge : data.incidence.Edge,
    data.incidence.edgeForm edge = .bond → edge = bond)
  (secondBond : (presentations G).topEdgeAtSlot 0 = bond)
  (fixed_shape : ∀ edge : data.incidence.Edge,
    edge ∈ data.incidence.fixedEndEdges ↔
      edge = (presentations F).topEdgeAtSlot 0 ∨
      edge = (presentations G).bottomEdgeAtSlot 0)
  (noEmpty : ∀ edge : data.incidence.Edge, data.incidence.edgeForm edge ≠ .emptyEnd)
  (schedule : data.incidence.Definition73AtomLinearization)

/-- The literal unnormalized native profile in ordered first-anchor and
final-phase coordinates, retaining the actual complete original decoder. -/
def orderedBoundaryDensity (epsilon : ℝ) (omega0 : HardSphere.CollisionNormal d)
    (Q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞)
    (boundaryPair : PhasePoint d × PhasePoint d) : ℝ≥0∞ :=
  let anchor := boundaryPair.1
  let boundary := boundaryPair.2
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
                Q (terminalPairDecoder data wellFormed F G different exhaustive
                  presentations bond bondForm uniqueBond secondBond noEmpty schedule
                  (jointF, outputJoint epsilon jointF.2.1.1 timeG
                    (outputNormal omega0 yF boundary.2)
                    (boundary.2 + (wG : Velocity d)) boundary.2)))

/-- The same profile on the ORIGINAL ALL-fixed carrier F.top0/G.bottom0.
The existing boundary chart is reordered without modifying fixed flags. -/
def nativeBoundaryDensity (epsilon : ℝ) (omega0 : HardSphere.CollisionNormal d)
    (Q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞)
    (fixed : Definition73FixedPhaseConfiguration d data.incidence) : ℝ≥0∞ :=
  let reversedShape := fun edge => (fixed_shape edge).trans or_comm
  let chart := (OrientedOriginalFixedPairVolume.fixedPairChart
    data wellFormed G F presentations 0 reversedShape d).trans
      (MeasurableEquiv.prodComm :
        (PhasePoint d × PhasePoint d) ≃ᵐ (PhasePoint d × PhasePoint d))
  orderedBoundaryDensity data wellFormed F G different exhaustive presentations bond
    bondForm uniqueBond secondBond noEmpty schedule epsilon omega0 Q (chart fixed)

/-- Joint ordered-boundary and native ALL-fixed measurability follow from
the actual complete decoder and two ordinary signed-time integrations.
The test and all resulting profiles may be infinite. -/
theorem measurable_boundary_densities (epsilon : ℝ)
    (omega0 : HardSphere.CollisionNormal d)
    {Q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞}
    (hQ : Measurable Q) :
    Measurable (orderedBoundaryDensity data wellFormed F G different exhaustive presentations
      bond bondForm uniqueBond secondBond noEmpty schedule epsilon omega0 Q) ∧
    Measurable (nativeBoundaryDensity data wellFormed F G different exhaustive presentations
      bond bondForm uniqueBond secondBond fixed_shape noEmpty schedule epsilon omega0 Q) := by
  have decodedTest := hQ.comp (measurable_terminalPairDecoder data wellFormed F G different
    exhaustive presentations bond bondForm uniqueBond secondBond noEmpty schedule)
  let jointTest : PhasePoint d × (ContactJoint d × ContactJoint d) → ℝ≥0∞ := fun p =>
    Q (terminalPairDecoder data wellFormed F G different exhaustive presentations
      bond bondForm uniqueBond secondBond noEmpty schedule p.2)
  have jointTestMeasurable : Measurable jointTest := decodedTest.comp measurable_snd
  have profile := SerialBoundaryProfileMeasurable.measurable_serial_boundary_profile
    epsilon omega0 (fun anchor : PhasePoint d => anchor) measurable_id jointTestMeasurable
  have order : Measurable
      (fun p : ((PhasePoint d × PhasePoint d) × ℝ) × ℝ =>
        (p.1.1.1, ((p.1.2, p.2), p.1.1.2))) := by
    fun_prop
  have orderedProfile := profile.comp order
  have integratedSecond := orderedProfile.lintegral_prod_right' (ν := (volume : Measure ℝ))
  have integratedFirst := integratedSecond.lintegral_prod_right' (ν := (volume : Measure ℝ))
  have scaled := integratedFirst.const_mul
    (ENNReal.ofReal (epsilon ^ (d - 1)) * ENNReal.ofReal (epsilon ^ (d - 1)))
  have orderedMeasurable : Measurable
      (orderedBoundaryDensity data wellFormed F G different exhaustive presentations
        bond bondForm uniqueBond secondBond noEmpty schedule epsilon omega0 Q) := scaled
  let reversedShape := fun edge => (fixed_shape edge).trans or_comm
  let chart := (OrientedOriginalFixedPairVolume.fixedPairChart
    data wellFormed G F presentations 0 reversedShape d).trans
      (MeasurableEquiv.prodComm :
        (PhasePoint d × PhasePoint d) ≃ᵐ (PhasePoint d × PhasePoint d))
  have nativeMeasurable := orderedMeasurable.comp chart.measurable
  exact ⟨orderedMeasurable, nativeMeasurable⟩

end

end Boltzmann.Molecule.OpposedCCNativeBoundaryProfile
