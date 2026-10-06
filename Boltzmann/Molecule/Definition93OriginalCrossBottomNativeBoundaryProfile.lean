module

public import Boltzmann.Molecule.Definition93CrossBottomIncidenceProfileMeasurable
public import Boltzmann.Molecule.Definition93OpposedCCJointPairSource
public import Boltzmann.Molecule.Definition93IncomingOMixedFixedPairVolume

/-!
# The original cross-bottom profile on the native fixed boundary


Locked arXiv:2408.07818v3, Definition 7.3, printed pages 64--65, and
Proposition 9.3(2), Case 2, printed page 81, (9.39)--(9.40).
The ordered boundary is the ORIGINAL pair F.top0/G.bottom1. Its actual
profile retains both unnormalized radius factors, both signed clocks,
the inverse clock-gap power, positive alpha flux, strict radial cutoff,
native height density and sphere, and first native perpendicular integral
of the SAME complete original raw-state test.

The native ALL-fixed density is composition with the existing literal
F.top0/G.bottom1 chart. No atom, presentation, fixed flag or boundary
coordinate is reversed or retagged. Measurability follows from the
actual terminal decoder, the proved joint incidence profile, and three
ordinary parameter integrations. Infinite profiles and totalized clock
diagonal values are retained; no radius-sign, dimension, different-clock,
atom-kind, finite-profile, source, marginal, RN or physical conditional
law is assumed or asserted here. The original associated epsilon factor
is not inserted: both unnormalized surface-radius factors remain.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.OriginalCrossBottomNativeBoundaryProfile

open MeasureTheory FixedTopContactSurface SlotZeroOutputJoint
open OpposedCCJointPairSource OpposedCCCrossBottomResidual
open HardSphere.ActualOutputNormal HardSphere.NativeSphereExactHeightLaw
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
      edge = (presentations G).bottomEdgeAtSlot 1)
  (noEmpty : ∀ edge : data.incidence.Edge, data.incidence.edgeForm edge ≠ .emptyEnd)
  (schedule : data.incidence.Definition73AtomLinearization)

/-- The unnormalized actual profile on the ordered ORIGINAL first top
phase and second bottom phase, with both radius factors retained. -/
def orderedBoundaryDensity (epsilon : ℝ) (omega0 : HardSphere.CollisionNormal d)
    (Q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞)
    (boundaryPair : PhasePoint d × PhasePoint d) : ℝ≥0∞ :=
  let z1 := boundaryPair.1
  let z7 := boundaryPair.2
  ENNReal.ofReal (epsilon ^ (d - 1)) * ENNReal.ofReal (epsilon ^ (d - 1)) *
    ∫⁻ timeF : ℝ, ∫⁻ timeG : ℝ, ∫⁻ alpha : ℝ,
      let zeta := z7.1 - z1.1 + timeF • (z7.2 - z1.2)
      if epsilon < ‖zeta‖ then
        (ENNReal.ofReal (|timeF - timeG| ^ (d - 1)))⁻¹ *
          (ENNReal.ofReal (max alpha 0) *
            (ENNReal.ofReal (‖zeta‖⁻¹) *
              ENNReal.ofReal ((1 - (epsilon / ‖zeta‖) ^ 2) ^ (((d : ℝ) - 3) / 2)) *
                ∫⁻ theta : Metric.sphere
                    (0 : (Submodule.span ℝ
                      {(outputNormal omega0 0 zeta : Velocity d)})ᗮ) 1,
                  let eta := heightChart (outputNormal omega0 0 zeta)
                    (epsilon / ‖zeta‖) theta
                  let sigma := (timeF - timeG)⁻¹ •
                    (epsilon • (eta : Velocity d) - zeta)
                  let jointG := forwardJoint epsilon z7 timeG eta
                    (z7.2 + alpha • (eta : Velocity d) + sigma)
                  let shared := jointG.2.2.1
                  (ENNReal.ofReal (‖shared.2 - z1.2‖ ^ (-((d : ℝ) - 2))) *
                    ∫⁻ w : (Submodule.span ℝ
                        {(outputNormal omega0 z1.2 shared.2 : Velocity d)})ᗮ,
                      Q (terminalPairDecoder data wellFormed F G different exhaustive
                        presentations bond bondForm uniqueBond secondBond noEmpty schedule
                        (outputJoint epsilon z1 timeF
                          (outputNormal omega0 z1.2 shared.2)
                          (shared.2 + (w : Velocity d)) shared.2, jointG)))
                  ∂((volume : Measure (Submodule.span ℝ
                    {(outputNormal omega0 0 zeta : Velocity d)})ᗮ).toSphere)))
      else 0

/-- The SAME density on the ORIGINAL ALL-fixed F.top0/G.bottom1 carrier.
The native ordered chart is used directly, with no phase or atom swap. -/
def nativeBoundaryDensity (epsilon : ℝ) (omega0 : HardSphere.CollisionNormal d)
    (Q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞)
    (fixed : Definition73FixedPhaseConfiguration d data.incidence) : ℝ≥0∞ :=
  let chart := IncomingOMixedFixedPairVolume.fixedPairChart
    data wellFormed F G presentations fixed_shape d
  orderedBoundaryDensity data wellFormed F G different exhaustive presentations bond
    bondForm uniqueBond secondBond noEmpty schedule epsilon omega0 Q (chart fixed)

set_option maxHeartbeats 800000 in
/-- Both ordered and native ALL-fixed densities are measurable, derived
from the actual complete raw test and alpha/timeG/timeF integrations. -/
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
  have profile := CrossBottomIncidenceProfileMeasurable.measurable_boundary_incidence_profile
    epsilon omega0 decodedTest
  have integratedAlpha := profile.lintegral_prod_right' (ν := (volume : Measure ℝ))
  have clockOrder : Measurable
      (fun p : ((PhasePoint d × PhasePoint d) × ℝ) × ℝ =>
        (p.1.1, (p.1.2, p.2))) := by fun_prop
  have orderedProfile := integratedAlpha.comp clockOrder
  have integratedSecond := orderedProfile.lintegral_prod_right' (ν := (volume : Measure ℝ))
  have integratedFirst := integratedSecond.lintegral_prod_right' (ν := (volume : Measure ℝ))
  have scaled := integratedFirst.const_mul
    (ENNReal.ofReal (epsilon ^ (d - 1)) * ENNReal.ofReal (epsilon ^ (d - 1)))
  have orderedMeasurable : Measurable
      (orderedBoundaryDensity data wellFormed F G different exhaustive presentations
        bond bondForm uniqueBond secondBond noEmpty schedule epsilon omega0 Q) := scaled
  let chart := IncomingOMixedFixedPairVolume.fixedPairChart
    data wellFormed F G presentations fixed_shape d
  have nativeMeasurable := orderedMeasurable.comp chart.measurable
  exact ⟨orderedMeasurable, nativeMeasurable⟩

end

end Boltzmann.Molecule.OriginalCrossBottomNativeBoundaryProfile
