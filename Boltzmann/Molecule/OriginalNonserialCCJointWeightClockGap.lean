module

public import Boltzmann.Molecule.OriginalNonserialCCJointParameterSource
public import Boltzmann.Molecule.OriginalNonserialCCRawHemispherePartition
public import Boltzmann.Molecule.Cutting.Good

/-!
# The actual joint weight retains the original clock separation


Locked arXiv:2408.07818v3, Proposition 9.3(2), printed pages 78--82,
(9.23) and (9.43)--(9.45). The two exact original clock readers are
independent of both scalar fluxes. If their lower gap fails, the SAME
original support forces every scalar raw-branch test to be zero; hence
the actual parameter weight is zero. No nonzero-integrand witness is
extracted from an integral, and no measurability or finiteness is needed.

The original slot-one bond, raw strict-positive/nonpositive branch and
complete terminal decoder are unchanged. No fixed-shape, atom-kind,
dimension, positive-radius or small-epsilon premise is required for this
pointwise clock implication. No source or physical-fiber law is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.OriginalNonserialCCJointWeightClockGap

open MeasureTheory HardSphere NativePositionResidualReadback
open NativeTerminalPositionJointInverse NativeTwoPartnerFixedFrameSource
open OriginalNonserialCCJointParameterSource OriginalNonserialCCRawHemispherePartition
open OpposedCCJointPairSource
open scoped ENNReal

noncomputable section

/-- A nonzero actual parameter weight obeys the SAME original clock-gap
support. The proof only uses the exact clock readers and zero integrals. -/
theorem parameterWeight_ne_zero_implies_original_clock_gap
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
    (noEmpty : ∀ edge : data.incidence.Edge, data.incidence.edgeForm edge ≠ .emptyEnd)
    (schedule : data.incidence.Definition73AtomLinearization)
    (epsilon : ℝ)
    (Q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞)
    (support : ∀ state, Q state ≠ 0 →
      epsilon ^ RawIncidence.upsilon d ≤ |state.2 F - state.2 G|)
    (n0 : CollisionNormal d) (choice : Bool × Bool) :
    let refF := if choice.1 then collisionNormalNeg n0 else n0
    let refG := if choice.2 then collisionNormalNeg n0 else n0
    let branch := rawHemisphereBranch data F G presentations bond n0 choice
    let J := fun joints => branch.indicator Q
      (terminalPairDecoder data wellFormed F G different exhaustive presentations
        bond bondForm uniqueBond secondBond noEmpty schedule joints)
    ∀ (p : Parameters refF refG) (v : Velocity d),
      parameterWeight epsilon n0 refF refG J (p, v) ≠ 0 →
        epsilon ^ RawIncidence.upsilon d ≤ |p.2.1.2 - p.2.1.1| := by
  classical
  let refF := if choice.1 then collisionNormalNeg n0 else n0
  let refG := if choice.2 then collisionNormalNeg n0 else n0
  let branch := rawHemisphereBranch data F G presentations bond n0 choice
  let decode := terminalPairDecoder data wellFormed F G different exhaustive presentations
    bond bondForm uniqueBond secondBond noEmpty schedule (d := d)
  let J := fun joints => branch.indicator Q (decode joints)
  change ∀ (p : Parameters refF refG) (v : Velocity d),
    parameterWeight epsilon n0 refF refG J (p, v) ≠ 0 →
      epsilon ^ RawIncidence.upsilon d ≤ |p.2.1.2 - p.2.1.1|
  intro p v nonzeroWeight
  by_contra wrongGap
  let inputs : ℝ → ℝ → FixedFrameParameters refF refG := fun a b =>
    (p.1, p.2.1, (v - p.1.2, p.2.2.1 - v), p.2.2.2, (a, b))
  let joints := fun a b : ℝ => fixedFrameJoints epsilon n0 refF refG (inputs a b)
  have rawZero (a b : ℝ) : J (joints a b) = 0 := by
    by_contra nonzero
    let state := decode (joints a b)
    have member : state ∈ branch := by
      by_contra outside
      exact nonzero (Set.indicator_of_notMem outside Q)
    have nonzeroQ : Q state ≠ 0 := by
      change branch.indicator Q state ≠ 0 at nonzero
      simpa only [Set.indicator_of_mem member] using nonzero
    let omegaF := frameNormal n0 refF (v - p.1.2) p.2.2.2.1
    let omegaG := frameNormal n0 refG (p.2.2.1 - v) p.2.2.2.2
    have reads := raw_relative_velocities_two_partner_readback
      data wellFormed F G different exhaustive presentations bond bondForm uniqueBond
      firstBond secondBond noEmpty schedule epsilon p.1 p.2.1.1 p.2.1.2
      omegaF omegaG a b (v - p.1.2) (p.2.2.1 - v)
    have clockF : state.2 F = p.2.1.1 := reads.2.2.1
    have clockG : state.2 G = p.2.1.2 := reads.2.2.2
    have originalGap := support state nonzeroQ
    rw [clockF, clockG, abs_sub_comm] at originalGap
    exact wrongGap originalGap
  apply nonzeroWeight
  change ENNReal.ofReal (‖v - p.1.2‖⁻¹) * ENNReal.ofReal (‖p.2.2.1 - v‖⁻¹) *
    (∫⁻ a : ℝ, ∫⁻ b : ℝ, ENNReal.ofReal a * ENNReal.ofReal b * J (joints a b)) = 0
  simp only [rawZero, mul_zero, lintegral_zero]

end

end Boltzmann.Molecule.OriginalNonserialCCJointWeightClockGap
