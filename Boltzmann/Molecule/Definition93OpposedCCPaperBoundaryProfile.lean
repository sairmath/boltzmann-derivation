module

public import Boltzmann.Molecule.Definition93OpposedCCNativeBoundaryProfile
public import Boltzmann.Molecule.Definition73PaperFirstOutputJoint
public import Boltzmann.HardSphere.NativePerpendicularNegation

/-!
# The complete original Case 1 profile in the paper's first-contact signs



Locked arXiv:2408.07818v3, Proposition 9.3(2), Case 1, printed pages
79--80, (9.30)--(9.34). The actual first native perpendicular variable
is replaced by its negative, with native coefficient one. The complete
first contact joint is then written using the paper's omega, theta and
literal z2, z3, z4. The second contact still uses that SAME first-bottom
phase z3 as its anchor. The original terminal decoder, full Q, both
signed clocks and all original fixed flags are untouched.

Both original radius factors are retained, without normalization. The
two real velocity powers and the inverse time-gap power are unchanged.
The result allows arbitrary nonnegative tests, including infinity, and
requires no measurability, integrability, support or source-law premise.

Normals remain totalized at zero displacement. The paper's normalized
fractions are identified only off zero displacement by the existing
PaperFirstOutputJoint and ActualOutputNormal readbacks; original support
separation can justify that identification on nonzero test support. This
unconditional sign identity itself makes no such assertion and imposes
no clock-gap, contact, positive-radius or dimension hypothesis.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.OpposedCCPaperBoundaryProfile

open MeasureTheory FixedTopContactSurface OpposedCCJointPairSource
open OpposedCCNativeBoundaryProfile SlotZeroOutputJoint SerialOutputBoundaryChart
open PaperFirstOutputJoint HardSphere.ActualOutputNormal
open scoped ENNReal

noncomputable section

/-- Native first-perpendicular negation and the complete first-joint
readback put the SAME original ordered density into the paper's signs.
The original dependent second anchor and entire raw-state test remain. -/
theorem orderedBoundaryDensity_eq_paper_first_coordinates
    {d : ℕ} (data : MoleculeData) (wellFormed : data.WellFormed)
    (F G : data.incidence.Atom) (different : F ≠ G)
    (exhaustive : ∀ atom : data.incidence.Atom, atom = F ∨ atom = G)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (bond : data.incidence.Edge)
    (bondForm : data.incidence.edgeForm bond = .bond)
    (uniqueBond : ∀ edge : data.incidence.Edge,
      data.incidence.edgeForm edge = .bond → edge = bond)
    (secondBond : (presentations G).topEdgeAtSlot 0 = bond)
    (noEmpty : ∀ edge : data.incidence.Edge, data.incidence.edgeForm edge ≠ .emptyEnd)
    (schedule : data.incidence.Definition73AtomLinearization)
    (epsilon : ℝ) (omega0 : HardSphere.CollisionNormal d)
    (Q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞)
    (boundaryPair : PhasePoint d × PhasePoint d) :
    let anchor := boundaryPair.1
    let boundary := boundaryPair.2
    orderedBoundaryDensity data wellFormed F G different exhaustive presentations
        bond bondForm uniqueBond secondBond noEmpty schedule epsilon omega0 Q boundaryPair =
      ENNReal.ofReal (epsilon ^ (d - 1)) * ENNReal.ofReal (epsilon ^ (d - 1)) *
        ∫⁻ timeF : ℝ, ∫⁻ timeG : ℝ,
          let yF := recoverFirstOutput timeF timeG anchor boundary.2 boundary.1
          let paperOmega := HardSphere.collisionNormalNeg (outputNormal omega0 anchor.2 yF)
          let eta := outputNormal omega0 yF boundary.2
          (ENNReal.ofReal (|timeG - timeF| ^ d))⁻¹ *
            (ENNReal.ofReal (‖yF - anchor.2‖ ^ (-((d : ℝ) - 2))) *
              ENNReal.ofReal (‖boundary.2 - yF‖ ^ (-((d : ℝ) - 2))) *
                ∫⁻ theta : (Submodule.span ℝ {(paperOmega : Velocity d)})ᗮ,
                  let v2 := yF - (theta : Velocity d)
                  let v4 := anchor.2 - (theta : Velocity d)
                  let z2 : PhasePoint d :=
                    (anchor.1 + timeF • (anchor.2 - v2) -
                      epsilon • (paperOmega : Velocity d), v2)
                  let z3 : PhasePoint d := (anchor.1 + timeF • (anchor.2 - yF), yF)
                  let z4 : PhasePoint d :=
                    (anchor.1 + timeF • (anchor.2 - v4) -
                      epsilon • (paperOmega : Velocity d), v4)
                  ∫⁻ w : (Submodule.span ℝ {(eta : Velocity d)})ᗮ,
                    Q (terminalPairDecoder data wellFormed F G different exhaustive
                      presentations bond bondForm uniqueBond secondBond noEmpty schedule
                      ((timeF, ((z3, z4), (anchor, z2))),
                        outputJoint epsilon z3 timeG eta
                          (boundary.2 + (w : Velocity d)) boundary.2))) := by
  let anchor := boundaryPair.1
  let boundary := boundaryPair.2
  unfold orderedBoundaryDensity
  apply congrArg (fun integral : ℝ≥0∞ =>
    ENNReal.ofReal (epsilon ^ (d - 1)) * ENNReal.ofReal (epsilon ^ (d - 1)) * integral)
  apply lintegral_congr
  intro timeF
  apply lintegral_congr
  intro timeG
  let yF := recoverFirstOutput timeF timeG anchor boundary.2 boundary.1
  let nu := outputNormal omega0 anchor.2 yF
  let paperOmega := HardSphere.collisionNormalNeg nu
  let eta := outputNormal omega0 yF boundary.2
  apply congrArg (fun integral : ℝ≥0∞ => (ENNReal.ofReal (|timeG - timeF| ^ d))⁻¹ * integral)
  apply congrArg (fun integral : ℝ≥0∞ =>
    ENNReal.ofReal (‖yF - anchor.2‖ ^ (-((d : ℝ) - 2))) *
      ENNReal.ofReal (‖boundary.2 - yF‖ ^ (-((d : ℝ) - 2))) * integral)
  let H : Velocity d → ℝ≥0∞ := fun xi =>
    let jointF := outputJoint epsilon anchor timeF nu (yF + xi) yF
    ∫⁻ w : (Submodule.span ℝ {(eta : Velocity d)})ᗮ,
      Q (terminalPairDecoder data wellFormed F G different exhaustive presentations
        bond bondForm uniqueBond secondBond noEmpty schedule
        (jointF, outputJoint epsilon jointF.2.1.1 timeG eta
          (boundary.2 + (w : Velocity d)) boundary.2))
  refine (HardSphere.NativePerpendicularNegation.lintegral_perpendicular_eq_neg nu H).trans ?_
  apply lintegral_congr
  intro theta
  let v2 := yF - (theta : Velocity d)
  let v4 := anchor.2 - (theta : Velocity d)
  let z2 : PhasePoint d :=
    (anchor.1 + timeF • (anchor.2 - v2) - epsilon • (paperOmega : Velocity d), v2)
  let z3 : PhasePoint d := (anchor.1 + timeF • (anchor.2 - yF), yF)
  let z4 : PhasePoint d :=
    (anchor.1 + timeF • (anchor.2 - v4) - epsilon • (paperOmega : Velocity d), v4)
  have normalTwice : HardSphere.collisionNormalNeg paperOmega = nu := by
    apply Subtype.ext
    change -(-(nu : Velocity d)) = (nu : Velocity d)
    exact neg_neg _
  have firstRead : outputJoint epsilon anchor timeF nu (yF + -(theta : Velocity d)) yF =
      (timeF, ((z3, z4), (anchor, z2))) := by
    simpa only [normalTwice, z2, z3, z4, v2, v4, sub_eq_add_neg] using
      (outputJoint_first_paper epsilon anchor timeF paperOmega yF (theta : Velocity d))
  apply lintegral_congr
  intro w
  exact congrArg (fun jointF : ContactJoint d =>
    Q (terminalPairDecoder data wellFormed F G different exhaustive presentations
      bond bondForm uniqueBond secondBond noEmpty schedule
      (jointF, outputJoint epsilon jointF.2.1.1 timeG eta
        (boundary.2 + (w : Velocity d)) boundary.2))) firstRead

end

end Boltzmann.Molecule.OpposedCCPaperBoundaryProfile
