module

public import Boltzmann.Molecule.NativeTwoPartnerFixedFrameSource
public import Boltzmann.Molecule.OriginalNonserialCCRawHemispherePartition
public import Boltzmann.Molecule.OriginalNonserialCCPartnerFluxBounds
public import Boltzmann.Molecule.Definition75ChronologicalTimeSector

/-!
# Original time windows and scalar flux cutoffs in fixed native frames


Locked arXiv:2408.07818v3, Proposition 9.3(2), Case 3, printed
pages 78--82, (9.23), (9.42)--(9.45), with the original domain (7.5).
The SAME original raw test and its actual support give the two original
layer windows and both scalar flux cutoffs in the complete dependent
fixed-frame coordinates. Time windows are derived from the original
strict domain, then enlarged to their closures for an upper bound.
No atom layer is relabeled, no signed time is discarded, and no window
or scalar support is separately assumed in the transformed coordinates.
This pointwise support implication does not assert a source/fiber law.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.OriginalNonserialCCWindowFluxSupport

open HardSphere NativePositionResidualReadback NativeTwoPartnerFixedFrameSource
open OpposedCCJointPairSource OriginalNonserialCCRawHemispherePartition
open scoped ENNReal

noncomputable section

/-- The original raw support supplies both literal layer windows and
both native scalar-flux cutoffs. No positive-radius or gap premise is needed. -/
theorem original_support_implies_fixed_frame_windows_and_flux_bounds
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
    (epsilon R : ℝ) (tau : PositiveLayerWidth)
    (Q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞)
    (support : ∀ originalState, Q originalState ≠ 0 →
      originalState.2 ∈ definition73RealAssociatedTimeDomain data.layers tau ∧
      ∀ edge : data.incidence.Edge, ‖(originalState.1 edge).2‖ ≤ R)
    (n0 refF refG : CollisionNormal d)
    (p : FixedFrameParameters refF refG) :
    let state := terminalPairDecoder data wellFormed F G different exhaustive
      presentations bond bondForm uniqueBond secondBond noEmpty schedule
      (fixedFrameJoints epsilon n0 refF refG p)
    Q state ≠ 0 →
      p.2.1.1 ∈ Set.Icc
        ((((data.layers.atomLayer F).1 : ℝ) - 1) * (tau.1 : ℝ))
        (((data.layers.atomLayer F).1 : ℝ) * (tau.1 : ℝ)) ∧
      p.2.1.2 ∈ Set.Icc
        ((((data.layers.atomLayer G).1 : ℝ) - 1) * (tau.1 : ℝ))
        (((data.layers.atomLayer G).1 : ℝ) * (tau.1 : ℝ)) ∧
      |p.2.2.2.2.1| ≤ 2 * R ∧ |p.2.2.2.2.2| ≤ 2 * R := by
  let state := terminalPairDecoder data wellFormed F G different exhaustive
    presentations bond bondForm uniqueBond secondBond noEmpty schedule
    (fixedFrameJoints epsilon n0 refF refG p)
  change Q state ≠ 0 → _
  intro nonzero
  have reads := raw_relative_velocities_two_partner_readback
    data wellFormed F G different exhaustive presentations bond bondForm uniqueBond
    firstBond secondBond noEmpty schedule epsilon p.1 p.2.1.1 p.2.1.2
    (frameNormal n0 refF p.2.2.1.1 p.2.2.2.1.1)
    (frameNormal n0 refG p.2.2.1.2 p.2.2.2.1.2)
    p.2.2.2.2.1 p.2.2.2.2.2 p.2.2.1.1 p.2.2.1.2
  have clocks : state.2 F = p.2.1.1 ∧ state.2 G = p.2.1.2 := reads.2.2
  have supported := support state nonzero
  have windows := (mem_definition73RealAssociatedTimeDomain_iff.mp supported.1).1
  have firstWindow := windows F
  have secondWindow := windows G
  rw [clocks.1] at firstWindow
  rw [clocks.2] at secondWindow
  have flux :=
    OriginalNonserialCCPartnerFluxBounds.original_speed_support_implies_partner_flux_bounds
      data wellFormed F G different exhaustive presentations bond bondForm uniqueBond
      firstBond secondBond noEmpty schedule epsilon R Q
      (fun originalState h => (support originalState h).2)
      n0 refF refG p.1 p.2.1.1 p.2.1.2 p.2.2.2.1.1 p.2.2.2.1.2
      p.2.2.2.2.1 p.2.2.2.2.2 p.2.2.1.1 p.2.2.1.2 nonzero
  exact ⟨⟨firstWindow.1.le, firstWindow.2.le⟩,
    ⟨secondWindow.1.le, secondWindow.2.le⟩, flux⟩

end

end Boltzmann.Molecule.OriginalNonserialCCWindowFluxSupport
