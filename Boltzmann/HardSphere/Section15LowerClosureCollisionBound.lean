module

public import Boltzmann.HardSphere.Section15UpperClosureCollisionBound
public import Boltzmann.Molecule.Section15LowerClosureBoundary

/-!
# Section 15: lower-closure G bound on the same original E history

Source: arXiv:2408.07818v3, Proposition 15.1 case (2), page 186,
using Proposition 15.2 from page 179. Convexity of the actual lower closure
comes from its constructed original transversal witness. Its bottom-edge
count equals its original lower-connection count by finite port balance.

The event map, original particle labels, prescribed reduction and actual
E trajectory are unchanged. The independent subsystem BFK input remains
explicit. Neither an AE conclusion nor a reversed physical trajectory is
used. The upstream realization of source-supported molecules as this same
E history remains a separate internal dependency, not an external axiom.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Section15
open Boltzmann.Molecule
open scoped NNReal
noncomputable section

/-- The actual lower closure is convex on each original particle line. -/
theorem section15LowerClosure_atomLineConvex {M : RawIncidence}
    (orientation : M.BondOrientationWellFormed)
    (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    {A : Finset M.Atom} (w : M.Section15TransversalWitness A) :
    AtomLineConvex M (M.section15XMinus orientation A) :=
  atomLineConvex_of_section15Transversal (w.lowerClosure orientation top bottom)

/-- Proposition 15.2 for the literal lower closure on its ORIGINAL E history. -/
theorem prescribed_lowerClosure_card_le_moleculeCollisionBound
    {d N : ℕ} {epsilon : ℝ} {gamma : RawTrajectory d N} {tau terminal : ℝ≥0}
    (view : Definition43PositiveCMoleculePrefixView N)
    (reduction : PrescribedTopologicalReduction view.data epsilon gamma tau terminal)
    (labels : Definition43PositiveParticleLabelAgreement view reduction)
    {initial : Configuration d N}
    (certificate : ExtendedDynamicsCertificate epsilon initial)
    (sameTrajectory : certificate.trajectory = gamma)
    (input : SubintervalSubsystemBFKInput)
    (orientation : view.data.incidence.BondOrientationWellFormed)
    {A : Finset view.data.incidence.Atom}
    (w : view.data.incidence.Section15TransversalWitness A) :
    ((view.data.incidence.section15XMinus orientation A).card : ℝ) ≤
      moleculeCollisionBound
        (view.data.incidence.section15BottomBoundary
          (view.data.incidence.section15XMinus orientation A)).card := by
  exact prescribed_atom_card_le_moleculeCollisionBound view reduction labels certificate
    sameTrajectory input _ (section15LowerClosure_atomLineConvex orientation
      view.wellFormed.atomsHaveTwoTopPorts view.wellFormed.atomsHaveTwoBottomPorts w)

/-- The printed G bound in terms of actual ORIGINAL lower connecting bonds. -/
theorem prescribed_lowerClosure_card_le_G_connections
    {d N : ℕ} {epsilon : ℝ} {gamma : RawTrajectory d N} {tau terminal : ℝ≥0}
    (view : Definition43PositiveCMoleculePrefixView N)
    (reduction : PrescribedTopologicalReduction view.data epsilon gamma tau terminal)
    (labels : Definition43PositiveParticleLabelAgreement view reduction)
    {initial : Configuration d N}
    (certificate : ExtendedDynamicsCertificate epsilon initial)
    (sameTrajectory : certificate.trajectory = gamma)
    (input : SubintervalSubsystemBFKInput)
    (orientation : view.data.incidence.BondOrientationWellFormed)
    {A : Finset view.data.incidence.Atom}
    (w : view.data.incidence.Section15TransversalWitness A) :
    ((view.data.incidence.section15XMinus orientation A).card : ℝ) ≤
      moleculeCollisionBound (view.data.incidence.section15LowerConnections orientation A).card := by
  rw [← view.data.incidence.section15BottomBoundary_XMinus_card
    view.wellFormed.linePathWellFormed orientation view.wellFormed.atomsHaveTwoTopPorts
    view.wellFormed.atomsHaveTwoBottomPorts A]
  exact prescribed_lowerClosure_card_le_moleculeCollisionBound view reduction labels certificate
    sameTrajectory input orientation w

end
end Boltzmann.HardSphere.Section15
