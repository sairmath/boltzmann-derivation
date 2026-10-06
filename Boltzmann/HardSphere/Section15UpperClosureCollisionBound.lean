module

public import Boltzmann.HardSphere.Section15MolecularCollisionBound
public import Boltzmann.Molecule.Section15ClosureOrderConvex
public import Boltzmann.Molecule.Section15UpperClosureBoundary

/-!
# Section 15: the actual upper closure satisfies the collision-bound input

Locked source: arXiv:2408.07818v3, Proposition 15.1 case (2), printed
page 186, invoking Proposition 15.2 on `XPlus(A)`.
The required particle-line convexity follows from a constructed transversal
witness for the actual upper closure. It is not supplied as another input.
The same original atom/event/particle realization is retained throughout.
The graph carrier is the bond-preserving upper closure; its identification
with the paper's distinct-target activation uses the separately proved
C/NoTwo endpoint correspondence, not an implicit change of definitions.

The independent pointwise subsystem BFK input and same-trajectory E
certificate remain explicit. No source-support realization or AE-to-pointwise
specialization is inferred from the graph argument.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Section15
open Boltzmann.Molecule
open scoped NNReal
noncomputable section

/-- Any actual transversal witness implies the original particle-line
convexity condition; no order or event map is replaced. -/
theorem atomLineConvex_of_section15Transversal {M : RawIncidence}
    {A : Finset M.Atom} (w : M.Section15TransversalWitness A) :
    AtomLineConvex M A := by
  intro first middle last _ firstIn lastIn _ _ _ before after
  exact w.orderConvex firstIn lastIn before after

/-- The upper closure has the literal Proposition-15.2 line-convexity
property, derived from its original two-port activation and transversal base. -/
theorem section15UpperClosure_atomLineConvex {M : RawIncidence}
    (orientation : M.BondOrientationWellFormed)
    (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    {A : Finset M.Atom} (w : M.Section15TransversalWitness A) :
    AtomLineConvex M (M.section15XPlus orientation A) :=
  atomLineConvex_of_section15Transversal (w.upperClosure orientation top bottom)

/-- Proposition 15.2 applies to this actual upper closure without a
client-supplied convexity premise. All collision occurrences are still on
the same certified trajectory, and q is still the original bottom-edge count. -/
theorem prescribed_upperClosure_card_le_moleculeCollisionBound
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
    ((view.data.incidence.section15XPlus orientation A).card : ℝ) ≤
      moleculeCollisionBound
        (view.data.incidence.section15BottomBoundary
          (view.data.incidence.section15XPlus orientation A)).card := by
  exact prescribed_atom_card_le_moleculeCollisionBound view reduction labels certificate
    sameTrajectory input _ (section15UpperClosure_atomLineConvex orientation
      view.wellFormed.atomsHaveTwoTopPorts view.wellFormed.atomsHaveTwoBottomPorts w)

/-- The exact application used in Proposition 15.1: the original upper
closure is bounded by G of its actual original connecting-edge count.
Both the line-convexity input and the boundary/connection equality are
proved, rather than attached to a result-shaped application certificate. -/
theorem prescribed_upperClosure_card_le_G_connections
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
    ((view.data.incidence.section15XPlus orientation A).card : ℝ) ≤
      moleculeCollisionBound (view.data.incidence.section15UpperConnections orientation A).card := by
  rw [← view.data.incidence.section15BottomBoundary_XPlus_card orientation
    view.wellFormed.atomsHaveTwoBottomPorts A]
  exact prescribed_upperClosure_card_le_moleculeCollisionBound view reduction labels certificate
    sameTrajectory input orientation w

end
end Boltzmann.HardSphere.Section15
