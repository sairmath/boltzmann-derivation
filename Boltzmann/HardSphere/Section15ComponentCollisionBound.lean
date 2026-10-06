module

public import Boltzmann.Molecule.Section15ComponentConvex
public import Boltzmann.HardSphere.Section15LowerClosureCollisionBound

/-!
# The original G bound for a genuine restricted component

Source: Proposition 15.2, its applications to both closures in Proposition
15.1, and the actual component selection in (5.96). Decode the retained
atoms into the original molecule and apply the existing collision-history
partition on the SAME original E trajectory. Original boundary edges and
their cardinality are unchanged by the proved restriction transport.

In particular, the target is not postulated to be a complete prescribed
reduction of the ambient trajectory or to have its own E certificate.
Other ambient components and their collisions are retained in the actual
history throughout the proof. The independent subsystem BFK input stays
explicit; no almost-everywhere assertion is specialized to a trajectory.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Section15
open Boltzmann.Molecule
open scoped NNReal
noncomputable section

variable {d N : ℕ} {epsilon : ℝ} {gamma : RawTrajectory d N} {tau terminal : ℝ≥0}
  (view : Definition43PositiveCMoleculePrefixView N)
  (reduction : PrescribedTopologicalReduction view.data epsilon gamma tau terminal)
  (labels : Definition43PositiveParticleLabelAgreement view reduction)
  {initial : Configuration d N} (certificate : ExtendedDynamicsCertificate epsilon initial)
  (sameTrajectory : certificate.trajectory = gamma) (input : SubintervalSubsystemBFKInput)
  {target : MoleculeData} {components : Finset view.data.incidence.MoleculeComponent}
  (R : ComponentRestrictionRealization view.data target components)

include view reduction labels certificate sameTrajectory input R

/-- Genuine component atom sets obey the original G(q), with q counting
their actual original bottom edges, proved inside the unchanged history. -/
theorem component_atom_card_le_moleculeCollisionBound
    (selected : Finset target.incidence.Atom) (convex : AtomLineConvex target.incidence selected) :
    (selected.card : ℝ) ≤
      moleculeCollisionBound (target.incidence.section15BottomBoundary selected).card := by
  have bound := prescribed_atom_card_le_moleculeCollisionBound view reduction labels
    certificate sameTrajectory input (R.section15ComponentSourceAtoms selected)
    (R.section15ComponentSourceAtoms_lineConvex selected convex)
  simpa only [R.section15ComponentSourceAtoms_card, R.section15Component_bottomBoundary_card]
    using bound

theorem component_upperClosure_card_le_G_connections
    (orientation : target.incidence.BondOrientationWellFormed)
    {A : Finset target.incidence.Atom} (w : target.incidence.Section15TransversalWitness A) :
    ((target.incidence.section15XPlus orientation A).card : ℝ) ≤
      moleculeCollisionBound (target.incidence.section15UpperConnections orientation A).card := by
  rw [← target.incidence.section15BottomBoundary_XPlus_card orientation
    R.targetWellFormed.atomsHaveTwoBottomPorts A]
  exact component_atom_card_le_moleculeCollisionBound view reduction labels certificate
    sameTrajectory input R _ (section15UpperClosure_atomLineConvex orientation
      R.targetWellFormed.atomsHaveTwoTopPorts R.targetWellFormed.atomsHaveTwoBottomPorts w)

theorem component_lowerClosure_card_le_G_connections
    (orientation : target.incidence.BondOrientationWellFormed)
    {A : Finset target.incidence.Atom} (w : target.incidence.Section15TransversalWitness A) :
    ((target.incidence.section15XMinus orientation A).card : ℝ) ≤
      moleculeCollisionBound (target.incidence.section15LowerConnections orientation A).card := by
  rw [← target.incidence.section15BottomBoundary_XMinus_card
    R.targetWellFormed.linePathWellFormed orientation R.targetWellFormed.atomsHaveTwoTopPorts
    R.targetWellFormed.atomsHaveTwoBottomPorts A]
  exact component_atom_card_le_moleculeCollisionBound view reduction labels certificate
    sameTrajectory input R _ (section15LowerClosure_atomLineConvex orientation
      R.targetWellFormed.atomsHaveTwoTopPorts R.targetWellFormed.atomsHaveTwoBottomPorts w)

end
end Boltzmann.HardSphere.Section15
