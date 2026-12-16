module

public import Boltzmann.HardSphere.Section15WordEventBridge
public import Boltzmann.HardSphere.CanonicalCollisionWordClosedReduction
public import Boltzmann.HardSphere.Section15LowerClosureCollisionBound
public import Boltzmann.Molecule.Section15PhysicalNoTwoAssociated

/-!
# Nongrid actual-word closure bounds on the same E trajectory

Source: Proposition 15.2 and its two closure applications in Proposition
15.1. The event argument uses only the ORIGINAL E trajectory before the
actual noncollision query. It preserves the literal selected atoms and
bottom-boundary edges, including their cardinalities under complete
component restriction. The layer horizon may be strictly greater than
the query and is never identified with it.

The separately proved NoTwo fact uses the existing admissible associated
reduction of the incoming free continuation. This structural use does
NOT make the continuation E or use it for the collision bound.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Section15
noncomputable section
open Classical Boltzmann.Molecule
open scoped NNReal

variable {d N : ℕ} {epsilon : ℝ} {initial : Configuration d N} {query : ℝ≥0}
  (certificate : ExtendedDynamicsCertificate epsilon initial)
  (regular : RegularTrajectoryOn epsilon certificate.trajectory query)

local notation "M" => physicalCollisionWordRawIncidence regular.strictPastCollisionOrderedPairs

/-- The original G(q), with q the exact original bottom-boundary edge
count of any line-convex canonical-word selection. -/
theorem section15Word_atom_card_le_moleculeCollisionBound
    (noTerminal : ¬ CollisionAt epsilon certificate.trajectory query)
    (input : SubintervalSubsystemBFKInput)
    (selected : Finset (M).Atom) (convex : AtomLineConvex M selected) :
    (selected.card : ℝ) ≤ moleculeCollisionBound ((M).section15BottomBoundary selected).card := by
  letI := closedOccurrenceFintype regular
  have particles : (participatingParticles actualTouches
      (regular.section15WordSelectedEvents selected)).card ≤
      ((M).section15BottomBoundary selected).card := by
    rw [regular.section15WordSelectedEvents_participating_eq_image]
    exact Finset.card_image_le.trans ((M).section15_participatingLines_card_le
      (physicalCollisionWordRawIncidence_linePathWellFormed _)
      (physicalCollisionWordRawIncidence_parentAcyclic _)
      (physicalCollisionWordRawIncidence_atomsHaveTwoTopPorts _)
      (physicalCollisionWordRawIncidence_atomsHaveTwoBottomPorts _) selected)
  have bound := actual_history_card_le_moleculeCollisionBound certificate input
    certificate.dimension_at_least_two (regular.section15WordSelectedEvents selected)
    (regular.section15WordSelectedEvents_lineConvex noTerminal selected convex) particles
  simpa only [regular.section15WordSelectedEvents_card] using bound

variable (ell : ℕ) (ellPositive : 1 ≤ ell) (tau : PositiveLayerWidth)
  (queryBound : query ≤ (ell : ℝ≥0) * tau.1)

local notation "source" => regular.strictPastCollisionWordMoleculeData ell ellPositive tau queryBound

/-- NoTwo follows from actual admissible contact geometry. The auxiliary
continuation is not asserted to satisfy E dynamics. -/
theorem section15Word_noTwo : (source).incidence.NoTwoOvSegments :=
  (certificate.strictPastCollisionWordClosedReduction regular ell ellPositive tau queryBound).section15PhysicalNoTwo
    (physicalCollisionWordRawIncidence_isCMolecule _)

variable {target : MoleculeData}
  {components : Finset (regular.strictPastCollisionWordMoleculeData ell ellPositive tau queryBound).incidence.MoleculeComponent}
  (R : ComponentRestrictionRealization
    (regular.strictPastCollisionWordMoleculeData ell ellPositive tau queryBound) target components)

include certificate regular ell ellPositive tau queryBound R

/-- Complete-component restriction preserves the SAME original bottom q;
no subsystem trajectory is introduced for the target. -/
theorem section15Word_component_atom_card_le_moleculeCollisionBound
    (noTerminal : ¬ CollisionAt epsilon certificate.trajectory query)
    (input : SubintervalSubsystemBFKInput)
    (selected : Finset target.incidence.Atom) (convex : AtomLineConvex target.incidence selected) :
    (selected.card : ℝ) ≤
      moleculeCollisionBound (target.incidence.section15BottomBoundary selected).card := by
  have bound := section15Word_atom_card_le_moleculeCollisionBound certificate regular
    noTerminal input (R.section15ComponentSourceAtoms selected)
    (R.section15ComponentSourceAtoms_lineConvex selected convex)
  change ((R.section15ComponentSourceAtoms selected).card : ℝ) ≤
    moleculeCollisionBound ((source).incidence.section15BottomBoundary
      (R.section15ComponentSourceAtoms selected)).card at bound
  rw [R.section15ComponentSourceAtoms_card, R.section15Component_bottomBoundary_card] at bound
  exact bound

/-- Literal upper closure bound, on the original edge-identity connection set. -/
theorem section15Word_component_upperClosure_card_le_G_connections
    (noTerminal : ¬ CollisionAt epsilon certificate.trajectory query)
    (input : SubintervalSubsystemBFKInput)
    (orientation : target.incidence.BondOrientationWellFormed)
    {A : Finset target.incidence.Atom} (w : target.incidence.Section15TransversalWitness A) :
    ((target.incidence.section15XPlus orientation A).card : ℝ) ≤
      moleculeCollisionBound (target.incidence.section15UpperConnections orientation A).card := by
  rw [← target.incidence.section15BottomBoundary_XPlus_card orientation
    R.targetWellFormed.atomsHaveTwoBottomPorts A]
  exact section15Word_component_atom_card_le_moleculeCollisionBound certificate regular
    ell ellPositive tau queryBound R noTerminal input _ (section15UpperClosure_atomLineConvex
      orientation R.targetWellFormed.atomsHaveTwoTopPorts R.targetWellFormed.atomsHaveTwoBottomPorts w)

/-- Literal lower closure bound, keeping the original lower-boundary bonds. -/
theorem section15Word_component_lowerClosure_card_le_G_connections
    (noTerminal : ¬ CollisionAt epsilon certificate.trajectory query)
    (input : SubintervalSubsystemBFKInput)
    (orientation : target.incidence.BondOrientationWellFormed)
    {A : Finset target.incidence.Atom} (w : target.incidence.Section15TransversalWitness A) :
    ((target.incidence.section15XMinus orientation A).card : ℝ) ≤
      moleculeCollisionBound (target.incidence.section15LowerConnections orientation A).card := by
  rw [← target.incidence.section15BottomBoundary_XMinus_card
    R.targetWellFormed.linePathWellFormed orientation R.targetWellFormed.atomsHaveTwoTopPorts
    R.targetWellFormed.atomsHaveTwoBottomPorts A]
  exact section15Word_component_atom_card_le_moleculeCollisionBound certificate regular
    ell ellPositive tau queryBound R noTerminal input _ (section15LowerClosure_atomLineConvex
      orientation R.targetWellFormed.atomsHaveTwoTopPorts R.targetWellFormed.atomsHaveTwoBottomPorts w)

end
end Boltzmann.HardSphere.Section15
