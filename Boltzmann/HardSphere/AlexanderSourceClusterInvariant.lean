module

public import Boltzmann.HardSphere.AlexanderSourceComponentGate

/-!
# The existing positive-view bounds on genuine component carriers

Every complete molecule component is represented by an actual owned edge,
hence by that edge's particle line. The proved literal component fibers
and bond-recollision identity identify the EXISTING positive-view consumer
with the actual collision graph invariant. Empty particle lines and parallel
collision identities remain present. No numerical correspondence is assumed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace Boltzmann.HardSphere

open Boltzmann.Molecule

/-- Source component bounds are precisely the line/collision graph bounds.
The converse covers EVERY edge-incidence component using an actual owned
edge, including isolated particle lines; it is not a cardinality argument. -/
theorem Definition43PositiveCMoleculePrefixView.alexander_clusterBounds_iff_lineGraphInvariant
    {N : ℕ} (view : Definition43PositiveCMoleculePrefixView N) (Lambda Gamma : ℕ) :
    Definition43PositiveViewParticleLineClusterBounds Lambda Gamma view ↔
      AlexanderTruncatedGraphInvariant
        (view.data.incidence.lineCollisionGraph view.wellFormed.atomsHaveTwoBottomPorts) Lambda Gamma := by
  have atLine (line : view.data.incidence.Line) :
      (view.data.incidence.moleculeComponentParticleLineNumber view.wellFormed.lineEndWellFormed
          (view.data.incidence.moleculeComponentOfLine view.wellFormed.lineEndWellFormed line) ≤ Lambda ∧
        view.data.incidence.moleculeComponentRecollisionNumber view.wellFormed.bondOrientation
          (view.data.incidence.moleculeComponentOfLine view.wellFormed.lineEndWellFormed line) ≤ (Gamma : ℤ)) ↔
      ((alexanderClusterParticles
          (view.data.incidence.lineCollisionGraph view.wellFormed.atomsHaveTwoBottomPorts) line).card ≤ Lambda ∧
        alexanderClusterExcess
          (view.data.incidence.lineCollisionGraph view.wellFormed.atomsHaveTwoBottomPorts) line ≤ (Gamma : ℤ)) := by
    rw [view.data.alexander_componentRecollision_eq_clusterExcess view.wellFormed view.isCMolecule]
    unfold RawIncidence.moleculeComponentParticleLineNumber
    rw [view.data.incidence.alexander_componentLines_eq_clusterParticles view.wellFormed.linePathWellFormed
      view.wellFormed.atomsHaveTwoTopPorts view.wellFormed.atomsHaveTwoBottomPorts view.isCMolecule]
  constructor
  · intro bounds line
    exact (atLine line).mp (bounds (view.data.incidence.moleculeComponentOfLine
      view.wellFormed.lineEndWellFormed line))
  · intro bounds component
    refine Quotient.inductionOn component ?_
    intro edge
    change view.data.incidence.moleculeComponentParticleLineNumber view.wellFormed.lineEndWellFormed
        (view.data.incidence.moleculeComponentOfEdge edge) ≤ Lambda ∧
      view.data.incidence.moleculeComponentRecollisionNumber view.wellFormed.bondOrientation
        (view.data.incidence.moleculeComponentOfEdge edge) ≤ (Gamma : ℤ)
    rw [view.data.incidence.moleculeComponentOfEdge_eq_componentOfLine_of_owner
      view.wellFormed.linePathWellFormed (view.data.incidence.lineOfEdge edge) edge rfl]
    exact (atLine _).mpr (bounds _)

/-- Restricting edges to the actual C-atom subtype preserves the SAME
source bound through the already proved collision-identity equivalence. -/
theorem Definition43PositiveCMoleculePrefixView.alexander_clusterBounds_iff_cGraphInvariant
    {N : ℕ} (view : Definition43PositiveCMoleculePrefixView N) (Lambda Gamma : ℕ) :
    Definition43PositiveViewParticleLineClusterBounds Lambda Gamma view ↔
      AlexanderTruncatedGraphInvariant
        (view.data.incidence.cCollisionLineGraph view.wellFormed.atomsHaveTwoBottomPorts) Lambda Gamma :=
  (view.alexander_clusterBounds_iff_lineGraphInvariant Lambda Gamma).trans
    (alexanderTruncatedGraphInvariant_iff_of_iso
      (view.isCMolecule.alexanderLineCollisionGraphIso view.wellFormed.atomsHaveTwoBottomPorts) Lambda Gamma)

end Boltzmann.HardSphere
