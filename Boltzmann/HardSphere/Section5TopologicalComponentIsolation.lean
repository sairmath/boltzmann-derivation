module

public import Boltzmann.HardSphere.Section5TopologicalComponentHistory
public import Boltzmann.Molecule.ComponentRestrictionLineGraph

/-!
# Actual body collisions stay in their original complete component

The original body reduction identifies each actual collision with its
completed-atom gate. Its two decoded particle lines meet the SAME original
atom. Existing line-graph/component identification therefore puts them in
one actual component, including at the original closed endpoint.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Section5ActualAE.Topological
open Classical Boltzmann.Molecule
open scoped NNReal
noncomputable section

/-- Every actual collision on the body reduction's original closed
interval has both particles in one original complete molecule component.
No particle subset, flow factorization or isolation premise is supplied. -/
theorem collision_same_original_component
    {d N ell : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {M : Definition53OneLayerCMolecule N ell}
    {gamma : RawTrajectory d M.data.incidence.lineCount}
    (witness : TopologicalMoleculeWitness (epsilon := epsilon) tau M gamma)
    {query : ℝ≥0} (bounded : query ≤ tau)
    {first second : Fin M.data.incidence.lineCount} {normal : Velocity d}
    (collision : CollisionAtPair epsilon gamma query first second normal) :
    M.data.incidence.moleculeComponentOfLine M.wellFormed.lineEndWellFormed
        (Identity.equivFin.symm first) =
      M.data.incidence.moleculeComponentOfLine M.wellFormed.lineEndWellFormed
        (Identity.equivFin.symm second) := by
  let pair := distinctParticlePair first second collision.precollisional.1
  have actual : ParticlePairCollisionAt epsilon gamma query pair := ⟨first, second, normal, rfl, collision⟩
  obtain ⟨atom, _enabled, left, right, paired, onLeft, onRight⟩ :=
    ((witness.collision_iff_completedGate query bounded pair).mp actual).2
  have connected := M.data.incidence.sameComponent_of_mem_linesAtAtom
    M.wellFormed.linePathWellFormed M.wellFormed.atomsHaveTwoTopPorts M.wellFormed.atomsHaveTwoBottomPorts atom
    ((M.data.incidence.mem_linesAtAtom atom left).mpr onLeft)
    ((M.data.incidence.mem_linesAtAtom atom right).mpr onRight)
  have componentEq := (M.data.incidence.sameComponent_lineCollision_iff_moleculeComponentOfLine_eq
    M.wellFormed.linePathWellFormed M.wellFormed.atomsHaveTwoTopPorts M.wellFormed.atomsHaveTwoBottomPorts
    left right).mp connected
  change Sym2.mk first second = Sym2.mk (Identity.equivFin left) (Identity.equivFin right) at paired
  rcases Sym2.eq_iff.mp paired with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · simpa only [Equiv.symm_apply_apply] using componentEq
  · simpa only [Equiv.symm_apply_apply] using componentEq.symm

/-- Selecting complete original components gives genuine closed-window
collision isolation: an actual partner of a retained line is retained too.
The selected set may be empty or contain any number of components. -/
theorem collision_partner_in_selected_components
    {d N ell : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {M : Definition53OneLayerCMolecule N ell}
    {gamma : RawTrajectory d M.data.incidence.lineCount}
    (witness : TopologicalMoleculeWitness (epsilon := epsilon) tau M gamma)
    (components : Finset M.data.incidence.MoleculeComponent)
    {query : ℝ≥0} (bounded : query ≤ tau)
    {first second : Fin M.data.incidence.lineCount} {normal : Velocity d}
    (retained : M.data.incidence.moleculeComponentOfLine M.wellFormed.lineEndWellFormed
      (Identity.equivFin.symm first) ∈ components)
    (collision : CollisionAtPair epsilon gamma query first second normal) :
    M.data.incidence.moleculeComponentOfLine M.wellFormed.lineEndWellFormed
      (Identity.equivFin.symm second) ∈ components := by
  rwa [← collision_same_original_component witness bounded collision]

end
end Boltzmann.HardSphere.Section5ActualAE.Topological
