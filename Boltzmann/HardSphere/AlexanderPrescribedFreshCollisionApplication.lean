module

public import Boltzmann.HardSphere.AlexanderPrescribedEnabledCollision
public import Boltzmann.HardSphere.AlexanderPrescribedFreshCollisionCount

/-!
# The fresh final collision in the prescribed atom-count argument

At an actual prescribed collision, the exact governing law supplies a fresh
C-atom in the selected source view. If the same completed carrier genuinely
realizes the preceding collision prefix, the proved fresh-event injection
represents all collisions through the new endpoint and bounds their count
by the ambient molecule's literal atom number.

The predecessor realization, actual open event-free gap and equality with
the selected view remain explicit. This is one genuine append step, not a
construction of those data for every selected history and not a claim of
the full arbitrary-history prescribed-count theorem. No new reduction of
the post-collision state is assumed or constructed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace Boltzmann.HardSphere

open Boltzmann.Molecule Set
open scoped NNReal

/-- The actual next prescribed collision yields a fresh enabled atom and
an injective closed-event representation whose terminal image is that atom.
The source count bounds follow from this map, not conversely. -/
theorem ModifiedDynamicsCertificate.prescribedFreshCollision_exists_embedding
    {d : ℕ} {ambient target : MoleculeData} {ε : ℝ} {τ R T : ℝ≥0}
    (context : CMoleculePrescriptionContext d ambient ε τ)
    (labels : NormalizedLineLabeling ambient.incidence)
    {Z : Boltzmann.Configuration d ambient.incidence.lineCount}
    (certificate : ModifiedDynamicsCertificate ε
      (moleculePrescribedGoverningProperty context labels) Z)
    {completed : AtomSubmolecule ambient}
    (reduction : PrescribedTopologicalReduction target ε certificate.trajectory τ R)
    (realization : AtomSubmoleculeRealization ambient target completed)
    (gap : CollisionFreeInterval ε certificate.trajectory R T)
    (selected : context.reductionOracle.view T (certificate.history T) = .submolecule completed)
    {pair : DistinctParticlePair ambient.incidence.lineCount}
    (collision : ParticlePairCollisionAt ε certificate.trajectory T pair) :
    ∃ atom : ambient.incidence.Atom,
      ambient.incidence.atomKind atom = .C ∧ atom ∉ completed ∧
      properDescendantsOf ambient atom ⊆ completed ∧
      NormalizedParticlePairIntersectsAtAtom ambient labels pair atom ∧
      (∃ embedding : CollisionOccurrenceOn ε certificate.trajectory T ↪
          RetainedSubmoleculeAtom ambient (insert atom completed),
        ∀ event, event.time = T → (embedding event).1 = atom) ∧
      (collisionTimes ε certificate.trajectory ∩ Iic T).Finite ∧
      (collisionTimes ε certificate.trajectory ∩ Iic T).ncard ≤ completed.card + 1 ∧
      completed.card + 1 ≤ ambient.incidence.atomNumber := by
  obtain ⟨atom, kind, fresh, descendants, incident⟩ :=
    certificate.prescribedCollision_exists_freshAtom_of_selected context labels selected collision
  refine ⟨atom, kind, fresh, descendants, incident, ?_,
    reduction.freshClosedCollisionCount_bounds realization gap atom fresh⟩
  exact ⟨reduction.freshClosedCollisionRetainedAtomEmbedding realization gap atom fresh,
    reduction.freshClosedCollisionRetainedAtomEmbedding_terminal realization gap atom fresh⟩

/-- One genuinely represented prescribed-prefix extension has at most
the source molecule's number of atoms, including its actual terminal event. -/
theorem ModifiedDynamicsCertificate.prescribedFreshCollisionCount_le_atomNumber
    {d : ℕ} {ambient target : MoleculeData} {ε : ℝ} {τ R T : ℝ≥0}
    (context : CMoleculePrescriptionContext d ambient ε τ)
    (labels : NormalizedLineLabeling ambient.incidence)
    {Z : Boltzmann.Configuration d ambient.incidence.lineCount}
    (certificate : ModifiedDynamicsCertificate ε
      (moleculePrescribedGoverningProperty context labels) Z)
    {completed : AtomSubmolecule ambient}
    (reduction : PrescribedTopologicalReduction target ε certificate.trajectory τ R)
    (realization : AtomSubmoleculeRealization ambient target completed)
    (gap : CollisionFreeInterval ε certificate.trajectory R T)
    (selected : context.reductionOracle.view T (certificate.history T) = .submolecule completed)
    {pair : DistinctParticlePair ambient.incidence.lineCount}
    (collision : ParticlePairCollisionAt ε certificate.trajectory T pair) :
    (collisionTimes ε certificate.trajectory ∩ Iic T).Finite ∧
      (collisionTimes ε certificate.trajectory ∩ Iic T).ncard ≤ ambient.incidence.atomNumber := by
  obtain ⟨_atom, _kind, _fresh, _descendants, _incident, _embedding, finite, count, ambientBound⟩ :=
    certificate.prescribedFreshCollision_exists_embedding context labels reduction realization
      gap selected collision
  exact ⟨finite, count.trans ambientBound⟩

end Boltzmann.HardSphere
