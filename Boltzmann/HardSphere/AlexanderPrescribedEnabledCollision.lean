module

public import Boltzmann.Molecule.Governing
public import Boltzmann.HardSphere.ModifiedDynamics

/-!
# Actual prescribed collisions expose a fresh source atom

The physical collision iff implies the printed next-atom gate at the actual
incoming history. Expanding that gate supplies its selected completed atom
set and a genuinely fresh C-atom with all proper descendants completed and
the actual unordered particle pair incident to it.

This is a pointwise consequence of the existing prescribed rule. It does
not say that the selected completed set realizes every earlier event; that
separate source-prefix construction is not a field or premise here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace Boltzmann.HardSphere

open Boltzmann.Molecule
open scoped NNReal

/-- An actual prescribed collision supplies the literal selected view and
an enabled fresh C-atom for its actual unordered physical particle pair. -/
theorem ModifiedDynamicsCertificate.prescribedCollision_exists_freshAtom
    {d : ℕ} {ambient : MoleculeData} {ε : ℝ} {τ : ℝ≥0}
    (context : CMoleculePrescriptionContext d ambient ε τ)
    (labels : NormalizedLineLabeling ambient.incidence)
    {Z : Boltzmann.Configuration d ambient.incidence.lineCount}
    (certificate : ModifiedDynamicsCertificate ε
      (moleculePrescribedGoverningProperty context labels) Z)
    {T : ℝ≥0} {pair : DistinctParticlePair ambient.incidence.lineCount}
    (collision : ParticlePairCollisionAt ε certificate.trajectory T pair) :
    ∃ completed : AtomSubmolecule ambient,
      context.reductionOracle.view T (certificate.history T) = .submolecule completed ∧
      ∃ atom : ambient.incidence.Atom,
        ambient.incidence.atomKind atom = .C ∧ atom ∉ completed ∧
        properDescendantsOf ambient atom ⊆ completed ∧
        NormalizedParticlePairIntersectsAtAtom ambient labels pair atom :=
  (moleculePrescribedGoverningProperty_eq_true_iff_exists_atom context labels
    T (certificate.history T) pair).mp ((certificate.pairCollision_iff T pair).mp collision).2

/-- If the selected view is specified, the fresh atom belongs to that
exact completed carrier, not another equally sized or unrelated subset. -/
theorem ModifiedDynamicsCertificate.prescribedCollision_exists_freshAtom_of_selected
    {d : ℕ} {ambient : MoleculeData} {ε : ℝ} {τ : ℝ≥0}
    (context : CMoleculePrescriptionContext d ambient ε τ)
    (labels : NormalizedLineLabeling ambient.incidence)
    {Z : Boltzmann.Configuration d ambient.incidence.lineCount}
    (certificate : ModifiedDynamicsCertificate ε
      (moleculePrescribedGoverningProperty context labels) Z)
    {T : ℝ≥0} {pair : DistinctParticlePair ambient.incidence.lineCount}
    {completed : AtomSubmolecule ambient}
    (selected : context.reductionOracle.view T (certificate.history T) = .submolecule completed)
    (collision : ParticlePairCollisionAt ε certificate.trajectory T pair) :
    ∃ atom : ambient.incidence.Atom,
      ambient.incidence.atomKind atom = .C ∧ atom ∉ completed ∧
      properDescendantsOf ambient atom ⊆ completed ∧
      NormalizedParticlePairIntersectsAtAtom ambient labels pair atom := by
  obtain ⟨other, otherSelected, atom⟩ :=
    certificate.prescribedCollision_exists_freshAtom context labels collision
  have same : other = completed :=
    CMoleculePrefixReductionView.submolecule.inj (otherSelected.symm.trans selected)
  exact same ▸ atom

end Boltzmann.HardSphere
