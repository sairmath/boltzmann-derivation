module

public import Boltzmann.HardSphere.ExactPenrosePhysicalEquation526Gluing
public import Boltzmann.HardSphere.ExactPenrosePhysicalEquation526RestrictionChoiceIndependence
public import Boltzmann.Molecule.DisjointUnionNaturality

/-!
# Naturality of the equation-(5.26) gluing candidate

Canonical unrooting is rerooting by the empty physical-label set, so it
commutes with every complete physical-label-preserving isomorphism.  The
canonical disjoint union is functorial as well.  Consequently componentwise
physical isomorphisms of two printed equation-(5.26) pairs recombine into a
physical isomorphism of their glued candidates.

This proves that the glued-candidate construction descends to the strict
physical pair quotient.  It is still only a structural reconstruction: no
created-target predicate, selected forest, or O-creation trace is produced.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open Boltzmann.Molecule

noncomputable section

namespace Definition510Equation526PhysicalPairRepresentative

variable {N ell s : ℕ} {parameters : Definition57Parameters}

/-- Canonical retained unrooting commutes with a complete physical
isomorphism of the printed retained coordinates. -/
def retainedBeforeExternalRerootPhysicalIso
    (first second : Definition510Equation526PhysicalPairRepresentative
      N ell s parameters)
    (iso : PhysicalLabeledMoleculeIso first.retained.1 second.retained.1) :
    PhysicalLabeledMoleculeIso first.retainedBeforeExternalReroot
      second.retainedBeforeExternalReroot := by
  change PhysicalLabeledMoleculeIso
    (definition57RerootLabeledMolecule first.retained.1 ∅)
    (definition57RerootLabeledMolecule second.retained.1 ∅)
  exact definition57RerootPhysicalLabeledMoleculeIso iso ∅

/-- Componentwise physical isomorphisms of two printed pairs induce a
complete physical isomorphism of the actual finite-carrier glued candidates. -/
def gluedCandidatePhysicalIso
    (first second : Definition510Equation526PhysicalPairRepresentative
      N ell s parameters)
    (retainedIso :
      PhysicalLabeledMoleculeIso first.retained.1 second.retained.1)
    (discardedIso :
      PhysicalLabeledMoleculeIso first.discarded second.discarded) :
    PhysicalLabeledMoleculeIso first.gluedCandidate second.gluedCandidate := by
  change PhysicalLabeledMoleculeIso
    (LabeledMolecule.disjointUnion
      first.retainedBeforeExternalReroot first.discarded
      first.retainedBeforeExternalReroot_bounds_eq_discarded
      first.retainedBeforeExternalReroot_labels_disjoint_discarded)
    (LabeledMolecule.disjointUnion
      second.retainedBeforeExternalReroot second.discarded
      second.retainedBeforeExternalReroot_bounds_eq_discarded
      second.retainedBeforeExternalReroot_labels_disjoint_discarded)
  exact PhysicalLabeledMoleculeIso.disjointUnion
    (first.retainedBeforeExternalRerootPhysicalIso second retainedIso)
    discardedIso
    first.retainedBeforeExternalReroot_bounds_eq_discarded
    second.retainedBeforeExternalReroot_bounds_eq_discarded
    first.retainedBeforeExternalReroot_labels_disjoint_discarded
    second.retainedBeforeExternalReroot_labels_disjoint_discarded

/-- The raw componentwise relation on printed pairs is respected by the
glued-candidate construction. -/
theorem gluedCandidate_physicalEquivalent
    (first second : Definition510Equation526PhysicalPairRepresentative
      N ell s parameters)
    (equivalent :
      Definition510Equation526PhysicalPairEquivalent first second) :
    PhysicalLabeledMoleculeEquivalent
      first.gluedCandidate second.gluedCandidate := by
  rcases equivalent with ⟨⟨retainedIso⟩, ⟨discardedIso⟩⟩
  exact ⟨first.gluedCandidatePhysicalIso second retainedIso discardedIso⟩

end Definition510Equation526PhysicalPairRepresentative

/-! ## Descent to the strict physical pair quotient -/

/-- The strict physical-isomorphism class of the canonical glued candidate
associated with one equation-(5.26) pair class. -/
def definition510Equation526PhysicalGluedCandidateClass
    (N ell s : ℕ) (parameters : Definition57Parameters) :
    Definition510Equation526PhysicalPairClass N ell s parameters →
      Quotient physicalLabeledMoleculeSetoid :=
  Quotient.lift
    (fun pair => Quotient.mk _ pair.gluedCandidate)
    (by
      intro first second equivalent
      apply Quotient.sound
      exact first.gluedCandidate_physicalEquivalent second equivalent)

/-- Representative computation law for the quotient-level glued candidate. -/
@[simp]
theorem definition510Equation526PhysicalGluedCandidateClass_mk
    {N ell s : ℕ} {parameters : Definition57Parameters}
    (pair : Definition510Equation526PhysicalPairRepresentative
      N ell s parameters) :
    definition510Equation526PhysicalGluedCandidateClass
        N ell s parameters
        (definition510Equation526PhysicalPairClass pair) =
      Quotient.mk physicalLabeledMoleculeSetoid pair.gluedCandidate :=
  rfl

end

end Boltzmann.HardSphere
