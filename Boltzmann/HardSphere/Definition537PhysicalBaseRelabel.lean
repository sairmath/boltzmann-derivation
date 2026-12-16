module

public import Boltzmann.HardSphere.Definition537BaseMoleculeRelabelBridge
public import Boltzmann.HardSphere.ExactPenrosePhysicalEquation525Carrier

/-!
# Relabeling the equation-(5.25) physical base

The third of the four ingredients the equation-(5.25) created predicate needs.
The predicate asks for a physical base, a selection forest over it, a schedule,
and a creation trace; the schedule and the trace are already transportable, and
this file adds the base.

The physical base is a full one-layer C-molecule with two further certificates
stacked on it: no initial links, and every exact component within the printed
particle and recollision bounds.  Both read the molecule only through its
incidence structure and well-formedness, which relabeling leaves definitionally
unchanged, so both come along with no argument.  Fullness of the particle set
was already handled when the underlying molecule was relabeled.

The projection to the underlying full molecule commutes with relabeling
definitionally, which is what downstream uses need, since the Penrose forest and
every creation trace are formed on that projection rather than on the physical
base itself.

This does not complete the created predicate: the selection forest is still not
transported, and the split transport needs its source representative and its
retained/discarded restriction realization on top of that.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open Boltzmann.Molecule

set_option autoImplicit false

noncomputable section

variable {N ell s : ℕ} {parameters : Definition57Parameters} {sigma : Equiv.Perm ℕ}

/-- Relabel the equation-(5.25) physical base by an admissible ambient
normalization permutation.

Both stacked certificates transport with no argument: the no-initial-link
condition is a statement about the incidence link count, and the component
bounds read the incidence structure and the well-formedness certificate, none of
which relabeling moves. -/
def definition537RelabelPhysicalBase
    (admissible : Definition537AmbientNormalizationPermutation N s sigma)
    (base : Definition510Equation525PhysicalBase N ell parameters) :
    Definition510Equation525PhysicalBase N ell parameters :=
  ⟨⟨⟨definition53RelabelOneLayerCMolecule admissible.toParticleLabelPerm
        base.1.1.1,
      base.1.1.2⟩,
    definition53RelabelOneLayerCMolecule_particleSet_full
      admissible.toParticleLabelPerm base.1.1.1 base.1.2⟩,
    base.2⟩

@[simp]
theorem definition537RelabelPhysicalBase_data
    (admissible : Definition537AmbientNormalizationPermutation N s sigma)
    (base : Definition510Equation525PhysicalBase N ell parameters) :
    (definition537RelabelPhysicalBase admissible base).1.1.1.data =
      base.1.1.1.data := rfl

/-- The projection to the underlying full one-layer C-molecule commutes with
relabeling.

The Penrose forest and every creation trace are formed on this projection, so
this is the square the downstream transports need. -/
theorem definition510Equation525PhysicalUnderlyingBase_relabel
    (admissible : Definition537AmbientNormalizationPermutation N s sigma)
    (base : Definition510Equation525PhysicalBase N ell parameters) :
    definition510Equation525PhysicalUnderlyingBase
        (definition537RelabelPhysicalBase admissible base) =
      definition537RelabelFullOneLayerCMolecule admissible
        (definition510Equation525PhysicalUnderlyingBase base) := rfl

/-- Consequently the base labeled molecule of the relabeled physical base is the
relabeling of the base labeled molecule. -/
theorem definition510BaseLabeledMolecule_relabelPhysicalBase
    (admissible : Definition537AmbientNormalizationPermutation N s sigma)
    (base : Definition510Equation525PhysicalBase N ell parameters) :
    definition510BaseLabeledMolecule
        (definition510Equation525PhysicalUnderlyingBase
          (definition537RelabelPhysicalBase admissible base)) =
      LabeledMolecule.postcomposeLabels
        (definition510BaseLabeledMolecule
          (definition510Equation525PhysicalUnderlyingBase base)) sigma := rfl

end

end Boltzmann.HardSphere
