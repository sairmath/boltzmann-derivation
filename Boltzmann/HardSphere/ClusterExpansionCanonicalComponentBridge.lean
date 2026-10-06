module

public import Boltzmann.HardSphere.ClusterExpansionCanonicalComponentFamily

/-!
# Canonical witnesses for the component-restriction consumer fields

The equation-(5.28) bridge consumes, for each component index of a
Lemma-5.5 indexed family, a component-restriction realization of the
component molecule and the matching of its particle labels with the
ambient labels.  At the canonical indexed component family both are
supplied canonically: the realization is the canonical naming realization
of the restriction, and the label matching is the canonical label clause.

Everything here is proved; no boundary is consumed.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open Boltzmann.Molecule
open Boltzmann.Molecule.ComponentRestrictionConstruction

noncomputable section

variable {N ell : ℕ}

/-- The canonical component-restriction realization of each member of the
canonical indexed component family. -/
def definition55Canonical_componentRestriction
    (ambient : Definition55FullOneLayerCMolecule N ell)
    (index : Definition55ComponentLabel
      (definition55AmbientComponentCount ambient)) :
    ComponentRestrictionRealization ambient.1.data
      ((definition55CanonicalIndexedComponentFamily
        ambient).component index).data
      {(definition55CanonicalIndexedComponentFamily
        ambient).componentEquiv index} :=
  canonicalComponentRestrictionRealization ambient.1.wellFormed
    {definition55AmbientComponentEnumeration ambient index}

/-- Through the canonical restriction realization, the particle labels of
each canonical component molecule are the ambient labels of the restricted
lines. -/
theorem definition55Canonical_componentLineLabel
    (ambient : Definition55FullOneLayerCMolecule N ell)
    (index : Definition55ComponentLabel
      (definition55AmbientComponentCount ambient))
    (line : ComponentRestrictionLine ambient.1.data
      (definition55Canonical_componentRestriction
        ambient index).sourceWellFormed.lineEndWellFormed
      {(definition55CanonicalIndexedComponentFamily
        ambient).componentEquiv index}) :
    ((definition55CanonicalIndexedComponentFamily
        ambient).component index).particleLabel
        ((definition55Canonical_componentRestriction
          ambient index).lineEquiv line) =
      ambient.1.particleLabel line.1 := by
  show definition55CanonicalComponentLabel ambient
      (definition55AmbientComponentEnumeration ambient index)
      (componentRestrictionLineNaming ambient.1.data
        ambient.1.wellFormed
        {definition55AmbientComponentEnumeration ambient index} line) =
    ambient.1.particleLabel line.1
  unfold definition55CanonicalComponentLabel
  rw [Equiv.symm_apply_apply]

end

end Boltzmann.HardSphere
