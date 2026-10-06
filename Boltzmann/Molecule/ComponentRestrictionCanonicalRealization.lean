module

public import Boltzmann.Molecule.ComponentRestrictionWellFormed
public import Boltzmann.Molecule.ComponentRestrictionLinePathWellFormed
public import Boltzmann.Molecule.ComponentRestriction

/-!
# The canonical component-restriction realization

The canonically named component restriction of a well-formed molecule is
itself a component-restriction realization: its carrier equivalences are
the canonical namings, and every transport law of the realization
interface is one of the proved naming lemmas.  This discharges, for the
canonical restriction target, the previously interface-only existence of a
`ComponentRestrictionRealization`.

Everything here is proved; no boundary is introduced.
-/

@[expose] public section

namespace Boltzmann.Molecule

namespace ComponentRestrictionConstruction

open ComponentRestrictionLinePathConstruction

noncomputable section

variable {source : MoleculeData} (hsource : source.WellFormed)
  (components : Finset source.incidence.MoleculeComponent)

/-- The canonical component restriction is a genuine component-restriction
realization of its source. -/
def canonicalComponentRestrictionRealization :
    ComponentRestrictionRealization source
      (componentRestrictionData source hsource components) components where
  sourceWellFormed := hsource
  targetWellFormed := canonicalRestrictionWellFormed hsource components
  atomEquiv := componentRestrictionAtomNaming source components
  edgeEquiv := componentRestrictionEdgeNaming source components
  portEquiv := componentRestrictionPortNaming source components
  lineEquiv := componentRestrictionLineNaming source hsource components
  linkEquiv := componentRestrictionLinkNaming source components
  atomKind_map atom := atomKind_naming hsource components atom
  edgeForm_map edge := edgeForm_naming hsource components edge
  portEdge_map port := portEdge_naming hsource components port
  portAtom_map port := portAtom_naming hsource components port
  portSide_map port := portSide_naming hsource components port
  lineOfEdge_map edge := lineOfEdge_naming hsource components edge
  bounds_eq := rfl
  atomLayer_map atom := by
    simp only [componentRestrictionData, componentRestrictionLayers,
      AtomLayer.cast]
    exact congrArg (fun a => source.layers.atomLayer a.1)
      (Equiv.symm_apply_apply
        (componentRestrictionAtomNaming source components) atom)
  startLayer_map line := by
    simp only [componentRestrictionData, componentRestrictionLayers,
      AtomLayer.cast]
    exact congrArg (fun l => source.layers.startLayer l.1)
      (Equiv.symm_apply_apply
        (componentRestrictionLineNaming source hsource components) line)
  finishLayer_map line := by
    simp only [componentRestrictionData, componentRestrictionLayers,
      FinishLayer.cast]
    exact congrArg (fun l => source.layers.finishLayer l.1)
      (Equiv.symm_apply_apply
        (componentRestrictionLineNaming source hsource components) line)
  bottomEndEquiv := bottomEndNaming hsource components
  bottomEndEquiv_edge endEdge := bottomEndNaming_edge hsource components
    endEdge
  topEndEquiv := topEndNaming hsource components
  topEndEquiv_edge endEdge := topEndNaming_edge hsource components endEdge
  bottomEndOf_map line := bottomEndOf_naming hsource components line
  topEndOf_map line := topEndOf_naming hsource components line
  linkEnds_map link := linkEnds_naming hsource components link

/-- Realizability of the canonical component restriction, in the
proposition-valued form consumed by downstream interfaces. -/
theorem realizesMoleculeComponentRestriction_canonical :
    RealizesMoleculeComponentRestriction source
      (componentRestrictionData source hsource components) components :=
  ⟨canonicalComponentRestrictionRealization hsource components⟩

end

end ComponentRestrictionConstruction

end Boltzmann.Molecule
