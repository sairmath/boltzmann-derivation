module

public import Boltzmann.Molecule.ComponentRestrictionCanonicalRealization
public import Boltzmann.Molecule.ComponentRestrictionDeletedClusters
public import Boltzmann.Molecule.Section15NativeConnectivity

/-!
# Actual complete-component qualification for Section 15

The target is the existing canonical restriction, not a supplied realization.
Every original edge form is retained; fullness is inherited only from an
explicit full source. A singleton selected native component has exactly one
native component, including when it is an isolated empty line. An actual
retained atom separately proves nonemptiness and excludes empty ends.

These statements do not select a layer, change fixed ends to free ends,
construct a physical subsystem certificate, or assert a Section 15 gain.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ComponentRestrictionConstruction
noncomputable section
open Classical

variable {source : MoleculeData} (wf : source.WellFormed)
  (components : Finset source.incidence.MoleculeComponent)

/-- Literal original edge forms, including fixed/free and empty ends. -/
theorem section15Component_edgeForm (edge : (componentRestrictionData source wf components).incidence.Edge) :
    (componentRestrictionData source wf components).incidence.edgeForm edge =
      source.incidence.edgeForm
        ((canonicalComponentRestrictionRealization wf components).edgeEquiv.symm edge).1 := by
  simpa only [Equiv.apply_symm_apply] using
    (canonicalComponentRestrictionRealization wf components).edgeForm_map
      ((canonicalComponentRestrictionRealization wf components).edgeEquiv.symm edge)

/-- No C-atom is manufactured or omitted within the retained atom subtype. -/
theorem section15Component_allC (allC : source.IsCMolecule) :
    (componentRestrictionData source wf components).IsCMolecule := by
  intro atom
  have kind := (canonicalComponentRestrictionRealization wf components).atomKind_map
    ((canonicalComponentRestrictionRealization wf components).atomEquiv.symm atom)
  rw [Equiv.apply_symm_apply] at kind
  exact kind.trans (allC _)

/-- A genuine full source has a full complete-component restriction. -/
theorem section15Component_full (full : source.incidence.IsFull) :
    (componentRestrictionData source wf components).incidence.IsFull := by
  rw [RawIncidence.isFull_iff_no_fixedEnd] at full ⊢
  intro edge fixed
  exact full _ ((section15Component_edgeForm wf components edge).symm.trans fixed)

/-- Complete-component restriction inherits NoTwo through literal ports
and maximal segments. No C-only simplification or target NoTwo is assumed. -/
theorem section15Component_noTwo (noTwo : source.incidence.NoTwoOvSegments) :
    (componentRestrictionData source wf components).incidence.NoTwoOvSegments := by
  let actual := canonicalComponentRestrictionRealization wf components
  let target := (componentRestrictionData source wf components).incidence
  have portAtom (port : target.Port) :
      (actual.atomEquiv.symm (target.portAtom port)).1 =
        source.incidence.portAtom (actual.portEquiv.symm port).1 := by
    have mapped := actual.portAtom_map (actual.portEquiv.symm port)
    rw [Equiv.apply_symm_apply] at mapped
    exact congrArg Subtype.val ((congrArg actual.atomEquiv.symm mapped).trans
      (Equiv.symm_apply_apply _ _))
  have portEdge (port : target.Port) :
      (actual.edgeEquiv.symm (target.portEdge port)).1 =
        source.incidence.portEdge (actual.portEquiv.symm port).1 := by
    have mapped := actual.portEdge_map (actual.portEquiv.symm port)
    rw [Equiv.apply_symm_apply] at mapped
    exact congrArg Subtype.val ((congrArg actual.edgeEquiv.symm mapped).trans
      (Equiv.symm_apply_apply _ _))
  have segment (edge : target.Edge) (atom : target.Atom)
      (member : atom ∈ target.segmentAtoms edge) :
      (actual.atomEquiv.symm atom).1 ∈
        source.incidence.segmentAtoms (actual.edgeEquiv.symm edge).1 := by
    obtain ⟨port, atAtom, connected⟩ := (target.mem_segmentAtoms edge atom).mp member
    apply (source.incidence.mem_segmentAtoms _ _).mpr
    refine ⟨(actual.portEquiv.symm port).1, ?_, ?_⟩
    · exact (portAtom port).symm.trans (congrArg (fun a => (actual.atomEquiv.symm a).1) atAtom)
    · simpa only [portEdge] using actual.sameMaximalOvSegment_reflect connected
  intro a b different e f ae be af bf
  have same := noTwo (actual.atomEquiv.symm a).1 (actual.atomEquiv.symm b).1
    (fun equal => different (actual.atomEquiv.symm.injective (Subtype.ext equal)))
    (actual.edgeEquiv.symm e).1 (actual.edgeEquiv.symm f).1
    (segment e a ae) (segment e b be) (segment f a af) (segment f b bf)
  have mapped := actual.sameMaximalOvSegment_map
    (actual.edgeEquiv.symm e).2 (actual.edgeEquiv.symm f).2 same
  change target.SameMaximalOvSegment (actual.edgeEquiv (actual.edgeEquiv.symm e))
    (actual.edgeEquiv (actual.edgeEquiv.symm f)) at mapped
  simpa only [Equiv.apply_symm_apply] using mapped

/-- One selected ORIGINAL native component gives at most one target component. -/
theorem section15Component_singleton_native (component : source.incidence.MoleculeComponent) :
    Subsingleton (componentRestrictionData source wf {component}).incidence.MoleculeComponent := by
  let actual := canonicalComponentRestrictionRealization wf {component}
  refine ⟨fun first second => actual.moleculeComponentEquivSelectedSource.injective ?_⟩
  apply Subtype.ext
  exact (Finset.mem_singleton.mp (actual.moleculeComponentEquivSelectedSource first).2).trans
    (Finset.mem_singleton.mp (actual.moleculeComponentEquivSelectedSource second).2).symm

/-- A literal retained source atom remains an actual target atom. -/
theorem section15Component_atom_nonempty
    (nonempty : (source.atomsInMoleculeComponents components).Nonempty) :
    Nonempty (componentRestrictionData source wf components).incidence.Atom := by
  obtain ⟨atom, retained⟩ := nonempty
  exact ⟨(canonicalComponentRestrictionRealization wf components).atomEquiv ⟨atom, retained⟩⟩

/-- Empty spectator edges cannot occur in a selected atom-bearing component. -/
theorem section15Component_singleton_no_empty (component : source.incidence.MoleculeComponent)
    (nonempty : (source.atomsInMoleculeComponents {component}).Nonempty) :
    (componentRestrictionData source wf {component}).incidence.emptyEndEdges = ∅ := by
  obtain ⟨atom⟩ := section15Component_atom_nonempty wf {component} nonempty
  let actual := canonicalComponentRestrictionRealization wf {component}
  exact (componentRestrictionData source wf {component}).incidence.section15_native_connected_no_empty
    actual.targetWellFormed.linePathWellFormed actual.targetWellFormed.atomsHaveTwoBottomPorts
    (section15Component_singleton_native wf component) atom

end
end Boltzmann.Molecule.ComponentRestrictionConstruction
