module

public import Boltzmann.HardSphere.ClusterExpansionExactComponentRealization
public import Boltzmann.Molecule.ComponentRestrictionContactCovariance
public import Boltzmann.Molecule.ComponentRestrictionTimeDomain
public import Boltzmann.Molecule.DisjointUnionComponents

/-!
# Original associated-state coordinates for every exact component family

The original edge and atom carriers are the dependent sums of their genuine
complete-component restrictions. Thus arbitrary all-edge phases and real
atom clocks are equivalent to their literal component restrictions. Empty
particle-line edges are retained. These are proved coordinate equivalences;
no regularity, time-domain, trajectory, dynamics or measure factorization
is assumed or concluded by this construction.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Section5ActualAE.Topological
open Classical Boltzmann.Molecule
noncomputable section

variable {N ell k : ℕ} {ambient : Definition55FullOneLayerCMolecule N ell}
  (family : Definition55IndexedComponentFamily (k := k)
    (Definition55ExactComponentRealization N ell) ambient)
  (restrictions : ∀ index, ComponentRestrictionRealization ambient.1.data
    (family.component index).data {family.componentEquiv index})

private def ownerFiberFamilyEquiv {Carrier : Type} (owner : Carrier → ambient.1.data.incidence.MoleculeComponent) :
    (Σ index : Definition55ComponentLabel k, {value : Carrier // owner value = family.componentEquiv index}) ≃
      Carrier :=
  Equiv.ofBijective (fun entry => entry.2.1) ⟨by
    rintro ⟨first, firstValue⟩ ⟨second, secondValue⟩ equal
    change firstValue.1 = secondValue.1 at equal
    have indices : first = second := family.componentEquiv.injective
      (firstValue.2.symm.trans ((congrArg owner equal).trans secondValue.2))
    subst second
    have values : firstValue = secondValue := Subtype.ext equal
    cases values
    rfl, by
    intro value
    exact ⟨⟨family.componentEquiv.symm (owner value), value,
      (family.componentEquiv.apply_symm_apply (owner value)).symm⟩, rfl⟩⟩

private theorem atom_mem_component_iff
    (component : ambient.1.data.incidence.MoleculeComponent) (atom : ambient.1.data.incidence.Atom) :
    atom ∈ ambient.1.data.atomsInMoleculeComponents {component} ↔
      ambient.1.data.incidence.moleculeComponentOfAtom ambient.1.wellFormed.atomsHaveTwoBottomPorts atom = component := by
  rw [ambient.1.data.mem_atomsInMoleculeComponents_iff]
  constructor
  · rintro ⟨edge, side, member, incident⟩
    change ambient.1.data.incidence.moleculeComponentOfEdge edge ∈ {component} at member
    rw [ambient.1.data.incidence.moleculeComponentOfEdge_eq_componentOfAtom_of_incidence
      ambient.1.wellFormed.atomsHaveTwoBottomPorts atom side edge incident] at member
    exact Finset.mem_singleton.mp member
  · intro owner
    let ports := ambient.1.data.incidence.bottomPortPair ambient.1.wellFormed.atomsHaveTwoBottomPorts atom
    refine ⟨ambient.1.data.incidence.portEdge ports.first, .bottom, ?_,
      RawIncidence.edgeAtAtomOnBottom_portEdge ports.first_mem⟩
    exact Finset.mem_singleton.mpr owner

/-- Genuine complete component edges partition ALL original edges,
including the original edges on empty particle lines. -/
def exactComponentEdgeFamilyEquiv :
    (Σ index : Definition55ComponentLabel k, (family.component index).data.incidence.Edge) ≃
      ambient.1.data.incidence.Edge :=
  (Equiv.sigmaCongrRight fun index => (restrictions index).edgeEquiv.symm.trans
    (Equiv.subtypeEquivRight fun edge => by
      rw [ambient.1.data.mem_edgesInMoleculeComponents_iff]
      exact Finset.mem_singleton)).trans
    (ownerFiberFamilyEquiv family ambient.1.data.incidence.moleculeComponentOfEdge)

/-- The original edge identity is exactly the given restriction decoder. -/
theorem exactComponentEdgeFamilyEquiv_apply
    (entry : Σ index : Definition55ComponentLabel k, (family.component index).data.incidence.Edge) :
    exactComponentEdgeFamilyEquiv family restrictions entry =
      ((restrictions entry.1).edgeEquiv.symm entry.2).1 := rfl

/-- Genuine complete component atoms partition ALL original atoms,
using the existing incidence-defined component owner. -/
def exactComponentAtomFamilyEquiv :
    (Σ index : Definition55ComponentLabel k, (family.component index).data.incidence.Atom) ≃
      ambient.1.data.incidence.Atom :=
  (Equiv.sigmaCongrRight fun index => (restrictions index).atomEquiv.symm.trans
    (Equiv.subtypeEquivRight fun atom => atom_mem_component_iff (family.componentEquiv index) atom)).trans
    (ownerFiberFamilyEquiv family
      (ambient.1.data.incidence.moleculeComponentOfAtom ambient.1.wellFormed.atomsHaveTwoBottomPorts))

/-- The original atom identity is exactly the given restriction decoder. -/
theorem exactComponentAtomFamilyEquiv_apply
    (entry : Σ index : Definition55ComponentLabel k, (family.component index).data.incidence.Atom) :
    exactComponentAtomFamilyEquiv family restrictions entry =
      ((restrictions entry.1).atomEquiv.symm entry.2).1 := rfl

/-- The complete original phase/time state is equivalent to its actual
component states. The inverse reconstructs each original edge and atom
through its unique component owner, without compatibility premises. -/
def exactComponentStateEquiv (d : ℕ) :
    Definition73AllEdgeRealAssociatedVariables d ambient.1.data.incidence ≃
      (∀ index : Definition55ComponentLabel k,
        Definition73AllEdgeRealAssociatedVariables d (family.component index).data.incidence) where
  toFun state index := (restrictions index).pullbackAllEdgeRealAssociatedState state
  invFun states :=
    (fun edge => let entry := (exactComponentEdgeFamilyEquiv family restrictions).symm edge
      (states entry.1).1 entry.2,
     fun atom => let entry := (exactComponentAtomFamilyEquiv family restrictions).symm atom
      (states entry.1).2 entry.2)
  left_inv state := by
    apply Prod.ext
    · funext edge
      change state.1 (((restrictions
        ((exactComponentEdgeFamilyEquiv family restrictions).symm edge).1).edgeEquiv.symm
        ((exactComponentEdgeFamilyEquiv family restrictions).symm edge).2).1) = state.1 edge
      exact congrArg state.1 ((exactComponentEdgeFamilyEquiv family restrictions).apply_symm_apply edge)
    · funext atom
      change state.2 (((restrictions
        ((exactComponentAtomFamilyEquiv family restrictions).symm atom).1).atomEquiv.symm
        ((exactComponentAtomFamilyEquiv family restrictions).symm atom).2).1) = state.2 atom
      exact congrArg state.2 ((exactComponentAtomFamilyEquiv family restrictions).apply_symm_apply atom)
  right_inv states := by
    funext index
    apply Prod.ext
    · funext edge
      change (fun entry : Σ index, (family.component index).data.incidence.Edge =>
        (states entry.1).1 entry.2) ((exactComponentEdgeFamilyEquiv family restrictions).symm
          ((restrictions index).edgeEquiv.symm edge).1) = _
      rw [← exactComponentEdgeFamilyEquiv_apply family restrictions ⟨index, edge⟩,
        Equiv.symm_apply_apply]
    · funext atom
      change (fun entry : Σ index, (family.component index).data.incidence.Atom =>
        (states entry.1).2 entry.2) ((exactComponentAtomFamilyEquiv family restrictions).symm
          ((restrictions index).atomEquiv.symm atom).1) = _
      rw [← exactComponentAtomFamilyEquiv_apply family restrictions ⟨index, atom⟩,
        Equiv.symm_apply_apply]

/-- Every reconstructed local state is literally the supplied component
state, with the original atom and edge pullbacks. -/
theorem exactComponentStateEquiv_symm_pullback (d : ℕ)
    (states : ∀ index : Definition55ComponentLabel k,
      Definition73AllEdgeRealAssociatedVariables d (family.component index).data.incidence)
    (index : Definition55ComponentLabel k) :
    (restrictions index).pullbackAllEdgeRealAssociatedState
        ((exactComponentStateEquiv family restrictions d).symm states) = states index :=
  congrFun ((exactComponentStateEquiv family restrictions d).apply_symm_apply states) index

end
end Boltzmann.HardSphere.Section5ActualAE.Topological
