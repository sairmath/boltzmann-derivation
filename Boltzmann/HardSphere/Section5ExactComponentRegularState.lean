module

public import Boltzmann.HardSphere.Section5ExactComponentStateCoordinates

/-!
# Genuine component states glue the original regular contacts and clocks

The proved exact component coordinates reconstruct every original phase
and atom time. Existing regular-contact covariance and strict-domain
restriction identities then give the reverse global implications. Parent
bonds stay in one actual complete component by the existing closure
theorem. No global regularity or time-domain premise is supplied.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Section5ActualAE.Topological
open Classical Boltzmann.Molecule
noncomputable section

variable {N ell k d : ℕ} {ambient : Definition55FullOneLayerCMolecule N ell}
  (family : Definition55IndexedComponentFamily (k := k)
    (Definition55ExactComponentRealization N ell) ambient)
  (restrictions : ∀ index, ComponentRestrictionRealization ambient.1.data
    (family.component index).data {family.componentEquiv index})
  (states : ∀ index : Definition55ComponentLabel k,
    Definition73AllEdgeRealAssociatedVariables d (family.component index).data.incidence)

/-- Actual regularity of every component state gives regularity of every
original ambient C/O contact after the proved exact state gluing. -/
theorem exactComponentStateEquiv_symm_regular
    (sourcePresentations : ambient.1.data.incidence.Definition73AtomBranchPresentationFamily)
    (presentations : ∀ index, (family.component index).data.incidence.Definition73AtomBranchPresentationFamily)
    (epsilon : ℝ)
    (regular : ∀ index atom, states index ∈ (presentations index atom).definition73RegularContactStateSet epsilon) :
    ∀ atom, (exactComponentStateEquiv family restrictions d).symm states ∈
      (sourcePresentations atom).definition73RegularContactStateSet epsilon := by
  intro atom
  obtain ⟨⟨index, localAtom⟩, rfl⟩ := (exactComponentAtomFamilyEquiv family restrictions).surjective atom
  apply ((restrictions index).definition73RegularContactStateSet_pullback_iff
    (presentations index localAtom) (sourcePresentations _)
    ((exactComponentStateEquiv family restrictions d).symm states) epsilon).mp
  rw [exactComponentStateEquiv_symm_pullback]
  exact regular index localAtom

/-- Every original strict layer window and parent-time inequality follows
from those of ALL genuine component states. Parent closure is derived from
the actual restriction, including the original closed layer conventions. -/
theorem exactComponentStateEquiv_symm_timeDomain
    (tau : PositiveLayerWidth)
    (domains : ∀ index, (states index).2 ∈
      definition73RealAssociatedTimeDomain (family.component index).data.layers tau) :
    ((exactComponentStateEquiv family restrictions d).symm states).2 ∈
      definition73RealAssociatedTimeDomain ambient.1.data.layers tau := by
  let state := (exactComponentStateEquiv family restrictions d).symm states
  have localDomains (index : Definition55ComponentLabel k) :
      ((restrictions index).pullbackAllEdgeRealAssociatedState state).2 ∈
        definition73RealAssociatedTimeDomain (family.component index).data.layers tau := by
    rw [exactComponentStateEquiv_symm_pullback]
    exact domains index
  have localLaws (index : Definition55ComponentLabel k) :=
    ((restrictions index).pullbackRealAtomTimes_mem_realAssociatedTimeDomain_iff tau state.2).mp
      (localDomains index)
  constructor
  · intro atom
    obtain ⟨⟨index, localAtom⟩, rfl⟩ := (exactComponentAtomFamilyEquiv family restrictions).surjective atom
    exact (localLaws index).1 ((restrictions index).atomEquiv.symm localAtom)
  · intro parent child related
    obtain ⟨⟨index, localParent⟩, rfl⟩ := (exactComponentAtomFamilyEquiv family restrictions).surjective parent
    let retainedParent := (restrictions index).atomEquiv.symm localParent
    have childMember := ((restrictions index).atom_mem_iff_of_parent related).mp retainedParent.2
    exact (localLaws index).2 retainedParent ⟨child, childMember⟩ related

end
end Boltzmann.HardSphere.Section5ActualAE.Topological
