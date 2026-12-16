module

public import Boltzmann.Molecule.ComponentRestrictionTimeDomain
public import Boltzmann.HardSphere.Definition514AssociatedAtomCarrierGluing

/-!
# The strict associated domain over the actual Definition 5.14 parts

Locked source: arXiv:2408.07818v3, Definition 5.14 and Definition 7.3(3),
equation (7.5).

The original real atom-time tuple belongs to the strict associated domain
exactly when its literal inverse-atom pullback belongs to the domain of
EVERY actual residual or single-root component part. Complete coverage of
the original atoms comes from the actual complete-component decomposition.
Every original parent pair lies in one such part, because retention in a
complete component is constant across its actual parent bond.

The molecule is the original general exact F-molecule: both C-atoms and
O-atoms are included, with unchanged physical layers, real clocks and
positive layer width. Empty parts impose precisely their vacuous atom
conditions. No collision-word replacement, dynamics, event alignment,
independent partition assumption or measure factorization is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule

variable {parameters : Definition57Parameters} {ell : ℕ} {Q : Finset ℕ}
    (M : Definition57ExactFAtRoot parameters ell Q) (Hprev : Finset ℕ)

/-- Exact factorization of the strict real associated time domain over the
actual Definition-5.14 components, using their literal atom decoders. -/
theorem definition514RealAssociatedTimeDomain_iff_componentDomains
    (tau : PositiveLayerWidth) (times : Definition73RealAtomTimes M.1.data.incidence) :
    times ∈ definition73RealAssociatedTimeDomain M.1.data.layers tau ↔
      ∀ part : Option (Definition514SingleRoot M Hprev),
        (fun atom => times
          ((definition514ActualComponentRestriction M Hprev part).atomEquiv.symm atom).1) ∈
          definition73RealAssociatedTimeDomain
            (definition514ComponentPart M Hprev part).data.layers tau := by
  constructor
  · intro member part
    exact (definition514ActualComponentRestriction M Hprev part
      ).pullbackRealAtomTimes_mem_realAssociatedTimeDomain tau times member
  · intro members
    have componentFacts (part : Option (Definition514SingleRoot M Hprev)) :=
      ((definition514ActualComponentRestriction M Hprev part
        ).pullbackRealAtomTimes_mem_realAssociatedTimeDomain_iff tau times).mp
        (members part)
    constructor
    · intro atom
      obtain ⟨part, ownerMem⟩ := definition514ActualComponentSet_owner_exists M Hprev
        (definition514AmbientAtomOwnerComponent M atom)
      have atomMem : atom ∈ M.1.data.atomsInMoleculeComponents
          (definition514ActualComponentSet M Hprev part) :=
        (definition514AmbientAtom_mem_components_iff_owner M
          (definition514ActualComponentSet M Hprev part) atom).mpr ownerMem
      exact (componentFacts part).1 ⟨atom, atomMem⟩
    · intro parent child related
      obtain ⟨part, ownerMem⟩ := definition514ActualComponentSet_owner_exists M Hprev
        (definition514AmbientAtomOwnerComponent M parent)
      have parentMem : parent ∈ M.1.data.atomsInMoleculeComponents
          (definition514ActualComponentSet M Hprev part) :=
        (definition514AmbientAtom_mem_components_iff_owner M
          (definition514ActualComponentSet M Hprev part) parent).mpr ownerMem
      have childMem : child ∈ M.1.data.atomsInMoleculeComponents
          (definition514ActualComponentSet M Hprev part) :=
        ((definition514ActualComponentRestriction M Hprev part
          ).atom_mem_iff_of_parent related).mp parentMem
      exact (componentFacts part).2 ⟨parent, parentMem⟩ ⟨child, childMem⟩ related

end Boltzmann.HardSphere
