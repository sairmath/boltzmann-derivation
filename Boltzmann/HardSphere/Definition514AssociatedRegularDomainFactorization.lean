module

public import Boltzmann.Molecule.ComponentRestrictionContactCovariance
public import Boltzmann.HardSphere.Definition514AssociatedTimeDomainFactorization

/-!
# Exact regular-contact and time-domain factorization over actual parts

Locked source: arXiv:2408.07818v3, Definition 5.14 and Definition 7.3,
equations (7.3)--(7.5), with Remark 7.4, printed pages 49 and 64--65.

Every original C/O atom's strict regular-contact condition is equivalent
to those of all actual residual/single-root parts on literal inverse-edge
and inverse-atom state pullbacks. Complete coverage is DERIVED from the
existing actual atom Sigma equivalence, not supplied as an assumption.
Independent genuine branch presentations are allowed to swap both branches.

The same equivalence includes the exact strict real time domain. It does
not drop the parent inequalities, weaken the layer endpoints, identify a
C-only collision word with the original molecule, or assert that arbitrary
physical events are nongrazing. These are pointwise equivalences on the
regular locus, not singular-measure or associated-integral factorizations.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule

variable {parameters : Definition57Parameters} {ell : ℕ} {Q : Finset ℕ}
    (M : Definition57ExactFAtRoot parameters ell Q) (Hprev : Finset ℕ)
    {d : ℕ}
    (sourcePresentations : M.1.data.incidence.Definition73AtomBranchPresentationFamily)
    (componentPresentations : ∀ part : Option (Definition514SingleRoot M Hprev),
      (definition514ComponentPart M Hprev part).data.incidence.Definition73AtomBranchPresentationFamily)
    (state : Definition73AllEdgeRealAssociatedVariables d M.1.data.incidence)

local notation "Restriction" => definition514ActualComponentRestriction M Hprev

/-- The exact conjunction of all original atom regular-contact conditions
is equivalent to the conjunction on all actual complete component parts. -/
theorem definition514AllRegularContact_iff_componentContacts (testDiameter : ℝ) :
    (∀ atom, state ∈
      (sourcePresentations atom).definition73RegularContactStateSet testDiameter) ↔
      ∀ part : Option (Definition514SingleRoot M Hprev),
        ∀ atom : (definition514ComponentPart M Hprev part).data.incidence.Atom,
          ((Restriction) part).pullbackAllEdgeRealAssociatedState state ∈
            (componentPresentations part atom).definition73RegularContactStateSet
              testDiameter := by
  constructor
  · intro members part atom
    exact (((Restriction) part).definition73RegularContactStateSet_pullback_iff
      (componentPresentations part atom)
      (sourcePresentations (((Restriction) part).atomEquiv.symm atom).1)
      state testDiameter).mpr (members _)
  · intro members sourceAtom
    obtain ⟨⟨part, atom⟩, same⟩ :=
      (definition514ComponentAtomFamilyEquiv M Hprev).surjective sourceAtom
    have decoder : (((Restriction) part).atomEquiv.symm atom).1 = sourceAtom := by
      rw [definition514ActualComponentRestriction_atom_source]
      exact same
    have member := (((Restriction) part).definition73RegularContactStateSet_pullback_iff
      (componentPresentations part atom)
      (sourcePresentations (((Restriction) part).atomEquiv.symm atom).1)
      state testDiameter).mp (members part atom)
    exact Eq.mp (congrArg
      (fun original => state ∈
        (sourcePresentations original).definition73RegularContactStateSet testDiameter)
      decoder) member

/-- The ORIGINAL strict real time domain and all original regular-contact
conditions factor together, with unchanged layers, clocks and C/O kinds. -/
theorem definition514RegularTimeDomain_iff_componentRegularDomains
    (tau : PositiveLayerWidth) (testDiameter : ℝ) :
    (state.2 ∈ definition73RealAssociatedTimeDomain M.1.data.layers tau ∧
      ∀ atom, state ∈
        (sourcePresentations atom).definition73RegularContactStateSet testDiameter) ↔
      ∀ part : Option (Definition514SingleRoot M Hprev),
        let localState := ((Restriction) part).pullbackAllEdgeRealAssociatedState state
        localState.2 ∈ definition73RealAssociatedTimeDomain
            (definition514ComponentPart M Hprev part).data.layers tau ∧
          ∀ atom, localState ∈
            (componentPresentations part atom).definition73RegularContactStateSet
              testDiameter := by
  rw [definition514RealAssociatedTimeDomain_iff_componentDomains M Hprev tau state.2,
    definition514AllRegularContact_iff_componentContacts M Hprev sourcePresentations
      componentPresentations state testDiameter]
  constructor
  · rintro ⟨timeDomains, contacts⟩ part
    exact ⟨timeDomains part, contacts part⟩
  · intro members
    exact ⟨fun part => (members part).1, fun part => (members part).2⟩

end Boltzmann.HardSphere
