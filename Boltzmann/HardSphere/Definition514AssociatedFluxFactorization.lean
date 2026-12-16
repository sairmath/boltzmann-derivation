module

public import Boltzmann.Molecule.ComponentRestrictionContactCovariance
public import Boltzmann.HardSphere.Definition514AssociatedAtomCarrierGluing

/-!
# Original Definition 5.14 atom-flux factorization

Locked source: arXiv:2408.07818v3, Definition 5.14 and the component
decomposition in Proposition 5.16, printed pages 49--51, together with
Definition 7.3(1)--(2), equations (7.3)--(7.4), printed pages 64--65.

The source is the ORIGINAL exact F-molecule, potentially containing both
C- and O-atoms. The factors on each actual residual/single-root part read
the literal inverse-edge/atom pullback of one arbitrary original state.
The genuine source and component branch presentations are independently
supplied; no slot or phase alignment is required.

Termwise incoming-flux and radial-factor covariance is applied BEFORE
reindexing. The existing Definition 5.14 atom Sigma equivalence partitions
every original atom exactly once across ALL Option-indexed parts. It is
not an assumed partition, nor a subset of C-atoms or collision-word atoms.
Empty residuals, atom-free parts and empty source products are retained.

The two products are proved separately. No contact condition identifies
radial and printed flux off contact; no dynamics, local semantic oracle,
global Jacobian, measure/integral factorization or Proposition 7.5 is claimed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule Classical
open scoped ENNReal BigOperators

noncomputable section

variable {parameters : Definition57Parameters} {ell : ℕ} {Q : Finset ℕ}
    (M : Definition57ExactFAtRoot parameters ell Q) (Hprev : Finset ℕ)
    {d : ℕ}
    (sourcePresentations : M.1.data.incidence.Definition73AtomBranchPresentationFamily)
    (componentPresentations : ∀ part : Option (Definition514SingleRoot M Hprev),
      (definition514ComponentPart M Hprev part).data.incidence.Definition73AtomBranchPresentationFamily)
    (state : Definition73AllEdgeRealAssociatedVariables d M.1.data.incidence)

local notation "Restriction" => definition514ActualComponentRestriction M Hprev
local notation "AtomFamily" => definition514ComponentAtomFamilyEquiv M Hprev

/-- Every original printed incoming-flux factor occurs exactly once in
the product over ALL actual Definition 5.14 parts, evaluated on literal
restricted states and arbitrary independent genuine presentations. -/
theorem definition514AssociatedIncomingFlux_prod_eq_components (testDiameter : ℝ) :
    (∏ atom : M.1.data.incidence.Atom,
      definition73IncomingFlux testDiameter
        (state.2 atom, (sourcePresentations atom).incomingPhasePair state.1)) =
      ∏ part : Option (Definition514SingleRoot M Hprev),
        ∏ atom : (definition514ComponentPart M Hprev part).data.incidence.Atom,
          definition73IncomingFlux testDiameter
            ((((Restriction) part).pullbackAllEdgeRealAssociatedState state).2 atom,
              (componentPresentations part atom).incomingPhasePair
                (((Restriction) part).pullbackAllEdgeRealAssociatedState state).1) := by
  let factor : M.1.data.incidence.Atom → ℝ≥0∞ := fun atom =>
    definition73IncomingFlux testDiameter
      (state.2 atom, (sourcePresentations atom).incomingPhasePair state.1)
  have termwise (part : Option (Definition514SingleRoot M Hprev))
      (atom : (definition514ComponentPart M Hprev part).data.incidence.Atom) :
      factor ((AtomFamily) ⟨part, atom⟩) =
        definition73IncomingFlux testDiameter
          ((((Restriction) part).pullbackAllEdgeRealAssociatedState state).2 atom,
            (componentPresentations part atom).incomingPhasePair
              (((Restriction) part).pullbackAllEdgeRealAssociatedState state).1) := by
    have equality := ((Restriction) part).definition73IncomingFlux_pullback
      (componentPresentations part atom)
      (sourcePresentations (((Restriction) part).atomEquiv.symm atom).1)
      state testDiameter
    exact (congrArg factor
      (definition514ActualComponentRestriction_atom_source M Hprev part atom).symm).trans
        equality.symm
  have partition := (AtomFamily).prod_comp factor
  rw [Fintype.prod_sigma] at partition
  calc
    _ = ∏ part : Option (Definition514SingleRoot M Hprev),
        ∏ atom : (definition514ComponentPart M Hprev part).data.incidence.Atom,
          factor ((AtomFamily) ⟨part, atom⟩) := partition.symm
    _ = _ := by
      apply Fintype.prod_congr
      intro part
      apply Fintype.prod_congr
      intro atom
      exact termwise part atom

/-- The genuine radial time-to-radius factor product separately splits
over the same COMPLETE original atom partition. This statement does not
replace radial factors by printed flux or assert a global Jacobian. -/
theorem definition514AssociatedRadialFlux_prod_eq_components :
    (∏ atom : M.1.data.incidence.Atom,
      let incoming := (sourcePresentations atom).incomingPhasePair state.1
      definition73RadialFlux (incoming.1.1 - incoming.2.1)
        (incoming.1.2 - incoming.2.2) (state.2 atom)) =
      ∏ part : Option (Definition514SingleRoot M Hprev),
        ∏ atom : (definition514ComponentPart M Hprev part).data.incidence.Atom,
          let localState := ((Restriction) part).pullbackAllEdgeRealAssociatedState state
          let incoming := (componentPresentations part atom).incomingPhasePair localState.1
          definition73RadialFlux (incoming.1.1 - incoming.2.1)
            (incoming.1.2 - incoming.2.2) (localState.2 atom) := by
  let factor : M.1.data.incidence.Atom → ℝ≥0∞ := fun atom =>
    let incoming := (sourcePresentations atom).incomingPhasePair state.1
    definition73RadialFlux (incoming.1.1 - incoming.2.1)
      (incoming.1.2 - incoming.2.2) (state.2 atom)
  have termwise (part : Option (Definition514SingleRoot M Hprev))
      (atom : (definition514ComponentPart M Hprev part).data.incidence.Atom) :
      factor ((AtomFamily) ⟨part, atom⟩) =
        let localState := ((Restriction) part).pullbackAllEdgeRealAssociatedState state
        let incoming := (componentPresentations part atom).incomingPhasePair localState.1
        definition73RadialFlux (incoming.1.1 - incoming.2.1)
          (incoming.1.2 - incoming.2.2) (localState.2 atom) := by
    have equality := ((Restriction) part).definition73RadialFlux_pullback
      (componentPresentations part atom)
      (sourcePresentations (((Restriction) part).atomEquiv.symm atom).1) state
    exact (congrArg factor
      (definition514ActualComponentRestriction_atom_source M Hprev part atom).symm).trans
        equality.symm
  have partition := (AtomFamily).prod_comp factor
  rw [Fintype.prod_sigma] at partition
  calc
    _ = ∏ part : Option (Definition514SingleRoot M Hprev),
        ∏ atom : (definition514ComponentPart M Hprev part).data.incidence.Atom,
          factor ((AtomFamily) ⟨part, atom⟩) := partition.symm
    _ = _ := by
      apply Fintype.prod_congr
      intro part
      apply Fintype.prod_congr
      intro atom
      exact termwise part atom

end

end Boltzmann.HardSphere
