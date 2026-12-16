module

public import Boltzmann.HardSphere.Definition514AssociatedStateCoordinates
public import Boltzmann.Molecule.Definition73FullRealAssociatedCoordinates

/-!
# Original full associated coordinates over the actual component parts

Locked source: arXiv:2408.07818v3, Definitions 3.2 and 5.14, and
Definition 7.3(1), (4), with the explicit full-molecule setting of
Proposition 7.5, printed pages 26, 49 and 64--65.

Fullness of the ORIGINAL molecule is an explicit hypothesis. It is not a
consequence asserted here of the Definition-5.7 representative predicate.
Every actual component is then full by its literal primitive edge-form
reader. The existing original full-real star/all-edge chart, the exact
component state chart, and the inverse component full-real charts give a
measurable equivalence on the ORIGINAL associated-variable carriers.

The phase reader decodes the very same original raw edge, and the clock
reader decodes the very same original atom. All real clock values,
including negative values, every empty end and every empty part remain
included. No contact, dynamics, time-domain, schedule, measure-preservation
or integral claim is made, and no endpoint is retagged free.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule

noncomputable section

variable {parameters : Definition57Parameters} {ell : ℕ} {Q : Finset ℕ}
    (M : Definition57ExactFAtRoot parameters ell Q) (Hprev : Finset ℕ)

/-- An actual complete component of an explicitly full original molecule
has no fixed end, because its edge forms are literally inherited. -/
theorem definition514ComponentPart_isFull (hfull : M.1.data.IsFull)
    (part : Option (Definition514SingleRoot M Hprev)) :
    (definition514ComponentPart M Hprev part).data.IsFull := by
  apply ((definition514ComponentPart M Hprev part).data.incidence.isFull_iff_no_fixedEnd).mpr
  intro edge fixed
  exact (M.1.data.incidence.isFull_iff_no_fixedEnd.mp hfull)
    (definition514ComponentEdgeFamilyEquiv M Hprev ⟨part, edge⟩)
    ((definition514ComponentEdgeFamilyEquiv_edgeForm M Hprev ⟨part, edge⟩).trans fixed)

/-- The original full real-star associated variables are measurably
equivalent to the family of the actual components' original real-star
associated variables. Only source fullness is assumed. -/
def definition514FullAssociatedMeasurableEquiv (hfull : M.1.data.IsFull) (d : ℕ) :
    Definition73RealAssociatedVariables d M.1.data.incidence ≃ᵐ
      (∀ part : Option (Definition514SingleRoot M Hprev),
        Definition73RealAssociatedVariables d
          (definition514ComponentPart M Hprev part).data.incidence) :=
  ((definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv hfull).trans
    (definition514AssociatedStateMeasurableEquiv M Hprev d)).trans
      (MeasurableEquiv.piCongrRight fun part =>
        (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv
          (definition514ComponentPart_isFull M Hprev hfull part)).symm)

/-- The full-real coordinate equivalence commutes with the SAME existing
all-edge component-state chart, with the proved local fullness witnesses. -/
theorem definition514FullAssociatedMeasurableEquiv_allEdge
    (hfull : M.1.data.IsFull) (d : ℕ)
    (input : Definition73RealAssociatedVariables d M.1.data.incidence)
    (part : Option (Definition514SingleRoot M Hprev)) :
    definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv
        (definition514ComponentPart_isFull M Hprev hfull part)
        (definition514FullAssociatedMeasurableEquiv M Hprev hfull d input part) =
      definition514AssociatedStateMeasurableEquiv M Hprev d
        (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv hfull input) part := by
  exact (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv
    (definition514ComponentPart_isFull M Hprev hfull part)).apply_symm_apply _

/-- Every real local clock is the original clock at the literal inverse
retained atom. No positivity, clipping or time window is inserted. -/
theorem definition514FullAssociatedMeasurableEquiv_time
    (hfull : M.1.data.IsFull) (d : ℕ)
    (input : Definition73RealAssociatedVariables d M.1.data.incidence)
    (part : Option (Definition514SingleRoot M Hprev))
    (atom : (definition514ComponentPart M Hprev part).data.incidence.Atom) :
    (definition514FullAssociatedMeasurableEquiv M Hprev hfull d input part).2 atom =
      input.2 ((definition514ActualComponentRestriction M Hprev part).atomEquiv.symm atom).1 := by
  have transported := congrArg
    (fun state : Definition73AllEdgeRealAssociatedVariables d
      (definition514ComponentPart M Hprev part).data.incidence => state.2 atom)
    (definition514FullAssociatedMeasurableEquiv_allEdge M Hprev hfull d input part)
  rw [definition514AssociatedStateMeasurableEquiv_apply] at transported
  exact transported

/-- Every local star phase is read at the literal original raw edge
decoded by the actual component restriction. Source fullness merely
supplies that raw edge's star membership; it does not change its identity. -/
theorem definition514FullAssociatedMeasurableEquiv_starEdge
    (hfull : M.1.data.IsFull) (d : ℕ)
    (input : Definition73RealAssociatedVariables d M.1.data.incidence)
    (part : Option (Definition514SingleRoot M Hprev))
    (edge : Definition73StarEdge
      (definition514ComponentPart M Hprev part).data.incidence) :
    (definition514FullAssociatedMeasurableEquiv M Hprev hfull d input part).1 edge =
      input.1 ((definition73FullStarEdgeEquiv hfull).symm
        ((definition514ActualComponentRestriction M Hprev part).edgeEquiv.symm edge.1).1) := by
  have transported := congrArg
    (fun state : Definition73AllEdgeRealAssociatedVariables d
      (definition514ComponentPart M Hprev part).data.incidence => state.1 edge.1)
    (definition514FullAssociatedMeasurableEquiv_allEdge M Hprev hfull d input part)
  rw [definition514AssociatedStateMeasurableEquiv_apply] at transported
  exact transported

end

end Boltzmann.HardSphere
