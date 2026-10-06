module

public import Boltzmann.HardSphere.ExactPenroseEquation529CarrierExactFlowNaturality

/-!
# The unit carrier-exact factor family

The factor family with no indices: its multiplier is constantly one and
its factorwise naturality is vacuous.  This is the allowed-prime family
of a selection with no residual allowed pairs — the value of `AL'(F)`
when the allowed-prime overlap set is empty.  It is a concrete instance
of the interface, not the general equation-(5.29) `AL'(F)` semantics,
which remains parameterized by the selected forest.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open Boltzmann.Molecule
open scoped BigOperators

noncomputable section

/-- The unit factor family: no indices at any molecule. -/
def definition510Equation529UnitFactorFamily (d ell : ℕ) :
    Definition510Equation529CarrierExactFactorFamily d ell where
  Index _ := PEmpty
  indexFintype _ := inferInstance
  factor _ index := index.elim

/-- The unit family's multiplier is constantly one. -/
@[simp]
theorem definition510Equation529UnitFactorFamily_multiplier
    {d ell : ℕ} (M : Definition57OneLayerMolecule ell)
    (z : Boltzmann.Configuration d M.molecule.data.incidence.lineCount) :
    (definition510Equation529UnitFactorFamily d ell).multiplier M z = 1 := by
  unfold Definition510Equation529CarrierExactFactorFamily.multiplier
  haveI : IsEmpty
      ((definition510Equation529UnitFactorFamily d ell).Index M) :=
    ⟨fun index => index.elim⟩
  exact Finset.prod_of_isEmpty _

/-- The unit family is factorwise natural: there is nothing to transport. -/
def definition510Equation529UnitFactorFamily_natural (d ell : ℕ) :
    Definition510Equation529CarrierExactFactorNaturality
      (definition510Equation529UnitFactorFamily d ell) where
  indexEquiv _ _ _ := Equiv.refl PEmpty
  factor_covariant _ _ _ sourceIndex _ := sourceIndex.elim

end

end Boltzmann.HardSphere
