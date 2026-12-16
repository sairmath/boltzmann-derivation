module

public import Boltzmann.HardSphere.Equation588InitialForestSummandBridge

/-!
# Exact uniqueness of literal equation-(5.71) forest summands

Source: the no-isolated-vertex forest L on H0 after equation (5.71),
printed page 54, and the same L in (5.87), printed page 57, of the locked
arXiv:2408.07818v3 paper.

The pair-subtype equivalence records all literal unordered pair data.
Injectivity of label-pair erasure proves that a fixed molecule has at most
one realizing forest on a fixed H0. Finiteness concerns only these literal
forest summands on fixed H0, not molecule representatives or root fibers.
No forest or realization existence is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule

noncomputable section

def Equation571InitialForestSummand.equivPairSubtype (H0 : Finset ℕ) :
    Equation571InitialForestSummand H0 ≃
      {pairs : Finset (Sym2 (Equation571InitialVertex H0)) //
        (equation571InitialPairGraph pairs).IsForest ∧
        ∀ vertex : Equation571InitialVertex H0, ∃ pair ∈ pairs, vertex ∈ pair} where
  toFun forest := ⟨forest.pairs, forest.forest, forest.fullSupport⟩
  invFun pairs := ⟨pairs.1, pairs.2.1, pairs.2.2⟩
  left_inv forest := by cases forest; rfl
  right_inv pairs := by cases pairs; rfl

theorem Equation571InitialForestSummand.pairs_injective {H0 : Finset ℕ} :
    Function.Injective (Equation571InitialForestSummand.pairs (H0 := H0)) := by
  intro first second equal
  apply (Equation571InitialForestSummand.equivPairSubtype H0).injective
  exact Subtype.ext equal

theorem Equation571InitialForestSummand.labelPairs_injective {H0 : Finset ℕ} :
    Function.Injective (Equation571InitialForestSummand.labelPairs (H0 := H0)) := by
  intro first second equal
  apply Equation571InitialForestSummand.pairs_injective
  exact Finset.image_injective (Sym2.map.injective Subtype.val_injective) equal

theorem Equation571InitialForestSummand.eq_of_realizes
    {H0 : Finset ℕ} (M : LabeledMolecule)
    (first second : Equation571InitialForestSummand H0)
    (hfirst : first.Realizes M) (hsecond : second.Realizes M) :
    first = second :=
  Equation571InitialForestSummand.labelPairs_injective (hfirst.symm.trans hsecond)

theorem Equation571InitialForestSummand.finite (H0 : Finset ℕ) :
    Finite (Equation571InitialForestSummand H0) :=
  Finite.of_injective _ Equation571InitialForestSummand.pairs_injective

theorem Equation571InitialForestSummand.realization_subsingleton
    (H0 : Finset ℕ) (M : LabeledMolecule) :
    Subsingleton {forest : Equation571InitialForestSummand H0 // forest.Realizes M} := by
  constructor
  intro first second
  exact Subtype.ext (Equation571InitialForestSummand.eq_of_realizes
    M first.1 second.1 first.2 second.2)

end

end Boltzmann.HardSphere
