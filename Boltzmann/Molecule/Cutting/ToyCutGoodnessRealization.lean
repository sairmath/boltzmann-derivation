module

public import Boltzmann.Molecule.Cutting.ToyCutOperationSecondGoodness
public import Boltzmann.Molecule.Cutting.ToyCutOperationSecondShapes

/-!
# Uniform source goodness tested on actual complete two-cut outputs

Every source state-relative free piece is realized by first cutting the
complement of its current state and then cutting its selected atoms from
the actual fixed remainder. Both outputs use the complete new serial-line
construction and the same original-support reader. Thus this equivalence
is about actual well-formed molecules, not merely raw cut records.

It tests this two-cut family; goodness along the chosen macro-first main
execution still uses its own composed-reader correspondence.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MoleculeData

/-- The uniform original piece predicate is equivalent to goodness of the
actual second free outputs of all disjoint residual-only two-cut choices. -/
theorem toyCut_goodness_iff_actual_two_cuts (data : MoleculeData)
    (hdata : data.WellFormed) (hC : data.IsCMolecule) (d : ℕ) (epsilon : ℝ)
    (support : Set (Definition73AllEdgeRealAssociatedVariables d data.incidence)) :
    data.incidence.ToyAllThirtyThreeGood data.layers d epsilon support ↔
      ∀ A B : Finset data.incidence.Atom, Disjoint A B →
        (data.toyCutSecondOutput hdata A B true).incidence.PieceIsThirtyThree
          Finset.univ Finset.univ →
        (data.toyCutSecondOutput hdata A B true).incidence.ToyGoodThirtyThree
          (data.toyCutSecondOutput hdata A B true).layers d epsilon
          (data.toyCutSecondOutputReader hdata A B true d '' support)
          Finset.univ Finset.univ := by
  classical
  constructor
  · intro good A B hdis hshape
    apply (data.toyCutSecondOutput_free_goodThirtyThree hdata hC A B hdis d epsilon support).mpr
    apply good Aᶜ B
    · intro b hb
      exact Finset.mem_compl.mpr fun ha => Finset.disjoint_left.mp hdis ha hb
    · exact (data.toyCutSecondOutput_free_thirtyThree hdata hC A B hdis).mp hshape
  · intro good S A hAS hshape
    have hdis : Disjoint Sᶜ A := by
      apply Finset.disjoint_left.mpr
      intro a ha hA
      exact (Finset.mem_compl.mp ha) (hAS hA)
    have hactual : (data.toyCutSecondOutput hdata Sᶜ A true).incidence.PieceIsThirtyThree
        Finset.univ Finset.univ := by
      apply (data.toyCutSecondOutput_free_thirtyThree hdata hC Sᶜ A hdis).mpr
      simpa only [compl_compl] using hshape
    have h := (data.toyCutSecondOutput_free_goodThirtyThree
      hdata hC Sᶜ A hdis d epsilon support).mp (good Sᶜ A hdis hactual)
    simpa only [compl_compl] using h

end Boltzmann.Molecule.MoleculeData
