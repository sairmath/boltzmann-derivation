module

public import Boltzmann.Molecule.Cutting.ToyCutStateGoodness
public import Boltzmann.Molecule.Cutting.ToyCutOperationGoodness
public import Boltzmann.Molecule.Cutting.Section15TransFinalShapes

/-!
# The actual free output of an originally good A-pair

Source: Definition 9.4(3b), Lemma 12.6, and the nonprimitive branch of
Proposition 15.1. The actual selected free output uses its literal composed
reader on the SAME original support. Existing state-goodness and native-cut
goodness equivalences transfer the full predicate; the actual A-shape rules
out the B alternative. No replacement reader, independent support, or
output goodness certificate is postulated. State reader and layer laws
remain explicit local integration requirements.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence
noncomputable section
open Classical

/-- A whole actual free output is good A on its literal original-source
reader image whenever the selected original current piece is good A. -/
theorem section15_current_free_good_A (M : RawIncidence)
    (S : Finset M.Atom) {current : MoleculeData}
    (stateMap : (M.toyRefinementPiece S S).ToyCutIncidenceMap current.incidence)
    (path : M.LinePathWellFormed) (allC : M.IsCMolecule) (wf : current.WellFormed)
    (layers : LayerData M) (d : ℕ)
    (reader : Definition73AllEdgeRealAssociatedVariables d M →
      Definition73AllEdgeRealAssociatedVariables d current.incidence)
    (hReader : ∀ (p : (M.toyRefinementPiece S S).Port)
      (z : Definition73AllEdgeRealAssociatedVariables d M),
      (reader z).1 (current.incidence.portEdge (stateMap.ports p)) =
        z.1 (M.portEdge (M.toyFreePortEquiv S p).val) ∧
      (reader z).2 (current.incidence.portAtom (stateMap.ports p)) =
        z.2 (M.portAtom (M.toyFreePortEquiv S p).val))
    (hLayer : ∀ a : (M.toyRefinementPiece S S).Atom,
      (current.layers.atomLayer (stateMap.atoms a)).val =
        (layers.atomLayer (M.toyFreeAtomEquiv S a).val).val)
    (epsilon : ℝ) (support : Set (Definition73AllEdgeRealAssociatedVariables d M))
    (A : Finset M.Atom) (inside : A ⊆ S)
    (good : M.ToyGoodThirtyThreeA layers d epsilon support S A) :
    (current.toyCutOutput wf (M.toyCutStateSelection S stateMap A) true).incidence.ToyGoodThirtyThreeA
        (current.toyCutOutput wf (M.toyCutStateSelection S stateMap A) true).layers
        d epsilon
        ((current.toyCutOutputReader wf (M.toyCutStateSelection S stateMap A) true d ∘
          reader) '' support) Finset.univ Finset.univ := by
  have top : M.toyCutStateSelection S stateMap S = Finset.univ := by
    unfold toyCutStateSelection
    rw [M.toyRefinementAtoms_eq_univ (Finset.Subset.refl S), Finset.map_univ_equiv]
  have stateGood := M.toyCutState_goodThirtyThree S stateMap d reader hReader
    wf path allC layers hLayer epsilon support S A (Finset.Subset.refl S) inside
  rw [top] at stateGood
  have currentC := stateMap.isCMolecule (M.toyRefinementPiece_isCMolecule allC S S)
  have actualGood := (current.toyCutOutput_free_goodThirtyThree wf currentC
    (M.toyCutStateSelection S stateMap A) d epsilon (reader '' support)).mpr
      (stateGood.mpr (Or.inl good))
  have actualA := (M.section15Trans_actual_free_shapes S stateMap path allC wf A inside).2.2.2.1.mpr good.1
  rcases actualGood with actualGood | badSubtype
  · simpa only [Set.image_image, ← Function.comp_def] using actualGood
  · exact False.elim (badSubtype.1.2 actualA)

end
end Boltzmann.Molecule.RawIncidence
