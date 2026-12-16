module

public import Boltzmann.Molecule.Cutting.ToyLayerSelectionComplete
public import Boltzmann.Molecule.Cutting.ToyLayerIncidence
public import Boltzmann.Molecule.Cutting.ToyLayerRoots
public import Boltzmann.Molecule.Cutting.Cut

/-!
# Original layer geometry of the selected submolecule

This is the structural part of Proposition 11.24. The upper component bound
is proved from the source clause B, and both forests use actual induced bond
multigraphs. The displayed pieces retain the original atoms and carry the
existing free-side restriction forms. In particular no deletion-state form
is silently substituted for that restriction. The separate paired-bond claim
is not asserted by these theorems.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

noncomputable section

namespace RawIncidence

/-- Restricting a full original molecule as a free piece introduces no fixed
end. This is proved at each actual port from the existing cut rule. -/
theorem toy_initial_piecePortForm_ne_fixed (M : RawIncidence) (hfull : M.IsFull)
    (A : Finset M.Atom) (p : M.Port) :
    M.piecePortForm Finset.univ A p ≠ .nonemptyEnd .fixed := by
  classical
  by_cases hA : M.SegmentIntact A (M.portEdge p)
  · rw [M.piecePortForm_of_inside (M.segmentIntact_univ _) hA]
    exact M.isFull_iff_no_fixedEnd.mp hfull _
  · exact M.piecePortForm_ne_fixed_of_affected (M.segmentIntact_univ _) hA

end RawIncidence

namespace LabeledMolecule

/-- The source structural assumptions give the two actual selected forests,
free-side forms, original atom partition, direction, and upper component
bound. No component count, forest of the union, or output property is an
input. The lower and upper indices remain explicit for subsequent attachment
to their actual two-stage maximum definitions. -/
theorem toy_selected_structure (M : LabeledMolecule)
    (hfull : M.data.incidence.IsFull)
    (hB : ∀ layer, M.data.Definition320ClauseBAt M.wellFormed layer)
    (hforests : ∀ layer, (M.data.incidence.inducedBondMultigraph
      M.wellFormed.bondOrientation (M.data.layers.atomsAt layer)).IsForest)
    (lower previous upper : AtomLayer M.data.layers.bounds)
    (horder : lower.1 < upper.1) (hprevious : previous.1 + 1 = upper.1)
    (hzero : M.data.layers.toyExceptionalComponents M.wellFormed.bondOrientation
      (M.data.layers.toyMiddleAtoms lower upper)
      (M.data.layers.linesCrossingAt previous) = ∅) :
    (M.data.incidence.inducedBondMultigraph M.wellFormed.bondOrientation
      (M.data.layers.toyUpperAtoms lower upper)).IsForest ∧
    (M.data.incidence.inducedBondMultigraph M.wellFormed.bondOrientation
      (M.data.layers.atomsAt lower)).IsForest ∧
    (∀ p : M.data.incidence.Port,
      M.data.incidence.portAtom p ∈ M.data.layers.toyUpperAtoms lower upper →
      M.data.incidence.piecePortForm Finset.univ (M.data.layers.toyUpperAtoms lower upper) p ≠
        .nonemptyEnd .fixed) ∧
    (∀ p : M.data.incidence.Port,
      M.data.incidence.portAtom p ∈ M.data.layers.atomsAt lower →
      M.data.incidence.piecePortForm Finset.univ (M.data.layers.atomsAt lower) p ≠
        .nonemptyEnd .fixed) ∧
    (∀ parent ∈ M.data.layers.atomsAt lower,
      ∀ child ∈ M.data.layers.toyUpperAtoms lower upper, ¬ M.data.incidence.Parent parent child) ∧
    M.data.incidence.bondComponentNumber (M.data.layers.toyUpperAtoms lower upper) ≤
      M.data.layers.toyCrossingCount upper ∧
    M.data.layers.toySelectedAtoms lower upper =
      M.data.layers.toyUpperAtoms lower upper ∪ M.data.layers.atomsAt lower ∧
    Disjoint (M.data.layers.toyUpperAtoms lower upper) (M.data.layers.atomsAt lower) := by
  refine ⟨M.data.toyUpper_forest_of_no_exceptional M.wellFormed M.wellFormed.bondOrientation
      lower previous upper horder hprevious.symm (hforests upper) hzero,
    hforests lower,
    fun p _ => M.data.incidence.toy_initial_piecePortForm_ne_fixed hfull _ p,
    fun p _ => M.data.incidence.toy_initial_piecePortForm_ne_fixed hfull _ p,
    fun _ hp _ hc => M.data.layers.toyLower_not_parent_upper
      M.wellFormed.layerWellFormed.parentLayersMonotone lower upper hp hc,
    M.data.toyUpper_componentNumber_le_crossingCount M.wellFormed hB lower upper,
    M.data.layers.toySelectedAtoms_eq_upper_union_lower lower upper (Nat.le_of_lt horder),
    M.data.layers.toyUpperAtoms_disjoint_lower lower upper⟩

end LabeledMolecule

end
end Boltzmann.Molecule
