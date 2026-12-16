module

public import Boltzmann.Molecule.Cutting.Section15StrongSplitting

/-!
# Literal strong-pair end witnesses in the finite original profile

Source: Definition 12.4 and Proposition 15.1. The actual first free cut's
eligible end ports are decoded to their original endpoint ports and edge
identities. Both true coordinate bits give the original strong pair on the
whole cell. If they are not both true, one fixed coordinate is far on the
whole cell, as required by (9.47). This does not yet identify the fixed
ends of an arbitrary later thirty-three output with this eligible test.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MoleculeData
noncomputable section
open Classical

variable (data : MoleculeData) (wf : data.WellFormed)
  (orientation : data.incidence.BondOrientationWellFormed)
  (edge : data.incidence.BondEdge)

set_option quotPrecheck false in
local notation "M" => data.incidence
set_option quotPrecheck false in
local notation "a" => orientation.parentAtom edge
set_option quotPrecheck false in
local notation "b" => orientation.childAtom edge

/-- Decode the two actual first-cut end ports, without replacing their
edge or atom identities by a cardinality match. -/
def section15StrongEndPorts (ends : data.Section15StrongPairEnds wf a b) :
    {p : (M).Port // p ∈ (M).portsAtAtom a} ×
      {q : (M).Port // q ∈ (M).portsAtAtom b} := by
  refine ⟨⟨(data.toyCutOutputPorts wf {a, b} true ends.val.1).val, ?_⟩,
    ⟨(data.toyCutOutputPorts wf {a, b} true ends.val.2).val, ?_⟩⟩
  · exact ((M).mem_portsAtAtom _ _).mpr
      ((data.toyCutOutput_port_incidence wf {a, b} true ends.val.1).1.symm.trans ends.property.1)
  · exact ((M).mem_portsAtAtom _ _).mpr
      ((data.toyCutOutput_port_incidence wf {a, b} true ends.val.2).1.symm.trans ends.property.2.1)

def section15StrongEndTest (ends : data.Section15StrongPairEnds wf a b)
    (position : Bool) : (M).Section15StrongTest orientation :=
  ⟨edge, (data.section15StrongEndPorts wf orientation edge ends, position)⟩

theorem section15StrongEndTest_distance (ends : data.Section15StrongPairEnds wf a b)
    (position : Bool) (d : ℕ) (z : Definition73AllEdgeRealAssociatedVariables d M) :
    (M).section15StrongTestDistance orientation
      (data.section15StrongEndTest wf orientation edge ends position) z =
      if position then
        dist (z.1 (data.toyCutOutputEdgeOriginal wf {a, b} true
          ((data.toyCutOutput wf {a, b} true).incidence.portEdge ends.val.1))).1
          (z.1 (data.toyCutOutputEdgeOriginal wf {a, b} true
            ((data.toyCutOutput wf {a, b} true).incidence.portEdge ends.val.2))).1
      else
        dist (z.1 (data.toyCutOutputEdgeOriginal wf {a, b} true
          ((data.toyCutOutput wf {a, b} true).incidence.portEdge ends.val.1))).2
          (z.1 (data.toyCutOutputEdgeOriginal wf {a, b} true
            ((data.toyCutOutput wf {a, b} true).incidence.portEdge ends.val.2))).2 := by
  simp only [RawIncidence.section15StrongTestDistance, section15StrongEndTest,
    section15StrongEndPorts,
    (data.toyCutOutput_port_incidence wf {a, b} true ends.val.1).2.2,
    (data.toyCutOutput_port_incidence wf {a, b} true ends.val.2).2.2]

/-- The existing source strong-pair inequalities are exactly the two
actual original-profile comparisons at their decoded eligible ports. -/
theorem section15StrongPairTestHolds_iff_tests
    (ends : data.Section15StrongPairEnds wf a b) (d : ℕ) (epsilon : ℝ)
    (z : Definition73AllEdgeRealAssociatedVariables d M) :
    data.section15StrongPairTestHolds wf ends d epsilon z ↔
      (M).section15StrongTestHolds orientation d epsilon
        (data.section15StrongEndTest wf orientation edge ends true) z ∧
      (M).section15StrongTestHolds orientation d epsilon
        (data.section15StrongEndTest wf orientation edge ends false) z := by
  unfold RawIncidence.section15StrongTestHolds
  rw [data.section15StrongEndTest_distance wf orientation edge ends true d z,
    data.section15StrongEndTest_distance wf orientation edge ends false d z]
  rfl

/-- Selecting both positive bits constructs strong degeneracy with the
same eligible port witnesses on the entire original cell. -/
theorem section15StrongCell_pair
    (ends : data.Section15StrongPairEnds wf a b)
    (sameLayer : data.layers.atomLayer a = data.layers.atomLayer b)
    (d : ℕ) (epsilon : ℝ) (profile : (M).Section15StrongTest orientation → Bool)
    (position : profile (data.section15StrongEndTest wf orientation edge ends true) = true)
    (velocity : profile (data.section15StrongEndTest wf orientation edge ends false) = true) :
    data.Section15StrongDegeneratePair wf d epsilon
      ((M).section15StrongCell orientation d epsilon profile) a b := by
  refine ⟨sameLayer, Or.inl ((orientation.parent_iff_exists_bondEdge _ _).mpr
    ⟨edge, rfl, rfl⟩), ends, ?_⟩
  intro z member
  exact (data.section15StrongPairTestHolds_iff_tests wf orientation edge ends d epsilon z).mpr
    ⟨((M).section15StrongCell_test_iff orientation member _).mpr position,
      ((M).section15StrongCell_test_iff orientation member _).mpr velocity⟩

/-- An unselected eligible pair has a SINGLE support-wide far coordinate.
This remains valid for empty cells and avoids an invalid uniform-witness
inference from a pointwise negated conjunction. -/
theorem section15StrongCell_pair_far
    (ends : data.Section15StrongPairEnds wf a b)
    (d : ℕ) (epsilon : ℝ) (profile : (M).Section15StrongTest orientation → Bool)
    (notBoth : ¬ (profile (data.section15StrongEndTest wf orientation edge ends true) = true ∧
      profile (data.section15StrongEndTest wf orientation edge ends false) = true)) :
    (∀ z ∈ (M).section15StrongCell orientation d epsilon profile,
      Real.rpow epsilon (1 - initialLinkUpsilon d) ≤
        (M).section15StrongTestDistance orientation
          (data.section15StrongEndTest wf orientation edge ends true) z) ∨
    (∀ z ∈ (M).section15StrongCell orientation d epsilon profile,
      Real.rpow epsilon (1 - initialLinkUpsilon d) ≤
        (M).section15StrongTestDistance orientation
          (data.section15StrongEndTest wf orientation edge ends false) z) := by
  by_cases position : profile (data.section15StrongEndTest wf orientation edge ends true) = true
  · exact Or.inr ((M).section15StrongCell_test_far orientation _
      (Bool.eq_false_iff.mpr (fun velocity => notBoth ⟨position, velocity⟩)))
  · exact Or.inl ((M).section15StrongCell_test_far orientation _ (Bool.eq_false_iff.mpr position))

end
end Boltzmann.Molecule.MoleculeData
