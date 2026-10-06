module

public import Boltzmann.Molecule.Cutting.ToyCutOperationReader
public import Boltzmann.Molecule.Cutting.ToyGoodness

/-!
# The literal strong-pair test and good forty-four predicate

Source: arXiv:2408.07818v3, Definition 12.4 (page 132) and Definition
9.4(3d) (pages 83--84), used in Proposition 15.1 (page 185).
The test uses the existing actual first free output and decodes each of its
edge identities into the same original all-edge support. Turning the chosen
free ends fixed changes only their statuses, on exactly the same carriers.
The test is the printed structural condition “becomes a thirty-three-A”,
not a supplied goodness conclusion. Forty-four shape is not a test premise.
The first-cut theorem will derive that shape separately from fullness.

These are atomic-shape and actual-reader predicates. Original empty ends
retained by the complete free cut are not erased or declared good by them.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule
noncomputable section
attribute [local instance] Classical.propDecidable

namespace RawIncidence

/-- Turn just the selected free ends fixed, keeping every original identity,
port, side, particle-line owner, atom kind and all other edge forms unchanged. -/
def section15FixFreeEnds (M : RawIncidence) (ends : Finset M.Edge) : RawIncidence :=
  { M with edgeForm := fun edge =>
      if edge ∈ ends ∧ M.edgeForm edge = .nonemptyEnd .free then
        .nonemptyEnd .fixed else M.edgeForm edge }

theorem section15FixFreeEnds_selected (M : RawIncidence) {ends : Finset M.Edge}
    {edge : M.Edge} (member : edge ∈ ends)
    (free : M.edgeForm edge = .nonemptyEnd .free) :
    (M.section15FixFreeEnds ends).edgeForm edge = .nonemptyEnd .fixed := by
  simp only [section15FixFreeEnds, member, free, and_self, ↓reduceIte]

theorem section15FixFreeEnds_unchanged (M : RawIncidence) {ends : Finset M.Edge}
    {edge : M.Edge} (outside : edge ∉ ends) :
    (M.section15FixFreeEnds ends).edgeForm edge = M.edgeForm edge := by
  simp only [section15FixFreeEnds, outside, false_and, ↓reduceIte]

/-- Definition 9.4(3d), with the actual two free-end witnesses and their
literal fixed-end conversion, and BOTH inequalities on the SAME support. -/
def Section15GoodFortyFour (M : RawIncidence) (d : ℕ) (epsilon : ℝ)
    (support : Set (Definition73AllEdgeRealAssociatedVariables d M)) : Prop :=
  M.PieceIsFortyFour Finset.univ Finset.univ ∧
    ∃ p q : M.Port, M.portAtom p ≠ M.portAtom q ∧
      M.edgeForm (M.portEdge p) = .nonemptyEnd .free ∧
      M.edgeForm (M.portEdge q) = .nonemptyEnd .free ∧
      (M.section15FixFreeEnds {M.portEdge p, M.portEdge q}).PieceIsThirtyThreeA
        Finset.univ Finset.univ ∧
      (∀ z ∈ support, dist (z.1 (M.portEdge p)).1 (z.1 (M.portEdge q)).1 ≤
        Real.rpow epsilon (1 - initialLinkUpsilon d)) ∧
      (∀ z ∈ support, dist (z.1 (M.portEdge p)).2 (z.1 (M.portEdge q)).2 ≤
        Real.rpow epsilon (1 - initialLinkUpsilon d))

/-- The fixed witnesses survive every further common-source restriction. -/
theorem Section15GoodFortyFour.restrict {M : RawIncidence} {d : ℕ} {epsilon : ℝ}
    {support smaller : Set (Definition73AllEdgeRealAssociatedVariables d M)}
    (good : M.Section15GoodFortyFour d epsilon support) (subset : smaller ⊆ support) :
    M.Section15GoodFortyFour d epsilon smaller := by
  obtain ⟨shape, p, q, different, pf, qf, converts, positions, velocities⟩ := good
  exact ⟨shape, p, q, different, pf, qf, converts,
    fun z member => positions z (subset member), fun z member => velocities z (subset member)⟩

end RawIncidence

namespace MoleculeData

/-- The finite exact end-pair eligibility test in Definition 12.4(ii), on
the actual free output. Both endpoint atoms decode to the named originals. -/
def Section15StrongPairEnds (data : MoleculeData) (wf : data.WellFormed)
    (a b : data.incidence.Atom) :=
  let output := data.toyCutOutput wf {a, b} true
  { ends : output.incidence.Port × output.incidence.Port //
    (data.toyCutOutputAtoms wf {a, b} true (output.incidence.portAtom ends.1)).1 = a ∧
    (data.toyCutOutputAtoms wf {a, b} true (output.incidence.portAtom ends.2)).1 = b ∧
    output.incidence.edgeForm (output.incidence.portEdge ends.1) = .nonemptyEnd .free ∧
    output.incidence.edgeForm (output.incidence.portEdge ends.2) = .nonemptyEnd .free ∧
    (output.incidence.section15FixFreeEnds
      {output.incidence.portEdge ends.1, output.incidence.portEdge ends.2}).PieceIsThirtyThreeA
      Finset.univ Finset.univ }

instance section15StrongPairEndsFintype (data : MoleculeData) (wf : data.WellFormed)
    (a b : data.incidence.Atom) :
    Fintype (data.Section15StrongPairEnds wf a b) := by
  unfold Section15StrongPairEnds
  infer_instance

/-- The strong-degeneracy inequalities read the two original edge phases,
including boundary bonds that the actual first cut made free. -/
def section15StrongPairTestHolds (data : MoleculeData) (wf : data.WellFormed)
    {a b : data.incidence.Atom} (ends : data.Section15StrongPairEnds wf a b)
    (d : ℕ) (epsilon : ℝ)
    (z : Definition73AllEdgeRealAssociatedVariables d data.incidence) : Prop :=
  let output := data.toyCutOutput wf {a, b} true
  let first := data.toyCutOutputEdgeOriginal wf {a, b} true
    (output.incidence.portEdge ends.1.1)
  let second := data.toyCutOutputEdgeOriginal wf {a, b} true
    (output.incidence.portEdge ends.1.2)
  dist (z.1 first).1 (z.1 second).1 ≤ Real.rpow epsilon (1 - initialLinkUpsilon d) ∧
    dist (z.1 first).2 (z.1 second).2 ≤ Real.rpow epsilon (1 - initialLinkUpsilon d)

/-- One literal common-source support cell, before applying any cut reader. -/
def section15StrongPairCell (data : MoleculeData) (wf : data.WellFormed)
    {a b : data.incidence.Atom} (ends : data.Section15StrongPairEnds wf a b)
    (d : ℕ) (epsilon : ℝ) :
    Set (Definition73AllEdgeRealAssociatedVariables d data.incidence) :=
  {z | data.section15StrongPairTestHolds wf ends d epsilon z}

/-- Definition 12.4 on a C-molecule: same layer, original bond adjacency,
the actual free-cut/fix-to-thirty-three-A end test, and both uniform original
phase inequalities. No forty-four or goodness conclusion is included. -/
def Section15StrongDegeneratePair (data : MoleculeData) (wf : data.WellFormed)
    (d : ℕ) (epsilon : ℝ)
    (support : Set (Definition73AllEdgeRealAssociatedVariables d data.incidence))
    (a b : data.incidence.Atom) : Prop :=
  data.layers.atomLayer a = data.layers.atomLayer b ∧ data.incidence.BondAdjacent a b ∧
    ∃ ends : data.Section15StrongPairEnds wf a b,
      support ⊆ data.section15StrongPairCell wf ends d epsilon

end MoleculeData
end
end Boltzmann.Molecule
