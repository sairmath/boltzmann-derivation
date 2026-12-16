module

public import Boltzmann.Molecule.Cutting.Section15StrongDegeneracy
public import Boltzmann.Molecule.Cutting.Section15TransFinalShapes
public import Boltzmann.Molecule.Cutting.ToyCutInitialSelection

/-!
# The actual first cut of a strongly degenerate primitive pair

Source: arXiv:2408.07818v3, Definition 12.4 (page 132), Proposition 12.5
Choice 1 (page 133), and Proposition 15.1 (page 185). Primitivity uses the
original same-layer parent relation and excludes an alternative path with
at least one intermediate atom, exactly on the C-only source domain.

The first actual free output has forty-four shape by original fullness.
Its same two free ends and both inequalities on the actual common-source
reader image then give Definition 9.4(3d) goodness. Primitivity is needed
for the later remainder argument, not for this first-output fact. No claim
that the entire remaining cut sequence has zero bad components is made.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule
noncomputable section
attribute [local instance] Classical.propDecidable

namespace RawIncidence

/-- Definition 12.4's oriented primitive pair on the all-C source domain.
The prohibited path has an explicit first step and a nonempty remainder,
so it has at least one genuine intermediate atom. -/
def Section15PrimitivePair (M : RawIncidence) (layers : LayerData M)
    (a b : M.Atom) : Prop :=
  layers.atomLayer a = layers.atomLayer b ∧ M.Parent a b ∧
    ¬ ∃ q : M.Atom, M.Parent a q ∧ Relation.TransGen M.Parent q b

/-- The child of a primitive pair has no other parent among descendants
of the first atom, the literal local path assertion used in Choice 1. -/
theorem Section15PrimitivePair.no_other_parent_in_descendants
    {M : RawIncidence} {layers : LayerData M} {a b q : M.Atom}
    (primitive : M.Section15PrimitivePair layers a b)
    (different : q ≠ a) (descendant : q ∈ M.descendantsOf a) : ¬ M.Parent q b := by
  intro parent
  have route := (M.mem_descendantsOf a q).mp descendant
  rcases route.cases_head with equal | ⟨next, first, rest⟩
  · exact different equal.symm
  · exact primitive.2.2 ⟨next, first, .tail' rest parent⟩

/-- A literal adjacent pair cut FIRST from a full C-molecule has degree
four at each atom. No strong-degeneracy or goodness premise is used. -/
theorem section15Strong_first_pair_fortyFour (M : RawIncidence)
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (allC : M.IsCMolecule) (top : M.AtomsHaveTwoTopPorts)
    (bottom : M.AtomsHaveTwoBottomPorts) (full : M.IsFull)
    {a b : M.Atom} (adjacent : M.BondAdjacent a b) :
    M.PieceIsFortyFour Finset.univ {a, b} := by
  have different : a ≠ b := by
    rcases adjacent with parent | parent
    · exact acyclic.parent_ne parent
    · exact (acyclic.parent_ne parent).symm
  have degree (n : M.Atom) (member : n ∈ ({a, b} : Finset M.Atom)) :
      M.pieceDegree Finset.univ {a, b} n = 4 := by
    rw [M.pieceDegree_eq_degreeIn path (M.isRegular_of_isCMolecule allC) member,
      M.degreeIn_univ_eq_degree path acyclic]
    exact (M.forall_degree_eq_four_iff_isFull path acyclic top bottom).mpr full n
  exact ⟨a, b, different, rfl, M.toy_pieceBondBetween_of_adjacent path acyclic allC
    (Finset.mem_univ _) (Finset.mem_univ _) adjacent, degree a (by simp), degree b (by simp)⟩

end RawIncidence

namespace MoleculeData

/-- The complete actual first free output has the proved original pair
shape. Its own edge copies and any retained original empty ends remain. -/
theorem section15Strong_actual_first_pair_fortyFour (data : MoleculeData)
    (wf : data.WellFormed) (allC : data.IsCMolecule) (full : data.incidence.IsFull)
    {a b : data.incidence.Atom} (adjacent : data.incidence.BondAdjacent a b) :
    (data.toyCutOutput wf {a, b} true).incidence.PieceIsFortyFour
      Finset.univ Finset.univ := by
  have shapes := data.incidence.section15Trans_actual_free_shapes Finset.univ
    data.incidence.toyCutInitialStateMap wf.linePathWellFormed allC wf {a, b}
    (Finset.subset_univ _)
  rw [data.toyCutInitialStateSelection_eq] at shapes
  exact shapes.2.2.2.2.mpr (data.incidence.section15Strong_first_pair_fortyFour
    wf.linePathWellFormed wf.parentAcyclic allC wf.atomsHaveTwoTopPorts
    wf.atomsHaveTwoBottomPorts full adjacent)

/-- The source strong-pair tests make the actual first free output good
as a forty-four, on the exact image of the SAME original support. -/
theorem section15Strong_actual_first_pair_goodFortyFour (data : MoleculeData)
    (wf : data.WellFormed) (allC : data.IsCMolecule) (full : data.incidence.IsFull)
    (d : ℕ) (epsilon : ℝ)
    (support : Set (Definition73AllEdgeRealAssociatedVariables d data.incidence))
    {a b : data.incidence.Atom}
    (strong : data.Section15StrongDegeneratePair wf d epsilon support a b) :
    (data.toyCutOutput wf {a, b} true).incidence.Section15GoodFortyFour d epsilon
      (data.toyCutOutputReader wf {a, b} true d '' support) := by
  obtain ⟨_, adjacent, ends, restricted⟩ := strong
  have different : a ≠ b := by
    rcases adjacent with parent | parent
    · exact wf.parentAcyclic.parent_ne parent
    · exact (wf.parentAcyclic.parent_ne parent).symm
  refine ⟨data.section15Strong_actual_first_pair_fortyFour wf allC full adjacent,
    ends.1.1, ends.1.2, ?_, ends.2.2.2.1, ends.2.2.2.2.1, ends.2.2.2.2.2, ?_, ?_⟩
  · intro equal
    exact different (ends.2.1.symm.trans
      ((congrArg (fun atom => (data.toyCutOutputAtoms wf {a, b} true atom).1) equal).trans
        ends.2.2.1))
  · rintro _ ⟨original, member, rfl⟩
    exact (restricted member).1
  · rintro _ ⟨original, member, rfl⟩
    exact (restricted member).2

/-- The primitive branch of Proposition 15.1's FIRST actual cut. The
remainder is retained explicitly rather than dropped after the good piece. -/
theorem section15Primitive_actual_first_cut (data : MoleculeData)
    (wf : data.WellFormed) (allC : data.IsCMolecule) (full : data.incidence.IsFull)
    (d : ℕ) (epsilon : ℝ)
    (support : Set (Definition73AllEdgeRealAssociatedVariables d data.incidence))
    {a b : data.incidence.Atom}
    (_primitive : data.incidence.Section15PrimitivePair data.layers a b)
    (strong : data.Section15StrongDegeneratePair wf d epsilon support a b) :
    (data.toyCutOutput wf {a, b} true).WellFormed ∧
    (data.toyCutOutput wf {a, b} false).WellFormed ∧
    (data.toyCutOutput wf {a, b} true).incidence.Section15GoodFortyFour d epsilon
      (data.toyCutOutputReader wf {a, b} true d '' support) :=
  ⟨data.toyCutOutput_wellFormed wf {a, b} true,
    data.toyCutOutput_wellFormed wf {a, b} false,
    data.section15Strong_actual_first_pair_goodFortyFour wf allC full d epsilon support strong⟩

end MoleculeData
end
end Boltzmann.Molecule
