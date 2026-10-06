module

public import Boltzmann.Molecule.Cutting.Section15StrongCurrentPair
public import Boltzmann.Molecule.Cutting.Section15StrongPairProfiles
public import Boltzmann.Molecule.Cutting.Section15PrimitiveFirstCut

/-!
# The original strong-profile alternative for every later A-pair

Source: Definition 12.4 and Proposition 15.1, pages 184--185. The finite
profile records position and velocity separately at the actual original
bond-end tests. A selected primitive test supplies a genuine strong pair
on its whole cell. If no primitive test is selected, every later A-pair
is either already good by one fixed coordinate or unequal layers, or has
a genuine alternative directed chain and is strong on that same cell.

The negative case is a statement about finite profile bits, NOT absence
of a uniform inequality on the support; this distinction also handles
empty cells. The remaining nonprimitive time split and actual chronological
refinement are separate operations, not assumed good-output conclusions.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MoleculeData
noncomputable section
open Classical RawIncidence

/-- A genuinely selected primitive test in the original finite profile.
No support nonemptiness or goodness conclusion is part of this test. -/
def Section15StrongProfileHasPrimitive (data : MoleculeData) (wf : data.WellFormed)
    (orientation : data.incidence.BondOrientationWellFormed)
    (profile : data.incidence.Section15StrongTest orientation → Bool) : Prop :=
  ∃ edge : data.incidence.BondEdge,
    ∃ ends : data.Section15StrongPairEnds wf (orientation.parentAtom edge)
      (orientation.childAtom edge),
      data.incidence.Section15PrimitivePair data.layers (orientation.parentAtom edge)
        (orientation.childAtom edge) ∧
      profile (data.section15StrongEndTest wf orientation edge ends true) = true ∧
      profile (data.section15StrongEndTest wf orientation edge ends false) = true

/-- The positive finite flag gives the literal source strong primitive pair. -/
theorem section15StrongProfile_primitive (data : MoleculeData) (wf : data.WellFormed)
    (orientation : data.incidence.BondOrientationWellFormed)
    (profile : data.incidence.Section15StrongTest orientation → Bool)
    (selected : data.Section15StrongProfileHasPrimitive wf orientation profile)
    (d : ℕ) (epsilon : ℝ) :
    ∃ a b : data.incidence.Atom, data.incidence.Section15PrimitivePair data.layers a b ∧
      data.Section15StrongDegeneratePair wf d epsilon
        (data.incidence.section15StrongCell orientation d epsilon profile) a b := by
  obtain ⟨edge, ends, primitive, position, velocity⟩ := selected
  exact ⟨_, _, primitive, data.section15StrongCell_pair wf orientation edge ends primitive.1
    d epsilon profile position velocity⟩

/-- A negative primitive flag repairs each actual later A-pair locally:
the original (9.47) good alternative, or an actual nonprimitive chain with
the strong inequalities on the same finite support cell. -/
theorem section15StrongProfile_current_pair (data : MoleculeData)
    (wf : data.WellFormed) (allC : data.IsCMolecule) (full : data.incidence.IsFull)
    (orientation : data.incidence.BondOrientationWellFormed)
    (profile : data.incidence.Section15StrongTest orientation → Bool)
    (notPrimitive : ¬ data.Section15StrongProfileHasPrimitive wf orientation profile)
    (d : ℕ) (epsilon : ℝ) (edge : data.incidence.BondEdge)
    (S : Finset data.incidence.Atom)
    (inside : ({orientation.parentAtom edge, orientation.childAtom edge} :
      Finset data.incidence.Atom) ⊆ S)
    (shape : data.incidence.PieceIsThirtyThreeA S
      {orientation.parentAtom edge, orientation.childAtom edge}) :
    data.incidence.ToyGoodThirtyThreeA data.layers d epsilon
      (data.incidence.section15StrongCell orientation d epsilon profile) S
      {orientation.parentAtom edge, orientation.childAtom edge} ∨
    ((∃ c, data.incidence.Parent (orientation.parentAtom edge) c ∧
      Relation.TransGen data.incidence.Parent c (orientation.childAtom edge)) ∧
      data.Section15StrongDegeneratePair wf d epsilon
        (data.incidence.section15StrongCell orientation d epsilon profile)
        (orientation.parentAtom edge) (orientation.childAtom edge)) := by
  let M := data.incidence
  let a := orientation.parentAtom edge
  let b := orientation.childAtom edge
  have parent : M.Parent a b := (orientation.parent_iff_exists_bondEdge _ _).mpr ⟨edge, rfl, rfl⟩
  have different : a ≠ b := wf.parentAcyclic.parent_ne parent
  obtain ⟨p, q, pMember, qMember, ends, phases⟩ :=
    data.section15Strong_current_pair_eligible wf allC full inside shape
  by_cases sameLayer : data.layers.atomLayer a = data.layers.atomLayer b
  · by_cases both : profile (data.section15StrongEndTest wf orientation edge ends true) = true ∧
        profile (data.section15StrongEndTest wf orientation edge ends false) = true
    · have alternative : ∃ c, M.Parent a c ∧ Relation.TransGen M.Parent c b := by
        by_contra noChain
        exact notPrimitive ⟨edge, ends, ⟨sameLayer, parent, noChain⟩, both⟩
      exact Or.inr ⟨alternative, data.section15StrongCell_pair wf orientation edge ends sameLayer
        d epsilon profile both.1 both.2⟩
    · have distance (position : Bool)
          (z : Definition73AllEdgeRealAssociatedVariables d M) :
          M.section15StrongTestDistance orientation
            (data.section15StrongEndTest wf orientation edge ends position) z =
          if position then dist (z.1 (M.portEdge p)).1 (z.1 (M.portEdge q)).1
            else dist (z.1 (M.portEdge p)).2 (z.1 (M.portEdge q)).2 := by
        rw [data.section15StrongEndTest_distance wf orientation edge ends position d z]
        have first := (phases d z).1
        have second := (phases d z).2
        change z.1 (data.toyCutOutputEdgeOriginal wf {a, b} true
          ((data.toyCutOutput wf {a, b} true).incidence.portEdge ends.val.1)) =
            z.1 (M.portEdge p) at first
        change z.1 (data.toyCutOutputEdgeOriginal wf {a, b} true
          ((data.toyCutOutput wf {a, b} true).incidence.portEdge ends.val.2)) =
            z.1 (M.portEdge q) at second
        rw [first, second]
      refine Or.inl ⟨shape, a, b, different, rfl, p, q, pMember, qMember, ?_⟩
      rcases data.section15StrongCell_pair_far wf orientation edge ends d epsilon profile both
        with position | velocity
      · exact Or.inl (fun z member => by simpa only [distance, ↓reduceIte] using position z member)
      · exact Or.inr (Or.inl
          (fun z member => by simpa only [distance, Bool.false_eq_true, ↓reduceIte] using velocity z member))
  · exact Or.inl ⟨shape, a, b, different, rfl, p, q, pMember, qMember,
      Or.inr (Or.inr (Or.inr sameLayer))⟩

end
end Boltzmann.Molecule.MoleculeData
