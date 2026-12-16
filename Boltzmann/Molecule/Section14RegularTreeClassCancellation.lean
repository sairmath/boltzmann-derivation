module

public import Boltzmann.Molecule.Section14RegularTreeClassIntegral

/-!
# Proposition 14.2: actual regular integral cancellation on original classes

The paper's boundary convention supplies the unique fixed root top.
Original parent transport carries the genuine highest outsider to that
decorated molecule. Apply the actual canonical normalized pair theorem,
then descend to the existing original tree quotient. Its fixed-point-free
involution cancels every finite invariant family of these actual values.
This is the regular integral class sum, not physical IN identification.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Classical MeasureTheory

noncomputable section

private theorem highest_in_boundary (M : LabeledMolecule)
    (uniqueRoot : MoleculeData.HasUniqueRootLabeledOne M)
    (connected : ∀ line : M.data.incidence.Line,
      HardSphere.definition57ExactComponentOfLine M (M.section14RootLine uniqueRoot) =
        HardSphere.definition57ExactComponentOfLine M line)
    (hasAtom : Nonempty M.data.incidence.Atom) (root current : M.data.incidence.Atom)
    (highest : M.data.incidence.IsHighestIn
      (M.data.incidence.atomFinset \ M.data.incidence.descendantsOf root) current) :
    (M.section14RootBoundary uniqueRoot connected hasAtom).data.incidence.IsHighestIn
      ((M.section14RootBoundary uniqueRoot connected hasAtom).data.incidence.atomFinset \
        (M.section14RootBoundary uniqueRoot connected hasAtom).data.incidence.descendantsOf root) current := by
  let B := M.section14RootBoundary uniqueRoot connected hasAtom
  have descendant (candidate : M.data.incidence.Atom) :
      B.data.incidence.IsDescendant candidate root ↔ M.data.incidence.IsDescendant candidate root := by
    constructor
    · intro related
      exact Relation.ReflTransGen.mono (fun parent child step =>
        (M.section14RootBoundary_parent_iff uniqueRoot connected hasAtom parent child).mp step) root candidate related
    · intro related
      exact Relation.ReflTransGen.mono (fun parent child step =>
        (M.section14RootBoundary_parent_iff uniqueRoot connected hasAtom parent child).mpr step) root candidate related
  have membership (candidate : M.data.incidence.Atom) :
      candidate ∈ B.data.incidence.atomFinset \ B.data.incidence.descendantsOf root ↔
        candidate ∈ M.data.incidence.atomFinset \ M.data.incidence.descendantsOf root := by
    constructor
    · intro member
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩
      intro oldDescendant
      exact (Finset.mem_sdiff.mp member).2 ((B.data.incidence.mem_descendantsOf root candidate).mpr
        ((descendant candidate).mpr ((M.data.incidence.mem_descendantsOf root candidate).mp oldDescendant)))
    · intro member
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩
      intro newDescendant
      exact (Finset.mem_sdiff.mp member).2 ((M.data.incidence.mem_descendantsOf root candidate).mpr
        ((descendant candidate).mp ((B.data.incidence.mem_descendantsOf root candidate).mp newDescendant)))
  refine ⟨(membership current).mpr highest.1, ?_⟩
  intro candidate member precedes
  exact highest.2 candidate ((membership candidate).mp member)
    (Relation.TransGen.mono (fun parent child related =>
      (M.section14RootBoundary_parent_iff uniqueRoot connected hasAtom parent child).mp related) candidate current precedes)

/-- Two actual regular tree terms cancel at every root phase. The unique
fixed boundary, highest atom, last schedule and presentation alignment
are all produced from the original tree representative. -/
theorem LabeledMolecule.section14TreeRegularRootTerm_pair
    {ell cap n d : ℕ} (M : LabeledMolecule)
    (tree : Section14NonDescendantTree ell cap n M)
    (hd : 0 < d) {epsilon : ℝ} (positiveEpsilon : 0 < epsilon)
    (tau : PositiveLayerWidth) (g : PhasePoint d → ℝ) (hg : Measurable g) (z : PhasePoint d) :
    let current := M.section14CanonicalHighestOutside
      (M.section14RootAtom tree.uniqueRoot tree.connected tree.hasAtom) tree.outside
    M.section14TreeRegularRootTerm tree epsilon tau g z +
      (M.section14TwistAt current).section14TreeRegularRootTerm
        (tree.twistAt current) epsilon tau g z = 0 := by
  dsimp only
  let root := M.section14RootAtom tree.uniqueRoot tree.connected tree.hasAtom
  let current := M.section14CanonicalHighestOutside root tree.outside
  let B := M.section14RootBoundary tree.uniqueRoot tree.connected tree.hasAtom
  have highest := highest_in_boundary M tree.uniqueRoot tree.connected tree.hasAtom root current
    (M.section14CanonicalHighestOutside_spec root tree.outside)
  obtain ⟨port, top, attached⟩ := (M.section14RootAtom_spec tree.uniqueRoot tree.connected tree.hasAtom).1
  have uniqueFixed : ∀ edge : B.data.incidence.Edge,
      B.data.incidence.edgeForm edge = .nonemptyEnd .fixed → edge = B.data.incidence.portEdge port := by
    intro edge fixed
    exact ((M.section14RootBoundary_fixed_iff tree.uniqueRoot tree.connected tree.hasAtom edge).mp fixed).trans
      attached.symm
  exact B.section14Canonical_signed_normalized_pair_cancels root current highest port top uniqueFixed
    hd positiveEpsilon (fun _ => z) tau g hg

/-- The actual regular integral values pair on the original unpointed
classes, using the already proved intrinsic class involution. -/
theorem section14RegularTreeClassIntegral_pair {ell cap n d : ℕ}
    (moleculeClass : Section14NonDescendantTreeClass ell cap n)
    (hd : 0 < d) {epsilon : ℝ} (positiveEpsilon : 0 < epsilon)
    (tau : PositiveLayerWidth) (g : PhasePoint d → ℝ) (hg : Measurable g) (z : PhasePoint d) :
    section14RegularTreeClassIntegral moleculeClass epsilon tau g z +
      section14RegularTreeClassIntegral (section14TreeClassTwist moleculeClass) epsilon tau g z = 0 := by
  refine Quotient.inductionOn moleculeClass ?_
  intro representative
  exact representative.1.section14TreeRegularRootTerm_pair representative.2 hd positiveEpsilon tau g hg z

/-- Every finite invariant family cancels with the literal original class
multiplicity one. The summand is the constructed actual regular integral. -/
theorem section14RegularTreeClassIntegral_sum_eq_zero {ell cap n d : ℕ}
    (classes : Finset (Section14NonDescendantTreeClass ell cap n))
    (closed : ∀ moleculeClass ∈ classes, section14TreeClassTwist moleculeClass ∈ classes)
    (hd : 0 < d) {epsilon : ℝ} (positiveEpsilon : 0 < epsilon)
    (tau : PositiveLayerWidth) (g : PhasePoint d → ℝ) (hg : Measurable g) (z : PhasePoint d) :
    ∑ moleculeClass ∈ classes, section14RegularTreeClassIntegral moleculeClass epsilon tau g z = 0 := by
  apply Finset.sum_involution (fun moleculeClass _ => section14TreeClassTwist moleculeClass)
  · intro moleculeClass _
    exact section14RegularTreeClassIntegral_pair moleculeClass hd positiveEpsilon tau g hg z
  · intro moleculeClass _ _
    exact section14TreeClassTwist_ne moleculeClass
  · exact closed
  · intro moleculeClass _
    exact section14TreeClassTwist_involution moleculeClass

end

end Boltzmann.Molecule
