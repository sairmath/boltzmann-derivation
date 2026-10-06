module

public import Boltzmann.Molecule.Cutting.Section15NonprimitiveChain
public import Boltzmann.Molecule.Cutting.Section15OptionOneChronologyOriginal
public import Boltzmann.Molecule.Cutting.Section15WeakGoodThree

/-!
# Section 15: chronological, original-piece nonprimitive refinement

Locked source: Lemma 12.6, page 135, and Proposition 15.1, page 185.
The earlier witness is extracted from the actual state/cut trace starting
at the full original atom carrier. Its free-end-or-bond witness follows
from its positive piece degree. Uniform original parent-time order then
proves the near-time good-three alternative with fixed witnesses.

This is a local original-piece result. Its trace and positive degrees
must be supplied by the actual chosen executor, and its time order by
physical support. Complete heterogeneous output-reader transport and
native good/normal/bad counting are not claimed by this module.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence
noncomputable section
open Classical
variable {M : RawIncidence}

/-- A missing original atom occurs in a genuinely preceding cut record,
not in an arbitrarily supplied comparison set. -/
theorem Section15OptionOneOriginalTrace.mem_cut_of_not_mem_final
    {initial final : Finset M.Atom} {records : List (Finset M.Atom × Finset M.Atom)}
    (trace : M.Section15OptionOneOriginalTrace initial records final)
    {q : M.Atom} (member : q ∈ initial) (gone : q ∉ final) :
    ∃ entry ∈ records, q ∈ entry.2 := by
  induction trace with
  | nil => exact False.elim (gone member)
  | @cons S C T rest subset tail ih =>
    by_cases cut : q ∈ C
    · exact ⟨(S, C), List.mem_cons_self, cut⟩
    · obtain ⟨entry, earlier, contains⟩ := ih (Finset.mem_sdiff.mpr ⟨member, cut⟩) gone
      exact ⟨entry, List.mem_cons_of_mem _ earlier, contains⟩

/-- Source parent-time order controls every original directed chain. -/
theorem section15_time_le_of_precedes (times : M.Atom → ℝ)
    (ordered : ∀ a b, M.Parent a b → times b ≤ times a)
    {a b : M.Atom} (chain : M.Precedes b a) : times b ≤ times a := by
  change Relation.TransGen M.Parent a b at chain
  induction chain using Relation.TransGen.trans_induction_on with
  | single edge => exact ordered _ _ edge
  | trans _ _ first second => exact second.trans first

/-- The time alternative of (9.46) for a real preceding positive-degree
piece. No adjacency between the two compared atoms is required. -/
theorem section15_goodThree_of_prior_time
    (path : M.LinePathWellFormed) (allC : M.IsCMolecule)
    (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    {d : ℕ} {epsilon : ℝ}
    {support : Set (Definition73AllEdgeRealAssociatedVariables d M)}
    {prior : List (Finset M.Atom × Finset M.Atom)} {S : Finset M.Atom}
    {a b : M.Atom} (degree : M.pieceDegree S {a} a = 3)
    {entry : Finset M.Atom × Finset M.Atom} (earlier : entry ∈ prior)
    (member : b ∈ entry.2) (positive : 0 < M.pieceDegree entry.1 entry.2 b)
    (close : ∀ z ∈ support, |z.2 a - z.2 b| ≤ initialLinkFarFactor d epsilon) :
    M.Section15WeakGoodThree d epsilon support prior S a := by
  obtain ⟨p, atAtom, form⟩ := M.section15_piece_positive_degree_nonfixed_port path allC positive
  exact ⟨⟨a, rfl, degree⟩, allC _, M.toy_fixed_piece_port_of_degree_three top bottom degree,
    Or.inr ⟨entry, earlier, b, member, p, atAtom, form, close⟩⟩

/-- On the near-time branch, the actual A-shape chooses which endpoint
to cut as a good three and which endpoint becomes a two. All choices,
including the earlier comparison atom and its nonfixed port, are uniform
on the support. This is the source local refinement, not an assumed gain. -/
theorem section15_nonprimitive_near_refinement
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (allC : M.IsCMolecule) (top : M.AtomsHaveTwoTopPorts)
    (bottom : M.AtomsHaveTwoBottomPorts)
    {d : ℕ} {epsilon : ℝ}
    (support : Set (Definition73AllEdgeRealAssociatedVariables d M))
    (ordered : ∀ z ∈ support, ∀ a b, M.Parent a b → z.2 b ≤ z.2 a)
    {prior : List (Finset M.Atom × Finset M.Atom)} {S : Finset M.Atom}
    (trace : M.Section15OptionOneOriginalTrace Finset.univ prior S)
    (positive : ∀ entry ∈ prior, ∀ q ∈ entry.2, 0 < M.pieceDegree entry.1 entry.2 q)
    {a b : M.Atom} (liveA : a ∈ S) (liveB : b ∈ S)
    (parent : M.Parent a b)
    (alternative : ∃ c, M.Parent a c ∧ Relation.TransGen M.Parent c b)
    (shape : M.PieceIsThirtyThreeA S {a, b})
    (close : ∀ z ∈ support, |z.2 a - z.2 b| ≤ initialLinkFarFactor d epsilon) :
    ∃ m n, m ≠ n ∧ ({a, b} : Finset M.Atom) = {m, n} ∧
      M.Section15WeakGoodThree d epsilon support prior S m ∧
      M.PieceIsTwo (S.erase m) {n} := by
  obtain ⟨q, gone, upper, lower⟩ := M.section15_thirtyThreeA_removed_intermediate
    path acyclic allC top bottom liveA liveB parent alternative shape
  obtain ⟨entry, earlier, contains⟩ := trace.mem_cut_of_not_mem_final (Finset.mem_univ q) gone
  obtain ⟨m, n, different, carrier, two⟩ := shape.2
  have mMember : m ∈ ({a, b} : Finset M.Atom) := by rw [carrier]; simp
  have degree : M.pieceDegree S {m} m = 3 := by
    rw [M.pieceDegree_eq_degreeIn path (M.isRegular_of_isCMolecule allC)
      (Finset.mem_singleton_self m)]
    rw [← M.pieceDegree_eq_degreeIn path (M.isRegular_of_isCMolecule allC) mMember]
    exact M.pieceDegree_eq_three_of_pieceIsThirtyThree shape.1 m mMember
  refine ⟨m, n, different, carrier, ?_, ⟨n, rfl, two⟩⟩
  apply M.section15_goodThree_of_prior_time path allC top bottom degree
    earlier contains (positive entry earlier q contains)
  intro z member
  have upperTime := M.section15_time_le_of_precedes z.2 (ordered z member) upper
  have lowerTime := M.section15_time_le_of_precedes z.2 (ordered z member) lower
  have both := section15_time_gaps_le_of_between lowerTime upperTime (close z member)
  rcases Finset.mem_insert.mp mMember with rfl | equal
  · exact both.1
  · exact Finset.mem_singleton.mp equal ▸ both.2

end
end Boltzmann.Molecule.RawIncidence
