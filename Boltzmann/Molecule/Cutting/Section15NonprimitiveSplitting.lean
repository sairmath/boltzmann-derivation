module

public import Boltzmann.Molecule.Cutting.Section15NonprimitiveRefinement

/-!
# Section 15: the literal two-branch nonprimitive time splitting

Source: Lemma 12.6, page 135, and Proposition 15.1, page 185. The near
and far branches partition the same original input function exactly.
The far branch has the existing good-33A predicate with actual fixed ends;
the near branch admits the previously proved chronological good-three/two
refinement. Boundary equality is assigned to the near branch, so the
branches are disjoint even though the source inequalities allow equality.

Physical support order, chronological trace realization, and transport
through the complete cut executor remain explicit. These local branches
are not a replacement error function or an equation-(3.20) claim.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence
noncomputable section
open Classical
variable {M : RawIncidence}

def section15PairTimeNear (M : RawIncidence) (d : ℕ) (epsilon : ℝ)
    (a b : M.Atom) : Set (Definition73AllEdgeRealAssociatedVariables d M) :=
  {z | |z.2 a - z.2 b| ≤ initialLinkFarFactor d epsilon}

theorem section15PairTimeNear_measurableSet (d : ℕ) (epsilon : ℝ) (a b : M.Atom) :
    MeasurableSet (M.section15PairTimeNear d epsilon a b) := by
  have times (a : M.Atom) : Measurable
      (fun z : Definition73AllEdgeRealAssociatedVariables d M => z.2 a) :=
    (measurable_pi_apply a).comp measurable_snd
  exact measurableSet_le ((times a).sub (times b)).abs measurable_const

/-- Exactly two disjoint indicator branches of the original function. -/
theorem section15PairTimeNear_indicator_add_compl (d : ℕ) (epsilon : ℝ) (a b : M.Atom)
    (Q : Definition73AllEdgeRealAssociatedVariables d M → ℝ) :
    (M.section15PairTimeNear d epsilon a b).indicator Q +
      (M.section15PairTimeNear d epsilon a b)ᶜ.indicator Q = Q := by
  funext z
  by_cases near : z ∈ M.section15PairTimeNear d epsilon a b <;> simp [near]

/-- The far-time branch is good 33A with genuine fixed-end witnesses;
separation is required only for this pair, not for all original atoms. -/
theorem section15PairTimeFar_goodThirtyThreeA
    (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    (layers : LayerData M) (d : ℕ) (epsilon : ℝ)
    (support : Set (Definition73AllEdgeRealAssociatedVariables d M))
    {S : Finset M.Atom} {a b : M.Atom} (shape : M.PieceIsThirtyThreeA S {a, b}) :
    M.ToyGoodThirtyThreeA layers d epsilon
      (support ∩ (M.section15PairTimeNear d epsilon a b)ᶜ) S {a, b} := by
  obtain ⟨m, n, different, carrier, _, mDegree, nDegree⟩ := shape.1
  obtain ⟨p, hp⟩ := M.toy_fixed_piece_port_of_degree_three top bottom mDegree
  obtain ⟨q, hq⟩ := M.toy_fixed_piece_port_of_degree_three top bottom nDegree
  refine ⟨shape, m, n, different, carrier, p, q, hp, hq, Or.inr (Or.inr (Or.inl ?_))⟩
  intro z member
  have gap : initialLinkFarFactor d epsilon ≤ |z.2 a - z.2 b| :=
    le_of_lt (lt_of_not_ge member.2)
  have mMember : m = a ∨ m = b := by
    have : m ∈ ({a, b} : Finset M.Atom) := carrier.symm ▸ Finset.mem_insert_self m {n}
    simpa only [Finset.mem_insert, Finset.mem_singleton] using this
  have nMember : n = a ∨ n = b := by
    have : n ∈ ({a, b} : Finset M.Atom) :=
      carrier.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self n)
    simpa only [Finset.mem_insert, Finset.mem_singleton] using this
  rcases mMember with rfl | rfl <;> rcases nMember with rfl | rfl
  · exact False.elim (different rfl)
  · exact gap
  · simpa only [abs_sub_comm] using gap
  · exact False.elim (different rfl)

/-- The near branch uses the very same pair and original chronological
prefix. No supplied good-output predicate replaces the refinement proof. -/
theorem section15PairTimeNear_nonprimitive_refinement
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
    (shape : M.PieceIsThirtyThreeA S {a, b}) :
    ∃ m n, m ≠ n ∧ ({a, b} : Finset M.Atom) = {m, n} ∧
      M.Section15WeakGoodThree d epsilon (support ∩ M.section15PairTimeNear d epsilon a b)
        prior S m ∧ M.PieceIsTwo (S.erase m) {n} :=
  M.section15_nonprimitive_near_refinement path acyclic allC top bottom _
    (fun z hz => ordered z hz.1) trace positive liveA liveB parent alternative shape
    (fun _ hz => hz.2)

end
end Boltzmann.Molecule.RawIncidence
