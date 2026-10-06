module

public import Boltzmann.Molecule.Cutting.Prop133DetachedUpperGeometry

/-!
# The same source UD after removing an isolated upper carrier

Removing a segment-closed upper carrier changes no remaining port form or
degree. Canonical geometry survives, the lower layer is literally unchanged,
and the original source upper M2 family is exactly preserved.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}

/-- The complement of a union of maximal segments is another such union. -/
theorem p133_segmentClosed_compl {A : Finset M.Atom} (closed : M.SegmentClosed A) :
    M.SegmentClosed Aᶜ := by
  classical
  intro e a onSegment outside b other
  apply Finset.mem_compl.mpr
  intro member
  exact (Finset.mem_compl.mp outside) (closed e b other member onSegment)

/-- A segment through a retained atom has exactly its old intactness after
the isolated carrier is removed. -/
theorem p133_isolated_segmentIntact {A S : Finset M.Atom} (closed : M.SegmentClosed A)
    {a : M.Atom} {e : M.Edge} (outside : a ∉ A) (onSegment : a ∈ M.segmentAtoms e) :
    M.SegmentIntact (S \ A) e ↔ M.SegmentIntact S e := by
  classical
  simpa only [Finset.sdiff_eq_inter_compl] using
    M.segmentIntact_inter_iff (p133_segmentClosed_compl closed) S onSegment
      (Finset.mem_compl.mpr outside)

/-- Literal port forms are unchanged on every atom outside the removed carrier. -/
theorem p133_isolated_portForm {A S : Finset M.Atom} (closed : M.SegmentClosed A)
    {p : M.Port} (outside : M.portAtom p ∉ A) : M.portForm (S \ A) p = M.portForm S p := by
  classical
  unfold portForm
  rw [p133_isolated_segmentIntact closed outside (M.portAtom_mem_segmentAtoms p)]

/-- The degree identity uses the same original ports. -/
theorem p133_isolated_degree {A S : Finset M.Atom} (closed : M.SegmentClosed A)
    {a : M.Atom} (outside : a ∉ A) : M.degreeIn (S \ A) a = M.degreeIn S a := by
  classical
  have ports : M.nonFixedPortsIn (S \ A) a = M.nonFixedPortsIn S a := by
    ext p
    rw [M.mem_nonFixedPortsIn, M.mem_nonFixedPortsIn]
    by_cases owner : M.portAtom p = a
    · rw [p133_isolated_portForm closed (owner.symm ▸ outside)]
    · simp only [owner, false_and]
  exact congrArg Finset.card ports

/-- No cleanup is needed after an isolated cut: the original canonical
forest, degree and fixed-end conditions all persist. -/
theorem p133_isolated_canonical
    {hbond : M.BondOrientationWellFormed} {U : M.proposition1217UD}
    (canonical : M.proposition1217IsCanonicalUD hbond U)
    {A : Finset M.Atom} (closed : M.SegmentClosed A) :
    M.proposition1217IsCanonicalUD hbond (U.afterFreeCut A) := by
  refine ⟨⟨M.opt1_isForestIn_of_subset hbond Finset.inter_subset_left canonical.1.1,
    M.opt1_isForestIn_of_subset hbond Finset.inter_subset_left canonical.1.2.1,
    ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro a member
    obtain ⟨upper, remaining⟩ := Finset.mem_inter.mp member
    change M.degreeIn (U.state \ A) a ≠ 2
    rw [p133_isolated_degree closed (Finset.mem_sdiff.mp remaining).2]
    exact canonical.1.2.2.1 a upper
  · intro a member
    obtain ⟨lower, remaining⟩ := Finset.mem_inter.mp member
    change M.degreeIn (U.state \ A) a ≠ 2
    rw [p133_isolated_degree closed (Finset.mem_sdiff.mp remaining).2]
    exact canonical.1.2.2.2.1 a lower
  · intro a lower b upper
    exact canonical.1.2.2.2.2 a (Finset.mem_inter.mp lower).1 b (Finset.mem_inter.mp upper).1
  · intro p member kind side fixed
    obtain ⟨upper, remaining⟩ := Finset.mem_inter.mp member
    change M.portForm (U.state \ A) p = EdgeForm.nonemptyEnd EndStatus.fixed at fixed
    rw [p133_isolated_portForm closed (Finset.mem_sdiff.mp remaining).2] at fixed
    exact canonical.2.1 p upper kind side fixed
  · intro p member kind side fixed
    obtain ⟨lower, remaining⟩ := Finset.mem_inter.mp member
    change M.portForm (U.state \ A) p = EdgeForm.nonemptyEnd EndStatus.fixed at fixed
    rw [p133_isolated_portForm closed (Finset.mem_sdiff.mp remaining).2] at fixed
    exact canonical.2.2 p lower kind side fixed

/-- An upper-only cut leaves exactly the same original lower atom carrier. -/
theorem p133_upper_cut_lower_eq {U : M.proposition1217UD} {A : Finset M.Atom}
    (upper : A ⊆ U.upper) : (U.afterFreeCut A).lower = U.lower := by
  classical
  apply Finset.Subset.antisymm Finset.inter_subset_left
  intro a lower
  exact Finset.mem_inter.mpr ⟨lower, Finset.mem_sdiff.mpr
    ⟨proposition1217_lower_subset_state U lower,
      fun removed => Finset.disjoint_left.mp U.disjoint_parts (upper removed) lower⟩⟩

/-- The isolated upper cut preserves the entire original upper M2 set,
not just a surrogate count of surviving seeds. -/
theorem p133_isolated_upper_twoConnections_eq {U : M.proposition1217UD}
    {A : Finset M.Atom} (upper : A ⊆ U.upper) (closed : M.SegmentClosed A) :
    M.proposition1218SourceUpperTwoConnections (U.afterFreeCut A) =
      M.proposition1218SourceUpperTwoConnections U := by
  classical
  have lowerEq := p133_upper_cut_lower_eq upper
  ext n
  simp only [proposition1218SourceUpperTwoConnections, Finset.mem_filter]
  constructor
  · rintro ⟨member, _, e, f, lines, b, lowerB, c, lowerC, distinct,
      intactE, intactF, ne, be, nf, cf⟩
    have nUpper := (Finset.mem_inter.mp member).1
    exact ⟨nUpper, nUpper, e, f, lines, b, lowerEq ▸ lowerB, c, lowerEq ▸ lowerC,
      distinct, intactE.mono Finset.sdiff_subset, intactF.mono Finset.sdiff_subset, ne, be, nf, cf⟩
  · rintro ⟨member, _, e, f, lines, b, lowerB, c, lowerC, distinct,
      intactE, intactF, ne, be, nf, cf⟩
    have outside : n ∉ A := by
      intro removed
      exact Finset.disjoint_left.mp U.disjoint_parts (upper (closed e n ne removed be)) lowerB
    have nUpper : n ∈ (U.afterFreeCut A).upper :=
      Finset.mem_inter.mpr ⟨member, Finset.mem_sdiff.mpr
        ⟨proposition1217_upper_subset_state U member, outside⟩⟩
    exact ⟨nUpper, nUpper, e, f, lines, b, lowerEq.symm ▸ lowerB, c, lowerEq.symm ▸ lowerC,
      distinct, (p133_isolated_segmentIntact closed outside ne).mpr intactE,
      (p133_isolated_segmentIntact closed outside nf).mpr intactF, ne, be, nf, cf⟩

end Boltzmann.Molecule.RawIncidence
