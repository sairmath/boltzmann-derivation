module

public import Boltzmann.Molecule.Cutting.Prop132BrokenCrossingSegments
public import Boltzmann.Molecule.Cutting.Prop1218StageOneRetention

/-!
# Proposition 13.2: degree-two cleanup never breaks a relevant segment

An intact segment meeting both current layers contains no degree-two atom.
Propagate this fact through the actual cleanup trace, retaining both endpoint
memberships in its exact changing partition. Thus cleanup adds no broken
labels to an original upper-crossing family, including the original M1/M2
family used in Proposition13.2.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}

attribute [local instance] Classical.propDecidable

/-- Every intact crossing segment survives the entire actual degree-two
cleanup. Both of its layer witnesses survive each recorded cut. -/
theorem p132_crossing_segmentIntact_of_degreeTwoRun
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (regular : M.IsRegular) (top : M.AtomsHaveTwoTopPorts)
    (bottom : M.AtomsHaveTwoBottomPorts)
    {hbond : M.BondOrientationWellFormed}
    {B S T : Finset M.Atom} {cuts : List M.Atom}
    (trace : M.Section15MaintrDegreeTwoRun B S cuts T) :
    ∀ U : M.proposition1217UD, U.state = S → M.proposition1218StageOneInvariant hbond U →
      ∀ e : M.Edge, M.SegmentIntact U.state e →
        (∃ x ∈ U.upper, x ∈ M.segmentAtoms e) →
        (∃ y ∈ U.lower, y ∈ M.segmentAtoms e) → M.SegmentIntact T e := by
  classical
  induction trace with
  | nil S =>
      intro U state _ e intact _ _
      exact state ▸ intact
  | @cons S T n rest member degree tail ih =>
      intro U state inv e intact upper lower
      obtain ⟨x, hx, xSegment⟩ := upper
      obtain ⟨y, hy, ySegment⟩ := lower
      have nMember : n ∈ U.state := state.symm ▸ (Finset.mem_inter.mp member).2
      have nDegree : M.degreeIn U.state n = 2 := state.symm ▸ degree
      let next := U.afterFreeCut {n}
      have nextState : next.state = S \ {n} := by
        change U.state \ {n} = S \ {n}
        rw [state]
      have nextInv := inv.erase_degreeTwo path acyclic regular top bottom nMember nDegree
      have untouched := p1218_degreeTwo_not_mem_crossing_segment path acyclic regular top bottom
        inv intact hx hy xSegment ySegment nMember nDegree
      have nextIntact : M.SegmentIntact next.state e := by
        intro a onSegment
        exact Finset.mem_sdiff.mpr ⟨intact onSegment,
          fun atN => untouched ((Finset.mem_singleton.mp atN) ▸ onSegment)⟩
      exact ih next nextState nextInv e nextIntact
        ⟨x, Finset.mem_inter.mpr ⟨hx, nextIntact xSegment⟩, xSegment⟩
        ⟨y, Finset.mem_inter.mpr ⟨hy, nextIntact ySegment⟩, ySegment⟩

private theorem label_intact_iff (S : Finset M.Atom) (e : M.Edge) :
    (∃ f : M.Edge, M.maximalOvSegmentOf f = M.maximalOvSegmentOf e ∧ M.SegmentIntact S f) ↔
      M.SegmentIntact S e := by
  constructor
  · rintro ⟨f, equal, intact⟩
    exact (M.segmentIntact_congr S ((p1218_boundary_segmentOf_eq f e).mp equal)).mp intact
  · intro intact
    exact ⟨e, rfl, intact⟩

/-- After any original prefix, the prescribed degree-two cleanup does not
enlarge the broken labels of any original upper-crossing lower family.
All current endpoint memberships follow from intactness and the literal
restricted layer identities. -/
theorem p132_degreeTwoRun_preserves_broken_crossing_family
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (regular : M.IsRegular) (top : M.AtomsHaveTwoTopPorts)
    (bottom : M.AtomsHaveTwoBottomPorts)
    {hbond : M.BondOrientationWellFormed} (U W : M.proposition1217UD)
    (upper : W.upper = U.upper ∩ W.state) (lower : W.lower = U.lower ∩ W.state)
    (inv : M.proposition1218StageOneInvariant hbond W)
    (original : Finset M.Atom) (originalLower : original ⊆ U.lower)
    {B T : Finset M.Atom} {cuts : List M.Atom}
    (trace : M.Section15MaintrDegreeTwoRun B W.state cuts T) :
    (M.proposition1218StageThreeUpperCrossingSegments U original).filter
        (fun label => ¬ ∃ e : M.Edge, M.maximalOvSegmentOf e = label ∧ M.SegmentIntact T e) =
      (M.proposition1218StageThreeUpperCrossingSegments U original).filter
        (fun label => ¬ ∃ e : M.Edge, M.maximalOvSegmentOf e = label ∧ M.SegmentIntact W.state e) := by
  classical
  apply Finset.filter_congr
  intro label member
  obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp member
  obtain ⟨_, _originalIntact, y, yOriginal, ySegment, x, xUpper, xSegment⟩ := Finset.mem_filter.mp he
  simp only [label_intact_iff]
  apply not_congr
  constructor
  · intro intact
    exact intact.mono trace.remaining_subset
  · intro intact
    apply p132_crossing_segmentIntact_of_degreeTwoRun path acyclic regular top bottom trace W rfl inv e intact
    · refine ⟨x, ?_, xSegment⟩
      rw [upper]
      exact Finset.mem_inter.mpr ⟨xUpper, intact xSegment⟩
    · refine ⟨y, ?_, ySegment⟩
      rw [lower]
      exact Finset.mem_inter.mpr ⟨originalLower yOriginal, intact ySegment⟩

end Boltzmann.Molecule.RawIncidence
