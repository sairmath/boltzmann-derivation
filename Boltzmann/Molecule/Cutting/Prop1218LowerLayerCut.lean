module

public import Boltzmann.Molecule.Cutting.Prop1218LowerLayerNearProper

/-!
# Connected lower repair while the original upper carrier survives

A connected repair removes the changed atom in its current component.
Every surviving neighbour is therefore unchanged from the proper
reference. If those reference neighbours are four, the exact cut boundary
law creates one new three per affected remaining component. The whole-state forest
boundary injection separates these changes, while untouched components
retain their previous single loss.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}
attribute [local instance] Classical.propDecidable

/-- The geometric single-loss invariant survives an actual connected cut
containing its changed atom while the upper carrier stays present.
The hypotheses are ordinary current connectedness and reference boundary
geometry; pair and triple legality must supply them at their source. -/
theorem p1218_lowerLayer_nearProper_cut_connected
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (regular : M.IsRegular) (noTwo : M.NoTwoOvSegments)
    {hbond : M.BondOrientationWellFormed} {R B : Finset M.Atom}
    {U : M.proposition1217UD}
    (state : M.proposition1218LowerLayerNearProper hbond R U.state U.lower)
    (noReverse : ∀ a ∈ U.lower, ∀ b ∈ U.upper, ¬ M.Parent a b)
    (inside : B ⊆ U.lower)
    (connected : ∀ x y : M.AtomIn B, M.proposition1218SameOvComponentWithin U.state B x y)
    (pivot : M.AtomIn B) (changed : M.degreeIn U.state pivot.val ≠ M.degreeIn R pivot.val)
    (boundaryFour : ∀ q ∈ M.proposition1218StageTwoOvBoundary U.state U.lower B, M.degreeIn R q = 4) :
    M.proposition1218LowerLayerNearProper hbond R (U.state \ B) (U.lower \ B) := by
  classical
  let Q := M.proposition1218StageTwoOvBoundary U.state U.lower B
  have nonempty : B.Nonempty := ⟨pivot.val, pivot.property⟩
  have region : B ⊆ M.proposition1218StageTwoLowerComponent U.state U.lower pivot.val := by
    have transport {x y : M.AtomIn B} (same : M.proposition1218SameOvComponentWithin U.state B x y) :
        (x.val ∈ M.proposition1218StageTwoLowerComponent U.state U.lower pivot.val ↔
          y.val ∈ M.proposition1218StageTwoLowerComponent U.state U.lower pivot.val) := by
      induction same with
      | rel x y adjacent =>
          exact ⟨fun hx => p1218_component_ovNeighbour path (U := U) noReverse
            (Finset.Subset.refl U.state) hx (inside y.property) adjacent,
            fun hy => p1218_component_ovNeighbour path (U := U) noReverse
              (Finset.Subset.refl U.state) hy (inside x.property) adjacent.symm⟩
      | refl _ => exact Iff.rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ left right => exact left.trans right
    intro b member
    exact (transport (connected pivot ⟨b, member⟩)).mp
      (p1218_lowerComponent_self (inside pivot.property))
  have pivotBoundary {q : M.Atom} (boundary : q ∈ Q) :
      q ∈ M.proposition1218StageTwoLowerComponent U.state U.lower pivot.val := by
    obtain ⟨alive, b, member, near⟩ := (p1218_mem_stageTwoOvBoundary U.state U.lower B q).mp boundary
    exact p1218_component_ovNeighbour path (U := U) noReverse (Finset.Subset.refl U.state)
      (region member) (Finset.mem_sdiff.mp alive).1 near.symm
  have unchangedInComponent {q : M.Atom} (alive : q ∈ U.lower \ B)
      (member : q ∈ M.proposition1218StageTwoLowerComponent U.state U.lower pivot.val) :
      M.degreeIn U.state q = M.degreeIn R q := by
    by_contra qChanged
    have same := (p1218_mem_lowerComponent_iff (inside pivot.property)
      (Finset.mem_sdiff.mp alive).1).mp member
    have equal : q = pivot.val := congrArg (fun z : M.AtomIn U.lower => z.val) (state.separated
      ⟨q, (Finset.mem_sdiff.mp alive).1⟩ ⟨pivot.val, inside pivot.property⟩ same qChanged changed)
    exact (Finset.mem_sdiff.mp alive).2 (equal.symm ▸ pivot.property)
  have untouched {q : M.Atom} (alive : q ∈ U.lower \ B) (outside : q ∉ Q) :
      M.degreeIn (U.state \ B) q = M.degreeIn U.state q :=
    p1218_boundary_degree_eq_of_not_mem path regular (proposition1217_lower_subset_state U) alive outside
  have touched {q : M.Atom} (boundary : q ∈ Q) :
      M.degreeIn R q = 4 ∧ M.degreeIn (U.state \ B) q = 3 := by
    have alive := p1218_stageTwoOvBoundary_subset U.state U.lower B boundary
    have old := unchangedInComponent alive (pivotBoundary boundary)
    have four := boundaryFour q boundary
    have law := p1218_boundary_degree_law path acyclic regular noTwo hbond
      (U := U) state.proper.1 noReverse inside nonempty connected alive
    change M.degreeIn (U.state \ B) q + (if q ∈ Q then 1 else 0) = M.degreeIn U.state q at law
    rw [ite_eq_left boundary, old, four] at law
    exact ⟨four, by omega⟩
  refine ⟨Finset.sdiff_subset.trans state.subset, ?_,
    p1218_ovProper_restrict_carrier state.proper Finset.sdiff_subset, ?_, ?_⟩
  · intro q alive
    exact Finset.mem_sdiff.mpr ⟨state.carrier (Finset.mem_sdiff.mp alive).1,
      (Finset.mem_sdiff.mp alive).2⟩
  · intro q alive
    by_cases boundary : q ∈ Q
    · exact Or.inr (touched boundary)
    · rw [untouched alive boundary]
      exact state.changes q (Finset.mem_sdiff.mp alive).1
  · intro q r same qChanged rChanged
    have oldSame : M.PostCutSameComponentWithin U.state U.lower
        ⟨q.val, (Finset.mem_sdiff.mp q.property).1⟩
        ⟨r.val, (Finset.mem_sdiff.mp r.property).1⟩ :=
      p1218_postCutSameComponentWithin_map Finset.sdiff_subset
        (fun _ _ _ _ adjacent => M.postCutBondAdjacent_mono Finset.sdiff_subset adjacent) same
    have propagate {a b : M.AtomIn (U.lower \ B)}
        (sameAB : M.PostCutSameComponentWithin U.state U.lower
          ⟨a.val, (Finset.mem_sdiff.mp a.property).1⟩
          ⟨b.val, (Finset.mem_sdiff.mp b.property).1⟩)
        (aBoundary : a.val ∈ Q)
        (bChanged : M.degreeIn (U.state \ B) b.val ≠ M.degreeIn R b.val) : b.val ∈ Q := by
      by_contra outside
      have aPivot := (p1218_mem_lowerComponent_iff (inside pivot.property)
        (Finset.mem_sdiff.mp a.property).1).mp (pivotBoundary aBoundary)
      have bPivot := M.postCutSameComponentWithin_trans
        (M.postCutSameComponentWithin_symm sameAB) aPivot
      have member := (p1218_mem_lowerComponent_iff (inside pivot.property)
        (Finset.mem_sdiff.mp b.property).1).mpr bPivot
      exact bChanged ((untouched b.property outside).trans (unchangedInComponent b.property member))
    by_cases qBoundary : q.val ∈ Q
    · have rBoundary := propagate oldSame qBoundary rChanged
      have rComp := (p1218_mem_lowerComponent_iff q.property r.property).mpr
        (M.postCutSameComponentWithin_symm same)
      have equal := p1218_boundaryComponent_eq_imp_eq path noTwo hbond (U := U)
        state.proper.1 noReverse inside nonempty connected rBoundary qBoundary
        (p1218_boundaryComponent_eq_of_mem rComp)
      exact Subtype.ext equal.symm
    · have rOutside : r.val ∉ Q := fun boundary =>
        qBoundary (propagate (M.postCutSameComponentWithin_symm oldSame) boundary qChanged)
      have oldEqual := state.separated
        ⟨q.val, (Finset.mem_sdiff.mp q.property).1⟩
        ⟨r.val, (Finset.mem_sdiff.mp r.property).1⟩ oldSame
        (fun equal => qChanged ((untouched q.property qBoundary).trans equal))
        (fun equal => rChanged ((untouched r.property rOutside).trans equal))
      have values : q.val = r.val := congrArg (fun z : M.AtomIn U.lower => z.val) oldEqual
      exact Subtype.ext values

end Boltzmann.Molecule.RawIncidence
