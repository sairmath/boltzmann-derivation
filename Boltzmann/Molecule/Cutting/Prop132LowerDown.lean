module

public import Boltzmann.Molecule.Cutting.Prop1218SelectPartStandaloneTally
public import Boltzmann.Molecule.Cutting.Prop1218DownFullComponents
public import Boltzmann.Molecule.Cutting.Prop1218StageTwoFullBudget

/-!
# The final DOWN in original 2CONNUP has zero Four cost

The source condition says every full lower component has an actual bond
to upper. A full component surviving wholly inside the original lower
carrier would retain that bond and its upper endpoint, a contradiction.
The original general C/O DOWN trace therefore has no full-component
credit to spend. Its complete elementary replay has zero Four, 33B and 44.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}
attribute [local instance] Classical.propDecidable

/-- The original connecting-bond condition excludes a full component in
any actual remaining whole state contained in the original lower layer. -/
theorem p132_no_full_component_in_lower_remainder
    (path : M.LinePathWellFormed) (regular : M.IsRegular)
    (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    {hbond : M.BondOrientationWellFormed} {source : M.proposition1217UD}
    (connected : ∀ c : M.BondComponent source.lower,
      M.r106IsFullIn source.state (M.componentOfClass source.lower c) →
      (M.udIntactBondsBetween hbond source.state (M.componentOfClass source.lower c) source.upper).Nonempty)
    {S : Finset M.Atom} (inside : S ⊆ source.lower) (a : M.AtomIn S) :
    ¬ M.r106IsFullIn S (M.componentOfAtomIn S a) := by
  intro full
  have keep : S = source.lower ∩ S := (Finset.inter_eq_right.mpr inside).symm
  have original := p1218_full_layer_component_eq path top bottom keep full
  have oldFull : M.r106IsFullIn source.state (M.componentOfAtomIn S a) :=
    M.r106_isFullIn_of_isFullIn_of_subset path regular top bottom
      (inside.trans (proposition1217_lower_subset_state source)) (M.componentOfAtomIn_subset S a) full
  have fullClass : M.r106IsFullIn source.state
      (M.componentOfClass source.lower (M.atomBondComponent source.lower ⟨a.1, inside a.2⟩)) := by
    change M.r106IsFullIn source.state (M.componentOfAtomIn source.lower ⟨a.1, inside a.2⟩)
    rw [original]
    exact oldFull
  obtain ⟨e, member⟩ := connected (M.atomBondComponent source.lower ⟨a.1, inside a.2⟩) fullClass
  change e ∈ M.udIntactBondsBetween hbond source.state
    (M.componentOfAtomIn source.lower ⟨a.1, inside a.2⟩) source.upper at member
  rw [original] at member
  obtain ⟨x, hx, y, hy, via⟩ := M.ud_bondBetween_of_mem_udIntactBondsBetween hbond member
  have endpoints := p1218_endpoints_mem_segmentAtoms via
  have intact : M.SegmentIntact S e.val := M.r106_segmentIntact_of_isFullIn path top bottom full hx endpoints.1
  exact Finset.disjoint_left.mp source.disjoint_parts hy (inside (intact endpoints.2))

/-- The original DOWN is constructed and replayed on the actual lower
remainder. Its zero Four count follows from source bonds and the same
trace's full-component charge, rather than an assumed numerical bound. -/
theorem p132_lower_down_exists
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (regular : M.IsRegular) (noTwo : M.NoTwoOvSegments)
    (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    {hbond : M.BondOrientationWellFormed} {source : M.proposition1217UD}
    (connected : ∀ c : M.BondComponent source.lower,
      M.r106IsFullIn source.state (M.componentOfClass source.lower c) →
      (M.udIntactBondsBetween hbond source.state (M.componentOfClass source.lower c) source.upper).Nonempty)
    (S : Finset M.Atom) (inside : S ⊆ source.lower)
    (noBottom : M.NoCBottomFixedEndIn S S) :
    ∃ (fin : DownState M) (t p : ℕ) (R : M.proposition1217Run),
      M.DownCountedRun (⟨S, ∅, ∅⟩ : DownState M) fin t 0 p ∧ fin.remaining = ∅ ∧
      R.start = S ∧ R.remaining = ∅ ∧ R.fourCount = 0 ∧
      ∀ sa ∈ R.steps, ¬ M.PieceIsThirtyThreeB sa.1 sa.2 ∧ ¬ M.PieceIsFortyFour sa.1 sa.2 := by
  classical
  let st0 : DownState M := ⟨S, ∅, ∅⟩
  have invariant : M.DownInvariant st0 := by
    refine ⟨by simp [st0], Or.inl ⟨rfl, rfl⟩, ?_⟩
    intro a anchor
    simp [st0] at anchor
  have mono : M.MonoDownProperty st0 := by
    constructor
    · intro p member
      simp [st0] at member
    · simpa only [st0, Finset.empty_sdiff, Finset.sdiff_empty] using noBottom
  obtain ⟨fin, t, f, p, run, empty⟩ := M.downExists_countedRun path acyclic regular top bottom st0 invariant mono
  have trace := M.downTrace_of_countedRun path regular run
  have allStates : ∀ st, M.DownReaches st0 st → M.DownInvariant st ∧ M.MonoDownProperty st :=
    fun st reach => M.monoDownProperty_downReaches path acyclic regular top bottom reach invariant mono
  have bound := M.p1218_downTrace_count_le_full_components path acyclic regular top bottom trace invariant mono
  have layerBound := p1218_global_full_components_in_layer_count_le path (Finset.Subset.refl S)
  letI : IsEmpty {c : M.BondComponent S // M.r106IsFullIn S (M.componentOfClass S c)} := ⟨by
    intro c
    let a : M.AtomIn S := Quotient.out c.1
    have same : M.atomBondComponent S a = c.1 := Quotient.out_eq c.1
    apply p132_no_full_component_in_lower_remainder path regular top bottom connected inside a
    simpa only [componentOfAtomIn, same] using c.2⟩
  have noCredit : Nat.card {c : M.BondComponent S // M.r106IsFullIn S (M.componentOfClass S c)} = 0 :=
    by simp [Nat.card_eq_fintype_card]
  change _ ≤ Nat.card {c : M.BondComponent S // M.r106IsFullIn S (M.componentOfClass S c)} at layerBound
  rw [noCredit] at layerBound
  have zero : f = 0 := Nat.eq_zero_of_le_zero (bound.trans layerBound)
  obtain ⟨R, start, remaining, count, excluded⟩ := p1218_downTrace_elementary_run st0
    (fun st reach => (allStates st reach).1) (by
      intro st next B reach step nonempty
      obtain ⟨inv, mon⟩ := allStates st reach
      exact ⟨M.d122a_downStep_pieceIsElementary path acyclic regular top bottom noTwo step inv mon nonempty,
        M.d122a_downStep_not_pieceIsFortyFour path acyclic regular top bottom noTwo step inv mon nonempty,
        M.d122a_downStep_not_pieceIsThirtyThreeB path acyclic regular top bottom noTwo step inv mon nonempty⟩)
    trace Relation.ReflTransGen.refl
  exact ⟨fin, t, p, R, zero ▸ run, empty, start, remaining.trans empty, count.trans zero,
    fun sa member => ⟨(excluded sa member).2, (excluded sa member).1⟩⟩

end Boltzmann.Molecule.RawIncidence
