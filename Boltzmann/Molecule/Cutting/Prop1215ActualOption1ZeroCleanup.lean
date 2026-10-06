module

public import Boltzmann.Molecule.Cutting.Prop1215CurrentZeroComponentMark
public import Boltzmann.Molecule.Cutting.Prop1215CurrentZeroCleanup

/-!
# Actual Option 1 source produces its current-component cleanup

Definition 12.14(iii), printed pp.145--148. The SAME reached finished
Option 1 state supplies both invariants, the lower terminal/fixed-end
conditions and each zero component's degree-three mark. The finite DOWN
producer then constructs the actual suffix with zero Four cost.

This does not relabel the old finished state as the new residual. The
returned run has its own exact remaining state. Prefix concatenation,
the strong one-bond alternative and numerical connection bounds remain
separate consumers. No cleanup or mark certificate is an input.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}

/-- The genuine reached source supplies all local cleanup marks and
structural conditions, yielding a real zero-Four suffix on that state. -/
theorem q1215_actualOption1_currentZeroCleanup
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hreg : M.IsRegular) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) (hnoTwo : M.NoTwoOvSegments)
    (hfull : M.IsFull) {C : M.Opt1Setup} (hgeom : M.Opt1Geometry C)
    {st : Opt1State M} (reaches : M.Opt1Reaches C (opt1Start C) st)
    (finished : st.stage = .finished) :
    ∃ R : M.proposition1217Run,
      R.start = st.remaining ∧ R.remaining ⊆ st.remaining ∧
      C.upSet st.remaining ⊆ R.remaining ∧
      M.NoCBottomFixedEndIn R.remaining (C.downSet st.remaining ∩ R.remaining) ∧
      (∀ a ∈ C.downSet st.remaining ∩ R.remaining, M.degreeIn R.remaining a ≠ 2) ∧
      (∀ K ∈ M.proposition1218StageTwoLowerComponents R.remaining
          (C.downSet st.remaining ∩ R.remaining),
        0 < (M.udIntactBondsBetween C.hbond R.remaining K (C.upSet st.remaining)).card) ∧
      R.fourCount = 0 ∧
      (∀ sa ∈ R.steps, M.PieceIsTwo sa.1 sa.2 ∨ M.PieceIsThree sa.1 sa.2 ∨
        M.PieceIsThirtyThreeA sa.1 sa.2) ∧
      (∀ p : M.Port, M.portAtom p ∈ R.remaining →
        M.portForm R.remaining p = M.portForm st.remaining p) ∧
      (∀ n ∈ R.remaining, M.degreeIn R.remaining n = M.degreeIn st.remaining n) ∧
      (∀ sa ∈ R.steps, ∃ K ∈ M.proposition1218StageTwoLowerComponents st.remaining
          (C.downSet st.remaining),
        (M.udIntactBondsBetween C.hbond st.remaining K (C.upSet st.remaining)).card = 0 ∧
          sa.2 ⊆ K) := by
  let hinv : M.Opt1Invariant C st :=
    opt1_invariant_of_reaches reaches (opt1_invariant_start C)
  let hmono : M.Opt1MonoInvariant C st :=
    M.opt1_monoInvariant_of_reaches hpath hacyclic hreg htop hbottom hgeom
      reaches ⟨M.yfe_noCTopFixedEndIn_start hfull hgeom,
        M.yfe_noCBottomFixedEndIn_start hfull hgeom⟩
  let U : M.proposition1217UD :=
    { state := st.remaining
      upper := C.upSet st.remaining
      lower := C.downSet st.remaining
      union_eq := opt1_upSet_union_downSet C st.remaining
      disjoint_parts := M.ud_disjoint_udUpSet_udDownSet C.hbond C.refinement
        C.zetaD C.zetaU C.Ycomp st.remaining }
  have noReverse : ∀ a ∈ U.lower, ∀ b ∈ U.upper, ¬ M.Parent a b :=
    M.opt1_downSet_not_parent_upSet hgeom
      (opt1_remaining_subset_band C hinv (Or.inr (Or.inr (Or.inr finished))))
  have noBottom : M.NoCBottomFixedEndIn U.state U.lower :=
    opt1_downSet_noCBottomFixedEnd C hgeom hinv hmono finished
  have terminal : ∀ a ∈ U.lower, M.degreeIn U.state a ≠ 2 := by
    intro a ha
    exact hinv.noDegTwo finished a (proposition1217_lower_subset_state U ha)
  have marks : ∀ a ∈ U.lower,
      (M.udIntactBondsBetween C.hbond U.state
        (M.proposition1218StageTwoLowerComponent U.state U.lower a) U.upper).card = 0 →
      ∃ n ∈ M.proposition1218StageTwoLowerComponent U.state U.lower a,
        M.degreeIn U.state n = 3 := by
    intro a ha zero
    exact q1215_currentZeroComponent_has_degreeThree hpath hacyclic hreg htop hbottom
      hgeom hinv hmono finished ha zero
  exact q1215_currentZeroCleanup_exists hpath hacyclic hreg htop hbottom hnoTwo
    C.hbond U noReverse noBottom terminal marks

end Boltzmann.Molecule.RawIncidence
