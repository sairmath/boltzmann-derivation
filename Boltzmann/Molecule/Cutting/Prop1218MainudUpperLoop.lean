module

public import Boltzmann.Molecule.Cutting.Prop1218MainudFocusSweep
public import Boltzmann.Molecule.Cutting.Prop1218MainudUpperCleanup

/-!
# Actual finite MAINUD upper loop (1)--(7)

Each pass executes the genuine upper Two cleanup. If upper atoms remain,
the original lowest-candidate rule chooses an anchor, whose frozen focus
is completely swept with actual lower repair. Strict upper-cardinality
descent constructs the outer loop. The recorded anchors are actual
state/atom choices, and their degree-four count bounds the same Run.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}
attribute [local instance] Classical.propDecidable

/-- Chronological MAINUD (1)--(7), preserving each actual cleanup, lowest
anchor, frozen-focus sweep, and the state in which that anchor is chosen.
The final pass stops only because its actual upper carrier is empty. -/
inductive proposition1218MainudUpperTrace (M : RawIncidence)
    (hbond : M.BondOrientationWellFormed) (origin : M.proposition1217UD) :
    M.proposition1217UD → List (Finset M.Atom × Finset M.Atom) →
      Finset M.Atom → List (Finset M.Atom × M.Atom) → Prop
  | done {U : M.proposition1217UD} {T : Finset M.Atom}
      {steps : List (Finset M.Atom × Finset M.Atom)}
      (cleanup : M.proposition1218MainudUpperCleanupTrace U.state U.upper steps T (U.upper ∩ T))
      (empty : U.upper ∩ T = ∅) :
      proposition1218MainudUpperTrace M hbond origin U steps T []
  | phase {U : M.proposition1217UD} {mid after T : Finset M.Atom} {n : M.Atom}
      {head sweep rest : List (Finset M.Atom × Finset M.Atom)}
      {anchors : List (Finset M.Atom × M.Atom)}
      (inside : mid ⊆ U.state)
      (cleanup : M.proposition1218MainudUpperCleanupTrace U.state U.upper head mid (U.upper ∩ mid))
      (anchor : n ∈ U.upper ∩ mid)
      (lowest : if (M.proposition1218MainudCandidates origin (U.restrict mid inside)).Nonempty
        then M.IsLowestIn (M.proposition1218MainudCandidates origin (U.restrict mid inside)) n
        else M.IsLowestIn (U.upper ∩ mid) n)
      (focus : M.proposition1218MainudFocusTrace hbond (U.restrict mid inside) n mid sweep after)
      (afterInside : after ⊆ U.state)
      (tail : proposition1218MainudUpperTrace M hbond origin
        (U.restrict after afterInside) rest T anchors) :
      proposition1218MainudUpperTrace M hbond origin U (head ++ sweep ++ rest) T ((mid, n) :: anchors)

/-- Construct the complete actual upper MAINUD loop from the original
fixed labels and current geometric assumptions. All upper atoms are cut;
the surviving lower carrier is proper. The Four count and lower loss are
charged to the degree-four anchors recorded in this same execution, ready
for the original component charging argument of Proposition 13.13. -/
theorem p1218_mainud_upper_loop_exists
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (regular : M.IsRegular) (noTwo : M.NoTwoOvSegments)
    (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    {hbond : M.BondOrientationWellFormed} {origin U : M.proposition1217UD}
    (source : U.state ⊆ origin.state)
    (upper : U.upper ⊆ origin.upper) (lower : U.lower ⊆ origin.lower)
    (noReverse : ∀ a ∈ origin.lower, ∀ b ∈ origin.upper, ¬ M.Parent a b)
    (none : M.proposition1218SourceUpperTwoConnections origin = ∅)
    (proper : M.proposition1218StageThreeOvProper hbond U.state U.lower)
    (noTop : M.NoCTopFixedEndIn U.state U.upper) :
    ∃ (R : M.proposition1217Run) (anchors : List (Finset M.Atom × M.Atom)),
      R.start = U.state ∧
      M.proposition1218MainudUpperTrace hbond origin U R.steps R.remaining anchors ∧
      R.remaining ⊆ U.state ∧ U.upper ∩ R.remaining = ∅ ∧
      M.proposition1218StageThreeOvProper hbond R.remaining (U.lower ∩ R.remaining) ∧
      (∀ sa ∈ R.steps, M.PieceIsTwo sa.1 sa.2 ∨ M.PieceIsThree sa.1 sa.2 ∨
        M.PieceIsFour sa.1 sa.2 ∨ M.PieceIsThirtyThree sa.1 sa.2) ∧
      R.fourCount ≤ anchors.countP (fun sa => decide (M.degreeIn sa.1 sa.2 = 4)) ∧
      U.lower.card ≤ (U.lower ∩ R.remaining).card +
        3 * R.steps.countP (fun sa => decide (M.PieceIsThirtyThree sa.1 sa.2)) +
          anchors.countP (fun sa => decide (M.degreeIn sa.1 sa.2 = 4)) := by
  classical
  induction bound : U.upper.card using Nat.strong_induction_on generalizing U with
  | h size ih =>
      have currentNoReverse : ∀ a ∈ U.lower, ∀ b ∈ U.upper, ¬ M.Parent a b :=
        fun a ha b hb => noReverse a (lower ha) b (upper hb)
      obtain ⟨C, cStart, cTrace, cShapes, _, cFour, cCount, _, cLower,
        cProper, cTop, cDegrees⟩ :=
        p1218_mainud_upper_cleanup_exists path acyclic regular noTwo top bottom
          proper currentNoReverse noTop
      have cSubset : C.remaining ⊆ U.state := cStart ▸ p1218_remaining_subset C.start C.steps
      let V := U.restrict C.remaining cSubset
      have vLower : V.lower = U.lower := cLower
      have vProper : M.proposition1218StageThreeOvProper hbond V.state V.lower := by
        rw [vLower]
        exact cProper
      by_cases empty : V.upper = ∅
      · refine ⟨C, [], cStart, .done cTrace empty, cSubset, empty, ?_, ?_, ?_, ?_⟩
        · rw [cLower]
          exact cProper
        · exact fun sa member => Or.inl (cShapes sa member)
        · simp only [List.countP_nil, cFour, le_refl]
        · rw [cLower, cCount]
          simp only [Nat.mul_zero, Nat.add_zero, List.countP_nil, le_refl]
      · obtain ⟨n, anchor, lowest, nFocus, focusUpper, full, firstBottom, firstTop, _⟩ :=
          p1218_mainud_next_anchor path acyclic top bottom origin V cDegrees cTop
            (Finset.nonempty_iff_ne_empty.mpr empty)
        have vSource : V.state ⊆ origin.state := cSubset.trans source
        have vUpper : V.upper ⊆ origin.upper := Finset.inter_subset_left.trans upper
        have vLowerSource : V.lower ⊆ origin.lower := Finset.inter_subset_left.trans lower
        have properIntersect : M.proposition1218StageThreeOvProper hbond V.state (V.lower ∩ V.state) := by
          rw [Finset.inter_eq_left.mpr (proposition1217_lower_subset_state V)]
          exact vProper
        obtain ⟨P, pStart, pTrace, pSubset, pProper, pEmpty, pTop, pShapes,
          pFour, _, pCost, pUpper⟩ :=
          p1218_mainud_focus_sweep_exists path acyclic regular noTwo top bottom
            vSource vUpper vLowerSource noReverse none anchor (fun a ha => (full a ha).2)
            (Finset.Subset.refl V.state) properIntersect
            (firstBottom.mono Finset.inter_subset_left) (firstTop.mono Finset.inter_subset_left)
        have pSubsetU : P.remaining ⊆ U.state := pSubset.trans cSubset
        let W := U.restrict P.remaining pSubsetU
        have upperFinal : V.upper ∩ P.remaining = W.upper := by
          change (U.upper ∩ C.remaining) ∩ P.remaining = U.upper ∩ P.remaining
          ext a
          simp only [Finset.mem_inter]
          exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, pSubset h.2⟩, h.2⟩⟩
        have lowerFinal : V.lower ∩ P.remaining = W.lower := by
          rw [vLower]
          rfl
        have wProper : M.proposition1218StageThreeOvProper hbond W.state W.lower := by
          rw [← lowerFinal]
          exact pProper
        have wTop : M.NoCTopFixedEndIn W.state W.upper := by
          rw [← upperFinal]
          exact pTop
        have smaller : W.upper.card < U.upper.card := by
          have strict : W.upper ⊂ V.upper := by
            apply Finset.ssubset_iff_subset_ne.mpr
            refine ⟨?_, ?_⟩
            · rw [← upperFinal]
              exact Finset.inter_subset_left
            · intro equal
              have alive : n ∈ P.remaining := (Finset.mem_inter.mp (equal ▸ anchor)).2
              have impossible := Finset.mem_inter.mpr ⟨nFocus, alive⟩
              rw [pEmpty] at impossible
              exact Finset.notMem_empty n impossible
          have first := Finset.card_lt_card strict
          have second : V.upper.card ≤ U.upper.card := Finset.card_le_card Finset.inter_subset_left
          omega
        obtain ⟨Q, anchors, qStart, qTrace, qSubset, qEmpty, qProper, qShapes, qFour, qCost⟩ :=
          ih W.upper.card (by omega) (pSubsetU.trans source)
            (Finset.inter_subset_left.trans upper) (Finset.inter_subset_left.trans lower)
            wProper wTop rfl
        have qStartP : Q.start = P.remaining := qStart
        have qSubsetP : Q.remaining ⊆ P.remaining := qSubset
        have qUpper : W.upper ∩ Q.remaining = U.upper ∩ Q.remaining := by
          change (U.upper ∩ P.remaining) ∩ Q.remaining = U.upper ∩ Q.remaining
          ext a
          simp only [Finset.mem_inter]
          exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, qSubsetP h.2⟩, h.2⟩⟩
        have qLower : W.lower ∩ Q.remaining = U.lower ∩ Q.remaining := by
          change (U.lower ∩ P.remaining) ∩ Q.remaining = U.lower ∩ Q.remaining
          ext a
          simp only [Finset.mem_inter]
          exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, qSubsetP h.2⟩, h.2⟩⟩
        let H := C.appendRun P pStart
        have hRemaining : H.remaining = P.remaining := C.appendRun_remaining P pStart
        have qStartH : Q.start = H.remaining := qStartP.trans hRemaining.symm
        let R := H.appendRun Q qStartH
        have remaining : R.remaining = Q.remaining := H.appendRun_remaining Q qStartH
        have charge : (if n ∈ V.state ∧ M.degreeIn V.state n = 4 then 1 else 0) =
            (if M.degreeIn V.state n = 4 then 1 else 0) := by
          simp only [proposition1217_upper_subset_state V anchor, true_and]
        rw [charge] at pFour pCost
        have count : (((C.remaining, n) :: anchors).countP
            (fun sa => decide (M.degreeIn sa.1 sa.2 = 4))) =
            anchors.countP (fun sa => decide (M.degreeIn sa.1 sa.2 = 4)) +
              (if M.degreeIn V.state n = 4 then 1 else 0) := by
          simp only [List.countP_cons, decide_eq_true_eq]
          rfl
        refine ⟨R, (C.remaining, n) :: anchors, cStart, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · change M.proposition1218MainudUpperTrace hbond origin U
            ((C.steps ++ P.steps) ++ Q.steps) R.remaining ((C.remaining, n) :: anchors)
          rw [remaining]
          exact .phase cSubset cTrace anchor lowest pTrace pSubsetU qTrace
        · rw [remaining]
          exact qSubsetP.trans pSubsetU
        · rw [remaining, ← qUpper]
          exact qEmpty
        · rw [remaining, ← qLower]
          exact qProper
        · intro sa member
          rcases List.mem_append.mp member with first | last
          · rcases List.mem_append.mp first with cleanup | sweep
            · exact Or.inl (cShapes sa cleanup)
            · exact pShapes sa sweep
          · exact qShapes sa last
        · change (H.appendRun Q qStartH).fourCount ≤ _
          rw [proposition1217Run.appendRun_fourCount, count]
          have hFour : H.fourCount = P.fourCount := by
            change (C.appendRun P pStart).fourCount = _
            rw [proposition1217Run.appendRun_fourCount, cFour, Nat.zero_add]
          rw [hFour]
          omega
        · rw [remaining, count]
          change U.lower.card ≤ (U.lower ∩ Q.remaining).card +
            3 * ((C.steps ++ P.steps) ++ Q.steps).countP
              (fun sa => decide (M.PieceIsThirtyThree sa.1 sa.2)) + _
          rw [List.countP_append, List.countP_append, cCount, Nat.zero_add]
          rw [Finset.inter_eq_left.mpr (proposition1217_lower_subset_state V), vLower] at pCost
          rw [qLower] at qCost
          change (U.lower ∩ P.remaining).card ≤ _ at qCost
          omega

end Boltzmann.Molecule.RawIncidence
