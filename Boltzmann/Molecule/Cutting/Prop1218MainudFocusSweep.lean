module

public import Boltzmann.Molecule.Cutting.Prop1218MainudFocusDegree

/-!
# The actual finite frozen-focus sweep in MAINUD (6)

Highest selection and the original local cycle are repeated on the same
frozen live upper focus. Each actual cycle removes exactly its selected
upper atom, constructs its own new MONO geometry and restores lower
properness. Cardinal induction constructs the complete chronological Run.
Only its first, anchor cycle can contribute a degree-four charge.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}
attribute [local instance] Classical.propDecidable

/-- Literal MAINUD (3)--(6) execution with a fixed initial focus. Each
macro keeps the actual highest selection and original local-cycle trace;
the empty-focus stopping rule contains no numerical certificate. -/
inductive proposition1218MainudFocusTrace (M : RawIncidence)
    (hbond : M.BondOrientationWellFormed) (base : M.proposition1217UD) (n : M.Atom) :
    Finset M.Atom → List (Finset M.Atom × Finset M.Atom) → Finset M.Atom → Prop
  | nil {S : Finset M.Atom} (empty : M.proposition1218MainudFocus base n ∩ S = ∅) :
      proposition1218MainudFocusTrace M hbond base n S [] S
  | cons {S mid T : Finset M.Atom} {p : M.Atom}
      {head rest : List (Finset M.Atom × Finset M.Atom)}
      (inside : S ⊆ base.state)
      (highest : M.IsHighestIn (M.proposition1218MainudFocus base n ∩ S) p)
      (cycle : M.proposition1218MainudLocalCycle hbond (base.restrict S inside) p head mid)
      (tail : proposition1218MainudFocusTrace M hbond base n mid rest T) :
      proposition1218MainudFocusTrace M hbond base n S (head ++ rest) T

private theorem noTop_of_empty_focus {base : M.proposition1217UD}
    {S : Finset M.Atom} {n : M.Atom}
    (empty : M.proposition1218MainudFocus base n ∩ S = ∅)
    (noTop : M.NoCTopFixedEndIn S
      ((base.upper \ (M.proposition1218MainudFocus base n \ {n})) ∩ S)) :
    M.NoCTopFixedEndIn S (base.upper ∩ S) := by
  apply noTop.mono
  intro a member
  obtain ⟨upper, alive⟩ := Finset.mem_inter.mp member
  refine Finset.mem_inter.mpr ⟨Finset.mem_sdiff.mpr ⟨upper, ?_⟩, alive⟩
  intro strict
  have impossible := Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp strict).1, alive⟩
  rw [empty] at impossible
  exact Finset.notMem_empty a impossible

/-- Construct the entire original frozen-focus sweep, preserving actual
lower properness and every recorded lower degree. The same Run exhausts
exactly the frozen upper focus, restores no-top on the surviving upper
carrier, and spends at most its single surviving degree-four anchor in
both its Four count and its lower atom-loss inequality. -/
theorem p1218_mainud_focus_sweep_exists
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (regular : M.IsRegular) (noTwo : M.NoTwoOvSegments)
    (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    {hbond : M.BondOrientationWellFormed} {origin base : M.proposition1217UD}
    (source : base.state ⊆ origin.state)
    (upper : base.upper ⊆ origin.upper) (lower : base.lower ⊆ origin.lower)
    (noReverse : ∀ a ∈ origin.lower, ∀ b ∈ origin.upper, ¬ M.Parent a b)
    (none : M.proposition1218SourceUpperTwoConnections origin = ∅)
    {n : M.Atom} (anchor : n ∈ base.upper)
    (avoid : ∀ a ∈ M.proposition1218MainudFocus base n \ {n},
      a ∉ M.proposition1218MainudX0 origin ∪ M.proposition1218MainudX1 origin)
    {S : Finset M.Atom} (inside : S ⊆ base.state)
    (proper : M.proposition1218StageThreeOvProper hbond S (base.lower ∩ S))
    (noBottom : M.NoCBottomFixedEndIn S ((M.proposition1218MainudFocus base n \ {n}) ∩ S))
    (noTop : M.NoCTopFixedEndIn S
      ((base.upper \ (M.proposition1218MainudFocus base n \ {n})) ∩ S)) :
    ∃ R : M.proposition1217Run, R.start = S ∧
      M.proposition1218MainudFocusTrace hbond base n S R.steps R.remaining ∧
      R.remaining ⊆ S ∧
      M.proposition1218StageThreeOvProper hbond R.remaining (base.lower ∩ R.remaining) ∧
      M.proposition1218MainudFocus base n ∩ R.remaining = ∅ ∧
      M.NoCTopFixedEndIn R.remaining (base.upper ∩ R.remaining) ∧
      (∀ sa ∈ R.steps, M.PieceIsTwo sa.1 sa.2 ∨ M.PieceIsThree sa.1 sa.2 ∨
        M.PieceIsFour sa.1 sa.2 ∨ M.PieceIsThirtyThree sa.1 sa.2) ∧
      R.fourCount ≤ (if n ∈ S ∧ M.degreeIn S n = 4 then 1 else 0) ∧
      (∀ sa ∈ R.steps, ∀ q ∈ base.lower ∩ sa.1,
        M.degreeIn sa.1 q = 3 ∨ M.degreeIn sa.1 q = 4) ∧
      (base.lower ∩ S).card ≤ (base.lower ∩ R.remaining).card +
        3 * R.steps.countP (fun sa => decide (M.PieceIsThirtyThree sa.1 sa.2)) +
          (if n ∈ S ∧ M.degreeIn S n = 4 then 1 else 0) ∧
      base.upper ∩ R.remaining = (base.upper ∩ S) \ M.proposition1218MainudFocus base n := by
  classical
  have baseNoReverse : ∀ a ∈ base.lower, ∀ b ∈ base.upper, ¬ M.Parent a b :=
    fun a ha b hb => noReverse a (lower ha) b (upper hb)
  induction bound : (M.proposition1218MainudFocus base n ∩ S).card
      using Nat.strong_induction_on generalizing S with
  | h size ih =>
      by_cases empty : M.proposition1218MainudFocus base n ∩ S = ∅
      · let R := M.p1218_emptyRun S
        refine ⟨R, rfl, .nil empty, Finset.Subset.refl S, proper, empty,
          noTop_of_empty_focus empty noTop, ?_, ?_, ?_, ?_, ?_⟩
        · simp [R, p1218_emptyRun]
        · change 0 ≤ _
          exact Nat.zero_le _
        · simp [R, p1218_emptyRun]
        · change (base.lower ∩ S).card ≤ (base.lower ∩ S).card + 3 * 0 + _
          omega
        · change base.upper ∩ S = (base.upper ∩ S) \ M.proposition1218MainudFocus base n
          ext a
          constructor
          · intro member
            refine Finset.mem_sdiff.mpr ⟨member, ?_⟩
            intro focus
            have impossible := Finset.mem_inter.mpr ⟨focus, (Finset.mem_inter.mp member).2⟩
            rw [empty] at impossible
            exact Finset.notMem_empty a impossible
          · exact fun member => (Finset.mem_sdiff.mp member).1
      · obtain ⟨p, highest⟩ := M.exists_isHighestIn acyclic
          (Finset.nonempty_iff_ne_empty.mpr empty)
        obtain ⟨P, pStart, pTrace, pSubset, pProper, pBottom, pTop, pShapes,
          pFour, pDegrees, pCost, pUpper, _, smaller⟩ :=
          p1218_mainud_highest_cycle_exists path acyclic regular noTwo top bottom
            source upper lower noReverse none inside highest proper avoid noBottom noTop
        have missing : n ∉ P.remaining := by
          intro alive
          have equal := p1218_mainud_highest_eq_anchor_of_alive anchor (pSubset alive) highest
          have after : n ∈ base.upper ∩ P.remaining := Finset.mem_inter.mpr ⟨anchor, alive⟩
          rw [pUpper] at after
          exact (Finset.mem_sdiff.mp after).2 (Finset.mem_singleton.mpr equal.symm)
        have headCharge : (if M.degreeIn S p = 4 then 1 else 0) ≤
            (if n ∈ S ∧ M.degreeIn S n = 4 then 1 else 0) := by
          by_cases equal : p = n
          · subst p
            have alive := (Finset.mem_inter.mp highest.1).2
            simp only [alive, true_and]
            exact le_rfl
          · have degree := p1218_mainud_highest_nonanchor_degree_le_three
              path top bottom baseNoReverse equal highest
            have notFour : M.degreeIn S p ≠ 4 := by omega
            simp only [ite_eq_right notFour]
            exact Nat.zero_le _
        obtain ⟨Q, qStart, qTrace, qSubset, qProper, qEmpty, qTop, qShapes,
          qFour, qDegrees, qCost, qUpper⟩ :=
          ih (M.proposition1218MainudFocus base n ∩ P.remaining).card (by omega)
            (pSubset.trans inside) pProper pBottom pTop rfl
        have tailCharge : (if n ∈ P.remaining ∧ M.degreeIn P.remaining n = 4 then 1 else 0) = 0 := by
          simp only [missing, false_and, ite_false]
        rw [tailCharge] at qFour qCost
        let R := P.appendRun Q qStart
        have remaining : R.remaining = Q.remaining := P.appendRun_remaining Q qStart
        refine ⟨R, pStart, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · change M.proposition1218MainudFocusTrace hbond base n S
            (P.steps ++ Q.steps) R.remaining
          rw [remaining]
          exact .cons inside highest pTrace qTrace
        · rw [remaining]
          exact qSubset.trans pSubset
        · rw [remaining]
          exact qProper
        · rw [remaining]
          exact qEmpty
        · rw [remaining]
          exact qTop
        · intro sa member
          exact (List.mem_append.mp member).elim (pShapes sa) (qShapes sa)
        · change (P.appendRun Q qStart).fourCount ≤ _
          rw [proposition1217Run.appendRun_fourCount]
          omega
        · intro sa member q alive
          exact (List.mem_append.mp member).elim
            (fun first => pDegrees sa first q alive) (fun last => qDegrees sa last q alive)
        · rw [remaining]
          change (base.lower ∩ S).card ≤ (base.lower ∩ Q.remaining).card +
            3 * (P.steps ++ Q.steps).countP (fun sa => decide (M.PieceIsThirtyThree sa.1 sa.2)) + _
          rw [List.countP_append]
          omega
        · rw [remaining, qUpper, pUpper]
          have pFocus := (Finset.mem_inter.mp highest.1).1
          ext a
          simp only [Finset.mem_sdiff, Finset.mem_singleton]
          constructor
          · exact fun h => ⟨h.1.1, h.2⟩
          · intro h
            exact ⟨⟨h.1, fun equal => h.2 (equal ▸ pFocus)⟩, h.2⟩

end Boltzmann.Molecule.RawIncidence
