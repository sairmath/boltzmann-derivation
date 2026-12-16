module

public import Boltzmann.Molecule.Cutting.Prop1215ActualOption1ZeroCleanup
public import Boltzmann.Molecule.Cutting.Prop1215CurrentOneAttachmentMark

/-!
# The actual cleanup produces the strong lower-component alternative

Proposition 12.15(3b), printed pp.147--148. Use the SAME actual zero-Four
cleanup run. Its positive current attachment and its proved survivor degrees
feed the one-attachment mark theorem, producing the original two-or-one-and-
degree-three alternative on every actual remaining lower component.

All suffix outputs are retained. No caller supplies this alternative, a
mark, or a new run. Original good-connection counts, the component bound G,
prefix alignment and the complete Proposition 12.18 input remain separate.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}

/-- The reached source produces the strong current-component alternative
on its actual cleanup remainder, retaining the same run and survivor laws. -/
theorem q1215_actualOption1_currentStrongCleanup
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
        2 ≤ (M.udIntactBondsBetween C.hbond R.remaining K (C.upSet st.remaining)).card ∨
          (M.udIntactBondsBetween C.hbond R.remaining K (C.upSet st.remaining)).card = 1 ∧
            ∃ n ∈ K, M.degreeIn R.remaining n = 3) ∧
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
  classical
  obtain ⟨R, start, subset, keep, noBottom, terminal, positive, four,
    shapes, forms, degrees, origin⟩ := q1215_actualOption1_currentZeroCleanup
      hpath hacyclic hreg htop hbottom hnoTwo hfull hgeom reaches finished
  have hinv : M.Opt1Invariant C st :=
    opt1_invariant_of_reaches reaches (opt1_invariant_start C)
  have hmono : M.Opt1MonoInvariant C st :=
    M.opt1_monoInvariant_of_reaches hpath hacyclic hreg htop hbottom hgeom
      reaches ⟨M.yfe_noCTopFixedEndIn_start hfull hgeom,
        M.yfe_noCBottomFixedEndIn_start hfull hgeom⟩
  refine ⟨R, start, subset, keep, noBottom, terminal, ?_, four,
    shapes, forms, degrees, origin⟩
  intro K member
  by_cases two :
      2 ≤ (M.udIntactBondsBetween C.hbond R.remaining K (C.upSet st.remaining)).card
  · exact Or.inl two
  · have pos := positive K member
    have one :
        (M.udIntactBondsBetween C.hbond R.remaining K (C.upSet st.remaining)).card = 1 := by
      omega
    obtain ⟨a, ha, component⟩ := (p1218_mem_lowerComponents R.remaining
      (C.downSet st.remaining ∩ R.remaining) K).mp member
    subst K
    exact Or.inr ⟨one, q1215_currentOneAttachment_has_degreeThree
      hpath hacyclic hreg htop hbottom hgeom hinv hmono finished subset degrees ha one⟩

end Boltzmann.Molecule.RawIncidence
