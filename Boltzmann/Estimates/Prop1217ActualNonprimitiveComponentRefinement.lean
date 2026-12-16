module

public import Boltzmann.Estimates.Prop1217ActualTallyComponents
public import Boltzmann.Estimates.Prop1217ActualBrokenPartnerGood
public import Boltzmann.Molecule.Cutting.Lemma126
public import Boltzmann.Molecule.Cutting.Definition94Toy

/-!
# Nonprimitive refinement on the actual recorded component list

Generate CutMolecule.Sound from the complete actual tally: broken segments
are witnessed by earlier recorded pieces, and the same chain gives the
nonempty and disjoint invariants. Apply the already proved Lemma 12.6 to
this actual list, producing a legal singleton cut with good 3 / normal 2
outputs in the near subcase. No Sound certificate, cut law, allgood
convention or refinement outcome is an input.

Original-source primitivity transport, later-history gain preservation,
the exceptional pair budget and C12 absorption remain separate obligations.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere
open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence

private theorem support_iff {M : RawIncidence}
    (steps : List (Finset M.Atom × Finset M.Atom)) (n : M.Atom) :
    n ∈ (q1217StepsCutTree M steps).support ↔ ∃ sa ∈ steps, n ∈ sa.2 := by
  induction steps with
  | nil => simp [q1217StepsCutTree]
  | cons sa rest ih => simp [q1217StepsCutTree, ih]

private theorem prior_atom_in_take {M : RawIncidence}
    (steps : List (Finset M.Atom × Finset M.Atom))
    (disjoint : steps.Pairwise fun sa sb => Disjoint sa.2 sb.2)
    {i : ℕ} {sa : Finset M.Atom × Finset M.Atom}
    (atIndex : steps[i]? = some sa) (nonempty : sa.2.Nonempty)
    {A : Finset M.Atom} (order : M.CutPrecedes (q1217StepsCutTree M steps) A sa.2)
    {n : M.Atom} (member : n ∈ A) : ∃ sb ∈ steps.take i, n ∈ sb.2 := by
  induction steps generalizing i with
  | nil => simp at atIndex
  | cons first rest ih =>
    obtain ⟨head, tail⟩ := List.pairwise_cons.mp disjoint
    cases i with
    | zero =>
      have same : first = sa := by simpa using atIndex
      subst first
      have impossible (subset : sa.2 ⊆ (q1217StepsCutTree M rest).support) : False := by
        obtain ⟨a, inPiece⟩ := nonempty
        obtain ⟨sb, inRest, inOther⟩ := (support_iff rest a).mp (subset inPiece)
        exact Finset.disjoint_left.mp (head sb inRest) inPiece inOther
      cases order with
      | split _ subset => exact (impossible subset).elim
      | free order => cases order
      | fixed order => exact (impossible (M.cutPrecedes_subset _ order).2).elim
    | succ i =>
      have next : rest[i]? = some sa := by simpa using atIndex
      cases order with
      | split subset _ => exact ⟨first, by simp, subset member⟩
      | free order => cases order
      | fixed order =>
        obtain ⟨sb, before, atom⟩ := ih tail next order
        exact ⟨sb, by simpa only [List.take_succ_cons, List.mem_cons] using Or.inr before, atom⟩


private theorem actual_components_sound {M : RawIncidence}
    (T : M.proposition1217Tally) (whole : T.start = Finset.univ) :
    (q1217TallyComponents T).Sound := by
  have getStep (i : ℕ) (X : M.CutComponent)
      (atIndex : (q1217TallyComponents T)[i]? = some X) :
      ∃ sa, T.steps[i]? = some sa ∧ X = (CutComponent.remainderOf M sa.1).piece sa.2 := by
    change (T.steps.map fun sa => (CutComponent.remainderOf M sa.1).piece sa.2)[i]? = some X at atIndex
    rw [List.getElem?_map] at atIndex
    obtain ⟨sa, member, same⟩ := Option.map_eq_some_iff.mp atIndex
    exact ⟨sa, member, same.symm⟩
  constructor
  · intro i X atIndex e broken
    obtain ⟨sa, atStep, rfl⟩ := getStep i X atIndex
    have current := List.mem_of_getElem? atStep
    change ¬ M.SegmentIntact sa.1 e at broken
    obtain ⟨r, onSegment, removed⟩ := Finset.not_subset.mp broken
    obtain ⟨sb, member, inPiece⟩ := q1217_exists_step_of_mem T (a := r) (whole ▸ Finset.mem_univ r)
    have different : sa ≠ sb := by
      intro same
      subst sb
      exact removed (T.piece_subset sa current inPiece)
    have before : M.CutPrecedes (q1217StepsCutTree M T.steps) sb.2 sa.2 := by
      rcases q1217_tally_steps_compare_states T current member different with
        ⟨_order, _apart, subset⟩ | ⟨order, _apart, _subset⟩
      · exact (removed (subset (T.piece_subset sb member inPiece))).elim
      · exact order
    obtain ⟨sc, inTake, inEarlier⟩ := prior_atom_in_take T.steps
      (q1217_run_pairwise_disjoint T.toproposition1217Run) atStep
      (proposition1217_pieceIsElementary_nonempty (T.elementary sa current)) before inPiece
    obtain ⟨k, atTake⟩ := List.mem_iff_getElem?.mp inTake
    have earlier : k < i := (List.getElem?_eq_some_iff.mp atTake).1.trans_le (List.length_take_le i T.steps)
    have atOriginal : T.steps[k]? = some sc := by
      rwa [List.getElem?_take_of_lt earlier] at atTake
    refine ⟨k, earlier, (CutComponent.remainderOf M sc.1).piece sc.2, ?_, r, onSegment, inEarlier⟩
    simp only [q1217TallyComponents, List.getElem?_map, atOriginal, Option.map_some]
  · intro i j different X Y first second
    obtain ⟨sa, atFirst, rfl⟩ := getStep i X first
    obtain ⟨sb, atSecond, rfl⟩ := getStep j Y second
    have distinct : sa ≠ sb := by
      intro same
      apply different
      exact (List.Nodup.getElem?_inj (List.getElem?_eq_some_iff.mp atFirst).1 T.steps_nodup).mp
        (by rw [atFirst, atSecond, same])
    rcases q1217_tally_steps_compare T (List.mem_of_getElem? atFirst)
        (List.mem_of_getElem? atSecond) distinct with ⟨_order, apart⟩ | ⟨_order, apart⟩
    · exact apart.mono_right (T.piece_subset sb (List.mem_of_getElem? atSecond))
    · exact (apart.mono_right (T.piece_subset sa (List.mem_of_getElem? atFirst))).symm
  · intro X member
    obtain ⟨sa, inSteps, rfl⟩ := List.mem_map.mp member
    exact proposition1217_pieceIsElementary_nonempty (T.elementary sa inSteps)

/-- Lemma 12.6 on an actual tally. In its near subcase the produced cut is
literally legal on the recorded component and its resulting list remains
Sound; it creates the asserted good Three and normal Two components. -/
theorem q1217_actual_nonprimitive_component_refinement
    {M : RawIncidence} (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (regular : M.IsRegular) (top : M.AtomsHaveTwoTopPorts)
    (bottom : M.AtomsHaveTwoBottomPorts) (full : M.IsFull)
    {d : ℕ} (ctx : GoodnessContext d M)
    (monotone : TimeMonotone M ctx.restriction)
    (cycleEnds : M.CycleEndsAreCAtoms ctx.layers)
    (T : M.proposition1217Tally) (whole : T.start = Finset.univ)
    {i : ℕ} {sa : Finset M.Atom × Finset M.Atom}
    (atIndex : T.steps[i]? = some sa)
    (shape : M.PieceIsThirtyThreeA sa.1 sa.2)
    {n n' : M.Atom} (different : n ≠ n') (pair : sa.2 = {n, n'})
    (parent : M.Parent n n') (nonprimitive : ¬ M.PrimitivePair ctx.layers n n') :
    let mol := q1217TallyComponents T
    let X := (CutComponent.remainderOf M sa.1).piece sa.2
    (ctx.TimesFar n n' → ctx.IsGoodThirtyThreeA X) ∧
    (ctx.TimesNear n n' → ctx.IsGoodThirtyThreeA X ∨
      ∃ m ∈ ({n, n'} : Finset M.Atom),
        mol.LegalCut i {m} ∧ X.atoms \ {m} ≠ ∅ ∧ (mol.cutAt i {m}).Sound ∧
        ctx.IsGoodThree (mol.take i) (X.piece {m}) ∧ (X.remainder {m}).IsTwo) := by
  intro mol X
  have atComponent : mol[i]? = some X := by
    simp only [mol, X, q1217TallyComponents, List.getElem?_map, atIndex, Option.map_some]
  have sound : mol.Sound := actual_components_sound T whole
  have actualShape : X.IsThirtyThreeA :=
    (CutComponent.piece_remainderOf_isThirtyThreeA_iff M path acyclic regular sa.1 sa.2).mpr shape
  obtain ⟨far, near⟩ := M.lemma_12_6 path acyclic top bottom full ctx monotone cycleEnds
    sound atComponent actualShape pair parent nonprimitive
  refine ⟨far, fun close => ?_⟩
  rcases near close with good | ⟨m, member, good, normal⟩
  · exact Or.inl good
  · have inComponent : m ∈ X.atoms := by simpa only [X, CutComponent.piece_atoms, pair] using member
    have legal : mol.LegalCut i {m} := ⟨X, atComponent, Finset.singleton_subset_iff.mpr inComponent⟩
    have proper : X.atoms \ {m} ≠ ∅ := by
      intro empty
      have bound := Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp empty)
      have cardinal : X.atoms.card = 2 := by
        change sa.2.card = 2
        rw [pair, Finset.card_pair different]
      rw [cardinal, Finset.card_singleton] at bound
      omega
    exact Or.inr ⟨m, member, legal, proper, sound.cutAt legal, good, normal⟩

end Boltzmann.HardSphere
