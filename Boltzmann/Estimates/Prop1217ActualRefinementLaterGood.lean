module

public import Boltzmann.Estimates.Prop1217RefinementLivePortTransport
public import Boltzmann.Molecule.Definition73RegularOvSegmentPhases

/-!
# Actual nonprimitive refinement preserves later good pieces

Consume the actual Lemma 12.6 operation tree on the recorded tally.
The original regular contact support produces equality of the original
OV-segment variables. The local transport then applies at the literal
later list indices. No complete goodness or exception budget is assumed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere
open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence

private theorem good_restrict {M : RawIncidence} {d : ℕ} {ctx : GoodnessContext d M}
    {R : Set (Definition94Variables d M)} (subset : R ⊆ ctx.restriction)
    {earlier : M.CutMolecule} {Y : M.CutComponent} (good : ctx.IsGood earlier Y) :
    ({ ctx with restriction := R } : GoodnessContext d M).IsGood earlier Y := by
  rcases good with h | h | h | h | h
  · apply Or.inl
    obtain ⟨shape, n, atoms, e1, fixed, owner, cases⟩ := h
    refine ⟨shape, n, atoms, e1, fixed, owner, ?_⟩
    rcases cases with ⟨n', p, prior, time | rest⟩ | ⟨ei, ej, ends, velocity | position | linked⟩
    · exact Or.inl ⟨n', p, prior, Or.inl (fun z hz => time z (subset hz))⟩
    · obtain ⟨e, free, atN, serial, position | linked⟩ := rest
      · exact Or.inl ⟨n', p, prior, Or.inr ⟨e, free, atN, serial,
          Or.inl (fun z hz => position z (subset hz))⟩⟩
      · exact Or.inl ⟨n', p, prior, Or.inr ⟨e, free, atN, serial, Or.inr linked⟩⟩
    · exact Or.inr ⟨ei, ej, ends, Or.inl (fun z hz => velocity z (subset hz))⟩
    · exact Or.inr ⟨ei, ej, ends, Or.inr (Or.inl (fun z hz => position z (subset hz)))⟩
    · exact Or.inr ⟨ei, ej, ends, Or.inr (Or.inr linked)⟩
  · apply Or.inr ∘ Or.inl
    obtain ⟨shape, n, n', diff, atoms, e, e', fixed, owner, fixed', owner', cases⟩ := h
    refine ⟨shape, n, n', diff, atoms, e, e', fixed, owner, fixed', owner', ?_⟩
    rcases cases with position | velocity | time | layers
    · exact Or.inl (fun z hz => position z (subset hz))
    · exact Or.inr (Or.inl (fun z hz => velocity z (subset hz)))
    · exact Or.inr (Or.inr (Or.inl (fun z hz => time z (subset hz))))
    · exact Or.inr (Or.inr (Or.inr layers))
  · apply Or.inr ∘ Or.inr ∘ Or.inl
    obtain ⟨shape, n, n', diff, atoms, kind, kind', ⟨a, member, ei, ej, ends, velocity⟩, time⟩ := h
    exact ⟨shape, n, n', diff, atoms, kind, kind',
      ⟨a, member, ei, ej, ends, fun z hz => velocity z (subset hz)⟩,
      fun z hz => time z (subset hz)⟩
  · apply Or.inr ∘ Or.inr ∘ Or.inr ∘ Or.inl
    obtain ⟨shape, n, n', diff, atoms, e, e', free, owner, free', owner', becomes, position, velocity⟩ := h
    exact ⟨shape, n, n', diff, atoms, e, e', free, owner, free', owner', becomes,
      (fun z hz => position z (subset hz)), fun z hz => velocity z (subset hz)⟩
  · apply Or.inr ∘ Or.inr ∘ Or.inr ∘ Or.inr
    obtain ⟨shape, n, atoms, cases⟩ := h
    refine ⟨shape, n, atoms, ?_⟩
    rcases cases with ⟨n', p, prior, e, free, owner, position | linked⟩ |
      ⟨ei, ej, ends, velocity | position | linked⟩
    · exact Or.inl ⟨n', p, prior, e, free, owner, Or.inl (fun z hz => position z (subset hz))⟩
    · exact Or.inl ⟨n', p, prior, e, free, owner, Or.inr linked⟩
    · exact Or.inr ⟨ei, ej, ends, Or.inl (fun z hz => velocity z (subset hz))⟩
    · exact Or.inr ⟨ei, ej, ends, Or.inr (Or.inl (fun z hz => position z (subset hz)))⟩
    · exact Or.inr ⟨ei, ej, ends, Or.inr (Or.inr linked)⟩

private theorem proper_cut_later {M : RawIncidence} (mol : M.CutMolecule)
    {i j : ℕ} {X : M.CutComponent} (atX : mol[i]? = some X)
    {m : M.Atom} (proper : X.atoms \ {m} ≠ ∅) (later : i < j) :
    mol.take j = mol.take i ++ X :: (mol.drop (i + 1)).take (j - (i + 1)) ∧
    (mol.cutAt i {m}).take (j + 1) =
      mol.take i ++ X.piece {m} :: X.remainder {m} ::
        (mol.drop (i + 1)).take (j - (i + 1)) ∧
    (mol.cutAt i {m})[j + 1]? = mol[j]? := by
  have length := mol.length_take_of_getElem atX
  have drop : mol.drop i = X :: mol.drop (i + 1) := by
    rw [List.drop_eq_getElem?_toList_append, atX]
    rfl
  have old : mol.take j = mol.take i ++ X :: (mol.drop (i + 1)).take (j - (i + 1)) := by
    conv_lhs => rw [show j = i + (j - i) by omega, List.take_add]
    rw [drop, show j - i = (j - (i + 1)) + 1 by omega, List.take_succ_cons]
  have cut := mol.cutAt_eq_append_of_proper atX (Finset.singleton_ne_empty m) proper
  refine ⟨old, ?_, ?_⟩
  · rw [cut, List.append_assoc, List.take_append]
    simp only [length]
    rw [List.take_of_length_le (by omega : (mol.take i).length ≤ j + 1)]
    rw [show j + 1 - i = (j - (i + 1)) + 2 by omega]
    rfl
  · rw [cut, List.append_assoc, List.getElem?_append_right (by omega), length]
    change ((X.piece {m} :: X.remainder {m} :: mol.drop (i + 1))[j + 1 - i]?) = _
    rw [show j + 1 - i = (j - (i + 1)) + 2 by omega]
    simp only [List.getElem?_cons_succ, List.getElem?_drop]
    congr 1
    omega

/-- On the actual recorded tally, produce the legal two-subcase tree and
preserve every later corrected-good component. The same original `gain`
and all original physical variables are retained. Regular contact, rather
than a new phase-identity assumption, supplies the OV-segment transport. -/
theorem q1217_actual_nonprimitive_refinement_preserves_later_good
    {data : MoleculeData} (path : data.incidence.LinePathWellFormed)
    (acyclic : data.incidence.ParentAcyclic) (regular : data.incidence.IsRegular)
    (top : data.incidence.AtomsHaveTwoTopPorts) (bottom : data.incidence.AtomsHaveTwoBottomPorts)
    (full : data.incidence.IsFull) {d : ℕ}
    (ctx : GoodnessContext d data.incidence) (gain : InitialGainSet data)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (contact : ∀ z ∈ ctx.restriction, ∀ atom,
      z ∈ (presentations atom).definition73RegularContactStateSet ctx.epsilon)
    (monotone : TimeMonotone data.incidence ctx.restriction)
    (cycleEnds : data.incidence.CycleEndsAreCAtoms ctx.layers)
    (T : data.incidence.proposition1217Tally) (whole : T.start = Finset.univ)
    {i : ℕ} {sa : Finset data.incidence.Atom × Finset data.incidence.Atom}
    (atIndex : T.steps[i]? = some sa) (shape : data.incidence.PieceIsThirtyThreeA sa.1 sa.2)
    {n n' : data.incidence.Atom} (different : n ≠ n') (pair : sa.2 = {n, n'})
    (parent : data.incidence.Parent n n') (nonprimitive : ¬ data.incidence.PrimitivePair ctx.layers n n') :
    let mol := q1217TallyComponents T
    ∃ tree : OperationTree data.incidence (Definition94Variables d data.incidence),
      tree.subCases = 2 ∧
      ∀ branch : OperationTree.Branch tree,
        branch.Legal ⟨mol, ctx.restriction⟩ ∧
        (branch.run ⟨mol, ctx.restriction⟩).restriction ⊆ ctx.restriction ∧
        (∃ Y, (branch.run ⟨mol, ctx.restriction⟩).molecule[i]? = some Y ∧
          ({ ctx with restriction := (branch.run ⟨mol, ctx.restriction⟩).restriction } :
            GoodnessContext d data.incidence).IsGood
              ((branch.run ⟨mol, ctx.restriction⟩).molecule.take i) Y) ∧
        ∀ j, i < j → ∀ Y, mol[j]? = some Y →
          InitialGainGoodness.Component.IsGood gain ctx (mol.take j) Y →
          ∃ k, (branch.run ⟨mol, ctx.restriction⟩).molecule[k]? = some Y ∧
            InitialGainGoodness.Component.IsGood gain
              ({ ctx with restriction := (branch.run ⟨mol, ctx.restriction⟩).restriction } :
                GoodnessContext d data.incidence)
              ((branch.run ⟨mol, ctx.restriction⟩).molecule.take k) Y := by
  intro mol
  obtain ⟨tree, count, produced⟩ := q1217_actual_nonprimitive_time_refinement path acyclic regular
    top bottom full ctx monotone cycleEnds T whole atIndex shape different pair parent nonprimitive
  refine ⟨tree, count, ?_⟩
  intro branch
  obtain ⟨legal, restricted, goodAtCut, unchanged | cut⟩ := produced branch
  · refine ⟨legal, restricted, goodAtCut, ?_⟩
    intro j _ Y atY good
    refine ⟨j, ?_, ?_⟩
    · rw [unchanged]
      exact atY
    · rw [unchanged]
      rcases good with old | marked
      · exact Or.inl (good_restrict restricted old)
      · exact Or.inr marked
  · obtain ⟨m, _selected, molecule, _legalCut, proper, _sound, _atRemainder, normalTwo⟩ := cut
    refine ⟨legal, restricted, goodAtCut, ?_⟩
    intro j later Y atY good
    have atX : mol[i]? = some ((CutComponent.remainderOf data.incidence sa.1).piece sa.2) := by
      simp only [mol, q1217TallyComponents, List.getElem?_map, atIndex, Option.map_some]
    obtain ⟨oldPrefix, newPrefix, laterEntry⟩ := proper_cut_later mol atX proper later
    refine ⟨j + 1, ?_, ?_⟩
    · rw [molecule, laterEntry]
      exact atY
    · rw [molecule, newPrefix]
      rw [oldPrefix] at good
      refine q1217_refinement_later_initial_gain_good_transport full _ gain
        (fun z hz e f same => path.definition73EdgePhase_eq_of_regular_sameMaximalOvSegment
          presentations ctx.epsilon z (contact z (restricted hz)) same) _ _ _ _ _ normalTwo ?_
      rcases good with old | marked
      · exact Or.inl (good_restrict restricted old)
      · exact Or.inr marked

end Boltzmann.HardSphere
