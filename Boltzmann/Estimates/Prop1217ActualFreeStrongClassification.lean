module

public import Boltzmann.Estimates.Prop1217ActualBadStrongClassification
public import Boltzmann.Estimates.Prop1217ActualFreeAfterFixing
public import Boltzmann.Molecule.Cutting.Prop1218ActualOutputSplittingData
public import Boltzmann.Molecule.Cutting.Prop1218ActualOutputNoTwo
public import Boltzmann.Molecule.ActualGeneralFreeFullness

/-!
# Actual free-output bad pairs retain original strong degeneracy

The actual singleton branch, the literal pair/port decoders and the
physical convex-cut reader are kept together. The resulting predicate is
Definition12.4 on the original source, not on an invented native geometry.
This supplies the strong half of the source exceptional-pair classification;
primitivity and the original large/small exception alternative are separate.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere
open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open MoleculeData.GeneralCutComponents GeneralCutOutputRegular

private theorem strong_to_source
    (data : MoleculeData) (wf : data.WellFormed) (regular : data.incidence.IsRegular)
    (A : Finset data.incidence.Atom)
    (convex : ∀ a ∈ A, ∀ b ∈ A, ∀ c,
      Relation.TransGen data.incidence.Parent a c →
      Relation.TransGen data.incidence.Parent c b → c ∈ A)
    {d : ℕ} (D : data.incidence.SplittingData d) :
    let F := generalCutOutputData data wf A true
    let atoms := generalCutOutputAtomEquiv data wf A true
    let decode := fun a : F.incidence.Atom => (atoms a).val
    let nativeD := p1218_actual_output_splittingData data wf A true D
    ∀ n n', F.incidence.definition124IsStronglyDegenerate F.layers nativeD n n' →
      data.incidence.definition124IsStronglyDegenerate data.layers D (decode n) (decode n') := by
  intro F atoms decode nativeD n n' strong
  let ports := generalCutOutputPortEquiv data wf A true
  let M := data.incidence
  obtain ⟨_, owners, _, sides, _⟩ := p1218_actual_output_literal_decoders data wf A true
  have parent {a b : F.incidence.Atom} (h : F.incidence.OvParent a b) :
      M.OvParent (decode a) (decode b) := by
    obtain ⟨upper, lower, upperAt, lowerAt, chain⟩ := h
    obtain ⟨p, owner, side, edge⟩ := F.incidence.exists_port_of_edgeAtAtomOnSide upperAt
    have sees : F.incidence.SeesAtom p b := by
      refine Or.inl ⟨side, lower, lowerAt, ?_⟩
      rw [edge]
      exact chain
    have originalSees := (p1218_actual_free_output_seesAtom_iff data wf A p b).mp sees
    have originalOwner : M.portAtom (ports p).val = decode a :=
      (owners p).trans (congrArg decode owner)
    have originalSide : M.portSide (ports p).val = .bottom := (sides p).symm.trans side
    exact originalOwner ▸ M.ovParent_of_seesAtom_bottom originalSide originalSees
  have adjacent : M.OvAdjacent (decode n) (decode n') := by
    rcases strong.1.1 with forward | backward
    · exact Or.inl (parent forward)
    · exact Or.inr (parent backward)
  obtain ⟨e, e', first, second, after, nearX, nearV⟩ := strong.2
  have ownerE : M.portAtom (ports e).val = decode n :=
    (owners e).trans (congrArg decode first.1)
  have ownerE' : M.portAtom (ports e').val = decode n' :=
    (owners e').trans (congrArg decode second.1)
  have form (p : F.incidence.Port) (member : F.incidence.portAtom p ∈ ({n, n'} : Finset _)) :
      F.incidence.piecePortForm Finset.univ {n, n'} p =
        M.piecePortForm Finset.univ {decode n, decode n'} (ports p).val := by
    have read := p1218_actual_free_piece_portForm data wf regular A ∅
      (Finset.empty_subset A) {n, n'} p member
    change F.incidence.piecePortForm (Finset.univ.filter (fun a => decode a ∉ (∅ : Finset M.Atom)))
      {n, n'} p = M.piecePortForm (Finset.univ \ ∅)
        (({n, n'} : Finset F.incidence.Atom).image decode) (ports p).val at read
    simpa only [Finset.notMem_empty, not_false_eq_true, Finset.filter_true,
      Finset.sdiff_empty, Finset.image_insert, Finset.image_singleton] using read
  have phase (p : F.incidence.Port) :
      (nativeD.x (F.incidence.portEdge p), nativeD.v (F.incidence.portEdge p)) =
        (D.x (M.portEdge (ports p).val), D.v (M.portEdge (ports p).val)) :=
    (p1218_actual_output_splittingData_phase data wf A true D (F.incidence.portEdge p)).trans
      (p1218_actual_free_convex_phase_reader_port data wf A convex d (fun a => (D.x a, D.v a)) p)
  have positions (p : F.incidence.Port) : nativeD.x (F.incidence.portEdge p) =
      D.x (M.portEdge (ports p).val) := congrArg Prod.fst (phase p)
  have velocities (p : F.incidence.Port) : nativeD.v (F.incidence.portEdge p) =
      D.v (M.portEdge (ports p).val) := congrArg Prod.snd (phase p)
  refine ⟨⟨adjacent, strong.1.2⟩, (ports e).val, (ports e').val,
    ⟨ownerE, ?_⟩, ⟨ownerE', ?_⟩, ?_, ?_, ?_⟩
  · exact (form e (first.1 ▸ Finset.mem_insert_self _ _)).symm.trans first.2
  · exact (form e' (second.1 ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))).symm.trans second.2
  · rcases after with forward | backward
    · exact Or.inl (q1217_actual_free_after_fixing data wf regular A n n' e' second.1 forward)
    · exact Or.inr (q1217_actual_free_after_fixing data wf regular A n' n e first.1 backward)
  · change dist (nativeD.x _) (nativeD.x _) ≤ D.epsOneMinusUpsilon at nearX
    rw [positions e, positions e'] at nearX
    exact nearX
  · change dist (nativeD.v _) (nativeD.v _) ≤ D.epsOneMinusUpsilon at nearV
    rw [velocities e, velocities e'] at nearV
    exact nearV

/-- A bad33A in the actual singleton cutting of the free band produces an
original strongly degenerate pair, with the same atom image and original
physical D. No strong-degeneracy, all-good or exception-budget premise is
introduced. This statement does not assert primitivity. -/
theorem q1217_actual_free_bad33A_original_strongly_degenerate
    (data : MoleculeData) (wf : data.WellFormed) (regular : data.incidence.IsRegular)
    (full : data.IsFull) (noTwo : data.incidence.NoTwoOvSegments)
    (A : Finset data.incidence.Atom)
    (convex : ∀ a ∈ A, ∀ b ∈ A, ∀ c,
      Relation.TransGen data.incidence.Parent a c →
      Relation.TransGen data.incidence.Parent c b → c ∈ A)
    {d : ℕ} (D : data.incidence.SplittingData d) :
    let F := generalCutOutputData data wf A true
    let atoms := generalCutOutputAtomEquiv data wf A true
    let decode := fun a : F.incidence.Atom => (atoms a).val
    let nativeD := p1218_actual_output_splittingData data wf A true D
    ∀ (gain : InitialGainSet F) (T : F.incidence.proposition1217Tally)
      (history : OperationTree F.incidence (Definition94Variables d F.incidence))
      (branch : history.Branch) (i : ℕ) (X : F.incidence.CutComponent),
      X.IsThirtyThreeA →
      let point : Definition94Variables d F.incidence :=
        ((fun e => (nativeD.x e, nativeD.v e)), nativeD.t)
      let output := branch.run ⟨q1217TallyComponents T, {point}⟩
      let ctx : GoodnessContext d F.incidence :=
        ⟨nativeD.eps, output.restriction, F.links, F.layers⟩
      ¬ InitialGainGoodness.Component.IsGood gain ctx (output.molecule.take i) X →
      ∃ n n', n ≠ n' ∧ X.atoms = {n, n'} ∧
        data.incidence.definition124IsStronglyDegenerate data.layers D (decode n) (decode n') := by
  intro F atoms decode nativeD gain T history branch i X shape point output ctx bad
  let wfF := generalCutOutputData_wellFormed data wf A true
  have regF := generalCutOutputData_isRegular data wf A regular true
  have fullF := ActualGeneralFreeFullness.generalCutOutput_free_isFull data wf A full
  have noTwoF := p1218_actual_output_noTwoOvSegments data wf noTwo A true
  obtain ⟨n, n', different, pair, strong⟩ :=
    q1217_actual_bad33A_strongly_degenerate wfF regF fullF noTwoF nativeD gain T history branch i X shape bad
  exact ⟨n, n', different, pair, strong_to_source data wf regular A convex D n n' strong⟩

end Boltzmann.HardSphere
