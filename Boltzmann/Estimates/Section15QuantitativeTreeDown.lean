module

public import Boltzmann.Molecule.Cutting.Section15QuantitativeDownRun
public import Boltzmann.Molecule.ActualSplittingOperationTree
public import Boltzmann.Estimates.Section15QuantitativeTreeClassified

/-!
# Section 15 trees: DOWN on `M<ℓ` as a legacy cutting sequence

Source: arXiv:2408.07818v3, printed page 178, proof of Proposition 6.3
assuming Proposition 15.1, Case 2:

> "Alternatively, we can also perform the following cutting sequence: first
> cut `Mℓ` as free, then cut it using Proposition 15.1, then cut `M<ℓ` using
> DOWN. ... By Proposition 12.2, we know that the number of bad molecules
> produced in cutting `M<ℓ` using DOWN, is at most `s − κ`."

and Definition 8.10 / Remark 8.17 (printed pages 70 and 73): a sequence that
cuts pieces off the surviving remainder one after another orders them by the
time of cutting.

`exists_belowTop_downRun_elementaryReplay` (Section15QuantitativeDownRun)
records a complete DOWN execution on `M<ℓ` as a `proposition1217Run` from
`belowTopAtoms` to `∅`, with no `{44}` or `{33B}` piece.  This module realises
that run as the operation tree `ofCuts` acting at the last position of an
arbitrary prefix of earlier components (the components cut before DOWN, e.g.
those of `Mℓ`), proves every cut legal, identifies the output as the prefix
followed by the recorded pieces in cutting order, reads the pieces' shapes
as Definition 8.11 components (only `{2}`, `{3}`, `{4}`, `{33A}`), and their
Four count as the run's `fourCount`.  With the (PL) count of
Section15QuantitativeDownBad this gives `#{4} + #ee + κ ≤ s` for the SAME run.

Nonclaims: the cut of `Mℓ` as free and the Proposition 15.1 cutting that
precede DOWN are not constructed here, no word is assembled, no good molecule
is produced and nothing about (15.5) or Proposition 6.3 is asserted.
`NoTwoOvSegments` and fullness remain explicit hypotheses.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.Section15QuantitativeTree

open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence

noncomputable section
attribute [local instance] Classical.propDecidable

/-! ## The `{33A}` shape of a piece of a remainder -/

/-- Cutting `m` off a two-atom piece `{m, n}` of the remainder at `S` leaves a
component equivalent to the piece `{n}` of the remainder at `S \ {m}`. -/
theorem piece_remainderOf_remainder_equiv (M : RawIncidence) (S : Finset M.Atom)
    {m n : M.Atom} (hmn : m ≠ n) :
    (((CutComponent.remainderOf M S).piece {m, n}).remainder {m}).Equiv
      ((CutComponent.remainderOf M (S \ {m})).piece {n}) := by
  refine ⟨?_, ?_⟩
  · rw [CutComponent.remainder_atoms, CutComponent.piece_atoms, CutComponent.piece_atoms]
    ext a
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hm | hn, hne⟩
      · exact absurd hm hne
      · exact hn
    · rintro rfl
      exact ⟨Or.inr rfl, Ne.symm hmn⟩
  · intro p _
    change ((CutComponent.remainderOf M S).dead (M.portEdge p) ∨
        ∃ a ∈ ({m} : Finset M.Atom), a ∈ M.segmentAtoms (M.portEdge p)) ↔
      (CutComponent.remainderOf M (S \ {m})).dead (M.portEdge p)
    have hsame := congrArg (fun C : M.CutComponent => C.dead (M.portEdge p))
      (CutComponent.remainder_remainderOf M S {m})
    exact Iff.of_eq hsame

/-- **The `{33A}` shape of a piece is its piece shape.**  Definition 8.11(4)
on a component: cutting one atom as free leaves a `{2}` molecule. -/
theorem piece_remainderOf_isThirtyThreeA_iff (M : RawIncidence) (hpath : M.LinePathWellFormed)
    (hacyclic : M.ParentAcyclic) (hreg : M.IsRegular) (S A : Finset M.Atom) :
    ((CutComponent.remainderOf M S).piece A).IsThirtyThreeA ↔ M.PieceIsThirtyThreeA S A := by
  unfold CutComponent.IsThirtyThreeA PieceIsThirtyThreeA
  rw [CutComponent.piece_remainderOf_isThirtyThree_iff M hpath hacyclic hreg]
  refine and_congr_right fun _ => ?_
  constructor
  · rintro ⟨m, n, hmn, hA, htwo⟩
    rw [CutComponent.piece_atoms] at hA
    refine ⟨m, n, hmn, hA, ?_⟩
    subst hA
    have hnmem : n ∈ (((CutComponent.remainderOf M S).piece {m, n}).remainder {m}).atoms := by
      rw [CutComponent.remainder_atoms, CutComponent.piece_atoms]
      simp [Ne.symm hmn]
    have hequiv := piece_remainderOf_remainder_equiv M S hmn
    have htwo' := (hequiv.isTwoAt_iff hnmem).mp htwo
    rw [CutComponent.piece_remainderOf_isTwoAt_iff M hpath hacyclic hreg (S \ {m}) {n}
      (Finset.mem_singleton_self n)] at htwo'
    rwa [Finset.erase_eq]
  · rintro ⟨m, n, hmn, hA, htwo⟩
    refine ⟨m, n, hmn, by rw [CutComponent.piece_atoms]; exact hA, ?_⟩
    subst hA
    have hnmem : n ∈ (((CutComponent.remainderOf M S).piece {m, n}).remainder {m}).atoms := by
      rw [CutComponent.remainder_atoms, CutComponent.piece_atoms]
      simp [Ne.symm hmn]
    have hequiv := piece_remainderOf_remainder_equiv M S hmn
    apply (hequiv.isTwoAt_iff hnmem).mpr
    rw [CutComponent.piece_remainderOf_isTwoAt_iff M hpath hacyclic hreg (S \ {m}) {n}
      (Finset.mem_singleton_self n)]
    rwa [Finset.erase_eq] at htwo

/-- An elementary piece that is neither `{44}` nor `{33B}` is, as a component,
one of the four allowed shapes. -/
theorem allowedShape_of_piece (M : RawIncidence) (hpath : M.LinePathWellFormed)
    (hacyclic : M.ParentAcyclic) (hreg : M.IsRegular) {S A : Finset M.Atom}
    (elementary : M.PieceIsElementary S A) (noFortyFour : ¬ M.PieceIsFortyFour S A)
    (noB : ¬ M.PieceIsThirtyThreeB S A) :
    AllowedShape ((CutComponent.remainderOf M S).piece A) := by
  unfold AllowedShape
  rw [CutComponent.piece_remainderOf_isTwo_iff M hpath hacyclic hreg,
    CutComponent.piece_remainderOf_isThree_iff M hpath hacyclic hreg,
    CutComponent.piece_remainderOf_isFour_iff M hpath hacyclic hreg,
    piece_remainderOf_isThirtyThreeA_iff M hpath hacyclic hreg]
  rcases elementary with two | three | four | thirtyThree | fortyFour
  · exact Or.inl two
  · exact Or.inr (Or.inl three)
  · exact Or.inr (Or.inr (Or.inl four))
  · refine Or.inr (Or.inr (Or.inr ?_))
    by_contra notA
    exact noB ⟨thirtyThree, notA⟩
  · exact absurd fortyFour noFortyFour

/-! ## A recorded run as a legacy cutting sequence from a prefix -/

/-- The components cut off by recorded steps, each at its recorded state. -/
def stepPieces (M : RawIncidence) (steps : List (Finset M.Atom × Finset M.Atom)) :
    M.CutMolecule :=
  steps.map fun sa => (CutComponent.remainderOf M sa.1).piece sa.2

/-- **A recorded run is a legal cutting sequence at the last position.**
Starting from any prefix of earlier components followed by the remainder at
the run's start, the cutting sequence `ofCuts` of the recorded pieces, acting
at the position just after the prefix, is legal, and leaves the prefix, the
recorded pieces in cutting order, and the remainder at what the run leaves
behind.  The support restriction is untouched. -/
theorem run_ofCuts_steps (M : RawIncidence) (V : Type) :
    ∀ (steps : List (Finset M.Atom × Finset M.Atom)) (start : Finset M.Atom),
      (∀ sa ∈ steps, sa.2 ⊆ sa.1) → (∀ sa ∈ steps, sa.2.Nonempty) →
      steps.IsChain (fun s t => t.1 = s.1 \ s.2) → (∀ sa ∈ steps.head?, sa.1 = start) →
      ∀ (prefix_ : M.CutMolecule) (restriction : Set V),
        (OperationTree.branchOfCuts M V (steps.map Prod.snd) prefix_.length).Legal
            ⟨prefix_ ++ CutMolecule.optional (CutComponent.remainderOf M start), restriction⟩ ∧
          (OperationTree.branchOfCuts M V (steps.map Prod.snd) prefix_.length).run
              ⟨prefix_ ++ CutMolecule.optional (CutComponent.remainderOf M start), restriction⟩ =
            ⟨prefix_ ++ stepPieces M steps ++ CutMolecule.optional
              (CutComponent.remainderOf M (M.proposition1217Remaining start steps)), restriction⟩
  | [], start, _, _, _, _, prefix_, restriction => by
      refine ⟨trivial, ?_⟩
      rw [List.map_nil]
      simp [OperationTree.branchOfCuts, OperationTree.Branch.run, stepPieces,
        proposition1217Remaining]
  | sa :: rest, start, hsub, hne, hchain, hhead, prefix_, restriction => by
      have hstart : sa.1 = start := hhead sa (by simp)
      have hsubsa : sa.2 ⊆ sa.1 := hsub sa (by simp)
      have hnesa : sa.2.Nonempty := hne sa (by simp)
      have hstartne : start ≠ ∅ := by
        obtain ⟨a, ha⟩ := hnesa
        intro hempty
        have : a ∈ start := hstart ▸ hsubsa ha
        rw [hempty] at this
        exact Finset.notMem_empty a this
      set R := CutComponent.remainderOf M start with hR
      have hopt : CutMolecule.optional R = [R] := CutMolecule.optional_of_ne R hstartne
      have hget : (prefix_ ++ [R])[prefix_.length]? = some R := by
        rw [List.getElem?_append_right le_rfl, Nat.sub_self]
        rfl
      have hpiece : CutMolecule.optional (R.piece sa.2) = [R.piece sa.2] :=
        CutMolecule.optional_of_ne _ (by
          rw [CutComponent.piece_atoms]
          exact Finset.nonempty_iff_ne_empty.mp hnesa)
      have hrem : R.remainder sa.2 = CutComponent.remainderOf M (start \ sa.2) := by
        rw [hR, CutComponent.remainder_remainderOf]
      have hcut : (prefix_ ++ [R]).cutAt prefix_.length sa.2 =
          (prefix_ ++ [R.piece sa.2]) ++
            CutMolecule.optional (CutComponent.remainderOf M (start \ sa.2)) := by
        rw [CutMolecule.cutAt_eq_append _ hget, List.take_left,
          List.drop_eq_nil_of_le (by simp), hpiece, hrem]
        simp
      have hlegalCut : (prefix_ ++ [R]).LegalCut prefix_.length sa.2 :=
        ⟨R, hget, by rw [hR]; exact hstart ▸ hsubsa⟩
      have hheadRest : ∀ sb ∈ rest.head?, sb.1 = start \ sa.2 := by
        intro sb hsb
        cases rest with
        | nil => simp at hsb
        | cons sc rest' =>
            have hsc : sc = sb := Option.mem_some_iff.mp (by simpa using hsb)
            have hlink := (List.isChain_cons_cons.mp hchain).1
            rw [← hsc, hlink, hstart]
      have hchainRest : rest.IsChain (fun s t => t.1 = s.1 \ s.2) := hchain.tail
      have hlen : (prefix_ ++ [R.piece sa.2]).length = prefix_.length + 1 := by simp
      obtain ⟨hlegalTail, hrunTail⟩ := run_ofCuts_steps M V rest (start \ sa.2)
        (fun sb hsb => hsub sb (List.mem_cons_of_mem _ hsb))
        (fun sb hsb => hne sb (List.mem_cons_of_mem _ hsb)) hchainRest hheadRest
        (prefix_ ++ [R.piece sa.2]) restriction
      rw [hlen] at hlegalTail hrunTail
      rw [hopt]
      refine ⟨⟨hlegalCut, ?_⟩, ?_⟩
      · change (OperationTree.branchOfCuts M V (rest.map Prod.snd) (prefix_.length + 1)).Legal
          ⟨(prefix_ ++ [R]).cutAt prefix_.length sa.2, restriction⟩
        rw [hcut]
        exact hlegalTail
      · change (OperationTree.branchOfCuts M V (rest.map Prod.snd) (prefix_.length + 1)).run
          ⟨(prefix_ ++ [R]).cutAt prefix_.length sa.2, restriction⟩ = _
        rw [hcut, hrunTail]
        have hremaining : M.proposition1217Remaining start (sa :: rest) =
            M.proposition1217Remaining (start \ sa.2) rest := rfl
        rw [hremaining]
        simp [stepPieces, hR, hstart]

/-- The same for a recorded `proposition1217Run`. -/
theorem proposition1217Run.run_ofCuts {M : RawIncidence} (V : Type) (R : M.proposition1217Run)
    (prefix_ : M.CutMolecule) (restriction : Set V) :
    (OperationTree.branchOfCuts M V (R.steps.map Prod.snd) prefix_.length).Legal
        ⟨prefix_ ++ CutMolecule.optional (CutComponent.remainderOf M R.start), restriction⟩ ∧
      (OperationTree.branchOfCuts M V (R.steps.map Prod.snd) prefix_.length).run
          ⟨prefix_ ++ CutMolecule.optional (CutComponent.remainderOf M R.start), restriction⟩ =
        ⟨prefix_ ++ stepPieces M R.steps ++
          CutMolecule.optional (CutComponent.remainderOf M R.remaining), restriction⟩ :=
  run_ofCuts_steps M V R.steps R.start R.piece_subset
    (fun sa hsa => proposition1217_pieceIsElementary_nonempty (R.elementary sa hsa)) R.chain
    R.head prefix_ restriction

/-- The Four count of the recorded pieces is the run's `fourCount`. -/
theorem fourCount_stepPieces (M : RawIncidence) (hpath : M.LinePathWellFormed)
    (hacyclic : M.ParentAcyclic) (hreg : M.IsRegular) (R : M.proposition1217Run) :
    GoodnessContext.fourCount (stepPieces M R.steps) = R.fourCount := by
  unfold GoodnessContext.fourCount stepPieces proposition1217Run.fourCount
  rw [List.filter_map, List.length_map, ← List.countP_eq_length_filter]
  apply List.countP_congr
  intro sa _
  simp only [Function.comp_apply, decide_eq_true_eq]
  exact CutComponent.piece_remainderOf_isFour_iff M hpath hacyclic hreg sa.1 sa.2

/-- A cutting sequence has certified splittings (it has none). -/
theorem ofCuts_splitCertified (M : RawIncidence) (V : Type) [MeasurableSpace V] :
    ∀ (cuts : List (Finset M.Atom)) (k : ℕ),
      OperationTree.P818.SplitCertified (OperationTree.ofCuts M V cuts k)
  | [], _ => trivial
  | _ :: rest, k => ofCuts_splitCertified M V rest (k + 1)

/-- A cutting sequence has one sub-case. -/
theorem card_branch_ofCuts (M : RawIncidence) (V : Type) (cuts : List (Finset M.Atom)) (k : ℕ) :
    Fintype.card (OperationTree.Branch (OperationTree.ofCuts M V cuts k)) = 1 := by
  rw [OperationTree.P818.card_branch,
    OperationTree.subCases_eq_one_of_isCuttingSequence _
      (OperationTree.ofCuts_isCuttingSequence M V cuts k)]

/-! ## DOWN on `M<ℓ` -/

namespace DownBranch

/-- **DOWN on `M<ℓ` as a legacy cutting sequence.**  For a full well-formed
molecule with no two atoms joined by two ov-segments there is a recorded
complete DOWN run on `M<ℓ` whose number of Four pieces is at most the number
of components of `M<ℓ` with no bond to `Mℓ`, such that from ANY prefix of
earlier components followed by the remainder at `M<ℓ` its `ofCuts` sequence
is legal and leaves exactly the prefix followed by the recorded pieces; these
pieces are `{2}`, `{3}`, `{4}` or `{33A}` components and their Four count is
the run's. -/
theorem belowTop_legacyRun (data : MoleculeData) (h : data.WellFormed) (hfull : data.IsFull)
    (noTwo : data.incidence.NoTwoOvSegments) (V : Type) :
    ∃ R : data.incidence.proposition1217Run,
      R.start = data.belowTopAtoms ∧ R.remaining = ∅ ∧
      R.fourCount ≤ data.noBondToTopComponentNumber ∧
      (∀ (prefix_ : data.incidence.CutMolecule) (restriction : Set V),
        (OperationTree.branchOfCuts data.incidence V (R.steps.map Prod.snd)
            prefix_.length).Legal
          ⟨prefix_ ++ CutMolecule.optional
            (CutComponent.remainderOf data.incidence data.belowTopAtoms), restriction⟩ ∧
        (OperationTree.branchOfCuts data.incidence V (R.steps.map Prod.snd)
            prefix_.length).run
          ⟨prefix_ ++ CutMolecule.optional
            (CutComponent.remainderOf data.incidence data.belowTopAtoms), restriction⟩ =
          ⟨prefix_ ++ stepPieces data.incidence R.steps, restriction⟩) ∧
      (∀ X ∈ stepPieces data.incidence R.steps, AllowedShape X) ∧
      GoodnessContext.fourCount (stepPieces data.incidence R.steps) = R.fourCount := by
  obtain ⟨_, _, f, _, R, _, _, hf, start, remaining, count, excluded⟩ :=
    data.exists_belowTop_downRun_elementaryReplay h hfull noTwo
  have hreg := data.incidence.isRegular_of_isFull hfull
  refine ⟨R, start, remaining, count ▸ hf, ?_, ?_,
    fourCount_stepPieces data.incidence h.linePathWellFormed h.parentAcyclic hreg R⟩
  · intro prefix_ restriction
    obtain ⟨legal, run⟩ := proposition1217Run.run_ofCuts V R prefix_ restriction
    rw [start] at legal run
    refine ⟨legal, ?_⟩
    rw [run, remaining, CutMolecule.optional_of_eq _ rfl, List.append_nil]
  · intro X member
    obtain ⟨sa, hsa, rfl⟩ := List.mem_map.mp member
    exact allowedShape_of_piece data.incidence h.linePathWellFormed h.parentAcyclic hreg
      (R.elementary sa hsa) (excluded sa hsa).1 (excluded sa hsa).2

/-- **`#{4} + #ee + κ ≤ s` for the SAME legacy DOWN sequence**, from clause
(1b) below the top, the all-line lifespan boundary and the truncation top
clause, exactly the hypotheses of the (PL) count. -/
theorem belowTop_legacyRun_count (data : MoleculeData) (h : data.WellFormed)
    (hfull : data.IsFull) (noTwo : data.incidence.NoTwoOvSegments) (V : Type)
    (parameters : MoleculeData.Definition320Parameters)
    (hB : ∀ layer : AtomLayer data.layers.bounds, layer.1 < data.layers.bounds.ellHi →
      data.Definition320ClauseBAt h layer)
    (hspan : data.layers.AllParticleLinesHaveNonemptyLifespan)
    (htopClause : MoleculeData.Definition320TruncationTopClause parameters data h) :
    ∃ R : data.incidence.proposition1217Run,
      R.start = data.belowTopAtoms ∧ R.remaining = ∅ ∧
      R.fourCount + GoodnessContext.emptyEndCount data.incidence +
          data.rootLinesMeetingTop.card ≤ data.layers.rootLineNumber ∧
      (∀ (prefix_ : data.incidence.CutMolecule) (restriction : Set V),
        (OperationTree.branchOfCuts data.incidence V (R.steps.map Prod.snd)
            prefix_.length).Legal
          ⟨prefix_ ++ CutMolecule.optional
            (CutComponent.remainderOf data.incidence data.belowTopAtoms), restriction⟩ ∧
        (OperationTree.branchOfCuts data.incidence V (R.steps.map Prod.snd)
            prefix_.length).run
          ⟨prefix_ ++ CutMolecule.optional
            (CutComponent.remainderOf data.incidence data.belowTopAtoms), restriction⟩ =
          ⟨prefix_ ++ stepPieces data.incidence R.steps, restriction⟩) ∧
      (∀ X ∈ stepPieces data.incidence R.steps, AllowedShape X) ∧
      GoodnessContext.fourCount (stepPieces data.incidence R.steps) = R.fourCount := by
  obtain ⟨R, start, remaining, hf, run, shapes, four⟩ := belowTop_legacyRun data h hfull noTwo V
  have hcount := data.noBondToTopComponentNumber_add_emptyEndCount_add_kappa_le_of_truncationTopClause
    parameters h hB hspan htopClause
  exact ⟨R, start, remaining, by omega, run, shapes, four⟩

/-- On the old exact truncation carrier every hypothesis of the count is read
from the representative predicate. -/
theorem belowTop_legacyRun_count_of_exact {parameters : MoleculeData.Definition320Parameters}
    {M : LabeledMolecule} (hF : MoleculeData.ExactIsFTruncationErrorRepresentative parameters M)
    (hfull : M.data.IsFull) (noTwo : M.data.incidence.NoTwoOvSegments) (V : Type) :
    ∃ R : M.data.incidence.proposition1217Run,
      R.start = M.data.belowTopAtoms ∧ R.remaining = ∅ ∧
      R.fourCount + GoodnessContext.emptyEndCount M.data.incidence +
          M.data.rootLinesMeetingTop.card ≤ M.data.layers.rootLineNumber ∧
      (∀ (prefix_ : M.data.incidence.CutMolecule) (restriction : Set V),
        (OperationTree.branchOfCuts M.data.incidence V (R.steps.map Prod.snd)
            prefix_.length).Legal
          ⟨prefix_ ++ CutMolecule.optional
            (CutComponent.remainderOf M.data.incidence M.data.belowTopAtoms), restriction⟩ ∧
        (OperationTree.branchOfCuts M.data.incidence V (R.steps.map Prod.snd)
            prefix_.length).run
          ⟨prefix_ ++ CutMolecule.optional
            (CutComponent.remainderOf M.data.incidence M.data.belowTopAtoms), restriction⟩ =
          ⟨prefix_ ++ stepPieces M.data.incidence R.steps, restriction⟩) ∧
      (∀ X ∈ stepPieces M.data.incidence R.steps, AllowedShape X) ∧
      GoodnessContext.fourCount (stepPieces M.data.incidence R.steps) = R.fourCount := by
  obtain ⟨R, start, remaining, hf, run, shapes, four⟩ :=
    belowTop_legacyRun M.data M.wellFormed hfull noTwo V
  have hcount := MoleculeData.ExactIsFTruncationErrorRepresentative.noBondToTopComponentNumber_add_emptyEndCount_add_kappa_le hF
  exact ⟨R, start, remaining, by omega, run, shapes, four⟩

end DownBranch

end
end Boltzmann.Estimates.Section15QuantitativeTree
