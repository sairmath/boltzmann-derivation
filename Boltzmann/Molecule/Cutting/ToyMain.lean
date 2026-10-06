module

public import Boltzmann.Molecule.Cutting.ToyGreedy

/-!
# Definitions 11.4 and 11.13: the main toy cutting state machines

Locked source: arXiv:2408.07818v3, printed pages 102 and 110--113.
The initial `X` is an argument, fixed for the whole execution. The ambient
surviving carrier is retained in the existing `UpState`; the focus is confined
to the upper layer. Lower normalization runs after each upper cut, before
another focused atom can be processed. The degree-four cross pair records
the lower atom's internal removal first, as the paper prescribes.

These are legal-operation definitions. They contain no assumed elementarity,
properness-preservation theorem, or global count bound.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

attribute [local instance] Classical.propDecidable

/-- The naive selection of Definition 11.4 and the focused selection of
Definition 11.13. Their differing priority rules are explicit. -/
inductive ToyMainKind
  | modelI
  | modelIPlus
  deriving DecidableEq

/-- Selection, one upper cut, and lower normalization are separate stages. -/
inductive ToyMainStage
  | select
  | upper
  | normalize
  deriving DecidableEq

/-- The actual state, including the unchanging anchor of an upper phase. -/
structure ToyMainState (M : RawIncidence) where
  up : UpState M
  stage : ToyMainStage

/-- An operation label retains the macro cut and its ordered refinement.
The two kinds of upper pairs are distinct because only the first is `{33}`. -/
inductive ToyMainAction (M : RawIncidence)
  | bookkeeping
  | upperSingle (n : M.Atom)
  | upperPair (n m : M.Atom)
  | upperSplitPair (n m : M.Atom)
  | lowerGreedy (op : ToyGreedyAction M)
  | lowerSingle (n : M.Atom)

/-- The free macro cut performed before any refinement. -/
def ToyMainAction.atoms {M : RawIncidence} : ToyMainAction M → Finset M.Atom
  | .bookkeeping => ∅
  | .upperSingle n => {n}
  | .upperPair n m => {n, m}
  | .upperSplitPair n m => {n, m}
  | .lowerGreedy op => op.atoms
  | .lowerSingle n => {n}

/-- The internal order is lower-first in a split cross pair, and
first-endpoint-first in a `{343}` macro. -/
def ToyMainAction.refinement {M : RawIncidence} :
    ToyMainAction M → List (Finset M.Atom)
  | .bookkeeping => []
  | .upperSingle n => [{n}]
  | .upperPair n m => [{n, m}]
  | .upperSplitPair n m => [{m}, {n}]
  | .lowerGreedy op => op.refinement
  | .lowerSingle n => [{n}]

/-- The lower partner test is made in the whole current state, with its
endpoint restricted to the surviving lower carrier. -/
def ToyLowerThreeNeighbor (M : RawIncidence) (S D : Finset M.Atom)
    (n : M.Atom) : Prop :=
  ∃ m ∈ S ∩ D, M.BondAdjacent n m ∧ M.degreeIn S m = 3

/-- The fixed-X candidate set in Definition 11.13(2). -/
noncomputable def toyMainCandidates (M : RawIncidence)
    (S U X : Finset M.Atom) : Finset M.Atom := by
  classical
  exact (S ∩ U).filter fun n => n ∈ X ∨ M.degreeIn S n = 3

/-- Each legal step of Definitions 11.4 and 11.13. The greedy normalization
and final lower sweep are shared exactly as in the paper. -/
inductive ToyMainStep (M : RawIncidence) (kind : ToyMainKind)
    (U D X : Finset M.Atom) :
    ToyMainState M → ToyMainAction M → ToyMainState M → Prop
  | chooseI {st : ToyMainState M} {n : M.Atom} :
      kind = .modelI → st.stage = .select → st.up.focus = ∅ →
      M.IsLowestIn (st.up.remaining ∩ U) n →
      ToyMainStep M kind U D X st .bookkeeping
        ⟨⟨st.up.remaining, {n}, {n}⟩, .upper⟩
  | cutTwoPlus {st : ToyMainState M} {n : M.Atom} :
      kind = .modelIPlus → st.stage = .select → st.up.focus = ∅ →
      n ∈ st.up.remaining ∩ U → M.degreeIn st.up.remaining n = 2 →
      ToyMainStep M kind U D X st (.upperSingle n)
        ⟨⟨st.up.remaining.erase n, ∅, ∅⟩, .select⟩
  | choosePlus {st : ToyMainState M} {n : M.Atom} :
      kind = .modelIPlus → st.stage = .select → st.up.focus = ∅ →
      (∀ m ∈ st.up.remaining ∩ U, M.degreeIn st.up.remaining m ≠ 2) →
      M.IsLowestIn (M.toyMainCandidates st.up.remaining U X) n →
      ToyMainStep M kind U D X st .bookkeeping
        ⟨⟨st.up.remaining, M.descendantsIn (st.up.remaining ∩ U) n, {n}⟩, .upper⟩
  | choosePlusAny {st : ToyMainState M} {n : M.Atom} :
      kind = .modelIPlus → st.stage = .select → st.up.focus = ∅ →
      (∀ m ∈ st.up.remaining ∩ U, M.degreeIn st.up.remaining m ≠ 2) →
      M.toyMainCandidates st.up.remaining U X = ∅ →
      M.IsLowestIn (st.up.remaining ∩ U) n →
      ToyMainStep M kind U D X st .bookkeeping
        ⟨⟨st.up.remaining, M.descendantsIn (st.up.remaining ∩ U) n, {n}⟩, .upper⟩
  | upperSingle {st : ToyMainState M} {n : M.Atom} :
      st.stage = .upper → M.IsHighestIn st.up.focus n →
      ¬ M.ToyLowerThreeNeighbor st.up.remaining D n →
      ToyMainStep M kind U D X st (.upperSingle n)
        ⟨⟨st.up.remaining.erase n, st.up.focus.erase n, st.up.anchor⟩, .normalize⟩
  | upperPair {st : ToyMainState M} {n m : M.Atom} :
      st.stage = .upper → M.IsHighestIn st.up.focus n →
      m ∈ st.up.remaining ∩ D → M.BondAdjacent n m →
      M.degreeIn st.up.remaining m = 3 → M.degreeIn st.up.remaining n ≠ 4 →
      ToyMainStep M kind U D X st (.upperPair n m)
        ⟨⟨st.up.remaining \ {n, m}, st.up.focus \ {n, m}, st.up.anchor⟩, .normalize⟩
  | upperSplitPair {st : ToyMainState M} {n m : M.Atom} :
      st.stage = .upper → M.IsHighestIn st.up.focus n →
      m ∈ st.up.remaining ∩ D → M.BondAdjacent n m →
      M.degreeIn st.up.remaining m = 3 → M.degreeIn st.up.remaining n = 4 →
      ToyMainStep M kind U D X st (.upperSplitPair n m)
        ⟨⟨st.up.remaining \ {n, m}, st.up.focus \ {n, m}, st.up.anchor⟩, .normalize⟩
  | greedy {st : ToyMainState M} {op : ToyGreedyAction M} :
      st.stage = .normalize → op.Legal st.up.remaining D →
      ToyMainStep M kind U D X st (.lowerGreedy op)
        ⟨⟨st.up.remaining \ op.atoms, st.up.focus, st.up.anchor⟩, .normalize⟩
  | resumeUpper {st : ToyMainState M} :
      st.stage = .normalize → st.up.focus.Nonempty →
      M.ToyProper st.up.remaining (st.up.remaining ∩ D) →
      ToyMainStep M kind U D X st .bookkeeping ⟨st.up, .upper⟩
  | nextAnchor {st : ToyMainState M} :
      st.stage = .normalize → st.up.focus = ∅ →
      (st.up.remaining ∩ U).Nonempty →
      M.ToyProper st.up.remaining (st.up.remaining ∩ D) →
      ToyMainStep M kind U D X st .bookkeeping
        ⟨⟨st.up.remaining, ∅, ∅⟩, .select⟩
  | beginFinalLower {st : ToyMainState M} :
      st.stage = .select → st.up.focus = ∅ → st.up.remaining ∩ U = ∅ →
      ToyMainStep M kind U D X st .bookkeeping ⟨st.up, .normalize⟩
  | finalLowerSingle {st : ToyMainState M} {n : M.Atom} :
      st.stage = .normalize → st.up.focus = ∅ → st.up.remaining ∩ U = ∅ →
      M.ToyProper st.up.remaining (st.up.remaining ∩ D) →
      n ∈ st.up.remaining ∩ D → M.degreeIn st.up.remaining n = 3 →
      ToyMainStep M kind U D X st (.lowerSingle n)
        ⟨⟨st.up.remaining.erase n, ∅, ∅⟩, .normalize⟩

/-- The first selection is performed on the uncut molecule. -/
def toyMainInitial (M : RawIncidence) : ToyMainState M :=
  ⟨M.initialUpState, .select⟩

/-- Every transition preserves the exact macro cut carrier. Refinements do
not change the remaining molecule a second time. -/
theorem ToyMainStep.remaining_eq {M : RawIncidence} {kind : ToyMainKind}
    {U D X : Finset M.Atom} {st st' : ToyMainState M} {op : ToyMainAction M}
    (h : M.ToyMainStep kind U D X st op st') :
    st'.up.remaining = st.up.remaining \ op.atoms := by
  cases h <;> simp [ToyMainAction.atoms, Finset.sdiff_singleton_eq_erase]

/-- The fixed-X set does not meet the strict descendant focus chosen in
Definition 11.13(2); this is the specific invariant used in Proposition
11.14 to protect the focus from lower-layer cuts. -/
theorem toyMainCandidates_no_X_below (M : RawIncidence)
    {S U X : Finset M.Atom} {n a : M.Atom}
    (hlow : M.IsLowestIn (M.toyMainCandidates S U X) n)
    (ha : a ∈ M.descendantsIn (S ∩ U) n) (hne : a ≠ n) : a ∉ X := by
  intro haX
  obtain ⟨haSU, heq | hprec⟩ := (M.mem_descendantsIn (S ∩ U) n a).mp ha
  · exact hne heq
  · exact hlow.2 a (Finset.mem_filter.mpr ⟨haSU, Or.inl haX⟩) hprec

/-- The same selection also excludes degree-three atoms below the anchor. -/
theorem toyMainCandidates_no_three_below (M : RawIncidence)
    {S U X : Finset M.Atom} {n a : M.Atom}
    (hlow : M.IsLowestIn (M.toyMainCandidates S U X) n)
    (ha : a ∈ M.descendantsIn (S ∩ U) n) (hne : a ≠ n) :
    M.degreeIn S a ≠ 3 := by
  intro ha3
  obtain ⟨haSU, heq | hprec⟩ := (M.mem_descendantsIn (S ∩ U) n a).mp ha
  · exact hne heq
  · exact hlow.2 a (Finset.mem_filter.mpr ⟨haSU, Or.inr ha3⟩) hprec

/-- An execution keeps the precise outer operation order and refinement data. -/
inductive ToyMainRun (M : RawIncidence) (kind : ToyMainKind)
    (U D X : Finset M.Atom) : ToyMainState M →
      List (ToyMainState M × ToyMainAction M) → ToyMainState M → Prop
  | nil (st : ToyMainState M) : ToyMainRun M kind U D X st [] st
  | cons {st st' fin : ToyMainState M} {op : ToyMainAction M}
      {steps : List (ToyMainState M × ToyMainAction M)} :
      M.ToyMainStep kind U D X st op st' → M.ToyMainRun kind U D X st' steps fin →
      ToyMainRun M kind U D X st ((st, op) :: steps) fin

end Boltzmann.Molecule.RawIncidence
