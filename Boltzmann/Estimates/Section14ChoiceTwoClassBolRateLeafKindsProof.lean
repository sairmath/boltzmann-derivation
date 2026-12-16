module

public import Boltzmann.Estimates.Section14ChoiceTwoClassBolRateLeafKinds
public import Boltzmann.Molecule.Section14FixedTopSpineLeafKinds

/-!
# The leaf certificates of the tally sided spine: proof (node B5)

Locked arXiv:2408.07818v3, Section 14.3 Point 5 (printed pp. 176--177),
Definition 8.11 and Proposition 9.1.

`tallyLeaf` proves `Section14ChoiceTwoClassBolRate.TallyLeafStatement`. Each atom
`a` of the certified complete cutting is the only atom of its terminal
(`sidedSpineOrder`), and the terminal's degree at its own data is the degree of
`a` in the original state from which the atoms before `a` are cut
(`terminal_degreeIn`). In the tally's peel order those atoms are the atoms cut
before `a`'s step and, for the second atom of a `{33A}` pair, the first one
(`tally_earlierAtoms_univ`); so a `{3}` step and the first atom of a `{33A}` step
give degree 3, a `{2}` step degree 2, and the second atom of a `{33A}` step degree
2 in either peel order of the pair (`thirtyThreeA_second_degreeIn`).

The leaf law comes from the peel that produced the terminal
(`terminal_kindSides`): a top peel (or the innermost free molecule) has only top
fixed ends and the native top law; a bottom peel only bottom fixed ends and the
native bottom law; an O-site peel has a fixed end at a bottom port, so a degree-3
leaf has no fixed top end (native bottom law) and a degree-2 leaf is either
pinned (`pinnedOKernel`) or one-sided at the bottom. A `{2}` leaf at a C-atom has
its fixed ends on the side of its peel; at an O-atom regularity keeps them off
one line.

No law or estimate beyond the definitions of the leaf kernels is used.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.Section14ChoiceTwoClassBolRateLeafKindsProof

open Classical
open Boltzmann.Molecule ActualProfileCutTree ActualCutTreeFinalComponentOrder ActualTerminalAtomPartition
open ActualNativeFreeSpine MixedFixedRootComposition MixedFixedRootCompositionTopFixed
open Section14FixedTopCutStepLaw Section14FixedTopSpineOrderProof Section14FixedTopSpineLeafKinds
open Section14ChoiceTwoClassBolRate

noncomputable section

section Leaves

variable {data : MoleculeData} {wf : data.WellFormed} {tree : CutTree data wf}
  (spine : SidedSpine tree)
  (noEmpty : ∀ edge : data.incidence.Edge, data.incidence.edgeForm edge ≠ .emptyEnd)
  (fixedTop : FixedEndsAreTop data) (small : spine.BaseSmall) (regular : data.incidence.IsRegular)

include noEmpty small in
/-- Every terminal of the spine has a single atom. -/
theorem terminal_single (t : TerminalComponent tree) (x : (terminalData tree t).incidence.Atom) :
    ∀ y : (terminalData tree t).incidence.Atom, y = x := by
  have one := (sidedSpineOrder spine noEmpty small).1 t
  letI : Subsingleton (terminalData tree t).incidence.Atom :=
    Fintype.card_le_one_iff_subsingleton.mp (by simp only [Identity.card]; omega)
  exact fun y => Subsingleton.elim y x

include noEmpty fixedTop small regular in
/-- **A terminal of degree 3 is a `ThreeLeaf`.** -/
theorem threeLeaf_of_terminal_degree (t : TerminalComponent tree)
    (x : (terminalData tree t).incidence.Atom)
    (degree : (terminalData tree t).incidence.degreeIn Finset.univ x = 3) : ThreeLeaf spine t := by
  have twf := terminalWellFormed tree t
  have treg := terminal_isRegular tree regular t
  have single := terminal_single spine noEmpty small t x
  have univ_eq : (Finset.univ : Finset (terminalData tree t).incidence.Atom) = {x} :=
    Finset.eq_singleton_iff_unique_mem.mpr ⟨Finset.mem_univ _, fun y _ => single y⟩
  have sides := terminal_kindSides spine noEmpty fixedTop small t
  refine ⟨⟨x, univ_eq, ?_⟩, ?_⟩
  · rw [(terminalData tree t).incidence.pieceDegree_eq_degreeIn
      (terminalWellFormed tree t).linePathWellFormed treg (Finset.mem_univ x)]
    exact degree
  · cases kind : sidedSpineTerminalKind spine t with
    | top =>
        refine ⟨.top, sides.1 kind, fun d epsilon => ?_⟩
        show terminalLeafKernel tree (sidedSpineTerminalKind spine t) d epsilon t = _
        rw [kind]
        rfl
    | bottom =>
        refine ⟨.bottom, sides.2.1 kind, fun d epsilon => ?_⟩
        show terminalLeafKernel tree (sidedSpineTerminalKind spine t) d epsilon t = _
        rw [kind]
        rfl
    | oSite =>
        have noTop := noTop_of_degree_three (terminalData tree t) (terminalWellFormed tree t) x
          single degree (sides.2.2 kind)
        refine ⟨.bottom, fixedEndsAreBottom_of_noTop (terminalData tree t) (terminalWellFormed tree t)
          noTop, fun d epsilon => ?_⟩
        show terminalLeafKernel tree (sidedSpineTerminalKind spine t) d epsilon t = _
        rw [kind]
        exact ite_eq_right noTop

include noEmpty fixedTop small regular in
/-- **A terminal of degree 2 is a `TwoLeaf`.** -/
theorem twoLeaf_of_terminal_degree (t : TerminalComponent tree)
    (x : (terminalData tree t).incidence.Atom)
    (degree : (terminalData tree t).incidence.degreeIn Finset.univ x = 2) : TwoLeaf spine t := by
  have treg := terminal_isRegular tree regular t
  have single := terminal_single spine noEmpty small t x
  have univ_eq : (Finset.univ : Finset (terminalData tree t).incidence.Atom) = {x} :=
    Finset.eq_singleton_iff_unique_mem.mpr ⟨Finset.mem_univ _, fun y _ => single y⟩
  have sides := terminal_kindSides spine noEmpty fixedTop small t
  refine ⟨⟨x, univ_eq, ?_⟩, ?_⟩
  · have two := (terminalData tree t).incidence.pieceIsTwoAt_of_degreeIn_two
      (terminalWellFormed tree t).linePathWellFormed (terminalWellFormed tree t).parentAcyclic treg
      (Finset.mem_univ x) degree (fun kindC => ?_)
    · rw [← univ_eq] at two
      exact two
    · cases kind : sidedSpineTerminalKind spine t with
      | top =>
          refine ⟨.top, fun p _ fixed => ?_⟩
          rw [RawIncidence.portForm_univ] at fixed
          exact Section14SingleAtomLeafFactory.portSide_eq_of_sided _ (terminalWellFormed tree t) p
            fixed .top (sides.1 kind)
      | bottom =>
          refine ⟨.bottom, fun p _ fixed => ?_⟩
          rw [RawIncidence.portForm_univ] at fixed
          exact Section14SingleAtomLeafFactory.portSide_eq_of_sided _ (terminalWellFormed tree t) p
            fixed .bottom (sides.2.1 kind)
      | oSite =>
          obtain ⟨p, kindO, _, _⟩ := sides.2.2 kind
          rw [single ((terminalData tree t).incidence.portAtom p), kindC] at kindO
          cases kindO
  · cases kind : sidedSpineTerminalKind spine t with
    | top =>
        refine Or.inl ⟨.top, sides.1 kind, fun d epsilon => ?_⟩
        show terminalLeafKernel tree (sidedSpineTerminalKind spine t) d epsilon t = _
        rw [kind]
        rfl
    | bottom =>
        refine Or.inl ⟨.bottom, sides.2.1 kind, fun d epsilon => ?_⟩
        show terminalLeafKernel tree (sidedSpineTerminalKind spine t) d epsilon t = _
        rw [kind]
        rfl
    | oSite =>
        by_cases top : ∃ edge : (terminalData tree t).incidence.Edge,
            edge ∈ (terminalData tree t).incidence.fixedEndEdges ∧
              (terminalData tree t).incidence.IsTopEnd edge
        · obtain ⟨p, _, side, fixed⟩ := sides.2.2 kind
          have onSide := endOnSide_of_fixedPort fixed
          rw [side] at onSide
          refine Or.inr ⟨top, ⟨_, (RawIncidence.mem_fixedEndEdges _ _).mpr fixed, onSide⟩,
            fun d epsilon => ?_⟩
          show terminalLeafKernel tree (sidedSpineTerminalKind spine t) d epsilon t = _
          rw [kind]
          exact ite_eq_left top
        · refine Or.inl ⟨.bottom, fixedEndsAreBottom_of_noTop (terminalData tree t)
            (terminalWellFormed tree t) top, fun d epsilon => ?_⟩
          show terminalLeafKernel tree (sidedSpineTerminalKind spine t) d epsilon t = _
          rw [kind]
          exact ite_eq_right top

include noEmpty fixedTop small regular in
/-- The terminal owning an atom of degree 3 (once the atoms before it are cut) is
a `ThreeLeaf`. -/
theorem threeLeaf_of_degree (a : data.incidence.Atom)
    (degree : data.incidence.degreeIn (Finset.univ \ earlierAtoms (sidedSpineAtoms spine) a) a = 3) :
    ThreeLeaf spine (terminalOfOriginalAtom tree a) := by
  apply threeLeaf_of_terminal_degree spine noEmpty fixedTop small regular _
    ((terminalAtomSigmaEquiv tree).symm a).2
  rw [terminal_degreeIn spine noEmpty small regular]
  simp only [Sigma.eta, Equiv.apply_symm_apply]
  exact degree

include noEmpty fixedTop small regular in
/-- The terminal owning an atom of degree 2 (once the atoms before it are cut) is
a `TwoLeaf`. -/
theorem twoLeaf_of_degree (a : data.incidence.Atom)
    (degree : data.incidence.degreeIn (Finset.univ \ earlierAtoms (sidedSpineAtoms spine) a) a = 2) :
    TwoLeaf spine (terminalOfOriginalAtom tree a) := by
  apply twoLeaf_of_terminal_degree spine noEmpty fixedTop small regular _
    ((terminalAtomSigmaEquiv tree).symm a).2
  rw [terminal_degreeIn spine noEmpty small regular]
  simp only [Sigma.eta, Equiv.apply_symm_apply]
  exact degree

end Leaves

/-- A certified step whose piece is not a singleton lists its pair. -/
theorem stepAtoms_pair (M : RawIncidence) {S A : Finset M.Atom}
    (certificate : M.Section14FixedTopPeelStep S A) (notSingle : ∀ a, A ≠ {a}) :
    ∃ first second : M.Atom, first ≠ second ∧ A = {first, second} ∧
      stepAtoms M S A = [first, second] := by
  rcases certificate with ⟨a, single, _⟩ | pair
  · exact absurd single (notSingle a)
  · have spec := Classical.choose_spec (Classical.choose_spec pair)
    refine ⟨_, _, spec.1, spec.2.1, ?_⟩
    unfold stepAtoms
    rw [dite_eq_left pair]

/-- **The leaf certificates of a tally spine** (`TallyLeafStatement`): in the
sided spine of a certified complete cutting of a regular molecule without empty
edges whose fixed ends are top ends, the atom of a `{3}` step is a `ThreeLeaf`,
the atom of a `{2}` step is a `TwoLeaf`, and the two atoms of a `{33A}` step, in
their peel order, are a `ThreeLeaf` then a `TwoLeaf`. -/
theorem tallyLeaf : TallyLeafStatement := by
  intro data wf tally start peel noEmpty fixedTop regular _ entry member
  have small := baseSmall_sidedSpine_of_tally tally start peel wf
  have atomsEq := sidedSpineAtoms_sidedSpine_of_tally tally start peel wf
  have path := wf.linePathWellFormed
  have certificate := peel entry member
  have subset := tally.piece_subset entry member
  have state : ∀ a ∈ entry.2, earlierAtoms (stepAtoms data.incidence entry.1 entry.2) a = ∅ →
      Finset.univ \ earlierAtoms (sidedSpineAtoms (sidedSpine_of_tally tally start peel wf).2) a =
        entry.1 := by
    intro a inPiece empty
    rw [atomsEq, tally_earlierAtoms_univ tally start peel member inPiece, empty, Finset.union_empty,
      Finset.sdiff_sdiff_eq_self (Finset.subset_univ _)]
  refine ⟨fun shape a inPiece => ?_, fun shape a inPiece => ?_, fun shape => ?_⟩
  · obtain ⟨n, piece, degree⟩ := shape
    have single : a = n := Finset.mem_singleton.mp (piece ▸ inPiece)
    have stepEq : stepAtoms data.incidence entry.1 entry.2 = [a] := by
      rw [piece, single]
      exact stepAtoms_singleton data.incidence (piece ▸ certificate)
    apply threeLeaf_of_degree _ noEmpty fixedTop small regular a
    rw [state a inPiece (by rw [stepEq, earlierAtoms_cons_self]),
      ← data.incidence.pieceDegree_eq_degreeIn path regular inPiece, single]
    exact degree
  · obtain ⟨n, piece, twoAt⟩ := shape
    have single : a = n := Finset.mem_singleton.mp (piece ▸ inPiece)
    have stepEq : stepAtoms data.incidence entry.1 entry.2 = [a] := by
      rw [piece, single]
      exact stepAtoms_singleton data.incidence (piece ▸ certificate)
    apply twoLeaf_of_degree _ noEmpty fixedTop small regular a
    rw [state a inPiece (by rw [stepEq, earlierAtoms_cons_self]),
      ← data.incidence.pieceDegree_eq_degreeIn path regular inPiece, single]
    exact twoAt.1
  · have notSingle : ∀ a, entry.2 ≠ {a} := by
      obtain ⟨⟨m, n, mn, pair, _⟩, _⟩ := shape
      intro a single
      have card := congrArg Finset.card (pair.symm.trans single)
      rw [Finset.card_pair mn, Finset.card_singleton] at card
      exact absurd card (by norm_num)
    obtain ⟨first, second, different, pair, stepEq⟩ :=
      stepAtoms_pair data.incidence certificate notSingle
    have firstIn : first ∈ entry.2 := by
      rw [pair]
      exact Finset.mem_insert_self _ _
    have secondIn : second ∈ entry.2 := by
      rw [pair]
      exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    obtain ⟨degreeFirst, degreeSecond⟩ :=
      thirtyThreeA_second_degreeIn path wf.parentAcyclic regular shape subset different pair
    refine ⟨first, second, stepEq, ?_, ?_⟩
    · apply threeLeaf_of_degree _ noEmpty fixedTop small regular first
      rw [state first firstIn (by rw [stepEq, earlierAtoms_cons_self])]
      exact degreeFirst
    · apply twoLeaf_of_degree _ noEmpty fixedTop small regular second
      rw [atomsEq, tally_earlierAtoms_univ tally start peel member secondIn, stepEq,
        earlierAtoms_pair_second different]
      have erased : Finset.univ \ ((Finset.univ \ entry.1) ∪ {first}) = entry.1.erase first := by
        ext y
        simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union,
          Finset.mem_singleton, Finset.mem_erase, not_or, not_not]
        exact and_comm
      rw [erased]
      exact degreeSecond

end

end Boltzmann.Estimates.Section14ChoiceTwoClassBolRateLeafKindsProof

