module

public import Boltzmann.Molecule.Section14FixedTopSpineOrderProof
public import Boltzmann.Molecule.Section14FixedTopSpineOfTally
public import Boltzmann.Molecule.Section14FixedTopOSiteGeometry
public import Boltzmann.Molecule.Cutting.Prop1218ActualFixedLaterGeometry
public import Boltzmann.Molecule.Cutting.Prop1218ActualFreeOutputDeletion
public import Boltzmann.Molecule.Cutting.PieceShape

/-!
# Fixed-end sides and degrees of the terminals of a sided spine (node B5 geometry)

Locked arXiv:2408.07818v3, Definition 8.3, Definition 8.11 and Definition 8.16,
and Section 14.3 Point 5 (printed pp. 68--74, 176--177). Geometry used to prove
`Section14ChoiceTwoClassBolRate.TallyLeafStatement`:

* `terminal_degreeIn`: the atom of every terminal of a sided spine (of a regular
  molecule without empty edges, innermost free molecule with at most one atom)
  has, at the terminal's own data, the degree of its original atom in the
  original state from which the atoms before it in the peel order
  (`earlierAtoms`) are cut;
* `terminal_kindSides`: a top terminal has only top fixed ends, a bottom terminal
  only bottom fixed ends, an O-site terminal is an O-atom with a fixed end at a
  bottom port (for a source whose fixed ends are top ends);
* `terminal_isRegular`, and single-atom facts (`noTop_of_degree_three`,
  `fixedEndsAreBottom_of_noTop`);
* `tally_earlierAtoms_univ`: in the peel order of a certified complete cutting,
  the atoms before an atom of a step are those cut before the step and the
  earlier atoms of the step;
* `thirtyThreeA_second_degreeIn`: in either peel order of a `{33A}` pair, the
  first atom has degree 3 in the state and the second has degree 2 once the
  first is cut (the degree drop of a single cut is symmetric,
  `degreeIn_erase_symm`).

No law and no estimate is proved here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Section14FixedTopSpineLeafKinds

open Classical
open ActualProfileCutTree ActualCutTreeFinalComponentOrder ActualTerminalAtomPartition
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open ComponentRestrictionConstruction
open MixedFixedRootComposition MixedFixedRootCompositionTopFixed
open Section14FixedTopCutStepLaw Section14FixedTopSpineOrderProof

noncomputable section

/-! ## Isomorphisms -/

theorem iso_degreeIn_univ {M N : RawIncidence} (φ : RawIncidenceIso M N) (a : M.Atom) :
    N.degreeIn Finset.univ (φ.atomEquiv a) = M.degreeIn Finset.univ a := by
  unfold RawIncidence.degreeIn
  symm
  apply Finset.card_bij (fun p _ => φ.portEquiv p)
  · intro p hp
    rw [RawIncidence.mem_nonFixedPortsIn, RawIncidence.portForm_univ] at hp ⊢
    refine ⟨by rw [φ.portAtom_map, hp.1], ?_⟩
    rw [φ.portEdge_map, φ.edgeForm_map]
    exact hp.2
  · intro p _ q _ same
    exact φ.portEquiv.injective same
  · intro q hq
    refine ⟨φ.portEquiv.symm q, ?_, φ.portEquiv.apply_symm_apply q⟩
    rw [RawIncidence.mem_nonFixedPortsIn, RawIncidence.portForm_univ] at hq ⊢
    have atom := φ.portAtom_map (φ.portEquiv.symm q)
    have edge := φ.portEdge_map (φ.portEquiv.symm q)
    rw [φ.portEquiv.apply_symm_apply] at atom edge
    refine ⟨φ.atomEquiv.injective (atom.symm.trans hq.1), ?_⟩
    rw [← φ.edgeForm_map, ← edge]
    exact hq.2

theorem iso_fixedEndsOnSide {M N : MoleculeData} (φ : RawIncidenceIso M.incidence N.incidence)
    (side : Side) (h : FixedEndsOnSide M side) : FixedEndsOnSide N side := by
  have key : ∀ edge : N.incidence.Edge, edge ∈ N.incidence.fixedEndEdges →
      N.incidence.IsEndOnSide side edge := by
    intro edge fixed
    obtain ⟨original, rfl⟩ := φ.edgeEquiv.surjective edge
    rw [RawIncidence.mem_fixedEndEdges, φ.edgeForm_map] at fixed
    rw [φ.isEndOnSide_iff]
    cases side with
    | top => exact h original ((RawIncidence.mem_fixedEndEdges _ _).mpr fixed)
    | bottom => exact h original ((RawIncidence.mem_fixedEndEdges _ _).mpr fixed)
  cases side with
  | top => exact key
  | bottom => exact key

/-! ## Regularity of terminals -/

theorem terminal_isRegular {data : MoleculeData} {wf : data.WellFormed} (tree : CutTree data wf) :
    data.incidence.IsRegular → ∀ t : TerminalComponent tree, (terminalData tree t).incidence.IsRegular := by
  induction tree with
  | leaf data wf =>
      intro regular t
      exact GeneralCutOutputRegular.isRegular_of_componentRestriction
        (canonicalComponentRestrictionRealization wf {t}) regular
  | @cut data wf selection free fixed ihFree ihFixed =>
      intro regular t
      have freeRegular :=
        GeneralCutOutputRegular.generalCutOutputData_isRegular data wf selection regular true
      have fixedRegular :=
        GeneralCutOutputRegular.generalCutOutputData_isRegular data wf selection regular false
      cases t with
      | inl t => exact ihFree freeRegular t
      | inr t => exact ihFixed fixedRegular t

/-! ## Earlier atoms of a list -/

/-- The atoms before `a` in `l`. -/
def earlierAtoms {α : Type*} [DecidableEq α] (l : List α) (a : α) : Finset α :=
  (l.take (l.idxOf a)).toFinset

theorem earlierAtoms_append_of_mem {α : Type*} [DecidableEq α] (l₁ l₂ : List α) {a : α}
    (member : a ∈ l₁) : earlierAtoms (l₁ ++ l₂) a = earlierAtoms l₁ a := by
  unfold earlierAtoms
  rw [List.idxOf_append, ite_eq_left member, List.take_append_of_le_length List.idxOf_le_length]

theorem earlierAtoms_append_of_not_mem {α : Type*} [DecidableEq α] (l₁ l₂ : List α) {a : α}
    (notMem : a ∉ l₁) : earlierAtoms (l₁ ++ l₂) a = l₁.toFinset ∪ earlierAtoms l₂ a := by
  unfold earlierAtoms
  rw [List.idxOf_append, ite_eq_right notMem, List.take_append, List.take_of_length_le (by omega),
    Nat.add_sub_cancel, List.toFinset_append]

theorem earlierAtoms_map {α β : Type*} [DecidableEq α] [DecidableEq β] {f : α → β}
    (hf : Function.Injective f) (l : List α) (a : α) :
    earlierAtoms (l.map f) (f a) = (earlierAtoms l a).image f := by
  unfold earlierAtoms
  rw [idxOf_map_of_injective hf, ← List.map_take]
  ext b
  simp only [List.mem_toFinset, List.mem_map, Finset.mem_image]

theorem earlierAtoms_cons_self {α : Type*} [DecidableEq α] (l : List α) (a : α) :
    earlierAtoms (a :: l) a = ∅ := by
  unfold earlierAtoms
  rw [List.idxOf_cons_self, List.take_zero, List.toFinset_nil]

/-! ## The degree of each terminal -/

/-- The single-atom fixed output of a peel has, at its own data, the degree of
the site in the state where every other atom is cut. -/
theorem fixed_degreeIn_univ {data : MoleculeData} (wf : data.WellFormed)
    (regular : data.incidence.IsRegular) (site : data.incidence.Atom)
    (x : (generalCutOutputData data wf (Finset.univ.erase site) false).incidence.Atom) :
    (generalCutOutputData data wf (Finset.univ.erase site) false).incidence.degreeIn Finset.univ x =
      data.incidence.degreeIn {site} site := by
  have h := RawIncidence.p1218_actual_fixed_degree_sdiff data wf regular {site} ∅
  rw [Finset.compl_singleton] at h
  have h' := h x (Finset.notMem_empty _)
  have state : (Finset.univ.filter fun b : (generalCutOutputData data wf
      (Finset.univ.erase site) false).incidence.Atom =>
        (generalCutOutputAtomEquiv data wf (Finset.univ.erase site) false b).val ∉
          (∅ : Finset data.incidence.Atom)) = Finset.univ := by
    apply Finset.filter_true_of_mem
    intro b _
    exact Finset.notMem_empty _
  rw [state, Finset.sdiff_empty, fixed_decode_eq site x] at h'
  exact h'

/-- **One peel** of the degree identity. -/
theorem peel_degreeIn {data : MoleculeData} {wf : data.WellFormed} (site : data.incidence.Atom)
    (free : CutTree (generalCutOutputData data wf (Finset.univ.erase site) true)
      (generalCutOutputData_wellFormed data wf (Finset.univ.erase site) true))
    (atoms : List (generalCutOutputData data wf (Finset.univ.erase site) true).incidence.Atom)
    (complete : ∀ atom, atom ∈ atoms) (regular : data.incidence.IsRegular)
    (ih : ∀ (t : TerminalComponent free) (x : (terminalData free t).incidence.Atom),
      (terminalData free t).incidence.degreeIn Finset.univ x =
        (generalCutOutputData data wf (Finset.univ.erase site) true).incidence.degreeIn
          (Finset.univ \ earlierAtoms atoms (terminalAtomSigmaEquiv free ⟨t, x⟩))
          (terminalAtomSigmaEquiv free ⟨t, x⟩)) :
    ∀ (t : TerminalComponent (CutTree.cut (data := data) (wellFormed := wf)
          (Finset.univ.erase site) free
          (.leaf _ (generalCutOutputData_wellFormed data wf (Finset.univ.erase site) false))))
      (x : (terminalData (CutTree.cut (data := data) (wellFormed := wf)
          (Finset.univ.erase site) free
          (.leaf _ (generalCutOutputData_wellFormed data wf (Finset.univ.erase site) false))) t).incidence.Atom),
      (terminalData (CutTree.cut (data := data) (wellFormed := wf)
          (Finset.univ.erase site) free
          (.leaf _ (generalCutOutputData_wellFormed data wf (Finset.univ.erase site) false))) t).incidence.degreeIn
          Finset.univ x =
        data.incidence.degreeIn
          (Finset.univ \ earlierAtoms (atoms.map (fun atom =>
            (generalCutOutputAtomEquiv data wf (Finset.univ.erase site) true atom).val) ++ [site])
            (terminalAtomSigmaEquiv (CutTree.cut (data := data) (wellFormed := wf)
              (Finset.univ.erase site) free
              (.leaf _ (generalCutOutputData_wellFormed data wf (Finset.univ.erase site) false)))
              ⟨t, x⟩))
          (terminalAtomSigmaEquiv (CutTree.cut (data := data) (wellFormed := wf)
            (Finset.univ.erase site) free
            (.leaf _ (generalCutOutputData_wellFormed data wf (Finset.univ.erase site) false)))
            ⟨t, x⟩) := by
  have siteNotMem : site ∉ atoms.map (fun atom =>
      (generalCutOutputAtomEquiv data wf (Finset.univ.erase site) true atom).val) := by
    intro member
    obtain ⟨atom, _, same⟩ := List.mem_map.mp member
    exact free_decode_ne site atom same
  intro t x
  cases t with
  | inl t =>
      rw [terminalAtomSigmaEquiv_inl]
      rw [earlierAtoms_append_of_mem _ _
          (List.mem_map.mpr ⟨_, complete (terminalAtomSigmaEquiv free ⟨t, x⟩), rfl⟩),
        earlierAtoms_map (free_decode_injective site)]
      have inside : (earlierAtoms atoms (terminalAtomSigmaEquiv free ⟨t, x⟩)).image
          (fun atom => (generalCutOutputAtomEquiv data wf (Finset.univ.erase site) true atom).val) ⊆
          Finset.univ.erase site := by
        intro b member
        obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp member
        exact Finset.mem_erase.mpr ⟨free_decode_ne site c, Finset.mem_univ _⟩
      have freeDegree := RawIncidence.p1218_actual_free_output_degree_sdiff data wf
        (Finset.univ.erase site) _ inside (terminalAtomSigmaEquiv free ⟨t, x⟩)
      rw [← freeDegree]
      have state : (Finset.univ.filter fun b : (generalCutOutputData data wf
          (Finset.univ.erase site) true).incidence.Atom =>
            (generalCutOutputAtomEquiv data wf (Finset.univ.erase site) true b).val ∉
              (earlierAtoms atoms (terminalAtomSigmaEquiv free ⟨t, x⟩)).image
                (fun atom => (generalCutOutputAtomEquiv data wf (Finset.univ.erase site) true atom).val)) =
          Finset.univ \ earlierAtoms atoms (terminalAtomSigmaEquiv free ⟨t, x⟩) := by
        ext b
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff,
          Finset.mem_image, not_exists, not_and]
        constructor
        · intro outside member
          exact outside b member rfl
        · intro outside c member same
          exact outside ((free_decode_injective site same) ▸ member)
      rw [state]
      exact ih t x
  | inr c =>
      let leafWf := generalCutOutputData_wellFormed data wf (Finset.univ.erase site) false
      have readback : terminalAtomSigmaEquiv (CutTree.cut (data := data) (wellFormed := wf)
          (Finset.univ.erase site) free (.leaf _ leafWf)) ⟨Sum.inr c, x⟩ = site :=
        fixed_decode_eq site _
      rw [readback, earlierAtoms_append_of_not_mem _ _ siteNotMem, earlierAtoms_cons_self,
        Finset.union_empty]
      have allOthers : (atoms.map (fun atom =>
          (generalCutOutputAtomEquiv data wf (Finset.univ.erase site) true atom).val)).toFinset =
          Finset.univ.erase site := by
        ext b
        simp only [List.mem_toFinset, List.mem_map, Finset.mem_erase, Finset.mem_univ, and_true]
        constructor
        · rintro ⟨c, _, rfl⟩
          exact free_decode_ne site c
        · intro different
          obtain ⟨preimage, decoded⟩ := exists_free_decode (wf := wf) site b different
          exact ⟨preimage, complete preimage, decoded⟩
      rw [allOthers, Finset.sdiff_erase_self (Finset.mem_univ site)]
      let φ := SmallSoleComponentIso.soleComponentIso _ leafWf (fixed_atomCount_le_one site)
        (Section14SingleAtomLeafFactory.generalCutOutput_false_noEmpty data wf _) c
      have mapped := iso_degreeIn_univ φ (φ.atomEquiv.symm x)
      rw [φ.atomEquiv.apply_symm_apply] at mapped
      exact mapped.trans (fixed_degreeIn_univ wf regular site _)

/-- **The degree of a terminal.** The terminal's atom has, at its own data, the
degree of its original atom in the original state from which the atoms before
it in the peel order are cut. -/
theorem terminal_degreeIn {data : MoleculeData} {wf : data.WellFormed} {tree : CutTree data wf}
    (spine : SidedSpine tree) :
    (∀ edge : data.incidence.Edge, data.incidence.edgeForm edge ≠ .emptyEnd) → spine.BaseSmall →
    data.incidence.IsRegular →
    ∀ (t : TerminalComponent tree) (x : (terminalData tree t).incidence.Atom),
      (terminalData tree t).incidence.degreeIn Finset.univ x =
        data.incidence.degreeIn
          (Finset.univ \ earlierAtoms (sidedSpineAtoms spine) (terminalAtomSigmaEquiv tree ⟨t, x⟩))
          (terminalAtomSigmaEquiv tree ⟨t, x⟩) := by
  induction spine with
  | leaf data wf =>
      intro noEmpty small regular t x
      have smallLeaf : data.incidence.atomCount ≤ 1 := small
      let φ := SmallSoleComponentIso.soleComponentIso data wf smallLeaf noEmpty t
      have decode : φ.atomEquiv.symm x = terminalAtomSigmaEquiv (CutTree.leaf data wf) ⟨t, x⟩ :=
        rfl
      letI : Subsingleton data.incidence.Atom :=
        Fintype.card_le_one_iff_subsingleton.mp (by simpa only [Identity.card] using smallLeaf)
      have univ_eq : (Finset.univ : Finset data.incidence.Atom) =
          {terminalAtomSigmaEquiv (CutTree.leaf data wf) ⟨t, x⟩} :=
        Finset.eq_singleton_iff_unique_mem.mpr
          ⟨Finset.mem_univ _, fun other _ => Subsingleton.elim _ _⟩
      have earlier : earlierAtoms (sidedSpineAtoms (SidedSpine.leaf data wf))
          (terminalAtomSigmaEquiv (CutTree.leaf data wf) ⟨t, x⟩) = ∅ := by
        change earlierAtoms (Finset.univ : Finset data.incidence.Atom).toList _ = ∅
        rw [univ_eq, Finset.toList_singleton, earlierAtoms_cons_self]
      rw [earlier, Finset.sdiff_empty]
      have mapped := iso_degreeIn_univ φ (φ.atomEquiv.symm x)
      rw [φ.atomEquiv.apply_symm_apply, decode] at mapped
      exact mapped
  | @peelTop data wf site childless free next ih =>
      intro noEmpty small regular
      have noEmptyFree := ActualEmptyCutCollapse.generalCutOutput_noEmpty data wf noEmpty
        (Finset.univ.erase site) true
      exact peel_degreeIn site free (sidedSpineAtoms next)
        (sidedSpineOrder next noEmptyFree small).2.2.1 regular
        (ih noEmptyFree small
          (GeneralCutOutputRegular.generalCutOutputData_isRegular data wf (Finset.univ.erase site)
            regular true))
  | @peelBottom data wf site parentless noFixed free next ih =>
      intro noEmpty small regular
      have noEmptyFree := ActualEmptyCutCollapse.generalCutOutput_noEmpty data wf noEmpty
        (Finset.univ.erase site) true
      exact peel_degreeIn site free (sidedSpineAtoms next)
        (sidedSpineOrder next noEmptyFree small).2.2.1 regular
        (ih noEmptyFree small
          (GeneralCutOutputRegular.generalCutOutputData_isRegular data wf (Finset.univ.erase site)
            regular true))
  | @peelO data wf site oSite free next ih =>
      intro noEmpty small regular
      have noEmptyFree := ActualEmptyCutCollapse.generalCutOutput_noEmpty data wf noEmpty
        (Finset.univ.erase site) true
      exact peel_degreeIn site free (sidedSpineAtoms next)
        (sidedSpineOrder next noEmptyFree small).2.2.1 regular
        (ih noEmptyFree small
          (GeneralCutOutputRegular.generalCutOutputData_isRegular data wf (Finset.univ.erase site)
            regular true))

/-! ## The sides of the fixed ends of each terminal -/

/-- An O-atom carries a fixed end at a bottom port. -/
def HasFixedOBottom (M : RawIncidence) : Prop :=
  ∃ p : M.Port, M.atomKind (M.portAtom p) = .O ∧ M.portSide p = .bottom ∧
    M.edgeForm (M.portEdge p) = .nonemptyEnd .fixed

theorem iso_hasFixedOBottom {M N : RawIncidence} (φ : RawIncidenceIso M N)
    (h : HasFixedOBottom M) : HasFixedOBottom N := by
  obtain ⟨p, kind, side, fixed⟩ := h
  refine ⟨φ.portEquiv p, ?_, ?_, ?_⟩
  · rw [φ.portAtom_map, φ.atomKind_map]
    exact kind
  · rw [φ.portSide_map]
    exact side
  · rw [φ.portEdge_map, φ.edgeForm_map]
    exact fixed

/-- What each terminal kind says about the terminal's fixed ends: a top terminal
has only top fixed ends, a bottom terminal only bottom fixed ends, and an O-site
terminal is an O-atom with a fixed end at a bottom port. -/
def KindSides {data : MoleculeData} {wf : data.WellFormed} {tree : CutTree data wf}
    (spine : SidedSpine tree) (t : TerminalComponent tree) : Prop :=
  (sidedSpineTerminalKind spine t = .top → FixedEndsAreTop (terminalData tree t)) ∧
    (sidedSpineTerminalKind spine t = .bottom → FixedEndsAreBottom (terminalData tree t)) ∧
    (sidedSpineTerminalKind spine t = .oSite → HasFixedOBottom (terminalData tree t).incidence)

/-- An O-site leaf has a fixed end at a bottom port of its O-atom. -/
theorem oSite_leaf_bottom_fixed {data : MoleculeData} (wf : data.WellFormed)
    {site : data.incidence.Atom} (oSite : OSitePeel data site) :
    HasFixedOBottom (generalCutOutputData data wf (Finset.univ.erase site) false).incidence := by
  obtain ⟨kindO, ⟨q, atSite, bottom, bond⟩, _⟩ := oSite
  obtain ⟨kinds, _, _, _, _⟩ :=
    RawIncidence.p1218_actual_output_literal_decoders data wf (Finset.univ.erase site) false
  refine ⟨Section14FixedTopOSite.leafPort data wf site q atSite, ?_, ?_, ?_⟩
  · rw [kinds, fixed_decode_eq site]
    exact kindO
  · rw [Section14FixedTopOSite.outputPort_side, Section14FixedTopOSite.leafPort_original]
    exact bottom
  · exact Section14FixedTopOSite.leafPort_edgeForm_bottomBond data wf site q atSite bond bottom

/-- The base leaf: a top terminal with only top fixed ends. -/
theorem leaf_kindSides (data : MoleculeData) (wf : data.WellFormed)
    (noEmpty : ∀ edge : data.incidence.Edge, data.incidence.edgeForm edge ≠ .emptyEnd)
    (fixedTop : FixedEndsAreTop data) (small : data.incidence.atomCount ≤ 1)
    (t : TerminalComponent (CutTree.leaf data wf)) :
    KindSides (SidedSpine.leaf data wf) t := by
  refine ⟨fun _ => ?_, fun kind => PeelKind.noConfusion kind, fun kind => PeelKind.noConfusion kind⟩
  exact iso_fixedEndsOnSide (SmallSoleComponentIso.soleComponentIso data wf small noEmpty t) .top
    fixedTop

/-- **The sides of the fixed ends of every terminal of a sided spine.** -/
theorem terminal_kindSides {data : MoleculeData} {wf : data.WellFormed} {tree : CutTree data wf}
    (spine : SidedSpine tree) :
    (∀ edge : data.incidence.Edge, data.incidence.edgeForm edge ≠ .emptyEnd) →
    FixedEndsAreTop data → spine.BaseSmall → ∀ t : TerminalComponent tree, KindSides spine t := by
  induction spine with
  | leaf data wf =>
      intro noEmpty fixedTop small t
      exact leaf_kindSides data wf noEmpty fixedTop small t
  | @peelTop data wf site childless free next ih =>
      intro noEmpty fixedTop small t
      cases t with
      | inl t =>
          exact ih (ActualEmptyCutCollapse.generalCutOutput_noEmpty data wf noEmpty
            (Finset.univ.erase site) true)
            (MixedFixedRootCompositionTopFixed.freeOutput_fixedEndsAreTop data wf site fixedTop)
            small t
      | inr c =>
          refine ⟨fun _ => ?_, fun kind => PeelKind.noConfusion kind,
            fun kind => PeelKind.noConfusion kind⟩
          exact iso_fixedEndsOnSide (SmallSoleComponentIso.soleComponentIso _
            (generalCutOutputData_wellFormed data wf (Finset.univ.erase site) false)
            (fixed_atomCount_le_one site)
            (Section14SingleAtomLeafFactory.generalCutOutput_false_noEmpty data wf _) c) .top
            (MixedFixedRootCompositionTopFixed.fixedOutput_fixedEndsAreTop data wf site childless
              fixedTop)
  | @peelBottom data wf site parentless noFixed free next ih =>
      intro noEmpty fixedTop small t
      cases t with
      | inl t =>
          exact ih (ActualEmptyCutCollapse.generalCutOutput_noEmpty data wf noEmpty
            (Finset.univ.erase site) true)
            (MixedFixedRootCompositionTopFixed.freeOutput_fixedEndsAreTop data wf site fixedTop)
            small t
      | inr c =>
          refine ⟨fun kind => PeelKind.noConfusion kind, fun _ => ?_,
            fun kind => PeelKind.noConfusion kind⟩
          exact iso_fixedEndsOnSide (SmallSoleComponentIso.soleComponentIso _
            (generalCutOutputData_wellFormed data wf (Finset.univ.erase site) false)
            (fixed_atomCount_le_one site)
            (Section14SingleAtomLeafFactory.generalCutOutput_false_noEmpty data wf _) c) .bottom
            (Section14FixedTopBottomPeel.parentless_fixedOutput_fixedEndsAreBottom data wf site
              parentless noFixed)
  | @peelO data wf site oSite free next ih =>
      intro noEmpty fixedTop small t
      cases t with
      | inl t =>
          exact ih (ActualEmptyCutCollapse.generalCutOutput_noEmpty data wf noEmpty
            (Finset.univ.erase site) true)
            (MixedFixedRootCompositionTopFixed.freeOutput_fixedEndsAreTop data wf site fixedTop)
            small t
      | inr c =>
          refine ⟨fun kind => PeelKind.noConfusion kind, fun kind => PeelKind.noConfusion kind,
            fun _ => ?_⟩
          exact iso_hasFixedOBottom (SmallSoleComponentIso.soleComponentIso _
            (generalCutOutputData_wellFormed data wf (Finset.univ.erase site) false)
            (fixed_atomCount_le_one site)
            (Section14SingleAtomLeafFactory.generalCutOutput_false_noEmpty data wf _) c)
            (oSite_leaf_bottom_fixed wf oSite)

/-! ## Fixed ends of a single-atom molecule -/

/-- A fixed end has its port. -/
theorem exists_port_of_fixedEnd {M : RawIncidence} (path : M.LinePathWellFormed) {e : M.Edge}
    (fixed : e ∈ M.fixedEndEdges) : ∃ p : M.Port, M.portEdge p = e := by
  have form := (M.mem_fixedEndEdges e).mp fixed
  obtain ⟨p, member⟩ := Finset.card_pos.mp (by rw [path.nonemptyEndArity e .fixed form]; exact Nat.one_pos)
  exact ⟨p, (M.mem_portsOfEdge e p).mp member⟩

/-- A fixed end lies on the side of its port. -/
theorem endOnSide_of_fixedPort {M : RawIncidence} {p : M.Port}
    (fixed : M.edgeForm (M.portEdge p) = .nonemptyEnd .fixed) :
    M.IsEndOnSide (M.portSide p) (M.portEdge p) := by
  rw [M.isEndOnSide_iff]
  refine ⟨?_, Or.inr ⟨p, (M.mem_portsOfEdge _ p).mpr rfl, rfl⟩⟩
  rw [M.mem_endEdges, fixed]
  simp

/-- The port of a fixed end on a side is on that side. -/
theorem portSide_of_endOnSide {M : RawIncidence} (path : M.LinePathWellFormed) {p : M.Port}
    (fixed : M.edgeForm (M.portEdge p) = .nonemptyEnd .fixed) {side : Side}
    (onSide : M.IsEndOnSide side (M.portEdge p)) : M.portSide p = side := by
  rcases (M.isEndOnSide_iff side _).mp onSide with ⟨_, empty | ⟨other, member, otherSide⟩⟩
  · rw [fixed] at empty
    cases empty
  · have arity := path.nonemptyEndArity _ .fixed fixed
    have own : p ∈ M.portsOfEdge (M.portEdge p) := (M.mem_portsOfEdge _ _).mpr rfl
    have same : other = p := Finset.card_le_one.mp arity.le other member p own
    rw [← same]
    exact otherSide

/-- Without a fixed top end, every fixed end is a bottom end. -/
theorem fixedEndsAreBottom_of_noTop (L : MoleculeData) (lwf : L.WellFormed)
    (noTop : ¬ ∃ edge : L.incidence.Edge, edge ∈ L.incidence.fixedEndEdges ∧ L.incidence.IsTopEnd edge) :
    FixedEndsAreBottom L := by
  intro e fixed
  obtain ⟨p, rfl⟩ := exists_port_of_fixedEnd lwf.linePathWellFormed fixed
  have form := (L.incidence.mem_fixedEndEdges _).mp fixed
  have onSide := endOnSide_of_fixedPort form
  cases side : L.incidence.portSide p with
  | top =>
      rw [side] at onSide
      exact absurd ⟨_, fixed, onSide⟩ noTop
  | bottom =>
      rw [side] at onSide
      exact onSide

/-- A single atom of degree 3 with a fixed end at a bottom port has no fixed top end. -/
theorem noTop_of_degree_three (L : MoleculeData) (lwf : L.WellFormed) (x : L.incidence.Atom)
    (single : ∀ y : L.incidence.Atom, y = x) (degree : L.incidence.degreeIn Finset.univ x = 3)
    (bottom : HasFixedOBottom L.incidence) :
    ¬ ∃ edge : L.incidence.Edge, edge ∈ L.incidence.fixedEndEdges ∧ L.incidence.IsTopEnd edge := by
  rintro ⟨e, fixed, top⟩
  obtain ⟨topPort, rfl⟩ := exists_port_of_fixedEnd lwf.linePathWellFormed fixed
  have topForm := (L.incidence.mem_fixedEndEdges _).mp fixed
  have topSide := portSide_of_endOnSide lwf.linePathWellFormed topForm top
  obtain ⟨bottomPort, _, bottomSide, bottomForm⟩ := bottom
  have different : topPort ≠ bottomPort := by
    intro same
    rw [same, bottomSide] at topSide
    cases topSide
  have memTop : topPort ∈ L.incidence.fixedPortsIn Finset.univ x :=
    (L.incidence.mem_fixedPortsIn _ _ _).mpr ⟨single _, by rw [RawIncidence.portForm_univ]; exact topForm⟩
  have memBottom : bottomPort ∈ L.incidence.fixedPortsIn Finset.univ x :=
    (L.incidence.mem_fixedPortsIn _ _ _).mpr
      ⟨single _, by rw [RawIncidence.portForm_univ]; exact bottomForm⟩
  have two := Finset.one_lt_card.mpr ⟨topPort, memTop, bottomPort, memBottom, different⟩
  have sum := L.incidence.degreeIn_add_card_fixedPortsIn lwf.atomsHaveTwoTopPorts
    lwf.atomsHaveTwoBottomPorts Finset.univ x
  omega

/-! ## Earlier atoms of a recorded cutting -/

theorem chain_states_subset (M : RawIncidence) : ∀ (steps : List (Finset M.Atom × Finset M.Atom))
    (T : Finset M.Atom), steps.IsChain (fun s t => t.1 = s.1 \ s.2) →
    (∀ sa ∈ steps.head?, sa.1 = T) → ∀ entry ∈ steps, entry.1 ⊆ T
  | [], _, _, _ => fun _ member => absurd member List.not_mem_nil
  | sa :: rest, T, chain, head => by
      have start : sa.1 = T := head sa (by simp only [List.head?_cons, Option.mem_def])
      have split := List.isChain_cons.mp chain
      intro entry member
      rcases List.mem_cons.mp member with same | inRest
      · rw [same, start]
      · exact (chain_states_subset M rest (sa.1 \ sa.2) split.2 (fun sb mem => split.1 sb mem)
          entry inRest).trans (start ▸ Finset.sdiff_subset)

/-- The atoms before an atom of a step, in the order of a certified chain of
steps from `T`, are those cut before the step and the earlier atoms of the step. -/
theorem tally_earlierAtoms (M : RawIncidence) : ∀ (steps : List (Finset M.Atom × Finset M.Atom))
    (T : Finset M.Atom), steps.IsChain (fun s t => t.1 = s.1 \ s.2) →
    (∀ sa ∈ steps.head?, sa.1 = T) → (∀ sa ∈ steps, sa.2 ⊆ sa.1) →
    (∀ sa ∈ steps, M.Section14FixedTopPeelStep sa.1 sa.2) →
    ∀ entry ∈ steps, ∀ a ∈ entry.2,
      (Finset.univ \ T) ∪ earlierAtoms (tallyAtoms M steps) a =
        (Finset.univ \ entry.1) ∪ earlierAtoms (stepAtoms M entry.1 entry.2) a
  | [], _, _, _, _, _ => fun _ member => absurd member List.not_mem_nil
  | sa :: rest, T, chain, head, subset, certificate => by
      have start : sa.1 = T := head sa (by simp only [List.head?_cons, Option.mem_def])
      have split := List.isChain_cons.mp chain
      have unfold : tallyAtoms M (sa :: rest) = stepAtoms M sa.1 sa.2 ++ tallyAtoms M rest := by
        simp only [tallyAtoms, List.flatMap_cons]
      obtain ⟨_, stepFinset, _⟩ := stepAtoms_spec M (certificate sa List.mem_cons_self)
      have memStep : ∀ y, y ∈ stepAtoms M sa.1 sa.2 ↔ y ∈ sa.2 := fun y => by
        rw [← List.mem_toFinset, stepFinset]
      intro entry member a inEntry
      rw [unfold]
      by_cases inStep : a ∈ stepAtoms M sa.1 sa.2
      · rw [earlierAtoms_append_of_mem _ _ inStep]
        rcases List.mem_cons.mp member with same | inRest
        · rw [same, start]
        · exfalso
          have restSubset := chain_states_subset M rest (sa.1 \ sa.2) split.2
            (fun sb mem => split.1 sb mem) entry inRest
          have inside := restSubset (subset entry (List.mem_cons_of_mem _ inRest) inEntry)
          exact (Finset.mem_sdiff.mp inside).2 ((memStep a).mp inStep)
      · rw [earlierAtoms_append_of_not_mem _ _ inStep, stepFinset]
        rcases List.mem_cons.mp member with same | inRest
        · rw [same] at inEntry
          exact absurd ((memStep a).mpr inEntry) inStep
        · have tail := tally_earlierAtoms M rest (sa.1 \ sa.2) split.2
            (fun sb mem => split.1 sb mem)
            (fun sb mem => subset sb (List.mem_cons_of_mem _ mem))
            (fun sb mem => certificate sb (List.mem_cons_of_mem _ mem)) entry inRest a inEntry
          rw [← tail, ← Finset.union_assoc]
          congr 1
          have piece := subset sa List.mem_cons_self
          ext y
          simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, true_and, not_and,
            not_not]
          rw [← start]
          constructor
          · rintro (outside | inPiece)
            · intro inside
              exact absurd inside outside
            · intro _
              exact inPiece
          · intro h
            by_cases inside : y ∈ sa.1
            · exact Or.inr (h inside)
            · exact Or.inl inside

/-- For a certified complete cutting started at `univ`: the atoms before an atom
of a step are those cut before the step and the earlier atoms of the step. -/
theorem tally_earlierAtoms_univ {M : RawIncidence} (tally : M.proposition1217Tally)
    (start : tally.start = Finset.univ)
    (peel : ∀ entry ∈ tally.steps, M.Section14FixedTopPeelStep entry.1 entry.2)
    {entry : Finset M.Atom × Finset M.Atom} (member : entry ∈ tally.steps) {a : M.Atom}
    (inEntry : a ∈ entry.2) :
    earlierAtoms (tallyAtoms M tally.steps) a =
      (Finset.univ \ entry.1) ∪ earlierAtoms (stepAtoms M entry.1 entry.2) a := by
  have key := tally_earlierAtoms M tally.steps Finset.univ tally.chain
    (fun sa mem => (tally.head sa mem).trans start) tally.piece_subset peel entry member a inEntry
  rwa [Finset.sdiff_self, Finset.empty_union] at key

/-- A certified singleton step lists its atom. -/
theorem stepAtoms_singleton (M : RawIncidence) {S : Finset M.Atom} {a : M.Atom}
    (certificate : M.Section14FixedTopPeelStep S {a}) : stepAtoms M S {a} = [a] := by
  obtain ⟨nodup, finset, _⟩ := stepAtoms_spec M certificate
  have length : (stepAtoms M S {a}).length = 1 := by
    rw [← List.toFinset_card_of_nodup nodup, finset, Finset.card_singleton]
  obtain ⟨b, hb⟩ := List.length_eq_one_iff.mp length
  have member : b ∈ (stepAtoms M S {a}).toFinset := by
    rw [hb]
    exact List.mem_toFinset.mpr (List.mem_singleton_self b)
  rw [finset] at member
  rw [hb, Finset.mem_singleton.mp member]

theorem earlierAtoms_pair_second {α : Type*} [DecidableEq α] {first second : α}
    (different : first ≠ second) : earlierAtoms [first, second] second = {first} := by
  have split : [first, second] = [first] ++ [second] := rfl
  rw [split, earlierAtoms_append_of_not_mem _ _ (by simpa only [List.mem_singleton] using
    different.symm), earlierAtoms_cons_self, Finset.union_empty]
  rfl

/-! ## The second atom of a `{33A}` pair -/

/-- A bond port of a piece faces its partner across a segment intact in the state. -/
theorem facing_of_pieceBond {M : RawIncidence} {S A : Finset M.Atom} {r : M.Port} {y : M.Atom}
    (bond : M.piecePortForm S A r = .bond) (sees : M.SeesAtom r y) :
    M.SegmentIntact S (M.portEdge r) ∧ y ∈ M.segmentAtoms (M.portEdge r) := by
  refine ⟨?_, M.mem_segmentAtoms_of_seesAtom sees⟩
  by_contra broken
  rw [M.piecePortForm_of_broken broken] at bond
  rcases M.portForm_of_broken broken with fixed | free
  · rw [fixed] at bond
    cases bond
  · rw [free] at bond
    cases bond

/-- **The cut degree drop is symmetric**: if cutting `m` lowers the degree of
`n` by exactly one, and `m` faces `n` across a segment intact in `S`, then
cutting `n` lowers the degree of `m` by exactly one. -/
theorem degreeIn_erase_symm {M : RawIncidence} (path : M.LinePathWellFormed)
    (acyclic : M.ParentAcyclic) (regular : M.IsRegular) {S : Finset M.Atom} {m n : M.Atom}
    (mS : m ∈ S) (nS : n ∈ S) (mn : m ≠ n) {r : M.Port} (ratom : M.portAtom r = m)
    (rintact : M.SegmentIntact S (M.portEdge r)) (nmem : n ∈ M.segmentAtoms (M.portEdge r))
    (drop : M.degreeIn (S.erase m) n + 1 = M.degreeIn S n) :
    M.degreeIn (S.erase n) m + 1 = M.degreeIn S m := by
  have lawN := M.degreeIn_add_card_newlyFixedPortsAt path regular (Finset.erase_subset m S)
    (Finset.mem_erase.mpr ⟨mn.symm, nS⟩)
  have cardN : (M.newlyFixedPortsAt S (S.erase m) n).card = 1 := by omega
  have lawM := M.degreeIn_add_card_newlyFixedPortsAt path regular (Finset.erase_subset n S)
    (Finset.mem_erase.mpr ⟨mn, mS⟩)
  obtain ⟨r', _, r'mem, _, _⟩ := M.exists_mem_newlyFixedPortsAt_of_live path regular
    (S := S) (T := S.erase n) ratom rintact nmem mn.symm (by simp)
  have pos : 1 ≤ (M.newlyFixedPortsAt S (S.erase n) m).card := Finset.card_pos.mpr ⟨r', r'mem⟩
  have toN : ∀ x ∈ M.newlyFixedPortsAt S (S.erase n) m,
      ∃ y ∈ M.newlyFixedPortsAt S (S.erase m) n,
        M.SameMaximalOvSegment (M.portEdge x) (M.portEdge y) := by
    intro x hx
    obtain ⟨hSx, _, hnx⟩ := M.mem_segmentAtoms_of_mem_newlyFixedPortsAt_erase hx
    have xatom := ((M.mem_newlyFixedPortsAt _ _ _ _).mp hx).1
    obtain ⟨s, satom, ssame⟩ := (M.mem_segmentAtoms _ _).mp hnx
    have sIntact : M.SegmentIntact S (M.portEdge s) := (M.segmentIntact_congr S ssame).mp hSx
    have mInS : m ∈ M.segmentAtoms (M.portEdge s) := by
      rw [← M.segmentAtoms_congr ssame, ← xatom]
      exact M.portAtom_mem_segmentAtoms x
    obtain ⟨y, _, ymem, ysame, _⟩ := M.exists_mem_newlyFixedPortsAt_of_live path regular
      (S := S) (T := S.erase m) satom sIntact mInS mn (by simp)
    exact ⟨y, ymem, M.sameMaximalOvSegment_trans ssame ysame⟩
  have le : (M.newlyFixedPortsAt S (S.erase n) m).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro p hp q hq
    obtain ⟨y1, y1mem, same1⟩ := toN p hp
    obtain ⟨y2, y2mem, same2⟩ := toN q hq
    have y12 : y1 = y2 := Finset.card_le_one.mp cardN.le y1 y1mem y2 y2mem
    rw [y12] at same1
    have hsame : M.SameMaximalOvSegment (M.portEdge p) (M.portEdge q) :=
      M.sameMaximalOvSegment_trans same1 (M.sameMaximalOvSegment_symm same2)
    obtain ⟨_, hTp, _⟩ := M.mem_segmentAtoms_of_mem_newlyFixedPortsAt_erase hp
    obtain ⟨_, hTq, _⟩ := M.mem_segmentAtoms_of_mem_newlyFixedPortsAt_erase hq
    rw [RawIncidence.mem_newlyFixedPortsAt] at hp hq
    obtain ⟨hpatom, _, hpfix⟩ := hp
    obtain ⟨hqatom, _, hqfix⟩ := hq
    have hatom : M.portAtom p = M.portAtom q := hpatom.trans hqatom.symm
    have hline : M.lineOfEdge (M.portEdge p) = M.lineOfEdge (M.portEdge q) :=
      M.lineOfEdge_eq_of_sameMaximalOvSegment hsame
    have hside : M.portSide p = M.portSide q := by
      cases hkind : M.atomKind (M.portAtom p) with
      | C =>
          by_contra hne
          cases hsp : M.portSide p with
          | bottom =>
              have hsq : M.portSide q = .top := by
                cases hsq' : M.portSide q with
                | bottom => exact absurd (hsp.trans hsq'.symm) hne
                | top => rfl
              exact M.not_both_sides_on_segment_of_cAtom path acyclic hatom hkind hsp hsq hsame
          | top =>
              have hsq : M.portSide q = .bottom := by
                cases hsq' : M.portSide q with
                | bottom => rfl
                | top => exact absurd (hsp.trans hsq'.symm) hne
              exact M.not_both_sides_on_segment_of_cAtom path acyclic hatom.symm (hatom ▸ hkind)
                hsq hsp (M.sameMaximalOvSegment_symm hsame)
      | O =>
          have hbot : ∀ x : M.Port, M.portAtom x = M.portAtom p →
              ¬ M.SegmentIntact (S.erase n) (M.portEdge x) →
              M.portForm (S.erase n) x = .nonemptyEnd .fixed → M.portSide x = .bottom := by
            intro x hxatom hxT hxfix
            cases hsx : M.portSide x with
            | bottom => rfl
            | top =>
                exfalso
                rw [M.portForm_of_broken_oAtom_top hxT (hxatom ▸ hkind) hsx] at hxfix
                exact EndStatus.noConfusion (EdgeForm.nonemptyEnd.inj hxfix)
          rw [hbot p rfl hTp hpfix, hbot q hatom.symm hTq hqfix]
    exact M.port_eq_of_same_atom_side_line path acyclic hatom hside hline
  omega

/-- **The second atom of a `{33A}` pair has degree 2 after the first is cut**, in
either peel order of the pair. -/
theorem thirtyThreeA_second_degreeIn {M : RawIncidence} (path : M.LinePathWellFormed)
    (acyclic : M.ParentAcyclic) (regular : M.IsRegular) {S A : Finset M.Atom}
    (shape : M.PieceIsThirtyThreeA S A) (subset : A ⊆ S) {first second : M.Atom}
    (different : first ≠ second) (pair : A = {first, second}) :
    M.degreeIn S first = 3 ∧ M.degreeIn (S.erase first) second = 2 := by
  obtain ⟨⟨m', n', _, pair', ⟨p, q, patom, qatom, pbond, qbond, psees, qsees⟩, degM, degN⟩,
    m, n, mn, pairW, two⟩ := shape
  have deg3 : ∀ x ∈ A, M.degreeIn S x = 3 := by
    intro x hx
    rw [← M.pieceDegree_eq_degreeIn path regular hx]
    have member : x ∈ ({m', n'} : Finset M.Atom) := pair' ▸ hx
    rcases Finset.mem_insert.mp member with same | same
    · rw [same]
      exact degM
    · rw [Finset.mem_singleton.mp same]
      exact degN
  have firstA : first ∈ A := by rw [pair]; exact Finset.mem_insert_self _ _
  have secondA : second ∈ A := by
    rw [pair]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  refine ⟨deg3 first firstA, ?_⟩
  have nSecond : M.degreeIn (S.erase m) n = 2 := by
    rw [← M.pieceDegree_eq_degreeIn path regular (Finset.mem_singleton_self n)]
    exact two.1
  have mA : m ∈ A := by rw [pairW]; exact Finset.mem_insert_self _ _
  have nA : n ∈ A := by rw [pairW]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  -- the two orders of the pair
  have orders : (first = m ∧ second = n) ∨ (first = n ∧ second = m) := by
    have f := firstA
    have g := secondA
    rw [pairW] at f g
    rcases Finset.mem_insert.mp f with f | f <;> rcases Finset.mem_insert.mp g with g | g
    · exact absurd (f.trans g.symm) different
    · exact Or.inl ⟨f, Finset.mem_singleton.mp g⟩
    · exact Or.inr ⟨Finset.mem_singleton.mp f, g⟩
    · exact absurd ((Finset.mem_singleton.mp f).trans (Finset.mem_singleton.mp g).symm) different
  rcases orders with ⟨hf, hs⟩ | ⟨hf, hs⟩
  · rw [hf, hs]
    exact nSecond
  · -- `first = n`, `second = m`: the symmetric drop
    rw [hf, hs]
    -- `m` faces `n` across a segment intact in `S`
    have pairs : (m' = m ∧ n' = n) ∨ (m' = n ∧ n' = m) := by
      have f : m' ∈ A := by rw [pair']; exact Finset.mem_insert_self _ _
      have g : n' ∈ A := by rw [pair']; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      rw [pairW] at f g
      have mn' : m' ≠ n' := by
        intro same
        have card := congrArg Finset.card (pair'.symm.trans pairW)
        rw [same, Finset.insert_eq_of_mem (Finset.mem_singleton_self _), Finset.card_singleton,
          Finset.card_pair mn] at card
        exact absurd card (by norm_num)
      rcases Finset.mem_insert.mp f with f | f <;> rcases Finset.mem_insert.mp g with g | g
      · exact absurd (f.trans g.symm) mn'
      · exact Or.inl ⟨f, Finset.mem_singleton.mp g⟩
      · exact Or.inr ⟨Finset.mem_singleton.mp f, g⟩
      · exact absurd ((Finset.mem_singleton.mp f).trans (Finset.mem_singleton.mp g).symm) mn'
    have facing : ∃ r : M.Port, M.portAtom r = m ∧ M.SegmentIntact S (M.portEdge r) ∧
        n ∈ M.segmentAtoms (M.portEdge r) := by
      rcases pairs with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨p, patom.trans h1, facing_of_pieceBond pbond (h2 ▸ psees)⟩
      · exact ⟨q, qatom.trans h2, facing_of_pieceBond qbond (h1 ▸ qsees)⟩
    obtain ⟨r, ratom, rintact, nmem⟩ := facing
    have symm := degreeIn_erase_symm path acyclic regular (subset mA) (subset nA) mn ratom rintact
      nmem (by rw [nSecond, deg3 n nA])
    have three := deg3 m mA
    omega

end

end Boltzmann.Molecule.Section14FixedTopSpineLeafKinds
