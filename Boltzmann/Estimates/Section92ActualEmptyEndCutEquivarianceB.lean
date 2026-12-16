module

public import Boltzmann.Molecule.MixedFixedRootCompositionStatement
public import Boltzmann.Molecule.ActualDeletedFreeCutEdges
public import Boltzmann.Molecule.ActualTopCCopiedAnchor
public import Boltzmann.Estimates.ActualFreeOriginalPositionTube

/-!
# The general cut copies the empty-end coordinates (B chain)

Locked arXiv:2408.07818v3: Definition 8.3 (cutting; empty ends are free,
printed p. 68), Definition 8.12 (the variables of the cut molecules and the
copied fixed ends, pp. 71–72), Proposition 8.14 (p. 73), Proposition 9.2(3)
(p. 77).

`substEmptyB M s ζ` replaces the phase of every empty end of `M` in the raw
state `s` by the value of `ζ` and keeps every other phase and every clock.

## What is proved

For a cut `generalCutOutputData data wf S` (free output `F`, fixed output `B`):

* `freeEmptyImageB data wf S e empty`: the image in `F` of an empty end `e` of
  `data` (the inverse of the existing original-STAR decoder
  `ActualDeletedFreeCutEdges.freeCutEmptyOriginalEquiv` on empty ends);
  `freeEmptyImageB_emptyEnd`, and `originalFreeEdge_freeEmptyImageB`: the
  reader `ActualFreeOriginalPositionTube.originalFreeEdge` (used by the build
  prefix readers) sends it back to `e`.
* `copiedBoundary_substEmptyB`: `copiedBoundary data wf S full d
  (substEmptyB F s ζ) = copiedBoundary data wf S full d s` (no new fixed copy
  reads an empty end: its anchor is an original bond,
  `generalCutAnchorFreeStar_ne_emptyEnd`). The private
  `ActualNativeFreeSpine.copied` has literally the same body; it is handled at
  the level of its kernels in `Section92ActualEmptyEndStepEquivarianceB`.
  The C copies: `copiedParameters_substEmptyB`, `copiedBottom_substEmptyB`
  (`ActualNormalCNativeState`), `copiedTop_substEmptyB`
  (`ActualTopCCopiedAnchor`).
* `recoverOriginalCutPair_substEmptyB_empty`: for an empty end `e` of `data`,
  `(recoverOriginalCutPair data wf S d (substEmptyB F s ζ, c)).1 e =
  ζ (freeEmptyImageB data wf S e empty)`;
  `recoverOriginalCutPair_substEmptyB_of_ne`: every other edge keeps its value
  at `(s, c)`; the clocks are unchanged (`recoverOriginalCutPair_snd`).
* `recoverOriginalCutPair_substEmptyB`: the global form
  `recoverOriginalCutPair data wf S d (substEmptyB F s ζ, c) =
  substEmptyB data.incidence (recoverOriginalCutPair data wf S d (s, c)) ζ'`
  whenever `EmptyMatchB data wf S ζ ζ'` (`ζ' e = ζ (freeEmptyImageB e _)` on
  the empty ends of `data`); `emptyMatchB_originalFreeEdge` gives the matching
  `ζ = ζ' ∘ originalFreeEdge`, and
  `recoverOriginalCutPair_substEmptyB_originalFreeEdge` is that instance.
* `freeReader_substEmptyB`: the forward cut reader
  `ActualNativeKeptFreeReadback.freeReader` commutes in the same way:
  `freeReader (substEmptyB data.incidence x ζ') =
  substEmptyB F (freeReader x) (ζ' ∘ originalFreeEdge)`.
* `measurable_substEmptyB`, `measurable_substEmptyB_prod` (joint in the state
  and the substituted values).

## Subsets of empty ends and the generic pair

* `substSetB M p s ζ` substitutes on the edges satisfying `p` (a set of empty
  ends, `p := (· ∈ E)`); `substSetB_eq_substEmptyB` reduces it to
  `substEmptyB`; `measurable_substSetB`.
* `OnlyEmptyB M g`: `g` changes only empty-end phases (every other phase and
  every clock kept).
* `EmptyPairB data wf S g h`: `g` on free-output states and `h` on states of
  `data`, both `OnlyEmptyB`, and `h` puts at every empty end of `data` what `g`
  puts at its free image whenever the two states copy each other there.
  Instances: `emptyPairB_substEmptyB` (from `EmptyMatchB`), `emptyPairB_substSetB`
  and `emptyPairB_substSetB_originalFreeEdge` (a set `p` of empty ends of
  `data` and its `originalFreeEdge`-preimage).
  Consequences: `EmptyPairB.recover`
  (`recoverOriginalCutPair data wf S d (g s, c) = h (recoverOriginalCutPair data wf S d (s, c))`),
  `EmptyPairB.copiedBoundary` (`copiedBoundary data wf S full d (g s) = copiedBoundary data wf S full d s`),
  `EmptyPairB.freeReader` (`freeReader data wf S d (h x) = g (freeReader data wf S d x)`),
  `EmptyPairB.left_apply_of_ne` (a nonempty coordinate is not changed).

## Nonclaims

No measure, kernel or source identity is stated here (see
`Section92ActualEmptyEndStepEquivarianceB`). Nothing is claimed for coordinates
other than the empty ends.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.Section92ActualEmptyEndCutEquivarianceB

open MeasureTheory Boltzmann.Molecule
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutOutputCarriers MoleculeData.GeneralCutOutputVolume
open MoleculeData.GeneralCutAnchorFree MoleculeData.GeneralCutAnchoredIntegral
open MoleculeData.GeneralCutOrderedCoordinates MoleculeData.GeneralCutOutputFactors
open RawIncidence.OvSegment.GeneralCutPhaseEmbedding RawIncidence.OvSegment.GeneralCutPhaseReader
open RawIncidence.OvSegment.GeneralCutStarData RawIncidence.OvSegment.GeneralCutFixedData
open RawIncidence.OvSegment.GeneralCutAnchors RawIncidence.OvSegment.AffectedSegmentPorts
open RawIncidence.OvSegment.GeneralCutOriginalFactors RawIncidence.OvSegment.GeneralCutLinePath
open GeneralCutRawStateRecovery MixedFixedRootComposition

noncomputable section

/-! ## The substitution -/

/-- **The substitution of the empty-end coordinates** of a raw state of `M`:
the phase of every empty end is replaced by the value of `ζ`; every other
phase and every clock is kept. -/
@[reducible] def substEmptyB {d : ℕ} (M : RawIncidence)
    (s : Definition73AllEdgeRealAssociatedVariables d M) (ζ : M.Edge → PhasePoint d) :
    Definition73AllEdgeRealAssociatedVariables d M :=
  (fun e => if M.edgeForm e = .emptyEnd then ζ e else s.1 e, s.2)

@[simp] theorem substEmptyB_snd {d : ℕ} (M : RawIncidence)
    (s : Definition73AllEdgeRealAssociatedVariables d M) (ζ : M.Edge → PhasePoint d) :
    (substEmptyB M s ζ).2 = s.2 := rfl

theorem substEmptyB_fst_of_empty {d : ℕ} (M : RawIncidence)
    (s : Definition73AllEdgeRealAssociatedVariables d M) (ζ : M.Edge → PhasePoint d)
    {e : M.Edge} (empty : M.edgeForm e = .emptyEnd) :
    (substEmptyB M s ζ).1 e = ζ e := ite_eq_left empty

theorem substEmptyB_fst_of_ne {d : ℕ} (M : RawIncidence)
    (s : Definition73AllEdgeRealAssociatedVariables d M) (ζ : M.Edge → PhasePoint d)
    {e : M.Edge} (nonempty : M.edgeForm e ≠ .emptyEnd) :
    (substEmptyB M s ζ).1 e = s.1 e := ite_eq_right nonempty

/-- Substituting the values of the state itself changes nothing. -/
theorem substEmptyB_self {d : ℕ} (M : RawIncidence)
    (s : Definition73AllEdgeRealAssociatedVariables d M) :
    substEmptyB M s s.1 = s := by
  refine Prod.ext (funext fun e => ?_) rfl
  by_cases empty : M.edgeForm e = .emptyEnd
  · exact ite_eq_left empty
  · exact ite_eq_right empty

/-- Two substitutions: the second one wins. -/
theorem substEmptyB_substEmptyB {d : ℕ} (M : RawIncidence)
    (s : Definition73AllEdgeRealAssociatedVariables d M) (ζ ζ₂ : M.Edge → PhasePoint d) :
    substEmptyB M (substEmptyB M s ζ) ζ₂ = substEmptyB M s ζ₂ := by
  refine Prod.ext (funext fun e => ?_) rfl
  by_cases empty : M.edgeForm e = .emptyEnd
  · exact (ite_eq_left empty).trans (ite_eq_left empty).symm
  · exact (ite_eq_right empty).trans ((ite_eq_right empty).trans (ite_eq_right empty).symm)

/-- Joint measurability in the state and the substituted values. -/
theorem measurable_substEmptyB_prod {d : ℕ} (M : RawIncidence) :
    Measurable (fun p : Definition73AllEdgeRealAssociatedVariables d M × (M.Edge → PhasePoint d) =>
      substEmptyB M p.1 p.2) := by
  refine Measurable.prodMk (Measurable.of_eval fun e => ?_) measurable_fst.snd
  by_cases empty : M.edgeForm e = .emptyEnd
  · have read : (fun p : Definition73AllEdgeRealAssociatedVariables d M × (M.Edge → PhasePoint d) =>
        if M.edgeForm e = .emptyEnd then p.2 e else p.1.1 e) = fun p => p.2 e :=
      funext fun _ => ite_eq_left empty
    change Measurable (fun p : Definition73AllEdgeRealAssociatedVariables d M ×
      (M.Edge → PhasePoint d) => if M.edgeForm e = .emptyEnd then p.2 e else p.1.1 e)
    rw [read]
    exact (measurable_pi_apply e).comp measurable_snd
  · have read : (fun p : Definition73AllEdgeRealAssociatedVariables d M × (M.Edge → PhasePoint d) =>
        if M.edgeForm e = .emptyEnd then p.2 e else p.1.1 e) = fun p => p.1.1 e :=
      funext fun _ => ite_eq_right empty
    change Measurable (fun p : Definition73AllEdgeRealAssociatedVariables d M ×
      (M.Edge → PhasePoint d) => if M.edgeForm e = .emptyEnd then p.2 e else p.1.1 e)
    rw [read]
    exact (measurable_pi_apply e).comp measurable_fst.fst

/-- Measurability in the state, for fixed substituted values. -/
theorem measurable_substEmptyB {d : ℕ} (M : RawIncidence) (ζ : M.Edge → PhasePoint d) :
    Measurable (fun s : Definition73AllEdgeRealAssociatedVariables d M => substEmptyB M s ζ) :=
  (measurable_substEmptyB_prod M).comp (measurable_id.prodMk measurable_const)

/-! ## Substitutions changing only empty ends -/

/-- **`g` changes only empty-end phases**: every other phase and every clock
of `g s` is that of `s`. -/
def OnlyEmptyB {d : ℕ} (M : RawIncidence)
    (g : Definition73AllEdgeRealAssociatedVariables d M →
      Definition73AllEdgeRealAssociatedVariables d M) : Prop :=
  ∀ s, (∀ e, M.edgeForm e ≠ .emptyEnd → (g s).1 e = s.1 e) ∧ (g s).2 = s.2

theorem onlyEmptyB_substEmptyB {d : ℕ} (M : RawIncidence) (ζ : M.Edge → PhasePoint d) :
    OnlyEmptyB M (fun s => substEmptyB M s ζ) :=
  fun _ => ⟨fun _ nonempty => ite_eq_right nonempty, rfl⟩

/-- **Substitution on the edges satisfying `p`** (used with `p` a set of
empty ends; `p := (· ∈ E)` for a set `E`). -/
@[reducible] def substSetB {d : ℕ} (M : RawIncidence) (p : M.Edge → Prop) [DecidablePred p]
    (s : Definition73AllEdgeRealAssociatedVariables d M) (ζ : M.Edge → PhasePoint d) :
    Definition73AllEdgeRealAssociatedVariables d M :=
  (fun e => if p e then ζ e else s.1 e, s.2)

theorem onlyEmptyB_substSetB {d : ℕ} (M : RawIncidence) (p : M.Edge → Prop) [DecidablePred p]
    (onEmpty : ∀ e, p e → M.edgeForm e = .emptyEnd) (ζ : M.Edge → PhasePoint d) :
    OnlyEmptyB M (fun s => substSetB M p s ζ) :=
  fun _ => ⟨fun e nonempty => ite_eq_right fun pe => nonempty (onEmpty e pe), rfl⟩

/-- A substitution on a set of empty ends is a substitution of all empty
ends, with the unsubstituted empty ends keeping their values. -/
theorem substSetB_eq_substEmptyB {d : ℕ} (M : RawIncidence) (p : M.Edge → Prop)
    [DecidablePred p] (onEmpty : ∀ e, p e → M.edgeForm e = .emptyEnd)
    (s : Definition73AllEdgeRealAssociatedVariables d M) (ζ : M.Edge → PhasePoint d) :
    substSetB M p s ζ = substEmptyB M s (fun e => if p e then ζ e else s.1 e) := by
  refine Prod.ext (funext fun e => ?_) rfl
  by_cases empty : M.edgeForm e = .emptyEnd
  · exact (ite_eq_left empty).symm
  · have notP : ¬ p e := fun pe => empty (onEmpty e pe)
    exact (ite_eq_right notP).trans (ite_eq_right empty).symm

theorem measurable_substSetB {d : ℕ} (M : RawIncidence) (p : M.Edge → Prop) [DecidablePred p]
    (ζ : M.Edge → PhasePoint d) :
    Measurable (fun s : Definition73AllEdgeRealAssociatedVariables d M => substSetB M p s ζ) := by
  refine Measurable.prodMk (Measurable.of_eval fun e => ?_) measurable_snd
  by_cases pe : p e
  · have read : (fun s : Definition73AllEdgeRealAssociatedVariables d M =>
        if p e then ζ e else s.1 e) = fun _ => ζ e := funext fun _ => ite_eq_left pe
    change Measurable (fun s : Definition73AllEdgeRealAssociatedVariables d M =>
      if p e then ζ e else s.1 e)
    rw [read]
    exact measurable_const
  · have read : (fun s : Definition73AllEdgeRealAssociatedVariables d M =>
        if p e then ζ e else s.1 e) = fun s => s.1 e := funext fun _ => ite_eq_right pe
    change Measurable (fun s : Definition73AllEdgeRealAssociatedVariables d M =>
      if p e then ζ e else s.1 e)
    rw [read]
    exact (measurable_pi_apply e).comp measurable_fst

/-! ## The empty ends of a cut -/

section Cut

variable (data : MoleculeData) (wf : data.WellFormed) (S : Finset data.incidence.Atom)

/-- **The image in the free output of an empty end of `data`**: the inverse,
on empty ends, of the existing original-STAR decoder of the free output. -/
def freeEmptyImageB (e : data.incidence.Edge) (empty : data.incidence.edgeForm e = .emptyEnd) :
    (generalCutOutputData data wf S true).incidence.Edge :=
  ((ActualDeletedFreeCutEdges.freeCutEmptyOriginalEquiv data wf S).symm ⟨e, empty⟩).val

theorem freeEmptyImageB_emptyEnd (e : data.incidence.Edge)
    (empty : data.incidence.edgeForm e = .emptyEnd) :
    (generalCutOutputData data wf S true).incidence.edgeForm (freeEmptyImageB data wf S e empty) =
      .emptyEnd :=
  ((ActualDeletedFreeCutEdges.freeCutEmptyOriginalEquiv data wf S).symm ⟨e, empty⟩).property

/-- The original-STAR decoder reads the image back. -/
theorem freeEmptyImageB_decode (e : data.incidence.Edge)
    (empty : data.incidence.edgeForm e = .emptyEnd)
    (star : freeEmptyImageB data wf S e empty ∈
      (generalCutOutputData data wf S true).incidence.starEdges) :
    (generalCutOutputOriginalStarSumEquiv data wf S
      (Sum.inl ⟨freeEmptyImageB data wf S e empty, star⟩)).val = e :=
  congrArg Subtype.val
    ((ActualDeletedFreeCutEdges.freeCutEmptyOriginalEquiv data wf S).apply_symm_apply ⟨e, empty⟩)

/-- The full-free STAR reader of the build prefixes sends the image back. -/
theorem originalFreeEdge_freeEmptyImageB (full : data.IsFull) (e : data.incidence.Edge)
    (empty : data.incidence.edgeForm e = .emptyEnd) :
    ActualFreeOriginalPositionTube.originalFreeEdge data wf S full
      (freeEmptyImageB data wf S e empty) = e :=
  congrArg Subtype.val
    ((ActualDeletedFreeCutEdges.freeCutEmptyOriginalEquiv data wf S).apply_symm_apply ⟨e, empty⟩)

/-- An empty end of the free output reads an empty end of `data`. -/
theorem originalFreeEdge_emptyEnd_iff (full : data.IsFull)
    (f : (generalCutOutputData data wf S true).incidence.Edge) :
    data.incidence.edgeForm (ActualFreeOriginalPositionTube.originalFreeEdge data wf S full f) =
        .emptyEnd ↔
      (generalCutOutputData data wf S true).incidence.edgeForm f = .emptyEnd :=
  (GeneralCutStarEmptyPreservation.generalCutOutputOriginalStarSumEquiv_emptyEnd_iff data wf S
    (Sum.inl ((definition73FullStarEdgeEquiv
      (ActualGeneralFreeFullness.generalCutOutput_free_isFull data wf S full)).symm f))).symm

/-- The whole-cut coordinate retained for an original edge is empty exactly
when the original edge is. -/
theorem originalEdgeInCut_emptyEnd_iff (e : data.incidence.Edge) :
    (generalCutIncidence wf.linePathWellFormed wf.parentAcyclic S).edgeForm
        (originalEdgeInCut wf.linePathWellFormed wf.parentAcyclic S e) = .emptyEnd ↔
      data.incidence.edgeForm e = .emptyEnd := by
  by_cases star : e ∈ data.incidence.starEdges
  · have read := originalEdgeInCut_star wf.linePathWellFormed wf.parentAcyclic S ⟨e, star⟩
    change originalEdgeInCut wf.linePathWellFormed wf.parentAcyclic S e = _ at read
    rw [read]
    have iff := GeneralCutStarEmptyPreservation.generalCutStarEdgeEquiv_emptyEnd_iff
      wf.linePathWellFormed wf.parentAcyclic S
      ((generalCutStarEdgeEquiv wf.linePathWellFormed wf.parentAcyclic S).symm ⟨e, star⟩)
    rw [Equiv.apply_symm_apply] at iff
    exact iff
  · have fixed : e ∈ data.incidence.fixedEndEdges :=
      (data.incidence.not_mem_starEdges_iff_mem_fixedEndEdges e).mp star
    have read := originalEdgeInCut_fixed wf.linePathWellFormed wf.parentAcyclic S ⟨e, fixed⟩
    change originalEdgeInCut wf.linePathWellFormed wf.parentAcyclic S e = _ at read
    rw [read]
    have cutFixed := ((generalCutFixedEdgeEquiv wf.linePathWellFormed wf.parentAcyclic S).symm
      (Sum.inl ⟨e, fixed⟩)).property
    rw [RawIncidence.mem_fixedEndEdges] at cutFixed fixed
    rw [cutFixed, fixed]

/-- The whole-cut coordinate retained for an empty end of `data` is the free
edge `freeEmptyImageB`. -/
theorem originalEdgeInCut_freeEmptyImageB (e : data.incidence.Edge)
    (empty : data.incidence.edgeForm e = .emptyEnd) :
    originalEdgeInCut wf.linePathWellFormed wf.parentAcyclic S e =
      (generalCutOutputEdgeEquiv data wf S true (freeEmptyImageB data wf S e empty)).val := by
  have freeStar : freeEmptyImageB data wf S e empty ∈
      (generalCutOutputData data wf S true).incidence.starEdges :=
    ((generalCutOutputData data wf S true).incidence.mem_starEdges _).mpr
      (Or.inr (Or.inr (freeEmptyImageB_emptyEnd data wf S e empty)))
  have star : e ∈ data.incidence.starEdges :=
    (data.incidence.mem_starEdges e).mpr (Or.inr (Or.inr empty))
  have read := originalEdgeInCut_star wf.linePathWellFormed wf.parentAcyclic S ⟨e, star⟩
  change originalEdgeInCut wf.linePathWellFormed wf.parentAcyclic S e = _ at read
  rw [read]
  have label : (⟨e, star⟩ : Definition73StarEdge data.incidence) =
      generalCutStarEdgeEquiv wf.linePathWellFormed wf.parentAcyclic S
        (generalCutOutputStarSumEquiv data wf S
          (Sum.inl ⟨freeEmptyImageB data wf S e empty, freeStar⟩)) :=
    Subtype.ext (freeEmptyImageB_decode data wf S e empty freeStar).symm
  rw [label, Equiv.symm_apply_apply, generalCutOutputStarSumEquiv_inl_val]

/-! ## The copied boundary does not read an empty end -/

/-- The free anchor of every new fixed copy is an original bond, hence not
an empty end. -/
theorem generalCutAnchorFreeStar_ne_emptyEnd
    (edgeClass : AffectedOriginalClass wf.linePathWellFormed S) :
    (generalCutOutputData data wf S true).incidence.edgeForm
      (generalCutAnchorFreeStar data wf S edgeClass).val ≠ .emptyEnd := by
  have bond := (affectedAnchorBond wf.linePathWellFormed wf.parentAcyclic S edgeClass).val.property
  exact (GeneralCutStarEmptyPreservation.generalCutOutputOriginalStarSumEquiv_ne_emptyEnd_iff
    data wf S (Sum.inl (generalCutAnchorFreeStar data wf S edgeClass))).mpr (by
      rw [generalCutAnchorFreeStar_original_label, bond]
      exact fun impossible => by cases impossible)

theorem generalCutFixedPhaseFromFree_substEmptyB {d : ℕ}
    (originalFixed : Definition73FixedPhaseConfiguration d data.incidence)
    (s : Definition73AllEdgeRealAssociatedVariables d (generalCutOutputData data wf S true).incidence)
    (ζ : (generalCutOutputData data wf S true).incidence.Edge → PhasePoint d) :
    generalCutFixedPhaseFromFree data wf S d originalFixed
        (definition73RestrictStarPhase d _ (substEmptyB _ s ζ).1) =
      generalCutFixedPhaseFromFree data wf S d originalFixed
        (definition73RestrictStarPhase d _ s.1) := by
  funext edge
  unfold generalCutFixedPhaseFromFree
  cases generalCutFixedEdgeEquiv wf.linePathWellFormed wf.parentAcyclic S edge with
  | inl original => rfl
  | inr block => exact ite_eq_right (generalCutAnchorFreeStar_ne_emptyEnd data wf S block.1)

/-- **The copied boundary does not read the empty ends of the free state.** -/
theorem copiedBoundary_substEmptyB (full : data.IsFull) {d : ℕ}
    (s : Definition73AllEdgeRealAssociatedVariables d (generalCutOutputData data wf S true).incidence)
    (ζ : (generalCutOutputData data wf S true).incidence.Edge → PhasePoint d) :
    copiedBoundary data wf S full d (substEmptyB _ s ζ) = copiedBoundary data wf S full d s := by
  change generalCutOutputFixedParameters data wf S d false
      (generalCutFixedPhaseFromFree data wf S d
        (ReviewerP814MixedTwoNativeInsertion.full_original_fixed data full d)
        (definition73RestrictStarPhase d _ (substEmptyB _ s ζ).1)) =
    generalCutOutputFixedParameters data wf S d false
      (generalCutFixedPhaseFromFree data wf S d
        (ReviewerP814MixedTwoNativeInsertion.full_original_fixed data full d)
        (definition73RestrictStarPhase d _ s.1))
  rw [generalCutFixedPhaseFromFree_substEmptyB]

/-! ## Recovery copies the empty ends -/

/-- The literal reading of `recoverOriginalCutPair` on an original edge. -/
theorem recoverOriginalCutPair_fst_apply {d : ℕ}
    (pair : Definition73AllEdgeRealAssociatedVariables d
        (generalCutOutputData data wf S true).incidence ×
      Definition73AllEdgeRealAssociatedVariables d
        (generalCutOutputData data wf S false).incidence)
    (e : data.incidence.Edge) :
    (recoverOriginalCutPair data wf S d pair).1 e =
      Sum.elim pair.1.1 pair.2.1 ((generalCutOutputEdgeSumEquiv data wf S).symm
        (originalEdgeInCut wf.linePathWellFormed wf.parentAcyclic S e)) := rfl

/-- The clocks of `recoverOriginalCutPair`. -/
theorem recoverOriginalCutPair_snd {d : ℕ}
    (pair : Definition73AllEdgeRealAssociatedVariables d
        (generalCutOutputData data wf S true).incidence ×
      Definition73AllEdgeRealAssociatedVariables d
        (generalCutOutputData data wf S false).incidence) :
    (recoverOriginalCutPair data wf S d pair).2 =
      fun atom => Sum.elim pair.1.2 pair.2.2 ((generalCutOutputAtomSumEquiv data wf S).symm atom) :=
  rfl

/-- **An empty end of `data` reads the substituted value of its free image.** -/
theorem recoverOriginalCutPair_substEmptyB_empty {d : ℕ}
    (s : Definition73AllEdgeRealAssociatedVariables d (generalCutOutputData data wf S true).incidence)
    (c : Definition73AllEdgeRealAssociatedVariables d (generalCutOutputData data wf S false).incidence)
    (ζ : (generalCutOutputData data wf S true).incidence.Edge → PhasePoint d)
    (e : data.incidence.Edge) (empty : data.incidence.edgeForm e = .emptyEnd) :
    (recoverOriginalCutPair data wf S d (substEmptyB _ s ζ, c)).1 e =
      ζ (freeEmptyImageB data wf S e empty) := by
  rw [recoverOriginalCutPair_fst_apply, originalEdgeInCut_freeEmptyImageB data wf S e empty,
    ← generalCutOutputEdgeSumEquiv_inl, Equiv.symm_apply_apply, Sum.elim_inl]
  exact ite_eq_left (freeEmptyImageB_emptyEnd data wf S e empty)

/-- **Every other edge of `data` keeps its value.** -/
theorem recoverOriginalCutPair_substEmptyB_of_ne {d : ℕ}
    (s : Definition73AllEdgeRealAssociatedVariables d (generalCutOutputData data wf S true).incidence)
    (c : Definition73AllEdgeRealAssociatedVariables d (generalCutOutputData data wf S false).incidence)
    (ζ : (generalCutOutputData data wf S true).incidence.Edge → PhasePoint d)
    (e : data.incidence.Edge) (nonempty : data.incidence.edgeForm e ≠ .emptyEnd) :
    (recoverOriginalCutPair data wf S d (substEmptyB _ s ζ, c)).1 e =
      (recoverOriginalCutPair data wf S d (s, c)).1 e := by
  rw [recoverOriginalCutPair_fst_apply, recoverOriginalCutPair_fst_apply]
  have cutNonempty := mt (originalEdgeInCut_emptyEnd_iff data wf S e).mp nonempty
  cases split : (generalCutOutputEdgeSumEquiv data wf S).symm
      (originalEdgeInCut wf.linePathWellFormed wf.parentAcyclic S e) with
  | inl f =>
      simp only [Sum.elim_inl]
      apply ite_eq_right
      intro fEmpty
      apply cutNonempty
      have whole := congrArg (generalCutOutputEdgeSumEquiv data wf S) split
      rw [Equiv.apply_symm_apply, generalCutOutputEdgeSumEquiv_inl] at whole
      rw [whole]
      exact (generalCutOutputEdgeEquiv_edgeForm data wf S true f).trans fEmpty
  | inr g => rfl

/-- Matching of substituted values: `ζ'` on the empty ends of `data`, `ζ` on
their images in the free output. -/
def EmptyMatchB {d : ℕ} (ζ : (generalCutOutputData data wf S true).incidence.Edge → PhasePoint d)
    (ζ' : data.incidence.Edge → PhasePoint d) : Prop :=
  ∀ (e : data.incidence.Edge) (empty : data.incidence.edgeForm e = .emptyEnd),
    ζ' e = ζ (freeEmptyImageB data wf S e empty)

/-- The matching through the full-free STAR reader of the build prefixes. -/
theorem emptyMatchB_originalFreeEdge (full : data.IsFull) {d : ℕ}
    (ζ' : data.incidence.Edge → PhasePoint d) :
    EmptyMatchB data wf S
      (fun f => ζ' (ActualFreeOriginalPositionTube.originalFreeEdge data wf S full f)) ζ' := by
  intro e empty
  change ζ' e = ζ' (ActualFreeOriginalPositionTube.originalFreeEdge data wf S full
    (freeEmptyImageB data wf S e empty))
  rw [originalFreeEdge_freeEmptyImageB]

/-- **Recovery commutes with the substitution of the empty ends.** -/
theorem recoverOriginalCutPair_substEmptyB {d : ℕ}
    (s : Definition73AllEdgeRealAssociatedVariables d (generalCutOutputData data wf S true).incidence)
    (c : Definition73AllEdgeRealAssociatedVariables d (generalCutOutputData data wf S false).incidence)
    {ζ : (generalCutOutputData data wf S true).incidence.Edge → PhasePoint d}
    {ζ' : data.incidence.Edge → PhasePoint d} (matched : EmptyMatchB data wf S ζ ζ') :
    recoverOriginalCutPair data wf S d (substEmptyB _ s ζ, c) =
      substEmptyB data.incidence (recoverOriginalCutPair data wf S d (s, c)) ζ' := by
  refine Prod.ext (funext fun e => ?_) rfl
  by_cases empty : data.incidence.edgeForm e = .emptyEnd
  · rw [recoverOriginalCutPair_substEmptyB_empty data wf S s c ζ e empty, ← matched e empty]
    exact (ite_eq_left empty).symm
  · rw [recoverOriginalCutPair_substEmptyB_of_ne data wf S s c ζ e empty]
    exact (ite_eq_right empty).symm

/-- The instance with the full-free STAR reader. -/
theorem recoverOriginalCutPair_substEmptyB_originalFreeEdge (full : data.IsFull) {d : ℕ}
    (s : Definition73AllEdgeRealAssociatedVariables d (generalCutOutputData data wf S true).incidence)
    (c : Definition73AllEdgeRealAssociatedVariables d (generalCutOutputData data wf S false).incidence)
    (ζ' : data.incidence.Edge → PhasePoint d) :
    recoverOriginalCutPair data wf S d
        (substEmptyB _ s (fun f => ζ' (ActualFreeOriginalPositionTube.originalFreeEdge data wf S full f)),
          c) =
      substEmptyB data.incidence (recoverOriginalCutPair data wf S d (s, c)) ζ' :=
  recoverOriginalCutPair_substEmptyB data wf S s c (emptyMatchB_originalFreeEdge data wf S full ζ')

/-! ## The forward cut reader copies the empty ends -/

/-- The free reader keeps the phase of the original STAR edge of every free
edge (the public form of a private readback of `ActualFreeOriginalPositionTube`). -/
theorem freeReader_phase_originalFreeEdge (full : data.IsFull) {d : ℕ}
    (x : Definition73AllEdgeRealAssociatedVariables d data.incidence)
    (f : (generalCutOutputData data wf S true).incidence.Edge) :
    (ActualNativeKeptFreeReadback.freeReader data wf S d x).1 f =
      x.1 (ActualFreeOriginalPositionTube.originalFreeEdge data wf S full f) := by
  let star : Definition73StarEdge (generalCutOutputData data wf S true).incidence :=
    (definition73FullStarEdgeEquiv
      (ActualGeneralFreeFullness.generalCutOutput_free_isFull data wf S full)).symm f
  have star_val : star.val = f := rfl
  have read := generalCutPhaseReader_star wf.linePathWellFormed wf.parentAcyclic S d x.1
    (generalCutOutputStarSumEquiv data wf S (Sum.inl star))
  change (generalCutPhaseReader wf.linePathWellFormed wf.parentAcyclic S d x.1)
      (generalCutOutputEdgeEquiv data wf S true f).val =
    x.1 (generalCutOutputOriginalStarSumEquiv data wf S (Sum.inl star)).val
  rw [generalCutOutputStarSumEquiv_inl_val, star_val] at read
  exact read

/-- **The forward reader commutes with the substitution of the empty ends.** -/
theorem freeReader_substEmptyB (full : data.IsFull) {d : ℕ}
    (x : Definition73AllEdgeRealAssociatedVariables d data.incidence)
    (ζ' : data.incidence.Edge → PhasePoint d) :
    ActualNativeKeptFreeReadback.freeReader data wf S d (substEmptyB data.incidence x ζ') =
      substEmptyB _ (ActualNativeKeptFreeReadback.freeReader data wf S d x)
        (fun f => ζ' (ActualFreeOriginalPositionTube.originalFreeEdge data wf S full f)) := by
  refine Prod.ext (funext fun f => ?_) rfl
  rw [freeReader_phase_originalFreeEdge data wf S full]
  by_cases empty : (generalCutOutputData data wf S true).incidence.edgeForm f = .emptyEnd
  · rw [substEmptyB_fst_of_empty _ _ _ ((originalFreeEdge_emptyEnd_iff data wf S full f).mpr empty),
      substEmptyB_fst_of_empty _ _ _ empty]
  · rw [substEmptyB_fst_of_ne _ _ _ (mt (originalFreeEdge_emptyEnd_iff data wf S full f).mp empty),
      substEmptyB_fst_of_ne _ _ _ empty, freeReader_phase_originalFreeEdge data wf S full]

/-! ## Generic empty-end substitution pairs -/

/-- An empty end of `data` reads the free state at its image. -/
theorem recoverOriginalCutPair_fst_of_empty {d : ℕ}
    (pair : Definition73AllEdgeRealAssociatedVariables d
        (generalCutOutputData data wf S true).incidence ×
      Definition73AllEdgeRealAssociatedVariables d
        (generalCutOutputData data wf S false).incidence)
    (e : data.incidence.Edge) (empty : data.incidence.edgeForm e = .emptyEnd) :
    (recoverOriginalCutPair data wf S d pair).1 e = pair.1.1 (freeEmptyImageB data wf S e empty) := by
  rw [recoverOriginalCutPair_fst_apply, originalEdgeInCut_freeEmptyImageB data wf S e empty,
    ← generalCutOutputEdgeSumEquiv_inl, Equiv.symm_apply_apply, Sum.elim_inl]

/-- A nonempty edge of `data` does not read an empty end of the free state. -/
theorem recoverOriginalCutPair_fst_congr_of_ne {d : ℕ}
    (s s' : Definition73AllEdgeRealAssociatedVariables d
      (generalCutOutputData data wf S true).incidence)
    (c : Definition73AllEdgeRealAssociatedVariables d (generalCutOutputData data wf S false).incidence)
    (agree : ∀ f, (generalCutOutputData data wf S true).incidence.edgeForm f ≠ .emptyEnd →
      s.1 f = s'.1 f)
    (e : data.incidence.Edge) (nonempty : data.incidence.edgeForm e ≠ .emptyEnd) :
    (recoverOriginalCutPair data wf S d (s, c)).1 e =
      (recoverOriginalCutPair data wf S d (s', c)).1 e := by
  rw [recoverOriginalCutPair_fst_apply, recoverOriginalCutPair_fst_apply]
  have cutNonempty := mt (originalEdgeInCut_emptyEnd_iff data wf S e).mp nonempty
  cases split : (generalCutOutputEdgeSumEquiv data wf S).symm
      (originalEdgeInCut wf.linePathWellFormed wf.parentAcyclic S e) with
  | inl f =>
      simp only [Sum.elim_inl]
      apply agree
      intro fEmpty
      apply cutNonempty
      have whole := congrArg (generalCutOutputEdgeSumEquiv data wf S) split
      rw [Equiv.apply_symm_apply, generalCutOutputEdgeSumEquiv_inl] at whole
      rw [whole]
      exact (generalCutOutputEdgeEquiv_edgeForm data wf S true f).trans fEmpty
  | inr g => rfl

/-- **A pair of empty-end substitutions intertwined by the cut**: `g` on
free-output states, `h` on states of `data`, both changing only empty ends,
and `h` puts at every empty end what `g` puts at its free image, whenever the
two states copy each other there. -/
structure EmptyPairB {d : ℕ}
    (g : Definition73AllEdgeRealAssociatedVariables d (generalCutOutputData data wf S true).incidence →
      Definition73AllEdgeRealAssociatedVariables d (generalCutOutputData data wf S true).incidence)
    (h : Definition73AllEdgeRealAssociatedVariables d data.incidence →
      Definition73AllEdgeRealAssociatedVariables d data.incidence) : Prop where
  left : OnlyEmptyB _ g
  right : OnlyEmptyB _ h
  matched : ∀ s x, (∀ (e : data.incidence.Edge) (empty : data.incidence.edgeForm e = .emptyEnd),
      x.1 e = s.1 (freeEmptyImageB data wf S e empty)) →
    ∀ (e : data.incidence.Edge) (empty : data.incidence.edgeForm e = .emptyEnd),
      (h x).1 e = (g s).1 (freeEmptyImageB data wf S e empty)

theorem emptyPairB_substEmptyB {d : ℕ}
    {ζ : (generalCutOutputData data wf S true).incidence.Edge → PhasePoint d}
    {ζ' : data.incidence.Edge → PhasePoint d} (matched : EmptyMatchB data wf S ζ ζ') :
    EmptyPairB data wf S (fun s => substEmptyB _ s ζ) (fun x => substEmptyB _ x ζ') where
  left := onlyEmptyB_substEmptyB _ ζ
  right := onlyEmptyB_substEmptyB _ ζ'
  matched _ _ _ e empty := by
    rw [substEmptyB_fst_of_empty _ _ _ empty,
      substEmptyB_fst_of_empty _ _ _ (freeEmptyImageB_emptyEnd data wf S e empty)]
    exact matched e empty

/-- The subset version: `p` on the empty ends of `data`, `q` on those of the
free output, matched through `freeEmptyImageB`. -/
theorem emptyPairB_substSetB {d : ℕ} (p : data.incidence.Edge → Prop) [DecidablePred p]
    (q : (generalCutOutputData data wf S true).incidence.Edge → Prop) [DecidablePred q]
    (pEmpty : ∀ e, p e → data.incidence.edgeForm e = .emptyEnd)
    (qEmpty : ∀ f, q f → (generalCutOutputData data wf S true).incidence.edgeForm f = .emptyEnd)
    (mem : ∀ (e : data.incidence.Edge) (empty : data.incidence.edgeForm e = .emptyEnd),
      p e ↔ q (freeEmptyImageB data wf S e empty))
    (ζ : (generalCutOutputData data wf S true).incidence.Edge → PhasePoint d)
    (ζ' : data.incidence.Edge → PhasePoint d)
    (matched : ∀ (e : data.incidence.Edge) (empty : data.incidence.edgeForm e = .emptyEnd),
      p e → ζ' e = ζ (freeEmptyImageB data wf S e empty)) :
    EmptyPairB data wf S (fun s => substSetB _ q s ζ) (fun x => substSetB _ p x ζ') where
  left := onlyEmptyB_substSetB _ q qEmpty ζ
  right := onlyEmptyB_substSetB _ p pEmpty ζ'
  matched _ _ copy e empty := by
    by_cases pe : p e
    · exact (ite_eq_left pe).trans ((matched e empty pe).trans (ite_eq_left ((mem e empty).mp pe)).symm)
    · exact (ite_eq_right pe).trans ((copy e empty).trans (ite_eq_right (mt (mem e empty).mpr pe)).symm)

/-- The subset version through the full-free STAR reader: a set `p` of empty
ends of `data` and its preimage in the free output. -/
theorem emptyPairB_substSetB_originalFreeEdge (full : data.IsFull) {d : ℕ}
    (p : data.incidence.Edge → Prop) [DecidablePred p]
    (pEmpty : ∀ e, p e → data.incidence.edgeForm e = .emptyEnd)
    (ζ' : data.incidence.Edge → PhasePoint d) :
    EmptyPairB data wf S
      (fun s => substSetB _ (fun f => p (ActualFreeOriginalPositionTube.originalFreeEdge data wf S full f))
        s (fun f => ζ' (ActualFreeOriginalPositionTube.originalFreeEdge data wf S full f)))
      (fun x => substSetB _ p x ζ') :=
  emptyPairB_substSetB data wf S p _ pEmpty
    (fun f pf => (originalFreeEdge_emptyEnd_iff data wf S full f).mp (pEmpty _ pf))
    (fun e empty => by rw [originalFreeEdge_freeEmptyImageB]) _ ζ'
    (fun e empty _ => by rw [originalFreeEdge_freeEmptyImageB])

namespace EmptyPairB

variable {data wf S}

/-- **Recovery intertwines the pair.** -/
theorem recover {d : ℕ}
    {g : Definition73AllEdgeRealAssociatedVariables d (generalCutOutputData data wf S true).incidence →
      Definition73AllEdgeRealAssociatedVariables d (generalCutOutputData data wf S true).incidence}
    {h : Definition73AllEdgeRealAssociatedVariables d data.incidence →
      Definition73AllEdgeRealAssociatedVariables d data.incidence}
    (pair : EmptyPairB data wf S g h)
    (s : Definition73AllEdgeRealAssociatedVariables d (generalCutOutputData data wf S true).incidence)
    (c : Definition73AllEdgeRealAssociatedVariables d (generalCutOutputData data wf S false).incidence) :
    recoverOriginalCutPair data wf S d (g s, c) = h (recoverOriginalCutPair data wf S d (s, c)) := by
  refine Prod.ext (funext fun e => ?_) ?_
  · by_cases empty : data.incidence.edgeForm e = .emptyEnd
    · rw [recoverOriginalCutPair_fst_of_empty data wf S _ e empty]
      exact (pair.matched s _ (fun e' empty' =>
        recoverOriginalCutPair_fst_of_empty data wf S _ e' empty') e empty).symm
    · rw [recoverOriginalCutPair_fst_congr_of_ne data wf S (g s) s c
        (fun f nonempty => (pair.left s).1 f nonempty) e empty]
      exact ((pair.right _).1 e empty).symm
  · rw [(pair.right _).2, recoverOriginalCutPair_snd, recoverOriginalCutPair_snd, (pair.left s).2]

/-- **The copied boundary is invariant.** -/
theorem copiedBoundary {d : ℕ}
    {g : Definition73AllEdgeRealAssociatedVariables d (generalCutOutputData data wf S true).incidence →
      Definition73AllEdgeRealAssociatedVariables d (generalCutOutputData data wf S true).incidence}
    {h : Definition73AllEdgeRealAssociatedVariables d data.incidence →
      Definition73AllEdgeRealAssociatedVariables d data.incidence}
    (pair : EmptyPairB data wf S g h) (full : data.IsFull)
    (s : Definition73AllEdgeRealAssociatedVariables d (generalCutOutputData data wf S true).incidence) :
    MixedFixedRootComposition.copiedBoundary data wf S full d (g s) =
      MixedFixedRootComposition.copiedBoundary data wf S full d s := by
  change generalCutOutputFixedParameters data wf S d false
      (generalCutFixedPhaseFromFree data wf S d
        (ReviewerP814MixedTwoNativeInsertion.full_original_fixed data full d)
        (definition73RestrictStarPhase d _ (g s).1)) =
    generalCutOutputFixedParameters data wf S d false
      (generalCutFixedPhaseFromFree data wf S d
        (ReviewerP814MixedTwoNativeInsertion.full_original_fixed data full d)
        (definition73RestrictStarPhase d _ s.1))
  congr 1
  funext edge
  unfold generalCutFixedPhaseFromFree
  cases generalCutFixedEdgeEquiv wf.linePathWellFormed wf.parentAcyclic S edge with
  | inl original => rfl
  | inr block =>
      exact (pair.left s).1 _ (generalCutAnchorFreeStar_ne_emptyEnd data wf S block.1)

/-- An empty-end pair does not change a nonempty coordinate of the free state
(e.g. the anchor of a selected node). -/
theorem left_apply_of_ne {d : ℕ}
    {g : Definition73AllEdgeRealAssociatedVariables d (generalCutOutputData data wf S true).incidence →
      Definition73AllEdgeRealAssociatedVariables d (generalCutOutputData data wf S true).incidence}
    {h : Definition73AllEdgeRealAssociatedVariables d data.incidence →
      Definition73AllEdgeRealAssociatedVariables d data.incidence}
    (pair : EmptyPairB data wf S g h)
    (s : Definition73AllEdgeRealAssociatedVariables d (generalCutOutputData data wf S true).incidence)
    {f : (generalCutOutputData data wf S true).incidence.Edge}
    (nonempty : (generalCutOutputData data wf S true).incidence.edgeForm f ≠ .emptyEnd) :
    (g s).1 f = s.1 f :=
  (pair.left s).1 f nonempty

/-- The clocks of the forward reader read only the clocks. -/
theorem freeReader_snd_congr {d : ℕ}
    (x x' : Definition73AllEdgeRealAssociatedVariables d data.incidence) (same : x.2 = x'.2) :
    (ActualNativeKeptFreeReadback.freeReader data wf S d x).2 =
      (ActualNativeKeptFreeReadback.freeReader data wf S d x').2 := by
  have step : (ActualNativeKeptFreeReadback.freeReader data wf S d x).2 =
      (ActualNativeKeptFreeReadback.freeReader data wf S d (x'.1, x.2)).2 := rfl
  rw [step, same]

/-- **The forward reader intertwines the pair** (in the reverse direction). -/
theorem freeReader {d : ℕ}
    {g : Definition73AllEdgeRealAssociatedVariables d (generalCutOutputData data wf S true).incidence →
      Definition73AllEdgeRealAssociatedVariables d (generalCutOutputData data wf S true).incidence}
    {h : Definition73AllEdgeRealAssociatedVariables d data.incidence →
      Definition73AllEdgeRealAssociatedVariables d data.incidence}
    (pair : EmptyPairB data wf S g h) (full : data.IsFull)
    (x : Definition73AllEdgeRealAssociatedVariables d data.incidence) :
    ActualNativeKeptFreeReadback.freeReader data wf S d (h x) =
      g (ActualNativeKeptFreeReadback.freeReader data wf S d x) := by
  have copy : ∀ (e : data.incidence.Edge) (empty : data.incidence.edgeForm e = .emptyEnd),
      x.1 e = (ActualNativeKeptFreeReadback.freeReader data wf S d x).1
        (freeEmptyImageB data wf S e empty) := by
    intro e empty
    rw [freeReader_phase_originalFreeEdge data wf S full, originalFreeEdge_freeEmptyImageB]
  refine Prod.ext (funext fun f => ?_) ?_
  · rw [freeReader_phase_originalFreeEdge data wf S full]
    by_cases empty : (generalCutOutputData data wf S true).incidence.edgeForm f = .emptyEnd
    · have originalEmpty := (originalFreeEdge_emptyEnd_iff data wf S full f).mpr empty
      have image : freeEmptyImageB data wf S
          (ActualFreeOriginalPositionTube.originalFreeEdge data wf S full f) originalEmpty = f :=
        congrArg Subtype.val
          ((ActualDeletedFreeCutEdges.freeCutEmptyOriginalEquiv data wf S).symm_apply_apply ⟨f, empty⟩)
      have read := pair.matched _ x copy _ originalEmpty
      rw [image] at read
      exact read
    · have originalNonempty := mt (originalFreeEdge_emptyEnd_iff data wf S full f).mp empty
      rw [(pair.right x).1 _ originalNonempty, (pair.left _).1 f empty,
        freeReader_phase_originalFreeEdge data wf S full]
  · rw [(pair.left _).2]
    exact freeReader_snd_congr _ _ (pair.right x).2

end EmptyPairB

end Cut

/-! ## The C copies (Definition 8.12 at a normal C cut) -/

section CCopies

variable (source : MoleculeData) (wf : source.WellFormed) (site : source.incidence.Atom)

theorem copiedParameters_substEmptyB (full : source.IsFull) {d : ℕ}
    (s : Definition73AllEdgeRealAssociatedVariables d
      (generalCutOutputData source wf (Finset.univ.erase site) true).incidence)
    (ζ : (generalCutOutputData source wf (Finset.univ.erase site) true).incidence.Edge →
      PhasePoint d) :
    ActualNormalCNativeState.copiedParameters source wf site full (substEmptyB _ s ζ) =
      ActualNormalCNativeState.copiedParameters source wf site full s :=
  copiedBoundary_substEmptyB source wf (Finset.univ.erase site) full s ζ

theorem copiedBottom_substEmptyB (full : source.IsFull) {d : ℕ}
    (s : Definition73AllEdgeRealAssociatedVariables d
      (generalCutOutputData source wf (Finset.univ.erase site) true).incidence)
    (ζ : (generalCutOutputData source wf (Finset.univ.erase site) true).incidence.Edge →
      PhasePoint d) :
    ActualNormalCNativeState.copiedBottom source wf site full (substEmptyB _ s ζ) =
      ActualNormalCNativeState.copiedBottom source wf site full s := by
  funext edge
  exact congrFun (copiedParameters_substEmptyB source wf site full s ζ) _

theorem copiedTop_substEmptyB (full : source.IsFull) {d : ℕ}
    (s : Definition73AllEdgeRealAssociatedVariables d
      (generalCutOutputData source wf (Finset.univ.erase site) true).incidence)
    (ζ : (generalCutOutputData source wf (Finset.univ.erase site) true).incidence.Edge →
      PhasePoint d) :
    ActualTopCCopiedAnchor.copiedTop source wf site full (substEmptyB _ s ζ) =
      ActualTopCCopiedAnchor.copiedTop source wf site full s := by
  funext edge
  exact congrFun (copiedParameters_substEmptyB source wf site full s ζ) _

end CCopies

end

end Boltzmann.Estimates.Section92ActualEmptyEndCutEquivarianceB
