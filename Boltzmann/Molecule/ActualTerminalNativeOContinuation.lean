module

public import Boltzmann.Molecule.ActualTerminalNativeVectorLaw
public import Boltzmann.Molecule.ActualOneFixedOPresentation

/-!
# The complete local root volume of an actual one-fixed O terminal

At a whole-{3} terminal with an actual nonowner copied strand, the two
complementary STARs exhaust the terminal's untouched/owned ROOT carrier.
Their tags may coincide: this gives ONE native phase volume, not two.
Distinct tags give exactly two phase volumes. Both statements transport to
the independently defined selected-chain/copy vector law of C1958.

The adapted presentation, tags and exhaustive carrier proof are constructed
from the actual tree before dimension, earlier roots or a test function.
The earlier-root tuple is unchanged. Thus no copied fixed phase is resampled.
This is the finite vector-source step toward printed (9.66), pp87--88;
it is not a contact/radial law or the complete remaining continuation identity.
Unselected terminals, clocks and the rest of a global test are not integrated
out here. In particular normality is not used to discard the same-tag case.

-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualTerminalNativeOContinuation

open Classical MeasureTheory
open ActualProfileCutTree ActualCutTreeFinalComponentOrder
open ActualTerminalAtomPartition ActualTerminalOwnedChain
open ActualTerminalClassStarSource ActualTerminalRootGrouping
open ActualTerminalStarBlocks ActualNonownerNativeCopyFactor
open ActualTerminalNativeVectorLaw ActualOneFixedOPresentation ActualThreeNativePairing
open RawIncidence.Definition73AtomBranchPresentation

noncomputable section

attribute [local instance] Classical.propDecidable

variable {data : MoleculeData} {wf : data.WellFormed}
  (tree : CutTree data wf) (terminal : TerminalComponent tree)

/-- The existing local independent source, with its original coordinate tags. -/
abbrev LocalRootTag := UntouchedOwned tree terminal ⊕ OwnedClass tree terminal

/-- Flattening the two existing ROOT blocks does not identify their tags. -/
def localRootInput (d : ℕ) :
    (LocalRootTag tree terminal → PhasePoint d) ≃ᵐ RootInput tree terminal d :=
  MeasurableEquiv.sumPiEquivProdPi (fun _ : LocalRootTag tree terminal => PhasePoint d)

/-- The single remaining native root, only used after actual tag exhaustion. -/
def onePhaseInput (d : ℕ) (phase : PhasePoint d) : RootInput tree terminal d :=
  localRootInput tree terminal d (fun _ => phase)

/-- Two different actual tags retain two independent native phase variables. -/
def twoPhaseInput (first : LocalRootTag tree terminal) (d : ℕ)
    (phases : PhasePoint d × PhasePoint d) : RootInput tree terminal d :=
  localRootInput tree terminal d (fun tag => if tag = first then phases.1 else phases.2)

private def blockRootTag : TerminalStarBlocks tree terminal → Option (LocalRootTag tree terminal)
  | .inl untouched => some (.inl untouched)
  | .inr ⟨edgeClass, _bond⟩ =>
      if owned : classOwner tree edgeClass = terminal
      then some (.inr ⟨edgeClass, owned⟩) else none

private def starRootTag
    (star : Definition73StarEdge (terminalData tree terminal).incidence) :
    Option (LocalRootTag tree terminal) :=
  blockRootTag tree terminal ((terminalStarBlocksEquiv tree terminal).symm star)

private def tagStar : LocalRootTag tree terminal →
    Definition73StarEdge (terminalData tree terminal).incidence
  | .inl untouched => terminalStarBlocksEquiv tree terminal (.inl untouched)
  | .inr edgeClass => terminalStarBlocksEquiv tree terminal (.inr ⟨edgeClass.val,
      ownerBondEquiv tree terminal edgeClass
        (ownerAnchor tree edgeClass.val.val (splitClass_bondCount_positive tree edgeClass.val))⟩)

private theorem starRootTag_tagStar (tag : LocalRootTag tree terminal) :
    starRootTag tree terminal (tagStar tree terminal tag) = some tag := by
  cases tag with
  | inl untouched => simp only [tagStar, starRootTag, Equiv.symm_apply_apply, blockRootTag]
  | inr edgeClass =>
      simp only [tagStar, starRootTag, Equiv.symm_apply_apply, blockRootTag,
        dite_eq_left edgeClass.property]

private theorem starRootTag_copy (copy : NonOwnerBondAt tree terminal) :
    starRootTag tree terminal (nativeStar tree terminal copy) = none := by
  simp only [starRootTag, nativeStar, Equiv.symm_apply_apply, blockRootTag,
    dite_eq_right copy.1.property]

private theorem exists_starRootTag
    (shape : (terminalData tree terminal).incidence.PieceIsThree Finset.univ Finset.univ)
    (copy : NonOwnerBondAt tree terminal)
    (star : Definition73StarEdge (terminalData tree terminal).incidence)
    (different : star ≠ nativeStar tree terminal copy) :
    ∃ tag, starRootTag tree terminal star = some tag := by
  rcases remaining_star_original_source tree terminal shape copy star different with
    ⟨untouched, equal, _original, _read⟩ | ⟨edgeClass, bond, equal, _original, _read⟩
  · refine ⟨.inl untouched, ?_⟩
    rw [← equal]
    simp only [starRootTag, Equiv.symm_apply_apply, blockRootTag]
  · refine ⟨.inr edgeClass, ?_⟩
    rw [← equal]
    simp only [starRootTag, Equiv.symm_apply_apply, blockRootTag, dite_eq_left edgeClass.property]

private theorem reader_at_tag
    (star : Definition73StarEdge (terminalData tree terminal).incidence)
    (tag : LocalRootTag tree terminal) (tagged : starRootTag tree terminal star = some tag)
    (d : ℕ) (earlier : EarlierClass tree terminal → PhasePoint d)
    (input : RootInput tree terminal d) :
    terminalPhaseEquiv tree d terminal (blockRootReader tree terminal d earlier input) star =
      Sum.elim input.1 input.2 tag := by
  obtain ⟨entry, rfl⟩ := (terminalStarBlocksEquiv tree terminal).surjective star
  cases entry with
  | inl untouched =>
      have equal : Sum.inl untouched = tag := by
        simpa only [starRootTag, Equiv.symm_apply_apply, blockRootTag, Option.some.injEq] using tagged
      subst tag
      exact terminalPhaseEquiv_untouched tree d terminal _ untouched
  | inr entry =>
      rcases entry with ⟨edgeClass, bond⟩
      by_cases owned : classOwner tree edgeClass = terminal
      · have equal : Sum.inr (⟨edgeClass, owned⟩ : OwnedClass tree terminal) = tag := by
          simpa only [starRootTag, Equiv.symm_apply_apply, blockRootTag, dite_eq_left owned,
            Option.some.injEq] using tagged
        subst tag
        rw [terminalPhaseEquiv_bond]
        exact classRootReader_owned tree terminal d earlier input.2 ⟨edgeClass, owned⟩ bond
      · simp only [starRootTag, Equiv.symm_apply_apply, blockRootTag, dite_eq_right owned,
          reduceCtorEq] at tagged

private theorem star_ne_fixed
    (star : Definition73StarEdge (terminalData tree terminal).incidence)
    (fixed : Definition73FixedEdge (terminalData tree terminal).incidence) :
    star.val ≠ fixed.val := by
  intro equal
  have notStar := ((terminalData tree terminal).incidence.not_mem_starEdges_iff_mem_fixedEndEdges
    fixed.val).mpr fixed.property
  exact notStar (equal ▸ star.property)

private theorem complementary_geometry
    (shape : (terminalData tree terminal).incidence.PieceIsThree Finset.univ Finset.univ)
    (copy : NonOwnerBondAt tree terminal)
    (original : (terminalData tree terminal).incidence.Definition73AtomBranchPresentationFamily) :
    ∃ (atom : (terminalData tree terminal).incidence.Atom)
      (presentations : (terminalData tree terminal).incidence.Definition73AtomBranchPresentationFamily)
      (side : Side)
      (bottom top : Definition73StarEdge (terminalData tree terminal).incidence),
      (terminalData tree terminal).incidence.atomKind atom = .O ∧
      (nativeFixed tree terminal copy).val =
        (if side = .bottom then (presentations atom).bottomEdgeAtSlot 0
          else (presentations atom).topEdgeAtSlot 0) ∧
      (nativeStar tree terminal copy).val =
        (if side = .bottom then (presentations atom).topEdgeAtSlot 0
          else (presentations atom).bottomEdgeAtSlot 0) ∧
      bottom.val = (presentations atom).bottomEdgeAtSlot 1 ∧
      top.val = (presentations atom).topEdgeAtSlot 1 ∧
      bottom ≠ nativeStar tree terminal copy ∧ top ≠ nativeStar tree terminal copy ∧
      (∀ star : Definition73StarEdge (terminalData tree terminal).incidence,
        star = nativeStar tree terminal copy ∨ star = bottom ∨ star = top) ∧
      (Direct (original atom) (presentations atom) ∨
        SimultaneouslySwapped (original atom) (presentations atom)) := by
  obtain ⟨atom, presentations, side, _one, onlyAtom, kind, fixedShape,
    anchor, mate, bottomShape, _topShape, comparison⟩ :=
    exists_native_oneFixed_O_presentation tree terminal shape copy original
  let p := presentations atom
  let path := (terminalWellFormed tree terminal).linePathWellFormed
  have bottomEnd (j : Fin 2) :
      (terminalData tree terminal).incidence.IsBottomEnd (p.bottomEdgeAtSlot j) := by
    fin_cases j
    · exact (bottomShape _).mpr (Or.inl rfl)
    · exact (bottomShape _).mpr (Or.inr rfl)
  have cross (i j : Fin 2) : p.bottomEdgeAtSlot i ≠ p.topEdgeAtSlot j := by
    intro equal
    exact p.not_isBottomEnd_topEdgeAtSlot path j (equal ▸ bottomEnd i)
  have bottomStar : p.bottomEdgeAtSlot 1 ∈ (terminalData tree terminal).incidence.starEdges := by
    by_contra notStar
    have fixed := ((terminalData tree terminal).incidence.not_mem_starEdges_iff_mem_fixedEndEdges
      _).mp notStar
    have equal := ((fixedShape _).mp fixed).trans anchor
    cases hside : side with
    | bottom =>
        simp only [hside, ite_true] at equal
        exact (by decide : (1 : Fin 2) ≠ 0) (p.bottomEdgeAtSlot_injective path equal)
    | top =>
        simp only [hside, reduceCtorEq, ite_false] at equal
        exact cross 1 0 equal
  have topStar : p.topEdgeAtSlot 1 ∈ (terminalData tree terminal).incidence.starEdges := by
    by_contra notStar
    have fixed := ((terminalData tree terminal).incidence.not_mem_starEdges_iff_mem_fixedEndEdges
      _).mp notStar
    have equal := ((fixedShape _).mp fixed).trans anchor
    cases hside : side with
    | bottom =>
        simp only [hside, ite_true] at equal
        exact cross 0 1 equal.symm
    | top =>
        simp only [hside, reduceCtorEq, ite_false] at equal
        exact (by decide : (1 : Fin 2) ≠ 0) (p.topEdgeAtSlot_injective path equal)
  let bottom : Definition73StarEdge (terminalData tree terminal).incidence := ⟨_, bottomStar⟩
  let top : Definition73StarEdge (terminalData tree terminal).incidence := ⟨_, topStar⟩
  have bottomDifferent : bottom ≠ nativeStar tree terminal copy := by
    intro equal
    have slots := (congrArg Subtype.val equal).trans mate
    cases hside : side with
    | bottom =>
        simp only [hside, ite_true] at slots
        exact cross 1 0 slots
    | top =>
        simp only [hside, reduceCtorEq, ite_false] at slots
        exact (by decide : (1 : Fin 2) ≠ 0) (p.bottomEdgeAtSlot_injective path slots)
  have topDifferent : top ≠ nativeStar tree terminal copy := by
    intro equal
    have slots := (congrArg Subtype.val equal).trans mate
    cases hside : side with
    | bottom =>
        simp only [hside, ite_true] at slots
        exact (by decide : (1 : Fin 2) ≠ 0) (p.topEdgeAtSlot_injective path slots)
    | top =>
        simp only [hside, reduceCtorEq, ite_false] at slots
        exact cross 0 1 slots.symm
  have edgeCases (edge : (terminalData tree terminal).incidence.Edge) :
      edge = p.bottomEdgeAtSlot 0 ∨ edge = p.bottomEdgeAtSlot 1 ∨
        edge = p.topEdgeAtSlot 0 ∨ edge = p.topEdgeAtSlot 1 := by
    obtain ⟨entry, rfl⟩ :=
      (RawIncidence.definition73EdgeEquivBottomEndSumTopSlots path presentations).surjective edge
    cases entry with
    | inl initial =>
        rcases (bottomShape initial.val).mp initial.property with zero | one
        · exact Or.inl zero
        · exact Or.inr (Or.inl one)
    | inr output =>
        rcases output with ⟨other, slot⟩
        rw [onlyAtom other]
        fin_cases slot
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inr (Or.inr rfl))
  refine ⟨atom, presentations, side, bottom, top, kind, anchor, mate,
    rfl, rfl, bottomDifferent, topDifferent, ?_, comparison⟩
  intro star
  rcases edgeCases star.val with bottomZero | bottomOne | topZero | topOne
  · cases hside : side with
    | bottom =>
        have equal : star.val = (nativeFixed tree terminal copy).val :=
          bottomZero.trans (by simpa only [hside, ite_true] using anchor.symm)
        exact False.elim (star_ne_fixed tree terminal star _ equal)
    | top =>
        exact Or.inl (Subtype.ext (bottomZero.trans
          (by simpa only [hside, reduceCtorEq, ite_false] using mate.symm)))
  · exact Or.inr (Or.inl (Subtype.ext bottomOne))
  · cases hside : side with
    | bottom =>
        exact Or.inl (Subtype.ext (topZero.trans
          (by simpa only [hside, ite_true] using mate.symm)))
    | top =>
        have equal : star.val = (nativeFixed tree terminal copy).val :=
          topZero.trans (by simpa only [hside, reduceCtorEq, ite_false] using anchor.symm)
        exact False.elim (star_ne_fixed tree terminal star _ equal)
  · exact Or.inr (Or.inr (Subtype.ext topOne))

instance phase_sigmaFinite (d : ℕ) : SigmaFinite (volume : Measure (PhasePoint d)) := by
  change SigmaFinite ((volume : Measure (Position d)).prod (volume : Measure (Velocity d)))
  infer_instance

private theorem measurePreserving_localRootInput (d : ℕ) :
    MeasurePreserving (localRootInput tree terminal d)
      (volume : Measure (LocalRootTag tree terminal → PhasePoint d))
      (rootMeasure tree terminal d) :=
  measurePreserving_sumPiEquivProdPi (fun _ => (volume : Measure (PhasePoint d)))

private theorem onePhase_preserving (first : LocalRootTag tree terminal)
    (exhausts : ∀ tag : LocalRootTag tree terminal, tag = first) (d : ℕ) :
    MeasurePreserving (onePhaseInput tree terminal d)
      (volume : Measure (PhasePoint d)) (rootMeasure tree terminal d) := by
  let nativeFintype : Fintype (LocalRootTag tree terminal) := inferInstance
  letI : Unique (LocalRootTag tree terminal) := { default := first, uniq := exhausts }
  letI : Fintype (LocalRootTag tree terminal) := nativeFintype
  have one := (volume_preserving_funUnique (LocalRootTag tree terminal) (PhasePoint d)).symm
  rw [show (Unique.fintype : Fintype (LocalRootTag tree terminal)) = nativeFintype from
    Subsingleton.elim _ _] at one
  exact (measurePreserving_localRootInput tree terminal d).comp one

private def twoTagEquiv (first second : LocalRootTag tree terminal) (different : first ≠ second)
    (exhausts : ∀ tag : LocalRootTag tree terminal, tag = first ∨ tag = second) :
    Fin 2 ≃ LocalRootTag tree terminal where
  toFun := ![first, second]
  invFun tag := if tag = first then 0 else 1
  left_inv value := by
    fin_cases value
    · exact ite_eq_left rfl
    · change (if second = first then (0 : Fin 2) else 1) = 1
      exact ite_eq_right (Ne.symm different)
  right_inv tag := by
    rcases exhausts tag with equal | equal
    · subst tag
      change ![first, second] (if first = first then (0 : Fin 2) else 1) = first
      rw [ite_eq_left rfl]
      rfl
    · subst tag
      change ![first, second] (if second = first then (0 : Fin 2) else 1) = second
      rw [ite_eq_right (Ne.symm different)]
      rfl

private theorem twoPhase_preserving (first second : LocalRootTag tree terminal)
    (different : first ≠ second)
    (exhausts : ∀ tag : LocalRootTag tree terminal, tag = first ∨ tag = second) (d : ℕ) :
    MeasurePreserving (twoPhaseInput tree terminal first d)
      ((volume : Measure (PhasePoint d)).prod volume) (rootMeasure tree terminal d) := by
  let pair : (Fin 2 → PhasePoint d) ≃ᵐ (PhasePoint d × PhasePoint d) :=
    MeasurableEquiv.piFinTwo (fun _ => PhasePoint d)
  let labels := twoTagEquiv tree terminal first second different exhausts
  have labelZero : labels 0 = first := rfl
  have labelOne : labels 1 = second := rfl
  have reindex := volume_measurePreserving_piCongrLeft
    (fun _ : LocalRootTag tree terminal => PhasePoint d) labels
  have phases := (volume_preserving_piFinTwo (fun _ : Fin 2 => PhasePoint d)).symm
  have result := (measurePreserving_localRootInput tree terminal d).comp (reindex.comp phases)
  have maps : (localRootInput tree terminal d) ∘
      (MeasurableEquiv.piCongrLeft (fun _ : LocalRootTag tree terminal => PhasePoint d) labels) ∘
      pair.symm = twoPhaseInput tree terminal first d := by
    funext input
    apply congrArg (localRootInput tree terminal d)
    apply funext
    intro tag
    rcases exhausts tag with rfl | rfl
    · have atZero := MeasurableEquiv.piCongrLeft_apply_apply
        (β := fun _ : LocalRootTag tree terminal => PhasePoint d) labels (pair.symm input) 0
      rw [labelZero] at atZero
      change _ = input.1 at atZero
      simpa only [Function.comp_apply, ite_true] using atZero
    · have atOne := MeasurableEquiv.piCongrLeft_apply_apply
        (β := fun _ : LocalRootTag tree terminal => PhasePoint d) labels (pair.symm input) 1
      rw [labelOne] at atOne
      change _ = input.2 at atOne
      simpa only [Function.comp_apply, ite_eq_right (Ne.symm different)] using atOne
  change MeasurePreserving ((localRootInput tree terminal d) ∘
    (MeasurableEquiv.piCongrLeft (fun _ : LocalRootTag tree terminal => PhasePoint d) labels) ∘
    pair.symm) _ _ at result
  rw [maps] at result
  exact result

/-- Actual complementary slots exhaust the COMPLETE local source carrier.
All choices precede dimension and earlier roots. Same tags give one phase
volume; different tags give two independent phase volumes, with scalar one.
The target is the existing independently defined vector law, not a new image
definition. Earlier roots in its copy factors are identical on both sides. -/
theorem exists_complementary_phase_normalization
    (shape : (terminalData tree terminal).incidence.PieceIsThree Finset.univ Finset.univ)
    (copy : NonOwnerBondAt tree terminal)
    (original : (terminalData tree terminal).incidence.Definition73AtomBranchPresentationFamily) :
    ∃ (atom : (terminalData tree terminal).incidence.Atom)
      (presentations : (terminalData tree terminal).incidence.Definition73AtomBranchPresentationFamily)
      (side : Side)
      (bottom top : Definition73StarEdge (terminalData tree terminal).incidence)
      (first second : LocalRootTag tree terminal),
      (terminalData tree terminal).incidence.atomKind atom = .O ∧
      (nativeFixed tree terminal copy).val =
        (if side = .bottom then (presentations atom).bottomEdgeAtSlot 0
          else (presentations atom).topEdgeAtSlot 0) ∧
      (nativeStar tree terminal copy).val =
        (if side = .bottom then (presentations atom).topEdgeAtSlot 0
          else (presentations atom).bottomEdgeAtSlot 0) ∧
      bottom.val = (presentations atom).bottomEdgeAtSlot 1 ∧
      top.val = (presentations atom).topEdgeAtSlot 1 ∧
      (∀ tag : LocalRootTag tree terminal, tag = first ∨ tag = second) ∧
      (Direct (original atom) (presentations atom) ∨
        SimultaneouslySwapped (original atom) (presentations atom)) ∧
      (∀ (d : ℕ) (earlier : EarlierClass tree terminal → PhasePoint d)
        (input : RootInput tree terminal d),
        (terminalPhaseEquiv tree d terminal (blockRootReader tree terminal d earlier input) bottom,
         terminalPhaseEquiv tree d terminal (blockRootReader tree terminal d earlier input) top) =
          (Sum.elim input.1 input.2 first, Sum.elim input.1 input.2 second)) ∧
      (∀ (d : ℕ) (earlier : EarlierClass tree terminal → PhasePoint d),
        (first = second →
          MeasurePreserving (fun phase => terminalPhaseEquiv tree d terminal
              (blockRootReader tree terminal d earlier (onePhaseInput tree terminal d phase)))
            (volume : Measure (PhasePoint d)) (vectorMeasure tree terminal d earlier)) ∧
        (first ≠ second →
          MeasurePreserving (fun phases => terminalPhaseEquiv tree d terminal
              (blockRootReader tree terminal d earlier (twoPhaseInput tree terminal first d phases)))
            ((volume : Measure (PhasePoint d)).prod volume) (vectorMeasure tree terminal d earlier))) := by
  obtain ⟨atom, presentations, side, bottom, top, kind, anchor, mate,
    bottomSlot, topSlot, bottomDifferent, topDifferent, allStars, comparison⟩ :=
    complementary_geometry tree terminal shape copy original
  obtain ⟨first, firstTagged⟩ := exists_starRootTag tree terminal shape copy bottom bottomDifferent
  obtain ⟨second, secondTagged⟩ := exists_starRootTag tree terminal shape copy top topDifferent
  have exhausts (tag : LocalRootTag tree terminal) : tag = first ∨ tag = second := by
    rcases allStars (tagStar tree terminal tag) with isCopy | isBottom | isTop
    · have tagged := starRootTag_tagStar tree terminal tag
      rw [isCopy, starRootTag_copy] at tagged
      cases tagged
    · exact Or.inl (Option.some.inj
        ((starRootTag_tagStar tree terminal tag).symm.trans
          ((congrArg (starRootTag tree terminal) isBottom).trans firstTagged)))
    · exact Or.inr (Option.some.inj
        ((starRootTag_tagStar tree terminal tag).symm.trans
          ((congrArg (starRootTag tree terminal) isTop).trans secondTagged)))
  refine ⟨atom, presentations, side, bottom, top, first, second, kind, anchor, mate,
    bottomSlot, topSlot, exhausts, comparison, ?_, ?_⟩
  · intro d earlier input
    exact Prod.ext (reader_at_tag tree terminal bottom first firstTagged d earlier input)
      (reader_at_tag tree terminal top second secondTagged d earlier input)
  · intro d earlier
    constructor
    · intro same
      have singleton (tag : LocalRootTag tree terminal) : tag = first := by
        rcases exhausts tag with equal | equal
        · exact equal
        · exact equal.trans same.symm
      exact (measurePreserving_terminalReader tree terminal d earlier).comp
        (onePhase_preserving tree terminal first singleton d)
    · intro different
      exact (measurePreserving_terminalReader tree terminal d earlier).comp
        (twoPhase_preserving tree terminal first second different exhausts d)

end

end Boltzmann.Molecule.ActualTerminalNativeOContinuation
