module

public import Boltzmann.Molecule.ActualOneFixedOPresentation
public import Boltzmann.Molecule.ActualTerminalOriginalForms
public import Mathlib.MeasureTheory.Constructions.Pi

/-!
# An actual terminal partner is one independent original root coordinate

The complementary STAR of a whole-{3} nonowner-copy terminal is either an
untouched original STAR owned HERE or a split-class root owned HERE. These
are the two tags of the actual ROOT source, not two independent copies of
the same coordinate. Its tag differs from the nonowner copy's root.

The chart only uses the existing finite-Pi subtype/singleton volume laws.
It splits off exactly one PhasePoint volume, with scalar one, retaining
every other original root and untouched STAR as a literal spectator.
Changing this partner keeps the actual copied native fixed phase unchanged.

This is a chart on the independent original root/vector-chain source.
It is NOT a chart on an already angularized contact measure and does not
assert a second O angularization or native kernel composition.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualTerminalPartnerSourceChart

open Classical MeasureTheory
open ActualProfileCutTree ActualCutTreeFinalComponentOrder
open ActualTerminalAtomPartition ActualTerminalClassStarSource ActualTerminalClassFamily
open ActualTerminalRootGrouping ActualTerminalStarOrigin ActualTerminalStarBlocks
open ActualNonownerNativeCopyFactor ActualThreeNativePairing ActualOneFixedOPresentation
open ActualTerminalCoordinateChart ActualTerminalBoundaryCausality ActualCutTreeRegularContact
open ActualTerminalAllEdgeOrigin ActualTerminalOriginalForms
open RawIncidence.Definition73AtomBranchPresentation

noncomputable section

attribute [local instance] Classical.propDecidable

variable {data : MoleculeData} {wf : data.WellFormed}
  (tree : CutTree data wf) (terminal : TerminalComponent tree)

/-- The literal two-tag independent coordinate carrier of RootBlocks. -/
abbrev RootCoordinate := UntouchedStar tree ⊕ OriginalSplitClass tree

/-- The already proved actual owner of each original independent coordinate. -/
def rootCoordinateOwner : RootCoordinate tree → TerminalComponent tree :=
  Sum.elim (untouchedOwner tree) (classOwner tree)

/-- Split precisely the supplied actual root coordinate. The other
coordinates retain their original tags and indices, including empty ends. -/
def rootCoordinateChart (d : ℕ) (coordinate : RootCoordinate tree) :
    RootBlocks tree d ≃ᵐ
      PhasePoint d × ({other : RootCoordinate tree // other ≠ coordinate} → PhasePoint d) := by
  letI : Unique {other : RootCoordinate tree // other = coordinate} :=
    { default := ⟨coordinate, rfl⟩
      uniq := fun other => Subtype.ext other.property }
  exact (MeasurableEquiv.sumPiEquivProdPi
    (fun _ : RootCoordinate tree => PhasePoint d)).symm.trans
      ((MeasurableEquiv.piEquivPiSubtypeProd
        (fun _ : RootCoordinate tree => PhasePoint d) (fun other => other = coordinate)).trans
        (MeasurableEquiv.prodCongr
          (MeasurableEquiv.piUnique
            (fun _ : {other : RootCoordinate tree // other = coordinate} => PhasePoint d))
          (MeasurableEquiv.refl
            ({other : RootCoordinate tree // other ≠ coordinate} → PhasePoint d))))

theorem rootCoordinateChart_apply (d : ℕ) (coordinate : RootCoordinate tree)
    (roots : RootBlocks tree d) :
    rootCoordinateChart tree d coordinate roots =
      (Sum.elim roots.1 roots.2 coordinate,
        fun other => Sum.elim roots.1 roots.2 other.val) := rfl

/-- Existing finite-Pi laws give exactly scalar one; no source equality
or sigma-finiteness assumption is passed by a caller. -/
theorem measurePreserving_rootCoordinateChart (d : ℕ) (coordinate : RootCoordinate tree) :
    MeasurePreserving (rootCoordinateChart tree d coordinate) (rootBlockMeasure tree d)
      ((volume : Measure (PhasePoint d)).prod
        (Measure.pi fun _ : {other : RootCoordinate tree // other ≠ coordinate} =>
          (volume : Measure (PhasePoint d)))) := by
  letI : Fintype {other : RootCoordinate tree // other = coordinate} :=
    Subtype.fintype (fun other => other = coordinate)
  letI : Fintype {other : RootCoordinate tree // other ≠ coordinate} :=
    Subtype.fintype (fun other => other ≠ coordinate)
  letI : Unique {other : RootCoordinate tree // other = coordinate} :=
    { default := ⟨coordinate, rfl⟩
      uniq := fun other => Subtype.ext other.property }
  letI : SigmaFinite (volume : Measure (PhasePoint d)) := by
    change SigmaFinite ((volume : Measure (Position d)).prod (volume : Measure (Velocity d)))
    infer_instance
  letI : SigmaFinite (Measure.pi fun _ :
      {other : RootCoordinate tree // other = coordinate} =>
        (volume : Measure (PhasePoint d))) := by
    exact Measure.pi.sigmaFinite _
  letI : SigmaFinite (Measure.pi fun _ :
      {other : RootCoordinate tree // other ≠ coordinate} =>
        (volume : Measure (PhasePoint d))) := by
    exact Measure.pi.sigmaFinite _
  have flatten := measurePreserving_sumPiEquivProdPi_symm
    (fun _ : RootCoordinate tree => (volume : Measure (PhasePoint d)))
  have split := measurePreserving_piEquivPiSubtypeProd
    (fun _ : RootCoordinate tree => (volume : Measure (PhasePoint d)))
    (fun other => other = coordinate)
  have singleton := measurePreserving_piUnique
    (fun _ : {other : RootCoordinate tree // other = coordinate} =>
      (volume : Measure (PhasePoint d)))
  exact ((singleton.prod (MeasurePreserving.id (Measure.pi fun _ :
    {other : RootCoordinate tree // other ≠ coordinate} =>
      (volume : Measure (PhasePoint d))))).comp split).comp flatten

private theorem inverse_coordinate (d : ℕ) (coordinate : RootCoordinate tree)
    (phase : PhasePoint d)
    (spectators : {other : RootCoordinate tree // other ≠ coordinate} → PhasePoint d) :
    Sum.elim ((rootCoordinateChart tree d coordinate).symm (phase, spectators)).1
      ((rootCoordinateChart tree d coordinate).symm (phase, spectators)).2 coordinate = phase := by
  have read := (rootCoordinateChart tree d coordinate).apply_symm_apply (phase, spectators)
  rw [rootCoordinateChart_apply] at read
  exact congrArg Prod.fst read

/-- Every unselected original coordinate is literally unchanged. -/
theorem rootCoordinateChart_inverse_spectator (d : ℕ) (coordinate : RootCoordinate tree)
    (phase : PhasePoint d)
    (spectators : {other : RootCoordinate tree // other ≠ coordinate} → PhasePoint d)
    (other : {other : RootCoordinate tree // other ≠ coordinate}) :
    Sum.elim ((rootCoordinateChart tree d coordinate).symm (phase, spectators)).1
      ((rootCoordinateChart tree d coordinate).symm (phase, spectators)).2 other.val =
        spectators other := by
  have read := (rootCoordinateChart tree d coordinate).apply_symm_apply (phase, spectators)
  rw [rootCoordinateChart_apply] at read
  exact congrFun (congrArg Prod.snd read) other

private theorem exists_partner_coordinate
    (shape : (terminalData tree terminal).incidence.PieceIsThree Finset.univ Finset.univ)
    (copy : NonOwnerBondAt tree terminal)
    (star : Definition73StarEdge (terminalData tree terminal).incidence)
    (different : star ≠ nativeStar tree terminal copy) :
    ∃ coordinate : RootCoordinate tree,
      rootCoordinateOwner tree coordinate = terminal ∧
      coordinate ≠ Sum.inr copy.1.val ∧
      ∀ (d : ℕ) (fixed : Definition73FixedPhaseConfiguration d data.incidence)
        (roots : RootBlocks tree d),
        allEdgeReader tree d fixed (rootBlockReader tree d roots)
          (terminalStarSigmaEquiv tree ⟨terminal, star⟩).val =
            Sum.elim roots.1 roots.2 coordinate := by
  rcases remaining_star_original_source tree terminal shape copy star different with
    ⟨untouched, _native, original, _read⟩ | ⟨owned, bond, _native, original, _read⟩
  · refine ⟨Sum.inl untouched.val, untouched.property, Sum.inl_ne_inr, ?_⟩
    intro d fixed roots
    rw [original]
    exact allEdgeReader_untouched tree d fixed (rootBlockReader tree d roots) untouched.val
  · refine ⟨Sum.inr owned.val, owned.property, ?_, ?_⟩
    · intro equal
      have classes : owned.val = copy.1.val := Sum.inr.inj equal
      exact copy.1.property (classes ▸ owned.property)
    · intro d fixed roots
      rw [original]
      exact allEdgeReader_bond tree d fixed (rootBlockReader tree d roots) owned.val bond.val

/-- The source coordinate is chosen only from actual STAR geometry,
before dimensions, phases, clocks, original fixed parameters, or Q. -/
def partnerCoordinate
    (shape : (terminalData tree terminal).incidence.PieceIsThree Finset.univ Finset.univ)
    (copy : NonOwnerBondAt tree terminal)
    (star : Definition73StarEdge (terminalData tree terminal).incidence)
    (different : star ≠ nativeStar tree terminal copy) : RootCoordinate tree :=
  Classical.choose (exists_partner_coordinate tree terminal shape copy star different)

theorem partnerCoordinate_spec
    (shape : (terminalData tree terminal).incidence.PieceIsThree Finset.univ Finset.univ)
    (copy : NonOwnerBondAt tree terminal)
    (star : Definition73StarEdge (terminalData tree terminal).incidence)
    (different : star ≠ nativeStar tree terminal copy) :
    rootCoordinateOwner tree (partnerCoordinate tree terminal shape copy star different) = terminal ∧
      partnerCoordinate tree terminal shape copy star different ≠ Sum.inr copy.1.val ∧
      ∀ (d : ℕ) (fixed : Definition73FixedPhaseConfiguration d data.incidence)
        (roots : RootBlocks tree d),
        allEdgeReader tree d fixed (rootBlockReader tree d roots)
          (terminalStarSigmaEquiv tree ⟨terminal, star⟩).val =
            Sum.elim roots.1 roots.2 (partnerCoordinate tree terminal shape copy star different) :=
  Classical.choose_spec (exists_partner_coordinate tree terminal shape copy star different)

/-- Both the original all-edge reader and the SAME actual native terminal
phase read the selected phase exactly, with every signed clock unchanged. -/
theorem partner_inverse_readback
    (shape : (terminalData tree terminal).incidence.PieceIsThree Finset.univ Finset.univ)
    (copy : NonOwnerBondAt tree terminal)
    (star : Definition73StarEdge (terminalData tree terminal).incidence)
    (different : star ≠ nativeStar tree terminal copy)
    (d : ℕ) (fixed : Definition73FixedPhaseConfiguration d data.incidence)
    (times : data.incidence.Atom → ℝ) (phase : PhasePoint d)
    (spectators : {other : RootCoordinate tree //
      other ≠ partnerCoordinate tree terminal shape copy star different} → PhasePoint d) :
    let roots := (rootCoordinateChart tree d
      (partnerCoordinate tree terminal shape copy star different)).symm (phase, spectators)
    allEdgeReader tree d fixed (rootBlockReader tree d roots)
        (terminalStarSigmaEquiv tree ⟨terminal, star⟩).val = phase ∧
      (terminalState tree d fixed
        (starReader tree d (rootBlockReader tree d roots), times) terminal).1 star.val = phase := by
  dsimp only
  have read := (partnerCoordinate_spec tree terminal shape copy star different).2.2 d fixed
    ((rootCoordinateChart tree d
      (partnerCoordinate tree terminal shape copy star different)).symm (phase, spectators))
  rw [inverse_coordinate] at read
  refine ⟨read, ?_⟩
  rw [terminalState_phase_eq_original, terminalOriginalEdge_star]
  exact read

private theorem nativeFixed_eq_root (copy : NonOwnerBondAt tree terminal) (d : ℕ)
    (fixed : Definition73FixedPhaseConfiguration d data.incidence)
    (roots : RootBlocks tree d) (times : data.incidence.Atom → ℝ) :
    terminalFixedParameters tree d fixed
      (terminalMeasurableEquiv tree d (starReader tree d (rootBlockReader tree d roots), times))
      terminal (nativeFixed tree terminal copy) = roots.2 copy.1.val := by
  have read := nativeFixed_eq_classRoot tree terminal copy d fixed
    ((groupedRootJoin tree d).symm roots) times
  have source : groupedBlockReader tree d ((groupedRootJoin tree d).symm roots) =
      rootBlockReader tree d roots := by
    unfold groupedBlockReader
    rw [MeasurableEquiv.apply_symm_apply]
  rw [source] at read
  have groupedRead := groupedRootJoin_class tree d ((groupedRootJoin tree d).symm roots)
    copy.1.val
  rw [MeasurableEquiv.apply_symm_apply] at groupedRead
  exact read.trans groupedRead.symm

/-- Replacing just the partner phase cannot change the actual copied
native fixed anchor: its distinct owner-root remains a literal spectator. -/
theorem nativeFixed_unchanged_under_partner_replacement
    (shape : (terminalData tree terminal).incidence.PieceIsThree Finset.univ Finset.univ)
    (copy : NonOwnerBondAt tree terminal)
    (star : Definition73StarEdge (terminalData tree terminal).incidence)
    (different : star ≠ nativeStar tree terminal copy)
    (d : ℕ) (fixed : Definition73FixedPhaseConfiguration d data.incidence)
    (times : data.incidence.Atom → ℝ) (phase replacement : PhasePoint d)
    (spectators : {other : RootCoordinate tree //
      other ≠ partnerCoordinate tree terminal shape copy star different} → PhasePoint d) :
    let chart := rootCoordinateChart tree d (partnerCoordinate tree terminal shape copy star different)
    terminalFixedParameters tree d fixed
        (terminalMeasurableEquiv tree d
          (starReader tree d (rootBlockReader tree d (chart.symm (phase, spectators))), times))
        terminal (nativeFixed tree terminal copy) =
      terminalFixedParameters tree d fixed
        (terminalMeasurableEquiv tree d
          (starReader tree d (rootBlockReader tree d (chart.symm (replacement, spectators))), times))
        terminal (nativeFixed tree terminal copy) := by
  dsimp only
  rw [nativeFixed_eq_root, nativeFixed_eq_root]
  let other : {other : RootCoordinate tree //
      other ≠ partnerCoordinate tree terminal shape copy star different} :=
    ⟨Sum.inr copy.1.val, (partnerCoordinate_spec tree terminal shape copy star different).2.1.symm⟩
  exact (rootCoordinateChart_inverse_spectator tree d _ phase spectators other).trans
    (rootCoordinateChart_inverse_spectator tree d _ replacement spectators other).symm

/-- The actual presentation producer always makes bottom slot1 a distinct
complementary STAR, in either native fixed-side orientation. In particular
no assumption that the original fixed end was slot0 is supplied. -/
theorem exists_bottom_partner
    (shape : (terminalData tree terminal).incidence.PieceIsThree Finset.univ Finset.univ)
    (copy : NonOwnerBondAt tree terminal)
    (original : (terminalData tree terminal).incidence.Definition73AtomBranchPresentationFamily) :
    ∃ (atom : (terminalData tree terminal).incidence.Atom)
      (presentations : (terminalData tree terminal).incidence.Definition73AtomBranchPresentationFamily)
      (side : Side) (star : Definition73StarEdge (terminalData tree terminal).incidence),
      (terminalData tree terminal).incidence.atomKind atom = .O ∧
      (nativeFixed tree terminal copy).val =
        (if side = .bottom then (presentations atom).bottomEdgeAtSlot 0
          else (presentations atom).topEdgeAtSlot 0) ∧
      (nativeStar tree terminal copy).val =
        (if side = .bottom then (presentations atom).topEdgeAtSlot 0
          else (presentations atom).bottomEdgeAtSlot 0) ∧
      star.val = (presentations atom).bottomEdgeAtSlot 1 ∧
      star ≠ nativeStar tree terminal copy ∧
      (Direct (original atom) (presentations atom) ∨
        SimultaneouslySwapped (original atom) (presentations atom)) := by
  obtain ⟨atom, presentations, side, _one, _only, kind, fixedShape,
    fixedSlot, starSlot, bottom, _top, compared⟩ :=
    exists_native_oneFixed_O_presentation tree terminal shape copy original
  let p := presentations atom
  have bottomEnd : (terminalData tree terminal).incidence.IsBottomEnd (p.bottomEdgeAtSlot 1) :=
    (bottom _).mpr (Or.inr rfl)
  have differentBottom : p.bottomEdgeAtSlot 1 ≠ p.bottomEdgeAtSlot 0 := by
    intro equal
    exact (by decide : (1 : Fin 2) ≠ 0)
      (p.bottomEdgeAtSlot_injective (terminalWellFormed tree terminal).linePathWellFormed equal)
  have differentTop : p.bottomEdgeAtSlot 1 ≠ p.topEdgeAtSlot 0 := by
    intro equal
    exact p.not_isBottomEnd_topEdgeAtSlot (terminalWellFormed tree terminal).linePathWellFormed
      0 (equal ▸ bottomEnd)
  have member : p.bottomEdgeAtSlot 1 ∈ (terminalData tree terminal).incidence.starEdges := by
    by_contra absent
    have isFixed := ((terminalData tree terminal).incidence.not_mem_starEdges_iff_mem_fixedEndEdges
      (p.bottomEdgeAtSlot 1)).mp absent
    have equal := (fixedShape _).mp isFixed
    rw [fixedSlot] at equal
    cases side with
    | bottom => exact differentBottom (by simpa only [ite_true] using equal)
    | top => exact differentTop (by simpa only [reduceCtorEq, ite_false] using equal)
  let star : Definition73StarEdge (terminalData tree terminal).incidence :=
    ⟨p.bottomEdgeAtSlot 1, member⟩
  refine ⟨atom, presentations, side, star, kind, fixedSlot, starSlot, rfl, ?_, compared⟩
  intro equal
  have labels := congrArg Subtype.val equal
  rw [starSlot] at labels
  cases side with
  | bottom => exact differentTop (by simpa only [ite_true] using labels)
  | top => exact differentBottom (by simpa only [reduceCtorEq, ite_false] using labels)

end

end Boltzmann.Molecule.ActualTerminalPartnerSourceChart
