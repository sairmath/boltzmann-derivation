module

public import Boltzmann.Estimates.Section14NextCutOtherCoverage
public import Boltzmann.Estimates.Section14FirstCutComplementVolume

/-!
# Scalar-one ALL-fixed Other volume for the actual next cut

The original first-R ALL-fixed complement splits by the literal next
allocation. The free coordinates and the OWN next Other coordinates are
covered by actual inherited TOPs; no fixed-BOTTOM line is integrated as
an extra old TOP complement. This chart supplies the original physical
14.28/P6.1/Theorem1 continuation with coefficient exactly one.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Section14NextCutOtherVolume

open Classical MeasureTheory
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open RawIncidence.OvSegment GeneralCutInheritedEnds
open RetainedFixedTopDisintegration TerminalCutTopCoordinates TerminalOutputComplementTop
open Section14FirstCutComplementLines Section14FirstCutComplementVolume
open Section14NextCutAllFixedSource Section14NextCutInheritedOther Section14NextCutOtherCoverage
open scoped ENNReal

noncomputable section

private theorem split_free {L A B X : Type*} [MeasurableSpace X]
    (P : L → Prop) (free : {line : L // P line} ≃ A) (fixed : {line : L // ¬ P line} ≃ B)
    (phases : L → X) (line : {line : L // P line}) :
    ((MeasurableEquiv.piEquivPiSubtypeProd (fun _ : L => X) P).trans
      (MeasurableEquiv.prodCongr
        (MeasurableEquiv.piCongrLeft (fun _ : A => X) free)
        (MeasurableEquiv.piCongrLeft (fun _ : B => X) fixed)) phases).1 (free line) = phases line.val := by
  exact MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : A => X) free (fun line => phases line.val) line

private theorem split_fixed {L A B X : Type*} [MeasurableSpace X]
    (P : L → Prop) (free : {line : L // P line} ≃ A) (fixed : {line : L // ¬ P line} ≃ B)
    (phases : L → X) (line : {line : L // ¬ P line}) :
    ((MeasurableEquiv.piEquivPiSubtypeProd (fun _ : L => X) P).trans
      (MeasurableEquiv.prodCongr
        (MeasurableEquiv.piCongrLeft (fun _ : A => X) free)
        (MeasurableEquiv.piCongrLeft (fun _ : B => X) fixed)) phases).2 (fixed line) = phases line.val := by
  exact MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : B => X) fixed (fun line => phases line.val) line

private abbrev firstR (data : MoleculeData) (wf : data.WellFormed)
    (schedule : data.incidence.Definition73AtomLinearization) (last : Fin data.incidence.atomCount) :=
  generalCutOutputData data wf {schedule.atomAt last} false

private abbrev firstRWf (data : MoleculeData) (wf : data.WellFormed)
    (schedule : data.incidence.Definition73AtomLinearization) (last : Fin data.incidence.atomCount) :=
  generalCutOutputData_wellFormed data wf {schedule.atomAt last} false

private abbrev nextRWf (data : MoleculeData) (wf : data.WellFormed)
    (schedule : data.incidence.Definition73AtomLinearization) (last : Fin data.incidence.atomCount)
    (nextSchedule : (firstR data wf schedule last).incidence.Definition73AtomLinearization)
    (nextLast : Fin (firstR data wf schedule last).incidence.atomCount) :=
  generalCutOutputData_wellFormed (firstR data wf schedule last) (firstRWf data wf schedule last)
    {nextSchedule.atomAt nextLast} false

private abbrev nextFreeWf (data : MoleculeData) (wf : data.WellFormed)
    (schedule : data.incidence.Definition73AtomLinearization) (last : Fin data.incidence.atomCount)
    (nextSchedule : (firstR data wf schedule last).incidence.Definition73AtomLinearization)
    (nextLast : Fin (firstR data wf schedule last).incidence.atomCount) :=
  generalCutOutputData_wellFormed (firstR data wf schedule last) (firstRWf data wf schedule last)
    {nextSchedule.atomAt nextLast} true

variable (data : MoleculeData) (wf : data.WellFormed)
  (schedule : data.incidence.Definition73AtomLinearization) (last : Fin data.incidence.atomCount)
  (nextSchedule : (firstR data wf schedule last).incidence.Definition73AtomLinearization)
  (nextLast : Fin (firstR data wf schedule last).incidence.atomCount)

/-- Allocation of an actual first-R ALL-fixed unpinned coordinate. -/
def sourceOtherFree (line : OtherLine data wf schedule last) : Prop :=
  GeneralCutEdgeFree (firstR data wf schedule last) (firstRWf data wf schedule last) ({nextSchedule.atomAt nextLast} : Finset (MoleculeData.incidence (firstR data wf schedule last)).Atom)
    (generalCutTopEndEmbedding (MoleculeData.WellFormed.linePathWellFormed (firstRWf data wf schedule last)) (MoleculeData.WellFormed.parentAcyclic (firstRWf data wf schedule last)) ({nextSchedule.atomAt nextLast} : Finset (MoleculeData.incidence (firstR data wf schedule last)).Atom) ((MoleculeData.WellFormed.linePathWellFormed (firstRWf data wf schedule last)).lineEnds.topEndOf line.val)).val

/-- The actual free-allocated block of the SAME first-R Other carrier. -/
abbrev FreeSourceOtherLine :=
  {line : OtherLine data wf schedule last // sourceOtherFree data wf schedule last nextSchedule nextLast line}

/-- The retained block of the SAME first-R ALL-fixed Other carrier. -/
abbrev FixedSourceOtherLine :=
  {line : OtherLine data wf schedule last // ¬ sourceOtherFree data wf schedule last nextSchedule nextLast line}

private def sourceOtherAsComplement (line : OtherLine data wf schedule last) : ComplementTopLine (MoleculeData.WellFormed.linePathWellFormed (firstRWf data wf schedule last)) :=
  ⟨line.val, by
    intro fixed
    exact line.property ⟨⟨((MoleculeData.WellFormed.linePathWellFormed (firstRWf data wf schedule last)).lineEnds.topEndOf line.val).val, fixed⟩,
      (MoleculeData.WellFormed.linePathWellFormed (firstRWf data wf schedule last)).lineEnds.lineOfEdge_topEndOf line.val⟩⟩

variable (hlast : last.val + 1 = data.incidence.atomCount)
  (fixedAreTop : ∀ edge : data.incidence.Edge,
    edge ∈ data.incidence.fixedEndEdges → data.incidence.IsTopEnd edge)
  (nextTerminal : nextLast.val + 1 = (firstR data wf schedule last).incidence.atomCount)
  (selectedC : (firstR data wf schedule last).incidence.atomKind (nextSchedule.atomAt nextLast) = .C)

include hlast fixedAreTop selectedC in
private def sourceFreeEquiv : FreeSourceOtherLine data wf schedule last nextSchedule nextLast ≃
    FreeOriginalComplementTop (firstR data wf schedule last) (firstRWf data wf schedule last) ({nextSchedule.atomAt nextLast} : Finset (MoleculeData.incidence (firstR data wf schedule last)).Atom) where
  toFun line := ⟨sourceOtherAsComplement data wf schedule last line.val, line.property⟩
  invFun line := ⟨⟨line.val.val, by
    have unpinned := next_free_original_top_unpinned data wf schedule last hlast fixedAreTop
      nextSchedule nextLast selectedC ((MoleculeData.WellFormed.linePathWellFormed (firstRWf data wf schedule last)).lineEnds.topEndOf line.val.val)
      line.val.property (decide_eq_true line.property)
    simpa only [RawIncidence.LineEndWellFormed.lineOfEdge_topEndOf] using unpinned⟩, line.property⟩
  left_inv _ := Subtype.ext (Subtype.ext rfl)
  right_inv _ := Subtype.ext (Subtype.ext rfl)

/-- Literal free-output carrier equivalence, with source frozen lines excluded. -/
def nextFreeOtherLineEquiv : FreeSourceOtherLine data wf schedule last nextSchedule nextLast ≃
    ComplementTopLine (MoleculeData.WellFormed.linePathWellFormed (nextFreeWf data wf schedule last nextSchedule nextLast)) :=
  (sourceFreeEquiv data wf schedule last nextSchedule nextLast hlast fixedAreTop selectedC).trans
    (freeComplementLineEquiv (firstR data wf schedule last) (firstRWf data wf schedule last) nextSchedule nextLast nextTerminal)

private def sourceFixedAllocated (line : FixedSourceOtherLine data wf schedule last nextSchedule nextLast) :
    AllocatedOriginalComplementTop (firstR data wf schedule last) (firstRWf data wf schedule last) ({nextSchedule.atomAt nextLast} : Finset (MoleculeData.incidence (firstR data wf schedule last)).Atom) false :=
  ⟨sourceOtherAsComplement data wf schedule last line.val, decide_eq_false line.property⟩

include nextTerminal in
private def inheritedNextOther : FixedSourceOtherLine data wf schedule last nextSchedule nextLast ↪
    NextOtherLine data wf schedule last nextSchedule nextLast where
  toFun line := ⟨(inheritedOutputComplementLine (firstR data wf schedule last) (firstRWf data wf schedule last) ({nextSchedule.atomAt nextLast} : Finset (MoleculeData.incidence (firstR data wf schedule last)).Atom) false
    (sourceFixedAllocated data wf schedule last nextSchedule nextLast line)).val, by
    apply next_inherited_other_top_unpinned data wf schedule last nextSchedule nextLast nextTerminal
    simpa only [sourceFixedAllocated, sourceOtherAsComplement, RawIncidence.LineEndWellFormed.lineOfEdge_topEndOf] using line.val.property⟩
  inj' := by
    intro first second same
    have native := congrArg (fun line : NextOtherLine data wf schedule last nextSchedule nextLast => line.val) same
    have original := (inheritedOutputComplementLine (firstR data wf schedule last) (firstRWf data wf schedule last) ({nextSchedule.atomAt nextLast} : Finset (MoleculeData.incidence (firstR data wf schedule last)).Atom) false).injective (Subtype.ext native)
    have owners := congrArg (fun line : AllocatedOriginalComplementTop (firstR data wf schedule last) (firstRWf data wf schedule last) ({nextSchedule.atomAt nextLast} : Finset (MoleculeData.incidence (firstR data wf schedule last)).Atom) false => line.val.val) original
    exact Subtype.ext (Subtype.ext owners)

include hlast fixedAreTop selectedC in
private theorem inheritedNextOther_surjective :
    Function.Surjective (inheritedNextOther data wf schedule last nextSchedule nextLast nextTerminal) := by
  intro line
  obtain ⟨original, unpinned, inherited, allocated⟩ := next_other_top_inherited_unpinned
    data wf schedule last hlast fixedAreTop nextSchedule nextLast selectedC line
  let oldLine : OtherLine data wf schedule last := ⟨(MoleculeData.incidence (firstR data wf schedule last)).lineOfEdge original.val, unpinned⟩
  have retained : ¬ sourceOtherFree data wf schedule last nextSchedule nextLast oldLine := by
    change ¬ GeneralCutEdgeFree (firstR data wf schedule last) (firstRWf data wf schedule last) ({nextSchedule.atomAt nextLast} : Finset (MoleculeData.incidence (firstR data wf schedule last)).Atom)
      (generalCutTopEndEmbedding (MoleculeData.WellFormed.linePathWellFormed (firstRWf data wf schedule last)) (MoleculeData.WellFormed.parentAcyclic (firstRWf data wf schedule last)) ({nextSchedule.atomAt nextLast} : Finset (MoleculeData.incidence (firstR data wf schedule last)).Atom)
        ((MoleculeData.WellFormed.linePathWellFormed (firstRWf data wf schedule last)).lineEnds.topEndOf ((MoleculeData.incidence (firstR data wf schedule last)).lineOfEdge original.val))).val
    rw [(MoleculeData.WellFormed.linePathWellFormed (firstRWf data wf schedule last)).lineEnds.topEndOf_lineOfEdge original]
    exact of_decide_eq_false allocated
  let source : FixedSourceOtherLine data wf schedule last nextSchedule nextLast := ⟨oldLine, retained⟩
  refine ⟨source, ?_⟩
  apply Subtype.ext
  have sameTop : (MoleculeData.WellFormed.linePathWellFormed (nextRWf data wf schedule last nextSchedule nextLast)).lineEnds.topEndOf
      (inheritedNextOther data wf schedule last nextSchedule nextLast nextTerminal source).val =
        (MoleculeData.WellFormed.linePathWellFormed (nextRWf data wf schedule last nextSchedule nextLast)).lineEnds.topEndOf line.val := by
    change (MoleculeData.WellFormed.linePathWellFormed (nextRWf data wf schedule last nextSchedule nextLast)).lineEnds.topEndOf
      (inheritedOutputComplementLine (firstR data wf schedule last) (firstRWf data wf schedule last) ({nextSchedule.atomAt nextLast} : Finset (MoleculeData.incidence (firstR data wf schedule last)).Atom) false
        (sourceFixedAllocated data wf schedule last nextSchedule nextLast source)).val = _
    rw [inheritedOutputComplementLine_top]
    apply (generalCutOutputRealization (firstR data wf schedule last) (firstRWf data wf schedule last) ({nextSchedule.atomAt nextLast} : Finset (MoleculeData.incidence (firstR data wf schedule last)).Atom) false).topEndEquiv.symm.injective
    apply Subtype.ext
    rw [inheritedOutputTop_readback]
    change generalCutTopEndEmbedding (MoleculeData.WellFormed.linePathWellFormed (firstRWf data wf schedule last)) (MoleculeData.WellFormed.parentAcyclic (firstRWf data wf schedule last)) ({nextSchedule.atomAt nextLast} : Finset (MoleculeData.incidence (firstR data wf schedule last)).Atom)
      ((MoleculeData.WellFormed.linePathWellFormed (firstRWf data wf schedule last)).lineEnds.topEndOf ((MoleculeData.incidence (firstR data wf schedule last)).lineOfEdge original.val)) = _
    rw [(MoleculeData.WellFormed.linePathWellFormed (firstRWf data wf schedule last)).lineEnds.topEndOf_lineOfEdge original]
    exact inherited.symm
  have owners := congrArg (fun top : (MoleculeData.incidence (generalCutOutputData (firstR data wf schedule last) (firstRWf data wf schedule last) {nextSchedule.atomAt nextLast} false)).TopEnd => (MoleculeData.incidence (generalCutOutputData (firstR data wf schedule last) (firstRWf data wf schedule last) {nextSchedule.atomAt nextLast} false)).lineOfEdge top.val) sameTop
  simpa only [RawIncidence.LineEndWellFormed.lineOfEdge_topEndOf] using owners

/-- The complete retained coordinate block equals the OWN next Other carrier. -/
def nextFixedOtherLineEquiv : FixedSourceOtherLine data wf schedule last nextSchedule nextLast ≃
    NextOtherLine data wf schedule last nextSchedule nextLast :=
  Equiv.ofBijective (inheritedNextOther data wf schedule last nextSchedule nextLast nextTerminal)
    ⟨(inheritedNextOther data wf schedule last nextSchedule nextLast nextTerminal).injective,
      inheritedNextOther_surjective data wf schedule last nextSchedule nextLast hlast fixedAreTop nextTerminal selectedC⟩

attribute [irreducible] nextFreeOtherLineEquiv nextFixedOtherLineEquiv

/-- Actual next free complement outside and OWN next Other volume inside. -/
def nextOtherSplit (d : ℕ) : OtherPhase data wf schedule last d ≃ᵐ
    ComplementTopPhase d (MoleculeData.WellFormed.linePathWellFormed (nextFreeWf data wf schedule last nextSchedule nextLast)) × NextOtherPhase data wf schedule last nextSchedule nextLast d :=
  (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : OtherLine data wf schedule last => PhasePoint d)
    (sourceOtherFree data wf schedule last nextSchedule nextLast)).trans
    (MeasurableEquiv.prodCongr
      (MeasurableEquiv.piCongrLeft (fun _ : ComplementTopLine (MoleculeData.WellFormed.linePathWellFormed (nextFreeWf data wf schedule last nextSchedule nextLast)) => PhasePoint d)
        (nextFreeOtherLineEquiv data wf schedule last nextSchedule nextLast hlast fixedAreTop nextTerminal selectedC))
      (MeasurableEquiv.piCongrLeft (fun _ : NextOtherLine data wf schedule last nextSchedule nextLast => PhasePoint d)
        (nextFixedOtherLineEquiv data wf schedule last nextSchedule nextLast hlast fixedAreTop nextTerminal selectedC)))

variable {d : ℕ}

/-- Every inherited free coordinate reads the SAME original Other phase. -/
theorem next_other_free_readback
    (phases : OtherPhase data wf schedule last d)
    (line : FreeSourceOtherLine data wf schedule last nextSchedule nextLast) :
    (nextOtherSplit data wf schedule last nextSchedule nextLast hlast fixedAreTop nextTerminal selectedC d phases).1
      (nextFreeOtherLineEquiv data wf schedule last nextSchedule nextLast hlast fixedAreTop nextTerminal selectedC line) =
        phases line.val := by
  simpa only [nextOtherSplit] using split_free (sourceOtherFree data wf schedule last nextSchedule nextLast)
    (nextFreeOtherLineEquiv data wf schedule last nextSchedule nextLast hlast fixedAreTop nextTerminal selectedC)
    (nextFixedOtherLineEquiv data wf schedule last nextSchedule nextLast hlast fixedAreTop nextTerminal selectedC)
    phases line

/-- Every inherited retained coordinate reads the SAME original Other phase. -/
theorem next_other_fixed_readback
    (phases : OtherPhase data wf schedule last d)
    (line : FixedSourceOtherLine data wf schedule last nextSchedule nextLast) :
    (nextOtherSplit data wf schedule last nextSchedule nextLast hlast fixedAreTop nextTerminal selectedC d phases).2
      (nextFixedOtherLineEquiv data wf schedule last nextSchedule nextLast hlast fixedAreTop nextTerminal selectedC line) =
        phases line.val := by
  simpa only [nextOtherSplit] using split_fixed (sourceOtherFree data wf schedule last nextSchedule nextLast)
    (nextFreeOtherLineEquiv data wf schedule last nextSchedule nextLast hlast fixedAreTop nextTerminal selectedC)
    (nextFixedOtherLineEquiv data wf schedule last nextSchedule nextLast hlast fixedAreTop nextTerminal selectedC)
    phases line

private instance phase_sigmaFinite : SigmaFinite (volume : Measure (PhasePoint d)) := by
  change SigmaFinite ((volume : Measure (Position d)).prod (volume : Measure (Velocity d)))
  infer_instance

/-- Scalar is exactly one on all actual finite coordinate carriers. -/
theorem measurePreserving_nextOtherSplit (d : ℕ) :
    MeasurePreserving (nextOtherSplit data wf schedule last nextSchedule nextLast hlast fixedAreTop nextTerminal selectedC d)
      (volume : Measure (OtherPhase data wf schedule last d))
      ((volume : Measure (ComplementTopPhase d (MoleculeData.WellFormed.linePathWellFormed (nextFreeWf data wf schedule last nextSchedule nextLast)))).prod
        (volume : Measure (NextOtherPhase data wf schedule last nextSchedule nextLast d))) := by
  have split := volume_preserving_piEquivPiSubtypeProd
    (fun _ : OtherLine data wf schedule last => PhasePoint d)
    (sourceOtherFree data wf schedule last nextSchedule nextLast)
  have free := volume_measurePreserving_piCongrLeft
    (fun _ : ComplementTopLine (MoleculeData.WellFormed.linePathWellFormed (nextFreeWf data wf schedule last nextSchedule nextLast)) => PhasePoint d)
    (nextFreeOtherLineEquiv data wf schedule last nextSchedule nextLast hlast fixedAreTop nextTerminal selectedC)
  have other := volume_measurePreserving_piCongrLeft
    (fun _ : NextOtherLine data wf schedule last nextSchedule nextLast => PhasePoint d)
    (nextFixedOtherLineEquiv data wf schedule last nextSchedule nextLast hlast fixedAreTop nextTerminal selectedC)
  exact (free.prod other).comp split

/-- Arbitrary SAME original NN test transports with actual free output outside. -/
theorem original_other_volume_eq_next_cut
    {Q : OtherPhase data wf schedule last d → ℝ≥0∞} (hQ : Measurable Q) :
    (∫⁻ phases, Q phases ∂(volume : Measure (OtherPhase data wf schedule last d))) =
      ∫⁻ free, ∫⁻ other,
        Q ((nextOtherSplit data wf schedule last nextSchedule nextLast hlast fixedAreTop nextTerminal selectedC d).symm (free, other))
        ∂(volume : Measure (NextOtherPhase data wf schedule last nextSchedule nextLast d))
        ∂(volume : Measure (ComplementTopPhase d (MoleculeData.WellFormed.linePathWellFormed (nextFreeWf data wf schedule last nextSchedule nextLast)))) := by
  let split := nextOtherSplit data wf schedule last nextSchedule nextLast hlast fixedAreTop nextTerminal selectedC d
  letI : SigmaFinite (volume : Measure (NextOtherPhase data wf schedule last nextSchedule nextLast d)) := by
    rw [volume_pi]
    exact Measure.pi.sigmaFinite _
  have transported := (measurePreserving_nextOtherSplit data wf schedule last nextSchedule nextLast
    hlast fixedAreTop nextTerminal selectedC d).lintegral_comp (hQ.comp split.symm.measurable)
  calc
    _ = ∫⁻ pair : ComplementTopPhase d (MoleculeData.WellFormed.linePathWellFormed (nextFreeWf data wf schedule last nextSchedule nextLast)) × NextOtherPhase data wf schedule last nextSchedule nextLast d,
        Q (split.symm pair)
        ∂((volume : Measure (ComplementTopPhase d (MoleculeData.WellFormed.linePathWellFormed (nextFreeWf data wf schedule last nextSchedule nextLast)))).prod
          (volume : Measure (NextOtherPhase data wf schedule last nextSchedule nextLast d))) := by
      simpa only [split, Function.comp_def, MeasurableEquiv.symm_apply_apply] using transported
    _ = _ := lintegral_prod _ (hQ.comp split.symm.measurable).aemeasurable

end
end Boltzmann.Molecule.Section14NextCutOtherVolume
