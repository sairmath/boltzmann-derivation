module

public import Boltzmann.Molecule.Section14FixedTopOSiteLeaf

/-!
# The complementary-top coordinates of an O-site cut (node B4)

Locked arXiv:2408.07818v3, Definition 8.12 and Proposition 8.14 (printed
pp. 71--73). Cut every atom but an O-site `site` as free. The original
complementary tops split into the free-allocated tops `u`, the tops `b` of
the `BLine`s (fixed-allocated lines over a bottom bond of the site) and the
tops `w` of the `ULine`s (fixed-allocated lines over a bottom end of the site)
(`oOriginalSplit`). The free output's complementary tops split into the same
`u` and one new top per `BLine` (`oFreeSplit`). Both splits preserve the
native volumes.

No measure, contact or source identity is assumed or asserted here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Section14FixedTopOSite

open Classical MeasureTheory
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutOutputCarriers MoleculeData.GeneralCutOutputFactors
open RawIncidence.OvSegment RawIncidence.OvSegment.AffectedSegmentPorts
open RetainedFixedTopDisintegration TerminalCutTopCoordinates
open TerminalOutputComplementTop TerminalOutputTopVolume
open RegularJointBackwardAssembly BackwardRawTopReadback
open MixedFixedRootComposition MixedFixedRootCompositionTopFixed Section14FixedTopCutStepLaw
open scoped ENNReal

noncomputable section

section Split

variable (data : MoleculeData) (wf : data.WellFormed) (site : data.incidence.Atom)

local notation "S" => Finset.univ.erase site
local notation "hp" => wf.linePathWellFormed
local notation "OutT" =>
  MoleculeData.incidence (generalCutOutputData data wf (Finset.univ.erase site) true)
local notation "freePath" =>
  MoleculeData.WellFormed.linePathWellFormed
    (generalCutOutputData_wellFormed data wf (Finset.univ.erase site) true)

variable {d : ℕ}

private instance phaseVolume_sigmaFinite : SigmaFinite (volume : Measure (PhasePoint d)) := by
  change SigmaFinite ((volume : Measure (Position d)).prod (volume : Measure (Velocity d)))
  infer_instance

/-! ## The original complementary tops -/

/-- The fixed-allocated original complementary lines are the `BLine`s and the
`ULine`s. -/
def oFixedLineSplit : BLine data wf site ⊕ ULine data wf site ≃ FixedOriginalComplementTop data wf S :=
  Equiv.sumCompl (fun line : FixedOriginalComplementTop data wf S =>
    data.incidence.edgeForm (data.incidence.portEdge (fixedLineBottomPort data wf site line)) = .bond)

/-- The fixed-allocated tops split into the `BLine` and `ULine` tops. -/
def oFixedTopSplit (d : ℕ) :
    (FixedOriginalComplementTop data wf S → PhasePoint d) ≃ᵐ
      (BLine data wf site → PhasePoint d) × (ULine data wf site → PhasePoint d) :=
  (MeasurableEquiv.piCongrLeft (fun _ : FixedOriginalComplementTop data wf S => PhasePoint d)
    (oFixedLineSplit data wf site)).symm.trans
    (MeasurableEquiv.sumPiEquivProdPi
      (fun _ : BLine data wf site ⊕ ULine data wf site => PhasePoint d))

theorem measurePreserving_oFixedTopSplit (d : ℕ) :
    MeasurePreserving (oFixedTopSplit data wf site d)
      (volume : Measure (FixedOriginalComplementTop data wf S → PhasePoint d))
      ((volume : Measure (BLine data wf site → PhasePoint d)).prod
        (volume : Measure (ULine data wf site → PhasePoint d))) := by
  have congr := (volume_measurePreserving_piCongrLeft
    (fun _ : FixedOriginalComplementTop data wf S => PhasePoint d)
    (oFixedLineSplit data wf site)).symm
  have sum := volume_measurePreserving_sumPiEquivProdPi
    (fun _ : BLine data wf site ⊕ ULine data wf site => PhasePoint d)
  exact sum.comp congr

theorem oFixedTopSplit_symm_bLine (b : BLine data wf site → PhasePoint d)
    (w : ULine data wf site → PhasePoint d) (line : BLine data wf site) :
    (oFixedTopSplit data wf site d).symm (b, w) line.val = b line := by
  change MeasurableEquiv.piCongrLeft (fun _ : FixedOriginalComplementTop data wf S => PhasePoint d)
    (oFixedLineSplit data wf site) ((MeasurableEquiv.sumPiEquivProdPi _).symm (b, w))
    (oFixedLineSplit data wf site (.inl line)) = _
  rw [MeasurableEquiv.piCongrLeft_apply_apply]
  rfl

theorem oFixedTopSplit_symm_uLine (b : BLine data wf site → PhasePoint d)
    (w : ULine data wf site → PhasePoint d) (line : ULine data wf site) :
    (oFixedTopSplit data wf site d).symm (b, w) line.val = w line := by
  change MeasurableEquiv.piCongrLeft (fun _ : FixedOriginalComplementTop data wf S => PhasePoint d)
    (oFixedLineSplit data wf site) ((MeasurableEquiv.sumPiEquivProdPi _).symm (b, w))
    (oFixedLineSplit data wf site (.inr line)) = _
  rw [MeasurableEquiv.piCongrLeft_apply_apply]
  rfl

/-- **The original complementary tops** split into the free-allocated tops
`u`, the `BLine` tops `b` and the `ULine` tops `w`. -/
def oOriginalSplit (d : ℕ) :
    ComplementTopPhase d hp ≃ᵐ
      (FreeOriginalComplementTop data wf S → PhasePoint d) ×
        ((BLine data wf site → PhasePoint d) × (ULine data wf site → PhasePoint d)) :=
  (nativeComplementTopSplit data wf S d).trans
    (MeasurableEquiv.prodCongr (MeasurableEquiv.refl _) (oFixedTopSplit data wf site d))

theorem measurePreserving_oOriginalSplit (d : ℕ) :
    MeasurePreserving (oOriginalSplit data wf site d)
      (volume : Measure (ComplementTopPhase d hp))
      ((volume : Measure (FreeOriginalComplementTop data wf S → PhasePoint d)).prod
        ((volume : Measure (BLine data wf site → PhasePoint d)).prod
          (volume : Measure (ULine data wf site → PhasePoint d)))) :=
  ((MeasurePreserving.id _).prod (measurePreserving_oFixedTopSplit data wf site d)).comp
    (measurePreserving_nativeComplementTopSplit data wf S d)

theorem oOriginalSplit_symm_free (u : FreeOriginalComplementTop data wf S → PhasePoint d)
    (b : BLine data wf site → PhasePoint d) (w : ULine data wf site → PhasePoint d)
    (line : FreeOriginalComplementTop data wf S) :
    (oOriginalSplit data wf site d).symm (u, (b, w)) line.val = u line := by
  change (nativeComplementTopSplit data wf S d).symm
    ((MeasurableEquiv.prodCongr (MeasurableEquiv.refl _) _).symm (u, (b, w))) line.val = _
  exact nativeComplementTopSplit_symm_free data wf S _ _ line

theorem oOriginalSplit_symm_fixed (u : FreeOriginalComplementTop data wf S → PhasePoint d)
    (b : BLine data wf site → PhasePoint d) (w : ULine data wf site → PhasePoint d)
    (line : FixedOriginalComplementTop data wf S) :
    (oOriginalSplit data wf site d).symm (u, (b, w)) line.val =
      (oFixedTopSplit data wf site d).symm (b, w) line := by
  change (nativeComplementTopSplit data wf S d).symm
    ((MeasurableEquiv.prodCongr (MeasurableEquiv.refl _) _).symm (u, (b, w))) line.val = _
  exact nativeComplementTopSplit_symm_fixed data wf S _ _ line

theorem oOriginalSplit_symm_bLine (u : FreeOriginalComplementTop data wf S → PhasePoint d)
    (b : BLine data wf site → PhasePoint d) (w : ULine data wf site → PhasePoint d)
    (line : BLine data wf site) :
    (oOriginalSplit data wf site d).symm (u, (b, w)) line.val.val = b line := by
  rw [oOriginalSplit_symm_fixed data wf site u b w line.val, oFixedTopSplit_symm_bLine]

theorem oOriginalSplit_symm_uLine (u : FreeOriginalComplementTop data wf S → PhasePoint d)
    (b : BLine data wf site → PhasePoint d) (w : ULine data wf site → PhasePoint d)
    (line : ULine data wf site) :
    (oOriginalSplit data wf site d).symm (u, (b, w)) line.val.val = w line := by
  rw [oOriginalSplit_symm_fixed data wf site u b w line.val, oFixedTopSplit_symm_uLine]

/-- A complementary-top assignment equals `oOriginalSplit⁻¹ (u, b, w)` exactly
when it reads `u`, `b` and `w` on the three kinds of lines. -/
theorem oOriginalComplement_iff (u : FreeOriginalComplementTop data wf S → PhasePoint d)
    (b : BLine data wf site → PhasePoint d) (w : ULine data wf site → PhasePoint d)
    (tops : ComplementTopLine hp → PhasePoint d) :
    (∀ line, tops line = (oOriginalSplit data wf site d).symm (u, (b, w)) line) ↔
      (∀ line : FreeOriginalComplementTop data wf S, tops line.val = u line) ∧
        (∀ line : BLine data wf site, tops line.val.val = b line) ∧
        ∀ line : ULine data wf site, tops line.val.val = w line := by
  constructor
  · intro all
    refine ⟨fun line => ?_, fun line => ?_, fun line => ?_⟩
    · rw [all, oOriginalSplit_symm_free]
    · rw [all, oOriginalSplit_symm_bLine]
    · rw [all, oOriginalSplit_symm_uLine]
  · rintro ⟨free, bTops, uTops⟩ line
    by_cases allocated : OriginalComplementTopFree data wf S line
    · have value := free ⟨line, allocated⟩
      rw [← oOriginalSplit_symm_free data wf site u b w ⟨line, allocated⟩] at value
      exact value
    · obtain ⟨index, same⟩ := (oFixedLineSplit data wf site).surjective ⟨line, allocated⟩
      have lineEq : line = (oFixedLineSplit data wf site index).val := by rw [same]
      rcases index with bLine | uLine
      · have value := bTops bLine
        rw [← oOriginalSplit_symm_bLine data wf site u b w bLine] at value
        rw [lineEq]
        exact value
      · have value := uTops uLine
        rw [← oOriginalSplit_symm_uLine data wf site u b w uLine] at value
        rw [lineEq]
        exact value

/-! ## The free output's complementary tops -/

/-- Index of the free output's complementary lines at an O-site: inherited,
then one new top per `BLine`. -/
def oFreeIndexEquiv (kind : data.incidence.atomKind site = .O)
    (pins : ∀ p q : data.incidence.Port, data.incidence.portAtom p = site →
      data.incidence.SerialPortsAt p q → data.incidence.portSide q = .bottom →
      data.incidence.edgeForm (data.incidence.portEdge q) = .bond →
      data.incidence.edgeForm (data.incidence.portEdge p) ≠ .nonemptyEnd .fixed) :
    FreeOriginalComplementTop data wf S ⊕ BLine data wf site ≃ ComplementTopLine freePath :=
  (Equiv.sumCongr (freeAllocatedOriginalComplementEquiv data wf S) (Equiv.refl _)).trans
    (freeLineEquiv data wf site kind pins)

/-- **The free output's complementary tops split** into the inherited tops `u`
and the new tops `b` of the `BLine`s. -/
def oFreeSplit (kind : data.incidence.atomKind site = .O)
    (pins : ∀ p q : data.incidence.Port, data.incidence.portAtom p = site →
      data.incidence.SerialPortsAt p q → data.incidence.portSide q = .bottom →
      data.incidence.edgeForm (data.incidence.portEdge q) = .bond →
      data.incidence.edgeForm (data.incidence.portEdge p) ≠ .nonemptyEnd .fixed) (d : ℕ) :
    ComplementTopPhase d freePath ≃ᵐ
      (FreeOriginalComplementTop data wf S → PhasePoint d) × (BLine data wf site → PhasePoint d) :=
  (MeasurableEquiv.piCongrLeft (fun _ : ComplementTopLine freePath => PhasePoint d)
    (oFreeIndexEquiv data wf site kind pins)).symm.trans
    (MeasurableEquiv.sumPiEquivProdPi
      (fun _ : FreeOriginalComplementTop data wf S ⊕ BLine data wf site => PhasePoint d))

theorem measurePreserving_oFreeSplit (kind : data.incidence.atomKind site = .O)
    (pins : ∀ p q : data.incidence.Port, data.incidence.portAtom p = site →
      data.incidence.SerialPortsAt p q → data.incidence.portSide q = .bottom →
      data.incidence.edgeForm (data.incidence.portEdge q) = .bond →
      data.incidence.edgeForm (data.incidence.portEdge p) ≠ .nonemptyEnd .fixed) (d : ℕ) :
    MeasurePreserving (oFreeSplit data wf site kind pins d)
      (volume : Measure (ComplementTopPhase d freePath))
      ((volume : Measure (FreeOriginalComplementTop data wf S → PhasePoint d)).prod
        (volume : Measure (BLine data wf site → PhasePoint d))) := by
  have congr := (volume_measurePreserving_piCongrLeft
    (fun _ : ComplementTopLine freePath => PhasePoint d)
    (oFreeIndexEquiv data wf site kind pins)).symm
  have sum := volume_measurePreserving_sumPiEquivProdPi
    (fun _ : FreeOriginalComplementTop data wf S ⊕ BLine data wf site => PhasePoint d)
  exact sum.comp congr

theorem oFreeSplit_symm_inherited (kind : data.incidence.atomKind site = .O)
    (pins : ∀ p q : data.incidence.Port, data.incidence.portAtom p = site →
      data.incidence.SerialPortsAt p q → data.incidence.portSide q = .bottom →
      data.incidence.edgeForm (data.incidence.portEdge q) = .bond →
      data.incidence.edgeForm (data.incidence.portEdge p) ≠ .nonemptyEnd .fixed)
    (u : FreeOriginalComplementTop data wf S → PhasePoint d) (b : BLine data wf site → PhasePoint d)
    (line : FreeOriginalComplementTop data wf S) :
    (oFreeSplit data wf site kind pins d).symm (u, b)
        (inheritedOutputComplementLine data wf S true
          (freeAllocatedOriginalComplementEquiv data wf S line)) = u line := by
  change MeasurableEquiv.piCongrLeft (fun _ : ComplementTopLine freePath => PhasePoint d)
    (oFreeIndexEquiv data wf site kind pins)
    ((MeasurableEquiv.sumPiEquivProdPi _).symm (u, b))
    (oFreeIndexEquiv data wf site kind pins (.inl line)) = _
  rw [MeasurableEquiv.piCongrLeft_apply_apply]
  rfl

theorem oFreeSplit_symm_new (kind : data.incidence.atomKind site = .O)
    (pins : ∀ p q : data.incidence.Port, data.incidence.portAtom p = site →
      data.incidence.SerialPortsAt p q → data.incidence.portSide q = .bottom →
      data.incidence.edgeForm (data.incidence.portEdge q) = .bond →
      data.incidence.edgeForm (data.incidence.portEdge p) ≠ .nonemptyEnd .fixed)
    (u : FreeOriginalComplementTop data wf S → PhasePoint d) (b : BLine data wf site → PhasePoint d)
    (line : BLine data wf site) :
    (oFreeSplit data wf site kind pins d).symm (u, b) (bLineTopLine data wf site line) = b line := by
  change MeasurableEquiv.piCongrLeft (fun _ : ComplementTopLine freePath => PhasePoint d)
    (oFreeIndexEquiv data wf site kind pins)
    ((MeasurableEquiv.sumPiEquivProdPi _).symm (u, b))
    (oFreeIndexEquiv data wf site kind pins (.inr line)) = _
  rw [MeasurableEquiv.piCongrLeft_apply_apply]
  rfl

/-- A free state has the top boundary `(inheritedFixed, oFreeSplit⁻¹(u, b))`
exactly when its fixed tops, inherited complementary tops and new `BLine` tops
are `inheritedFixed`, `u` and `b`. -/
theorem oFreeTop_iff (kind : data.incidence.atomKind site = .O)
    (pins : ∀ p q : data.incidence.Port, data.incidence.portAtom p = site →
      data.incidence.SerialPortsAt p q → data.incidence.portSide q = .bottom →
      data.incidence.edgeForm (data.incidence.portEdge q) = .bond →
      data.incidence.edgeForm (data.incidence.portEdge p) ≠ .nonemptyEnd .fixed)
    (fixed : Definition73FixedPhaseConfiguration d data.incidence)
    (u : FreeOriginalComplementTop data wf S → PhasePoint d) (b : BLine data wf site → PhasePoint d)
    (free : Definition73AllEdgeRealAssociatedVariables d (OutT)) :
    originalTopReader freePath free =
        (topSplit freePath).symm ((fun edge => inheritedFixed data wf S d fixed ⟨edge.1.1, edge.2⟩),
          (oFreeSplit data wf site kind pins d).symm (u, b)) ↔
      fixedTopReader free = (fun edge => inheritedFixed data wf S d fixed ⟨edge.1.1, edge.2⟩) ∧
        (∀ line : FreeOriginalComplementTop data wf S,
          free.1 ((freePath).lineEnds.topEndOf (inheritedOutputComplementLine data wf S true
            (freeAllocatedOriginalComplementEquiv data wf S line)).1).1 = u line) ∧
        ∀ line : BLine data wf site,
          free.1 (newOutputTopOf data wf site (bLineClass data wf site line)
            (bLineClass_zero data wf site line)).val = b line := by
  rw [originalTopReader_eq_topSplit_symm_iff]
  constructor
  · rintro ⟨fixedRead, complement⟩
    refine ⟨fixedRead, fun line => ?_, fun line => ?_⟩
    · exact (complement _).trans (oFreeSplit_symm_inherited data wf site kind pins u b line)
    · have value := complement (bLineTopLine data wf site line)
      rw [bLineTopLine_top, oFreeSplit_symm_new] at value
      exact value
  · rintro ⟨fixedRead, inherited, new⟩
    refine ⟨fixedRead, fun line => ?_⟩
    obtain ⟨index, rfl⟩ := (oFreeIndexEquiv data wf site kind pins).surjective line
    rcases index with source | bLine
    · change free.1 ((freePath).lineEnds.topEndOf (inheritedOutputComplementLine data wf S true
          (freeAllocatedOriginalComplementEquiv data wf S source)).1).1 = _
      rw [inherited source]
      exact (oFreeSplit_symm_inherited data wf site kind pins u b source).symm
    · change free.1 ((freePath).lineEnds.topEndOf (bLineTopLine data wf site bLine).1).1 = _
      rw [bLineTopLine_top, new bLine]
      exact (oFreeSplit_symm_new data wf site kind pins u b bLine).symm

end Split

end

end Boltzmann.Molecule.Section14FixedTopOSite
