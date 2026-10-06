module

public import Boltzmann.Molecule.MixedFixedRootCompositionTopFixedLaw

/-!
# One-sided fixed-leaf cut steps of a fixed-top source (Section 14.3, node B4)

Locked arXiv:2408.07818v3: Definition 8.3 (cutting), Definition 8.12
(transformation of associated variables), Proposition 8.14, Definition 8.16
and (8.7), Proposition 8.18 (printed pp. 68--74), Remark 8.15 (p. 73), and the
root convention of Section 14 (p. 169): the root top end is fixed, every other
end is free.

Stage B (`MixedFixedRootCompositionTopFixedLaw`) proves, at EVERY fixed tuple,
the step law of a fixed-top source `Y` cut at a CHILDLESS atom: the free output
`Y \ {site}` keeps only inherited (top) fixed ends, the fixed output `{site}`
receives copies at its top ports only, and the composition of the two native
top laws is the native top law of `Y` (`topStep_law`).

A DOWN cutting sequence (Definition 12.1, dual of UP) of Section 14.3 Point 5
also cuts atoms whose copied ends lie at their BOTTOM ports: within `S_n`
(ancestors of the highest degree-3 atom `n`) the lowest atom is cut first, so
its parents receive bottom copies. Re-associated in printed cut order
(Definition 8.16), every such atom is the LAST atom of the free output formed
by the atoms cut before it, together with itself; that free output is a free
output of the original fixed-top source, hence itself fixed-top
(`freeOutput_fixedEndsAreTop`). So each atom of the cut order is one fixed-leaf
step of a FIXED-TOP source, whose fixed output has one-sided fixed ends:

* top-sided (the site is childless): Stage B's `topStep_law`;
* bottom-sided (the site is PARENTLESS and carries no original fixed end, so
  every fixed end of the single-atom fixed output is a bottom copy): the step
  `FixedTopBottomPeelStatement`, whose leaf law is the native retained
  fixed-BOTTOM law (forward raw law) at the copied bottom boundary. It is
  proved in `Section14FixedTopBottomPeelLaw` from the parentless cut geometry,
  a fiber identity in reversed order, a Tonelli swap and the single-atom
  Liouville identity (the native top and bottom disintegrations of the same
  regular joint law of the leaf).

`SidedSpine` records such a sequence of one-sided fixed-leaf peels on an
existing actual cut tree; `sidedSpineKernel` is its composition kernel, built
from genuine cut steps, one-sided native leaf laws and recovery maps only.

An O-atom site may also carry bonds on both sides (`OSitePeel`): every line
through it is untouched, pinned from one side, or serial (cut atoms above and
below), and no line carries a fixed top end at the site over a bottom bond. Its
single-atom fixed output is then pinned on both sides (one top and one bottom
fixed end on different lines: `pinnedOKernel`, the native raw forward law at
the pinned bottom boundary) or bottom-sided (`fixedSideKernel … .bottom`); the step law
`FixedTopOSitePeelStatement` uses `oSiteLeafKernel`, which picks between them.

Proved here: `sidedSpineKernel_eq_of_laws`, the composition law of every sided
spine of a fixed-top source at EVERY fixed tuple, from the two step statements
`FixedTopBottomPeelStatement` and `FixedTopOSitePeelStatement` (Stage B supplies
the top steps).

Not claimed here: any estimate, any signed/`L¹` statement.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Section14FixedTopCutStepLaw

open Classical MeasureTheory ProbabilityTheory
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open ActualProfileCutTree ActualNativeFreeSpine
open MixedFixedRootComposition MixedFixedRootCompositionTopFixed
open scoped ENNReal

noncomputable section

/-! ## One-sided boundaries -/

/-- Every fixed end is a bottom end. -/
def FixedEndsAreBottom (data : MoleculeData) : Prop :=
  ∀ edge : data.incidence.Edge, edge ∈ data.incidence.fixedEndEdges →
    data.incidence.IsBottomEnd edge

/-- Every fixed end lies on the given side. -/
def FixedEndsOnSide (data : MoleculeData) : Side → Prop
  | .top => FixedEndsAreTop data
  | .bottom => FixedEndsAreBottom data

/-- A parentless site: every bond at the site is at one of its BOTTOM ports,
so the site is the child of no atom (dual of `Childless`). -/
def Parentless (data : MoleculeData) (site : data.incidence.Atom) : Prop :=
  ∀ port : data.incidence.Port, data.incidence.portAtom port = site →
    data.incidence.edgeForm (data.incidence.portEdge port) = .bond →
      data.incidence.portSide port = .bottom

/-- The site carries no original fixed end. -/
def NoFixedAt (data : MoleculeData) (site : data.incidence.Atom) : Prop :=
  ∀ port : data.incidence.Port, data.incidence.portAtom port = site →
    data.incidence.edgeForm (data.incidence.portEdge port) ≠ .nonemptyEnd .fixed

local notation "Out" data:max wf:max selection:max side:max =>
  generalCutOutputData data wf selection side

/-! ## The new one-step law -/

/-- **Target (a): the bottom-sided fixed-leaf step of a fixed-top source, at
EVERY fixed tuple.** Cut every atom but a PARENTLESS `site` (every bond at the
site is at a bottom port) carrying no original fixed end as free. The
single-atom fixed output then has only bottom fixed ends (one copy per broken
maximal ov-segment, no simple pair). The free output's native top law at its
inherited fixed input, followed by the leaf's native BOTTOM law at the copied
boundary of the SAME free state, with recovery, is the source's native top
law. Proved in `Section14FixedTopBottomPeelLaw` (`bottomPeel_law`), for C and
O sites alike. -/
def FixedTopBottomPeelStatement : Prop :=
  ∀ (data : MoleculeData) (wf : data.WellFormed) (site : data.incidence.Atom),
    FixedEndsAreTop data → Parentless data site → NoFixedAt data site →
    ∀ (d : ℕ), 0 < d → ∀ (epsilon : ℝ), 0 < epsilon →
    ∀ fixed : Definition73FixedPhaseConfiguration d data.incidence,
      topStepKernel data wf (Finset.univ.erase site) d
          (fixedSideKernel (Out data wf (Finset.univ.erase site) true)
            (generalCutOutputData_wellFormed data wf (Finset.univ.erase site) true)
            (canonicalFamily (generalCutOutputData_wellFormed data wf (Finset.univ.erase site) true))
            .top d epsilon)
          (fixedSideKernel (Out data wf (Finset.univ.erase site) false)
            (generalCutOutputData_wellFormed data wf (Finset.univ.erase site) false)
            (canonicalFamily (generalCutOutputData_wellFormed data wf (Finset.univ.erase site) false))
            .bottom d epsilon) fixed =
        fixedSideKernel data wf (canonicalFamily wf) .top d epsilon fixed

/-! ## O-site peels -/

/-- **An O-site peel**: the site is an O-atom with a bond at a bottom port (it is
not childless), and no line through it carries a fixed top end at the site over
a bottom bond. Lines may be untouched, pinned from one side, or serial (bonds at
both serial ports). -/
def OSitePeel (data : MoleculeData) (site : data.incidence.Atom) : Prop :=
  data.incidence.atomKind site = .O ∧
    (∃ port : data.incidence.Port, data.incidence.portAtom port = site ∧
      data.incidence.portSide port = .bottom ∧
      data.incidence.edgeForm (data.incidence.portEdge port) = .bond) ∧
    ∀ p q : data.incidence.Port, data.incidence.portAtom p = site →
      data.incidence.SerialPortsAt p q → data.incidence.portSide q = .bottom →
      data.incidence.edgeForm (data.incidence.portEdge q) = .bond →
      data.incidence.edgeForm (data.incidence.portEdge p) ≠ .nonemptyEnd .fixed

/-- **The pinned bottom boundary of a single O-atom leaf**: each bottom end reads
its own fixed value or, failing that, the fixed value of the top end serial to
it at its atom (an O-atom transmits phases); zero if neither is fixed. Stated
without any presentation, so it commutes with incidence isomorphisms. -/
def pinnedBottom (L : MoleculeData) (d : ℕ)
    (fixed : Definition73FixedPhaseConfiguration d L.incidence) :
    Definition73BottomEndPhaseConfiguration d L.incidence :=
  fun edge =>
    if h : edge.1 ∈ L.incidence.fixedEndEdges then fixed ⟨edge.1, h⟩
    else ∑ f ∈ Finset.univ.filter (fun f : Definition73FixedEdge L.incidence =>
      ∃ atom, L.incidence.SerialAt atom edge.1 f.1), fixed f

theorem measurable_pinnedBottom (L : MoleculeData) (d : ℕ) : Measurable (pinnedBottom L d) := by
  apply measurable_pi_lambda
  intro edge
  unfold pinnedBottom
  split_ifs
  · exact measurable_pi_apply _
  · exact Finset.measurable_sum _ fun f _ => measurable_pi_apply f

/-- **The pinned law of a single O-atom leaf** with one top and one bottom fixed
end on different lines: the native raw forward law at the pinned bottom
boundary (each line starts from its own pin). -/
def pinnedOKernel (L : MoleculeData) (lwf : L.WellFormed) (d : ℕ) (epsilon : ℝ) :
    Kernel (Definition73FixedPhaseConfiguration d L.incidence)
      (Definition73AllEdgeRealAssociatedVariables d L.incidence) :=
  ((canonicalSchedule lwf).definition73RawBottomBoundaryKernel (d := d) (canonicalFamily lwf)
    epsilon).comap (pinnedBottom L d) (measurable_pinnedBottom L d)

instance isSFiniteKernel_pinnedOKernel (L : MoleculeData) (lwf : L.WellFormed) (d : ℕ)
    (epsilon : ℝ) : IsSFiniteKernel (pinnedOKernel L lwf d epsilon) := by
  letI := (canonicalSchedule lwf).isSFiniteKernel_definition73RawBottomBoundaryKernel (d := d)
    (canonicalFamily lwf) epsilon
  unfold pinnedOKernel
  infer_instance

/-- **The leaf law of an O-site peel**: the pinned law when the leaf has a fixed
top end (then it also has a bottom copy on the other line), the native
fixed-bottom law otherwise. -/
def oSiteLeafKernel (L : MoleculeData) (lwf : L.WellFormed) (d : ℕ) (epsilon : ℝ) :
    Kernel (Definition73FixedPhaseConfiguration d L.incidence)
      (Definition73AllEdgeRealAssociatedVariables d L.incidence) :=
  if ∃ edge : L.incidence.Edge, edge ∈ L.incidence.fixedEndEdges ∧ L.incidence.IsTopEnd edge then
    pinnedOKernel L lwf d epsilon
  else fixedSideKernel L lwf (canonicalFamily lwf) .bottom d epsilon

instance isSFiniteKernel_oSiteLeafKernel (L : MoleculeData) (lwf : L.WellFormed) (d : ℕ)
    (epsilon : ℝ) : IsSFiniteKernel (oSiteLeafKernel L lwf d epsilon) := by
  unfold oSiteLeafKernel
  split_ifs <;> infer_instance

/-- **The O-site fixed-leaf step of a fixed-top source, at EVERY fixed tuple.**
Cut every atom but an O-site `site` as free. The free output's native top law at
its inherited fixed input, followed by the leaf's O-site law at the copied
boundary of the SAME free state, with recovery, is the source's native top
law. -/
def FixedTopOSitePeelStatement : Prop :=
  ∀ (data : MoleculeData) (wf : data.WellFormed) (site : data.incidence.Atom),
    FixedEndsAreTop data → OSitePeel data site →
    ∀ (d : ℕ), 0 < d → ∀ (epsilon : ℝ), 0 < epsilon →
    ∀ fixed : Definition73FixedPhaseConfiguration d data.incidence,
      topStepKernel data wf (Finset.univ.erase site) d
          (fixedSideKernel (Out data wf (Finset.univ.erase site) true)
            (generalCutOutputData_wellFormed data wf (Finset.univ.erase site) true)
            (canonicalFamily (generalCutOutputData_wellFormed data wf (Finset.univ.erase site) true))
            .top d epsilon)
          (oSiteLeafKernel (Out data wf (Finset.univ.erase site) false)
            (generalCutOutputData_wellFormed data wf (Finset.univ.erase site) false) d epsilon) fixed =
        fixedSideKernel data wf (canonicalFamily wf) .top d epsilon fixed

/-! ## Sided spines -/

/-- A sided spine on an EXISTING actual cut tree: every cut takes one atom as
the fixed output (a single-atom leaf) and keeps every other atom in the free
output, which continues. A top peel records that the site is childless
(Stage B); a bottom peel records that the site is parentless and carries no
original fixed end; an O peel records an O-site (`OSitePeel`). Only geometry is
recorded. -/
inductive SidedSpine : {data : MoleculeData} → {wf : data.WellFormed} →
    CutTree data wf → Type
  | leaf (data : MoleculeData) (wf : data.WellFormed) : SidedSpine (.leaf data wf)
  | peelTop {data : MoleculeData} {wf : data.WellFormed} (site : data.incidence.Atom)
      (childless : Childless data site)
      (free : CutTree (Out data wf (Finset.univ.erase site) true)
        (generalCutOutputData_wellFormed data wf (Finset.univ.erase site) true))
      (next : SidedSpine free) :
      SidedSpine (CutTree.cut (data := data) (wellFormed := wf) (Finset.univ.erase site) free
        (.leaf _ (generalCutOutputData_wellFormed data wf (Finset.univ.erase site) false)))
  | peelBottom {data : MoleculeData} {wf : data.WellFormed} (site : data.incidence.Atom)
      (parentless : Parentless data site) (noFixed : NoFixedAt data site)
      (free : CutTree (Out data wf (Finset.univ.erase site) true)
        (generalCutOutputData_wellFormed data wf (Finset.univ.erase site) true))
      (next : SidedSpine free) :
      SidedSpine (CutTree.cut (data := data) (wellFormed := wf) (Finset.univ.erase site) free
        (.leaf _ (generalCutOutputData_wellFormed data wf (Finset.univ.erase site) false)))
  | peelO {data : MoleculeData} {wf : data.WellFormed} (site : data.incidence.Atom)
      (oSite : OSitePeel data site)
      (free : CutTree (Out data wf (Finset.univ.erase site) true)
        (generalCutOutputData_wellFormed data wf (Finset.univ.erase site) true))
      (next : SidedSpine free) :
      SidedSpine (CutTree.cut (data := data) (wellFormed := wf) (Finset.univ.erase site) free
        (.leaf _ (generalCutOutputData_wellFormed data wf (Finset.univ.erase site) false)))

/-- The composition kernel of a sided spine: the last free molecule uses the
native top law; every top (bottom, O) peel is the genuine cut step with the
leaf's native top (bottom, O-site) law at the copied boundary of the same free
state. -/
def sidedSpineKernel {data : MoleculeData} {wf : data.WellFormed} {tree : CutTree data wf}
    (spine : SidedSpine tree) (d : ℕ) (epsilon : ℝ) :
    Kernel (Definition73FixedPhaseConfiguration d data.incidence)
      (Definition73AllEdgeRealAssociatedVariables d data.incidence) :=
  match spine with
  | .leaf data wf => fixedSideKernel data wf (canonicalFamily wf) .top d epsilon
  | .peelTop site _ _ next =>
      topStepKernel _ _ (Finset.univ.erase site) d (sidedSpineKernel next d epsilon)
        (fixedSideKernel _ (generalCutOutputData_wellFormed _ _ (Finset.univ.erase site) false)
          (canonicalFamily (generalCutOutputData_wellFormed _ _ (Finset.univ.erase site) false))
          .top d epsilon)
  | .peelBottom site _ _ _ next =>
      topStepKernel _ _ (Finset.univ.erase site) d (sidedSpineKernel next d epsilon)
        (fixedSideKernel _ (generalCutOutputData_wellFormed _ _ (Finset.univ.erase site) false)
          (canonicalFamily (generalCutOutputData_wellFormed _ _ (Finset.univ.erase site) false))
          .bottom d epsilon)
  | .peelO site _ _ next =>
      topStepKernel _ _ (Finset.univ.erase site) d (sidedSpineKernel next d epsilon)
        (oSiteLeafKernel _ (generalCutOutputData_wellFormed _ _ (Finset.univ.erase site) false)
          d epsilon)

instance isSFiniteKernel_sidedSpineKernel {data : MoleculeData} {wf : data.WellFormed}
    {tree : CutTree data wf} (spine : SidedSpine tree) (d : ℕ) (epsilon : ℝ) :
    IsSFiniteKernel (sidedSpineKernel spine d epsilon) := by
  induction spine with
  | leaf data wf =>
      change IsSFiniteKernel (fixedSideKernel data wf (canonicalFamily wf) .top d epsilon)
      infer_instance
  | peelTop site childless free next ih =>
      letI := ih
      dsimp only [sidedSpineKernel]
      infer_instance
  | peelBottom site parentless noFixed free next ih =>
      letI := ih
      dsimp only [sidedSpineKernel]
      infer_instance
  | peelO site oSite free next ih =>
      letI := ih
      dsimp only [sidedSpineKernel]
      infer_instance

/-- **Target (a′): sided-spine composition for a fixed-top source at EVERY
fixed tuple** (Propositions 8.14 and 8.18 for the one-sided peels of a
fixed-top source). -/
def SidedSpineCompositionStatement : Prop :=
  ∀ {data : MoleculeData} {wf : data.WellFormed} {tree : CutTree data wf}
    (spine : SidedSpine tree), FixedEndsAreTop data →
    ∀ (d : ℕ), 0 < d → ∀ (epsilon : ℝ), 0 < epsilon →
    ∀ (schedule : data.incidence.Definition73AtomLinearization)
      (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
      (fixed : Definition73FixedPhaseConfiguration d data.incidence),
      sidedSpineKernel spine d epsilon fixed =
        RetainedFixedTopDisintegration.retainedFixedTopKernel schedule wf.linePathWellFormed
          presentations epsilon (fun edge => fixed ⟨edge.1.1, edge.2⟩)

/-! ## The composition law from the single new step -/

/-- **Every sided spine of a fixed-top source reproduces the source's native
top law at every fixed tuple**, given the bottom-sided and O-site step laws. Top
peels use Stage B's `topStep_law`; the free output of a fixed-top source is
fixed-top. -/
theorem sidedSpineKernel_eq_of_laws (law : FixedTopBottomPeelStatement)
    (oLaw : FixedTopOSitePeelStatement)
    {data : MoleculeData} {wf : data.WellFormed} {tree : CutTree data wf}
    (spine : SidedSpine tree) {d : ℕ} (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon) :
    FixedEndsAreTop data →
      sidedSpineKernel spine d epsilon = fixedSideKernel data wf (canonicalFamily wf) .top d epsilon := by
  induction spine with
  | leaf data wf =>
      intro _
      rfl
  | @peelTop data wf site childless free next ih =>
      intro fixedAreTop
      have nextEq := ih (freeOutput_fixedEndsAreTop data wf site fixedAreTop)
      change topStepKernel data wf (Finset.univ.erase site) d (sidedSpineKernel next d epsilon)
          (fixedSideKernel _ (generalCutOutputData_wellFormed data wf (Finset.univ.erase site) false)
            (canonicalFamily
              (generalCutOutputData_wellFormed data wf (Finset.univ.erase site) false))
            .top d epsilon) = _
      rw [nextEq]
      apply Kernel.ext
      intro fixed
      exact topStep_law data wf site childless fixedAreTop he fixed
  | @peelBottom data wf site parentless noFixed free next ih =>
      intro fixedAreTop
      have nextEq := ih (freeOutput_fixedEndsAreTop data wf site fixedAreTop)
      change topStepKernel data wf (Finset.univ.erase site) d (sidedSpineKernel next d epsilon)
          (fixedSideKernel _ (generalCutOutputData_wellFormed data wf (Finset.univ.erase site) false)
            (canonicalFamily
              (generalCutOutputData_wellFormed data wf (Finset.univ.erase site) false))
            .bottom d epsilon) = _
      rw [nextEq]
      apply Kernel.ext
      intro fixed
      exact law data wf site fixedAreTop parentless noFixed d hd epsilon he fixed
  | @peelO data wf site oSite free next ih =>
      intro fixedAreTop
      have nextEq := ih (freeOutput_fixedEndsAreTop data wf site fixedAreTop)
      change topStepKernel data wf (Finset.univ.erase site) d (sidedSpineKernel next d epsilon)
          (oSiteLeafKernel _ (generalCutOutputData_wellFormed data wf (Finset.univ.erase site) false)
            d epsilon) = _
      rw [nextEq]
      apply Kernel.ext
      intro fixed
      exact oLaw data wf site fixedAreTop oSite d hd epsilon he fixed

/-- **The two step laws imply (a′).** -/
theorem sidedSpineComposition_of_laws (law : FixedTopBottomPeelStatement)
    (oLaw : FixedTopOSitePeelStatement) :
    SidedSpineCompositionStatement := by
  intro data wf tree spine fixedAreTop d hd epsilon he schedule presentations fixed
  rw [sidedSpineKernel_eq_of_laws law oLaw spine hd he fixedAreTop, fixedSideKernel_top_eq,
    retainedFixedTopKernel_eq_of_choices (canonicalSchedule wf) schedule wf.linePathWellFormed
      (canonicalFamily wf) presentations he]

end

end Boltzmann.Molecule.Section14FixedTopCutStepLaw
