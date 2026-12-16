module

public import Boltzmann.Estimates.ActualSelectedClockFamily
public import Boltzmann.Estimates.ActualTwoClockFamily
public import Boltzmann.Estimates.ActualOrdinaryOClockFamily
public import Boltzmann.Estimates.ActualOrdinaryCClockFamily
public import Boltzmann.Estimates.ActualClockWindowFiniteFamily
public import Boltzmann.Estimates.ActualRetainedClockFamily
public import Boltzmann.Estimates.ActualRetainedCClockFamily
public import Boltzmann.Estimates.ActualUniformSpatialSectors

/-!
# Exact native clock product through the complete actual selected word

UNCOMPILED scratch draft.

This is structural recursion on the EXISTING seven-constructor Selection.
Each normal kept O/C node consumes only its first distinct incident window,
or uses the ordinary tau coefficient when none exists. Every constructor
passes precisely the actual decoded survivors. Selected and special-two
nodes cost one. The endpoint is the explicit normalized actual leaf Pi box,
including its epsilon factor, not an assumed finite continuation.

No physical goodCount, legal-word coverage, sharp terminal classification
or epsilon-uniformity is asserted. Original graphs, fields and clocks are
not recentered; only the terminal numerical volume is center-independent.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.ActualClockWordProduct

open Classical MeasureTheory Boltzmann.Kinetic Boltzmann.Molecule
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutOutputCarriers
open ActualProfileCutTree ActualGeneralFreeFullness ActualNativeFreeSpine
open ActualMixedSelectedSpine ActualMixedSelectedSource ActualMixedUnweightedTrace
open ActualUnweightedFluxDomination ActualMixedParameterReader ActualMixedParameterGraphMajorant
open ActualFreeOriginalPositionTube ActualFreeSpatialBoxDescent ActualClockWindowDescent
open scoped ENNReal

noncomputable section

attribute [local instance] Fintype.ofFinite

/-- The literal scalar chosen at one normal kept site, with no desired-gain
field: first incident distinct window if present, ordinary layer width otherwise. -/
def keptClockCoefficient (source : MoleculeData) (wf : source.WellFormed)
    (site : source.incidence.Atom) (windows : List (ClockWindow source))
    (d : ℕ) (epsilon : ℝ) (tau : PositiveLayerWidth) (L : ℝ) : ℝ≥0∞ :=
  let width := match firstOwnedClockWindow source wf site windows with
    | none => (tau.1 : ℝ)
    | some owned => 2 * epsilon ^ owned.2
  ENNReal.ofReal (2 * L) * ENNReal.ofReal width *
    HardSphere.collisionSphereMeasure d Set.univ *
    volume (Metric.closedBall (0 : Velocity d) L)

/-- Exact product along the SAME Selection. Special/selected constructors
introduce no scalar; every node passes only the actual survivor list. -/
def clockWordProduct {data : MoleculeData} {wf : data.WellFormed}
    {tree : CutTree data wf} (selection : Selection tree) (d : ℕ)
    (epsilon : ℝ) (tau : PositiveLayerWidth) (L : ℝ) :
    List (ClockWindow data) → ℝ≥0∞ :=
  match selection with
  | .leaf _ _ => fun _ => 1
  | .normalKeep deletion _ _ next => fun windows =>
      keptClockCoefficient _ deletion.sourceWellFormed deletion.site.atom windows d epsilon tau L *
        clockWordProduct next d epsilon tau L
          (survivingClockWindows _ deletion.sourceWellFormed deletion.site.atom windows)
  | .collisionKeep path site _ _ _ next => fun windows =>
      keptClockCoefficient _ path site windows d epsilon tau L *
        clockWordProduct next d epsilon tau L (survivingClockWindows _ path site windows)
  | .normalSelect deletion _ _ next => fun windows =>
      clockWordProduct next d epsilon tau L
        (survivingClockWindows _ deletion.sourceWellFormed deletion.site.atom windows)
  | .collisionSelect path site _ _ _ next => fun windows =>
      clockWordProduct next d epsilon tau L (survivingClockWindows _ path site windows)
  | .sameSideTwo deletion _ _ _ next => fun windows =>
      clockWordProduct next d epsilon tau L
        (survivingClockWindows _ deletion.sourceWellFormed deletion.site.atom windows)
  | .mixedTwo deletion _ _ _ _ _ _ _ _ next => fun windows =>
      clockWordProduct next d epsilon tau L
        (survivingClockWindows _ deletion.sourceWellFormed deletion.site.atom windows)

/-- The actual last free leaf's normalized Pi-box volume, with radii pulled
back along every literal originalFreeEdge. No leaf normalization is dropped. -/
def terminalBoxFactor {data : MoleculeData} {wf : data.WellFormed}
    {tree : CutTree data wf} (selection : Selection tree) (d : ℕ)
    (epsilon L : ℝ) : data.IsFull → (data.incidence.Edge → ℝ) → ℝ≥0∞ :=
  match selection with
  | .leaf data _ => fun _ radius =>
      ENNReal.ofReal (definition73AssociatedEpsilonFactor d data.incidence epsilon) *
        (volume : Measure (Definition73BottomEndPhaseConfiguration d data.incidence))
          (Set.univ.pi (fun bottom : data.incidence.BottomEnd =>
            Metric.closedBall (0 : Position d) (radius bottom.1) ×ˢ
              Metric.closedBall (0 : Velocity d) L))
  | .normalKeep deletion _ _ next => fun full radius =>
      terminalBoxFactor next d epsilon L
        (generalCutOutput_free_isFull _ deletion.sourceWellFormed
          (Finset.univ.erase deletion.site.atom) full)
        (radius ∘ originalFreeEdge _ deletion.sourceWellFormed
          (Finset.univ.erase deletion.site.atom) full)
  | .collisionKeep path site _ _ _ next => fun full radius =>
      terminalBoxFactor next d epsilon L
        (generalCutOutput_free_isFull _ path (Finset.univ.erase site) full)
        (radius ∘ originalFreeEdge _ path (Finset.univ.erase site) full)
  | .normalSelect deletion _ _ next => fun full radius =>
      terminalBoxFactor next d epsilon L
        (generalCutOutput_free_isFull _ deletion.sourceWellFormed
          (Finset.univ.erase deletion.site.atom) full)
        (radius ∘ originalFreeEdge _ deletion.sourceWellFormed
          (Finset.univ.erase deletion.site.atom) full)
  | .collisionSelect path site _ _ _ next => fun full radius =>
      terminalBoxFactor next d epsilon L
        (generalCutOutput_free_isFull _ path (Finset.univ.erase site) full)
        (radius ∘ originalFreeEdge _ path (Finset.univ.erase site) full)
  | .sameSideTwo deletion _ _ _ next => fun full radius =>
      terminalBoxFactor next d epsilon L
        (generalCutOutput_free_isFull _ deletion.sourceWellFormed
          (Finset.univ.erase deletion.site.atom) full)
        (radius ∘ originalFreeEdge _ deletion.sourceWellFormed
          (Finset.univ.erase deletion.site.atom) full)
  | .mixedTwo deletion _ _ _ _ _ _ _ _ next => fun full radius =>
      terminalBoxFactor next d epsilon L
        (generalCutOutput_free_isFull _ deletion.sourceWellFormed
          (Finset.univ.erase deletion.site.atom) full)
        (radius ∘ originalFreeEdge _ deletion.sourceWellFormed
          (Finset.univ.erase deletion.site.atom) full)

/-- The literal current graph/box/clock/cap/window test, including an arbitrary
event on the SAME current original full-real associated carrier. -/
def clockBoxSet {data : MoleculeData} {wf : data.WellFormed}
    {tree : CutTree data wf} (selection : Selection tree) (choices : Choices selection)
    (orientations : Orientations selection) (full : data.IsFull) (d : ℕ)
    (epsilon : ℝ) (tau : PositiveLayerWidth) (L : ℝ)
    (center : data.incidence.Edge → Position d) (radius : data.incidence.Edge → ℝ)
    (windows : List (ClockWindow data))
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (event : Set (Definition73RealAssociatedVariables d data.incidence))
    (theta : Angles selection d) : Set (Definition73AllEdgeRealAssociatedVariables d data.incidence) :=
  {state | (parameterProjection selection d theta, state) ∈
      readbackGraph selection choices orientations full d epsilon presentations ∧
    state ∈ edgePositionBox data.incidence center radius ∧
    state.2 ∈ definition73RealAssociatedTimeDomain data.layers tau ∧
    (∀ edge : data.incidence.Edge, ‖(state.1 edge).2‖ ≤ L) ∧
    clockWindowsHold (data := data) epsilon state.2 windows ∧
    (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv (d := d) full).symm state ∈ event}

private theorem indicator_one_le_of_imp {X : Type*} {s t : Set X} {x : X}
    (member : x ∈ s → x ∈ t) :
    s.indicator (fun _ => (1 : ℝ≥0∞)) x ≤ t.indicator (fun _ => (1 : ℝ≥0∞)) x := by
  classical
  by_cases inside : x ∈ s
  · rw [Set.indicator_of_mem inside, Set.indicator_of_mem (member inside)]
  · rw [Set.indicator_of_notMem inside]
    exact bot_le

private theorem bottom_box_volume_eq_zero {d : ℕ} (M : RawIncidence)
    (center : M.Edge → Position d) (radius : M.Edge → ℝ) (L : ℝ) :
    (volume : Measure (Definition73BottomEndPhaseConfiguration d M))
        (Set.univ.pi (fun bottom : M.BottomEnd =>
          Metric.closedBall (center bottom.1) (radius bottom.1) ×ˢ
            Metric.closedBall (0 : Velocity d) L)) =
      (volume : Measure (Definition73BottomEndPhaseConfiguration d M))
        (Set.univ.pi (fun bottom : M.BottomEnd =>
          Metric.closedBall (0 : Position d) (radius bottom.1) ×ˢ
            Metric.closedBall (0 : Velocity d) L)) := by
  rw [volume_pi_pi, volume_pi_pi]
  apply Finset.prod_congr rfl
  intro bottom _member
  simp only [Measure.volume_eq_prod, Measure.prod_prod, Measure.addHaar_closedBall_center]

/-- Complete same-word product inequality through all seven constructors.
Every local coefficient and the normalized actual terminal Pi box are
computed internally; no finite remainder or gain/support interface is assumed. -/
theorem clock_box_trace_le_product
    {data : MoleculeData} {wf : data.WellFormed} {tree : CutTree data wf}
    (selection : Selection tree) {d : ℕ} (hd : 0 < d)
    {epsilon : ℝ} (he : 0 < epsilon) (tau : PositiveLayerWidth) (L : ℝ) (hL : 0 ≤ L) :
    ∀ (full : data.IsFull) (center : data.incidence.Edge → Position d)
      (radius : data.incidence.Edge → ℝ) (windows : List (ClockWindow data))
      (choices : Choices selection) (orientations : Orientations selection)
      (theta : Angles selection d)
      (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
      (event : Set (Definition73RealAssociatedVariables d data.incidence)),
    normalizedUnweightedTracePairing selection choices full d epsilon theta
        (fun obs => (clockBoxSet selection choices orientations full d epsilon tau L
          center radius windows presentations event theta).indicator
            (fun _ => (1 : ℝ≥0∞)) obs.2) ≤
      clockWordProduct selection d epsilon tau L windows *
        terminalBoxFactor selection d epsilon L full radius := by
  classical
  induction selection with
  | leaf data wf =>
      intro full center radius windows choices orientations theta presentations event
      cases choices
      cases orientations
      cases theta
      have base := (ActualTerminalSpatialBox.leaf_box_unit_le_and_lt_top
        data wf full epsilon tau L center radius presentations event).1
      rw [bottom_box_volume_eq_zero data.incidence center radius L] at base
      apply le_trans ?_ (by simpa only [clockWordProduct, terminalBoxFactor, one_mul] using base)
      apply normalizedUnweightedTracePairing_mono (.leaf data wf) d epsilon full
        PUnit.unit PUnit.unit
      intro obs
      apply indicator_one_le_of_imp
      intro member
      exact ⟨member.1, member.2.1, member.2.2.1, member.2.2.2.1, member.2.2.2.2.2⟩
  | normalKeep deletion shape free next ih =>
      intro full center radius windows choices orientations theta presentations event
      let future := survivingClockWindows _ deletion.sourceWellFormed deletion.site.atom windows
      let child := canonicalFamily
        (generalCutOutputData_wellFormed _ deletion.sourceWellFormed (Finset.univ.erase deletion.site.atom) true)
      have tail := ih
        (generalCutOutput_free_isFull _ deletion.sourceWellFormed (Finset.univ.erase deletion.site.atom) full)
        (center ∘ originalFreeEdge _ deletion.sourceWellFormed (Finset.univ.erase deletion.site.atom) full)
        (radius ∘ originalFreeEdge _ deletion.sourceWellFormed (Finset.univ.erase deletion.site.atom) full)
        future choices orientations theta child Set.univ
      cases chosen : firstOwnedClockWindow _ deletion.sourceWellFormed deletion.site.atom windows with
      | none =>
          have step := ActualOrdinaryOClockFamily.normalKeep_retained_clock_family_box_graph_bound
            deletion full shape free next choices orientations
            hd he tau L hL future.length (fun i => (future.get i).1)
            (fun i => (future.get i).2.1) (fun i => (future.get i).2.2)
            center radius presentations child event theta
          have major := step.trans (mul_le_mul' le_rfl
            (by simpa only [clockBoxSet, clockWindowsHold_iff_get, Set.mem_univ, and_true] using tail))
          apply le_trans ?_ (by
            simpa only [clockWordProduct, keptClockCoefficient, chosen, terminalBoxFactor,
              mul_assoc] using major)
          apply normalizedUnweightedTracePairing_mono (.normalKeep deletion shape free next)
            d epsilon full choices theta
          intro obs
          apply indicator_one_le_of_imp
          intro member
          exact ⟨member.1, member.2.1, member.2.2.1, member.2.2.2.1,
            clockWindowsHold_surviving_original _ deletion.sourceWellFormed deletion.site.atom windows epsilon
              obs.2.2 member.2.2.2.2.1, member.2.2.2.2.2⟩
      | some owned =>
          rcases owned with ⟨other, upsilon⟩
          have step := ActualRetainedClockFamily.normalKeep_retained_clock_family_box_graph_bound
            deletion full shape free next choices orientations
            hd he tau L hL other upsilon future.length (fun i => (future.get i).1)
            (fun i => (future.get i).2.1) (fun i => (future.get i).2.2)
            center radius presentations child event theta
          have major := step.trans (mul_le_mul' le_rfl
            (by simpa only [clockBoxSet, clockWindowsHold_iff_get, Set.mem_univ, and_true] using tail))
          apply le_trans ?_ (by
            simpa only [clockWordProduct, keptClockCoefficient, chosen, terminalBoxFactor,
              mul_assoc] using major)
          apply normalizedUnweightedTracePairing_mono (.normalKeep deletion shape free next)
            d epsilon full choices theta
          intro obs
          apply indicator_one_le_of_imp
          intro member
          exact ⟨member.1, member.2.1, member.2.2.1, member.2.2.2.1,
            clockWindowsHold_firstOwned _ deletion.sourceWellFormed deletion.site.atom windows epsilon
              obs.2.2 other upsilon member.2.2.2.2.1 chosen,
            clockWindowsHold_surviving_original _ deletion.sourceWellFormed deletion.site.atom windows epsilon
              obs.2.2 member.2.2.2.2.1, member.2.2.2.2.2⟩
  | collisionKeep path site kind shape free next ih =>
      intro full center radius windows choices orientations theta presentations event
      rcases choices with ⟨geometry, choices⟩
      let future := survivingClockWindows _ path site windows
      let child := canonicalFamily
        (generalCutOutputData_wellFormed _ path (Finset.univ.erase site) true)
      have tail := ih
        (generalCutOutput_free_isFull _ path (Finset.univ.erase site) full)
        (center ∘ originalFreeEdge _ path (Finset.univ.erase site) full)
        (radius ∘ originalFreeEdge _ path (Finset.univ.erase site) full)
        future choices orientations theta child Set.univ
      cases chosen : firstOwnedClockWindow _ path site windows with
      | none =>
          have step := ActualOrdinaryCClockFamily.collisionKeep_retained_clock_family_box_graph_bound
            _ path site full kind shape free next geometry choices orientations
            hd he tau L hL future.length (fun i => (future.get i).1)
            (fun i => (future.get i).2.1) (fun i => (future.get i).2.2)
            center radius presentations child event theta
          have major := step.trans (mul_le_mul' le_rfl
            (by simpa only [clockBoxSet, clockWindowsHold_iff_get, Set.mem_univ, and_true] using tail))
          apply le_trans ?_ (by
            simpa only [clockWordProduct, keptClockCoefficient, chosen, terminalBoxFactor,
              mul_assoc] using major)
          apply normalizedUnweightedTracePairing_mono (.collisionKeep path site kind shape free next)
            d epsilon full (geometry, choices) theta
          intro obs
          apply indicator_one_le_of_imp
          intro member
          exact ⟨member.1, member.2.1, member.2.2.1, member.2.2.2.1,
            clockWindowsHold_surviving_original _ path site windows epsilon
              obs.2.2 member.2.2.2.2.1, member.2.2.2.2.2⟩
      | some owned =>
          rcases owned with ⟨other, upsilon⟩
          have step := ActualRetainedCClockFamily.collisionKeep_retained_clock_family_box_graph_bound
            _ path site full kind shape free next geometry choices orientations
            hd he tau L hL other upsilon future.length (fun i => (future.get i).1)
            (fun i => (future.get i).2.1) (fun i => (future.get i).2.2)
            center radius presentations child event theta
          have major := step.trans (mul_le_mul' le_rfl
            (by simpa only [clockBoxSet, clockWindowsHold_iff_get, Set.mem_univ, and_true] using tail))
          apply le_trans ?_ (by
            simpa only [clockWordProduct, keptClockCoefficient, chosen, terminalBoxFactor,
              mul_assoc] using major)
          apply normalizedUnweightedTracePairing_mono (.collisionKeep path site kind shape free next)
            d epsilon full (geometry, choices) theta
          intro obs
          apply indicator_one_le_of_imp
          intro member
          exact ⟨member.1, member.2.1, member.2.2.1, member.2.2.2.1,
            clockWindowsHold_firstOwned _ path site windows epsilon
              obs.2.2 other upsilon member.2.2.2.2.1 chosen,
            clockWindowsHold_surviving_original _ path site windows epsilon
              obs.2.2 member.2.2.2.2.1, member.2.2.2.2.2⟩
  | normalSelect deletion shape free next ih =>
      intro full center radius windows choices orientations theta presentations event
      let future := survivingClockWindows _ deletion.sourceWellFormed deletion.site.atom windows
      let child := canonicalFamily
        (generalCutOutputData_wellFormed _ deletion.sourceWellFormed (Finset.univ.erase deletion.site.atom) true)
      have tail := ih
        (generalCutOutput_free_isFull _ deletion.sourceWellFormed (Finset.univ.erase deletion.site.atom) full)
        (center ∘ originalFreeEdge _ deletion.sourceWellFormed (Finset.univ.erase deletion.site.atom) full)
        (radius ∘ originalFreeEdge _ deletion.sourceWellFormed (Finset.univ.erase deletion.site.atom) full)
        future choices.2 orientations.2 theta.2 child Set.univ
      have step := ActualSelectedClockFamily.normalSelect_retained_clock_family_box_graph_bound
        deletion full shape free next choices orientations epsilon tau L
        future.length (fun i => (future.get i).1) (fun i => (future.get i).2.1)
        (fun i => (future.get i).2.2) center radius presentations child event theta
      have major := step.trans (by
        simpa only [clockBoxSet, clockWindowsHold_iff_get, Set.mem_univ, and_true] using tail)
      apply le_trans ?_ (by simpa only [clockWordProduct, terminalBoxFactor] using major)
      apply normalizedUnweightedTracePairing_mono
        (.normalSelect deletion shape free next) d epsilon full choices theta
      intro obs
      apply indicator_one_le_of_imp
      intro member
      exact ⟨member.1, member.2.1, member.2.2.1, member.2.2.2.1,
        clockWindowsHold_surviving_original _ deletion.sourceWellFormed deletion.site.atom windows epsilon
          obs.2.2 member.2.2.2.2.1, member.2.2.2.2.2⟩
  | collisionSelect path site kind shape free next ih =>
      intro full center radius windows choices orientations theta presentations event
      rcases choices with ⟨geometry, choices⟩
      let future := survivingClockWindows _ path site windows
      let child := canonicalFamily
        (generalCutOutputData_wellFormed _ path (Finset.univ.erase site) true)
      have tail := ih
        (generalCutOutput_free_isFull _ path (Finset.univ.erase site) full)
        (center ∘ originalFreeEdge _ path (Finset.univ.erase site) full)
        (radius ∘ originalFreeEdge _ path (Finset.univ.erase site) full)
        future choices orientations theta.2 child Set.univ
      have step := ActualSelectedClockFamily.collisionSelect_retained_clock_family_box_graph_bound
        _ path site full kind shape free next geometry choices orientations epsilon tau L
        future.length (fun i => (future.get i).1) (fun i => (future.get i).2.1)
        (fun i => (future.get i).2.2) center radius presentations child event theta
      have major := step.trans (by
        simpa only [clockBoxSet, clockWindowsHold_iff_get, Set.mem_univ, and_true] using tail)
      apply le_trans ?_ (by simpa only [clockWordProduct, terminalBoxFactor] using major)
      apply normalizedUnweightedTracePairing_mono
        (.collisionSelect path site kind shape free next) d epsilon full (geometry, choices) theta
      intro obs
      apply indicator_one_le_of_imp
      intro member
      exact ⟨member.1, member.2.1, member.2.2.1, member.2.2.2.1,
        clockWindowsHold_surviving_original _ path site windows epsilon
          obs.2.2 member.2.2.2.2.1, member.2.2.2.2.2⟩
  | sameSideTwo deletion shape sameSide free next ih =>
      intro full center radius windows choices orientations theta presentations event
      let future := survivingClockWindows _ deletion.sourceWellFormed deletion.site.atom windows
      let child := canonicalFamily
        (generalCutOutputData_wellFormed _ deletion.sourceWellFormed (Finset.univ.erase deletion.site.atom) true)
      have tail := ih
        (generalCutOutput_free_isFull _ deletion.sourceWellFormed (Finset.univ.erase deletion.site.atom) full)
        (center ∘ originalFreeEdge _ deletion.sourceWellFormed (Finset.univ.erase deletion.site.atom) full)
        (radius ∘ originalFreeEdge _ deletion.sourceWellFormed (Finset.univ.erase deletion.site.atom) full)
        future choices orientations theta child Set.univ
      have step := ActualTwoClockFamily.sameSideTwo_retained_clock_family_box_graph_bound
        deletion full shape sameSide free next choices orientations epsilon tau L
        future.length (fun i => (future.get i).1) (fun i => (future.get i).2.1)
        (fun i => (future.get i).2.2) center radius presentations child event theta
      have major := step.trans (by
        simpa only [clockBoxSet, clockWindowsHold_iff_get, Set.mem_univ, and_true] using tail)
      apply le_trans ?_ (by simpa only [clockWordProduct, terminalBoxFactor] using major)
      apply normalizedUnweightedTracePairing_mono
        (.sameSideTwo deletion shape sameSide free next) d epsilon full choices theta
      intro obs
      apply indicator_one_le_of_imp
      intro member
      exact ⟨member.1, member.2.1, member.2.2.1, member.2.2.2.1,
        clockWindowsHold_surviving_original _ deletion.sourceWellFormed deletion.site.atom windows epsilon
          obs.2.2 member.2.2.2.2.1, member.2.2.2.2.2⟩
  | mixedTwo deletion shape upper lower upperSide lowerSide upperFixed lowerFixed free next ih =>
      intro full center radius windows choices orientations theta presentations event
      let future := survivingClockWindows _ deletion.sourceWellFormed deletion.site.atom windows
      let child := canonicalFamily
        (generalCutOutputData_wellFormed _ deletion.sourceWellFormed (Finset.univ.erase deletion.site.atom) true)
      have tail := ih
        (generalCutOutput_free_isFull _ deletion.sourceWellFormed (Finset.univ.erase deletion.site.atom) full)
        (center ∘ originalFreeEdge _ deletion.sourceWellFormed (Finset.univ.erase deletion.site.atom) full)
        (radius ∘ originalFreeEdge _ deletion.sourceWellFormed (Finset.univ.erase deletion.site.atom) full)
        future choices orientations theta child Set.univ
      have step := ActualTwoClockFamily.mixedTwo_retained_clock_family_box_graph_bound
        deletion full shape upper lower upperSide lowerSide upperFixed lowerFixed
          free next choices orientations epsilon tau L
        future.length (fun i => (future.get i).1) (fun i => (future.get i).2.1)
        (fun i => (future.get i).2.2) center radius presentations child event theta
      have major := step.trans (by
        simpa only [clockBoxSet, clockWindowsHold_iff_get, Set.mem_univ, and_true] using tail)
      apply le_trans ?_ (by simpa only [clockWordProduct, terminalBoxFactor] using major)
      apply normalizedUnweightedTracePairing_mono
        (.mixedTwo deletion shape upper lower upperSide lowerSide upperFixed lowerFixed free next) d epsilon full choices theta
      intro obs
      apply indicator_one_le_of_imp
      intro member
      exact ⟨member.1, member.2.1, member.2.2.1, member.2.2.2.1,
        clockWindowsHold_surviving_original _ deletion.sourceWellFormed deletion.site.atom windows epsilon
          obs.2.2 member.2.2.2.2.1, member.2.2.2.2.2⟩

/-- The explicit actual terminal factor is finite for arbitrary real epsilon,
velocity radius and edge radii. No clock or finite-continuation premise occurs. -/
theorem terminalBoxFactor_lt_top
    {data : MoleculeData} {wf : data.WellFormed} {tree : CutTree data wf}
    (selection : Selection tree) (d : ℕ) (epsilon L : ℝ) :
    ∀ (full : data.IsFull) (radius : data.incidence.Edge → ℝ),
      terminalBoxFactor selection d epsilon L full radius < ∞ := by
  induction selection with
  | leaf data wf =>
      intro _full radius
      have compactBox : IsCompact (Set.univ.pi (fun bottom : data.incidence.BottomEnd =>
          Metric.closedBall (0 : Position d) (radius bottom.1) ×ˢ
            Metric.closedBall (0 : Velocity d) L)) :=
        isCompact_univ_pi (fun _ => (isCompact_closedBall _ _).prod (isCompact_closedBall _ _))
      exact lt_top_iff_ne_top.mpr
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top compactBox.measure_lt_top.ne)
  | normalKeep deletion shape free next ih =>
      intro full radius
      exact ih
        (generalCutOutput_free_isFull _ deletion.sourceWellFormed (Finset.univ.erase deletion.site.atom) full)
        (radius ∘ originalFreeEdge _ deletion.sourceWellFormed (Finset.univ.erase deletion.site.atom) full)
  | collisionKeep path site kind shape free next ih =>
      intro full radius
      exact ih
        (generalCutOutput_free_isFull _ path (Finset.univ.erase site) full)
        (radius ∘ originalFreeEdge _ path (Finset.univ.erase site) full)
  | normalSelect deletion shape free next ih =>
      intro full radius
      exact ih
        (generalCutOutput_free_isFull _ deletion.sourceWellFormed (Finset.univ.erase deletion.site.atom) full)
        (radius ∘ originalFreeEdge _ deletion.sourceWellFormed (Finset.univ.erase deletion.site.atom) full)
  | collisionSelect path site kind shape free next ih =>
      intro full radius
      exact ih
        (generalCutOutput_free_isFull _ path (Finset.univ.erase site) full)
        (radius ∘ originalFreeEdge _ path (Finset.univ.erase site) full)
  | sameSideTwo deletion shape sameSide free next ih =>
      intro full radius
      exact ih
        (generalCutOutput_free_isFull _ deletion.sourceWellFormed (Finset.univ.erase deletion.site.atom) full)
        (radius ∘ originalFreeEdge _ deletion.sourceWellFormed (Finset.univ.erase deletion.site.atom) full)
  | mixedTwo deletion shape upper lower upperSide lowerSide upperFixed lowerFixed free next ih =>
      intro full radius
      exact ih
        (generalCutOutput_free_isFull _ deletion.sourceWellFormed (Finset.univ.erase deletion.site.atom) full)
        (radius ∘ originalFreeEdge _ deletion.sourceWellFormed (Finset.univ.erase deletion.site.atom) full)

end

end Boltzmann.Estimates.ActualClockWordProduct
