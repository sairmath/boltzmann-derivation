module

public import Boltzmann.Estimates.Section14SingleAtomLeafFactoryTwo
public import Boltzmann.Estimates.Section14SingleAtomLeafFactoryThree
public import Boltzmann.Estimates.Section92ActualThirtyThreeAFoldSupport

/-!
# The far `{33A}` pair on sided leaves: localized leaf factors and the `{2}` contact bound
(node B5r, H1)

Locked arXiv:2408.07818v3, Proposition 9.1(1), (9.2)--(9.3) (printed p. 75), Proposition 9.3(1)
and its proof (9.26) (printed pp. 78--79), Section 14.3 Points 3 and 5 (printed pp. 176--177).

A far `{33A}` pair of a sided spine is integrated as two consecutive single-atom leaves: the
`{3}` leaf `first` (outer step), then the `{2}` leaf `second` (inner step) whose two fixed ends
are the copy of a bond edge of `first` and its own fixed end. Each leaf carries the localized
supported terminal factor `section14LeafFactor`: the supported terminal amplitude
`Section14SupportedTerminalAmplitude.factor` times the indicator that every edge lies within a
radius of fixed centers with speed at most a cap.

This file proves the inner half (`{2}` contact support, the analogue of
`Section92ActualThirtyThreeAFoldSupport` (A) on the leaf kernels): at EVERY boundary, the
normalized localized integral of the `{2}` leaf is at most one, and it vanishes unless the lines
of its two fixed ends meet at distance `ε` at a clock of `[-T, T]` and the own fixed end is
capped (`lineContactPairs`):

* `section14_two_leaf_contact_bound` for the one-sided kernel `fixedSideKernel`;
* `section14_pinned_two_leaf_contact_bound` for B4's pinned O kernel `pinnedOKernel`.

The support is derived: a nonzero integral has a state of the kernel reading back the boundary
at which the factor is nonzero, i.e. with regular contact and the strict clocks; the regular
contact makes the two fixed-end lines meet (`regular_lines_meet`). The window `T` only has to
dominate the leaf's clock domain, `max 1 ellHi * τ ≤ T`.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical MeasureTheory ProbabilityTheory Boltzmann.Molecule
open RetainedFixedBottomDisintegration RetainedFixedTopDisintegration
open MixedFixedRootComposition ActualNativeFreeSpine Section14FixedTopCutStepLaw
open Section14SingleAtomLeafFactory
open Boltzmann.Estimates.Section92ActualThirtyThreeAFoldSupport
open scoped ENNReal

noncomputable section

attribute [local instance 900] Fintype.ofFinite

/-! ## The localized leaf factor -/

/-- Localization of a leaf: every edge within `radius` of its center, every speed `≤ speed`. -/
def section14LeafLocalization (L : MoleculeData) {d : ℕ}
    (centers : L.incidence.Edge → Position d) (radius speed : ℝ) :
    Set (Definition73AllEdgeRealAssociatedVariables d L.incidence) :=
  {state | ∀ edge, ‖(state.1 edge).1 - centers edge‖ ≤ radius ∧ ‖(state.1 edge).2‖ ≤ speed}

theorem measurableSet_section14LeafLocalization (L : MoleculeData) {d : ℕ}
    (centers : L.incidence.Edge → Position d) (radius speed : ℝ) :
    MeasurableSet (section14LeafLocalization L centers radius speed) := by
  unfold section14LeafLocalization
  rw [Set.ofPred_forall]
  refine MeasurableSet.iInter fun edge => ?_
  have position : Measurable (fun state : Definition73AllEdgeRealAssociatedVariables d L.incidence =>
      ‖(state.1 edge).1 - centers edge‖) := by fun_prop
  have velocity : Measurable (fun state : Definition73AllEdgeRealAssociatedVariables d L.incidence =>
      ‖(state.1 edge).2‖) := by fun_prop
  exact (measurableSet_le position measurable_const).inter (measurableSet_le velocity measurable_const)

/-- `E` of a leaf: the supported terminal factor times the localization indicator. -/
def section14LeafFactor (L : MoleculeData)
    (family : L.incidence.Definition73AtomBranchPresentationFamily)
    (tau : PositiveLayerWidth) (epsilon beta : ℝ) {d : ℕ}
    (centers : L.incidence.Edge → Position d) (radius speed : ℝ)
    (state : Definition73AllEdgeRealAssociatedVariables d L.incidence) : ℝ≥0∞ :=
  ENNReal.ofReal (Section14SupportedTerminalAmplitude.factor L family tau epsilon (beta / 8) state) *
    (section14LeafLocalization L centers radius speed).indicator 1 state

theorem measurable_supportedTerminalFactor (L : MoleculeData)
    (family : L.incidence.Definition73AtomBranchPresentationFamily)
    (tau : PositiveLayerWidth) (epsilon weight : ℝ) {d : ℕ} :
    Measurable (fun state : Definition73AllEdgeRealAssociatedVariables d L.incidence =>
      Section14SupportedTerminalAmplitude.factor L family tau epsilon weight state) := by
  have contact : MeasurableSet {state : Definition73AllEdgeRealAssociatedVariables d L.incidence |
      ∀ atom, state ∈ (family atom).definition73RegularContactStateSet epsilon} := by
    rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun atom =>
      (family atom).measurableSet_definition73RegularContactStateSet epsilon
  have amplitude : Measurable
      (Section14NormalizedTerminalAmplitude.amplitude (d := d) L family weight) := by
    unfold Section14NormalizedTerminalAmplitude.amplitude
    change Measurable (fun state : Definition73AllEdgeRealAssociatedVariables d L.incidence =>
      Real.exp (-weight * ((∑ edge ∈ L.incidence.bottomEndEdges, ‖(state.1 edge).2‖ ^ 2) -
        ∑ edge ∈ L.incidence.fixedEndEdges, ‖(state.1 edge).2‖ ^ 2)) /
        (∏ atom : L.incidence.Atom, ((1 : ℝ) + ‖(state.1 ((family atom).bottomEdgeAtSlot 0)).2 -
          (state.1 ((family atom).bottomEdgeAtSlot 1)).2‖)))
    fun_prop
  exact Measurable.ite
    (((measurableSet_definition73RealAssociatedTimeDomain L.layers tau).preimage
      measurable_snd).inter contact) amplitude measurable_const

theorem measurable_section14LeafFactor (L : MoleculeData)
    (family : L.incidence.Definition73AtomBranchPresentationFamily)
    (tau : PositiveLayerWidth) (epsilon beta : ℝ) {d : ℕ}
    (centers : L.incidence.Edge → Position d) (radius speed : ℝ) :
    Measurable (section14LeafFactor L family tau epsilon beta centers radius speed (d := d)) :=
  (ENNReal.measurable_ofReal.comp (measurable_supportedTerminalFactor L family tau epsilon
    (beta / 8))).mul
    (measurable_one.indicator (measurableSet_section14LeafLocalization L centers radius speed))

/-- Where the leaf factor is nonzero: strict clocks, regular contact at every atom and the
localization. -/
theorem section14LeafFactor_support (L : MoleculeData)
    (family : L.incidence.Definition73AtomBranchPresentationFamily)
    (tau : PositiveLayerWidth) (epsilon beta : ℝ) {d : ℕ}
    (centers : L.incidence.Edge → Position d) (radius speed : ℝ)
    (state : Definition73AllEdgeRealAssociatedVariables d L.incidence)
    (nonzero : section14LeafFactor L family tau epsilon beta centers radius speed state ≠ 0) :
    (state.2 ∈ definition73RealAssociatedTimeDomain L.layers tau ∧
      ∀ atom, state ∈ (family atom).definition73RegularContactStateSet epsilon) ∧
      state ∈ section14LeafLocalization L centers radius speed := by
  unfold section14LeafFactor at nonzero
  by_cases located : state ∈ section14LeafLocalization L centers radius speed
  · refine ⟨?_, located⟩
    by_contra outside
    apply nonzero
    unfold Section14SupportedTerminalAmplitude.factor
    rw [ite_eq_right outside, ENNReal.ofReal_zero, zero_mul]
  · exfalso
    apply nonzero
    rw [Set.indicator_of_notMem located, mul_zero]

/-- The leaf factor is at most the native end-Gaussian factor of a single-atom leaf. -/
theorem section14LeafFactor_le_endGaussian (L : MoleculeData)
    (family : L.incidence.Definition73AtomBranchPresentationFamily)
    (atom : L.incidence.Atom) (onlyAtom : ∀ other : L.incidence.Atom, other = atom)
    (tau : PositiveLayerWidth) {epsilon : ℝ} (he : 0 < epsilon) (beta : ℝ) (side : Side) {d : ℕ}
    (centers : L.incidence.Edge → Position d) (radius speed : ℝ)
    (state : Definition73AllEdgeRealAssociatedVariables d L.incidence) :
    section14LeafFactor L family tau epsilon beta centers radius speed state ≤
      ENNReal.ofReal |section14ThreeEndGaussianFactor L tau epsilon beta atom side family state| := by
  unfold section14LeafFactor
  calc
    _ ≤ ENNReal.ofReal (Section14SupportedTerminalAmplitude.factor L family tau epsilon
        (beta / 8) state) * 1 := by
      gcongr
      by_cases located : state ∈ section14LeafLocalization L centers radius speed
      · rw [Set.indicator_of_mem located, Pi.one_apply]
      · rw [Set.indicator_of_notMem located]
        exact zero_le_one
    _ = ENNReal.ofReal (section14ThreeEndGaussianFactor L tau epsilon beta atom side family state) := by
      rw [mul_one, Section14SupportedTerminalAmplitude.factor_eq_native_one_atom L family atom
        onlyAtom tau he beta side state]
    _ ≤ _ := ENNReal.ofReal_le_ofReal (le_abs_self _)

/-! ## The clock window -/

/-- Every strict clock of the time domain lies in `[-T, T]` for `max 1 ellHi * τ ≤ T`. -/
theorem abs_le_of_mem_timeDomain {M : RawIncidence} (layers : LayerData M)
    (tau : PositiveLayerWidth) {T : ℝ}
    (window : max 1 (layers.bounds.ellHi : ℝ) * (tau.1 : ℝ) ≤ T)
    {times : Definition73RealAtomTimes M}
    (member : times ∈ definition73RealAssociatedTimeDomain layers tau) (atom : M.Atom) :
    |times atom| ≤ T := by
  obtain ⟨lower, upper⟩ := member.1 atom
  have positive : (0 : ℝ) < (tau.1 : ℝ) := NNReal.coe_pos.mpr tau.2
  have layerUpper : ((layers.atomLayer atom).1 : ℝ) ≤ (layers.bounds.ellHi : ℝ) := by
    exact_mod_cast AtomLayer.le_upper (layers.atomLayer atom)
  have layerNonneg : (0 : ℝ) ≤ ((layers.atomLayer atom).1 : ℝ) := Nat.cast_nonneg _
  have big : (layers.bounds.ellHi : ℝ) ≤ max 1 (layers.bounds.ellHi : ℝ) := le_max_right _ _
  have one : (1 : ℝ) ≤ max 1 (layers.bounds.ellHi : ℝ) := le_max_left _ _
  have below : -(tau.1 : ℝ) ≤ (((layers.atomLayer atom).1 : ℝ) - 1) * (tau.1 : ℝ) := by
    nlinarith
  have unit : (tau.1 : ℝ) ≤ max 1 (layers.bounds.ellHi : ℝ) * (tau.1 : ℝ) := by
    nlinarith
  have above : ((layers.atomLayer atom).1 : ℝ) * (tau.1 : ℝ) ≤
      max 1 (layers.bounds.ellHi : ℝ) * (tau.1 : ℝ) :=
    mul_le_mul_of_nonneg_right (layerUpper.trans big) positive.le
  rw [abs_le]
  constructor <;> linarith

/-! ## The `{2}` contact bound -/

/-- A nonzero lower integral has a point where an almost-sure property holds and the
integrand is nonzero. -/
private theorem exists_of_lintegral_ne_zero {X : Type*} [MeasurableSpace X]
    {mu : Measure X} {U : X → ℝ≥0∞} {P : X → Prop} (ae : ∀ᵐ x ∂mu, P x)
    (nonzero : (∫⁻ x, U x ∂mu) ≠ 0) : ∃ x, U x ≠ 0 ∧ P x := by
  by_contra none
  apply nonzero
  have zero : ∀ᵐ x ∂mu, U x = 0 := by
    filter_upwards [ae] with x hx
    by_contra other
    exact none ⟨x, other, hx⟩
  calc (∫⁻ x, U x ∂mu) = ∫⁻ _, 0 ∂mu := lintegral_congr_ae zero
    _ = 0 := lintegral_zero

/-- The abstract `{2}` contact bound: a kernel that reads back its boundary, whose localized
integral is at most one, and whose factor support makes the two fixed-end lines meet. -/
private theorem contact_bound_of_support {M : RawIncidence} {d : ℕ}
    (K : Kernel (Definition73FixedPhaseConfiguration d M) (Definition73AllEdgeRealAssociatedVariables d M))
    (U : Definition73AllEdgeRealAssociatedVariables d M → ℝ≥0∞) (c : ℝ≥0∞)
    {epsilon T speed : ℝ} (copyEdge ownEdge : M.Edge)
    (copyMem : copyEdge ∈ M.fixedEndEdges) (ownMem : ownEdge ∈ M.fixedEndEdges)
    (boundary : Definition73FixedPhaseConfiguration d M)
    (readback : ∀ᵐ state ∂K boundary, definition73RestrictFixedPhase d M state.1 = boundary)
    (unit : c * (∫⁻ state, U state ∂K boundary) ≤ 1)
    (support : ∀ state, U state ≠ 0 →
      (state.1 copyEdge, state.1 ownEdge) ∈ lineContactPairs epsilon (-T) T ∩
        {pair : PhasePoint d × PhasePoint d | ‖pair.2.2‖ ≤ speed}) :
    c * (∫⁻ state, U state ∂K boundary) ≤
      (lineContactPairs epsilon (-T) T ∩
          {pair : PhasePoint d × PhasePoint d | ‖pair.2.2‖ ≤ speed}).indicator 1
        (boundary ⟨copyEdge, copyMem⟩, boundary ⟨ownEdge, ownMem⟩) := by
  by_cases inside : (boundary ⟨copyEdge, copyMem⟩, boundary ⟨ownEdge, ownMem⟩) ∈
      lineContactPairs epsilon (-T) T ∩ {pair : PhasePoint d × PhasePoint d | ‖pair.2.2‖ ≤ speed}
  · rw [Set.indicator_of_mem inside, Pi.one_apply]
    exact unit
  · rw [Set.indicator_of_notMem inside]
    have zero : (∫⁻ state, U state ∂K boundary) = 0 := by
      by_contra nonzero
      obtain ⟨state, value, read⟩ := exists_of_lintegral_ne_zero readback nonzero
      apply inside
      have copyRead : state.1 copyEdge = boundary ⟨copyEdge, copyMem⟩ :=
        congrFun read ⟨copyEdge, copyMem⟩
      have ownRead : state.1 ownEdge = boundary ⟨ownEdge, ownMem⟩ :=
        congrFun read ⟨ownEdge, ownMem⟩
      rw [← copyRead, ← ownRead]
      exact support state value
    rw [zero, mul_zero]

/-- The lines of two fixed ends lying on the two slot lines of a presentation meet at a
regular contact, at the atom's clock; with the strict clock window and the cap, the pair
of their phases is in the contact set. -/
private theorem slot_lines_contact {M : RawIncidence} {d : ℕ} {atom : M.Atom}
    (P : M.Definition73AtomBranchPresentation atom) {epsilon T speed : ℝ}
    (state : Definition73AllEdgeRealAssociatedVariables d M)
    (regular : state ∈ P.definition73RegularContactStateSet epsilon)
    (clock : |state.2 atom| ≤ T) (copyEdge ownEdge : M.Edge) (side₀ side₁ : Side)
    (slots : (copyEdge = slotEdge P side₀ 0 ∧ ownEdge = slotEdge P side₁ 1) ∨
      (copyEdge = slotEdge P side₁ 1 ∧ ownEdge = slotEdge P side₀ 0))
    (cap : ‖(state.1 ownEdge).2‖ ≤ speed) :
    (state.1 copyEdge, state.1 ownEdge) ∈ lineContactPairs epsilon (-T) T ∩
      {pair : PhasePoint d × PhasePoint d | ‖pair.2.2‖ ≤ speed} := by
  have meet := regular_lines_meet P regular side₀ side₁
  refine ⟨⟨state.2 atom, abs_le.mp clock, ?_⟩, cap⟩
  rcases slots with ⟨copySlot, ownSlot⟩ | ⟨copySlot, ownSlot⟩
  · rw [copySlot, ownSlot]
    exact meet
  · rw [copySlot, ownSlot]
    exact linesMeet_comm.mp meet

/-- **The `{2}` contact bound, one-sided kernel.** At EVERY boundary, the normalized localized
integral of a one-sided whole-`{2}` leaf is at most the indicator that the lines of its two fixed
ends meet at distance `ε` at a clock of `[-T, T]` with the second fixed end capped. -/
theorem section14_two_leaf_contact_bound
    {d : ℕ} (hd : 0 < d) (tau : PositiveLayerWidth) {T epsilon : ℝ} (he : 0 < epsilon)
    (beta speed : ℝ) (second : MoleculeData) (swf : second.WellFormed)
    (noEmpty : ∀ edge : second.incidence.Edge, second.incidence.edgeForm edge ≠ .emptyEnd)
    (shape : second.incidence.PieceIsTwo Finset.univ Finset.univ)
    (side : Side) (sided : FixedEndsOnSide second side)
    (window : max 1 (second.layers.bounds.ellHi : ℝ) * (tau.1 : ℝ) ≤ T)
    (copyEdge ownEdge : second.incidence.Edge)
    (copyMem : copyEdge ∈ second.incidence.fixedEndEdges)
    (ownMem : ownEdge ∈ second.incidence.fixedEndEdges) (distinct : copyEdge ≠ ownEdge)
    (family : second.incidence.Definition73AtomBranchPresentationFamily)
    (centers : second.incidence.Edge → Position d) (radius : ℝ)
    (boundary : Definition73FixedPhaseConfiguration d second.incidence) :
    ENNReal.ofReal (definition73AssociatedEpsilonFactor d second.incidence epsilon) *
        (∫⁻ state, section14LeafFactor second family tau epsilon beta centers radius speed state
          ∂fixedSideKernel second swf (canonicalFamily swf) side d epsilon boundary) ≤
      (lineContactPairs epsilon (-T) T ∩
          {pair : PhasePoint d × PhasePoint d | ‖pair.2.2‖ ≤ speed}).indicator 1
        (boundary ⟨copyEdge, copyMem⟩, boundary ⟨ownEdge, ownMem⟩) := by
  classical
  obtain ⟨chosen, allAtoms, atChosen⟩ := shape
  let atom := chosen
  have onlyAtom (other : second.incidence.Atom) : other = atom :=
    onlyAtom_of_univ_eq_singleton allAtoms atom other
  have facts := section14_single_atom_two_leaf_bound second swf noEmpty ⟨chosen, allAtoms, atChosen⟩
    atom side sided
  obtain ⟨fixedIff, _energy, analytic⟩ := facts
  obtain ⟨readback, gaussian⟩ := analytic d hd epsilon he
  apply contact_bound_of_support _ _ _ copyEdge ownEdge copyMem ownMem boundary
    (readback boundary)
  · calc
      _ ≤ ENNReal.ofReal (definition73AssociatedEpsilonFactor d second.incidence epsilon) *
          (∫⁻ state, ENNReal.ofReal |section14ThreeEndGaussianFactor second tau epsilon beta atom
            .bottom family state|
            ∂fixedSideKernel second swf (canonicalFamily swf) side d epsilon boundary) := by
        gcongr with state
        exact section14LeafFactor_le_endGaussian second family atom onlyAtom tau he beta .bottom
          centers radius speed state
      _ ≤ 1 := (gaussian family tau beta boundary).2.2
  · intro state nonzero
    obtain ⟨⟨clock, contact⟩, located⟩ := section14LeafFactor_support second family tau epsilon beta
      centers radius speed state nonzero
    have window' := abs_le_of_mem_timeDomain second.layers tau window clock atom
    have cap : ‖(state.1 ownEdge).2‖ ≤ speed := (located ownEdge).2
    let P := family atom
    -- the two fixed ends are the two ends on the fixed side, in the two slots
    have sideShape (edge : second.incidence.Edge) :
        second.incidence.IsEndOnSide side edge ↔
          edge = slotEdge P side 0 ∨ edge = slotEdge P side 1 := by
      cases side with
      | bottom =>
          exact OrientedTwoAtomCutCarriers.single_atom_bottom_shape swf.linePathWellFormed
            swf.parentAcyclic atom onlyAtom noEmpty P edge
      | top =>
          exact single_atom_top_shape swf.linePathWellFormed swf.parentAcyclic atom onlyAtom
            noEmpty P edge
    have copySlots := (sideShape copyEdge).mp ((fixedIff copyEdge).mp copyMem)
    have ownSlots := (sideShape ownEdge).mp ((fixedIff ownEdge).mp ownMem)
    have slots : (copyEdge = slotEdge P side 0 ∧ ownEdge = slotEdge P side 1) ∨
        (copyEdge = slotEdge P side 1 ∧ ownEdge = slotEdge P side 0) := by
      rcases copySlots with copy0 | copy1 <;> rcases ownSlots with own0 | own1
      · exact absurd (copy0.trans own0.symm) distinct
      · exact Or.inl ⟨copy0, own1⟩
      · exact Or.inr ⟨copy1, own0⟩
      · exact absurd (copy1.trans own1.symm) distinct
    exact slot_lines_contact P state (contact atom) window' copyEdge ownEdge side side slots cap

/-! ## The pinned O `{2}` leaf -/

/-- A whole-`{2}` single-atom leaf without empty edges with a fixed top end and a fixed bottom
end: its atom is O and a presentation carries the fixed ends as TOP0/BOTTOM1. -/
theorem exists_mixed_presentation (target : MoleculeData) (twf : target.WellFormed)
    (shape : target.incidence.PieceIsTwo Finset.univ Finset.univ)
    (atom : target.incidence.Atom)
    (hasTop : ∃ edge : target.incidence.Edge,
      edge ∈ target.incidence.fixedEndEdges ∧ target.incidence.IsTopEnd edge)
    (hasBottom : ∃ edge : target.incidence.Edge,
      edge ∈ target.incidence.fixedEndEdges ∧ target.incidence.IsBottomEnd edge) :
    target.incidence.atomKind atom = .O ∧
      ∃ presentation : target.incidence.Definition73AtomBranchPresentation atom,
        ∀ edge : target.incidence.Edge, edge ∈ target.incidence.fixedEndEdges ↔
          edge = presentation.topEdgeAtSlot 0 ∨ edge = presentation.bottomEdgeAtSlot 1 := by
  classical
  obtain ⟨chosen, allAtoms, atChosen⟩ := shape
  have onlyAtom (other : target.incidence.Atom) : other = atom :=
    onlyAtom_of_univ_eq_singleton allAtoms atom other
  have shapeAt : target.incidence.PieceIsTwoAt Finset.univ Finset.univ atom :=
    onlyAtom chosen ▸ atChosen
  obtain ⟨topEdge, topMember, topEnd⟩ := hasTop
  obtain ⟨bottomEdge, bottomMember, bottomEnd⟩ := hasBottom
  have topForm := (target.incidence.mem_fixedEndEdges _).mp topMember
  have bottomForm := (target.incidence.mem_fixedEndEdges _).mp bottomMember
  obtain ⟨upper, upperMember, upperSide⟩ : ∃ port ∈ target.incidence.portsOfEdge topEdge,
      target.incidence.portSide port = .top := by
    rcases ((target.incidence.isTopEnd_iff _).mp topEnd).2 with empty | witness
    · rw [topForm] at empty
      cases empty
    · exact witness
  obtain ⟨lower, lowerMember, lowerSide⟩ : ∃ port ∈ target.incidence.portsOfEdge bottomEdge,
      target.incidence.portSide port = .bottom := by
    rcases ((target.incidence.isBottomEnd_iff _).mp bottomEnd).2 with empty | witness
    · rw [bottomForm] at empty
      cases empty
    · exact witness
  have upperFixed :
      target.incidence.edgeForm (target.incidence.portEdge upper) = .nonemptyEnd .fixed := by
    rw [(target.incidence.mem_portsOfEdge _ _).mp upperMember]
    exact topForm
  have lowerFixed :
      target.incidence.edgeForm (target.incidence.portEdge lower) = .nonemptyEnd .fixed := by
    rw [(target.incidence.mem_portsOfEdge _ _).mp lowerMember]
    exact bottomForm
  obtain ⟨hO, presentation, _upperRead, _lowerRead, fixedCarrier⟩ :=
    ActualMixedFixedPortPresentation.exists_presentation_of_whole_two_mixed_fixed_ports
      target.incidence twf.linePathWellFormed twf.atomsHaveTwoTopPorts twf.atomsHaveTwoBottomPorts
      atom onlyAtom shapeAt upper lower (onlyAtom _) (onlyAtom _) upperSide lowerSide upperFixed
      lowerFixed
  exact ⟨hO, presentation, fixedCarrier⟩

/-- **The `{2}` contact bound, pinned O kernel.** At EVERY boundary, the normalized localized
integral of B4's pinned O leaf (a whole-`{2}` leaf with a fixed top end and a fixed bottom end)
is at most the indicator that the lines of its two fixed ends meet at distance `ε` at a clock of
`[-T, T]` with the second fixed end capped. -/
theorem section14_pinned_two_leaf_contact_bound
    {d : ℕ} (hd : 0 < d) (tau : PositiveLayerWidth) {T epsilon : ℝ} (he : 0 < epsilon)
    (beta speed : ℝ) (second : MoleculeData) (swf : second.WellFormed)
    (noEmpty : ∀ edge : second.incidence.Edge, second.incidence.edgeForm edge ≠ .emptyEnd)
    (shape : second.incidence.PieceIsTwo Finset.univ Finset.univ)
    (hasTop : ∃ edge : second.incidence.Edge,
      edge ∈ second.incidence.fixedEndEdges ∧ second.incidence.IsTopEnd edge)
    (hasBottom : ∃ edge : second.incidence.Edge,
      edge ∈ second.incidence.fixedEndEdges ∧ second.incidence.IsBottomEnd edge)
    (window : max 1 (second.layers.bounds.ellHi : ℝ) * (tau.1 : ℝ) ≤ T)
    (copyEdge ownEdge : second.incidence.Edge)
    (copyMem : copyEdge ∈ second.incidence.fixedEndEdges)
    (ownMem : ownEdge ∈ second.incidence.fixedEndEdges) (distinct : copyEdge ≠ ownEdge)
    (family : second.incidence.Definition73AtomBranchPresentationFamily)
    (centers : second.incidence.Edge → Position d) (radius : ℝ)
    (boundary : Definition73FixedPhaseConfiguration d second.incidence) :
    ENNReal.ofReal (definition73AssociatedEpsilonFactor d second.incidence epsilon) *
        (∫⁻ state, section14LeafFactor second family tau epsilon beta centers radius speed state
          ∂pinnedOKernel second swf d epsilon boundary) ≤
      (lineContactPairs epsilon (-T) T ∩
          {pair : PhasePoint d × PhasePoint d | ‖pair.2.2‖ ≤ speed}).indicator 1
        (boundary ⟨copyEdge, copyMem⟩, boundary ⟨ownEdge, ownMem⟩) := by
  classical
  obtain ⟨chosen, allAtoms, atChosen⟩ := shape
  let atom := chosen
  have onlyAtom (other : second.incidence.Atom) : other = atom :=
    onlyAtom_of_univ_eq_singleton allAtoms atom other
  have facts := section14_single_atom_pinned_two_leaf_bound second swf noEmpty
    ⟨chosen, allAtoms, atChosen⟩ atom hasTop hasBottom
  obtain ⟨_kind, _energy, analytic⟩ := facts
  obtain ⟨readback, gaussian⟩ := analytic d hd epsilon he
  obtain ⟨_hO, P, fixedCarrier⟩ := exists_mixed_presentation second swf ⟨chosen, allAtoms, atChosen⟩
    atom hasTop hasBottom
  apply contact_bound_of_support _ _ _ copyEdge ownEdge copyMem ownMem boundary
    (readback boundary)
  · calc
      _ ≤ ENNReal.ofReal (definition73AssociatedEpsilonFactor d second.incidence epsilon) *
          (∫⁻ state, ENNReal.ofReal |section14ThreeEndGaussianFactor second tau epsilon beta atom
            .bottom family state| ∂pinnedOKernel second swf d epsilon boundary) := by
        gcongr with state
        exact section14LeafFactor_le_endGaussian second family atom onlyAtom tau he beta .bottom
          centers radius speed state
      _ ≤ 1 := (gaussian family tau beta boundary).2.2
  · intro state nonzero
    obtain ⟨⟨clock, contact⟩, located⟩ := section14LeafFactor_support second family tau epsilon beta
      centers radius speed state nonzero
    have window' := abs_le_of_mem_timeDomain second.layers tau window clock atom
    have cap : ‖(state.1 ownEdge).2‖ ≤ speed := (located ownEdge).2
    have regular : state ∈ P.definition73RegularContactStateSet epsilon := by
      rw [← RawIncidence.Definition73AtomBranchPresentation.definition73RegularContactStateSet_eq_of_presentation
        swf.linePathWellFormed (family atom) P epsilon]
      exact contact atom
    have copySlots := (fixedCarrier copyEdge).mp copyMem
    have ownSlots := (fixedCarrier ownEdge).mp ownMem
    have slots : (copyEdge = slotEdge P .top 0 ∧ ownEdge = slotEdge P .bottom 1) ∨
        (copyEdge = slotEdge P .bottom 1 ∧ ownEdge = slotEdge P .top 0) := by
      rcases copySlots with copy0 | copy1 <;> rcases ownSlots with own0 | own1
      · exact absurd (copy0.trans own0.symm) distinct
      · exact Or.inl ⟨copy0, own1⟩
      · exact Or.inr ⟨copy1, own0⟩
      · exact absurd (copy1.trans own1.symm) distinct
    exact slot_lines_contact P state regular window' copyEdge ownEdge .top .bottom slots cap

end

end Boltzmann.HardSphere
