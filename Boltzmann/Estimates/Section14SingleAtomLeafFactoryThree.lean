module

public import Boltzmann.Molecule.Section14SingleAtomLeafFactoryGeometry
public import Boltzmann.Estimates.Section14ThreeClockNearFactory

/-!
# Explicit-kernel single-atom whole-{3} leaf factories (node B5r, part a)

Locked arXiv:2408.07818v3, Definition 8.11(2) (printed p. 71), Proposition 9.1(2) and
(9.14)--(9.15) (printed pp. 75--78), Section 14.3 (printed p. 169). The sided spines of a
fixed-top source integrate each single-atom fixed leaf with the one-sided kernel

  `K = MixedFixedRootComposition.fixedSideKernel target twf (canonicalFamily twf) side d ε`

at EVERY fixed tuple (its copied boundary). The published factories
`section14_actual_C_three_clock_and_event_gain` / `section14_actual_O_three_clock_and_event_gain`
only produce an existentially chosen kernel for a canonical component restriction. Here the
kernel is `K` itself, for an ARBITRARY single-atom well-formed target without empty edges,
whose fixed ends lie on one side `side` (the C and O cases). At every fixed tuple:

* readback: `K fixed` is carried by the fixed tuple;
* clock bound: the same normalized clock/supported-amplitude bound, for the supported amplitude
  `Section14SupportedTerminalAmplitude.factor target family` of ANY presentation family
  (in particular `canonicalFamily twf`; the factor does not depend on the family);
* near-event gain: the same four-event (C) or serial-respecting (O) gain, thresholds and
  exponents verbatim.

Route: `K fixed` IS the retained kernel of the anchored family read through the single-fixed
chart (`fixedSideKernel_top_apply_eq_chart` / `..._bottom_...`, by schedule/presentation
independence), so the published leaf proofs run unchanged on `K`.

Hypotheses beyond the published ones: no empty edge (needed, see the geometry file; it holds
for every fixed output, `generalCutOutput_false_noEmpty`) and the explicit one-sided boundary
`sided : FixedEndsOnSide target side` of the fixed end (for spine leaves it is
`fixedOutput_fixedEndsAreTop` / `parentless_fixedOutput_fixedEndsAreBottom`; in general
`exists_sided_of_three` supplies a side). No source identity, kind or estimate is assumed.
Not claimed: the joint-law disintegration conjunct of the published factories (not needed
for the every-tuple leaf), any {2} leaf (see `Section14SingleAtomLeafFactoryTwo`), any
two-sided O {2} leaf.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical MeasureTheory ProbabilityTheory Boltzmann.Molecule
open RetainedFixedBottomDisintegration RetainedFixedTopDisintegration
open MixedFixedRootComposition ActualNativeFreeSpine Section14FixedTopCutStepLaw
open Section14SingleAtomLeafFactory
open scoped ENNReal

noncomputable section

attribute [local instance 900] Fintype.ofFinite

/-- The supported terminal amplitude does not depend on the presentation family: regular
contact is presentation-independent and each velocity factor is symmetric in the two
bottom slots. -/
theorem section14SupportedTerminalFactor_eq_of_presentations (data : MoleculeData)
    (hpath : data.incidence.LinePathWellFormed)
    (first second : data.incidence.Definition73AtomBranchPresentationFamily)
    (tau : PositiveLayerWidth) (epsilon weight : ℝ) {d : ℕ}
    (state : Definition73AllEdgeRealAssociatedVariables d data.incidence) :
    Section14SupportedTerminalAmplitude.factor data first tau epsilon weight state =
      Section14SupportedTerminalAmplitude.factor data second tau epsilon weight state := by
  have regular := allRegular_iff_of_presentations hpath first second epsilon state
  have speed (atom : data.incidence.Atom) :
      ‖(state.1 ((first atom).bottomEdgeAtSlot 0)).2 -
          (state.1 ((first atom).bottomEdgeAtSlot 1)).2‖ =
        ‖(state.1 ((second atom).bottomEdgeAtSlot 0)).2 -
          (state.1 ((second atom).bottomEdgeAtSlot 1)).2‖ := by
    rcases RawIncidence.Definition73AtomBranchPresentation.direct_or_simultaneouslySwapped hpath
        (first atom) (second atom) with direct | swapped
    · simp only [RawIncidence.Definition73AtomBranchPresentation.bottomEdgeAtSlot_zero,
        RawIncidence.Definition73AtomBranchPresentation.bottomEdgeAtSlot_one, direct.1, direct.2.1]
    · simp only [RawIncidence.Definition73AtomBranchPresentation.bottomEdgeAtSlot_zero,
        RawIncidence.Definition73AtomBranchPresentation.bottomEdgeAtSlot_one, swapped.1,
        swapped.2.1]
      exact norm_sub_rev _ _
  have amplitude : Section14NormalizedTerminalAmplitude.amplitude data first weight state =
      Section14NormalizedTerminalAmplitude.amplitude data second weight state := by
    change Real.exp _ / (∏ atom : data.incidence.Atom,
        ((1 : ℝ) + ‖(state.1 ((first atom).bottomEdgeAtSlot 0)).2 -
          (state.1 ((first atom).bottomEdgeAtSlot 1)).2‖)) =
      Real.exp _ / (∏ atom : data.incidence.Atom,
        ((1 : ℝ) + ‖(state.1 ((second atom).bottomEdgeAtSlot 0)).2 -
          (state.1 ((second atom).bottomEdgeAtSlot 1)).2‖))
    simp only [speed]
  unfold Section14SupportedTerminalAmplitude.factor
  rw [amplitude]
  split_ifs with firstSupport secondSupport secondSupport
  · rfl
  · exact absurd ⟨firstSupport.1, regular.mp firstSupport.2⟩ secondSupport
  · exact absurd ⟨secondSupport.1, regular.mpr secondSupport.2⟩ firstSupport
  · rfl

/-- **(a), C.** An arbitrary single-atom whole-{3} C target without empty edges and with its
fixed end on side `side`: readback, clock bound and four-event near gain on the exposed
one-sided kernel `K` at every fixed tuple. -/
theorem section14_single_atom_C_three_leaf_clock_and_event_gain
    (target : MoleculeData) (twf : target.WellFormed)
    (noEmpty : ∀ edge : target.incidence.Edge, target.incidence.edgeForm edge ≠ .emptyEnd)
    (shape : target.incidence.PieceIsThree Finset.univ Finset.univ)
    (hC : target.incidence.IsCMolecule)
    (atom : target.incidence.Atom) (side : Side) (sided : FixedEndsOnSide target side) :
    ∃ (port : target.incidence.Port)
      (presentations : target.incidence.Definition73AtomBranchPresentationFamily),
      target.incidence.portAtom port = atom ∧
      (∀ other : target.incidence.Port,
        target.incidence.edgeForm (target.incidence.portEdge other) = .nonemptyEnd .fixed ↔
          other = port) ∧
      target.incidence.portSide port = side ∧
      ((target.incidence.portSide port = .top ∧
        (presentations atom).topPortAtSlot 0 = port ∧
        (∀ edge : target.incidence.Edge, edge ∈ target.incidence.fixedEndEdges ↔
          edge = (presentations atom).topEdgeAtSlot 0)) ∨
       (target.incidence.portSide port = .bottom ∧
        (presentations atom).bottomPortAtSlot 0 = port ∧
        (∀ edge : target.incidence.Edge, edge ∈ target.incidence.fixedEndEdges ↔
          edge = (presentations atom).bottomEdgeAtSlot 0))) ∧
      (∀ edge : target.incidence.Edge, target.incidence.IsBottomEnd edge ↔
        edge = (presentations atom).bottomEdgeAtSlot 0 ∨
          edge = (presentations atom).bottomEdgeAtSlot 1) ∧
      (∀ edge : target.incidence.Edge, target.incidence.IsTopEnd edge ↔
        edge = (presentations atom).topEdgeAtSlot 0 ∨
          edge = (presentations atom).topEdgeAtSlot 1) ∧
      ∀ (d : ℕ), 2 ≤ d → ∀ (epsilon : ℝ), 0 < epsilon →
        (∀ fixed : Definition73FixedPhaseConfiguration d target.incidence,
          ∀ᵐ state ∂fixedSideKernel target twf (canonicalFamily twf) side d epsilon fixed,
            definition73RestrictFixedPhase d target.incidence state.1 = fixed) ∧
        (∀ (family : target.incidence.Definition73AtomBranchPresentationFamily)
            (tau : PositiveLayerWidth) (beta : ℝ) (G : ℝ → ℝ≥0∞),
          Measurable G → ∀ fixed : Definition73FixedPhaseConfiguration d target.incidence,
            ENNReal.ofReal (definition73AssociatedEpsilonFactor d target.incidence epsilon) *
              (∫⁻ state, G (state.2 atom) * ENNReal.ofReal
                |Section14SupportedTerminalAmplitude.factor target family tau epsilon
                  (beta / 8) state|
                ∂fixedSideKernel target twf (canonicalFamily twf) side d epsilon fixed) ≤
              (∫⁻ time : ℝ, G time ∂volume) *
                Boltzmann.Estimates.collisionLocalizationMass (beta / 8) d) ∧
        ∀ (tau : PositiveLayerWidth),
          epsilon ≤ Real.exp (-ActualCompositeWeakEventGain.thresholdCoefficient d tau) →
          ∀ (upsilon : ℝ), 0 < upsilon ∧ upsilon < 1 / 2 →
            ∀ (tstar : ℝ) (center : Position d) (Cx Cv : ℝ)
              (centers : target.incidence.Edge → Position d)
              (Q : Definition73AllEdgeRealAssociatedVariables d target.incidence → ℝ),
              Measurable Q → ∀ (B : ℝ), 0 ≤ B → (∀ state, |Q state| ≤ B) →
              (∀ state, Q state ≠ 0 →
                state.2 ∈ definition73RealAssociatedTimeDomain target.layers tau ∧
                ∀ edge : target.incidence.Edge,
                  ‖(state.1 edge).1 - centers edge‖ ≤ |Real.log epsilon| ^ Cx ∧
                  ‖(state.1 edge).2‖ ≤ |Real.log epsilon| ^ Cv) →
              let event : Set (Definition73AllEdgeRealAssociatedVariables d target.incidence) :=
                {state | |state.2 atom - tstar| ≤ epsilon ^ upsilon ∨
                  state ∈ OriginalWeakVelocityEvent.event atom (epsilon ^ upsilon) ∨
                  (∃ edge : target.incidence.Edge, edge ∈ target.incidence.edgesAtAtom atom ∧
                    edge ≠ target.incidence.portEdge port ∧
                    ‖(state.1 edge).1 - center‖ ≤ epsilon ^ (1 - upsilon)) ∨
                  (∃ edge edge' : target.incidence.Edge, edge ∈ target.incidence.edgesAtAtom atom ∧
                    edge' ∈ target.incidence.edgesAtAtom atom ∧ edge ≠ edge' ∧
                    ‖(state.1 edge).1 - (state.1 edge').1‖ ≤ epsilon ^ (1 - upsilon))}
              let selected := event.indicator Q
              let output := fun fixed =>
                definition73AssociatedEpsilonFactor d target.incidence epsilon *
                  ∫ state, selected state
                    ∂fixedSideKernel target twf (canonicalFamily twf) side d epsilon fixed
              let P := max (((d : ℝ) + 1) * Cv + 1)
                (max (max 1 (max ((d : ℝ) * Cv + 1) (2 * Cv + 1)) + 1)
                  (((d : ℝ) + 1) * max 0 Cv +
                    if target.incidence.portSide port = .top then 3 else 2))
              let gain := epsilon ^ upsilon * |Real.log epsilon| ^ (P + 1)
              ∀ fixed, Integrable selected
                  (fixedSideKernel target twf (canonicalFamily twf) side d epsilon fixed) ∧
                |output fixed| ≤ gain * B := by
  classical
  obtain ⟨port, presentations, atAtom, fixedForm, uniqueFixed, sides, bottom_shape, top_shape⟩ :=
    exists_single_fixed_family_and_carriers target twf noEmpty shape atom
  have sideRead : target.incidence.portSide port = side :=
    portSide_eq_of_sided target twf port fixedForm side sided
  refine ⟨port, presentations, atAtom, uniqueFixed, sideRead, sides, bottom_shape, top_shape, ?_⟩
  intro d hd epsilon he
  obtain ⟨chosen, allAtoms, _degree⟩ := shape
  have onlyAtom (other : target.incidence.Atom) : other = atom :=
    onlyAtom_of_univ_eq_singleton allAtoms atom other
  have one : target.incidence.atomCount = 1 := by
    have cardinal : Fintype.card target.incidence.Atom = 1 :=
      Fintype.card_eq_one_iff.mpr ⟨atom, onlyAtom⟩
    simpa only [Identity.card] using cardinal
  have atomRead : (canonicalSchedule twf).atomAt (Fin.cast one.symm (0 : Fin 1)) = atom :=
    onlyAtom _
  subst atomRead
  refine ⟨fixedSideKernel_ae_readback target twf (canonicalFamily twf) side sided d epsilon,
    ?_, ?_⟩
  · intro family tau beta G measurableG fixed
    have factorRead (state : Definition73AllEdgeRealAssociatedVariables d target.incidence) :
        Section14SupportedTerminalAmplitude.factor target family tau epsilon (beta / 8) state =
          Section14SupportedTerminalAmplitude.factor target presentations tau epsilon
            (beta / 8) state :=
      section14SupportedTerminalFactor_eq_of_presentations target twf.linePathWellFormed family
        presentations tau epsilon (beta / 8) state
    simp only [factorRead]
    cases side with
    | top =>
        rcases sides with ⟨_side, _portRead, fixed_shape⟩ | ⟨wrong, _portRead, _fixed_shape⟩
        · rw [fixedSideKernel_top_apply_eq_chart target twf (canonicalFamily twf) d he
            (canonicalSchedule twf) presentations _ fixed_shape fixed, Kernel.comap_apply]
          exact Section14ThreeClockGaussian.canonical_three_supported_clock_test
            target twf.linePathWellFormed (canonicalSchedule twf) presentations one bottom_shape
            top_shape .top fixed_shape d (by omega : 0 < d) epsilon he tau beta G measurableG fixed
        · have impossible := wrong.symm.trans sideRead
          cases impossible
    | bottom =>
        rcases sides with ⟨wrong, _portRead, _fixed_shape⟩ | ⟨_side, _portRead, fixed_shape⟩
        · have impossible := wrong.symm.trans sideRead
          cases impossible
        · rw [fixedSideKernel_bottom_apply_eq_chart target twf (canonicalFamily twf) d epsilon
            (canonicalSchedule twf) presentations _ fixed_shape fixed, Kernel.comap_apply]
          exact Section14ThreeClockGaussian.canonical_three_supported_clock_test
            target twf.linePathWellFormed (canonicalSchedule twf) presentations one bottom_shape
            top_shape .bottom fixed_shape d (by omega : 0 < d) epsilon he tau beta G measurableG
            fixed
  · intro tau hsmall upsilon hupsilon tstar center Cx Cv centers Q hQ B hB bound support
    dsimp only
    intro fixed
    cases side with
    | top =>
        rcases sides with ⟨_side, portRead, fixed_shape⟩ | ⟨wrong, _portRead, _fixed_shape⟩
        · have edgeRead : (presentations ((canonicalSchedule twf).atomAt
              (Fin.cast one.symm (0 : Fin 1)))).topEdgeAtSlot 0 = target.incidence.portEdge port :=
            congrArg target.incidence.portEdge portRead
          have facts := ActualFixedTopCCompositeWeakEventGain.integrable_and_abs_normalizedIntegral_le_C_composite_event_log
            hd (canonicalSchedule twf) twf.linePathWellFormed presentations one top_shape
            fixed_shape (hC _) target.layers tau he hsmall upsilon hupsilon
            (ActualSingleFixedNativeChart.fixedTopChart _ presentations fixed_shape d fixed)
            tstar center Cx Cv centers Q hQ B hB bound support
          rw [fixedSideKernel_top_apply_eq_chart target twf (canonicalFamily twf) d he
            (canonicalSchedule twf) presentations _ fixed_shape fixed]
          simpa only [edgeRead, sideRead, ite_true, Kernel.comap_apply, mul_assoc, mul_comm,
            mul_left_comm] using facts
        · have impossible := wrong.symm.trans sideRead
          cases impossible
    | bottom =>
        rcases sides with ⟨wrong, _portRead, _fixed_shape⟩ | ⟨_side, portRead, fixed_shape⟩
        · have impossible := wrong.symm.trans sideRead
          cases impossible
        · have edgeRead : (presentations ((canonicalSchedule twf).atomAt
              (Fin.cast one.symm (0 : Fin 1)))).bottomEdgeAtSlot 0 =
              target.incidence.portEdge port :=
            congrArg target.incidence.portEdge portRead
          have facts := ActualCompositeWeakEventGain.integrable_and_abs_normalizedIntegral_le_composite_event_log
            hd (canonicalSchedule twf) twf.linePathWellFormed presentations one bottom_shape
            fixed_shape (hC _) target.layers tau he hsmall upsilon hupsilon
            (ActualSingleFixedNativeChart.fixedBottomChart _ presentations fixed_shape d fixed)
            tstar center Cx Cv centers Q hQ B hB bound support
          rw [fixedSideKernel_bottom_apply_eq_chart target twf (canonicalFamily twf) d epsilon
            (canonicalSchedule twf) presentations _ fixed_shape fixed]
          simpa only [ActualCompositeWeakEvent.event, edgeRead, sideRead, reduceCtorEq, ite_false,
            Kernel.comap_apply, mul_assoc, mul_comm, mul_left_comm] using facts

/-- **(a), O.** An arbitrary single-atom whole-{3} O target without empty edges and with its
fixed end on side `side`: readback, clock bound and serial-respecting near gain on the exposed
one-sided kernel `K` at every fixed tuple. -/
theorem section14_single_atom_O_three_leaf_clock_and_event_gain
    (target : MoleculeData) (twf : target.WellFormed)
    (noEmpty : ∀ edge : target.incidence.Edge, target.incidence.edgeForm edge ≠ .emptyEnd)
    (shape : target.incidence.PieceIsThree Finset.univ Finset.univ)
    (hO : ∀ atom : target.incidence.Atom, target.incidence.atomKind atom = .O)
    (atom : target.incidence.Atom) (side : Side) (sided : FixedEndsOnSide target side) :
    ∃ (port : target.incidence.Port)
      (presentations : target.incidence.Definition73AtomBranchPresentationFamily),
      target.incidence.portAtom port = atom ∧
      (∀ other : target.incidence.Port,
        target.incidence.edgeForm (target.incidence.portEdge other) = .nonemptyEnd .fixed ↔
          other = port) ∧
      target.incidence.portSide port = side ∧
      ((target.incidence.portSide port = .top ∧
        (presentations atom).topPortAtSlot 0 = port ∧
        (∀ edge : target.incidence.Edge, edge ∈ target.incidence.fixedEndEdges ↔
          edge = (presentations atom).topEdgeAtSlot 0)) ∨
       (target.incidence.portSide port = .bottom ∧
        (presentations atom).bottomPortAtSlot 0 = port ∧
        (∀ edge : target.incidence.Edge, edge ∈ target.incidence.fixedEndEdges ↔
          edge = (presentations atom).bottomEdgeAtSlot 0))) ∧
      (∀ edge : target.incidence.Edge, target.incidence.IsBottomEnd edge ↔
        edge = (presentations atom).bottomEdgeAtSlot 0 ∨
          edge = (presentations atom).bottomEdgeAtSlot 1) ∧
      (∀ edge : target.incidence.Edge, target.incidence.IsTopEnd edge ↔
        edge = (presentations atom).topEdgeAtSlot 0 ∨
          edge = (presentations atom).topEdgeAtSlot 1) ∧
      ∀ (d : ℕ), 2 ≤ d → ∀ (epsilon : ℝ), 0 < epsilon →
        (∀ fixed : Definition73FixedPhaseConfiguration d target.incidence,
          ∀ᵐ state ∂fixedSideKernel target twf (canonicalFamily twf) side d epsilon fixed,
            definition73RestrictFixedPhase d target.incidence state.1 = fixed) ∧
        (∀ (family : target.incidence.Definition73AtomBranchPresentationFamily)
            (tau : PositiveLayerWidth) (beta : ℝ) (G : ℝ → ℝ≥0∞),
          Measurable G → ∀ fixed : Definition73FixedPhaseConfiguration d target.incidence,
            ENNReal.ofReal (definition73AssociatedEpsilonFactor d target.incidence epsilon) *
              (∫⁻ state, G (state.2 atom) * ENNReal.ofReal
                |Section14SupportedTerminalAmplitude.factor target family tau epsilon
                  (beta / 8) state|
                ∂fixedSideKernel target twf (canonicalFamily twf) side d epsilon fixed) ≤
              (∫⁻ time : ℝ, G time ∂volume) *
                Boltzmann.Estimates.collisionLocalizationMass (beta / 8) d) ∧
        ∀ (tau : PositiveLayerWidth),
          epsilon ≤ Real.exp (-ActualOCompositeWeakEventGain.thresholdCoefficient d tau) →
          ∀ (upsilon : ℝ), 0 < upsilon ∧ upsilon < 1 / 2 →
            ∀ (tstar : ℝ) (center : Position d) (Cx Cv : ℝ)
              (centers : target.incidence.Edge → Position d)
              (Q : Definition73AllEdgeRealAssociatedVariables d target.incidence → ℝ),
              Measurable Q → ∀ (B : ℝ), 0 ≤ B → (∀ state, |Q state| ≤ B) →
              (∀ state, Q state ≠ 0 →
                state.2 ∈ definition73RealAssociatedTimeDomain target.layers tau ∧
                ∀ edge : target.incidence.Edge,
                  ‖(state.1 edge).1 - centers edge‖ ≤ |Real.log epsilon| ^ Cx ∧
                  ‖(state.1 edge).2‖ ≤ |Real.log epsilon| ^ Cv) →
              let legalPair := fun edge edge' : target.incidence.Edge =>
                edge ≠ edge' ∧
                  ({edge, edge'} : Finset target.incidence.Edge) ≠
                    {(presentations atom).bottomEdgeAtSlot 0, (presentations atom).topEdgeAtSlot 0} ∧
                  ({edge, edge'} : Finset target.incidence.Edge) ≠
                    {(presentations atom).bottomEdgeAtSlot 1, (presentations atom).topEdgeAtSlot 1}
              let event : Set (Definition73AllEdgeRealAssociatedVariables d target.incidence) :=
                {state | |state.2 atom - tstar| ≤ epsilon ^ upsilon ∨
                  (∃ edge edge' : target.incidence.Edge, edge ∈ target.incidence.edgesAtAtom atom ∧
                    edge' ∈ target.incidence.edgesAtAtom atom ∧ legalPair edge edge' ∧
                    ‖(state.1 edge).2 - (state.1 edge').2‖ ≤ epsilon ^ upsilon) ∨
                  (∃ edge : target.incidence.Edge, edge ∈ target.incidence.edgesAtAtom atom ∧
                    edge ≠ (presentations atom).topEdgeAtSlot 0 ∧
                    edge ≠ (presentations atom).bottomEdgeAtSlot 0 ∧
                    ‖(state.1 edge).1 - center‖ ≤ epsilon ^ (1 - upsilon)) ∨
                  (∃ edge edge' : target.incidence.Edge, edge ∈ target.incidence.edgesAtAtom atom ∧
                    edge' ∈ target.incidence.edgesAtAtom atom ∧ legalPair edge edge' ∧
                    ‖(state.1 edge).1 - (state.1 edge').1‖ ≤ epsilon ^ (1 - upsilon))}
              let selected := event.indicator Q
              let output := fun fixed =>
                definition73AssociatedEpsilonFactor d target.incidence epsilon *
                  ∫ state, selected state
                    ∂fixedSideKernel target twf (canonicalFamily twf) side d epsilon fixed
              let P := max (((d : ℝ) + 1) * Cv + 1)
                (max 1 (((d : ℝ) + 1) * max 0 Cv + 2))
              let gain := epsilon ^ upsilon * |Real.log epsilon| ^ (P + 1)
              ∀ fixed, Integrable selected
                  (fixedSideKernel target twf (canonicalFamily twf) side d epsilon fixed) ∧
                |output fixed| ≤ gain * B := by
  classical
  obtain ⟨port, presentations, atAtom, fixedForm, uniqueFixed, sides, bottom_shape, top_shape⟩ :=
    exists_single_fixed_family_and_carriers target twf noEmpty shape atom
  have sideRead : target.incidence.portSide port = side :=
    portSide_eq_of_sided target twf port fixedForm side sided
  refine ⟨port, presentations, atAtom, uniqueFixed, sideRead, sides, bottom_shape, top_shape, ?_⟩
  intro d hd epsilon he
  obtain ⟨chosen, allAtoms, _degree⟩ := shape
  have onlyAtom (other : target.incidence.Atom) : other = atom :=
    onlyAtom_of_univ_eq_singleton allAtoms atom other
  have one : target.incidence.atomCount = 1 := by
    have cardinal : Fintype.card target.incidence.Atom = 1 :=
      Fintype.card_eq_one_iff.mpr ⟨atom, onlyAtom⟩
    simpa only [Identity.card] using cardinal
  have atomRead : (canonicalSchedule twf).atomAt (Fin.cast one.symm (0 : Fin 1)) = atom :=
    onlyAtom _
  subst atomRead
  refine ⟨fixedSideKernel_ae_readback target twf (canonicalFamily twf) side sided d epsilon,
    ?_, ?_⟩
  · intro family tau beta G measurableG fixed
    have factorRead (state : Definition73AllEdgeRealAssociatedVariables d target.incidence) :
        Section14SupportedTerminalAmplitude.factor target family tau epsilon (beta / 8) state =
          Section14SupportedTerminalAmplitude.factor target presentations tau epsilon
            (beta / 8) state :=
      section14SupportedTerminalFactor_eq_of_presentations target twf.linePathWellFormed family
        presentations tau epsilon (beta / 8) state
    simp only [factorRead]
    cases side with
    | top =>
        rcases sides with ⟨_side, _portRead, fixed_shape⟩ | ⟨wrong, _portRead, _fixed_shape⟩
        · rw [fixedSideKernel_top_apply_eq_chart target twf (canonicalFamily twf) d he
            (canonicalSchedule twf) presentations _ fixed_shape fixed, Kernel.comap_apply]
          exact Section14ThreeClockGaussian.canonical_three_supported_clock_test
            target twf.linePathWellFormed (canonicalSchedule twf) presentations one bottom_shape
            top_shape .top fixed_shape d (by omega : 0 < d) epsilon he tau beta G measurableG fixed
        · have impossible := wrong.symm.trans sideRead
          cases impossible
    | bottom =>
        rcases sides with ⟨wrong, _portRead, _fixed_shape⟩ | ⟨_side, _portRead, fixed_shape⟩
        · have impossible := wrong.symm.trans sideRead
          cases impossible
        · rw [fixedSideKernel_bottom_apply_eq_chart target twf (canonicalFamily twf) d epsilon
            (canonicalSchedule twf) presentations _ fixed_shape fixed, Kernel.comap_apply]
          exact Section14ThreeClockGaussian.canonical_three_supported_clock_test
            target twf.linePathWellFormed (canonicalSchedule twf) presentations one bottom_shape
            top_shape .bottom fixed_shape d (by omega : 0 < d) epsilon he tau beta G measurableG
            fixed
  · intro tau hsmall upsilon hupsilon tstar center Cx Cv centers Q hQ B hB bound support
    dsimp only
    intro fixed
    cases side with
    | top =>
        rcases sides with ⟨_side, _portRead, fixed_shape⟩ | ⟨wrong, _portRead, _fixed_shape⟩
        · have facts := ActualFixedTopOCompositeWeakEventGain.integrable_and_abs_normalizedIntegral_le_O_composite_event_log
            (by omega : 0 < d) (canonicalSchedule twf) twf.linePathWellFormed presentations one
            top_shape fixed_shape (hO _) target.layers tau he hsmall upsilon hupsilon
            (ActualSingleFixedNativeChart.fixedTopChart _ presentations fixed_shape d fixed)
            tstar center Cx Cv centers Q hQ B hB bound support
          rw [fixedSideKernel_top_apply_eq_chart target twf (canonicalFamily twf) d he
            (canonicalSchedule twf) presentations _ fixed_shape fixed]
          simpa only [ActualOCompositeWeakEvent.legalPair, Kernel.comap_apply, mul_assoc, mul_comm,
            mul_left_comm] using facts
        · have impossible := wrong.symm.trans sideRead
          cases impossible
    | bottom =>
        rcases sides with ⟨wrong, _portRead, _fixed_shape⟩ | ⟨_side, _portRead, fixed_shape⟩
        · have impossible := wrong.symm.trans sideRead
          cases impossible
        · have facts := ActualOCompositeWeakEventGain.integrable_and_abs_normalizedIntegral_le_O_composite_event_log
            hd (canonicalSchedule twf) twf.linePathWellFormed presentations one bottom_shape
            fixed_shape (hO _) target.layers tau he hsmall upsilon hupsilon
            (ActualSingleFixedNativeChart.fixedBottomChart _ presentations fixed_shape d fixed)
            tstar center Cx Cv centers Q hQ B hB bound support
          have externalOrder (edge : target.incidence.Edge) (tail : Prop) :
              (edge ≠ (presentations ((canonicalSchedule twf).atomAt
                  (Fin.cast one.symm (0 : Fin 1)))).bottomEdgeAtSlot 0 ∧
                edge ≠ (presentations ((canonicalSchedule twf).atomAt
                  (Fin.cast one.symm (0 : Fin 1)))).topEdgeAtSlot 0 ∧ tail) ↔
              (edge ≠ (presentations ((canonicalSchedule twf).atomAt
                  (Fin.cast one.symm (0 : Fin 1)))).topEdgeAtSlot 0 ∧
                edge ≠ (presentations ((canonicalSchedule twf).atomAt
                  (Fin.cast one.symm (0 : Fin 1)))).bottomEdgeAtSlot 0 ∧ tail) := by
            tauto
          rw [fixedSideKernel_bottom_apply_eq_chart target twf (canonicalFamily twf) d epsilon
            (canonicalSchedule twf) presentations _ fixed_shape fixed]
          simpa only [ActualOCompositeWeakEvent.event, ActualOCompositeWeakEvent.legalPair,
            externalOrder, Kernel.comap_apply, mul_assoc, mul_comm, mul_left_comm] using facts

end
end Boltzmann.HardSphere
