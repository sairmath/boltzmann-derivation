module

public import Boltzmann.Estimates.Section14SingleAtomLeafFactoryFarInner
public import Boltzmann.Molecule.Section14ThreePortExclusions
public import Boltzmann.Estimates.ActualWholeEndEnergyBalance
public import Boltzmann.Molecule.ActualRegularLocalEnergy
public import Boltzmann.Estimates.Section92ActualThirtyThreeATubeVolumeUniform

/-!
# The near gain of a sided `{3}` leaf (helper of the proof of `TallyNearStatement`)

Locked arXiv:2408.07818v3, Definition 9.4(3a) ((9.46)), Proposition 9.1(2) and
(9.14)--(9.15) (printed pp. 75--78), Section 14.3 Point 5 (printed pp. 176--177).

`section14_leaf_near_gain`: on the one-sided kernel of a single-atom whole-`{3}` leaf, at EVERY
boundary, the localized leaf factor `section14LeafFactor` restricted to a set `A` of near
positions costs at most `ε^υ |log ε|^((d+1) max 0 Cv + 4)`, provided `A` lies in one of the two
position alternatives of the single-atom near-event factories of node B5r
(`section14_single_atom_C_three_leaf_clock_and_event_gain` and its O version), for the fixed
port and branch presentation they choose:

* an edge of the atom other than the fixed one (at an O atom: off the fixed end's line) within
  `ε^{1-υ}` of a center; or
* two distinct edges of the atom (at an O atom: not a serial pair) within `ε^{1-υ}`.

`section14_leaf_near_gain_internal` / `section14_leaf_near_gain_external` state it for two
distinct (nonserial) ports of the atom, resp. a nonfixed port off the line of every fixed end.

The localized factor is bounded by one (the signed end energy of a one-sided leaf is
nonnegative on regular contact), the radius of the localization is absorbed in the free
position exponent `Cx` of the factory, and the factory's log exponent is at most
`(d+1) max 0 Cv + 3` for `d ≥ 2`.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.Section14ChoiceTwoClassBolRate.NearProof

open Classical MeasureTheory ProbabilityTheory Boltzmann.Molecule Boltzmann.HardSphere
open MixedFixedRootComposition ActualNativeFreeSpine Section14FixedTopCutStepLaw
open Section14SingleAtomLeafFactory
open scoped ENNReal

noncomputable section

attribute [local instance 900] Fintype.ofFinite

/-! ## The localized factor is at most one -/

/-- On regular contact, a one-sided boundary has nonnegative signed end energy. -/
theorem signedEndEnergy_nonneg {M : RawIncidence} {d : ℕ}
    (hpath : M.LinePathWellFormed) (family : M.Definition73AtomBranchPresentationFamily)
    (side : Side) (sided : ∀ edge ∈ M.fixedEndEdges, M.IsEndOnSide side edge) {epsilon : ℝ}
    (state : Definition73AllEdgeRealAssociatedVariables d M)
    (contact : ∀ atom, state ∈ (family atom).definition73RegularContactStateSet epsilon) :
    0 ≤ (∑ edge ∈ M.bottomEndEdges, ‖(state.1 edge).2‖ ^ 2) -
      ∑ edge ∈ M.fixedEndEdges, ‖(state.1 edge).2‖ ^ 2 := by
  have subset : M.fixedEndEdges ⊆ M.endEdgesOnSide side := fun edge member => sided edge member
  have le := Finset.sum_le_sum_of_subset_of_nonneg subset
    (fun edge _ _ => sq_nonneg ‖(state.1 edge).2‖)
  have sideSum : (∑ edge ∈ M.endEdgesOnSide side, ‖(state.1 edge).2‖ ^ 2) =
      ∑ edge ∈ M.bottomEndEdges, ‖(state.1 edge).2‖ ^ 2 := by
    cases side with
    | bottom => rfl
    | top =>
        exact ActualWholeEndEnergyBalance.sum_topEnd_energy_eq_sum_bottomEnd_energy M hpath family
          (fun edge => (state.1 edge).2)
          (fun atom => ActualRegularLocalEnergy.local_energy_eq_of_regularContact (family atom)
            epsilon state (contact atom))
  linarith

/-- The supported terminal factor of a one-sided leaf lies in `[0, 1]`. -/
theorem supportedFactor_mem_unit (L : MoleculeData) (hpath : L.incidence.LinePathWellFormed)
    (family : L.incidence.Definition73AtomBranchPresentationFamily) (side : Side)
    (sided : ∀ edge ∈ L.incidence.fixedEndEdges, L.incidence.IsEndOnSide side edge)
    (tau : PositiveLayerWidth) (epsilon : ℝ) {beta : ℝ} (hbeta : 0 ≤ beta) {d : ℕ}
    (state : Definition73AllEdgeRealAssociatedVariables d L.incidence) :
    0 ≤ Section14SupportedTerminalAmplitude.factor L family tau epsilon (beta / 8) state ∧
      Section14SupportedTerminalAmplitude.factor L family tau epsilon (beta / 8) state ≤ 1 := by
  unfold Section14SupportedTerminalAmplitude.factor
  split_ifs with support
  · have energy := signedEndEnergy_nonneg hpath family side sided state support.2
    have amplitude : Section14NormalizedTerminalAmplitude.amplitude L family (beta / 8) state =
        Real.exp (-(beta / 8) * ((∑ edge ∈ L.incidence.bottomEndEdges, ‖(state.1 edge).2‖ ^ 2) -
          ∑ edge ∈ L.incidence.fixedEndEdges, ‖(state.1 edge).2‖ ^ 2)) /
          (∏ atom : L.incidence.Atom, ((1 : ℝ) + ‖(state.1 ((family atom).bottomEdgeAtSlot 0)).2 -
            (state.1 ((family atom).bottomEdgeAtSlot 1)).2‖)) := rfl
    have product : (1 : ℝ) ≤ ∏ atom : L.incidence.Atom,
        ((1 : ℝ) + ‖(state.1 ((family atom).bottomEdgeAtSlot 0)).2 -
          (state.1 ((family atom).bottomEdgeAtSlot 1)).2‖) := by
      have bound := Finset.prod_le_prod₀ (s := (Finset.univ : Finset L.incidence.Atom))
        (f := fun _ => (1 : ℝ))
        (g := fun atom => (1 : ℝ) + ‖(state.1 ((family atom).bottomEdgeAtSlot 0)).2 -
          (state.1 ((family atom).bottomEdgeAtSlot 1)).2‖)
        (fun _ _ => zero_le_one) (fun _ _ => le_add_of_nonneg_right (norm_nonneg _))
      simpa only [Finset.prod_const_one] using bound
    have positive : (0 : ℝ) < ∏ atom : L.incidence.Atom,
        ((1 : ℝ) + ‖(state.1 ((family atom).bottomEdgeAtSlot 0)).2 -
          (state.1 ((family atom).bottomEdgeAtSlot 1)).2‖) := lt_of_lt_of_le zero_lt_one product
    have exponential : Real.exp (-(beta / 8) *
        ((∑ edge ∈ L.incidence.bottomEndEdges, ‖(state.1 edge).2‖ ^ 2) -
          ∑ edge ∈ L.incidence.fixedEndEdges, ‖(state.1 edge).2‖ ^ 2)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith)
    rw [amplitude]
    exact ⟨div_nonneg (Real.exp_pos _).le positive.le,
      div_le_one_of_le₀ (exponential.trans product) positive.le⟩
  · exact ⟨le_refl 0, zero_le_one⟩

/-! ## From the factory's event bound to the restricted lower integral -/

/-- A nonnegative test restricted to a subset `A` of an event `E` whose normalized integral is
controlled. -/
theorem lintegral_restrict_le_of_event {X : Type*} [MeasurableSpace X] (mu : Measure X)
    (Q : X → ℝ) (nonneg : ∀ x, 0 ≤ Q x) (A E : Set X) (sub : A ⊆ E) {c F : ℝ} (hc : 0 ≤ c)
    (integrable : Integrable (E.indicator Q) mu)
    (bound : |c * ∫ x, E.indicator Q x ∂mu| ≤ F) :
    ENNReal.ofReal c * ∫⁻ x, ENNReal.ofReal (A.indicator Q x) ∂mu ≤ ENNReal.ofReal F := by
  have indicatorNonneg (S : Set X) (x : X) : 0 ≤ S.indicator Q x :=
    Set.indicator_nonneg (fun y _ => nonneg y) x
  have mono : ∫⁻ x, ENNReal.ofReal (A.indicator Q x) ∂mu ≤
      ∫⁻ x, ENNReal.ofReal (E.indicator Q x) ∂mu := by
    apply lintegral_mono
    intro x
    apply ENNReal.ofReal_le_ofReal
    by_cases member : x ∈ A
    · rw [Set.indicator_of_mem member, Set.indicator_of_mem (sub member)]
    · rw [Set.indicator_of_notMem member]
      exact indicatorNonneg E x
  have equal : ∫⁻ x, ENNReal.ofReal (E.indicator Q x) ∂mu =
      ENNReal.ofReal (∫ x, E.indicator Q x ∂mu) :=
    (ofReal_integral_eq_lintegral_ofReal integrable
      (Filter.Eventually.of_forall (fun x => indicatorNonneg E x))).symm
  calc ENNReal.ofReal c * ∫⁻ x, ENNReal.ofReal (A.indicator Q x) ∂mu
      ≤ ENNReal.ofReal c * ENNReal.ofReal (∫ x, E.indicator Q x ∂mu) := by
        rw [← equal]
        gcongr
    _ = ENNReal.ofReal (c * ∫ x, E.indicator Q x ∂mu) := (ENNReal.ofReal_mul hc).symm
    _ ≤ ENNReal.ofReal |c * ∫ x, E.indicator Q x ∂mu| := ENNReal.ofReal_le_ofReal (le_abs_self _)
    _ ≤ ENNReal.ofReal F := ENNReal.ofReal_le_ofReal bound

/-! ## The log exponents of the factories -/

/-- The C factory's log exponent is at most `(d+1) max 0 Cv + 4`. -/
theorem exponent_C_le {d : ℕ} (hd : 2 ≤ d) (Cv c : ℝ) (hc : c ≤ 3) :
    max (((d : ℝ) + 1) * Cv + 1)
        (max (max 1 (max ((d : ℝ) * Cv + 1) (2 * Cv + 1)) + 1)
          (((d : ℝ) + 1) * max 0 Cv + c)) + 1 ≤
      ((d : ℝ) + 1) * max 0 Cv + 4 := by
  have dimension : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have zero : 0 ≤ max 0 Cv := le_max_left _ _
  have below : Cv ≤ max 0 Cv := le_max_right _ _
  have first : ((d : ℝ) + 1) * Cv ≤ ((d : ℝ) + 1) * max 0 Cv :=
    mul_le_mul_of_nonneg_left below (by linarith)
  have second : (d : ℝ) * Cv ≤ ((d : ℝ) + 1) * max 0 Cv := by nlinarith
  have third : 2 * Cv ≤ ((d : ℝ) + 1) * max 0 Cv := by nlinarith
  have fourth : 0 ≤ ((d : ℝ) + 1) * max 0 Cv := by positivity
  have whole : max (((d : ℝ) + 1) * Cv + 1)
        (max (max 1 (max ((d : ℝ) * Cv + 1) (2 * Cv + 1)) + 1)
          (((d : ℝ) + 1) * max 0 Cv + c)) ≤ ((d : ℝ) + 1) * max 0 Cv + 3 := by
    refine max_le (by linarith) (max_le ?_ (by linarith))
    have inner : max 1 (max ((d : ℝ) * Cv + 1) (2 * Cv + 1)) ≤ ((d : ℝ) + 1) * max 0 Cv + 2 :=
      max_le (by linarith) (max_le (by linarith) (by linarith))
    linarith
  linarith

/-- The O factory's log exponent is at most `(d+1) max 0 Cv + 4`. -/
theorem exponent_O_le (d : ℕ) (Cv : ℝ) :
    max (((d : ℝ) + 1) * Cv + 1) (max 1 (((d : ℝ) + 1) * max 0 Cv + 2)) + 1 ≤
      ((d : ℝ) + 1) * max 0 Cv + 4 := by
  have zero : 0 ≤ max 0 Cv := le_max_left _ _
  have below : Cv ≤ max 0 Cv := le_max_right _ _
  have dimension : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
  have first : ((d : ℝ) + 1) * Cv ≤ ((d : ℝ) + 1) * max 0 Cv :=
    mul_le_mul_of_nonneg_left below (by linarith)
  have fourth : 0 ≤ ((d : ℝ) + 1) * max 0 Cv := by positivity
  have whole : max (((d : ℝ) + 1) * Cv + 1) (max 1 (((d : ℝ) + 1) * max 0 Cv + 2)) ≤
      ((d : ℝ) + 1) * max 0 Cv + 3 :=
    max_le (by linarith) (max_le (by linarith) (by linarith))
  linarith

/-- A larger log exponent dominates for `|log ε| ≥ 1`. -/
theorem gain_le_of_exponent {d : ℕ} {epsilon : ℝ} (he : 0 < epsilon)
    (logOne : 1 ≤ |Real.log epsilon|) {P F : ℝ} (exponent : P ≤ F) :
    epsilon ^ initialLinkUpsilon d * |Real.log epsilon| ^ P * 1 ≤
      epsilon ^ initialLinkUpsilon d * |Real.log epsilon| ^ F := by
  rw [mul_one]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le logOne exponent)
    (Real.rpow_nonneg he.le _)

/-! ## The near gain of a one-sided `{3}` leaf -/

/-- **The near gain of a one-sided single-atom `{3}` leaf.** A set `A` of states lying in a
position alternative of the near-event factory (for its own fixed port and presentation) costs
at most `ε^υ |log ε|^((d+1) max 0 Cv + 4)` against the localized leaf factor, at EVERY
boundary. -/
theorem section14_leaf_near_gain
    (target : MoleculeData) (twf : target.WellFormed)
    (noEmpty : ∀ edge : target.incidence.Edge, target.incidence.edgeForm edge ≠ .emptyEnd)
    (shape : target.incidence.PieceIsThree Finset.univ Finset.univ)
    (atom : target.incidence.Atom) (side : Side) (sided : FixedEndsOnSide target side)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (he : 0 < epsilon)
    (A : Set (Definition73AllEdgeRealAssociatedVariables d target.incidence))
    (coverC : target.incidence.atomKind atom = .C → ∀ port : target.incidence.Port,
      target.incidence.portAtom port = atom →
      (∀ other : target.incidence.Port,
        target.incidence.edgeForm (target.incidence.portEdge other) = .nonemptyEnd .fixed ↔
          other = port) →
      ∃ center : Position d, ∀ y ∈ A,
        (∃ edge : target.incidence.Edge, edge ∈ target.incidence.edgesAtAtom atom ∧
          edge ≠ target.incidence.portEdge port ∧
          ‖(y.1 edge).1 - center‖ ≤ epsilon ^ (1 - initialLinkUpsilon d)) ∨
        (∃ edge edge' : target.incidence.Edge, edge ∈ target.incidence.edgesAtAtom atom ∧
          edge' ∈ target.incidence.edgesAtAtom atom ∧ edge ≠ edge' ∧
          ‖(y.1 edge).1 - (y.1 edge').1‖ ≤ epsilon ^ (1 - initialLinkUpsilon d)))
    (coverO : target.incidence.atomKind atom = .O → ∀ (port : target.incidence.Port)
      (presentations : target.incidence.Definition73AtomBranchPresentationFamily),
      target.incidence.portAtom port = atom →
      (∀ other : target.incidence.Port,
        target.incidence.edgeForm (target.incidence.portEdge other) = .nonemptyEnd .fixed ↔
          other = port) →
      ((presentations atom).topPortAtSlot 0 = port ∨ (presentations atom).bottomPortAtSlot 0 = port) →
      ∃ center : Position d, ∀ y ∈ A,
        (∃ edge : target.incidence.Edge, edge ∈ target.incidence.edgesAtAtom atom ∧
          edge ≠ (presentations atom).topEdgeAtSlot 0 ∧
          edge ≠ (presentations atom).bottomEdgeAtSlot 0 ∧
          ‖(y.1 edge).1 - center‖ ≤ epsilon ^ (1 - initialLinkUpsilon d)) ∨
        (∃ edge edge' : target.incidence.Edge, edge ∈ target.incidence.edgesAtAtom atom ∧
          edge' ∈ target.incidence.edgesAtAtom atom ∧
          (edge ≠ edge' ∧
            ({edge, edge'} : Finset target.incidence.Edge) ≠
              {(presentations atom).bottomEdgeAtSlot 0, (presentations atom).topEdgeAtSlot 0} ∧
            ({edge, edge'} : Finset target.incidence.Edge) ≠
              {(presentations atom).bottomEdgeAtSlot 1, (presentations atom).topEdgeAtSlot 1}) ∧
          ‖(y.1 edge).1 - (y.1 edge').1‖ ≤ epsilon ^ (1 - initialLinkUpsilon d)))
    (small : epsilon < Real.exp (-1)) (tau : PositiveLayerWidth)
    (threshold : epsilon ≤ Real.exp (-(max (ActualCompositeWeakEventGain.thresholdCoefficient d tau)
      (ActualOCompositeWeakEventGain.thresholdCoefficient d tau))))
    {beta : ℝ} (hbeta : 0 ≤ beta) (Cv speed : ℝ) (speedCap : speed ≤ |Real.log epsilon| ^ Cv)
    (family : target.incidence.Definition73AtomBranchPresentationFamily)
    (centers : target.incidence.Edge → Position d) (radius : ℝ)
    (boundary : Definition73FixedPhaseConfiguration d target.incidence) :
    ENNReal.ofReal (definition73AssociatedEpsilonFactor d target.incidence epsilon) *
      (∫⁻ y, section14LeafFactor target family tau epsilon beta centers radius speed y *
          A.indicator 1 y
        ∂fixedSideKernel target twf (canonicalFamily twf) side d epsilon boundary) ≤
      ENNReal.ofReal (epsilon ^ initialLinkUpsilon d *
        |Real.log epsilon| ^ (((d : ℝ) + 1) * max 0 Cv + 4)) := by
  classical
  -- the exponents and the log scale
  have upsilonRange : 0 < initialLinkUpsilon d ∧ initialLinkUpsilon d < 1 / 2 := by
    have range := Section92ActualThirtyThreeATubeVolume.upsilon_mem_paper_range (d := d) (by omega)
    exact ⟨range.1, range.2.trans (by norm_num)⟩
  have logBig : 1 < |Real.log epsilon| := by
    have below : Real.log epsilon < -1 := by
      have := Real.log_lt_log he small
      rwa [Real.log_exp] at this
    exact lt_of_lt_of_le (by linarith) (neg_le_abs (Real.log epsilon))
  have logOne : 1 ≤ |Real.log epsilon| := logBig.le
  have logPositive : 0 < |Real.log epsilon| := lt_trans zero_lt_one logBig
  -- the radius is a power of the log scale
  let Cx := Real.logb |Real.log epsilon| (max radius 1)
  have radiusPower : |Real.log epsilon| ^ Cx = max radius 1 :=
    Real.rpow_logb logPositive (ne_of_gt logBig) (lt_of_lt_of_le zero_lt_one (le_max_right _ _))
  -- the localized real test
  let loc := section14LeafLocalization target centers radius speed
  let Q : Definition73AllEdgeRealAssociatedVariables d target.incidence → ℝ := fun y =>
    Section14SupportedTerminalAmplitude.factor target family tau epsilon (beta / 8) y *
      loc.indicator (fun _ => (1 : ℝ)) y
  have sidedEnds := endOnSide_of_sided target side sided
  have unit (y : Definition73AllEdgeRealAssociatedVariables d target.incidence) :=
    supportedFactor_mem_unit target twf.linePathWellFormed family side sidedEnds tau epsilon hbeta y
  have measurableQ : Measurable Q :=
    (measurable_supportedTerminalFactor target family tau epsilon (beta / 8)).mul
      (measurable_const.indicator (measurableSet_section14LeafLocalization target centers radius speed))
  have indicatorUnit (y : Definition73AllEdgeRealAssociatedVariables d target.incidence) :
      0 ≤ loc.indicator (fun _ => (1 : ℝ)) y ∧ loc.indicator (fun _ => (1 : ℝ)) y ≤ 1 := by
    by_cases member : y ∈ loc
    · rw [Set.indicator_of_mem member]
      exact ⟨zero_le_one, le_refl 1⟩
    · rw [Set.indicator_of_notMem member]
      exact ⟨le_refl 0, zero_le_one⟩
  have nonnegQ (y : Definition73AllEdgeRealAssociatedVariables d target.incidence) : 0 ≤ Q y :=
    mul_nonneg (unit y).1 (indicatorUnit y).1
  have boundQ (y : Definition73AllEdgeRealAssociatedVariables d target.incidence) : |Q y| ≤ 1 := by
    rw [abs_of_nonneg (nonnegQ y)]
    calc Q y ≤ 1 * 1 := mul_le_mul (unit y).2 (indicatorUnit y).2 (indicatorUnit y).1 zero_le_one
      _ = 1 := mul_one 1
  have supportQ (y : Definition73AllEdgeRealAssociatedVariables d target.incidence) (nonzero : Q y ≠ 0) :
      y.2 ∈ definition73RealAssociatedTimeDomain target.layers tau ∧
        ∀ edge : target.incidence.Edge,
          ‖(y.1 edge).1 - centers edge‖ ≤ |Real.log epsilon| ^ Cx ∧
          ‖(y.1 edge).2‖ ≤ |Real.log epsilon| ^ Cv := by
    have located : y ∈ loc := by
      by_contra outside
      apply nonzero
      change Section14SupportedTerminalAmplitude.factor target family tau epsilon (beta / 8) y *
        loc.indicator (fun _ => (1 : ℝ)) y = 0
      rw [Set.indicator_of_notMem outside, mul_zero]
    have condition : y.2 ∈ definition73RealAssociatedTimeDomain target.layers tau ∧
        ∀ atom : target.incidence.Atom,
          y ∈ (family atom).definition73RegularContactStateSet epsilon := by
      by_contra fails
      apply nonzero
      change Section14SupportedTerminalAmplitude.factor target family tau epsilon (beta / 8) y *
        loc.indicator (fun _ => (1 : ℝ)) y = 0
      unfold Section14SupportedTerminalAmplitude.factor
      rw [ite_eq_right fails, zero_mul]
    refine ⟨condition.1, fun edge => ⟨?_, ?_⟩⟩
    · rw [radiusPower]
      exact (located edge).1.trans (le_max_left _ _)
    · exact (located edge).2.trans speedCap
  -- the integrand is the restricted real test
  have integrand (y : Definition73AllEdgeRealAssociatedVariables d target.incidence) :
      section14LeafFactor target family tau epsilon beta centers radius speed y * A.indicator 1 y =
        ENNReal.ofReal (A.indicator Q y) := by
    unfold section14LeafFactor
    by_cases inA : y ∈ A
    · rw [Set.indicator_of_mem inA, Set.indicator_of_mem inA, Pi.one_apply, mul_one]
      by_cases inLoc : y ∈ section14LeafLocalization target centers radius speed
      · have read : Q y = Section14SupportedTerminalAmplitude.factor target family tau epsilon
            (beta / 8) y := by
          change Section14SupportedTerminalAmplitude.factor target family tau epsilon (beta / 8) y *
            loc.indicator (fun _ => (1 : ℝ)) y = _
          rw [Set.indicator_of_mem inLoc, mul_one]
        rw [Set.indicator_of_mem inLoc, Pi.one_apply, mul_one, read]
      · have read : Q y = 0 := by
          change Section14SupportedTerminalAmplitude.factor target family tau epsilon (beta / 8) y *
            loc.indicator (fun _ => (1 : ℝ)) y = _
          rw [Set.indicator_of_notMem inLoc, mul_zero]
        rw [Set.indicator_of_notMem inLoc, mul_zero, read, ENNReal.ofReal_zero]
    · rw [Set.indicator_of_notMem inA, Set.indicator_of_notMem inA, mul_zero, ENNReal.ofReal_zero]
  rw [lintegral_congr integrand]
  have factorNonneg : 0 ≤ definition73AssociatedEpsilonFactor d target.incidence epsilon :=
    zpow_nonneg he.le _
  -- the single atom and its kind
  obtain ⟨chosen, allAtoms, degree⟩ := shape
  have onlyAtom (other : target.incidence.Atom) : other = atom :=
    onlyAtom_of_univ_eq_singleton allAtoms atom other
  cases kind : target.incidence.atomKind atom with
  | C =>
      have hC : target.incidence.IsCMolecule := fun other => by rw [onlyAtom other]; exact kind
      obtain ⟨port, presentations, portAt, uniqueFixed, _sideRead, _sides, _bottom, _top, rest⟩ :=
        section14_single_atom_C_three_leaf_clock_and_event_gain target twf noEmpty
          ⟨chosen, allAtoms, degree⟩ hC atom side sided
      obtain ⟨center, cover⟩ := coverC kind port portAt uniqueFixed
      obtain ⟨_, _, gain⟩ := rest d hd epsilon he
      have smallC : epsilon ≤ Real.exp (-ActualCompositeWeakEventGain.thresholdCoefficient d tau) :=
        threshold.trans (Real.exp_le_exp.mpr (neg_le_neg (le_max_left _ _)))
      obtain ⟨integrable, bound⟩ := gain tau smallC (initialLinkUpsilon d) upsilonRange 0 center Cx Cv
        centers Q measurableQ 1 zero_le_one boundQ supportQ boundary
      refine (lintegral_restrict_le_of_event _ Q nonnegQ A _
        (fun y member => Or.inr (Or.inr (cover y member))) factorNonneg integrable bound).trans ?_
      apply ENNReal.ofReal_le_ofReal
      apply gain_le_of_exponent he logOne
      apply exponent_C_le hd Cv
      split_ifs <;> norm_num
  | O =>
      have hO : ∀ other : target.incidence.Atom, target.incidence.atomKind other = .O :=
        fun other => by rw [onlyAtom other]; exact kind
      obtain ⟨port, presentations, portAt, uniqueFixed, _sideRead, sides, _bottom, _top, rest⟩ :=
        section14_single_atom_O_three_leaf_clock_and_event_gain target twf noEmpty
          ⟨chosen, allAtoms, degree⟩ hO atom side sided
      have anchored : (presentations atom).topPortAtSlot 0 = port ∨
          (presentations atom).bottomPortAtSlot 0 = port :=
        sides.elim (fun top => Or.inl top.2.1) (fun bottom => Or.inr bottom.2.1)
      obtain ⟨center, cover⟩ := coverO kind port presentations portAt uniqueFixed anchored
      obtain ⟨_, _, gain⟩ := rest d hd epsilon he
      have smallO : epsilon ≤ Real.exp (-ActualOCompositeWeakEventGain.thresholdCoefficient d tau) :=
        threshold.trans (Real.exp_le_exp.mpr (neg_le_neg (le_max_right _ _)))
      obtain ⟨integrable, bound⟩ := gain tau smallO (initialLinkUpsilon d) upsilonRange 0 center Cx Cv
        centers Q measurableQ 1 zero_le_one boundQ supportQ boundary
      refine (lintegral_restrict_le_of_event _ Q nonnegQ A _
        (fun y member => Or.inr (Or.inr (cover y member))) factorNonneg integrable bound).trans ?_
      apply ENNReal.ofReal_le_ofReal
      apply gain_le_of_exponent he logOne
      exact exponent_O_le d Cv

/-- Membership of the edge of a port at the atom. -/
theorem portEdge_mem_edgesAtAtom (M : RawIncidence) {atom : M.Atom} {p : M.Port}
    (atAtom : M.portAtom p = atom) : M.portEdge p ∈ M.edgesAtAtom atom :=
  (M.mem_edgesAtAtom _ _).mpr ⟨p, atAtom, rfl⟩

/-- **Internal near gain.** Two distinct ports of the atom (not serial at an O atom) within
`ε^{1-υ}`. -/
theorem section14_leaf_near_gain_internal
    (target : MoleculeData) (twf : target.WellFormed)
    (noEmpty : ∀ edge : target.incidence.Edge, target.incidence.edgeForm edge ≠ .emptyEnd)
    (shape : target.incidence.PieceIsThree Finset.univ Finset.univ)
    (atom : target.incidence.Atom) (side : Side) (sided : FixedEndsOnSide target side)
    (u v : target.incidence.Port) (uAt : target.incidence.portAtom u = atom)
    (vAt : target.incidence.portAtom v = atom) (different : u ≠ v)
    (nonserial : target.incidence.atomKind atom = .O → ¬ target.incidence.SerialPortsAt u v)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (he : 0 < epsilon)
    (small : epsilon < Real.exp (-1)) (tau : PositiveLayerWidth)
    (threshold : epsilon ≤ Real.exp (-(max (ActualCompositeWeakEventGain.thresholdCoefficient d tau)
      (ActualOCompositeWeakEventGain.thresholdCoefficient d tau))))
    {beta : ℝ} (hbeta : 0 ≤ beta) (Cv speed : ℝ) (speedCap : speed ≤ |Real.log epsilon| ^ Cv)
    (family : target.incidence.Definition73AtomBranchPresentationFamily)
    (centers : target.incidence.Edge → Position d) (radius : ℝ)
    (boundary : Definition73FixedPhaseConfiguration d target.incidence) :
    ENNReal.ofReal (definition73AssociatedEpsilonFactor d target.incidence epsilon) *
      (∫⁻ y, section14LeafFactor target family tau epsilon beta centers radius speed y *
          {y : Definition73AllEdgeRealAssociatedVariables d target.incidence |
            ‖(y.1 (target.incidence.portEdge u)).1 - (y.1 (target.incidence.portEdge v)).1‖ ≤
              epsilon ^ (1 - initialLinkUpsilon d)}.indicator 1 y
        ∂fixedSideKernel target twf (canonicalFamily twf) side d epsilon boundary) ≤
      ENNReal.ofReal (epsilon ^ initialLinkUpsilon d *
        |Real.log epsilon| ^ (((d : ℝ) + 1) * max 0 Cv + 4)) := by
  have path := twf.linePathWellFormed
  have acyclic := twf.parentAcyclic
  apply section14_leaf_near_gain target twf noEmpty shape atom side sided hd he _ ?_ ?_ small tau
    threshold hbeta Cv speed speedCap family centers radius boundary
  · intro _ port _ _
    refine ⟨0, fun y member => Or.inr ⟨_, _, portEdge_mem_edgesAtAtom _ uAt,
      portEdge_mem_edgesAtAtom _ vAt, ?_, member⟩⟩
    intro same
    exact different (target.incidence.portEdge_injOn_portsAtAtom path acyclic atom
      ((target.incidence.mem_portsAtAtom _ _).mpr uAt)
      ((target.incidence.mem_portsAtAtom _ _).mpr vAt) same)
  · intro kind port presentations _ _ _
    refine ⟨0, fun y member => Or.inr ⟨_, _, portEdge_mem_edgesAtAtom _ uAt,
      portEdge_mem_edgesAtAtom _ vAt,
      RawIncidence.section14_three_internal_edge_exclusions target.incidence path acyclic atom
        (presentations atom) u v uAt vAt different (nonserial kind), member⟩⟩

/-- **External near gain.** A port of the atom carrying no fixed end (and, at an O atom, not
serial with any fixed end) within `ε^{1-υ}` of a center. -/
theorem section14_leaf_near_gain_external
    (target : MoleculeData) (twf : target.WellFormed)
    (noEmpty : ∀ edge : target.incidence.Edge, target.incidence.edgeForm edge ≠ .emptyEnd)
    (shape : target.incidence.PieceIsThree Finset.univ Finset.univ)
    (atom : target.incidence.Atom) (side : Side) (sided : FixedEndsOnSide target side)
    (u : target.incidence.Port) (uAt : target.incidence.portAtom u = atom)
    (notFixed : target.incidence.edgeForm (target.incidence.portEdge u) ≠ .nonemptyEnd .fixed)
    (nonserial : ∀ f : target.incidence.Port,
      target.incidence.edgeForm (target.incidence.portEdge f) = .nonemptyEnd .fixed →
      target.incidence.atomKind atom = .O → ¬ target.incidence.SerialPortsAt u f)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (he : 0 < epsilon) (center : Position d)
    (small : epsilon < Real.exp (-1)) (tau : PositiveLayerWidth)
    (threshold : epsilon ≤ Real.exp (-(max (ActualCompositeWeakEventGain.thresholdCoefficient d tau)
      (ActualOCompositeWeakEventGain.thresholdCoefficient d tau))))
    {beta : ℝ} (hbeta : 0 ≤ beta) (Cv speed : ℝ) (speedCap : speed ≤ |Real.log epsilon| ^ Cv)
    (family : target.incidence.Definition73AtomBranchPresentationFamily)
    (centers : target.incidence.Edge → Position d) (radius : ℝ)
    (boundary : Definition73FixedPhaseConfiguration d target.incidence) :
    ENNReal.ofReal (definition73AssociatedEpsilonFactor d target.incidence epsilon) *
      (∫⁻ y, section14LeafFactor target family tau epsilon beta centers radius speed y *
          {y : Definition73AllEdgeRealAssociatedVariables d target.incidence |
            ‖(y.1 (target.incidence.portEdge u)).1 - center‖ ≤
              epsilon ^ (1 - initialLinkUpsilon d)}.indicator 1 y
        ∂fixedSideKernel target twf (canonicalFamily twf) side d epsilon boundary) ≤
      ENNReal.ofReal (epsilon ^ initialLinkUpsilon d *
        |Real.log epsilon| ^ (((d : ℝ) + 1) * max 0 Cv + 4)) := by
  have path := twf.linePathWellFormed
  have acyclic := twf.parentAcyclic
  have different (port : target.incidence.Port)
      (uniqueFixed : ∀ other : target.incidence.Port,
        target.incidence.edgeForm (target.incidence.portEdge other) = .nonemptyEnd .fixed ↔
          other = port) : u ≠ port := by
    intro same
    exact notFixed ((uniqueFixed u).mpr same)
  apply section14_leaf_near_gain target twf noEmpty shape atom side sided hd he _ ?_ ?_ small tau
    threshold hbeta Cv speed speedCap family centers radius boundary
  · intro _ port portAt uniqueFixed
    refine ⟨center, fun y member => Or.inl ⟨_, portEdge_mem_edgesAtAtom _ uAt, ?_, member⟩⟩
    intro same
    exact different port uniqueFixed (target.incidence.portEdge_injOn_portsAtAtom path acyclic atom
      ((target.incidence.mem_portsAtAtom _ _).mpr uAt)
      ((target.incidence.mem_portsAtAtom _ _).mpr portAt) same)
  · intro kind port presentations _ uniqueFixed anchored
    have exclusions := RawIncidence.section14_three_external_edge_exclusions target.incidence path
      acyclic atom (presentations atom) port u uAt anchored (different port uniqueFixed)
      (nonserial port ((uniqueFixed port).mpr rfl) kind)
    exact ⟨center, fun y member => Or.inl ⟨_, portEdge_mem_edgesAtAtom _ uAt, exclusions.1,
      exclusions.2, member⟩⟩

end

end Boltzmann.Estimates.Section14ChoiceTwoClassBolRate.NearProof
