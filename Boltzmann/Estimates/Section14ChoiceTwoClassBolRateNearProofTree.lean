module

public import Boltzmann.Estimates.Section14ChoiceTwoClassBolRateNearProofLeaf
public import Boltzmann.Estimates.Section14ChoiceTwoClassBolRateLeafKinds
public import Boltzmann.Estimates.Section14ChoiceTwoClassBolRateWord

/-!
# The near step of a sided spine at the tree level (helper of the proof of `TallyNearStatement`)

Locked arXiv:2408.07818v3, Definition 9.4(3a) ((9.46)), Definition 8.16 and (8.7) (printed
pp. 72--74), Section 14.3 Point 5 (printed pp. 176--177).

`NearGain spine t p q` is the conclusion of `TallyNearStatement` for a gain terminal `t` of a
sided spine and the two original reference ports `p`, `q`. It holds for

* `nearGain_of_internal`: two distinct (nonserial at an O atom) ports `u`, `v` of the atom of
  `t`; the near event is `|x_u - x_v| ≤ ε^{1-υ}` on the current state of `t`;
* `nearGain_of_external`: a port `u` of the atom of `t` carrying no fixed end and off the line
  of every fixed end, and a port `w` of a strictly earlier terminal `e`; the near event is
  `|x_u - x_w| ≤ ε^{1-υ}` on the current states of `t` and `e`;

whenever the near event holds on the regular-contact states whose reference ends are within
`nearThreshold d ε` (`transport`). Both events read only `t` and earlier terminals; at the step of
`t` they read the integrated leaf state almost surely, so the leaf gains
`section14_leaf_near_gain_internal` / `_external` apply at the inherited boundary.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.Section14ChoiceTwoClassBolRate.NearProof

open Classical MeasureTheory
open Boltzmann.Molecule ActualProfileCutTree ActualCutTreeFinalComponentOrder ActualTerminalAtomPartition
open ActualTerminalBoundaryCausality Section14SelectedNativeIntegration Section14FixedTopCutStepLaw
open MixedFixedRootCompositionTopFixed MixedFixedRootComposition ActualNativeFreeSpine
open Section14SingleAtomLeafFactory
open Boltzmann.HardSphere
open scoped ENNReal

noncomputable section

/-! ## The conclusion of `TallyNearStatement` for one gain terminal -/

/-- The conclusion of `TallyNearStatement` for the gain terminal `t` and the reference ports
`p`, `q`. -/
def NearGain {data : MoleculeData} {wf : data.WellFormed} {tree : CutTree data wf}
    (spine : SidedSpine tree) (t : TerminalComponent tree) (p q : data.incidence.Port) : Prop :=
  ThreeLeaf spine t →
  ∀ {d : ℕ}, 2 ≤ d → ∀ (epsilon : ℝ), 0 < epsilon →
  ∃ near : Definition73FixedPhaseConfiguration d data.incidence → Inputs tree d → Prop,
    (∀ (fixed : Definition73FixedPhaseConfiguration d data.incidence) (x : Inputs tree d)
        (t' : TerminalComponent tree)
        (y : Definition73AllEdgeRealAssociatedVariables d (terminalData tree t').incidence),
      terminalEquivFin tree t < terminalEquivFin tree t' →
      (near fixed (update tree d x t' y) ↔ near fixed x)) ∧
    (∀ (fixed : Definition73FixedPhaseConfiguration d data.incidence) (x : Inputs tree d),
      MeasurableSet {y : Definition73AllEdgeRealAssociatedVariables d (terminalData tree t).incidence |
        near fixed (update tree d x t y)}) ∧
    (∀ (fixed : Definition73FixedPhaseConfiguration d data.incidence) (x : Inputs tree d)
        (family : data.incidence.Definition73AtomBranchPresentationFamily),
      (∀ atom, originalState tree d fixed x ∈ (family atom).definition73RegularContactStateSet epsilon) →
      dist ((originalState tree d fixed x).1 (data.incidence.portEdge p)).1
          ((originalState tree d fixed x).1 (data.incidence.portEdge q)).1 ≤
        RawIncidence.nearThreshold d epsilon →
      near fixed x) ∧
    ∀ (tau : PositiveLayerWidth), epsilon < Real.exp (-1) →
      epsilon ≤ Real.exp (-(max (ActualCompositeWeakEventGain.thresholdCoefficient d tau)
        (ActualOCompositeWeakEventGain.thresholdCoefficient d tau))) →
    ∀ {beta : ℝ}, 0 ≤ beta → ∀ (Cv speed : ℝ), speed ≤ |Real.log epsilon| ^ Cv →
    ∀ (family : (terminalData tree t).incidence.Definition73AtomBranchPresentationFamily)
      (centers : (terminalData tree t).incidence.Edge → Position d)
      (radius : ℝ) (fixed : Definition73FixedPhaseConfiguration d data.incidence)
      (x : Inputs tree d),
      ENNReal.ofReal (definition73AssociatedEpsilonFactor d (terminalData tree t).incidence epsilon) *
        (∫⁻ y, localFactor tree d fixed t
            (section14LeafFactor _ family tau epsilon beta centers radius speed)
            (update tree d x t y) *
          ({x' | near fixed x'} : Set (Inputs tree d)).indicator 1 (update tree d x t y)
          ∂sidedSpineTerminalKernel spine d epsilon t (terminalFixedParameters tree d fixed x t)) ≤
        ENNReal.ofReal (epsilon ^ initialLinkUpsilon d *
          |Real.log epsilon| ^ (((d : ℝ) + 1) * max 0 Cv + 4))

/-- The reference ports of `NearGain` enter only through their distance. -/
theorem nearGain_swap {data : MoleculeData} {wf : data.WellFormed} {tree : CutTree data wf}
    {spine : SidedSpine tree} {t : TerminalComponent tree} {p q : data.incidence.Port}
    (gain : NearGain spine t p q) : NearGain spine t q p := by
  intro three d hd epsilon he
  obtain ⟨near, later, measurable, contact, bound⟩ := gain three hd epsilon he
  exact ⟨near, later, measurable,
    fun fixed x family regular close => contact fixed x family regular (by rwa [dist_comm]), bound⟩

/-! ## The current state of the integrated terminal -/

section Current

variable {data : MoleculeData} {wf : data.WellFormed} (tree : CutTree data wf) (d : ℕ)
  (fixed : Definition73FixedPhaseConfiguration d data.incidence)

/-- Replacing the input of a terminal does not move its inherited boundary. -/
theorem terminalFixedParameters_update_self (x : Inputs tree d) (t : TerminalComponent tree)
    (y : Definition73AllEdgeRealAssociatedVariables d (terminalData tree t).incidence) :
    terminalFixedParameters tree d fixed (update tree d x t y) t =
      terminalFixedParameters tree d fixed x t :=
  terminalFixedParameters_eq_of_prefix tree d fixed _ _ t fun earlier before =>
    Function.update_of_ne (fun same => by subst same; exact lt_irrefl _ before) _ _

/-- The current state of the integrated terminal glues its inherited boundary to the star part
of the integrated state. -/
theorem currentState_update_self_eq (x : Inputs tree d) (t : TerminalComponent tree)
    (y : Definition73AllEdgeRealAssociatedVariables d (terminalData tree t).incidence) :
    currentState tree d fixed (update tree d x t y) t =
      (definition73GlueFixedPhase d (terminalData tree t).incidence
        (terminalFixedParameters tree d fixed x t)
        (definition73RestrictStarPhase d (terminalData tree t).incidence y.1), y.2) := by
  unfold currentState
  rw [terminalFixedParameters_update_self]
  simp only [update, Function.update_self]

theorem measurable_currentState_update_self (x : Inputs tree d) (t : TerminalComponent tree) :
    Measurable (fun y : Definition73AllEdgeRealAssociatedVariables d (terminalData tree t).incidence =>
      currentState tree d fixed (update tree d x t y) t) := by
  have equal : (fun y : Definition73AllEdgeRealAssociatedVariables d (terminalData tree t).incidence =>
      currentState tree d fixed (update tree d x t y) t) = fun y =>
      (definition73GlueFixedPhase d (terminalData tree t).incidence
        (terminalFixedParameters tree d fixed x t)
        (definition73RestrictStarPhase d (terminalData tree t).incidence y.1), y.2) :=
    funext (currentState_update_self_eq tree d fixed x t)
  rw [equal]
  exact ((measurable_definition73GlueFixedPhase d _ _).comp
    ((measurable_definition73RestrictStarPhase d _).comp measurable_fst)).prodMk measurable_snd

/-- The position of a port read on a measurable family of states is measurable. -/
theorem measurable_position {α : Type*} [MeasurableSpace α] {M : RawIncidence}
    {F : α → Definition73AllEdgeRealAssociatedVariables d M} (hF : Measurable F) (edge : M.Edge) :
    Measurable (fun a => ((F a).1 edge).1) :=
  measurable_fst.comp ((measurable_pi_apply edge).comp (measurable_fst.comp hF))

end Current

/-! ## The near events -/

section Events

variable {data : MoleculeData} {wf : data.WellFormed} (tree : CutTree data wf) (d : ℕ)

/-- Internal near event: two ports of the terminal `t` within `threshold`. -/
def nearInternal (t : TerminalComponent tree) (u v : (terminalData tree t).incidence.Port)
    (threshold : ℝ) (fixed : Definition73FixedPhaseConfiguration d data.incidence)
    (x : Inputs tree d) : Prop :=
  ‖((currentState tree d fixed x t).1 ((terminalData tree t).incidence.portEdge u)).1 -
    ((currentState tree d fixed x t).1 ((terminalData tree t).incidence.portEdge v)).1‖ ≤ threshold

/-- External near event: a port of the terminal `t` within `threshold` of a port of the
terminal `e`. -/
def nearExternal (t e : TerminalComponent tree) (u : (terminalData tree t).incidence.Port)
    (w : (terminalData tree e).incidence.Port) (threshold : ℝ)
    (fixed : Definition73FixedPhaseConfiguration d data.incidence) (x : Inputs tree d) : Prop :=
  ‖((currentState tree d fixed x t).1 ((terminalData tree t).incidence.portEdge u)).1 -
    ((currentState tree d fixed x e).1 ((terminalData tree e).incidence.portEdge w)).1‖ ≤ threshold

end Events

/-! ## The step of the gain terminal -/

/-- At the step of a one-sided terminal, a near event that reads the integrated state as the
set `A` (on the boundary fiber) reduces the step integral to the leaf integral over `A`. -/
theorem step_le_of_leaf {data : MoleculeData} {wf : data.WellFormed} {tree : CutTree data wf}
    (spine : SidedSpine tree) (t : TerminalComponent tree) (side : Side)
    (sided : FixedEndsOnSide (terminalData tree t) side)
    (kernel : ∀ (d : ℕ) (epsilon : ℝ), sidedSpineTerminalKernel spine d epsilon t =
      fixedSideKernel (terminalData tree t) (terminalWellFormed tree t)
        (canonicalFamily (terminalWellFormed tree t)) side d epsilon)
    {d : ℕ} (epsilon : ℝ)
    (near : Definition73FixedPhaseConfiguration d data.incidence → Inputs tree d → Prop)
    (fixed : Definition73FixedPhaseConfiguration d data.incidence) (x : Inputs tree d)
    (A : Set (Definition73AllEdgeRealAssociatedVariables d (terminalData tree t).incidence))
    (read : ∀ y : Definition73AllEdgeRealAssociatedVariables d (terminalData tree t).incidence,
      definition73RestrictFixedPhase d (terminalData tree t).incidence y.1 =
        terminalFixedParameters tree d fixed x t →
      (near fixed (update tree d x t y) ↔ y ∈ A))
    (g : Definition73AllEdgeRealAssociatedVariables d (terminalData tree t).incidence → ℝ≥0∞)
    (c B : ℝ≥0∞)
    (leaf : c * ∫⁻ y, g y * A.indicator 1 y
        ∂fixedSideKernel (terminalData tree t) (terminalWellFormed tree t)
          (canonicalFamily (terminalWellFormed tree t)) side d epsilon
          (terminalFixedParameters tree d fixed x t) ≤ B) :
    c * (∫⁻ y, localFactor tree d fixed t g (update tree d x t y) *
          ({x' | near fixed x'} : Set (Inputs tree d)).indicator 1 (update tree d x t y)
        ∂sidedSpineTerminalKernel spine d epsilon t (terminalFixedParameters tree d fixed x t)) ≤ B := by
  rw [kernel d epsilon]
  have readback := fixedSideKernel_ae_readback (terminalData tree t) (terminalWellFormed tree t)
    (canonicalFamily (terminalWellFormed tree t)) side sided d epsilon
    (terminalFixedParameters tree d fixed x t)
  have equal : (∫⁻ y, localFactor tree d fixed t g (update tree d x t y) *
        ({x' | near fixed x'} : Set (Inputs tree d)).indicator 1 (update tree d x t y)
      ∂fixedSideKernel (terminalData tree t) (terminalWellFormed tree t)
        (canonicalFamily (terminalWellFormed tree t)) side d epsilon
        (terminalFixedParameters tree d fixed x t)) =
      ∫⁻ y, g y * A.indicator 1 y
      ∂fixedSideKernel (terminalData tree t) (terminalWellFormed tree t)
        (canonicalFamily (terminalWellFormed tree t)) side d epsilon
        (terminalFixedParameters tree d fixed x t) := by
    apply lintegral_congr_ae
    filter_upwards [readback, localFactor_update_self_ae tree d fixed t g x _ readback]
      with y onFiber factorRead
    rw [factorRead]
    congr 1
    by_cases member : y ∈ A
    · have holds : update tree d x t y ∈ ({x' | near fixed x'} : Set (Inputs tree d)) :=
        (read y onFiber).mpr member
      rw [Set.indicator_of_mem holds, Set.indicator_of_mem member]
      rfl
    · have fails : update tree d x t y ∉ ({x' | near fixed x'} : Set (Inputs tree d)) :=
        fun holds => member ((read y onFiber).mp holds)
      rw [Set.indicator_of_notMem fails, Set.indicator_of_notMem member]
  rw [equal]
  exact leaf

/-! ## The two gain cases -/

/-- **Internal near gain of a terminal.** -/
theorem nearGain_of_internal {data : MoleculeData} {wf : data.WellFormed} {tree : CutTree data wf}
    (spine : SidedSpine tree) (t : TerminalComponent tree)
    (atom : (terminalData tree t).incidence.Atom) (u v : (terminalData tree t).incidence.Port)
    (uAt : (terminalData tree t).incidence.portAtom u = atom)
    (vAt : (terminalData tree t).incidence.portAtom v = atom) (different : u ≠ v)
    (nonserial : (terminalData tree t).incidence.atomKind atom = .O →
      ¬ (terminalData tree t).incidence.SerialPortsAt u v)
    (p q : data.incidence.Port)
    (transport : ∀ (d : ℕ) (epsilon : ℝ)
      (family : data.incidence.Definition73AtomBranchPresentationFamily)
      (fixed : Definition73FixedPhaseConfiguration d data.incidence) (x : Inputs tree d),
      (∀ a, originalState tree d fixed x ∈ (family a).definition73RegularContactStateSet epsilon) →
      dist ((originalState tree d fixed x).1 (data.incidence.portEdge p)).1
          ((originalState tree d fixed x).1 (data.incidence.portEdge q)).1 ≤
        RawIncidence.nearThreshold d epsilon →
      nearInternal tree d t u v (epsilon ^ (1 - initialLinkUpsilon d)) fixed x) :
    NearGain spine t p q := by
  intro three d hd epsilon he
  refine ⟨nearInternal tree d t u v (epsilon ^ (1 - initialLinkUpsilon d)), ?_, ?_, ?_, ?_⟩
  · intro fixed x t' y later
    unfold nearInternal
    rw [currentState_update_other tree d fixed x (fun same => by subst same; exact lt_irrefl _ later)
      (fun earlier => lt_asymm later earlier) y]
  · intro fixed x
    have current := measurable_currentState_update_self tree d fixed x t
    exact measurableSet_le
      ((measurable_position d current _).sub (measurable_position d current _)).norm measurable_const
  · intro fixed x family regular close
    exact transport d epsilon family fixed x regular close
  · intro tau small threshold beta hbeta Cv speed speedCap family centers radius fixed x
    obtain ⟨shape, side, sided, kernel⟩ := three
    refine step_le_of_leaf spine t side sided kernel epsilon _ fixed x
      {y | ‖(y.1 ((terminalData tree t).incidence.portEdge u)).1 -
        (y.1 ((terminalData tree t).incidence.portEdge v)).1‖ ≤
          epsilon ^ (1 - initialLinkUpsilon d)} ?_ _ _ _
      (section14_leaf_near_gain_internal (terminalData tree t) (terminalWellFormed tree t)
        (terminalData_noEmpty_of_atom tree t atom) shape atom side sided u v uAt vAt different
        nonserial hd he small tau threshold hbeta Cv speed speedCap family centers radius
        (terminalFixedParameters tree d fixed x t))
    intro y onFiber
    unfold nearInternal
    rw [currentState_update_self tree d fixed x t y onFiber]
    rfl

/-- **External near gain of a terminal.** -/
theorem nearGain_of_external {data : MoleculeData} {wf : data.WellFormed} {tree : CutTree data wf}
    (spine : SidedSpine tree) (t e : TerminalComponent tree)
    (before : terminalEquivFin tree e < terminalEquivFin tree t)
    (atom : (terminalData tree t).incidence.Atom) (u : (terminalData tree t).incidence.Port)
    (uAt : (terminalData tree t).incidence.portAtom u = atom)
    (notFixed : (terminalData tree t).incidence.edgeForm
      ((terminalData tree t).incidence.portEdge u) ≠ .nonemptyEnd .fixed)
    (nonserial : ∀ f : (terminalData tree t).incidence.Port,
      (terminalData tree t).incidence.edgeForm ((terminalData tree t).incidence.portEdge f) =
        .nonemptyEnd .fixed →
      (terminalData tree t).incidence.atomKind atom = .O →
      ¬ (terminalData tree t).incidence.SerialPortsAt u f)
    (w : (terminalData tree e).incidence.Port) (p q : data.incidence.Port)
    (transport : ∀ (d : ℕ) (epsilon : ℝ)
      (family : data.incidence.Definition73AtomBranchPresentationFamily)
      (fixed : Definition73FixedPhaseConfiguration d data.incidence) (x : Inputs tree d),
      (∀ a, originalState tree d fixed x ∈ (family a).definition73RegularContactStateSet epsilon) →
      dist ((originalState tree d fixed x).1 (data.incidence.portEdge p)).1
          ((originalState tree d fixed x).1 (data.incidence.portEdge q)).1 ≤
        RawIncidence.nearThreshold d epsilon →
      nearExternal tree d t e u w (epsilon ^ (1 - initialLinkUpsilon d)) fixed x) :
    NearGain spine t p q := by
  intro three d hd epsilon he
  have earlierStable (fixed : Definition73FixedPhaseConfiguration d data.incidence) (x : Inputs tree d)
      (t' : TerminalComponent tree)
      (y : Definition73AllEdgeRealAssociatedVariables d (terminalData tree t').incidence)
      (notBefore : ¬ terminalEquivFin tree t' < terminalEquivFin tree e) (different : t' ≠ e) :
      currentState tree d fixed (update tree d x t' y) e = currentState tree d fixed x e :=
    currentState_update_other tree d fixed x different notBefore y
  refine ⟨nearExternal tree d t e u w (epsilon ^ (1 - initialLinkUpsilon d)), ?_, ?_, ?_, ?_⟩
  · intro fixed x t' y later
    unfold nearExternal
    rw [currentState_update_other tree d fixed x (fun same => by subst same; exact lt_irrefl _ later)
      (fun earlier => lt_asymm later earlier) y,
      earlierStable fixed x t' y (fun earlier => lt_asymm (before.trans later) earlier)
        (fun same => by subst same; exact lt_asymm before later)]
  · intro fixed x
    have current := measurable_currentState_update_self tree d fixed x t
    have stable (y : Definition73AllEdgeRealAssociatedVariables d (terminalData tree t).incidence) :
        currentState tree d fixed (update tree d x t y) e = currentState tree d fixed x e :=
      earlierStable fixed x t y (fun earlier => lt_asymm before earlier)
        (fun same => by subst same; exact lt_irrefl _ before)
    have equal : {y : Definition73AllEdgeRealAssociatedVariables d (terminalData tree t).incidence |
        nearExternal tree d t e u w (epsilon ^ (1 - initialLinkUpsilon d)) fixed (update tree d x t y)} =
        {y | ‖((currentState tree d fixed (update tree d x t y) t).1
            ((terminalData tree t).incidence.portEdge u)).1 -
          ((currentState tree d fixed x e).1 ((terminalData tree e).incidence.portEdge w)).1‖ ≤
            epsilon ^ (1 - initialLinkUpsilon d)} := by
      ext y
      simp only [Set.mem_ofPred_eq, nearExternal, stable y]
    rw [equal]
    exact measurableSet_le ((measurable_position d current _).sub measurable_const).norm
      measurable_const
  · intro fixed x family regular close
    exact transport d epsilon family fixed x regular close
  · intro tau small threshold beta hbeta Cv speed speedCap family centers radius fixed x
    obtain ⟨shape, side, sided, kernel⟩ := three
    refine step_le_of_leaf spine t side sided kernel epsilon _ fixed x
      {y | ‖(y.1 ((terminalData tree t).incidence.portEdge u)).1 -
        ((currentState tree d fixed x e).1 ((terminalData tree e).incidence.portEdge w)).1‖ ≤
          epsilon ^ (1 - initialLinkUpsilon d)} ?_ _ _ _
      (section14_leaf_near_gain_external (terminalData tree t) (terminalWellFormed tree t)
        (terminalData_noEmpty_of_atom tree t atom) shape atom side sided u uAt notFixed nonserial hd
        he _ small tau threshold hbeta Cv speed speedCap family centers radius
        (terminalFixedParameters tree d fixed x t))
    intro y onFiber
    unfold nearExternal
    rw [currentState_update_self tree d fixed x t y onFiber,
      earlierStable fixed x t y (fun earlier => lt_asymm before earlier)
        (fun same => by subst same; exact lt_irrefl _ before)]
    rfl

end

end Boltzmann.Estimates.Section14ChoiceTwoClassBolRate.NearProof
