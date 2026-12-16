module

public import Boltzmann.Estimates.Section92ActualWordBuildPrefixB
public import Boltzmann.Estimates.Section92ActualCanonicalPrefixJoint
public import Boltzmann.Estimates.Section92ActualWordPairingB
public import Boltzmann.Molecule.MixedFixedRootCompositionThirtyThreeBNode
public import Boltzmann.Estimates.MixedFixedRootCompositionThirtyThreeBCore

/-!
# The same original masked Q through the actual extended build prefix

The continuation package of `Section92ActualCanonicalPrefixJoint`, on the
extended co-spine: the prefix continuation uses only the extended remaining
operator `unweightedB` and its literal kept, `{33B}` or selected nodes. A
`{33B}` node integrates the parent state against its OWN step kernel
`TwoSidedLeaf.stepKernel` at the current free state, with the epsilon factor
of its fixed output, exactly as a kept node.

* `TwoSidedLeaf.ae_stepKernel_freeReader`: the `{33B}` step kernel keeps its
  complete free input on every fiber (it is a recovered step kernel);
* `CPSAtB` with `afterKept`, `afterThirtyThreeB`, `afterSelectedO`,
  `afterSelectedC` and the `Good` certificate (zero, joint, factor through
  `unweightedB`, monotonicity, finite scalars, joint measurability);
* `CPSAtB.afterActualNode`: one step with the actual node's own certificate;
* `actualPrefixB`: the SAME continuation chosen recursively through the
  actual extended build.

Nonclaims: no estimate; the analytic `{33B}` step is not used here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.Section92ActualCanonicalPrefixJointB

open Classical MeasureTheory ProbabilityTheory Boltzmann.Molecule Boltzmann.HardSphere
open Boltzmann.Statistical Boltzmann.Kinetic
open HardSphere.Proposition97Qualified
open MixedFixedRootComposition MixedFixedRootComposition.Reorder
open MixedFixedRootComposition.Reorder.Word ActualNativeFreeSpine
open MixedFixedRootComposition.Blocks
open MixedFixedRootComposition.ThirtyThreeB (CoSpineB CoSpineBOn TwoSidedLeaf ChoicesB AnglesB)
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents ActualGeneralFreeFullness
open RawIncidence.OvSegment.GeneralCutRegularContactSupport
open ActualNormalThreeAngularChart
open Section92ActualWordBuildPrefixB Section92ActualWordPairingB
open scoped ENNReal BigOperators

noncomputable section

/-! ## The `{33B}` step kernel keeps its free input -/

/-- **The `{33B}` step kernel retains its complete free input** on every
fiber: it is the recovered step kernel of its leaf law. -/
theorem TwoSidedLeaf.ae_stepKernel_freeReader {data : MoleculeData} {wf : data.WellFormed}
    {selection : Finset data.incidence.Atom}
    (leaf : TwoSidedLeaf (generalCutOutputData data wf selection false)
      (generalCutOutputData_wellFormed data wf selection false))
    (full : data.IsFull) (dimension : ℕ) (epsilon : ℝ)
    (state : Definition73AllEdgeRealAssociatedVariables dimension
      (generalCutOutputData data wf selection true).incidence) :
    ∀ᵐ output ∂leaf.stepKernel full dimension epsilon state,
      ActualNativeKeptFreeReadback.freeReader data wf selection dimension output = state := by
  unfold TwoSidedLeaf.stepKernel ThirtyThreeB.twoSidedStepKernel
  exact ae_recoveredStepKernel_freeReader data wf selection full dimension _ state

/-! ## Support helpers -/

private theorem supported_reader_congr {X Y : Type*}
    (regular : Y → Prop) (W : X → Y → ℝ≥0∞)
    (support : ∀ current original, W current original ≠ 0 → regular original)
    (reader : Y → X) (current : X) (original : Y)
    (readback : regular original → reader original = current) :
    W (reader original) original = W current original := by
  by_cases inside : regular original
  · rw [readback inside]
  · have left : W (reader original) original = 0 := by
      by_contra nonzero
      exact inside (support _ _ nonzero)
    have right : W current original = 0 := by
      by_contra nonzero
      exact inside (support _ _ nonzero)
    rw [left, right]

private theorem regular_of_remainder_heq {d : ℕ} {target : MoleculeData}
    {R₁ R₂ : FreeRemainder target}
    (sameR : R₁ = R₂)
    (state₁ : Definition73AllEdgeRealAssociatedVariables d R₁.data.incidence)
    (state₂ : Definition73AllEdgeRealAssociatedVariables d R₂.data.incidence)
    (sameState : HEq state₁ state₂) (epsilon : ℝ)
    (regular : ∀ atom, state₂ ∈
      (canonicalFamily R₂.wf atom).definition73RegularContactStateSet epsilon) :
    ∀ atom, state₁ ∈ (canonicalFamily R₁.wf atom).definition73RegularContactStateSet epsilon := by
  cases sameR
  cases sameState
  exact regular

/-! ## The continuation package -/

/-- The literal continuation package for the actual extended prefix
recursion. The lift carries the ORIGINAL whole observable, never a new
kernel. -/
structure CPSAtB {target : MoleculeData} (dimension : ℕ) (R : FreeRemainder target)
    (S : CoSpineBOn R.data R.wf) where
  choices : ChoicesB S.2
  theta : AnglesB S.2 dimension
  lift : (ℝ≥0∞ → Definition73AllEdgeRealAssociatedVariables dimension target.incidence → ℝ≥0∞) →
    ℝ≥0∞ → Definition73AllEdgeRealAssociatedVariables dimension R.data.incidence → ℝ≥0∞

def CPSAtB.reindexSpine {target : MoleculeData} {dimension : ℕ}
    {R : FreeRemainder target} {S S' : CoSpineBOn R.data R.wf}
    (same : S = S') : CPSAtB dimension R S → CPSAtB dimension R S' := by
  cases same
  exact id

def CPSAtB.undoRemainderCast {target : MoleculeData} {dimension : ℕ}
    {R' R : FreeRemainder target} (same : R' = R)
    (S' : CoSpineBOn R'.data R'.wf) :
    CPSAtB dimension R
        (Eq.mp (congrArg (fun R : FreeRemainder target => CoSpineBOn R.data R.wf) same) S') →
      CPSAtB dimension R' S' := by
  cases same
  exact id

theorem CPSAtB.reindexSpine_lift {target : MoleculeData} {dimension : ℕ}
    {R : FreeRemainder target} {S S' : CoSpineBOn R.data R.wf}
    (same : S = S') (current : CPSAtB dimension R S)
    (F : ℝ≥0∞ → Definition73AllEdgeRealAssociatedVariables dimension target.incidence → ℝ≥0∞)
    (scalar : ℝ≥0∞) (state : Definition73AllEdgeRealAssociatedVariables dimension R.data.incidence) :
    (current.reindexSpine same).lift F scalar state = current.lift F scalar state := by
  cases same
  rfl

def CPSAtB.afterKept {target : MoleculeData} {dimension : ℕ}
    (R : FreeRemainder target)
    (selection : Finset R.data.incidence.Atom) (step : KeptStep R.data R.wf selection)
    (next : CoSpineBOn (R.peel selection).data (R.peel selection).wf) (epsilon : ℝ)
    (current : CPSAtB dimension R
      ⟨.cut selection next.1 (.leaf _ _), .kept selection step next.1 next.2⟩) :
    CPSAtB dimension (R.peel selection) next where
  choices := current.choices
  theta := current.theta
  lift F scalar state :=
    ENNReal.ofReal (definition73AssociatedEpsilonFactor dimension
        (generalCutOutputData R.data R.wf selection false).incidence epsilon) *
      ∫⁻ parent, current.lift F scalar parent ∂step.kernel R.full dimension epsilon state

/-- The `{33B}` node: the parent is integrated against the leaf's own step
kernel at the current free state, with the fixed output's epsilon factor. -/
def CPSAtB.afterThirtyThreeB {target : MoleculeData} {dimension : ℕ}
    (R : FreeRemainder target) (selection : Finset R.data.incidence.Atom)
    (leaf : TwoSidedLeaf (generalCutOutputData R.data R.wf selection false)
      (generalCutOutputData_wellFormed R.data R.wf selection false))
    (next : CoSpineBOn (R.peel selection).data (R.peel selection).wf) (epsilon : ℝ)
    (current : CPSAtB dimension R
      ⟨.cut selection next.1 (.leaf _ _), .thirtyThreeB selection leaf next.1 next.2⟩) :
    CPSAtB dimension (R.peel selection) next where
  choices := current.choices
  theta := current.theta
  lift F scalar state :=
    ENNReal.ofReal (definition73AssociatedEpsilonFactor dimension
        (generalCutOutputData R.data R.wf selection false).incidence epsilon) *
      ∫⁻ parent, current.lift F scalar parent ∂leaf.stepKernel R.full dimension epsilon state

def CPSAtB.afterSelectedO {target child : MoleculeData} {dimension : ℕ}
    (R : FreeRemainder target) (deletion : ODeletion R.data child)
    (shape : (generalCutOutputData R.data R.wf (Finset.univ.erase deletion.site.atom)
      false).incidence.PieceIsThree Finset.univ Finset.univ)
    (next : CoSpineBOn (R.peel (Finset.univ.erase deletion.site.atom)).data
      (R.peel (Finset.univ.erase deletion.site.atom)).wf) (epsilon : ℝ)
    (current : CPSAtB dimension R
      ⟨.cut (Finset.univ.erase deletion.site.atom) next.1 (.leaf _ _),
        .normalSelect deletion shape next.1 next.2⟩) :
    CPSAtB dimension (R.peel (Finset.univ.erase deletion.site.atom)) next where
  choices := current.choices.2
  theta := current.theta.2
  lift F scalar state := current.lift F
    (flux deletion current.choices.1 state current.theta.1 * scalar)
    (restore deletion current.choices.1 epsilon state current.theta.1)

def CPSAtB.afterSelectedC {target : MoleculeData} {dimension : ℕ}
    (R : FreeRemainder target) (site : R.data.incidence.Atom)
    (kind : R.data.incidence.atomKind site = .C)
    (shape : (generalCutOutputData R.data R.wf (Finset.univ.erase site) false).incidence.PieceIsThree
      Finset.univ Finset.univ)
    (next : CoSpineBOn (R.peel (Finset.univ.erase site)).data
      (R.peel (Finset.univ.erase site)).wf) (epsilon : ℝ)
    (current : CPSAtB dimension R
      ⟨.cut (Finset.univ.erase site) next.1 (.leaf _ _),
        .collisionSelect R.wf site kind shape next.1 next.2⟩) :
    CPSAtB dimension (R.peel (Finset.univ.erase site)) next where
  choices := current.choices.2
  theta := current.theta.2
  lift F scalar state := current.lift F
    (ActualNormalCStepAngular.flux R.data R.wf site R.full kind shape current.choices.1
      state current.theta.1 * scalar)
    (ActualNormalCStepAngular.restore R.data R.wf site R.full kind shape current.choices.1
      epsilon state current.theta.1)

def CPSAtB.JointMeasurable {target : MoleculeData} {dimension : ℕ}
    {R : FreeRemainder target} {S : CoSpineBOn R.data R.wf}
    (current : CPSAtB dimension R S) : Prop :=
  ∀ F : ℝ≥0∞ → Definition73AllEdgeRealAssociatedVariables dimension target.incidence → ℝ≥0∞,
    Measurable (fun obs : ℝ≥0∞ ×
        Definition73AllEdgeRealAssociatedVariables dimension target.incidence => F obs.1 obs.2) →
      Measurable (fun obs : ℝ≥0∞ ×
        Definition73AllEdgeRealAssociatedVariables dimension R.data.incidence =>
          current.lift F obs.1 obs.2)

/-- A node integrated against an s-finite kernel at the current free state
keeps joint measurability. -/
private theorem kernel_lift_measurable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (K : Kernel X Y) [IsSFiniteKernel K] (c : ℝ≥0∞)
    (lift : ℝ≥0∞ → Y → ℝ≥0∞) (hlift : Measurable (fun obs : ℝ≥0∞ × Y => lift obs.1 obs.2)) :
    Measurable (fun obs : ℝ≥0∞ × X => c * ∫⁻ parent, lift obs.1 parent ∂K obs.2) := by
  let lifted : Kernel (ℝ≥0∞ × X) Y := K.comap Prod.snd measurable_snd
  have hBody : Measurable (fun point : (ℝ≥0∞ × X) × Y => lift point.1.1 point.2) :=
    hlift.comp (measurable_fst.fst.prodMk measurable_snd)
  have integral : Measurable (fun obs : ℝ≥0∞ × X => ∫⁻ parent, lift obs.1 parent ∂K obs.2) := by
    simpa only [lifted, Kernel.comap_apply] using
      (hBody.lintegral_kernel_prod_right' (κ := lifted))
  exact measurable_const.mul integral

private theorem CPSAtB.afterKept_measurable {target : MoleculeData} {dimension : ℕ}
    (R : FreeRemainder target)
    (selection : Finset R.data.incidence.Atom) (step : KeptStep R.data R.wf selection)
    (next : CoSpineBOn (R.peel selection).data (R.peel selection).wf) (epsilon : ℝ)
    (current : CPSAtB dimension R
      ⟨.cut selection next.1 (.leaf _ _), .kept selection step next.1 next.2⟩)
    (hcurrent : current.JointMeasurable) :
    (current.afterKept R selection step next epsilon).JointMeasurable := by
  intro F hF
  exact kernel_lift_measurable (step.kernel R.full dimension epsilon) _
    (current.lift F) (hcurrent F hF)

private theorem CPSAtB.afterThirtyThreeB_measurable {target : MoleculeData} {dimension : ℕ}
    (R : FreeRemainder target) (selection : Finset R.data.incidence.Atom)
    (leaf : TwoSidedLeaf (generalCutOutputData R.data R.wf selection false)
      (generalCutOutputData_wellFormed R.data R.wf selection false))
    (next : CoSpineBOn (R.peel selection).data (R.peel selection).wf) (epsilon : ℝ)
    (current : CPSAtB dimension R
      ⟨.cut selection next.1 (.leaf _ _), .thirtyThreeB selection leaf next.1 next.2⟩)
    (hcurrent : current.JointMeasurable) :
    (current.afterThirtyThreeB R selection leaf next epsilon).JointMeasurable := by
  intro F hF
  exact kernel_lift_measurable (leaf.stepKernel R.full dimension epsilon) _
    (current.lift F) (hcurrent F hF)

private theorem CPSAtB.afterSelectedO_measurable {target child : MoleculeData} {dimension : ℕ}
    (R : FreeRemainder target) (deletion : ODeletion R.data child)
    (shape : (generalCutOutputData R.data R.wf (Finset.univ.erase deletion.site.atom)
      false).incidence.PieceIsThree Finset.univ Finset.univ)
    (next : CoSpineBOn (R.peel (Finset.univ.erase deletion.site.atom)).data
      (R.peel (Finset.univ.erase deletion.site.atom)).wf) (epsilon : ℝ)
    (current : CPSAtB dimension R
      ⟨.cut (Finset.univ.erase deletion.site.atom) next.1 (.leaf _ _),
        .normalSelect deletion shape next.1 next.2⟩)
    (hcurrent : current.JointMeasurable) :
    (current.afterSelectedO R deletion shape next epsilon).JointMeasurable := by
  intro F hF
  let X := Definition73AllEdgeRealAssociatedVariables dimension
    (generalCutOutputData R.data R.wf (Finset.univ.erase deletion.site.atom) true).incidence
  have pairMeasurable : Measurable (fun obs : ℝ≥0∞ × X => (obs.2, current.theta.1)) :=
    measurable_snd.prodMk measurable_const
  have fluxMeasurable := (measurable_flux deletion current.choices.1).comp pairMeasurable
  have restoreMeasurable :=
    (measurable_restore deletion current.choices.1 epsilon).comp pairMeasurable
  exact (hcurrent F hF).comp ((fluxMeasurable.mul measurable_fst).prodMk restoreMeasurable)

private theorem CPSAtB.afterSelectedC_measurable {target : MoleculeData} {dimension : ℕ}
    (R : FreeRemainder target) (site : R.data.incidence.Atom)
    (kind : R.data.incidence.atomKind site = .C)
    (shape : (generalCutOutputData R.data R.wf (Finset.univ.erase site) false).incidence.PieceIsThree
      Finset.univ Finset.univ)
    (next : CoSpineBOn (R.peel (Finset.univ.erase site)).data
      (R.peel (Finset.univ.erase site)).wf) (epsilon : ℝ)
    (current : CPSAtB dimension R
      ⟨.cut (Finset.univ.erase site) next.1 (.leaf _ _),
        .collisionSelect R.wf site kind shape next.1 next.2⟩)
    (hcurrent : current.JointMeasurable) :
    (current.afterSelectedC R site kind shape next epsilon).JointMeasurable := by
  intro F hF
  let X := Definition73AllEdgeRealAssociatedVariables dimension
    (generalCutOutputData R.data R.wf (Finset.univ.erase site) true).incidence
  have pairMeasurable : Measurable (fun obs : ℝ≥0∞ × X => (obs.2, current.theta.1)) :=
    measurable_snd.prodMk measurable_const
  have fluxMeasurable := (ActualNormalCStepAngular.measurable_flux R.data R.wf site R.full kind
    shape current.choices.1).comp pairMeasurable
  have restoreMeasurable := (ActualNormalCStepAngular.measurable_restore R.data R.wf site R.full
    kind shape current.choices.1 epsilon).comp pairMeasurable
  exact (hcurrent F hF).comp ((fluxMeasurable.mul measurable_fst).prodMk restoreMeasurable)

def CPSAtB.Zero {target : MoleculeData} {dimension : ℕ}
    {R : FreeRemainder target} {S : CoSpineBOn R.data R.wf}
    (current : CPSAtB dimension R S) : Prop :=
  ∀ scalar state, current.lift (fun _ _ => 0) scalar state = 0

def CPSAtB.Joint {target : MoleculeData} {dimension : ℕ}
    {R : FreeRemainder target} {S : CoSpineBOn R.data R.wf}
    (current : CPSAtB dimension R S)
    (Q : Definition73AllEdgeRealAssociatedVariables dimension target.incidence → ℝ≥0∞)
    (reader : Definition73AllEdgeRealAssociatedVariables dimension target.incidence →
      Definition73AllEdgeRealAssociatedVariables dimension R.data.incidence) : Prop :=
  ∀ H : ℝ≥0∞ → Definition73AllEdgeRealAssociatedVariables dimension R.data.incidence →
      Definition73AllEdgeRealAssociatedVariables dimension target.incidence → ℝ≥0∞,
    ∀ scalar state,
      current.lift (fun b original => Q original * H b (reader original) original) scalar state =
        current.lift (fun b original => Q original * H b state original) scalar state

/-- Nonzero lift support follows from this same current's zero and joint
certificates. -/
theorem CPSAtB.support {target : MoleculeData} {dimension : ℕ}
    {R : FreeRemainder target} {S : CoSpineBOn R.data R.wf}
    (current : CPSAtB dimension R S) (zero : current.Zero)
    (Q : Definition73AllEdgeRealAssociatedVariables dimension target.incidence → ℝ≥0∞)
    (reader : Definition73AllEdgeRealAssociatedVariables dimension target.incidence →
      Definition73AllEdgeRealAssociatedVariables dimension R.data.incidence)
    (joint : current.Joint Q reader)
    (regular : Definition73AllEdgeRealAssociatedVariables dimension R.data.incidence → Prop)
    (originalSupport : ∀ original, Q original ≠ 0 → regular (reader original))
    (H : ℝ≥0∞ → Definition73AllEdgeRealAssociatedVariables dimension target.incidence → ℝ≥0∞)
    (scalar : ℝ≥0∞) (state : Definition73AllEdgeRealAssociatedVariables dimension R.data.incidence)
    (nonzero : current.lift (fun b original => Q original * H b original) scalar state ≠ 0) :
    regular state := by
  by_contra outside
  have gate : (fun b original => Q original * H b original) =
      (fun b original => Q original *
        (if regular (reader original) then H b original else 0)) := by
    funext b original
    by_cases hQ : Q original = 0
    · simp only [hQ, zero_mul]
    · rw [ite_eq_left (originalSupport original hQ)]
  have same := joint (fun b state original => if regular state then H b original else 0)
    scalar state
  rw [← gate] at same
  have vanishes : current.lift
      (fun b original => Q original * (if regular state then H b original else 0))
      scalar state = 0 := by
    simpa only [ite_eq_right outside, mul_zero] using zero scalar state
  exact nonzero (same.trans vanishes)

/-- An integration node with the free-input readback keeps zero and joint. -/
private theorem kernel_node_zero {X Y Z : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] (K : Kernel X Y) (c : ℝ≥0∞)
    (lift : (ℝ≥0∞ → Z → ℝ≥0∞) → ℝ≥0∞ → Y → ℝ≥0∞)
    (zero : ∀ scalar state, lift (fun _ _ => 0) scalar state = 0)
    (scalar : ℝ≥0∞) (state : X) :
    c * ∫⁻ parent, lift (fun _ _ => 0) scalar parent ∂K state = 0 := by
  have integralZero : (∫⁻ parent, lift (fun _ _ => 0) scalar parent ∂K state) = 0 := by
    calc
      _ = ∫⁻ _, (0 : ℝ≥0∞) ∂K state := lintegral_congr (fun parent => zero scalar parent)
      _ = 0 := lintegral_zero
  rw [integralZero, mul_zero]

private theorem CPSAtB.afterKept_zero {target : MoleculeData} {dimension : ℕ}
    (R : FreeRemainder target)
    (selection : Finset R.data.incidence.Atom) (step : KeptStep R.data R.wf selection)
    (next : CoSpineBOn (R.peel selection).data (R.peel selection).wf) (epsilon : ℝ)
    (current : CPSAtB dimension R
      ⟨.cut selection next.1 (.leaf _ _), .kept selection step next.1 next.2⟩)
    (zero : current.Zero) : (current.afterKept R selection step next epsilon).Zero := by
  intro scalar state
  exact kernel_node_zero (step.kernel R.full dimension epsilon) _
    current.lift zero scalar state

private theorem CPSAtB.afterThirtyThreeB_zero {target : MoleculeData} {dimension : ℕ}
    (R : FreeRemainder target) (selection : Finset R.data.incidence.Atom)
    (leaf : TwoSidedLeaf (generalCutOutputData R.data R.wf selection false)
      (generalCutOutputData_wellFormed R.data R.wf selection false))
    (next : CoSpineBOn (R.peel selection).data (R.peel selection).wf) (epsilon : ℝ)
    (current : CPSAtB dimension R
      ⟨.cut selection next.1 (.leaf _ _), .thirtyThreeB selection leaf next.1 next.2⟩)
    (zero : current.Zero) : (current.afterThirtyThreeB R selection leaf next epsilon).Zero := by
  intro scalar state
  exact kernel_node_zero (leaf.stepKernel R.full dimension epsilon) _
    current.lift zero scalar state

private theorem CPSAtB.afterKept_joint {target : MoleculeData} {dimension : ℕ}
    (R : FreeRemainder target)
    (selection : Finset R.data.incidence.Atom) (step : KeptStep R.data R.wf selection)
    (next : CoSpineBOn (R.peel selection).data (R.peel selection).wf) (epsilon : ℝ)
    (current : CPSAtB dimension R
      ⟨.cut selection next.1 (.leaf _ _), .kept selection step next.1 next.2⟩)
    (Q : Definition73AllEdgeRealAssociatedVariables dimension target.incidence → ℝ≥0∞)
    (reader : Definition73AllEdgeRealAssociatedVariables dimension target.incidence →
      Definition73AllEdgeRealAssociatedVariables dimension R.data.incidence)
    (joint : current.Joint Q reader) :
    (current.afterKept R selection step next epsilon).Joint Q
      (fun original => ActualNativeKeptFreeReadback.freeReader R.data R.wf selection dimension
        (reader original)) := by
  intro H scalar state
  dsimp only [CPSAtB.afterKept]
  apply congrArg (fun value : ℝ≥0∞ =>
    ENNReal.ofReal (definition73AssociatedEpsilonFactor dimension
      (generalCutOutputData R.data R.wf selection false).incidence epsilon) * value)
  apply lintegral_congr_ae
  filter_upwards [step.ae_kernel_freeReader R.full dimension epsilon state] with parent readback
  have same := joint (fun b parent original => H b
    (ActualNativeKeptFreeReadback.freeReader R.data R.wf selection dimension parent) original)
    scalar parent
  simpa only [readback] using same

private theorem CPSAtB.afterThirtyThreeB_joint {target : MoleculeData} {dimension : ℕ}
    (R : FreeRemainder target) (selection : Finset R.data.incidence.Atom)
    (leaf : TwoSidedLeaf (generalCutOutputData R.data R.wf selection false)
      (generalCutOutputData_wellFormed R.data R.wf selection false))
    (next : CoSpineBOn (R.peel selection).data (R.peel selection).wf) (epsilon : ℝ)
    (current : CPSAtB dimension R
      ⟨.cut selection next.1 (.leaf _ _), .thirtyThreeB selection leaf next.1 next.2⟩)
    (Q : Definition73AllEdgeRealAssociatedVariables dimension target.incidence → ℝ≥0∞)
    (reader : Definition73AllEdgeRealAssociatedVariables dimension target.incidence →
      Definition73AllEdgeRealAssociatedVariables dimension R.data.incidence)
    (joint : current.Joint Q reader) :
    (current.afterThirtyThreeB R selection leaf next epsilon).Joint Q
      (fun original => ActualNativeKeptFreeReadback.freeReader R.data R.wf selection dimension
        (reader original)) := by
  intro H scalar state
  dsimp only [CPSAtB.afterThirtyThreeB]
  apply congrArg (fun value : ℝ≥0∞ =>
    ENNReal.ofReal (definition73AssociatedEpsilonFactor dimension
      (generalCutOutputData R.data R.wf selection false).incidence epsilon) * value)
  apply lintegral_congr_ae
  filter_upwards [TwoSidedLeaf.ae_stepKernel_freeReader leaf R.full dimension epsilon state]
    with parent readback
  have same := joint (fun b parent original => H b
    (ActualNativeKeptFreeReadback.freeReader R.data R.wf selection dimension parent) original)
    scalar parent
  simpa only [readback] using same

private theorem CPSAtB.afterSelectedO_zero {target child : MoleculeData} {dimension : ℕ}
    (R : FreeRemainder target) (deletion : ODeletion R.data child)
    (shape : (generalCutOutputData R.data R.wf (Finset.univ.erase deletion.site.atom)
      false).incidence.PieceIsThree Finset.univ Finset.univ)
    (next : CoSpineBOn (R.peel (Finset.univ.erase deletion.site.atom)).data
      (R.peel (Finset.univ.erase deletion.site.atom)).wf) (epsilon : ℝ)
    (current : CPSAtB dimension R
      ⟨.cut (Finset.univ.erase deletion.site.atom) next.1 (.leaf _ _),
        .normalSelect deletion shape next.1 next.2⟩)
    (zero : current.Zero) : (current.afterSelectedO R deletion shape next epsilon).Zero := by
  intro scalar state
  exact zero _ _

private theorem CPSAtB.afterSelectedO_joint {target child : MoleculeData} {dimension : ℕ}
    (R : FreeRemainder target) (deletion : ODeletion R.data child)
    (shape : (generalCutOutputData R.data R.wf (Finset.univ.erase deletion.site.atom)
      false).incidence.PieceIsThree Finset.univ Finset.univ)
    (next : CoSpineBOn (R.peel (Finset.univ.erase deletion.site.atom)).data
      (R.peel (Finset.univ.erase deletion.site.atom)).wf) (epsilon : ℝ)
    (current : CPSAtB dimension R
      ⟨.cut (Finset.univ.erase deletion.site.atom) next.1 (.leaf _ _),
        .normalSelect deletion shape next.1 next.2⟩)
    (zero : current.Zero)
    (Q : Definition73AllEdgeRealAssociatedVariables dimension target.incidence → ℝ≥0∞)
    (reader : Definition73AllEdgeRealAssociatedVariables dimension target.incidence →
      Definition73AllEdgeRealAssociatedVariables dimension R.data.incidence)
    (joint : current.Joint Q reader)
    (originalSupport : ∀ original, Q original ≠ 0 → ∀ atom, reader original ∈
      (canonicalFamily R.wf atom).definition73RegularContactStateSet epsilon) :
    (current.afterSelectedO R deletion shape next epsilon).Joint Q
      (fun original => ActualNativeKeptFreeReadback.freeReader R.data R.wf
        (Finset.univ.erase deletion.site.atom) dimension (reader original)) := by
  intro H scalar state
  let parent := restore deletion current.choices.1 epsilon state current.theta.1
  let b := flux deletion current.choices.1 state current.theta.1 * scalar
  have same := joint (fun b parent original => H b
    (ActualNativeKeptFreeReadback.freeReader R.data R.wf
      (Finset.univ.erase deletion.site.atom) dimension parent) original) b parent
  change current.lift
      (fun b original => Q original * H b
        (ActualNativeKeptFreeReadback.freeReader R.data R.wf
          (Finset.univ.erase deletion.site.atom) dimension (reader original)) original) b parent =
    current.lift (fun b original => Q original * H b state original) b parent
  refine same.trans ?_
  exact supported_reader_congr
    (fun parent => ∀ atom, parent ∈
      (canonicalFamily R.wf atom).definition73RegularContactStateSet epsilon)
    (fun free parent => current.lift (fun b original => Q original * H b free original) b parent)
    (fun free parent nonzero => current.support zero Q reader joint
      (fun parent => ∀ atom, parent ∈
        (canonicalFamily R.wf atom).definition73RegularContactStateSet epsilon) originalSupport
      (fun b original => H b free original) b parent nonzero)
    (ActualNativeKeptFreeReadback.freeReader R.data R.wf
      (Finset.univ.erase deletion.site.atom) dimension) state parent
    (fun regular => ActualSelectedOReadback.freeReader_restore_of_original_regular deletion
      (canonicalFamily R.wf) current.choices.1 epsilon state current.theta.1 regular)

private theorem CPSAtB.afterSelectedC_zero {target : MoleculeData} {dimension : ℕ}
    (R : FreeRemainder target) (site : R.data.incidence.Atom)
    (kind : R.data.incidence.atomKind site = .C)
    (shape : (generalCutOutputData R.data R.wf (Finset.univ.erase site) false).incidence.PieceIsThree
      Finset.univ Finset.univ)
    (next : CoSpineBOn (R.peel (Finset.univ.erase site)).data
      (R.peel (Finset.univ.erase site)).wf) (epsilon : ℝ)
    (current : CPSAtB dimension R
      ⟨.cut (Finset.univ.erase site) next.1 (.leaf _ _),
        .collisionSelect R.wf site kind shape next.1 next.2⟩)
    (zero : current.Zero) : (current.afterSelectedC R site kind shape next epsilon).Zero := by
  intro scalar state
  exact zero _ _

private theorem CPSAtB.afterSelectedC_joint {d : ℕ} {target : MoleculeData}
    (R : FreeRemainder target) (site : R.data.incidence.Atom)
    (kind : R.data.incidence.atomKind site = .C)
    (shape : (generalCutOutputData R.data R.wf (Finset.univ.erase site) false).incidence.PieceIsThree
      Finset.univ Finset.univ)
    (next : CoSpineBOn (R.peel (Finset.univ.erase site)).data
      (R.peel (Finset.univ.erase site)).wf) (epsilon : ℝ)
    (current : CPSAtB d R
      ⟨.cut (Finset.univ.erase site) next.1 (.leaf _ _),
        .collisionSelect R.wf site kind shape next.1 next.2⟩)
    (zero : current.Zero)
    (Q : Definition73AllEdgeRealAssociatedVariables d target.incidence → ℝ≥0∞)
    (reader : Definition73AllEdgeRealAssociatedVariables d target.incidence →
      Definition73AllEdgeRealAssociatedVariables d R.data.incidence)
    (joint : current.Joint Q reader)
    (originalSupport : ∀ original, Q original ≠ 0 → ∀ atom, reader original ∈
      (canonicalFamily R.wf atom).definition73RegularContactStateSet epsilon) :
    (current.afterSelectedC R site kind shape next epsilon).Joint Q
      (fun original => ActualNativeKeptFreeReadback.freeReader R.data R.wf
        (Finset.univ.erase site) d (reader original)) := by
  intro H scalar state
  let parent := ActualNormalCStepAngular.restore R.data R.wf site R.full kind shape
    current.choices.1 epsilon state current.theta.1
  let b := ActualNormalCStepAngular.flux R.data R.wf site R.full kind shape
    current.choices.1 state current.theta.1 * scalar
  have same := joint (fun b parent original => H b
    (ActualNativeKeptFreeReadback.freeReader R.data R.wf
      (Finset.univ.erase site) d parent) original) b parent
  change current.lift
      (fun b original => Q original * H b
        (ActualNativeKeptFreeReadback.freeReader R.data R.wf
          (Finset.univ.erase site) d (reader original)) original) b parent =
    current.lift (fun b original => Q original * H b state original) b parent
  refine same.trans ?_
  exact supported_reader_congr
    (fun parent => ∀ atom, parent ∈
      (canonicalFamily R.wf atom).definition73RegularContactStateSet epsilon)
    (fun free parent => current.lift (fun b original => Q original * H b free original) b parent)
    (fun free parent nonzero => current.support zero Q reader joint
      (fun parent => ∀ atom, parent ∈
        (canonicalFamily R.wf atom).definition73RegularContactStateSet epsilon) originalSupport
      (fun b original => H b free original) b parent nonzero)
    (ActualNativeKeptFreeReadback.freeReader R.data R.wf
      (Finset.univ.erase site) d) state parent
    (fun regular => Section92ActualCanonicalPrefixJoint.selected_c_restore_reader R.data R.wf site
      R.full kind shape current.choices.1 epsilon state current.theta.1 regular)

structure CPSAtB.Good {target : MoleculeData} {dimension : ℕ}
    {R : FreeRemainder target} {S : CoSpineBOn R.data R.wf}
    (current : CPSAtB dimension R S)
    (epsilon : ℝ)
    (originalIntegral : (ℝ≥0∞ →
      Definition73AllEdgeRealAssociatedVariables dimension target.incidence → ℝ≥0∞) → ℝ≥0∞)
    (Q : Definition73AllEdgeRealAssociatedVariables dimension target.incidence → ℝ≥0∞)
    (reader : Definition73AllEdgeRealAssociatedVariables dimension target.incidence →
      Definition73AllEdgeRealAssociatedVariables dimension R.data.incidence) : Prop where
  zero : current.Zero
  joint : current.Joint Q reader
  factor : ∀ F, originalIntegral F =
    unweightedB S.2 current.choices R.full dimension epsilon current.theta
      (fun obs => current.lift F obs.1 obs.2)
  mono : ∀ F G, (∀ b original, F b original ≤ G b original) →
    ∀ scalar state, current.lift F scalar state ≤ current.lift G scalar state
  finite_mul : ∀ a : ℝ≥0∞, a ≠ ⊤ → ∀ F scalar state,
    current.lift (fun b original => a * F b original) scalar state =
      a * current.lift F scalar state
  joint_measurable : current.JointMeasurable

private theorem CPSAtB.good_reindex {target : MoleculeData} {dimension : ℕ}
    {R : FreeRemainder target} {S S' : CoSpineBOn R.data R.wf}
    (same : S = S') (current : CPSAtB dimension R S)
    (epsilon : ℝ)
    (originalIntegral : (ℝ≥0∞ →
      Definition73AllEdgeRealAssociatedVariables dimension target.incidence → ℝ≥0∞) → ℝ≥0∞)
    (Q : Definition73AllEdgeRealAssociatedVariables dimension target.incidence → ℝ≥0∞)
    (reader : Definition73AllEdgeRealAssociatedVariables dimension target.incidence →
      Definition73AllEdgeRealAssociatedVariables dimension R.data.incidence)
    (good : current.Good epsilon originalIntegral Q reader) :
    (current.reindexSpine same).Good epsilon originalIntegral Q reader := by
  cases same
  exact good

private theorem CPSAtB.good_undoRemainderCast {target : MoleculeData} {dimension : ℕ}
    {R' R : FreeRemainder target} (same : R' = R)
    (S' : CoSpineBOn R'.data R'.wf)
    (current : CPSAtB dimension R
      (Eq.mp (congrArg (fun R : FreeRemainder target => CoSpineBOn R.data R.wf) same) S'))
    (epsilon : ℝ)
    (originalIntegral : (ℝ≥0∞ →
      Definition73AllEdgeRealAssociatedVariables dimension target.incidence → ℝ≥0∞) → ℝ≥0∞)
    (Q : Definition73AllEdgeRealAssociatedVariables dimension target.incidence → ℝ≥0∞)
    (reader' : Definition73AllEdgeRealAssociatedVariables dimension target.incidence →
      Definition73AllEdgeRealAssociatedVariables dimension R'.data.incidence)
    (reader : Definition73AllEdgeRealAssociatedVariables dimension target.incidence →
      Definition73AllEdgeRealAssociatedVariables dimension R.data.incidence)
    (sameRead : ∀ original, HEq (reader' original) (reader original))
    (good : current.Good epsilon originalIntegral Q reader) :
    (current.undoRemainderCast same S').Good epsilon originalIntegral Q reader' := by
  cases same
  have readers : reader' = reader := funext (fun original => eq_of_heq (sameRead original))
  cases readers
  exact good

/-- The kernel nodes are monotone and commute with finite scalars. -/
private theorem kernel_node_mono_finite {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (K : Kernel X Y) (c : ℝ≥0∞)
    (lift : (ℝ≥0∞ → Z → ℝ≥0∞) → ℝ≥0∞ → Y → ℝ≥0∞)
    (mono : ∀ F G, (∀ b original, F b original ≤ G b original) →
      ∀ scalar state, lift F scalar state ≤ lift G scalar state)
    (finite_mul : ∀ a : ℝ≥0∞, a ≠ ⊤ → ∀ F scalar state,
      lift (fun b original => a * F b original) scalar state = a * lift F scalar state) :
    (∀ F G, (∀ b original, F b original ≤ G b original) →
      ∀ scalar state, c * ∫⁻ parent, lift F scalar parent ∂K state ≤
        c * ∫⁻ parent, lift G scalar parent ∂K state) ∧
    (∀ a : ℝ≥0∞, a ≠ ⊤ → ∀ F scalar state,
      c * ∫⁻ parent, lift (fun b original => a * F b original) scalar parent ∂K state =
        a * (c * ∫⁻ parent, lift F scalar parent ∂K state)) := by
  refine ⟨fun F G dominated scalar state =>
    mul_le_mul_right (lintegral_mono (fun parent => mono F G dominated scalar parent)) _, ?_⟩
  intro a finiteA F scalar state
  calc
    _ = c * ∫⁻ parent, a * lift F scalar parent ∂K state :=
      congrArg (fun value : ℝ≥0∞ => c * value)
        (lintegral_congr (fun parent => finite_mul a finiteA F scalar parent))
    _ = _ := by
      rw [lintegral_const_mul' a (fun parent => lift F scalar parent) finiteA, mul_left_comm]

private theorem CPSAtB.afterKept_good {target : MoleculeData} {dimension : ℕ}
    (R : FreeRemainder target)
    (selection : Finset R.data.incidence.Atom) (step : KeptStep R.data R.wf selection)
    (next : CoSpineBOn (R.peel selection).data (R.peel selection).wf) (epsilon : ℝ)
    (current : CPSAtB dimension R
      ⟨.cut selection next.1 (.leaf _ _), .kept selection step next.1 next.2⟩)
    (originalIntegral : (ℝ≥0∞ →
      Definition73AllEdgeRealAssociatedVariables dimension target.incidence → ℝ≥0∞) → ℝ≥0∞)
    (Q : Definition73AllEdgeRealAssociatedVariables dimension target.incidence → ℝ≥0∞)
    (reader : Definition73AllEdgeRealAssociatedVariables dimension target.incidence →
      Definition73AllEdgeRealAssociatedVariables dimension R.data.incidence)
    (good : current.Good epsilon originalIntegral Q reader) :
    (current.afterKept R selection step next epsilon).Good epsilon originalIntegral Q
      (fun original => ActualNativeKeptFreeReadback.freeReader R.data R.wf selection dimension
        (reader original)) := by
  obtain ⟨mono, finite⟩ := kernel_node_mono_finite (step.kernel R.full dimension epsilon)
    (ENNReal.ofReal (definition73AssociatedEpsilonFactor dimension
      (generalCutOutputData R.data R.wf selection false).incidence epsilon))
    current.lift good.mono good.finite_mul
  exact ⟨CPSAtB.afterKept_zero R selection step next epsilon current good.zero,
    CPSAtB.afterKept_joint R selection step next epsilon current Q reader good.joint,
    fun F => (good.factor F).trans rfl, mono, finite,
    CPSAtB.afterKept_measurable R selection step next epsilon current good.joint_measurable⟩

private theorem CPSAtB.afterThirtyThreeB_good {target : MoleculeData} {dimension : ℕ}
    (R : FreeRemainder target) (selection : Finset R.data.incidence.Atom)
    (leaf : TwoSidedLeaf (generalCutOutputData R.data R.wf selection false)
      (generalCutOutputData_wellFormed R.data R.wf selection false))
    (next : CoSpineBOn (R.peel selection).data (R.peel selection).wf) (epsilon : ℝ)
    (current : CPSAtB dimension R
      ⟨.cut selection next.1 (.leaf _ _), .thirtyThreeB selection leaf next.1 next.2⟩)
    (originalIntegral : (ℝ≥0∞ →
      Definition73AllEdgeRealAssociatedVariables dimension target.incidence → ℝ≥0∞) → ℝ≥0∞)
    (Q : Definition73AllEdgeRealAssociatedVariables dimension target.incidence → ℝ≥0∞)
    (reader : Definition73AllEdgeRealAssociatedVariables dimension target.incidence →
      Definition73AllEdgeRealAssociatedVariables dimension R.data.incidence)
    (good : current.Good epsilon originalIntegral Q reader) :
    (current.afterThirtyThreeB R selection leaf next epsilon).Good epsilon originalIntegral Q
      (fun original => ActualNativeKeptFreeReadback.freeReader R.data R.wf selection dimension
        (reader original)) := by
  obtain ⟨mono, finite⟩ := kernel_node_mono_finite (leaf.stepKernel R.full dimension epsilon)
    (ENNReal.ofReal (definition73AssociatedEpsilonFactor dimension
      (generalCutOutputData R.data R.wf selection false).incidence epsilon))
    current.lift good.mono good.finite_mul
  exact ⟨CPSAtB.afterThirtyThreeB_zero R selection leaf next epsilon current good.zero,
    CPSAtB.afterThirtyThreeB_joint R selection leaf next epsilon current Q reader good.joint,
    fun F => (good.factor F).trans rfl, mono, finite,
    CPSAtB.afterThirtyThreeB_measurable R selection leaf next epsilon current
      good.joint_measurable⟩

private theorem CPSAtB.afterSelectedO_good {target child : MoleculeData} {dimension : ℕ}
    (R : FreeRemainder target) (deletion : ODeletion R.data child)
    (shape : (generalCutOutputData R.data R.wf (Finset.univ.erase deletion.site.atom)
      false).incidence.PieceIsThree Finset.univ Finset.univ)
    (next : CoSpineBOn (R.peel (Finset.univ.erase deletion.site.atom)).data
      (R.peel (Finset.univ.erase deletion.site.atom)).wf) (epsilon : ℝ)
    (current : CPSAtB dimension R
      ⟨.cut (Finset.univ.erase deletion.site.atom) next.1 (.leaf _ _),
        .normalSelect deletion shape next.1 next.2⟩)
    (originalIntegral : (ℝ≥0∞ →
      Definition73AllEdgeRealAssociatedVariables dimension target.incidence → ℝ≥0∞) → ℝ≥0∞)
    (Q : Definition73AllEdgeRealAssociatedVariables dimension target.incidence → ℝ≥0∞)
    (reader : Definition73AllEdgeRealAssociatedVariables dimension target.incidence →
      Definition73AllEdgeRealAssociatedVariables dimension R.data.incidence)
    (good : current.Good epsilon originalIntegral Q reader)
    (originalSupport : ∀ original, Q original ≠ 0 → ∀ atom, reader original ∈
      (canonicalFamily R.wf atom).definition73RegularContactStateSet epsilon) :
    (current.afterSelectedO R deletion shape next epsilon).Good epsilon originalIntegral Q
      (fun original => ActualNativeKeptFreeReadback.freeReader R.data R.wf
        (Finset.univ.erase deletion.site.atom) dimension (reader original)) := by
  refine ⟨CPSAtB.afterSelectedO_zero R deletion shape next epsilon current good.zero,
    CPSAtB.afterSelectedO_joint R deletion shape next epsilon current good.zero Q reader
      good.joint originalSupport, ?_, ?_, ?_,
    CPSAtB.afterSelectedO_measurable R deletion shape next epsilon current good.joint_measurable⟩
  · intro F
    exact (good.factor F).trans rfl
  · intro F G dominated scalar state
    exact good.mono F G dominated _ _
  · intro a finiteA F scalar state
    exact good.finite_mul a finiteA F _ _

private theorem CPSAtB.afterSelectedC_good {d : ℕ} {target : MoleculeData}
    (R : FreeRemainder target) (site : R.data.incidence.Atom)
    (kind : R.data.incidence.atomKind site = .C)
    (shape : (generalCutOutputData R.data R.wf (Finset.univ.erase site) false).incidence.PieceIsThree
      Finset.univ Finset.univ)
    (next : CoSpineBOn (R.peel (Finset.univ.erase site)).data
      (R.peel (Finset.univ.erase site)).wf) (epsilon : ℝ)
    (current : CPSAtB d R
      ⟨.cut (Finset.univ.erase site) next.1 (.leaf _ _),
        .collisionSelect R.wf site kind shape next.1 next.2⟩)
    (originalIntegral : (ℝ≥0∞ →
      Definition73AllEdgeRealAssociatedVariables d target.incidence → ℝ≥0∞) → ℝ≥0∞)
    (Q : Definition73AllEdgeRealAssociatedVariables d target.incidence → ℝ≥0∞)
    (reader : Definition73AllEdgeRealAssociatedVariables d target.incidence →
      Definition73AllEdgeRealAssociatedVariables d R.data.incidence)
    (good : current.Good epsilon originalIntegral Q reader)
    (originalSupport : ∀ original, Q original ≠ 0 → ∀ atom, reader original ∈
      (canonicalFamily R.wf atom).definition73RegularContactStateSet epsilon) :
    (current.afterSelectedC R site kind shape next epsilon).Good epsilon originalIntegral Q
      (fun original => ActualNativeKeptFreeReadback.freeReader R.data R.wf
        (Finset.univ.erase site) d (reader original)) := by
  refine ⟨CPSAtB.afterSelectedC_zero R site kind shape next epsilon current good.zero,
    CPSAtB.afterSelectedC_joint R site kind shape next epsilon current good.zero Q reader
      good.joint originalSupport, ?_, ?_, ?_,
    CPSAtB.afterSelectedC_measurable R site kind shape next epsilon current good.joint_measurable⟩
  · intro F
    exact (good.factor F).trans rfl
  · intro F G dominated scalar state
    exact good.mono F G dominated _ _
  · intro a finiteA F scalar state
    exact good.finite_mul a finiteA F _ _

/-- **One step of this SAME prefix factory**, with the actual node's kept,
`{33B}` or selected certificate. Only the existing after-operators are used;
all branch witnesses come from this node's real classification. -/
def CPSAtB.afterActualNode {d : ℕ} {target : MoleculeData}
    (R : FreeRemainder target)
    (node : PeelNodeB R.data R.wf)
    (next : CoSpineBOn (R.peel node.selection).data (R.peel node.selection).wf)
    (epsilon : ℝ)
    (current : CPSAtB d R
      ⟨.cut node.selection next.1 (.leaf _ _), node.node next.1 next.2⟩)
    (originalIntegral : (ℝ≥0∞ →
      Definition73AllEdgeRealAssociatedVariables d target.incidence → ℝ≥0∞) → ℝ≥0∞)
    (Q : Definition73AllEdgeRealAssociatedVariables d target.incidence → ℝ≥0∞)
    (reader : Definition73AllEdgeRealAssociatedVariables d target.incidence →
      Definition73AllEdgeRealAssociatedVariables d R.data.incidence)
    (good : current.Good epsilon originalIntegral Q reader)
    (nodeCases : ActualPrefixNodeCasesB R.data R.wf node)
    (originalSupport : ∀ original, Q original ≠ 0 → ∀ atom, reader original ∈
      (canonicalFamily R.wf atom).definition73RegularContactStateSet epsilon) :
    {after : CPSAtB d (R.peel node.selection) next //
      after.Good epsilon originalIntegral Q
        (fun original => ActualNativeKeptFreeReadback.freeReader R.data R.wf
          node.selection d (reader original))} := by
  classical
  by_cases kept : ∃ (selection : Finset R.data.incidence.Atom)
      (step : KeptStep R.data R.wf selection),
      node = PeelNodeB.ofKept selection step
  · let selection := Classical.choose kept
    let step : KeptStep R.data R.wf selection :=
      Classical.choose (Classical.choose_spec kept)
    have nodeEq : node = PeelNodeB.ofKept selection step :=
      Classical.choose_spec (Classical.choose_spec kept)
    clear_value step
    clear_value selection
    subst node
    exact ⟨current.afterKept R selection step next epsilon,
      CPSAtB.afterKept_good R selection step next epsilon current originalIntegral Q reader good⟩
  · by_cases thirtyThreeB : ∃ (selection : Finset R.data.incidence.Atom)
        (leaf : TwoSidedLeaf (generalCutOutputData R.data R.wf selection false)
          (generalCutOutputData_wellFormed R.data R.wf selection false)),
        node = ⟨selection, fun free next => .thirtyThreeB selection leaf free next⟩
    · let selection := Classical.choose thirtyThreeB
      let leaf : TwoSidedLeaf (generalCutOutputData R.data R.wf selection false)
          (generalCutOutputData_wellFormed R.data R.wf selection false) :=
        Classical.choose (Classical.choose_spec thirtyThreeB)
      have nodeEq : node = ⟨selection, fun free next => .thirtyThreeB selection leaf free next⟩ :=
        Classical.choose_spec (Classical.choose_spec thirtyThreeB)
      clear_value leaf
      clear_value selection
      subst node
      exact ⟨current.afterThirtyThreeB R selection leaf next epsilon,
        CPSAtB.afterThirtyThreeB_good R selection leaf next epsilon current originalIntegral Q
          reader good⟩
    · by_cases selectedO : ∃ (child : MoleculeData) (deletion : ODeletion R.data child)
          (shape : (generalCutOutputData R.data R.wf
            (Finset.univ.erase deletion.site.atom) false).incidence.PieceIsThree
              Finset.univ Finset.univ),
          node = ⟨Finset.univ.erase deletion.site.atom,
            fun free next => .normalSelect deletion shape free next⟩
      · let child := Classical.choose selectedO
        let deletion : ODeletion R.data child :=
          Classical.choose (Classical.choose_spec selectedO)
        have shape : (generalCutOutputData R.data R.wf
            (Finset.univ.erase deletion.site.atom) false).incidence.PieceIsThree
              Finset.univ Finset.univ :=
          Classical.choose (Classical.choose_spec (Classical.choose_spec selectedO))
        have nodeEq : node = ⟨Finset.univ.erase deletion.site.atom,
            fun free next => .normalSelect deletion shape free next⟩ :=
          Classical.choose_spec (Classical.choose_spec (Classical.choose_spec selectedO))
        clear_value deletion
        clear_value child
        subst node
        exact ⟨current.afterSelectedO R deletion shape next epsilon,
          CPSAtB.afterSelectedO_good R deletion shape next epsilon current originalIntegral Q
            reader good originalSupport⟩
      · have selectedC : ∃ (site : R.data.incidence.Atom)
            (kind : R.data.incidence.atomKind site = .C)
            (shape : (generalCutOutputData R.data R.wf (Finset.univ.erase site)
              false).incidence.PieceIsThree Finset.univ Finset.univ),
            node = ⟨Finset.univ.erase site,
              fun free next => .collisionSelect R.wf site kind shape free next⟩ := by
          rcases nodeCases with candidate | candidate | candidate | candidate
          · exact False.elim (kept candidate)
          · exact False.elim (thirtyThreeB candidate)
          · exact False.elim (selectedO candidate)
          · exact candidate
        let site := Classical.choose selectedC
        have kind : R.data.incidence.atomKind site = .C :=
          Classical.choose (Classical.choose_spec selectedC)
        have shape : (generalCutOutputData R.data R.wf (Finset.univ.erase site)
            false).incidence.PieceIsThree Finset.univ Finset.univ :=
          Classical.choose (Classical.choose_spec (Classical.choose_spec selectedC))
        have nodeEq : node = ⟨Finset.univ.erase site,
            fun free next => .collisionSelect R.wf site kind shape free next⟩ :=
          Classical.choose_spec (Classical.choose_spec (Classical.choose_spec selectedC))
        clear_value site
        subst node
        exact ⟨current.afterSelectedC R site kind shape next epsilon,
          CPSAtB.afterSelectedC_good R site kind shape next epsilon current originalIntegral Q
            reader good originalSupport⟩

variable {d : ℕ} (p : Proposition325Parameters)
  {source : InitialGainMolecule} {family : Family} {constants : Constants}
  {input : QualifiedSourceInput source family d p.epsilon}

private theorem actual_prefix_regularB
    (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (select : ℕ → Bool) (noTwo : source.molecule.data.incidence.NoTwoOvSegments)
    (state : Definition73AllEdgeRealAssociatedVariables d (output.word.target leaf.1).incidence)
    (originalRegular : ∀ atom, state ∈
      (canonicalFamily (output.word.trace leaf.1).target_wellFormed
        atom).definition73RegularContactStateSet p.epsilon) :
    ∀ n, n < (refinePlanB select (outputMolecule output.word leaf)).length →
      ∀ atom, actualBuildPrefixStateB output leaf select noTwo n d state ∈
        (canonicalFamily (actualBuildPrefixFreeRemainderB output leaf select noTwo n).wf
          atom).definition73RegularContactStateSet p.epsilon
  | 0, _ => by
      rw [(actual_build_prefix_zeroB output leaf select noTwo).2 d state]
      exact originalRegular
  | n + 1, bound => by
      obtain ⟨node, sameR, _nodeCases, _spine, readback⟩ :=
        actual_build_prefix_headB output leaf select noTwo n bound
      let R := actualBuildPrefixFreeRemainderB output leaf select noTwo n
      have parentRegular := actual_prefix_regularB output leaf select noTwo state originalRegular
        n (by omega)
      have freeRegular := ActualRawTerminalFreeDescent.freeReader_regularContact R.data R.wf
        node.selection d p.epsilon (actualBuildPrefixStateB output leaf select noTwo n d state)
        (canonicalFamily R.wf) (canonicalFamily (R.peel node.selection).wf) parentRegular
      exact regular_of_remainder_heq sameR
        (actualBuildPrefixStateB output leaf select noTwo (n + 1) d state)
        (ActualNativeKeptFreeReadback.freeReader R.data R.wf node.selection d
          (actualBuildPrefixStateB output leaf select noTwo n d state))
        (readback d state) p.epsilon freeRegular

/-- **The SAME actual extended prefix current** with its original joint and
measurable certificate, chosen recursively through the actual extended
build. Numerical consumers use this value directly. -/
def actualPrefixB
    (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (select : ℕ → Bool) (noTwo : source.molecule.data.incidence.NoTwoOvSegments)
    (choices : ChoicesB (outputCoSpineBCore output leaf select noTwo).2)
    (theta : AnglesB (outputCoSpineBCore output leaf select noTwo).2 d)
    (Q : Definition73AllEdgeRealAssociatedVariables d (output.word.target leaf.1).incidence → ℝ≥0∞)
    (originalSupport : ∀ original, Q original ≠ 0 → ∀ atom, original ∈
      (canonicalFamily (output.word.trace leaf.1).target_wellFormed
        atom).definition73RegularContactStateSet p.epsilon) :
    ∀ n, n < (refinePlanB select (outputMolecule output.word leaf)).length ∨ n = 0 →
      {current : CPSAtB d (actualBuildPrefixFreeRemainderB output leaf select noTwo n)
          (actualBuildPrefixSpineB output leaf select noTwo n)
        // current.Good p.epsilon
          (fun F => unweightedB (outputCoSpineBCore output leaf select noTwo).2 choices
            (targetFullCore output leaf) d p.epsilon theta (fun obs => F obs.1 obs.2)) Q
          (actualBuildPrefixStateB output leaf select noTwo n d)}
  | 0, _ => by
      let current : CPSAtB d (actualBuildPrefixFreeRemainderB output leaf select noTwo 0)
          (actualBuildPrefixSpineB output leaf select noTwo 0) :=
        ⟨choices, theta, fun F scalar state => F scalar state⟩
      refine ⟨current, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩⟩
      · intro scalar state
        rfl
      · intro H scalar state
        rfl
      · intro F
        rfl
      · intro F G dominated scalar state
        exact dominated scalar state
      · intro a finiteA F scalar state
        rfl
      · intro F hF
        exact hF
  | n + 1, bound => by
      have actualBound : n + 1 < (refinePlanB select (outputMolecule output.word leaf)).length :=
        bound.resolve_right (by omega)
      let previous := actualPrefixB output leaf select noTwo choices theta Q originalSupport
        n (Or.inl (by omega))
      let current := previous.1
      have good := previous.2
      let exposed := actual_build_prefix_headB output leaf select noTwo n actualBound
      let node := Classical.choose exposed
      let remainder := Classical.choose_spec exposed
      let sameR := Classical.choose remainder
      have facts := Classical.choose_spec remainder
      have nodeCases := facts.1
      have spineEq := facts.2.1
      have readback := facts.2.2
      let R := actualBuildPrefixFreeRemainderB output leaf select noTwo n
      let next : CoSpineBOn (R.peel node.selection).data (R.peel node.selection).wf :=
        Eq.mp (congrArg (fun R : FreeRemainder (output.word.target leaf.1) =>
            CoSpineBOn R.data R.wf) sameR)
          (actualBuildPrefixSpineB output leaf select noTwo (n + 1))
      let head := current.reindexSpine spineEq
      let originalIntegral := fun F : ℝ≥0∞ →
          Definition73AllEdgeRealAssociatedVariables d (output.word.target leaf.1).incidence →
            ℝ≥0∞ =>
        unweightedB (outputCoSpineBCore output leaf select noTwo).2 choices (targetFullCore output leaf)
          d p.epsilon theta (fun obs => F obs.1 obs.2)
      have headGood : head.Good p.epsilon originalIntegral Q
          (actualBuildPrefixStateB output leaf select noTwo n d) :=
        CPSAtB.good_reindex spineEq current p.epsilon originalIntegral Q _ good
      have prefixSupport : ∀ original, Q original ≠ 0 → ∀ atom,
          actualBuildPrefixStateB output leaf select noTwo n d original ∈
            (canonicalFamily R.wf atom).definition73RegularContactStateSet p.epsilon := by
        intro original nonzero
        exact actual_prefix_regularB p output leaf select noTwo original
          (originalSupport original nonzero) n (by omega)
      let after := CPSAtB.afterActualNode R node next p.epsilon head originalIntegral Q
        (actualBuildPrefixStateB output leaf select noTwo n d) headGood nodeCases prefixSupport
      refine ⟨after.1.undoRemainderCast sameR
        (actualBuildPrefixSpineB output leaf select noTwo (n + 1)), ?_⟩
      exact CPSAtB.good_undoRemainderCast sameR
        (actualBuildPrefixSpineB output leaf select noTwo (n + 1)) after.1 p.epsilon
        originalIntegral Q (actualBuildPrefixStateB output leaf select noTwo (n + 1) d) _
        (readback d) after.2

/-- The existence form of the actual extended prefix current. -/
theorem exists_actual_prefix_liftB
    (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (select : ℕ → Bool) (noTwo : source.molecule.data.incidence.NoTwoOvSegments)
    (choices : ChoicesB (outputCoSpineBCore output leaf select noTwo).2)
    (theta : AnglesB (outputCoSpineBCore output leaf select noTwo).2 d)
    (Q : Definition73AllEdgeRealAssociatedVariables d (output.word.target leaf.1).incidence → ℝ≥0∞)
    (originalSupport : ∀ original, Q original ≠ 0 → ∀ atom, original ∈
      (canonicalFamily (output.word.trace leaf.1).target_wellFormed
        atom).definition73RegularContactStateSet p.epsilon) :
    ∀ n, n < (refinePlanB select (outputMolecule output.word leaf)).length ∨ n = 0 →
      ∃ current : CPSAtB d (actualBuildPrefixFreeRemainderB output leaf select noTwo n)
          (actualBuildPrefixSpineB output leaf select noTwo n),
        current.Good p.epsilon
          (fun F => unweightedB (outputCoSpineBCore output leaf select noTwo).2 choices
            (targetFullCore output leaf) d p.epsilon theta (fun obs => F obs.1 obs.2)) Q
          (actualBuildPrefixStateB output leaf select noTwo n d) := by
  intro n bound
  let packet := actualPrefixB p output leaf select noTwo choices theta Q originalSupport n bound
  exact ⟨packet.1, packet.2⟩

end

end Boltzmann.Estimates.Section92ActualCanonicalPrefixJointB
