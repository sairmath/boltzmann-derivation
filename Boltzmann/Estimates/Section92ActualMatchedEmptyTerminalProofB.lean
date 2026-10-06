module

public import Boltzmann.Estimates.Section92ActualEmptyEndLiftB

/-!
# The terminal integration of the matched empty ends: the integration tools

Locked arXiv:2408.07818v3: Proposition 9.2(3) (the initial-link gain of an
empty end, its partner held fixed, printed p. 77), the fold (9.74)–(9.80) with
the local bounds (9.78)–(9.79) (pp. 88–89) and Definition 9.4(3f) (p. 84).

The terminal integration of the matched empty ends integrates the empty-end
coordinates FIRST, inside the terminal lift of the fold, the empty ends of one
initial-link tree leaves first. This module provides the three measure-theoretic
tools of that integration.

## What is proved

* `LiftKernelB`: the lift of a continuation package is the integral against an
  s-finite kernel. It holds at the zero prefix (`Kernel.deterministic id`), is
  kept by the four node operators (`afterKept_liftKernelB`,
  `afterThirtyThreeB_liftKernelB`: a kernel node composes the kernel;
  `afterSelectedO_liftKernelB`, `afterSelectedC_liftKernelB`: a selected node
  pulls it back along its flux and restoration) and along the casts of the
  actual prefix, hence along the whole actual extended prefix
  (`actual_prefix_liftKernelB`).
* `LiftKernelB.lintegral_lift`: **Tonelli in the lift**: for an s-finite
  measure `μ` and a jointly measurable family `Φ`,
  `∫ dμ(y) lift (Φ y) = lift (∫ dμ(y) Φ y)`.
* `lintegral_pi_forest_le`: a product measure integrates a product over a
  forest (each coordinate coupled at most to its parent coordinate, or to an
  external value at a root) by at most the product of the per-coordinate
  bounds uniform in the parent: the coordinates are integrated leaves first
  (`lmarginal_erase`), a coordinate of minimal rank last.
* `prod_iSup_mul_le`: a bound uniform in the values of independent factors
  bounds the product of their suprema; no factor is divided out.

## Nonclaims

No estimate of the fold is proved here; `MatchedEmptyTerminalWTargetB` is
proved in `Section92ActualMatchedEmptyTerminalProof2B`.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.Section92ActualMatchedEmptyTerminalProofB

open Classical MeasureTheory ProbabilityTheory Boltzmann.Molecule
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MixedFixedRootComposition MixedFixedRootComposition.Blocks
open MixedFixedRootComposition.ThirtyThreeB (CoSpineB CoSpineBOn TwoSidedLeaf ChoicesB AnglesB)
open ActualNativeFreeSpine ActualProfileCutTree Section92ActualWordBuildPrefixB
open Section92ActualOriginalPrefixTransitionReadbackB
open Section92ActualCanonicalPrefixJointB Section92ActualEmptyEndLiftB
open scoped ENNReal BigOperators

noncomputable section

/-! ## The lift is integration against an s-finite kernel -/

section Kernel

variable {T : MoleculeData} {d : ℕ}

/-- **The lift of a continuation package is integration against an s-finite
kernel**: for every jointly measurable integrand `F`,
`lift F scalar state = ∫ F d κ (scalar, state)`. -/
def LiftKernelB {R : FreeRemainder T} {S : CoSpineBOn R.data R.wf}
    (current : CPSAtB d R S) : Prop :=
  ∃ κ : Kernel (ℝ≥0∞ × Definition73AllEdgeRealAssociatedVariables d R.data.incidence)
      (ℝ≥0∞ × Definition73AllEdgeRealAssociatedVariables d T.incidence),
    IsSFiniteKernel κ ∧
    ∀ F : ℝ≥0∞ → Definition73AllEdgeRealAssociatedVariables d T.incidence → ℝ≥0∞,
      Measurable (fun obs : ℝ≥0∞ × Definition73AllEdgeRealAssociatedVariables d T.incidence =>
        F obs.1 obs.2) →
      ∀ scalar state, current.lift F scalar state = ∫⁻ obs, F obs.1 obs.2 ∂κ (scalar, state)

/-- The kernel representation passes along equal remainders and spines. -/
theorem liftKernelB_transport {R R' : FreeRemainder T} {S : CoSpineBOn R.data R.wf}
    {S' : CoSpineBOn R'.data R'.wf} {current : CPSAtB d R S} {current' : CPSAtB d R' S'}
    (sameR : R = R') (sameS : HEq S S') (same : HEq current current')
    (kernel : LiftKernelB current) : LiftKernelB current' := by
  cases sameR
  cases eq_of_heq sameS
  cases eq_of_heq same
  exact kernel

/-- A kernel node: integrating an s-finite kernel representation against an
s-finite kernel at the current state, with a finite constant, is again an
s-finite kernel representation. -/
private theorem kernel_node_representation {X X' Y : Type*} [MeasurableSpace X]
    [MeasurableSpace X'] [MeasurableSpace Y] (K : Kernel X' X) [IsSFiniteKernel K]
    (c : ℝ≥0∞) (finite : c ≠ ⊤) (κ : Kernel (ℝ≥0∞ × X) (ℝ≥0∞ × Y)) [IsSFiniteKernel κ] :
    ∃ κ' : Kernel (ℝ≥0∞ × X') (ℝ≥0∞ × Y), IsSFiniteKernel κ' ∧
      ∀ G : ℝ≥0∞ × Y → ℝ≥0∞, Measurable G → ∀ (scalar : ℝ≥0∞) (x : X'),
        ∫⁻ obs, G obs ∂κ' (scalar, x) =
          c * ∫⁻ parent, ∫⁻ obs, G obs ∂κ (scalar, parent) ∂K x := by
  let K₁ : Kernel (ℝ≥0∞ × X') (ℝ≥0∞ × X) :=
    Kernel.deterministic Prod.fst measurable_fst ×ₖ K.comap Prod.snd measurable_snd
  haveI : IsSFiniteKernel (κ ∘ₖ K₁) := inferInstance
  refine ⟨Kernel.withDensity (κ ∘ₖ K₁) (fun _ _ => c),
    Kernel.IsSFiniteKernel.withDensity _ (fun _ _ => finite), ?_⟩
  intro G hG scalar x
  rw [Kernel.lintegral_withDensity _ measurable_const _ hG, lintegral_const_mul _ hG,
    Kernel.lintegral_comp _ _ _ hG,
    Kernel.lintegral_deterministic_prod measurable_fst _ _ hG.lintegral_kernel,
    Kernel.comap_apply]

theorem afterKept_liftKernelB (R : FreeRemainder T)
    (selection : Finset R.data.incidence.Atom) (step : KeptStep R.data R.wf selection)
    (next : CoSpineBOn (R.peel selection).data (R.peel selection).wf) (epsilon : ℝ)
    (current : CPSAtB d R
      ⟨.cut selection next.1 (.leaf _ _), .kept selection step next.1 next.2⟩)
    (kernel : LiftKernelB current) :
    LiftKernelB (current.afterKept R selection step next epsilon) := by
  obtain ⟨κ, hκ, represent⟩ := kernel
  obtain ⟨κ', hκ', represent'⟩ := kernel_node_representation (step.kernel R.full d epsilon)
    (ENNReal.ofReal (definition73AssociatedEpsilonFactor d
      (generalCutOutputData R.data R.wf selection false).incidence epsilon))
    ENNReal.ofReal_ne_top κ
  refine ⟨κ', hκ', fun F hF scalar state => ?_⟩
  refine Eq.trans ?_ (represent' _ hF scalar state).symm
  show ENNReal.ofReal (definition73AssociatedEpsilonFactor d
        (generalCutOutputData R.data R.wf selection false).incidence epsilon) *
      ∫⁻ parent, current.lift F scalar parent ∂step.kernel R.full d epsilon state = _
  congr 1
  exact lintegral_congr fun parent => represent F hF scalar parent

theorem afterThirtyThreeB_liftKernelB (R : FreeRemainder T)
    (selection : Finset R.data.incidence.Atom)
    (leaf : TwoSidedLeaf (generalCutOutputData R.data R.wf selection false)
      (generalCutOutputData_wellFormed R.data R.wf selection false))
    (next : CoSpineBOn (R.peel selection).data (R.peel selection).wf) (epsilon : ℝ)
    (current : CPSAtB d R
      ⟨.cut selection next.1 (.leaf _ _), .thirtyThreeB selection leaf next.1 next.2⟩)
    (kernel : LiftKernelB current) :
    LiftKernelB (current.afterThirtyThreeB R selection leaf next epsilon) := by
  obtain ⟨κ, hκ, represent⟩ := kernel
  obtain ⟨κ', hκ', represent'⟩ := kernel_node_representation (leaf.stepKernel R.full d epsilon)
    (ENNReal.ofReal (definition73AssociatedEpsilonFactor d
      (generalCutOutputData R.data R.wf selection false).incidence epsilon))
    ENNReal.ofReal_ne_top κ
  refine ⟨κ', hκ', fun F hF scalar state => ?_⟩
  refine Eq.trans ?_ (represent' _ hF scalar state).symm
  show ENNReal.ofReal (definition73AssociatedEpsilonFactor d
        (generalCutOutputData R.data R.wf selection false).incidence epsilon) *
      ∫⁻ parent, current.lift F scalar parent ∂leaf.stepKernel R.full d epsilon state = _
  congr 1
  exact lintegral_congr fun parent => represent F hF scalar parent

theorem afterSelectedO_liftKernelB {child : MoleculeData} (R : FreeRemainder T)
    (deletion : ODeletion R.data child)
    (shape : (generalCutOutputData R.data R.wf (Finset.univ.erase deletion.site.atom)
      false).incidence.PieceIsThree Finset.univ Finset.univ)
    (next : CoSpineBOn (R.peel (Finset.univ.erase deletion.site.atom)).data
      (R.peel (Finset.univ.erase deletion.site.atom)).wf) (epsilon : ℝ)
    (current : CPSAtB d R
      ⟨.cut (Finset.univ.erase deletion.site.atom) next.1 (.leaf _ _),
        .normalSelect deletion shape next.1 next.2⟩)
    (kernel : LiftKernelB current) :
    LiftKernelB (current.afterSelectedO R deletion shape next epsilon) := by
  obtain ⟨κ, hκ, represent⟩ := kernel
  let X := Definition73AllEdgeRealAssociatedVariables d
    (generalCutOutputData R.data R.wf (Finset.univ.erase deletion.site.atom) true).incidence
  have pairMeasurable : Measurable (fun obs : ℝ≥0∞ × X => (obs.2, current.theta.1)) :=
    measurable_snd.prodMk measurable_const
  have fluxMeasurable :=
    (ActualNormalThreeAngularChart.measurable_flux deletion current.choices.1).comp
      pairMeasurable
  have restoreMeasurable :=
    (ActualNormalThreeAngularChart.measurable_restore deletion current.choices.1 epsilon).comp
      pairMeasurable
  refine ⟨κ.comap _ ((fluxMeasurable.mul measurable_fst).prodMk restoreMeasurable),
    inferInstance, fun F hF scalar state => ?_⟩
  rw [Kernel.comap_apply]
  exact represent F hF _ _

theorem afterSelectedC_liftKernelB (R : FreeRemainder T) (site : R.data.incidence.Atom)
    (kind : R.data.incidence.atomKind site = .C)
    (shape : (generalCutOutputData R.data R.wf (Finset.univ.erase site) false).incidence.PieceIsThree
      Finset.univ Finset.univ)
    (next : CoSpineBOn (R.peel (Finset.univ.erase site)).data
      (R.peel (Finset.univ.erase site)).wf) (epsilon : ℝ)
    (current : CPSAtB d R
      ⟨.cut (Finset.univ.erase site) next.1 (.leaf _ _),
        .collisionSelect R.wf site kind shape next.1 next.2⟩)
    (kernel : LiftKernelB current) :
    LiftKernelB (current.afterSelectedC R site kind shape next epsilon) := by
  obtain ⟨κ, hκ, represent⟩ := kernel
  let X := Definition73AllEdgeRealAssociatedVariables d
    (generalCutOutputData R.data R.wf (Finset.univ.erase site) true).incidence
  have pairMeasurable : Measurable (fun obs : ℝ≥0∞ × X => (obs.2, current.theta.1)) :=
    measurable_snd.prodMk measurable_const
  have fluxMeasurable := (ActualNormalCStepAngular.measurable_flux R.data R.wf site R.full kind
    shape current.choices.1).comp pairMeasurable
  have restoreMeasurable := (ActualNormalCStepAngular.measurable_restore R.data R.wf site R.full
    kind shape current.choices.1 epsilon).comp pairMeasurable
  refine ⟨κ.comap _ ((fluxMeasurable.mul measurable_fst).prodMk restoreMeasurable),
    inferInstance, fun F hF scalar state => ?_⟩
  rw [Kernel.comap_apply]
  exact represent F hF _ _

/-- **Tonelli in the lift.** For a package whose lift is integration against an
s-finite kernel, an s-finite measure `μ` and a jointly measurable family `Φ`,
integrating the lifts of `Φ y` against `μ` is lifting the `μ`-integral of
`Φ y`. -/
theorem LiftKernelB.lintegral_lift {R : FreeRemainder T} {S : CoSpineBOn R.data R.wf}
    {current : CPSAtB d R S} (kernel : LiftKernelB current)
    {Y : Type*} [MeasurableSpace Y] (μ : Measure Y) [SFinite μ]
    (Φ : Y → ℝ≥0∞ → Definition73AllEdgeRealAssociatedVariables d T.incidence → ℝ≥0∞)
    (hΦ : Measurable (fun point : Y × (ℝ≥0∞ ×
      Definition73AllEdgeRealAssociatedVariables d T.incidence) =>
        Φ point.1 point.2.1 point.2.2))
    (scalar : ℝ≥0∞) (state : Definition73AllEdgeRealAssociatedVariables d R.data.incidence) :
    ∫⁻ y, current.lift (Φ y) scalar state ∂μ =
      current.lift (fun b original => ∫⁻ y, Φ y b original ∂μ) scalar state := by
  obtain ⟨κ, hκ, represent⟩ := kernel
  have slice : ∀ y, Measurable (fun obs : ℝ≥0∞ ×
      Definition73AllEdgeRealAssociatedVariables d T.incidence => Φ y obs.1 obs.2) := fun y =>
    hΦ.comp (measurable_const.prodMk measurable_id)
  have inner : Measurable (fun obs : ℝ≥0∞ ×
      Definition73AllEdgeRealAssociatedVariables d T.incidence =>
        ∫⁻ y, Φ y obs.1 obs.2 ∂μ) :=
    hΦ.lintegral_prod_left'
  rw [represent _ inner, lintegral_congr fun y => represent (Φ y) (slice y) scalar state]
  exact lintegral_lintegral_swap hΦ.aemeasurable

end Kernel

/-! ## The kernel representation along the actual extended prefix -/

section Prefix

open HardSphere.Proposition97Qualified MixedFixedRootComposition.Reorder.Word

variable {T : MoleculeData} {d : ℕ}

private theorem node_spine_heq (R : FreeRemainder T)
    (node' node : PeelNodeB R.data R.wf) (sameNode : node' = node)
    (next' : CoSpineBOn (R.peel node'.selection).data (R.peel node'.selection).wf)
    (next : CoSpineBOn (R.peel node.selection).data (R.peel node.selection).wf)
    (sameNext : HEq next' next) :
    HEq (⟨.cut node'.selection next'.1 (.leaf _ _), node'.node next'.1 next'.2⟩ :
      CoSpineBOn R.data R.wf)
      (⟨.cut node.selection next.1 (.leaf _ _), node.node next.1 next.2⟩ :
        CoSpineBOn R.data R.wf) := by
  cases sameNode
  cases eq_of_heq sameNext
  exact HEq.rfl

variable (p : Proposition325Parameters)
  {source : InitialGainMolecule} {family : Family} {constants : Constants}
  {input : QualifiedSourceInput source family d p.epsilon}

/-- **Every actual prefix package is integration against an s-finite
kernel.** -/
theorem actual_prefix_liftKernelB (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (select : ℕ → Bool) (noTwo : source.molecule.data.incidence.NoTwoOvSegments)
    (choices : ChoicesB (outputCoSpineBCore output leaf select noTwo).2)
    (theta : AnglesB (outputCoSpineBCore output leaf select noTwo).2 d)
    (Q : Definition73AllEdgeRealAssociatedVariables d (output.word.target leaf.1).incidence → ℝ≥0∞)
    (originalSupport : ∀ original, Q original ≠ 0 → ∀ atom, original ∈
      (canonicalFamily (output.word.trace leaf.1).target_wellFormed
        atom).definition73RegularContactStateSet p.epsilon) :
    ∀ n (bound : n < (refinePlanB select (outputMolecule output.word leaf)).length ∨ n = 0),
      LiftKernelB (actualPrefixB p output leaf select noTwo choices theta Q originalSupport n
        bound).1
  | 0, _ => ⟨Kernel.deterministic id measurable_id, inferInstance,
      fun F hF scalar state =>
        (Kernel.lintegral_deterministic' (a := (scalar, state)) measurable_id hF).symm⟩
  | n + 1, bound => by
      have more : n + 1 < (refinePlanB select (outputMolecule output.word leaf)).length :=
        bound.resolve_right (by omega)
      have previousKernel := actual_prefix_liftKernelB output leaf select noTwo choices theta Q
        originalSupport n (Or.inl (by omega))
      let actualRun := actualPrefixB p output leaf select noTwo choices theta Q originalSupport
      let previous := actualRun n (Or.inl (by omega))
      let R := actualBuildPrefixFreeRemainderB output leaf select noTwo n
      let exposed := actual_build_prefix_headB output leaf select noTwo n more
      let node := Classical.choose exposed
      let remainder := Classical.choose_spec exposed
      let sameR := Classical.choose remainder
      let facts := Classical.choose_spec remainder
      let next : CoSpineBOn (R.peel node.selection).data (R.peel node.selection).wf :=
        Eq.mp (congrArg (fun R : FreeRemainder (output.word.target leaf.1) =>
          CoSpineBOn R.data R.wf) sameR)
            (actualBuildPrefixSpineB output leaf select noTwo (n + 1))
      let head := previous.1.reindexSpine facts.2.1
      have nodeRead := actual_prefix_step_readbackB p output leaf select noTwo choices theta Q
        originalSupport n more
      change ActualPrefixNodeCasesB R.data R.wf node ∧
        HEq next (actualBuildPrefixSpineB output leaf select noTwo (n + 1)) ∧
        HEq head previous.1 ∧ _ ∧
        AfterActualNodeReadbackB R node next p.epsilon head
          (actualRun (n + 1) (Or.inl more)).1 at nodeRead
      obtain ⟨-, nextSpine, headPrevious, -, readback⟩ := nodeRead
      have headSpine : HEq (actualBuildPrefixSpineB output leaf select noTwo n)
          (⟨.cut node.selection next.1 (.leaf _ _), node.node next.1 next.2⟩ :
            CoSpineBOn R.data R.wf) := heq_of_eq facts.2.1
      have headKernel : LiftKernelB head :=
        liftKernelB_transport rfl headSpine headPrevious.symm previousKernel
      unfold AfterActualNodeReadbackB at readback
      rcases readback with kept | thirtyThreeB | selectedO | selectedC
      · rcases kept with ⟨certificate, nodeEq, next', head', nextRead, headRead, afterRead⟩
        let selection := Classical.choose certificate
        let step : KeptStep R.data R.wf selection :=
          Classical.choose (Classical.choose_spec certificate)
        change node = PeelNodeB.ofKept selection step at nodeEq
        have spineRead := node_spine_heq R _ node nodeEq.symm next' next nextRead
        have remainderEq : R.peel _ = actualBuildPrefixFreeRemainderB output leaf select noTwo
            (n + 1) :=
          (congrArg (fun n : PeelNodeB R.data R.wf => R.peel n.selection) nodeEq).symm.trans
            sameR.symm
        exact liftKernelB_transport remainderEq (nextRead.trans nextSpine) afterRead.symm
          (afterKept_liftKernelB R selection step next' p.epsilon head'
            (liftKernelB_transport rfl spineRead.symm headRead.symm headKernel))
      · rcases thirtyThreeB with
          ⟨-, certificate, nodeEq, next', head', nextRead, headRead, afterRead⟩
        let selection := Classical.choose certificate
        let leaf33 : TwoSidedLeaf (generalCutOutputData R.data R.wf selection false)
            (generalCutOutputData_wellFormed R.data R.wf selection false) :=
          Classical.choose (Classical.choose_spec certificate)
        change node = ⟨selection, fun free next => .thirtyThreeB selection leaf33 free next⟩
          at nodeEq
        have spineRead := node_spine_heq R _ node nodeEq.symm next' next nextRead
        have remainderEq : R.peel _ = actualBuildPrefixFreeRemainderB output leaf select noTwo
            (n + 1) :=
          (congrArg (fun n : PeelNodeB R.data R.wf => R.peel n.selection) nodeEq).symm.trans
            sameR.symm
        exact liftKernelB_transport remainderEq (nextRead.trans nextSpine) afterRead.symm
          (afterThirtyThreeB_liftKernelB R selection leaf33 next' p.epsilon head'
            (liftKernelB_transport rfl spineRead.symm headRead.symm headKernel))
      · rcases selectedO with
          ⟨-, -, certificate, nodeEq, next', head', nextRead, headRead, afterRead⟩
        let child := Classical.choose certificate
        let deletion : ODeletion R.data child := Classical.choose (Classical.choose_spec certificate)
        let shape : (generalCutOutputData R.data R.wf (Finset.univ.erase deletion.site.atom)
            false).incidence.PieceIsThree Finset.univ Finset.univ :=
          Classical.choose (Classical.choose_spec (Classical.choose_spec certificate))
        change node = ⟨Finset.univ.erase deletion.site.atom,
          fun free tail => .normalSelect deletion shape free tail⟩ at nodeEq
        have spineRead := node_spine_heq R _ node nodeEq.symm next' next nextRead
        have remainderEq : R.peel _ = actualBuildPrefixFreeRemainderB output leaf select noTwo
            (n + 1) :=
          (congrArg (fun n : PeelNodeB R.data R.wf => R.peel n.selection) nodeEq).symm.trans
            sameR.symm
        exact liftKernelB_transport remainderEq (nextRead.trans nextSpine) afterRead.symm
          (afterSelectedO_liftKernelB R deletion shape next' p.epsilon head'
            (liftKernelB_transport rfl spineRead.symm headRead.symm headKernel))
      · rcases selectedC with
          ⟨-, -, -, certificate, nodeEq, next', head', nextRead, headRead, afterRead⟩
        let site := Classical.choose certificate
        let kind : R.data.incidence.atomKind site = .C :=
          Classical.choose (Classical.choose_spec certificate)
        let shape : (generalCutOutputData R.data R.wf (Finset.univ.erase site)
            false).incidence.PieceIsThree Finset.univ Finset.univ :=
          Classical.choose (Classical.choose_spec (Classical.choose_spec certificate))
        change node = ⟨Finset.univ.erase site,
          fun free tail => .collisionSelect R.wf site kind shape free tail⟩ at nodeEq
        have spineRead := node_spine_heq R _ node nodeEq.symm next' next nextRead
        have remainderEq : R.peel _ = actualBuildPrefixFreeRemainderB output leaf select noTwo
            (n + 1) :=
          (congrArg (fun n : PeelNodeB R.data R.wf => R.peel n.selection) nodeEq).symm.trans
            sameR.symm
        exact liftKernelB_transport remainderEq (nextRead.trans nextSpine) afterRead.symm
          (afterSelectedC_liftKernelB R site kind shape next' p.epsilon head'
            (liftKernelB_transport rfl spineRead.symm headRead.symm headKernel))

end Prefix

/-! ## A product over a forest against a product measure -/

section Forest

variable {ι : Type*} {X : Type*}

/-- The value at the parent coordinate of `i`, or the external value `y i`
when `i` has no parent coordinate. -/
def parentValueB (par : ι → Option ι) (y : ι → X) (x : ι → X) (i : ι) : X :=
  (par i).elim (y i) x

theorem measurable_parentValueB [MeasurableSpace X] (par : ι → Option ι) (y : ι → X) (i : ι) :
    Measurable (fun x : ι → X => parentValueB par y x i) := by
  unfold parentValueB
  cases par i with
  | none => exact measurable_const
  | some j => exact measurable_pi_apply j

/-- Changing a coordinate that is not the parent of `i` keeps the parent value
of `i`. -/
theorem parentValueB_update [DecidableEq ι] (par : ι → Option ι) (y : ι → X) (x : ι → X) (i k : ι) (z : X)
    (notParent : ∀ j, par i = some j → j ≠ k) :
    parentValueB par y (Function.update x k z) i = parentValueB par y x i := by
  unfold parentValueB
  cases hi : par i with
  | none => rfl
  | some j =>
      exact Function.update_of_ne (notParent j hi) z x

/-- **A product over a forest against a product measure.** Each coordinate
`i` carries a factor `h i (x i) w` of its own value and of the value `w` at
its parent coordinate (`par i = some j`), or at an external point `y i`
(`par i = none`); the parent has smaller rank. If every factor integrates to
at most `c i` uniformly in `w`, the integral of the product is at most
`∏ c i`: the coordinates are integrated leaves first. -/
theorem lintegral_pi_forest_le [Fintype ι] [DecidableEq ι] [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ] (rank : ι → ℕ)
    (par : ι → Option ι) (hpar : ∀ i j, par i = some j → rank j < rank i)
    (h : ι → X → X → ℝ≥0∞) (hh : ∀ i, Measurable (Function.uncurry (h i)))
    (y : ι → X) (c : ι → ℝ≥0∞) (hc : ∀ i w, ∫⁻ z, h i z w ∂μ ≤ c i) :
    ∫⁻ x, ∏ i, h i (x i) (parentValueB par y x i) ∂(Measure.pi fun _ => μ) ≤ ∏ i, c i := by
  let F : (ι → X) → ℝ≥0∞ := fun x => ∏ i, h i (x i) (parentValueB par y x i)
  have hF : Measurable F := Finset.measurable_prod _ fun i _ =>
    (hh i).comp ((measurable_pi_apply i).prodMk (measurable_parentValueB par y i))
  have slice : ∀ i w, Measurable (fun z => h i z w) := fun i w =>
    (hh i).comp (measurable_id.prodMk measurable_const)
  have key : ∀ s : Finset ι, (∀ i j, par j = some i → i ∈ s → j ∈ s) →
      ∀ x, (∫⋯∫⁻_s, F ∂fun _ => μ) x ≤
        (∏ i ∈ s, c i) * ∏ i ∈ sᶜ, h i (x i) (parentValueB par y x i) := by
    intro s
    induction s using Finset.strongInduction with
    | H s ih =>
        intro closed x
        rcases s.eq_empty_or_nonempty with empty | nonempty
        · subst empty
          refine le_of_eq ?_
          rw [lmarginal_empty, Finset.prod_empty, one_mul, Finset.compl_empty]
        · obtain ⟨k, hk, minimal⟩ := s.exists_min_image rank nonempty
          have closed' : ∀ i j, par j = some i → i ∈ s.erase k → j ∈ s.erase k := by
            intro i j hij hi
            refine Finset.mem_erase.mpr ⟨?_, closed i j hij (Finset.mem_of_mem_erase hi)⟩
            intro same
            rw [same] at hij
            have lower := hpar k i hij
            have least := minimal i (Finset.mem_of_mem_erase hi)
            omega
          have rootward : ∀ j, par k = some j → j ≠ k := by
            intro j hj same
            have lower := hpar k j hj
            rw [same] at lower
            exact lt_irrefl _ lower
          have ihk := ih (s.erase k) (Finset.erase_ssubset hk) closed'
          have restEq : ∀ xk : X, ∏ i ∈ (s.erase k)ᶜ,
              h i (Function.update x k xk i) (parentValueB par y (Function.update x k xk) i) =
                h k xk (parentValueB par y x k) *
                  ∏ i ∈ sᶜ, h i (x i) (parentValueB par y x i) := by
            intro xk
            rw [Finset.compl_erase, Finset.prod_insert (fun member =>
              (Finset.mem_compl.mp member) hk), Function.update_self,
              parentValueB_update par y x k k xk rootward]
            congr 1
            refine Finset.prod_congr rfl fun i hi => ?_
            have ne : i ≠ k := fun same => (Finset.mem_compl.mp hi) (same ▸ hk)
            have notParent : ∀ j, par i = some j → j ≠ k := by
              intro j hij same
              exact (Finset.mem_compl.mp hi) (closed k i (same ▸ hij) hk)
            rw [Function.update_of_ne ne, parentValueB_update par y x i k xk notParent]
          rw [lmarginal_erase F hF hk x]
          calc ∫⁻ xk, (∫⋯∫⁻_(s.erase k), F ∂fun _ => μ) (Function.update x k xk) ∂μ
              ≤ ∫⁻ xk, (∏ i ∈ s.erase k, c i) * (h k xk (parentValueB par y x k) *
                  ∏ i ∈ sᶜ, h i (x i) (parentValueB par y x i)) ∂μ := by
                refine lintegral_mono fun xk => (ihk _).trans_eq ?_
                rw [restEq xk]
            _ = (∏ i ∈ s.erase k, c i) * ((∫⁻ xk, h k xk (parentValueB par y x k) ∂μ) *
                  ∏ i ∈ sᶜ, h i (x i) (parentValueB par y x i)) := by
                rw [lintegral_const_mul _ ((slice k _).mul_const _),
                  lintegral_mul_const _ (slice k _)]
            _ ≤ (∏ i ∈ s.erase k, c i) * (c k *
                  ∏ i ∈ sᶜ, h i (x i) (parentValueB par y x i)) :=
                mul_le_mul' le_rfl (mul_le_mul' (hc k _) le_rfl)
            _ = (∏ i ∈ s, c i) * ∏ i ∈ sᶜ, h i (x i) (parentValueB par y x i) := by
                rw [← Finset.mul_prod_erase s c hk]
                ring
  have total := key Finset.univ (fun _ _ _ _ => Finset.mem_univ _) y
  rw [Finset.compl_univ, Finset.prod_empty, mul_one] at total
  rw [lintegral_eq_lmarginal_univ y]
  exact total

end Forest

/-! ## Suprema of independent factors -/

/-- **A bound uniform in the values of independent factors bounds the product
of their suprema** (no factor is divided out). -/
theorem prod_iSup_mul_le {ι Z : Type*} [DecidableEq ι] [Nonempty Z] (E : Finset ι)
    (g : ι → Z → ℝ≥0∞) (C : ℝ≥0∞) :
    ∀ X : ℝ≥0∞, (∀ ζ : ι → Z, (∏ e ∈ E, g e (ζ e)) * X ≤ C) →
      (∏ e ∈ E, ⨆ z, g e z) * X ≤ C := by
  induction E using Finset.induction_on with
  | empty =>
      intro X bound
      have := bound (fun _ => Classical.arbitrary Z)
      simpa only [Finset.prod_empty] using this
  | insert a E notMem ih =>
      intro X bound
      rw [Finset.prod_insert notMem, mul_comm (⨆ z, g a z), mul_assoc]
      refine ih ((⨆ z, g a z) * X) fun ζ => ?_
      rw [ENNReal.iSup_mul, ENNReal.mul_iSup]
      refine iSup_le fun z => ?_
      have read := bound (Function.update ζ a z)
      rw [Finset.prod_insert notMem, Function.update_self] at read
      have rest : ∏ e ∈ E, g e (Function.update ζ a z e) = ∏ e ∈ E, g e (ζ e) :=
        Finset.prod_congr rfl fun e he => by
          rw [Function.update_of_ne (fun (same : e = a) => notMem (same ▸ he))]
      rw [rest] at read
      calc (∏ e ∈ E, g e (ζ e)) * (g a z * X) = g a z * (∏ e ∈ E, g e (ζ e)) * X := by ring
        _ ≤ C := read

end

end Boltzmann.Estimates.Section92ActualMatchedEmptyTerminalProofB
