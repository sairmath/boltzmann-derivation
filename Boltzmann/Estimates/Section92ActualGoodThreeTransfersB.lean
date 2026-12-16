module

public import Boltzmann.Estimates.Section92ActualPrefixBlockReaderB
public import Boltzmann.Estimates.Section92ActualGoodThreeEventParent

/-!
# Event transfers of kept `{3}` nodes of the extended fold, and the good `{3}` branches

Locked arXiv:2408.07818v3: Definition 9.4(3a), (9.46) (printed pp. 83–84);
Propositions 9.1(2), 9.2(1) (pp. 75–78); the fold (9.74)–(9.80) with the local
bounds (9.78) (pp. 88–89).

* `kept_c_event_inventory_at_costB`, `kept_o_event_inventory_at_costB`: a
  kept normal C, resp. normal O, `{3}` node of the extended fold whose current
  is supported in a parent event `E` and a clock window `(a, b)` transfers with
  any uniform bound of the event chart mass (`canonicalEventMass`,
  `normalThreeEventMass` of `Section92ActualThirtyThreeAFoldEvent(O)`). The
  published event steps are applied to the stand-in head of the node
  (`standKept`), as in `Section92ActualEventTransfersB`.
* `actual_prefix_kept_three_event_transferB`: the same at the actual node of
  the extended prefix, for an event supported by the prefix lift.
* `prefix_portsCompleteB`, `prefix_serialFaithfulB`: every target port at an
  atom of a prefix remainder is a port of the remainder, and seriality is read
  faithfully; `prefix_port_phaseB`: on the support of the prefix lift, the
  phase of the parent at a port is the phase of a restriction state at the
  target port.
* `goodThree_pair_transferB`: a good `{3}` through an end pair of Definition
  9.4(3a)(ii)–(iii) with `VelocitiesNear` or `PositionsNear`: the node
  transfers with the good `{3}` rate `goodThreeRateB` (the end pair of the
  target is transported to the two ports of the node's parent; the event mass
  bounds are `canonicalEventMass_velocityPair_le` etc. of
  `Section92ActualGoodThreeEventParent`).

Nonclaims: the initial-link branches and the external position branch of
(3a)(i) are not treated here; no rate.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.Section92ActualGoodThreeTransfersB

open Classical MeasureTheory ProbabilityTheory Boltzmann.Molecule Boltzmann.HardSphere
open Boltzmann.Statistical Kinetic Proposition97Qualified BlueprintActualCoveredNativeLayerRecursion
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents ActualNativeFreeSpine
open MixedFixedRootComposition MixedFixedRootComposition.Blocks
open MixedFixedRootComposition.Reorder MixedFixedRootComposition.Reorder.Word
open MixedFixedRootComposition.ThirtyThreeB (CoSpineB CoSpineBOn TwoSidedLeaf ChoicesB AnglesB
  OrientationsB)
open Section92ActualWordBuildPrefixB Section92ActualCanonicalPrefixJointB
open Section92ActualCanonicalPrefixJointB2 Section92ActualOriginalPrefixTransitionReadbackB
open Section92ActualCanonicalNodeStepsB Section92ActualCanonicalCThreeNativeEventB
open Section92ActualEventFoldB Section92ActualEventTransfersB
open Section92ActualPrefixRestrictionSupportB Section92ActualPrefixBlockReaderB
open Section92ActualThirtyThreeAFoldEvent Section92ActualThirtyThreeAFoldEventO
open Section92ActualGoodThreeEventVolume Section92ActualGoodThreeEventParent
open scoped ENNReal

noncomputable section

/-! ## Kept `{3}` steps with a parent event -/

section EventSteps

variable {target : MoleculeData} {dimension : ℕ}

private theorem left_nonzero {x w : ℝ≥0∞} (nonzero : x * w ≠ 0) : x ≠ 0 :=
  fun zero => nonzero (by rw [zero, zero_mul])

/-- **A kept normal C `{3}` node with a parent event.** If the current is
supported in the event `E` and the clock window `(a, b)` of the site, the
node transfers with any uniform bound `cost` of the event chart mass. -/
theorem kept_c_event_inventory_at_costB (R : FreeRemainder target)
    (site : R.data.incidence.Atom) (kind : R.data.incidence.atomKind site = .C)
    (shape : (generalCutOutputData R.data R.wf (Finset.univ.erase site) false).incidence.PieceIsThree
      Finset.univ Finset.univ)
    (geometry : ActualMixedNormalAngularPrefix.CGeometry R.data site)
    (next : CoSpineBOn (R.peel (Finset.univ.erase site)).data
      (R.peel (Finset.univ.erase site)).wf)
    (current : CPSAtB dimension R
      ⟨.cut (Finset.univ.erase site) next.1 (.leaf _ _),
        .kept (Finset.univ.erase site) (.normalC site kind shape geometry) next.1 next.2⟩)
    (positiveDimension : 0 < dimension) (epsilon gamma : ℝ)
    (positive : 0 < epsilon) (gammaPositive : 0 < gamma)
    (G : Definition73AllEdgeRealAssociatedVariables dimension target.incidence → ℝ≥0∞)
    (measurableG : Measurable G) (measurableCurrent : current.JointMeasurable)
    (supported : ∀ scalar parent, current.lift (fun _ original => G original) scalar parent ≠ 0 →
      ∀ atom, parent ∈ (canonicalFamily R.wf atom).definition73RegularContactStateSet epsilon)
    (a b : ℝ)
    (clock : ∀ scalar parent, current.lift (fun _ original => G original) scalar parent ≠ 0 →
      parent.2 site ∈ Set.Ioo a b)
    (E : Set (Definition73AllEdgeRealAssociatedVariables dimension R.data.incidence))
    (measurableE : MeasurableSet E)
    (event : ∀ scalar parent, current.lift (fun _ original => G original) scalar parent ≠ 0 →
      parent ∈ E)
    (cost : ℝ≥0∞) (finiteCost : cost ≠ ⊤)
    (mass : ∀ free, canonicalEventMass R.data R.wf site R.full kind shape geometry epsilon free E
      gamma a b ≤ cost)
    (C : ℝ≥0∞) (previous : GaussianInventoryAtB current gamma G C) :
    GaussianInventoryAtB (current.afterKept R (Finset.univ.erase site)
        (.normalC site kind shape geometry) next epsilon) gamma G (cost * C) := by
  refine ⟨ENNReal.mul_ne_top finiteCost previous.1, ?_⟩
  intro scalar state
  let S := Finset.univ.erase site
  let step : KeptStep R.data R.wf S := .normalC site kind shape geometry
  let stand := standKept R S step next current
  have standMeasurable := standKept_jointMeasurable R S step next current measurableCurrent
  have standPrevious := standKept_previous R S step next current epsilon gamma C G
    supported previous.2
  have estimate := normal_c_kept_gaussian_inventory_event_step R site kind shape geometry
    (leafTail R S) stand positiveDimension epsilon gamma a b positive gammaPositive C previous.1 G
    measurableG standMeasurable
    (fun scalar parent nonzero => supported scalar parent (left_nonzero nonzero))
    standPrevious (fun scalar parent nonzero => clock scalar parent (left_nonzero nonzero))
    E measurableE (fun scalar parent nonzero => event scalar parent (left_nonzero nonzero))
    scalar state
  apply stand_readback R S next state
  rw [← standKept_after_lift R S step next current epsilon]
  refine estimate.1.trans ?_
  exact ENNReal.div_le_div_right (mul_le_mul' (mul_le_mul' (mass state) le_rfl) le_rfl) _

/-- **A kept normal O `{3}` node with a parent event**, as
`kept_c_event_inventory_at_costB`. -/
theorem kept_o_event_inventory_at_costB (R : FreeRemainder target) {child : MoleculeData}
    (deletion : ODeletion R.data child)
    (shape : (generalCutOutputData R.data R.wf (Finset.univ.erase deletion.site.atom)
      false).incidence.PieceIsThree Finset.univ Finset.univ)
    (next : CoSpineBOn (R.peel (Finset.univ.erase deletion.site.atom)).data
      (R.peel (Finset.univ.erase deletion.site.atom)).wf)
    (current : CPSAtB dimension R
      ⟨.cut (Finset.univ.erase deletion.site.atom) next.1 (.leaf _ _),
        .kept (Finset.univ.erase deletion.site.atom) (.normalThree deletion shape) next.1 next.2⟩)
    (positiveDimension : 0 < dimension) (epsilon gamma : ℝ)
    (positive : 0 < epsilon) (gammaPositive : 0 < gamma)
    (G : Definition73AllEdgeRealAssociatedVariables dimension target.incidence → ℝ≥0∞)
    (measurableG : Measurable G) (measurableCurrent : current.JointMeasurable)
    (supported : ∀ scalar parent, current.lift (fun _ original => G original) scalar parent ≠ 0 →
      ∀ atom, parent ∈ (canonicalFamily R.wf atom).definition73RegularContactStateSet epsilon)
    (a b : ℝ)
    (clock : ∀ scalar parent, current.lift (fun _ original => G original) scalar parent ≠ 0 →
      parent.2 deletion.site.atom ∈ Set.Ioo a b)
    (E : Set (Definition73AllEdgeRealAssociatedVariables dimension R.data.incidence))
    (measurableE : MeasurableSet E)
    (event : ∀ scalar parent, current.lift (fun _ original => G original) scalar parent ≠ 0 →
      parent ∈ E)
    (cost : ℝ≥0∞) (finiteCost : cost ≠ ⊤)
    (mass : ∀ free, normalThreeEventMass deletion R.full shape epsilon free E gamma a b ≤ cost)
    (C : ℝ≥0∞) (previous : GaussianInventoryAtB current gamma G C) :
    GaussianInventoryAtB (current.afterKept R (Finset.univ.erase deletion.site.atom)
        (.normalThree deletion shape) next epsilon) gamma G (cost * C) := by
  refine ⟨ENNReal.mul_ne_top finiteCost previous.1, ?_⟩
  intro scalar state
  let S := Finset.univ.erase deletion.site.atom
  let step : KeptStep R.data R.wf S := .normalThree deletion shape
  let stand := standKept R S step next current
  have standMeasurable := standKept_jointMeasurable R S step next current measurableCurrent
  have standPrevious := standKept_previous R S step next current epsilon gamma C G
    supported previous.2
  have estimate := normal_o_three_kept_gaussian_inventory_event_step R deletion shape
    (leafTail R S) stand positiveDimension epsilon gamma a b positive gammaPositive C previous.1 G
    measurableG standMeasurable
    (fun scalar parent nonzero => supported scalar parent (left_nonzero nonzero))
    standPrevious (fun scalar parent nonzero => clock scalar parent (left_nonzero nonzero))
    E measurableE (fun scalar parent nonzero => event scalar parent (left_nonzero nonzero))
    scalar state
  apply stand_readback R S next state
  rw [← standKept_after_lift R S step next current epsilon]
  refine estimate.1.trans ?_
  exact ENNReal.div_le_div_right (mul_le_mul' (mul_le_mul' (mass state) le_rfl) le_rfl) _

/-- **One actual kept `{3}` node with a parent event**, read from the actual
chosen operation: the event mass bound is required for the C step and for the
O step of the node. -/
theorem kept_three_event_node_inventoryB (R : FreeRemainder target)
    (node : PeelNodeB R.data R.wf)
    (next : CoSpineBOn (R.peel node.selection).data (R.peel node.selection).wf)
    (current : CPSAtB dimension R
      ⟨.cut node.selection next.1 (.leaf _ _), node.node next.1 next.2⟩)
    {afterR : FreeRemainder target} {afterSpine : CoSpineBOn afterR.data afterR.wf}
    (after : CPSAtB dimension afterR afterSpine)
    (sameR : afterR = R.peel node.selection) (sameNext : HEq next afterSpine)
    (site : R.data.incidence.Atom) (kept : KeptThreeNodeAt node site)
    (positiveDimension : 0 < dimension) (epsilon gamma : ℝ)
    (positive : 0 < epsilon) (gammaPositive : 0 < gamma)
    (G : Definition73AllEdgeRealAssociatedVariables dimension target.incidence → ℝ≥0∞)
    (measurableG : Measurable G) (measurableCurrent : current.JointMeasurable)
    (supported : ∀ scalar parent, current.lift (fun _ original => G original) scalar parent ≠ 0 →
      ∀ atom, parent ∈ (canonicalFamily R.wf atom).definition73RegularContactStateSet epsilon)
    (a b : ℝ)
    (E : Set (Definition73AllEdgeRealAssociatedVariables dimension R.data.incidence))
    (measurableE : MeasurableSet E)
    (support : ∀ scalar parent, current.lift (fun _ original => G original) scalar parent ≠ 0 →
      parent.2 site ∈ Set.Ioo a b ∧ parent ∈ E)
    (cost : ℝ≥0∞) (finiteCost : cost ≠ ⊤)
    (massC : ∀ (kind : R.data.incidence.atomKind site = .C)
      (shape : (generalCutOutputData R.data R.wf (Finset.univ.erase site) false).incidence.PieceIsThree
        Finset.univ Finset.univ)
      (geometry : ActualMixedNormalAngularPrefix.CGeometry R.data site),
      node = PeelNodeB.ofKept (Finset.univ.erase site) (.normalC site kind shape geometry) →
      ∀ free, canonicalEventMass R.data R.wf site R.full kind shape geometry epsilon free E
        gamma a b ≤ cost)
    (massO : ∀ (child : MoleculeData) (deletion : ODeletion R.data child)
      (shape : (generalCutOutputData R.data R.wf (Finset.univ.erase deletion.site.atom)
        false).incidence.PieceIsThree Finset.univ Finset.univ),
      deletion.site.atom = site →
      node = PeelNodeB.ofKept (Finset.univ.erase deletion.site.atom)
        (.normalThree deletion shape) →
      ∀ free, normalThreeEventMass deletion R.full shape epsilon free E gamma a b ≤ cost)
    (C : ℝ≥0∞) (previous : GaussianInventoryAtB current gamma G C)
    (readback : AfterActualNodeReadbackB R node next epsilon current after) :
    GaussianInventoryAtB after gamma G (cost * C) := by
  rcases kept with ⟨kind, shape, geometry, nodeEq⟩ | ⟨child, deletion, shape, sameSite, nodeEq⟩
  · have massBound := massC kind shape geometry nodeEq
    subst nodeEq
    have bound := kept_c_event_inventory_at_costB R site kind shape geometry next current
      positiveDimension epsilon gamma positive gammaPositive G measurableG measurableCurrent
      supported a b (fun scalar parent nonzero => (support scalar parent nonzero).1) E
      measurableE (fun scalar parent nonzero => (support scalar parent nonzero).2) cost
      finiteCost massBound C previous
    have afterRead := kept_after_heq_of_readbackB R _ _ next current after epsilon readback
    exact gaussian_inventory_at_transportB sameR.symm sameNext afterRead.symm gamma G _ bound
  · have massBound := massO child deletion shape sameSite nodeEq
    subst sameSite
    subst nodeEq
    have bound := kept_o_event_inventory_at_costB R deletion shape next current
      positiveDimension epsilon gamma positive gammaPositive G measurableG measurableCurrent
      supported a b (fun scalar parent nonzero => (support scalar parent nonzero).1) E
      measurableE (fun scalar parent nonzero => (support scalar parent nonzero).2) cost
      finiteCost massBound C previous
    have afterRead := kept_after_heq_of_readbackB R _ _ next current after epsilon readback
    exact gaussian_inventory_at_transportB sameR.symm sameNext afterRead.symm gamma G _ bound

end EventSteps

/-! ## The event transfer at the actual prefix -/

section PrefixEvent

variable {d : ℕ} (p : Proposition325Parameters) (hd : 2 ≤ d)
  (two : ∀ k, 1 ≤ k → k ≤ p.L → 2 ≤ p.Lambda k)
  (f0 : OneParticleProbabilityDensity d) (finite : ∀ phase, f0 phase ≠ ⊤)
  {source : InitialGainMolecule} {family : Family} {constants : Constants}
  {input : QualifiedSourceInput source family d p.epsilon}

/-- **A node transfer is monotone in its cost.** -/
theorem PrefixNodeTransferB.mono
    {output : PerLeafCore constants input} {leaf : Leaf output.word}
    {select : ℕ → Bool} {noTwo : source.molecule.data.incidence.NoTwoOvSegments}
    {choices : ChoicesB (outputCoSpineBCore output leaf select noTwo).2}
    {orientations : OrientationsB (outputCoSpineBCore output leaf select noTwo).2}
    {schedule : source.molecule.data.incidence.Definition73AtomLinearization}
    {theta : AnglesB (outputCoSpineBCore output leaf select noTwo).2 d}
    {beta Bq gamma : ℝ} {q : TimeDependentDensity d} {ell : ℕ}
    {before : ActualCoveredProposition61Before p hd two f0 finite beta q ell}
    {highest : source.molecule.data.layers.bounds.ellHi ≤ ell}
    {alpha : source.molecule.data.incidence.BottomEnd → (Fin d → ℤ)} {Cv : ℝ}
    {n : ℕ} {more : n + 1 < (refinePlanB select (outputMolecule output.word leaf)).length}
    {c c' : ℝ≥0∞}
    (transfer : PrefixNodeTransferB p hd two f0 finite output leaf select noTwo choices
      orientations schedule theta beta Bq gamma q ell before highest alpha Cv n more c)
    (le : c ≤ c') (finite' : c' ≠ ⊤) :
    PrefixNodeTransferB p hd two f0 finite output leaf select noTwo choices orientations
      schedule theta beta Bq gamma q ell before highest alpha Cv n more c' := by
  intro C previous
  have bound := transfer C previous
  refine ⟨ENNReal.mul_ne_top finite' previous.1, fun scalar state => (bound.2 scalar state).trans ?_⟩
  exact ENNReal.div_le_div_right (mul_le_mul' (mul_le_mul' le le_rfl) le_rfl) _

/-- **The event transfer of an actual kept `{3}` node.** At an index whose
actual node is a kept `{3}` node at `site`, a measurable parent event `E`
carrying the support of the prefix lift (together with the clock window
`(a, b)` of the site) and a uniform bound `cost` of its chart mass (C step and
O step) give a node transfer with cost `cost`. -/
theorem actual_prefix_kept_three_event_transferB
    (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (select : ℕ → Bool) (noTwo : source.molecule.data.incidence.NoTwoOvSegments)
    (choices : ChoicesB (outputCoSpineBCore output leaf select noTwo).2)
    (orientations : OrientationsB (outputCoSpineBCore output leaf select noTwo).2)
    (schedule : source.molecule.data.incidence.Definition73AtomLinearization)
    (theta : AnglesB (outputCoSpineBCore output leaf select noTwo).2 d)
    (tau_same : input.tau = p.tau)
    (beta : ℝ) (betaPositive : 0 < beta) (gamma : ℝ) (gammaPositive : 0 < gamma)
    (q : TimeDependentDensity d) (ell : ℕ)
    (before : ActualCoveredProposition61Before p hd two f0 finite beta q ell)
    (highest : source.molecule.data.layers.bounds.ellHi ≤ ell)
    (T : ℝ) (horizon : (p.L : ℝ) * (p.tau.1 : ℝ) ≤ T)
    (Bq : ℝ) (BqNonnegative : 0 ≤ Bq)
    (solutionBound : ∀ time ∈ Set.Icc 0 T, BolNormBounded beta (q time) Bq)
    (alpha : source.molecule.data.incidence.BottomEnd → (Fin d → ℤ)) (Cv : ℝ)
    (index : ℕ) (more : index + 1 < (refinePlanB select (outputMolecule output.word leaf)).length)
    (site : (actualBuildPrefixFreeRemainderB output leaf select noTwo index).data.incidence.Atom)
    (kept : KeptThreeNodeAt (actualPrefixNodeB output leaf select noTwo index more) site)
    (a b : ℝ)
    (E : Set (Definition73AllEdgeRealAssociatedVariables d
      (actualBuildPrefixFreeRemainderB output leaf select noTwo index).data.incidence))
    (measurableE : MeasurableSet E)
    (support : ∀ scalar parent,
      actualPrefixGaussianLiftB p hd two f0 finite output leaf select noTwo choices orientations
          schedule theta beta Bq q ell before highest alpha Cv index
          (Or.inl (Nat.lt_of_succ_lt more)) scalar parent ≠ 0 →
        parent.2 site ∈ Set.Ioo a b ∧ parent ∈ E)
    (cost : ℝ≥0∞) (finiteCost : cost ≠ ⊤)
    (massC : ∀ (kind : (actualBuildPrefixFreeRemainderB output leaf select noTwo
        index).data.incidence.atomKind site = .C)
      (shape : (generalCutOutputData (actualBuildPrefixFreeRemainderB output leaf select noTwo
          index).data (actualBuildPrefixFreeRemainderB output leaf select noTwo index).wf
          (Finset.univ.erase site) false).incidence.PieceIsThree Finset.univ Finset.univ)
      (geometry : ActualMixedNormalAngularPrefix.CGeometry
        (actualBuildPrefixFreeRemainderB output leaf select noTwo index).data site),
      actualPrefixNodeB output leaf select noTwo index more =
        PeelNodeB.ofKept (Finset.univ.erase site) (.normalC site kind shape geometry) →
      ∀ free, canonicalEventMass (actualBuildPrefixFreeRemainderB output leaf select noTwo
          index).data (actualBuildPrefixFreeRemainderB output leaf select noTwo index).wf site
          (actualBuildPrefixFreeRemainderB output leaf select noTwo index).full kind shape geometry
          p.epsilon free E gamma a b ≤ cost)
    (massO : ∀ (child : MoleculeData)
      (deletion : ODeletion (actualBuildPrefixFreeRemainderB output leaf select noTwo index).data
        child)
      (shape : (generalCutOutputData (actualBuildPrefixFreeRemainderB output leaf select noTwo
          index).data (actualBuildPrefixFreeRemainderB output leaf select noTwo index).wf
          (Finset.univ.erase deletion.site.atom) false).incidence.PieceIsThree Finset.univ
          Finset.univ),
      deletion.site.atom = site →
      actualPrefixNodeB output leaf select noTwo index more =
        PeelNodeB.ofKept (Finset.univ.erase deletion.site.atom) (.normalThree deletion shape) →
      ∀ free, normalThreeEventMass deletion
          (actualBuildPrefixFreeRemainderB output leaf select noTwo index).full shape p.epsilon
          free E gamma a b ≤ cost) :
    PrefixNodeTransferB p hd two f0 finite output leaf select noTwo choices orientations schedule
      theta beta Bq gamma q ell before highest alpha Cv index more cost := by
  apply actual_prefix_transfer_of_node_stepB p hd two f0 finite output leaf select noTwo choices
    orientations schedule theta tau_same beta betaPositive gamma q ell before highest T horizon
      Bq BqNonnegative solutionBound alpha Cv index more
  intro next head afterR afterSpine after sameR sameNext measurableG measurableHead regular
    liftEq C headInventory readback
  refine kept_three_event_node_inventoryB _ _ next head after sameR sameNext site kept
    (by omega) p.epsilon gamma p.epsilon_positive gammaPositive _ measurableG measurableHead
      regular a b E measurableE ?_ cost finiteCost massC massO C headInventory readback
  rw [liftEq]
  exact support

end PrefixEvent

/-! ## Ports of the prefix remainders -/

section Ports

/-- **Seriality is read faithfully** by a remainder. -/
def SerialFaithfulB {T : MoleculeData} (R : FreeRemainder T) : Prop :=
  ∀ p q : R.data.incidence.Port,
    R.data.incidence.SerialPortsAt p q ↔ T.incidence.SerialPortsAt (R.port p) (R.port q)

theorem serialFaithfulB_root (T : MoleculeData) (twf : T.WellFormed) (full : T.IsFull) :
    SerialFaithfulB (FreeRemainder.root T twf full) :=
  fun _ _ => Iff.rfl

/-- An actual free output keeps the seriality of the target. -/
theorem SerialFaithfulB.peel {T : MoleculeData} {R : FreeRemainder T}
    (faithful : SerialFaithfulB R) (A : Finset R.data.incidence.Atom) :
    SerialFaithfulB (R.peel A) := by
  intro p q
  obtain ⟨-, -, -, -, serial⟩ := RawIncidence.p1218_actual_output_literal_decoders R.data R.wf A
    true
  exact (serial p q).trans (faithful _ _)

variable {source : InitialGainMolecule} {family : Family} {d : ℕ} {epsilon : ℝ}
  {constants : Constants} {input : QualifiedSourceInput source family d epsilon}

/-- **Every prefix remainder has all the target ports of its atoms and reads
seriality faithfully.** -/
theorem prefix_remainder_portsB (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (select : ℕ → Bool) (noTwo : source.molecule.data.incidence.NoTwoOvSegments) :
    ∀ n, n < (refinePlanB select (outputMolecule output.word leaf)).length ∨ n = 0 →
      PortsComplete (actualBuildPrefixFreeRemainderB output leaf select noTwo n) ∧
        SerialFaithfulB (actualBuildPrefixFreeRemainderB output leaf select noTwo n)
  | 0, _ => ⟨portsComplete_root (output.word.trace leaf.1).target_wellFormed
      (targetFullCore output leaf),
    serialFaithfulB_root _ (output.word.trace leaf.1).target_wellFormed
      (targetFullCore output leaf)⟩
  | n + 1, bound => by
      have more : n + 1 < (refinePlanB select (outputMolecule output.word leaf)).length := by
        omega
      obtain ⟨node, remainderEq, -⟩ := actual_build_prefix_headB output leaf select noTwo n more
      obtain ⟨complete, faithful⟩ := prefix_remainder_portsB output leaf select noTwo n
        (Or.inl (by omega))
      rw [remainderEq]
      exact ⟨complete.peel _, faithful.peel _⟩

/-- A target port at the atom of a prefix-remainder atom is a port of that atom
of the remainder. -/
theorem prefix_port_of_target (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (select : ℕ → Bool) (noTwo : source.molecule.data.incidence.NoTwoOvSegments) (n : ℕ)
    (bound : n < (refinePlanB select (outputMolecule output.word leaf)).length ∨ n = 0)
    (site : (actualBuildPrefixFreeRemainderB output leaf select noTwo n).data.incidence.Atom)
    (port : (output.word.target leaf.1).incidence.Port)
    (atSite : (output.word.target leaf.1).incidence.portAtom port =
      (actualBuildPrefixFreeRemainderB output leaf select noTwo n).atom site) :
    ∃ P : (actualBuildPrefixFreeRemainderB output leaf select noTwo n).data.incidence.Port,
      (actualBuildPrefixFreeRemainderB output leaf select noTwo n).port P = port ∧
        (actualBuildPrefixFreeRemainderB output leaf select noTwo n).data.incidence.portAtom P =
          site := by
  obtain ⟨complete, -⟩ := prefix_remainder_portsB output leaf select noTwo n bound
  obtain ⟨P, hP⟩ := complete port site atSite
  refine ⟨P, hP, (actualBuildPrefixFreeRemainderB output leaf select noTwo n).atom.injective ?_⟩
  rw [(actualBuildPrefixFreeRemainderB output leaf select noTwo n).portAtom, hP, atSite]

end Ports

/-! ## The support of the prefix lift at the ports of the parent -/

section PortSupport

variable {d : ℕ} (p : Proposition325Parameters) (hd : 2 ≤ d)
  (two : ∀ k, 1 ≤ k → k ≤ p.L → 2 ≤ p.Lambda k)
  (f0 : OneParticleProbabilityDensity d) (finite : ∀ phase, f0 phase ≠ ⊤)
  {source : InitialGainMolecule} {family : Family} {constants : Constants}
  {input : QualifiedSourceInput source family d p.epsilon}

/-- **On the support of the prefix lift, the parent reads a restriction state
at every port**: its phase at a port of the prefix remainder is the phase of a
state of the leaf's goodness restriction at the target port. -/
theorem prefix_port_phaseB
    (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (select : ℕ → Bool) (noTwo : source.molecule.data.incidence.NoTwoOvSegments)
    (choices : ChoicesB (outputCoSpineBCore output leaf select noTwo).2)
    (orientations : OrientationsB (outputCoSpineBCore output leaf select noTwo).2)
    (schedule : source.molecule.data.incidence.Definition73AtomLinearization)
    (theta : AnglesB (outputCoSpineBCore output leaf select noTwo).2 d)
    (tau_same : input.tau = p.tau)
    (beta : ℝ) (betaPositive : 0 < beta) (q : TimeDependentDensity d) (ell : ℕ)
    (before : ActualCoveredProposition61Before p hd two f0 finite beta q ell)
    (highest : source.molecule.data.layers.bounds.ellHi ≤ ell)
    (T : ℝ) (horizon : (p.L : ℝ) * (p.tau.1 : ℝ) ≤ T)
    (Bq : ℝ) (BqNonnegative : 0 ≤ Bq)
    (solutionBound : ∀ time ∈ Set.Icc 0 T, BolNormBounded beta (q time) Bq)
    (alpha : source.molecule.data.incidence.BottomEnd → (Fin d → ℤ)) (Cv : ℝ)
    (n : ℕ)
    (bound : n < (refinePlanB select (outputMolecule output.word leaf)).length ∨ n = 0) :
    ∀ scalar parent,
      actualPrefixGaussianLiftB p hd two f0 finite output leaf select noTwo choices orientations
          schedule theta beta Bq q ell before highest alpha Cv n bound scalar parent ≠ 0 →
        ∃ z ∈ (goodnessContext input output.word leaf).restriction,
          ∀ port, parent.1 ((actualBuildPrefixFreeRemainderB output leaf select noTwo
              n).data.incidence.portEdge port) =
            z.1 ((output.word.target leaf.1).incidence.portEdge
              ((actualBuildPrefixFreeRemainderB output leaf select noTwo n).port port)) := by
  intro scalar parent nonzero
  obtain ⟨z, member, regular, read⟩ := covered_speed_gaussian_actual_prefix_restrictionB p hd two
    f0 finite output leaf select noTwo choices orientations schedule theta tau_same beta
      betaPositive q ell before highest T horizon Bq BqNonnegative solutionBound alpha Cv n bound
        (fun _ _ => 1) scalar parent (by simpa only [mul_one] using nonzero)
  refine ⟨z, member, fun port => ?_⟩
  rw [← read]
  exact (actual_build_prefix_frame_source_readbackB output leaf select noTwo n d z regular).2.1
    port

end PortSupport

/-! ## Measurability of the parent events -/

section Measurability

variable {d : ℕ}

theorem measurableSet_regularSetB (data : MoleculeData) (wf : data.WellFormed) (epsilon : ℝ) :
    MeasurableSet (regularSet (d := d) data wf epsilon) := by
  unfold regularSet
  rw [Set.ofPred_forall]
  exact MeasurableSet.iInter fun atom =>
    (canonicalFamily wf atom).measurableSet_definition73RegularContactStateSet epsilon

theorem measurableSet_speedCapSetB (M : RawIncidence) (R : ℝ) :
    MeasurableSet (speedCapSet (d := d) M R) := by
  unfold speedCapSet
  rw [Set.ofPred_forall]
  exact MeasurableSet.iInter fun edge => measurableSet_le (by fun_prop) measurable_const

theorem measurableSet_velocityPairEventB (M : RawIncidence) (P₁ P₂ : M.Port) (delta : ℝ) :
    MeasurableSet (velocityPairEvent (d := d) M P₁ P₂ delta) :=
  measurableSet_le (by fun_prop) measurable_const

theorem measurableSet_positionPairEventB (M : RawIncidence) (P₁ P₂ : M.Port) (h : ℝ) :
    MeasurableSet (positionPairEvent (d := d) M P₁ P₂ h) :=
  measurableSet_le (by fun_prop) measurable_const

theorem measurableSet_externalPositionEventB (M : RawIncidence) (P₁ : M.Port) (E₂ : M.Edge)
    (h : ℝ) : MeasurableSet (externalPositionEvent (d := d) M P₁ E₂ h) :=
  measurableSet_le (by fun_prop) measurable_const

end Measurability

/-! ## The good `{3}` rate -/

/-- **The good `{3}` rate at the fold's `{3}` step with the layer window**:
`C ε^υ |log ε|^(d Cv + 1) (1 + τ)`, the value of `goodThreeRate` on a window of
width `τ`. -/
def goodThreeRateB (d : ℕ) (Cv epsilon tau : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (goodThreeConstant d * epsilon ^ RawIncidence.upsilon d *
    |Real.log epsilon| ^ goodThreeLogExponent d Cv) * (1 + ENNReal.ofReal tau)

theorem goodThreeRateB_ne_top (d : ℕ) (Cv epsilon tau : ℝ) :
    goodThreeRateB d Cv epsilon tau ≠ ⊤ :=
  ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top,
    ENNReal.ofReal_ne_top⟩)

theorem goodThreeRate_eq_rateB (d : ℕ) (Cv epsilon : ℝ) {a b tau : ℝ} (width : b - a = tau) :
    goodThreeRate d Cv epsilon a b = goodThreeRateB d Cv epsilon tau := by
  unfold goodThreeRate goodThreeRateB
  rw [Real.volume_Ioo, width]

theorem velocity_rate_le_rateB (d : ℕ) (Cv epsilon : ℝ) {a b tau : ℝ} (width : b - a = tau) :
    ENNReal.ofReal (goodThreeConstant d * epsilon ^ RawIncidence.upsilon d *
        |Real.log epsilon| ^ goodThreeLogExponent d Cv) * volume (Set.Ioo a b) ≤
      goodThreeRateB d Cv epsilon tau := by
  unfold goodThreeRateB
  rw [Real.volume_Ioo, width]
  exact mul_le_mul' le_rfl le_add_self

/-! ## The end-pair branches of a good `{3}` -/

section PairBranch

variable {source : InitialGainMolecule} {family : Family} {d : ℕ} {epsilon : ℝ}
  {constants : Constants} {input : QualifiedSourceInput source family d epsilon}

/-- **The end-pair branch of Definition 9.4(3a)(ii)–(iii)** with `VelocitiesNear`
or `PositionsNear` holds for the component `{a}` of the block. -/
def BlockPairNearB (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (B : BlockB (output.word.target leaf.1).incidence) : Prop :=
  ∃ X, (outputMolecule output.word leaf)[B.source]? = some X ∧
    ∃ a, X.atoms = {a} ∧ ∃ ei ej : (output.word.target leaf.1).incidence.Port,
      X.EndPairAt a ei ej ∧
        ((goodnessContext input output.word leaf).VelocitiesNear
            ((output.word.target leaf.1).incidence.portEdge ei)
            ((output.word.target leaf.1).incidence.portEdge ej) ∨
          (goodnessContext input output.word leaf).PositionsNear
            ((output.word.target leaf.1).incidence.portEdge ei)
            ((output.word.target leaf.1).incidence.portEdge ej))

end PairBranch

section PairTransfer

variable {d : ℕ} (p : Proposition325Parameters) (hd : 2 ≤ d)
  (two : ∀ k, 1 ≤ k → k ≤ p.L → 2 ≤ p.Lambda k)
  (f0 : OneParticleProbabilityDensity d) (finite : ∀ phase, f0 phase ≠ ⊤)
  {source : InitialGainMolecule} {family : Family} {constants : Constants}
  {input : QualifiedSourceInput source family d p.epsilon}

/-- **A good `{3}` through an end pair (Definition 9.4(3a)(ii)–(iii)).** At an
index whose block is an unselected `{3}` block of a component `{a}` with an end
pair `ei ≠ ej` at `a` (non-serial at an O atom) carrying `VelocitiesNear` or
`PositionsNear` throughout the restriction, the node transfers with the good
`{3}` rate `C ε^υ |log ε|^(d Cv + 1) (1 + τ)`. The pair is transported to two
ports of the parent of the node (`prefix_port_of_target`, the seriality by
`prefix_remainder_portsB`), the support of the prefix lift lies in the regular
set, the speed cap and the pair event (`prefix_port_phaseB`), and the event
mass is bounded by `canonicalEventMass_velocityPair_le`,
`…_positionPair_le` (C) and `normalThreeEventMass_…` (O). -/
theorem goodThree_pair_transferB
    (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (select : ℕ → Bool) (noTwo : source.molecule.data.incidence.NoTwoOvSegments)
    (choices : ChoicesB (outputCoSpineBCore output leaf select noTwo).2)
    (orientations : OrientationsB (outputCoSpineBCore output leaf select noTwo).2)
    (schedule : source.molecule.data.incidence.Definition73AtomLinearization)
    (theta : AnglesB (outputCoSpineBCore output leaf select noTwo).2 d)
    (tau_same : input.tau = p.tau)
    (beta : ℝ) (betaPositive : 0 < beta) (gamma : ℝ) (gammaPositive : 0 < gamma)
    (q : TimeDependentDensity d) (ell : ℕ)
    (before : ActualCoveredProposition61Before p hd two f0 finite beta q ell)
    (highest : source.molecule.data.layers.bounds.ellHi ≤ ell)
    (T : ℝ) (horizon : (p.L : ℝ) * (p.tau.1 : ℝ) ≤ T)
    (Bq : ℝ) (BqNonnegative : 0 ≤ Bq)
    (solutionBound : ∀ time ∈ Set.Icc 0 T, BolNormBounded beta (q time) Bq)
    (alpha : source.molecule.data.incidence.BottomEnd → (Fin d → ℤ)) (Cv : ℝ) (CvNonneg : 0 ≤ Cv)
    (small : p.epsilon ≤ 1 / 4)
    (n : ℕ) (more : n + 1 < (refinePlanB select (outputMolecule output.word leaf)).length)
    (B : BlockB (output.word.target leaf.1).incidence)
    (block : (refinePlanB select (outputMolecule output.word leaf)).reverse[n]? = some B)
    (three : B.tag = .three) (unselected : B.select = false)
    (pairNear : BlockPairNearB output leaf B) :
    PrefixNodeTransferB p hd two f0 finite output leaf select noTwo choices orientations schedule
      theta beta Bq gamma q ell before highest alpha Cv n more
      (goodThreeRateB d Cv p.epsilon (input.tau.1 : ℝ)) := by
  set R := actualBuildPrefixFreeRemainderB output leaf select noTwo n with RDef
  have bound : n < (refinePlanB select (outputMolecule output.word leaf)).length ∨ n = 0 :=
    Or.inl (Nat.lt_of_succ_lt more)
  obtain ⟨site, kept, atomsEq⟩ := actual_prefix_node_threeB output leaf select noTwo n more B
    block three unselected
  obtain ⟨X, lookup, a, atomsX, ei, ej, endPair, near⟩ := pairNear
  have inX := block_componentB output leaf select n B block X lookup
  obtain ⟨-, shape⟩ := refineComponentB_three inX three
  have blockAtoms : B.atoms = X.atoms := by
    rcases shape with ⟨-, atoms⟩ | ⟨pairA, -⟩
    · exact atoms
    · exfalso
      obtain ⟨⟨m, k, different, pairAtoms, -⟩, -⟩ := pairA
      have card := congrArg Finset.card (pairAtoms.symm.trans atomsX)
      rw [Finset.card_pair different, Finset.card_singleton] at card
      norm_num at card
  have siteEq : R.atom site = a :=
    Finset.singleton_injective (atomsEq.symm.trans (blockAtoms.trans atomsX))
  obtain ⟨ati, atj, different, -, -, nonserial⟩ := endPair
  obtain ⟨P₁, hP₁, at₁⟩ := prefix_port_of_target output leaf select noTwo n bound site ei
    (by rw [ati, siteEq])
  obtain ⟨P₂, hP₂, at₂⟩ := prefix_port_of_target output leaf select noTwo n bound site ej
    (by rw [atj, siteEq])
  have distinct : P₁ ≠ P₂ := fun same => different (by rw [← hP₁, ← hP₂, same])
  have nonserialR : R.data.incidence.atomKind site = .O →
      ¬ R.data.incidence.SerialPortsAt P₁ P₂ := by
    intro kindO serial
    obtain ⟨-, faithful⟩ := prefix_remainder_portsB output leaf select noTwo n bound
    have targetKind : (output.word.target leaf.1).incidence.atomKind a = .O := by
      rw [← siteEq, ← R.atomKind]
      exact kindO
    have targetSerial := (faithful P₁ P₂).mp serial
    rw [hP₁, hP₂] at targetSerial
    exact nonserial targetKind targetSerial
  have gammaNonneg : 0 ≤ gamma := gammaPositive.le
  -- the clock window of the site
  set aSite := (((source.molecule.data.layers.atomLayer
    ((output.word.trace leaf.1).retainedAtomEmbedding (R.atom site))).val : ℝ) - 1) *
      (input.tau.1 : ℝ) with aSiteDef
  set bSite := ((source.molecule.data.layers.atomLayer
    ((output.word.trace leaf.1).retainedAtomEmbedding (R.atom site))).val : ℝ) *
      (input.tau.1 : ℝ) with bSiteDef
  have width : bSite - aSite = (input.tau.1 : ℝ) := by
    rw [aSiteDef, bSiteDef]
    ring
  have common : ∀ scalar parent,
      actualPrefixGaussianLiftB p hd two f0 finite output leaf select noTwo choices orientations
          schedule theta beta Bq q ell before highest alpha Cv n bound scalar parent ≠ 0 →
        parent.2 site ∈ Set.Ioo aSite bSite ∧
          parent ∈ regularSet R.data R.wf p.epsilon ∩
            speedCapSet R.data.incidence (|Real.log p.epsilon| ^ Cv) := by
    intro scalar parent nonzero
    have nonzero' : (coveredWeightedActualPrefixB p hd two f0 finite output leaf select noTwo
        choices orientations schedule theta beta q ell before highest n bound).1.lift
          (fun b original => coveredSpeedGaussianGraphRestoredTestB p hd two f0 finite output leaf
            select noTwo choices orientations schedule theta beta Bq alpha Cv original *
              (fun _ _ => (1 : ℝ≥0∞)) b original) scalar parent ≠ 0 := by
      simpa only [mul_one] using nonzero
    have sourceSupport := covered_speed_gaussian_actual_prefix_source_supportB p hd two f0
      finite output leaf select noTwo choices orientations schedule theta tau_same beta
        betaPositive q ell before highest T horizon Bq BqNonnegative solutionBound alpha Cv n
          bound _ scalar parent nonzero'
    have capped := covered_speed_gaussian_actual_prefix_velocity_capB p hd two f0 finite output
      leaf select noTwo choices orientations schedule theta tau_same beta betaPositive q ell
        before highest T horizon Bq BqNonnegative solutionBound alpha Cv n bound _ scalar parent
          nonzero'
    exact ⟨sourceSupport.2 site, sourceSupport.1, capped⟩
  have portPhase := prefix_port_phaseB p hd two f0 finite output leaf select noTwo choices
    orientations schedule theta tau_same beta betaPositive q ell before highest T horizon Bq
      BqNonnegative solutionBound alpha Cv n bound
  rcases near with velocity | position
  · -- the velocity pair
    have support : ∀ scalar parent,
        actualPrefixGaussianLiftB p hd two f0 finite output leaf select noTwo choices orientations
            schedule theta beta Bq q ell before highest alpha Cv n bound scalar parent ≠ 0 →
          parent.2 site ∈ Set.Ioo aSite bSite ∧
            parent ∈ regularSet R.data R.wf p.epsilon ∩
                speedCapSet R.data.incidence (|Real.log p.epsilon| ^ Cv) ∩
              velocityPairEvent R.data.incidence P₁ P₂ (RawIncidence.farThreshold d p.epsilon) := by
      intro scalar parent nonzero
      obtain ⟨clock, inside⟩ := common scalar parent nonzero
      obtain ⟨z, member, read⟩ := portPhase scalar parent nonzero
      refine ⟨clock, inside, ?_⟩
      show dist (parent.1 (R.data.incidence.portEdge P₁)).2
        (parent.1 (R.data.incidence.portEdge P₂)).2 ≤ RawIncidence.farThreshold d p.epsilon
      rw [read P₁, read P₂, hP₁, hP₂]
      exact velocity z member
    refine PrefixNodeTransferB.mono p hd two f0 finite
      (actual_prefix_kept_three_event_transferB p hd two f0 finite output leaf select noTwo
      choices orientations schedule theta tau_same beta betaPositive gamma gammaPositive q ell
      before highest T horizon Bq BqNonnegative solutionBound alpha Cv n more site kept aSite bSite
      _ (((measurableSet_regularSetB _ _ _).inter (measurableSet_speedCapSetB _ _)).inter
        (measurableSet_velocityPairEventB _ _ _ _)) support _
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top))
      (fun kind shape geometry _ free => canonicalEventMass_velocityPair_le R.data R.wf site hd
        R.full kind shape geometry CvNonneg p.epsilon_positive small gammaNonneg aSite bSite free
        at₁ at₂ distinct)
      (fun child deletion shape sameSite _ free => by
        subst sameSite
        exact normalThreeEventMass_velocityPair_le deletion R.full shape hd CvNonneg
          p.epsilon_positive small gammaNonneg aSite bSite free at₁ at₂ distinct
          (nonserialR deletion.site.isO)))
      (velocity_rate_le_rateB d Cv p.epsilon width) (goodThreeRateB_ne_top _ _ _ _)
  · -- the position pair
    have support : ∀ scalar parent,
        actualPrefixGaussianLiftB p hd two f0 finite output leaf select noTwo choices orientations
            schedule theta beta Bq q ell before highest alpha Cv n bound scalar parent ≠ 0 →
          parent.2 site ∈ Set.Ioo aSite bSite ∧
            parent ∈ regularSet R.data R.wf p.epsilon ∩
                speedCapSet R.data.incidence (|Real.log p.epsilon| ^ Cv) ∩
              positionPairEvent R.data.incidence P₁ P₂ (RawIncidence.nearThreshold d p.epsilon) := by
      intro scalar parent nonzero
      obtain ⟨clock, inside⟩ := common scalar parent nonzero
      obtain ⟨z, member, read⟩ := portPhase scalar parent nonzero
      refine ⟨clock, inside, ?_⟩
      show dist (parent.1 (R.data.incidence.portEdge P₁)).1
        (parent.1 (R.data.incidence.portEdge P₂)).1 ≤ RawIncidence.nearThreshold d p.epsilon
      rw [read P₁, read P₂, hP₁, hP₂]
      exact position z member
    rw [← goodThreeRate_eq_rateB d Cv p.epsilon width]
    exact actual_prefix_kept_three_event_transferB p hd two f0 finite output leaf select noTwo
      choices orientations schedule theta tau_same beta betaPositive gamma gammaPositive q ell
      before highest T horizon Bq BqNonnegative solutionBound alpha Cv n more site kept aSite bSite
      _ (((measurableSet_regularSetB _ _ _).inter (measurableSet_speedCapSetB _ _)).inter
        (measurableSet_positionPairEventB _ _ _ _)) support _
      (by rw [goodThreeRate_eq_rateB d Cv p.epsilon width]; exact goodThreeRateB_ne_top _ _ _ _)
      (fun kind shape geometry _ free => canonicalEventMass_positionPair_le R.data R.wf site hd
        R.full kind shape geometry CvNonneg p.epsilon_positive small gammaNonneg aSite bSite free
        at₁ at₂ distinct)
      (fun child deletion shape sameSite _ free => by
        subst sameSite
        exact normalThreeEventMass_positionPair_le deletion R.full shape hd CvNonneg
          p.epsilon_positive small gammaNonneg aSite bSite free at₁ at₂ distinct
          (nonserialR deletion.site.isO))

end PairTransfer

/-! ## The `{33A}` node from its chart data and its event support -/

section ThirtyThreeA

open Section92ActualThirtyThreeANodeCost (farEvent nearEvent measurableSet_farEvent
  measurableSet_nearEvent chartSlotEdge cChartPresentation cChartSide
  canonicalEventMass_le_tube_near normalThreeEventMass_le_tube_near)
open Section92ActualThirtyThreeATubeVolume (BondSlot tubeThreshold upsilon_mem_paper_range)

variable {d : ℕ} (p : Proposition325Parameters) (hd : 2 ≤ d)
  (two : ∀ k, 1 ≤ k → k ≤ p.L → 2 ≤ p.Lambda k)
  (f0 : OneParticleProbabilityDensity d) (finite : ∀ phase, f0 phase ≠ ⊤)
  {source : InitialGainMolecule} {family : Family} {constants : Constants}
  {input : QualifiedSourceInput source family d p.epsilon}

/-- **The `{3}` node of a `{33A}` pair, from its chart data and its event
support.** At a kept `{3}` node at `m` whose bond sits at a chart slot of the
node's own chart (`slotC`, `slotO`; at an O atom a legal slot), if the support
of the prefix lift lies in the `{33A}` node event `farEvent ∪ nearEvent` of
`Section92ActualThirtyThreeANodeCost` (with the clock window `(a, b)`), the node
transfers with the `{33A}` cost `ε^υ |log ε|^((d+1) max 0 Cv + 3) + 2 ε^υ · L(γ)`
(the tube estimate `canonicalEventMass_le_tube_near`,
`normalThreeEventMass_le_tube_near`, at `υ = upsilon d`, the speed cap
`|log ε|^Cv` and the near half-width `ε^υ`). -/
theorem thirtyThreeA_event_transferB
    (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (select : ℕ → Bool) (noTwo : source.molecule.data.incidence.NoTwoOvSegments)
    (choices : ChoicesB (outputCoSpineBCore output leaf select noTwo).2)
    (orientations : OrientationsB (outputCoSpineBCore output leaf select noTwo).2)
    (schedule : source.molecule.data.incidence.Definition73AtomLinearization)
    (theta : AnglesB (outputCoSpineBCore output leaf select noTwo).2 d)
    (tau_same : input.tau = p.tau)
    (beta : ℝ) (betaPositive : 0 < beta) (gamma : ℝ) (gammaPositive : 0 < gamma)
    (q : TimeDependentDensity d) (ell : ℕ)
    (before : ActualCoveredProposition61Before p hd two f0 finite beta q ell)
    (highest : source.molecule.data.layers.bounds.ellHi ≤ ell)
    (T : ℝ) (horizon : (p.L : ℝ) * (p.tau.1 : ℝ) ≤ T)
    (Bq : ℝ) (BqNonnegative : 0 ≤ Bq)
    (solutionBound : ∀ time ∈ Set.Icc 0 T, BolNormBounded beta (q time) Bq)
    (alpha : source.molecule.data.incidence.BottomEnd → (Fin d → ℤ)) (Cv : ℝ)
    (n : ℕ) (more : n + 1 < (refinePlanB select (outputMolecule output.word leaf)).length)
    (m : (actualBuildPrefixFreeRemainderB output leaf select noTwo n).data.incidence.Atom)
    (kept : KeptThreeNodeAt (actualPrefixNodeB output leaf select noTwo n more) m)
    (clockHorizon : ℝ) (clockHorizonNonneg : 0 ≤ clockHorizon)
    (smallTube : p.epsilon ≤ tubeThreshold d clockHorizon)
    (a b c : ℝ)
    (bondEdge fixedEdge : (generalCutOutputData
      (actualBuildPrefixFreeRemainderB output leaf select noTwo n).data
      (actualBuildPrefixFreeRemainderB output leaf select noTwo n).wf (Finset.univ.erase m)
        false).incidence.Edge)
    (atom : (generalCutOutputData (actualBuildPrefixFreeRemainderB output leaf select noTwo n).data
      (actualBuildPrefixFreeRemainderB output leaf select noTwo n).wf (Finset.univ.erase m)
        false).incidence.Atom)
    (sevenEdge : (generalCutOutputData
      (actualBuildPrefixFreeRemainderB output leaf select noTwo n).data
      (actualBuildPrefixFreeRemainderB output leaf select noTwo n).wf (Finset.univ.erase m)
        true).incidence.Edge)
    (fixedMem : fixedEdge ∈ (generalCutOutputData
      (actualBuildPrefixFreeRemainderB output leaf select noTwo n).data
      (actualBuildPrefixFreeRemainderB output leaf select noTwo n).wf (Finset.univ.erase m)
        false).incidence.fixedEndEdges)
    (slotC : ∀ (kind : (actualBuildPrefixFreeRemainderB output leaf select noTwo
        n).data.incidence.atomKind m = .C)
      (shape : (generalCutOutputData (actualBuildPrefixFreeRemainderB output leaf select noTwo
          n).data (actualBuildPrefixFreeRemainderB output leaf select noTwo n).wf
          (Finset.univ.erase m) false).incidence.PieceIsThree Finset.univ Finset.univ)
      (geometry : ActualMixedNormalAngularPrefix.CGeometry
        (actualBuildPrefixFreeRemainderB output leaf select noTwo n).data m),
      actualPrefixNodeB output leaf select noTwo n more =
        PeelNodeB.ofKept (Finset.univ.erase m) (.normalC m kind shape geometry) →
      ∃ slot : BondSlot, bondEdge = chartSlotEdge
        (cChartPresentation (actualBuildPrefixFreeRemainderB output leaf select noTwo n).data
          (actualBuildPrefixFreeRemainderB output leaf select noTwo n).wf m
          (actualBuildPrefixFreeRemainderB output leaf select noTwo n).full kind shape geometry)
        (cChartSide (actualBuildPrefixFreeRemainderB output leaf select noTwo n).data m geometry)
        slot)
    (slotO : ∀ (child : MoleculeData)
      (deletion : ODeletion (actualBuildPrefixFreeRemainderB output leaf select noTwo n).data
        child)
      (shape : (generalCutOutputData (actualBuildPrefixFreeRemainderB output leaf select noTwo
          n).data (actualBuildPrefixFreeRemainderB output leaf select noTwo n).wf
          (Finset.univ.erase deletion.site.atom) false).incidence.PieceIsThree Finset.univ
          Finset.univ),
      deletion.site.atom = m →
      actualPrefixNodeB output leaf select noTwo n more =
        PeelNodeB.ofKept (Finset.univ.erase deletion.site.atom) (.normalThree deletion shape) →
      ∃ slot : BondSlot, slot ≠ .serialFirst ∧ HEq bondEdge (chartSlotEdge
        (normalThreePresentations deletion
          (actualBuildPrefixFreeRemainderB output leaf select noTwo n).full shape
          (normalThreeAtom deletion
            (actualBuildPrefixFreeRemainderB output leaf select noTwo n).full shape))
        (normalThreeSide deletion
          (actualBuildPrefixFreeRemainderB output leaf select noTwo n).full shape) slot))
    (support : ∀ scalar parent,
      actualPrefixGaussianLiftB p hd two f0 finite output leaf select noTwo choices orientations
          schedule theta beta Bq q ell before highest alpha Cv n
          (Or.inl (Nat.lt_of_succ_lt more)) scalar parent ≠ 0 →
        parent.2 m ∈ Set.Ioo a b ∧
          parent ∈ farEvent (actualBuildPrefixFreeRemainderB output leaf select noTwo n).data
              (actualBuildPrefixFreeRemainderB output leaf select noTwo n).wf m bondEdge
              fixedEdge atom sevenEdge p.epsilon (RawIncidence.upsilon d) clockHorizon
              (|Real.log p.epsilon| ^ Cv) ∪
            nearEvent m c (RawIncidence.farThreshold d p.epsilon)) :
    PrefixNodeTransferB p hd two f0 finite output leaf select noTwo choices orientations schedule
      theta beta Bq gamma q ell before highest alpha Cv n more
      (ENNReal.ofReal (p.epsilon ^ RawIncidence.upsilon d *
          |Real.log p.epsilon| ^ (((d : ℝ) + 1) * max 0 Cv + 3)) +
        ENNReal.ofReal (2 * RawIncidence.farThreshold d p.epsilon) *
          collisionLocalizationMass gamma d) := by
  have range := upsilon_mem_paper_range (show 1 ≤ d by omega)
  refine actual_prefix_kept_three_event_transferB p hd two f0 finite output leaf select noTwo
    choices orientations schedule theta tau_same beta betaPositive gamma gammaPositive q ell before
    highest T horizon Bq BqNonnegative solutionBound alpha Cv n more m kept a b _
    ((measurableSet_farEvent _ _ _ _ _ _ _ _ _ _ _).union (measurableSet_nearEvent _ _ _))
    support _ (ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top,
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top (collisionLocalizationMass_ne_top gammaPositive)⟩)
    ?_ ?_
  · intro kind shape geometry nodeEq free
    obtain ⟨slot, bondIsSlot⟩ := slotC kind shape geometry nodeEq
    exact canonicalEventMass_le_tube_near _ _ m _ kind shape geometry hd p.epsilon_positive gamma
      gammaPositive.le a b (RawIncidence.upsilon d) range clockHorizonNonneg Cv smallTube c
      (RawIncidence.farThreshold d p.epsilon) slot free bondEdge fixedEdge atom sevenEdge
      bondIsSlot fixedMem
  · intro child deletion shape sameSite nodeEq free
    obtain ⟨slot, legal, bondIsSlot⟩ := slotO child deletion shape sameSite nodeEq
    subst sameSite
    exact normalThreeEventMass_le_tube_near deletion _ shape hd p.epsilon_positive gamma
      gammaPositive.le a b (RawIncidence.upsilon d) range clockHorizonNonneg Cv smallTube c
      (RawIncidence.farThreshold d p.epsilon) slot legal free bondEdge fixedEdge atom sevenEdge
      (eq_of_heq bondIsSlot) fixedMem

end ThirtyThreeA

end

end Boltzmann.Estimates.Section92ActualGoodThreeTransfersB
