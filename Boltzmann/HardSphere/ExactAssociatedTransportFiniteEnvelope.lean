module

public import Boltzmann.Molecule.PhysicalCollisionWordBranch
public import Boltzmann.HardSphere.ExactAssociatedTransportAutomaticSummability
public import Mathlib.Data.Set.Finite.List
public import Mathlib.Analysis.Normed.Group.InfiniteSum
public import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# A finite physical-branch envelope for exact associated transport

Locked source: arXiv:2408.07818v3, equations (3.8)/(3.10), Remark 3.24
and Appendix A, printed pages 32--33 and 186--188. For the fixed original
molecule, the envelope ranges over its ACTUAL normalized line labelings
and actual ordered-distinct-line words of length at most its atom count.
Each term is the genuine physical branch target indicator times the
absolute input evaluated at that SAME branch inverse. The clocks are the
original absolute origin and origin plus the exact associated duration.

Every original flow-fiber point on actual reduction support has such a
branch. At a fixed output, choose one branch for each such point. The
choice is injective because one genuine branch cannot send two points of
its source to that same output. This is a set-theoretic comparison only;
neither the selection nor the supplied flow is asserted measurable.

Different branches may cover the same physical point. Their contributions
are intentionally overcounted in a NONNEGATIVE upper bound, not equated to
the original sum or declared a disjoint partition. The existing bare and
labeled molecule indicators, flow fiber, duration, and overlap-atom sign
are unchanged, and supported-series summability is derived. No raw-fiber
finiteness, selected-flow integral law, paper quantitative estimate, or
raw PAPER operator conclusion is claimed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Classical Set Boltzmann.HardSphere

noncomputable section

/-- The literal finite choices: an ORIGINAL line/particle bijection and a
word of genuine original distinct-line pairs with the original atom bound. -/
def Definition73AssociatedTransportEnvelopeIndex (data : MoleculeData) :=
  NormalizedLineLabeling data.incidence ×
    {word : List {pair : data.incidence.Line × data.incidence.Line // pair.1 ≠ pair.2} //
      word.length ≤ data.incidence.atomCount}

/-- Finiteness is derived from the original finite carriers and the proved
finite set of bounded-length lists; it is not an enumeration hypothesis. -/
theorem finite_definition73AssociatedTransportEnvelopeIndex (data : MoleculeData) :
    Finite (Definition73AssociatedTransportEnvelopeIndex data) := by
  letI : Finite (NormalizedLineLabeling data.incidence) := by
    change Finite (data.incidence.Line ≃ Fin data.incidence.lineCount)
    infer_instance
  letI : Finite
      {word : List {pair : data.incidence.Line × data.incidence.Line // pair.1 ≠ pair.2} //
        word.length ≤ data.incidence.atomCount} :=
    (List.finite_length_le
      {pair : data.incidence.Line × data.incidence.Line // pair.1 ≠ pair.2}
      data.incidence.atomCount).to_subtype
  change Finite (NormalizedLineLabeling data.incidence ×
    {word : List {pair : data.incidence.Line × data.incidence.Line // pair.1 ≠ pair.2} //
      word.length ≤ data.incidence.atomCount})
  infer_instance

/-- The indexed physical branch uses exactly the original associated
clock origin and duration, with the SAME labeling on both ends. -/
def definition73AssociatedTransportEnvelopeBranch
    {d : ℕ} {data : MoleculeData} {epsilon : ℝ} (he : 0 < epsilon)
    (tau : PositiveLayerWidth) (index : Definition73AssociatedTransportEnvelopeIndex data) :
    PartialEquiv (Configuration d data.incidence.lineCount)
      (Configuration d data.incidence.lineCount) :=
  let origin : ℝ := ((data.layers.bounds.ellLo : ℝ) - 1) * (tau.1 : ℝ)
  definition73PhysicalCollisionWordBranch he index.1 origin
    ((associatedTransportTime data tau.1 : ℝ) + origin) index.2.1

/-- A genuinely finite sum of nonnegative inverse-branch contributions.
The totalized inverse is used only under its actual target indicator. -/
def definition73ExactAssociatedTransportFiniteEnvelope
    {d : ℕ} {data : MoleculeData} {epsilon : ℝ} (he : 0 < epsilon)
    (tau : PositiveLayerWidth) (f : Configuration d data.incidence.lineCount → ℝ)
    (output : Configuration d data.incidence.lineCount) : ℝ :=
  ∑' index : Definition73AssociatedTransportEnvelopeIndex data,
    (definition73AssociatedTransportEnvelopeBranch he tau index).target.indicator
      (fun final => |f ((definition73AssociatedTransportEnvelopeBranch he tau index).symm final)|)
      output

/-- Every envelope value is nonnegative, including empty word and empty
particle-carrier cases; no measurability of the input is needed. -/
theorem definition73ExactAssociatedTransportFiniteEnvelope_nonneg
    {d : ℕ} {data : MoleculeData} {epsilon : ℝ} (he : 0 < epsilon)
    (tau : PositiveLayerWidth) (f : Configuration d data.incidence.lineCount → ℝ)
    (output : Configuration d data.incidence.lineCount) :
    0 ≤ definition73ExactAssociatedTransportFiniteEnvelope (data := data) he tau f output := by
  apply tsum_nonneg
  intro index
  by_cases member : output ∈ (definition73AssociatedTransportEnvelopeBranch he tau index).target
  · rw [Set.indicator_of_mem member]
    exact abs_nonneg _
  · rw [Set.indicator_of_notMem member]

private theorem associatedTransport_abs_le_finiteEnvelope_of_actualSoundness
    {d : ℕ} {data : MoleculeData} {epsilon : ℝ} (he : 0 < epsilon)
    {IsPrescribed : MoleculePrescriptionPredicate d data epsilon}
    (flow : CertifiedMoleculePrescribedDynamics d data epsilon IsPrescribed)
    (tau : PositiveLayerWidth) (reducesToM : TopologicallyReducesToM d data)
    (sound : ∀ initial : Configuration d data.incidence.lineCount,
      reducesToM (flow.trajectory initial) →
        Nonempty (AssociatedTopologicalReduction data epsilon (flow.trajectory initial) tau.1))
    (summable : ∀ f, AssociatedTransportSummable flow reducesToM tau f)
    (f : Configuration d data.incidence.lineCount → ℝ)
    (output : Configuration d data.incidence.lineCount) :
    |absoluteAssociatedTransportOperator flow reducesToM tau f (summable f) output| ≤
        definition73ExactAssociatedTransportFiniteEnvelope (data := data) he tau f output ∧
      |associatedTransportOperator flow reducesToM tau f (summable f) output| ≤
        definition73ExactAssociatedTransportFiniteEnvelope (data := data) he tau f output := by
  let Fiber := ModifiedFlowPreimage flow.dynamics.realization
    (associatedTransportTime data tau.1) output
  let supported : Set Fiber := {input | reducesToM (flow.trajectory input.1)}
  let value (input : Fiber) : ℝ := moleculeReductionIndicator flow reducesToM input.1 * f input.1
  let branch := definition73AssociatedTransportEnvelopeBranch (d := d) (data := data) he tau
  let branchValue (index : Definition73AssociatedTransportEnvelopeIndex data) : ℝ :=
    (branch index).target.indicator (fun final => |f ((branch index).symm final)|) output
  letI := finite_definition73AssociatedTransportEnvelopeIndex data
  have queryIn : associatedTransportTime data tau.1 ∈
      associatedReductionTimeWindow data tau.1 := ⟨bot_le, le_rfl⟩
  have represented : ∀ input : supported,
      ∃ index : Definition73AssociatedTransportEnvelopeIndex data,
        input.1.1 ∈ (branch index).source ∧ branch index input.1.1 = output := by
    intro input
    obtain ⟨reduction⟩ := sound input.1.1 input.property
    obtain ⟨word, bound, member, reader⟩ :=
      reduction.physicalQuery_boundedCollisionBranch (associatedTransportTime data tau.1) queryIn
    have branch_eq : branch (reduction.lineParticleEquiv, ⟨word, bound⟩) =
        definition73PhysicalCollisionWordBranch reduction.epsilon_pos
          reduction.lineParticleEquiv reduction.realClockOrigin
          ((associatedTransportTime data tau.1 : ℝ) + reduction.realClockOrigin) word := by
      rfl
    refine ⟨(reduction.lineParticleEquiv, ⟨word, bound⟩), ?_, ?_⟩
    · rw [branch_eq]
      simpa only [flow.trajectory_zero] using member
    · rw [branch_eq]
      have endpoint : flow.trajectory input.1.1 (associatedTransportTime data tau.1) = output :=
        input.1.property
      simpa only [flow.trajectory_zero] using reader.symm.trans endpoint
  let selected (input : supported) : Definition73AssociatedTransportEnvelopeIndex data :=
    Classical.choose (represented input)
  have selectedSpec (input : supported) :
      input.1.1 ∈ (branch (selected input)).source ∧
        branch (selected input) input.1.1 = output := Classical.choose_spec (represented input)
  have selectedInjective : Function.Injective selected := by
    intro first second equal
    apply Subtype.ext
    apply Subtype.ext
    have firstSpec := selectedSpec first
    have secondSpec := selectedSpec second
    rw [equal] at firstSpec
    exact (branch (selected second)).injOn firstSpec.1 secondSpec.1
      (firstSpec.2.trans secondSpec.2.symm)
  have normSummable : Summable (fun input : Fiber => ‖value input‖) := by
    have actual := summable (fun initial => |f initial|) output
    apply actual.congr
    intro input
    by_cases reduces : reducesToM (flow.trajectory input.1)
    · simp only [moleculeIndicatorOperator, moleculeReductionIndicator, ite_eq_left reduces,
        one_mul, value, Real.norm_eq_abs]
    · simp only [moleculeIndicatorOperator, moleculeReductionIndicator, ite_eq_right reduces,
        zero_mul, value, norm_zero]
  have supportSubset : Function.support (fun input : Fiber => ‖value input‖) ⊆ supported := by
    intro input nonzero
    by_contra absent
    change ¬ reducesToM (flow.trajectory input.1) at absent
    change ‖value input‖ ≠ 0 at nonzero
    exact nonzero (by simp only [value, moleculeReductionIndicator, ite_eq_right absent, zero_mul, norm_zero])
  have termNonnegative (index : Definition73AssociatedTransportEnvelopeIndex data) :
      0 ≤ branchValue index := by
    by_cases member : output ∈ (branch index).target
    · simp only [branchValue, Set.indicator_of_mem member]
      exact abs_nonneg _
    · simp only [branchValue, Set.indicator_of_notMem member, le_refl]
  have matching (input : supported) : ‖value input.1‖ = branchValue (selected input) := by
    have chosen := selectedSpec input
    have targetMember : output ∈ (branch (selected input)).target :=
      chosen.2 ▸ (branch (selected input)).map_source chosen.1
    have inverseReader : (branch (selected input)).symm output = input.1.1 := by
      exact (congrArg (fun final => (branch (selected input)).symm final) chosen.2.symm).trans
        ((branch (selected input)).left_inv chosen.1)
    have reduces : reducesToM (flow.trajectory input.1.1) := input.property
    simp only [branchValue, Set.indicator_of_mem targetMember, inverseReader,
      value, moleculeReductionIndicator, ite_eq_left reduces, one_mul, Real.norm_eq_abs]
  have dominated : (∑' input : Fiber, ‖value input‖) ≤
      ∑' index : Definition73AssociatedTransportEnvelopeIndex data, branchValue index := by
    rw [← tsum_subtype_eq_of_support_subset supportSubset]
    exact (normSummable.subtype supported).tsum_le_tsum_of_inj selected selectedInjective
      (fun index _ => termNonnegative index) (fun input => le_of_eq (matching input))
      (Summable.of_finite : Summable branchValue)
  have unsigned :
      |absoluteAssociatedTransportOperator flow reducesToM tau f (summable f) output| ≤
        definition73ExactAssociatedTransportFiniteEnvelope (data := data) he tau f output := by
    change |∑' input : Fiber, value input| ≤ ∑' index, branchValue index
    exact (show |∑' input : Fiber, value input| ≤ ∑' input : Fiber, ‖value input‖ by
      simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm normSummable).trans dominated
  refine ⟨unsigned, ?_⟩
  simpa only [associatedTransportOperator, abs_mul, overlapAtomSign, abs_pow, abs_neg,
    abs_one, one_pow, one_mul] using unsigned

/-- Pointwise finite-envelope bounds for BOTH existing actual bare
associated operators. All supported-series summability proofs are derived;
the branch choices used in the proof are not asserted measurable. -/
theorem exactAssociatedTransportOperators_abs_le_finiteEnvelope
    {d : ℕ} {data : MoleculeData} {epsilon : ℝ} (he : 0 < epsilon)
    {IsPrescribed : MoleculePrescriptionPredicate d data epsilon}
    (flow : CertifiedMoleculePrescribedDynamics d data epsilon IsPrescribed)
    (tau : PositiveLayerWidth) (f : Configuration d data.incidence.lineCount → ℝ)
    (output : Configuration d data.incidence.lineCount) :
    let reducesToM := reducesByAssociatedTopologicalReductionCertificate d data epsilon tau
    let summable := associatedTransportSummable_of_associatedReductionCertificate flow tau f
    |absoluteAssociatedTransportOperator flow reducesToM tau f summable output| ≤
        definition73ExactAssociatedTransportFiniteEnvelope (data := data) he tau f output ∧
      |associatedTransportOperator flow reducesToM tau f summable output| ≤
        definition73ExactAssociatedTransportFiniteEnvelope (data := data) he tau f output :=
  associatedTransport_abs_le_finiteEnvelope_of_actualSoundness he flow tau
    (reducesByAssociatedTopologicalReductionCertificate d data epsilon tau)
    (fun _ witness => witness)
    (associatedTransportSummable_of_associatedReductionCertificate flow tau) f output

/-- The same finite envelope bounds the unchanged label-compatible
associated operators, using only the stored actual reduction on support.
No bare-to-labeled converse or restriction of the original fiber is assumed. -/
theorem labeledExactAssociatedTransportOperators_abs_le_finiteEnvelope
    {d : ℕ} {data : MoleculeData} {epsilon : ℝ} (he : 0 < epsilon)
    {IsPrescribed : MoleculePrescriptionPredicate d data epsilon}
    (flow : CertifiedMoleculePrescribedDynamics d data epsilon IsPrescribed)
    (tau : PositiveLayerWidth) (labels : NormalizedLineLabeling data.incidence)
    (f : Configuration d data.incidence.lineCount → ℝ)
    (output : Configuration d data.incidence.lineCount) :
    let reducesToM :=
      reducesByLabeledAssociatedTopologicalReductionCertificate d data epsilon tau labels
    let summable :=
      associatedTransportSummable_of_labeledAssociatedReductionCertificate flow tau labels f
    |absoluteAssociatedTransportOperator flow reducesToM tau f summable output| ≤
        definition73ExactAssociatedTransportFiniteEnvelope (data := data) he tau f output ∧
      |associatedTransportOperator flow reducesToM tau f summable output| ≤
        definition73ExactAssociatedTransportFiniteEnvelope (data := data) he tau f output := by
  apply associatedTransport_abs_le_finiteEnvelope_of_actualSoundness he flow tau
    (reducesByLabeledAssociatedTopologicalReductionCertificate d data epsilon tau labels)
    ?_ (associatedTransportSummable_of_labeledAssociatedReductionCertificate flow tau labels) f output
  intro initial witness
  obtain ⟨labeled⟩ := witness
  exact ⟨labeled.reduction⟩

end

end Boltzmann.Molecule
