module

public import Boltzmann.Molecule.BareExtendedFiniteHistoryWordRigidityAE
public import Boltzmann.HardSphere.ExtendedAEFiniteHistoryCoverage

/-!
# One common measurable full-volume domain for actual E-word branches

Locked source: arXiv:2408.07818v3, Remark 3.16, Definition 4.1 and
the complete Proposition 4.5 proof in Appendix A, printed pages 30, 35
and 186--188. Starting from the guarded Alexander input and the uniform
bare-history word-rigidity theorem, take a measurable hull of the SINGLE
null failure set. Its complement is measurable, has full volume, and
lies inside the original certificate-good domain.

On this SAME set, before every nonnegative query and every original
labeling, genuine physical word sources cover every input and every
admitted word has the selected actual query output. No measurable
trajectory selection, actual-support identity, all-time output-null set,
branch disjointness or integral formula is assumed. Removing the null
difference from the original good domain in transport fibers still
requires a forward null-image theorem.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Proposition45AlexanderAERegularityInput

open Boltzmann.Molecule MeasureTheory Set
open scoped NNReal

noncomputable section

/-- One measurable full-volume INITIAL domain supports genuine branch
coverage and all-admitted-word output rigidity simultaneously for every
query and every original labeling. This is not a branch partition. -/
theorem exists_measurable_extendedAE_commonGoodDomain
    {M : RawIncidence} {d : ℕ} (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon)
    {tau : ℝ≥0} {Lambda Gamma : ℕ} {reading : Definition43ClusterSizeReading}
    {context : Definition43TruncationContext d M.lineCount epsilon tau Lambda Gamma}
    (input : Proposition45AlexanderAERegularityInput reading context) :
    ∃ good : Set (Configuration d M.lineCount),
      MeasurableSet good ∧ volume goodᶜ = 0 ∧ good ⊆ input.exceptionalᶜ ∧
        ∀ initial ∈ good, ∀ (query : ℝ≥0) (labels : NormalizedLineLabeling M),
          (∃ word : List {pair : M.Line × M.Line // pair.1 ≠ pair.2},
            initial ∈ (definition73PhysicalOpenGapCollisionWordBranch
              he labels 0 (query : ℝ) word).source) ∧
          ∀ word : List {pair : M.Line × M.Line // pair.1 ≠ pair.2},
            initial ∈ (definition73PhysicalOpenGapCollisionWordBranch
              he labels 0 (query : ℝ) word).source →
            definition73PhysicalOpenGapCollisionWordBranch
              he labels 0 (query : ℝ) word initial =
                input.extendedAERealization.flowMap query initial := by
  classical
  let law (initial : Configuration d M.lineCount) : Prop :=
    ∀ (query : ℝ≥0) (labels : NormalizedLineLabeling M),
      (∃ word : List {pair : M.Line × M.Line // pair.1 ≠ pair.2},
        initial ∈ (definition73PhysicalOpenGapCollisionWordBranch
          he labels 0 (query : ℝ) word).source) ∧
      ∀ word : List {pair : M.Line × M.Line // pair.1 ≠ pair.2},
        initial ∈ (definition73PhysicalOpenGapCollisionWordBranch
          he labels 0 (query : ℝ) word).source →
        definition73PhysicalOpenGapCollisionWordBranch
          he labels 0 (query : ℝ) word initial =
            input.extendedAERealization.flowMap query initial
  have goodAE : ∀ᵐ initial : Configuration d M.lineCount ∂volume,
      initial ∉ input.exceptional ∧ law initial := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp input.exceptional_null,
      ae_bareExtended_allFiniteQueries_openGapWord_length_and_output (M := M) hd he,
      input.ae_extended_allQueries_physicalOpenGapCollisionBranch he]
      with initial outside rigid covered
    refine ⟨outside, ?_⟩
    intro query labels
    obtain ⟨actualWord, _length, actualSource, _actualOutput⟩ := covered query labels
    refine ⟨⟨actualWord, actualSource⟩, ?_⟩
    intro word source
    let certificate := input.extendedCertificate initial outside
    let regular : RegularTrajectoryOn epsilon certificate.trajectory query :=
      ⟨certificate.admissible, input.extended_finiteCollisions_off_exceptional initial outside query⟩
    have chart : definition73PhysicalLineClockMeasurableEquiv labels 0 initial =
        (fun line => initial (labels line)) := by
      funext line
      change Kinetic.freeTransport (-0) (initial (labels line)) = _
      rw [neg_zero, Kinetic.freeTransport_zero]
    have gate : definition73ActualCollisionWordOpenGapGate he word
        0 (query : ℝ) (fun line => initial (labels line)) := by
      rw [definition73PhysicalOpenGapCollisionWordBranch_source] at source
      change definition73ActualCollisionWordOpenGapGate he word
        0 (query : ℝ) (definition73PhysicalLineClockMeasurableEquiv labels 0 initial) at source
      rwa [chart] at source
    have output := (rigid certificate query regular labels word gate).2
    rw [ModifiedDynamicsAERealization.flowMap,
      input.extendedAERealization.flowMapWithFallback_apply_of_not_mem
      (fun _ state => state) query initial outside]
    change (definition73PhysicalLineClockMeasurableEquiv labels (query : ℝ)).symm
      (definition73ActualCollisionWordBranch he word
        (definition73PhysicalLineClockMeasurableEquiv labels 0 initial)) =
          certificate.trajectory query
    rw [chart, output, MeasurableEquiv.symm_apply_apply]
  let bad : Set (Configuration d M.lineCount) :=
    {initial | ¬ (initial ∉ input.exceptional ∧ law initial)}
  have badNull : volume bad = 0 := by
    apply measure_eq_zero_iff_ae_notMem.mpr
    simpa only [bad, Set.mem_ofPred_eq, not_not] using goodAE
  let good : Set (Configuration d M.lineCount) := (toMeasurable volume bad)ᶜ
  have goodProperty : ∀ initial ∈ good, initial ∉ input.exceptional ∧ law initial := by
    intro initial inside
    by_contra failed
    exact inside (subset_toMeasurable volume bad failed)
  refine ⟨good, (measurableSet_toMeasurable volume bad).compl, ?_,
    fun initial inside => (goodProperty initial inside).1,
    fun initial inside => (goodProperty initial inside).2⟩
  change volume ((toMeasurable volume bad)ᶜ)ᶜ = 0
  rw [compl_compl, measure_toMeasurable, badNull]

end

end Boltzmann.HardSphere.Proposition45AlexanderAERegularityInput
