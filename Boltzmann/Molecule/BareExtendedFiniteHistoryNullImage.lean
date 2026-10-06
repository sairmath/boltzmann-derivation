module

public import Boltzmann.Molecule.PhysicalOpenGapWordNullImage
public import Boltzmann.HardSphere.ExtendedAEFiniteHistoryCoverage

/-!
# Fixed-query null images of all bare finite E histories

Locked source: arXiv:2408.07818v3, Remark 3.16, Definition 4.1 and
the complete Proposition 4.5 proof in Appendix A, printed pages 30,
35 and 186--188. Every supplied E-certificate with finite history through
a FIXED query lies on some genuine finite physical open-gap branch.
There are countably many such original words, and each source-restricted
branch sends arbitrary outer-null sets to outer-null sets.

Consequently the relational query image over ALL those certificates is
outer-null. No certificate selection is made measurable; no genericity,
Alexander input, associated reduction or uniform word bound is needed
for that relational theorem. The query's incoming convention is retained.

For the corrected AE Alexander input, a separate corollary covers its
specific identity-fallback raw map: good states have actual finite
histories, while bad states remain in the original null input set under
identity. No arbitrary-fallback null-image claim or common output-null
set over all times is made. No integral law is assumed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open HardSphere MeasureTheory Set
open scoped NNReal

noncomputable section

/-- At a FIXED query, the relational physical image over ALL supplied
finite E-histories of an arbitrary outer-null initial set is outer-null. -/
theorem volume_bareExtended_finiteHistory_physicalQuery_image_eq_zero
    {M : RawIncidence} {d : ℕ} (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon)
    (query : ℝ≥0) (exceptional : Set (Configuration d M.lineCount))
    (hexceptional : volume exceptional = 0) :
    volume {output : Configuration d M.lineCount |
      ∃ initial ∈ exceptional,
        ∃ (certificate : ExtendedDynamicsCertificate epsilon initial)
          (_regular : RegularTrajectoryOn epsilon certificate.trajectory query),
          output = certificate.trajectory query} = 0 := by
  let labels : NormalizedLineLabeling M := Identity.equivFin
  let Word := List {pair : M.Line × M.Line // pair.1 ≠ pair.2}
  let branch (word : Word) :=
    definition73PhysicalOpenGapCollisionWordBranch (d := d) he labels 0 (query : ℝ) word
  let image (word : Word) : Set (Configuration d M.lineCount) :=
    branch word '' (exceptional ∩ (branch word).source)
  have imageNull (word : Word) : volume (image word) = 0 :=
    volume_definition73PhysicalOpenGapCollisionWordBranch_image_inter_source_eq_zero
      hd he labels 0 (query : ℝ) word exceptional hexceptional
  have unionNull : volume (⋃ word : Word, image word) = 0 :=
    measure_iUnion_null imageNull
  apply measure_mono_null (t := ⋃ word : Word, image word) ?_ unionNull
  rintro output ⟨initial, initialIn, certificate, regular, rfl⟩
  obtain ⟨word, _length, gate, output⟩ :=
    certificate.physicalQuery_collisionWord_of_regularTrajectoryOn labels query regular
  have chart : definition73PhysicalLineClockMeasurableEquiv labels 0 initial =
      (fun line => initial (labels line)) := by
    funext line
    change Kinetic.freeTransport (-0) (initial (labels line)) = _
    rw [neg_zero, Kinetic.freeTransport_zero]
  have source : initial ∈ (branch word).source := by
    change initial ∈ (definition73PhysicalOpenGapCollisionWordBranch
      he labels 0 (query : ℝ) word).source
    rw [definition73PhysicalOpenGapCollisionWordBranch_source]
    change definition73ActualCollisionWordOpenGapGate he word
      0 (query : ℝ) (definition73PhysicalLineClockMeasurableEquiv labels 0 initial)
    rw [chart]
    exact gate
  apply Set.mem_iUnion.mpr
  refine ⟨word, initial, ⟨initialIn, source⟩, ?_⟩
  change (definition73PhysicalLineClockMeasurableEquiv labels (query : ℝ)).symm
    (definition73ActualCollisionWordBranch he word
      (definition73PhysicalLineClockMeasurableEquiv labels 0 initial)) =
        certificate.trajectory query
  rw [chart, output, MeasurableEquiv.symm_apply_apply]

end

end Boltzmann.Molecule

namespace Boltzmann.HardSphere.Proposition45AlexanderAERegularityInput

open Boltzmann.Molecule MeasureTheory Set
open scoped NNReal

noncomputable section

/-- The selected raw E-map with its SPECIFIC identity fallback preserves
outer-null forward images at every fixed query. Bad-state values stay in
the null input set itself; no bad-state certificate is used. -/
theorem volume_extendedAEFlowMap_image_eq_zero
    {M : RawIncidence} {d : ℕ} (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon)
    {tau : ℝ≥0} {Lambda Gamma : ℕ} {reading : Definition43ClusterSizeReading}
    {context : Definition43TruncationContext d M.lineCount epsilon tau Lambda Gamma}
    (input : Proposition45AlexanderAERegularityInput reading context)
    (query : ℝ≥0) (exceptional : Set (Configuration d M.lineCount))
    (hexceptional : volume exceptional = 0) :
    volume (input.extendedAERealization.flowMap query '' exceptional) = 0 := by
  classical
  let reached : Set (Configuration d M.lineCount) :=
    {output | ∃ initial ∈ exceptional,
      ∃ (certificate : ExtendedDynamicsCertificate epsilon initial)
        (_regular : RegularTrajectoryOn epsilon certificate.trajectory query),
        output = certificate.trajectory query}
  have reachedNull : volume reached = 0 :=
    volume_bareExtended_finiteHistory_physicalQuery_image_eq_zero hd he query exceptional hexceptional
  apply measure_mono_null (t := reached ∪ exceptional) ?_
    (measure_union_null reachedNull hexceptional)
  rintro output ⟨initial, initialIn, rfl⟩
  by_cases outside : initial ∉ input.exceptional
  · apply Or.inl
    let certificate := input.extendedCertificate initial outside
    let regular : RegularTrajectoryOn epsilon certificate.trajectory query :=
      ⟨certificate.admissible, input.extended_finiteCollisions_off_exceptional initial outside query⟩
    refine ⟨initial, initialIn, certificate, regular, ?_⟩
    exact input.extendedAERealization.flowMapWithFallback_apply_of_not_mem
      (fun _ state => state) query initial outside
  · apply Or.inr
    have fallback : input.extendedAERealization.flowMap query initial = initial := by
      simp only [ModifiedDynamicsAERealization.flowMap,
        ModifiedDynamicsAERealization.flowMapWithFallback, extendedAERealization, dite_eq_right outside]
    rw [fallback]
    exact initialIn

end

end Boltzmann.HardSphere.Proposition45AlexanderAERegularityInput
