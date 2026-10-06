module

public import Boltzmann.HardSphere.BareModifiedFiniteHistoryCollisionWord
public import Boltzmann.Molecule.PhysicalCollisionWordNullImage
public import Boltzmann.HardSphere.ExtendedAEFiniteHistoryCoverage

/-!
# Fixed-query null images of arbitrary finite modified histories

Locked source: arXiv:2408.07818v3, Definitions 3.7 and 3.15, Remark 3.16,
Definition 4.3 and the complete Proposition 4.5 proof in Appendix A,
printed pages 27, 29--30, 35 and 186--188. Every actual finite modified
history for an ARBITRARY governing property is covered by an unrestricted
genuine finite physical word. Countably many such source-restricted words
send every outer-null input set to outer-null output sets.

This proves relational nullity over all finite certificates, without
choosing a measurable history and without promoting ignored contacts to
events. The generic identity-fallback AE realization consequently has
null forward images whenever its selected good trajectories have finite
history through the FIXED query. The corrected Alexander input supplies
that premise for the actual T map with its original size reading.

Neither a word-source converse nor T measurability, a governing-dependent
partition, integral preservation, an E-only open-gap gate, a BFK bound,
or an arbitrary-fallback null-image assertion is used or obtained.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open HardSphere MeasureTheory Set
open scoped NNReal

noncomputable section

/-- At a fixed query, ALL finite supplied histories for the SAME arbitrary
governing rule send a null initial set to an outer-null relational image. -/
theorem volume_bareModified_finiteHistory_physicalQuery_image_eq_zero
    {M : RawIncidence} {d : ℕ} (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon)
    {Pro : ModifiedGoverningProperty d M.lineCount epsilon}
    (query : ℝ≥0) (exceptional : Set (Configuration d M.lineCount))
    (hexceptional : volume exceptional = 0) :
    volume {output : Configuration d M.lineCount |
      ∃ initial ∈ exceptional,
        ∃ (certificate : ModifiedDynamicsCertificate epsilon Pro initial)
          (_regular : RegularTrajectoryOn epsilon certificate.trajectory query),
          output = certificate.trajectory query} = 0 := by
  let labels : NormalizedLineLabeling M := Identity.equivFin
  let Word := List {pair : M.Line × M.Line // pair.1 ≠ pair.2}
  let branch (word : Word) :=
    definition73PhysicalCollisionWordBranch (d := d) he labels 0 (query : ℝ) word
  let image (word : Word) : Set (Configuration d M.lineCount) :=
    branch word '' (exceptional ∩ (branch word).source)
  have imageNull (word : Word) : volume (image word) = 0 :=
    volume_definition73PhysicalCollisionWordBranch_image_inter_source_eq_zero
      hd he labels 0 (query : ℝ) word exceptional hexceptional
  have unionNull : volume (⋃ word : Word, image word) = 0 :=
    measure_iUnion_null imageNull
  apply measure_mono_null (t := ⋃ word : Word, image word) ?_ unionNull
  rintro output ⟨initial, initialIn, certificate, regular, rfl⟩
  obtain ⟨word, _length, admitted, output⟩ :=
    certificate.physicalQuery_unrestrictedCollisionWord_of_regularTrajectoryOn labels query regular
  have chart : definition73PhysicalLineClockMeasurableEquiv labels 0 initial =
      (fun line => initial (labels line)) := by
    funext line
    change Kinetic.freeTransport (-0) (initial (labels line)) = _
    rw [neg_zero, Kinetic.freeTransport_zero]
  have source : initial ∈ (branch word).source := by
    change definition73PhysicalLineClockMeasurableEquiv labels 0 initial ∈
      (definition73ActualCollisionWordBranch he word).source
    rw [chart]
    exact admitted
  apply Set.mem_iUnion.mpr
  refine ⟨word, initial, ⟨initialIn, source⟩, ?_⟩
  change (definition73PhysicalLineClockMeasurableEquiv labels (query : ℝ)).symm
    (definition73ActualCollisionWordBranch he word
      (definition73PhysicalLineClockMeasurableEquiv labels 0 initial)) =
        certificate.trajectory query
  rw [chart, output, MeasurableEquiv.symm_apply_apply]

end

end Boltzmann.Molecule

namespace Boltzmann.HardSphere.ModifiedDynamicsAERealization

open Boltzmann.Molecule MeasureTheory Set
open scoped NNReal

noncomputable section

/-- The specific identity-fallback raw map of any guarded modified dynamics
preserves outer-null forward images at a fixed query when its actual
selected good trajectories have finite collision history through it. -/
theorem volume_flowMap_image_eq_zero_of_finiteCollisions
    {M : RawIncidence} {d : ℕ} (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon)
    {Pro : ModifiedGoverningProperty d M.lineCount epsilon}
    (realization : ModifiedDynamicsAERealization epsilon Pro) (query : ℝ≥0)
    (finiteHistory : ∀ initial (outside : initial ∉ realization.exceptional),
      (collisionTimesUpTo epsilon (realization.certificate initial outside).trajectory query).Finite)
    (exceptional : Set (Configuration d M.lineCount))
    (hexceptional : volume exceptional = 0) :
    volume (realization.flowMap query '' exceptional) = 0 := by
  classical
  let reached : Set (Configuration d M.lineCount) :=
    {output | ∃ initial ∈ exceptional,
      ∃ (certificate : ModifiedDynamicsCertificate epsilon Pro initial)
        (_regular : RegularTrajectoryOn epsilon certificate.trajectory query),
        output = certificate.trajectory query}
  have reachedNull : volume reached = 0 :=
    volume_bareModified_finiteHistory_physicalQuery_image_eq_zero
      hd he query exceptional hexceptional
  apply measure_mono_null (t := reached ∪ exceptional) ?_
    (measure_union_null reachedNull hexceptional)
  rintro output ⟨initial, initialIn, rfl⟩
  by_cases outside : initial ∉ realization.exceptional
  · apply Or.inl
    let certificate := realization.certificate initial outside
    let regular : RegularTrajectoryOn epsilon certificate.trajectory query :=
      ⟨certificate.admissible, finiteHistory initial outside⟩
    refine ⟨initial, initialIn, certificate, regular, ?_⟩
    exact realization.flowMapWithFallback_apply_of_not_mem
      (fun _ state => state) query initial outside
  · apply Or.inr
    have fallback : realization.flowMap query initial = initial := by
      simp only [flowMap, flowMapWithFallback, dite_eq_right outside]
    rw [fallback]
    exact initialIn

end

end Boltzmann.HardSphere.ModifiedDynamicsAERealization

namespace Boltzmann.HardSphere.Proposition45AlexanderAERegularityInput

open Boltzmann.Molecule MeasureTheory Set
open scoped NNReal

noncomputable section

/-- The actual T-map with its original Definition-4.3 size reading and
specific identity fallback sends every outer-null input set to a null
image at a fixed query. Its finite-history premise comes from the supplied
guarded Alexander input, not an E-only contact trigger or ordinary BFK. -/
theorem volume_truncatedAEFlowMap_image_eq_zero
    {M : RawIncidence} {d : ℕ} (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon)
    {tau : ℝ≥0} {Lambda Gamma : ℕ} {reading : Definition43ClusterSizeReading}
    {context : Definition43TruncationContext d M.lineCount epsilon tau Lambda Gamma}
    (input : Proposition45AlexanderAERegularityInput reading context)
    (query : ℝ≥0) (exceptional : Set (Configuration d M.lineCount))
    (hexceptional : volume exceptional = 0) :
    volume (input.truncatedAERealization.flowMap query '' exceptional) = 0 := by
  exact input.truncatedAERealization.volume_flowMap_image_eq_zero_of_finiteCollisions
    hd he query (fun initial outside =>
      input.truncated_finiteCollisions_off_exceptional initial outside query)
    exceptional hexceptional

end

end Boltzmann.HardSphere.Proposition45AlexanderAERegularityInput
