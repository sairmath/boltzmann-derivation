module

public import Boltzmann.HardSphere.ModifiedAEPhysicalCollisionWordCoverage
public import Mathlib.Data.Set.Countable

/-!
# Every raw fiber of selected finite modified histories is countable

Locked source: arXiv:2408.07818v3, equation (3.4), Remark 3.16 and
the complete Proposition 4.5 proof in Appendix A, printed pages 30 and
186--188. Fix an output and query. Each initial state of a finite actual
certificate must equal the genuine partial inverse of one of countably
many original collision words at that output. This directly proves
countability of the relational input fiber over ALL such certificates.

For an identity-fallback guarded selection, a bad input can contribute
only the original output itself. Therefore the FULL literal raw fiber is
countable at EVERY output, not merely output-AE. Only bounded-horizon
finiteness on the selected good histories is required; there is no global
collision bound, fiber finiteness, convergence of fiber sums, measurable
selection or governing-dependent partition conclusion.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open HardSphere Set
open scoped NNReal

noncomputable section

/-- Every input of a finite actual certificate reaching a fixed output is
one of the countably many exact inverse-word candidates. -/
theorem countable_bareModified_finiteHistory_physicalQuery_fiber
    {M : RawIncidence} {d : ℕ} {epsilon : ℝ} (he : 0 < epsilon)
    {Pro : ModifiedGoverningProperty d M.lineCount epsilon}
    (query : ℝ≥0) (output : Configuration d M.lineCount) :
    {initial : Configuration d M.lineCount |
      ∃ (certificate : ModifiedDynamicsCertificate epsilon Pro initial)
        (_regular : RegularTrajectoryOn epsilon certificate.trajectory query),
        certificate.trajectory query = output}.Countable := by
  let labels : NormalizedLineLabeling M := Identity.equivFin
  let Word := List {pair : M.Line × M.Line // pair.1 ≠ pair.2}
  let branch (word : Word) :=
    definition73PhysicalCollisionWordBranch (d := d) he labels 0 (query : ℝ) word
  apply (Set.countable_range (fun word : Word => (branch word).symm output)).mono
  rintro initial ⟨certificate, regular, reaches⟩
  obtain ⟨word, _length, source, value⟩ :=
    certificate.physicalQuery_unrestrictedPhysicalCollisionWord_of_regularTrajectoryOn
      labels query regular
  refine ⟨word, ?_⟩
  have exactOutput : branch word initial = output := value.trans reaches
  rw [← exactOutput]
  exact (branch word).left_inv source

end

end Boltzmann.Molecule

namespace Boltzmann.HardSphere.ModifiedDynamicsAERealization

open Boltzmann.Molecule Set
open scoped NNReal

noncomputable section

/-- EVERY output has a countable full raw fiber: actual finite histories
give countably many inverse-word candidates, and identity fallback adds
at most the output itself. Countable does not mean finite or summable. -/
theorem countable_rawFiber_of_finiteCollisions
    {M : RawIncidence} {d : ℕ} {epsilon : ℝ} (he : 0 < epsilon)
    {Pro : ModifiedGoverningProperty d M.lineCount epsilon}
    (realization : ModifiedDynamicsAERealization epsilon Pro) (query : ℝ≥0)
    (finiteHistory : ∀ initial (outside : initial ∉ realization.exceptional),
      (collisionTimesUpTo epsilon (realization.certificate initial outside).trajectory query).Finite)
    (output : Configuration d M.lineCount) :
    Countable {initial // realization.flowMap query initial = output} := by
  let actualFiber : Set (Configuration d M.lineCount) :=
    {initial | ∃ (certificate : ModifiedDynamicsCertificate epsilon Pro initial)
      (_regular : RegularTrajectoryOn epsilon certificate.trajectory query),
      certificate.trajectory query = output}
  have actualCountable : actualFiber.Countable :=
    countable_bareModified_finiteHistory_physicalQuery_fiber he query output
  have candidatesCountable : (actualFiber ∪ {output}).Countable :=
    actualCountable.union (Set.countable_singleton output)
  have fiberCountable : {initial | realization.flowMap query initial = output}.Countable := by
    apply candidatesCountable.mono
    intro initial reaches
    by_cases outside : initial ∉ realization.exceptional
    · apply Or.inl
      let certificate := realization.certificate initial outside
      let regular : RegularTrajectoryOn epsilon certificate.trajectory query :=
        ⟨certificate.admissible, finiteHistory initial outside⟩
      refine ⟨certificate, regular, ?_⟩
      have reader := realization.flowMapWithFallback_apply_of_not_mem
        (fun _ state => state) query initial outside
      exact reader.symm.trans reaches
    · apply Or.inr
      have fallback : realization.flowMap query initial = initial := by
        simp only [flowMap, flowMapWithFallback, dite_eq_right outside]
      exact fallback.symm.trans reaches
  exact fiberCountable.to_subtype

end

end Boltzmann.HardSphere.ModifiedDynamicsAERealization

namespace Boltzmann.HardSphere.Proposition45AlexanderAERegularityInput

open Boltzmann.Molecule
open scoped NNReal

noncomputable section

/-- Every literal identity-fallback T fiber is countable under the actual
guarded finite-history input, without a quantitative BFK premise. -/
theorem countable_truncatedAE_rawFiber
    {M : RawIncidence} {d : ℕ} {epsilon : ℝ} (he : 0 < epsilon)
    {tau : ℝ≥0} {Lambda Gamma : ℕ} {reading : Definition43ClusterSizeReading}
    {context : Definition43TruncationContext d M.lineCount epsilon tau Lambda Gamma}
    (input : Proposition45AlexanderAERegularityInput reading context)
    (query : ℝ≥0) (output : Configuration d M.lineCount) :
    Countable {initial // input.truncatedAERealization.flowMap query initial = output} := by
  exact input.truncatedAERealization.countable_rawFiber_of_finiteCollisions
    he query (fun initial outside =>
      input.truncated_finiteCollisions_off_exceptional initial outside query) output

/-- The same EVERY-output countability for the literal E raw fiber. This
does not upgrade its output-AE absolute-summability theorem to everywhere. -/
theorem countable_extendedAE_rawFiber
    {M : RawIncidence} {d : ℕ} {epsilon : ℝ} (he : 0 < epsilon)
    {tau : ℝ≥0} {Lambda Gamma : ℕ} {reading : Definition43ClusterSizeReading}
    {context : Definition43TruncationContext d M.lineCount epsilon tau Lambda Gamma}
    (input : Proposition45AlexanderAERegularityInput reading context)
    (query : ℝ≥0) (output : Configuration d M.lineCount) :
    Countable {initial // input.extendedAERealization.flowMap query initial = output} := by
  exact input.extendedAERealization.countable_rawFiber_of_finiteCollisions
    he query (fun initial outside =>
      input.extended_finiteCollisions_off_exceptional initial outside query) output

end

end Boltzmann.HardSphere.Proposition45AlexanderAERegularityInput
