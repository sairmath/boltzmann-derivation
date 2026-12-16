module

public import Boltzmann.HardSphere.ModifiedAEFiniteHistoryUniqueness
public import Boltzmann.HardSphere.ExtendedAESelectionIndependence
public import Boltzmann.Molecule.BareModifiedFiniteHistoryNullImage

/-!
# Actual raw-fiber selection invariance from proved finite-history uniqueness

Locked source: arXiv:2408.07818v3, Definition 3.15, Remark 3.16,
Definition 4.3, Proposition 4.5 and Appendix A, printed pages
29--30, 35--36 and 186--188. The two selections obey the SAME rule.

Proved finite-history uniqueness identifies their input maps AE.
Their actual finite-word null-image theorems then remove BOTH
images of the input disagreement set, yielding genuine raw-fiber
equivalences at a fixed query. Both maps keep the literal original
initial state; no quotient or alternative density is introduced.

On ONE output AE set, all real input densities have equal literal
sums AND equivalent summability. Summability is transported through
the actual equivalence, not inferred from the equality of totalized
sums. No convergence, measurability or integral law is postulated.

The concrete T consumer uses only the guarded Alexander input's
selected finite histories and common exceptional sets. It does not
use its well-definedness/uniqueness fields. Both inputs have the
SAME original size reading and SAME context, including its oracle;
no comparison of different governing rules is claimed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

open scoped NNReal

namespace Boltzmann.HardSphere.ModifiedDynamicsAERealization

open Boltzmann.Molecule MeasureTheory

noncomputable section

/-- Actual finite-history uniqueness and BOTH derived null-image laws
give original-input-preserving raw-fiber transport at a fixed query,
simultaneously for every real density and its summability predicate. -/
theorem ae_rawFiber_transport_of_finiteCollisions
    {M : RawIncidence} {d : ℕ} (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon)
    {Pro : ModifiedGoverningProperty d M.lineCount epsilon}
    (first second : ModifiedDynamicsAERealization epsilon Pro) (query : ℝ≥0)
    (firstFinite : ∀ initial (outside : initial ∉ first.exceptional),
      (collisionTimesUpTo epsilon (first.certificate initial outside).trajectory query).Finite)
    (secondFinite : ∀ initial (outside : initial ∉ second.exceptional),
      (collisionTimesUpTo epsilon (second.certificate initial outside).trajectory query).Finite) :
    ∀ᵐ output : Configuration d M.lineCount ∂volume,
      ∃ equiv : {initial // first.flowMap query initial = output} ≃
          {initial // second.flowMap query initial = output},
        (∀ initial, (equiv initial).1 = initial.1) ∧
        (∀ initial, (equiv.symm initial).1 = initial.1) ∧
        ∀ density : Configuration d M.lineCount → ℝ,
          ((∑' initial : {initial // first.flowMap query initial = output}, density initial.1) =
            ∑' initial : {initial // second.flowMap query initial = output}, density initial.1) ∧
          (Summable (fun initial : {initial // first.flowMap query initial = output} =>
              density initial.1) ↔
            Summable (fun initial : {initial // second.flowMap query initial = output} =>
              density initial.1)) := by
  have equal := first.ae_eq_of_finiteCollisions second query firstFinite secondFinite
  have fibers := ae_rawFiber_equiv_of_nullImages volume volume
    (first.flowMap query) (second.flowMap query) equal
    (fun exceptional null => first.volume_flowMap_image_eq_zero_of_finiteCollisions
      hd he query firstFinite exceptional null)
    (fun exceptional null => second.volume_flowMap_image_eq_zero_of_finiteCollisions
      hd he query secondFinite exceptional null)
  filter_upwards [fibers] with output transported
  obtain ⟨equiv, reader, inverseReader⟩ := transported
  refine ⟨equiv, reader, inverseReader, ?_⟩
  intro density
  constructor
  · calc
      (∑' initial : {initial // first.flowMap query initial = output}, density initial.1) =
          ∑' initial : {initial // first.flowMap query initial = output},
            density (equiv initial).1 :=
        tsum_congr (fun initial => congrArg density (reader initial).symm)
      _ = ∑' initial : {initial // second.flowMap query initial = output},
            density initial.1 := equiv.tsum_eq (fun initial => density initial.1)
  · have values :
        (fun initial : {initial // first.flowMap query initial = output} =>
          density (equiv initial).1) =
        (fun initial : {initial // first.flowMap query initial = output} =>
          density initial.1) :=
      funext (fun initial => congrArg density (reader initial))
    simpa only [Function.comp_def, values] using
      (equiv.summable_iff (f := fun initial => density initial.1))

end

end Boltzmann.HardSphere.ModifiedDynamicsAERealization

namespace Boltzmann.HardSphere.Proposition45AlexanderAERegularityInput

open Boltzmann.Molecule MeasureTheory

noncomputable section

/-- The actual T raw sums and their convergence are independent of the
guarded finite-history certificate selection for the SAME context/reading.
No supplied Alexander uniqueness field or T-map measurability is used. -/
theorem ae_truncatedAE_rawFiber_sum_and_summability_selection_independent
    {M : RawIncidence} {d : ℕ} (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon)
    {tau : ℝ≥0} {Lambda Gamma : ℕ} {reading : Definition43ClusterSizeReading}
    {context : Definition43TruncationContext d M.lineCount epsilon tau Lambda Gamma}
    (first second : Proposition45AlexanderAERegularityInput reading context) (query : ℝ≥0) :
    ∀ᵐ output : Configuration d M.lineCount ∂volume,
      ∀ density : Configuration d M.lineCount → ℝ,
        ((∑' initial : {initial // first.truncatedAERealization.flowMap query initial = output},
            density initial.1) =
          ∑' initial : {initial // second.truncatedAERealization.flowMap query initial = output},
            density initial.1) ∧
        (Summable (fun initial :
            {initial // first.truncatedAERealization.flowMap query initial = output} =>
              density initial.1) ↔
          Summable (fun initial :
            {initial // second.truncatedAERealization.flowMap query initial = output} =>
              density initial.1)) := by
  have transported := first.truncatedAERealization.ae_rawFiber_transport_of_finiteCollisions
    hd he second.truncatedAERealization query
    (fun initial outside => first.truncated_finiteCollisions_off_exceptional initial outside query)
    (fun initial outside => second.truncated_finiteCollisions_off_exceptional initial outside query)
  filter_upwards [transported] with output fibers
  obtain ⟨_equiv, _reader, _inverseReader, allDensities⟩ := fibers
  exact allDensities

end

end Boltzmann.HardSphere.Proposition45AlexanderAERegularityInput
