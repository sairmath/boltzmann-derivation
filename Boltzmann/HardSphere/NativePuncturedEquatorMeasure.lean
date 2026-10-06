module

public import Boltzmann.HardSphere.NativeAnnularEquatorIdentity
public import Boltzmann.HardSphere.NativeZeroOffsetLeftMeasure
public import Boltzmann.HardSphere.PuncturedCompactAnnularExtension
public import Boltzmann.HardSphere.NativeZeroOffsetRightMeasure
public import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.NNReal

/-!
# Equality of the actual native incidence measures on nonzero velocities


Locked arXiv:2408.07818v3, Proposition 9.3(2), Case 3, printed
pages 81--82, the equator step following (9.43). Both measures here are
the independently constructed native incidence pushforwards, pulled back
along the literal inclusion of the punctured paired space.

Their regularity is derived. The punctured space is open, locally compact
and second countable. Compact subtype images have finite left incidence
mass by the actual native ball bound, and finite right incidence mass by
the actual compact annular bound. Local finiteness and sigma compactness
therefore give regularity on the punctured space.

Every nonnegative compact continuous test has a genuine compact real
annular extension. The proved compact-annular equator identity compares
its two ambient lower integrals. Subtype-comap and support identities
transport that equality back to the original compact test. Its real
integrability is derived from compact support, and regular-measure
extensionality gives equality of the two punctured measures.

No regularity, test law, integrability or measure equality is assumed.
The zero-velocity fibers are not removed here: equality on the full paired
space requires their separate proved nullity laws. Native measures,
including the dimension-two perpendicular sphere, remain unchanged.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.NativePuncturedEquatorMeasure

open MeasureTheory Set NativeZeroOffsetLeftMeasure NativeZeroOffsetRightMeasure
open scoped ENNReal NNReal CompactlySupported

noncomputable section

/-- The two actual native incidence measures agree on the literal
punctured paired subtype. Compact finiteness, regularity and the testing
identity are all derived, not supplied as additional hypotheses. -/
theorem comap_incidenceMeasure_eq_rightIncidenceMeasure
    {d : ℕ} (hd : 2 ≤ d) (n0 : CollisionNormal d) :
    (incidenceMeasure n0).comap
        (Subtype.val : {p : CollisionNormal d × Velocity d | p.2 ≠ 0} →
          CollisionNormal d × Velocity d) =
      (rightIncidenceMeasure n0).comap
        (Subtype.val : {p : CollisionNormal d × Velocity d | p.2 ≠ 0} →
          CollisionNormal d × Velocity d) := by
  let X := CollisionNormal d × Velocity d
  let U : Set X := {p | p.2 ≠ 0}
  let left : Measure U := (incidenceMeasure n0).comap (Subtype.val : U → X)
  let right : Measure U := (rightIncidenceMeasure n0).comap (Subtype.val : U → X)
  have openU : IsOpen U := isClosed_singleton.isOpen_compl.preimage continuous_snd
  have embedded : MeasurableEmbedding (Subtype.val : U → X) :=
    MeasurableEmbedding.subtype_coe openU.measurableSet
  letI : LocallyCompactSpace U := openU.locallyCompactSpace
  letI : SigmaCompactSpace U := inferInstance
  letI : IsFiniteMeasureOnCompacts left :=
    IsFiniteMeasureOnCompacts.comap' (incidenceMeasure n0)
      (f := (Subtype.val : U → X)) continuous_subtype_val embedded
  letI : IsFiniteMeasureOnCompacts right := {
    lt_top_of_isCompact := by
      intro K hK
      change (rightIncidenceMeasure n0).comap (Subtype.val : U → X) K < ∞
      rw [embedded.comap_apply]
      apply rightIncidenceMeasure_compact_lt_top n0 (hK.image continuous_subtype_val)
      rintro p ⟨u, _hu, rfl⟩
      exact u.property
  }
  letI : IsLocallyFiniteMeasure left := inferInstance
  letI : IsLocallyFiniteMeasure right := inferInstance
  letI : Measure.Regular left := inferInstance
  letI : Measure.Regular right := inferInstance
  change left = right
  apply Measure.ext_of_integral_eq_on_compactlySupported_nnreal
  intro f
  obtain ⟨G, a, continuousG, compactG, ha, agrees, vanishes⟩ :=
    PuncturedCompactAnnularExtension.exists_real_compact_annular_extension f
  have measurableG : Measurable (fun p : X => ENNReal.ofReal (G p)) :=
    continuousG.measurable.ennreal_ofReal
  have supported : Function.support (fun p : X => ENNReal.ofReal (G p)) ⊆ U := by
    intro p hp
    change p.2 ≠ 0
    intro zero
    have small : ‖p.2‖ < a := by simpa only [zero, norm_zero] using ha
    have vanish := vanishes p.1 p.2 small
    apply hp
    change ENNReal.ofReal (G (p.1, p.2)) = 0
    rw [vanish, ENNReal.ofReal_zero]
  have ambientIdentity :
      (∫⁻ p : X, ENNReal.ofReal (G p) ∂incidenceMeasure n0) =
        ∫⁻ p : X, ENNReal.ofReal (G p) ∂rightIncidenceMeasure n0 := by
    rw [lintegral_incidenceMeasure n0 measurableG,
      lintegral_rightIncidenceMeasure n0 measurableG]
    exact NativeAnnularEquatorIdentity.lintegral_native_perpendicular_eq_equator
      hd n0 continuousG compactG ha vanishes
  have toAmbient (mu : Measure X) :
      (∫⁻ p : U, ENNReal.ofReal (f p : ℝ) ∂mu.comap (Subtype.val : U → X)) =
        ∫⁻ p : X, ENNReal.ofReal (G p) ∂mu := by
    calc
      (∫⁻ p : U, ENNReal.ofReal (f p : ℝ) ∂mu.comap (Subtype.val : U → X)) =
          ∫⁻ p : U, ENNReal.ofReal (G p) ∂mu.comap (Subtype.val : U → X) :=
        lintegral_congr (fun p => congrArg ENNReal.ofReal (agrees p).symm)
      _ = ∫⁻ p : X in U, ENNReal.ofReal (G p) ∂mu :=
        lintegral_subtype_comap (μ := mu) openU.measurableSet
          (fun p : X => ENNReal.ofReal (G p))
      _ = ∫⁻ p : X, ENNReal.ofReal (G p) ∂mu :=
        setLIntegral_eq_of_support_subset supported
  have lowerIdentity :
      (∫⁻ p : U, ENNReal.ofReal (f p : ℝ) ∂left) =
        ∫⁻ p : U, ENNReal.ofReal (f p : ℝ) ∂right :=
    (toAmbient (incidenceMeasure n0)).trans
      (ambientIdentity.trans (toAmbient (rightIncidenceMeasure n0)).symm)
  have continuousReal : Continuous (fun p : U => (f p : ℝ)) :=
    NNReal.continuous_coe.comp f.continuous
  have compactReal : HasCompactSupport (fun p : U => (f p : ℝ)) :=
    f.hasCompactSupport.comp_left (g := fun r : ℝ≥0 => (r : ℝ)) rfl
  have leftL1 : Integrable (fun p : U => (f p : ℝ)) left :=
    continuousReal.integrable_of_hasCompactSupport compactReal
  have rightL1 : Integrable (fun p : U => (f p : ℝ)) right :=
    continuousReal.integrable_of_hasCompactSupport compactReal
  rw [integral_eq_lintegral_of_nonneg_ae
    (Filter.Eventually.of_forall fun p : U => (f p).coe_nonneg) leftL1.aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae
      (Filter.Eventually.of_forall fun p : U => (f p).coe_nonneg) rightL1.aestronglyMeasurable]
  exact congrArg ENNReal.toReal lowerIdentity

end

end Boltzmann.HardSphere.NativePuncturedEquatorMeasure
