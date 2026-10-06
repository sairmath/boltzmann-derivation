module

public import Boltzmann.Molecule.Definition812GeneralCutPhaseEmbedding
public import Mathlib.Topology.Homeomorph.Defs
public import Mathlib.MeasureTheory.Integral.Lebesgue.Map

/-!
# Exact phase-image equivalence and a measure-equality criterion

The actual source phase reader is an equivalence onto precisely the
assignments satisfying the proved new-fixed-copy equations. Its explicit
inverse retains every original star edge, empty edge and inherited fixed
parameter. The equivalence is both homeomorphic and measurable; its image
is closed, as the fixed-point set of the continuous recovery/reconstruction
map.

For ANY source measure the reader pushforward recovers exactly that measure.
Conversely, a target measure is that pushforward if its recovered marginal
is the source measure and its new-copy equations hold almost everywhere.
This implication is proved using the actual inverse, not assumed as an
operator identity. An arbitrary SAME joint test of source and target is
transported without replacing it by a product test.

No assertion is made that a particular singular cut measure satisfies the
criterion. In particular, a support computation alone does not establish
the recovered marginal. The implemented endpoint-complete anchor is not
identified with the paper's external-bottom prescription.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence.OvSegment.GeneralCutPhaseImageMeasure

open Classical MeasureTheory GeneralCutLinePath GeneralCutPhaseReader GeneralCutPhaseEmbedding
open scoped ENNReal

noncomputable section

variable {M : RawIncidence}
variable (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
  (selection : Finset M.Atom) (d : ℕ)

local notation "Cut" => generalCutIncidence hpath hacyclic selection
local notation "Source" => Definition73AllEdgePhaseConfiguration d M
local notation "Target" => Definition73AllEdgePhaseConfiguration d Cut
local notation "reader" => generalCutPhaseReader hpath hacyclic selection d
local notation "recover" => recoverOriginalPhases hpath hacyclic selection d
local notation "Agrees" => NewFixedCopiesAgree hpath hacyclic selection d

/-- The actual constrained image, without any condition on inherited
fixed parameters or on the original bond phases. -/
abbrev GeneralCutPhaseImage := {target : Target // Agrees target}

/-- Explicit bijection to the actual image, using the proved two inverse
identities rather than cardinality or assumed injectivity. -/
def generalCutPhaseImageEquiv : Source ≃ GeneralCutPhaseImage hpath hacyclic selection d where
  toFun source := ⟨reader source, newFixedCopiesAgree_reader hpath hacyclic selection d source⟩
  invFun target := recover target.val
  left_inv := recoverOriginalPhases_reader hpath hacyclic selection d
  right_inv target := Subtype.ext
    (generalCutPhaseReader_recover_of_agree hpath hacyclic selection d target.val target.property)

/-- Both directions are continuous on exactly the original carrier and
the subspace topology of the actual image. -/
def generalCutPhaseImageHomeomorph :
    Source ≃ₜ GeneralCutPhaseImage hpath hacyclic selection d where
  toEquiv := generalCutPhaseImageEquiv hpath hacyclic selection d
  continuous_toFun :=
    (continuous_generalCutPhaseReader hpath hacyclic selection d).subtype_mk
      (newFixedCopiesAgree_reader hpath hacyclic selection d)
  continuous_invFun :=
    (continuous_recoverOriginalPhases hpath hacyclic selection d).comp continuous_subtype_val

/-- The same explicit bijection is measurable for the inherited measurable
subspace structure; no measure is chosen to define this equivalence. -/
def generalCutPhaseImageMeasurableEquiv :
    Source ≃ᵐ GeneralCutPhaseImage hpath hacyclic selection d where
  toEquiv := generalCutPhaseImageEquiv hpath hacyclic selection d
  measurable_toFun :=
    (measurable_generalCutPhaseReader hpath hacyclic selection d).subtype_mk
  measurable_invFun :=
    (measurable_recoverOriginalPhases hpath hacyclic selection d).comp measurable_subtype_coe

/-- The new-copy equations are precisely the fixed-point equations for
the actual continuous recovery/reconstruction retraction. -/
theorem newFixedCopiesAgree_iff_reader_recover (target : Target) :
    Agrees target ↔ reader (recover target) = target := by
  constructor
  · exact generalCutPhaseReader_recover_of_agree hpath hacyclic selection d target
  · intro fixed
    rw [← fixed]
    exact newFixedCopiesAgree_reader hpath hacyclic selection d (recover target)

/-- The image is closed in the actual ambient cut phase space. This is
not a statement about support or concentration of any particular measure. -/
theorem isClosed_newFixedCopiesAgree : IsClosed {target : Target | Agrees target} := by
  have same : {target : Target | Agrees target} =
      {target : Target | reader (recover target) = target} := by
    ext target
    exact newFixedCopiesAgree_iff_reader_recover hpath hacyclic selection d target
  rw [same]
  exact isClosed_eq
    ((continuous_generalCutPhaseReader hpath hacyclic selection d).comp
      (continuous_recoverOriginalPhases hpath hacyclic selection d)) continuous_id

/-- The actual reader is a measurable embedding into the ambient target,
proved through the genuine image equivalence and its closed inclusion. -/
theorem measurableEmbedding_generalCutPhaseReader : MeasurableEmbedding reader := by
  exact (MeasurableEmbedding.subtype_coe
    (isClosed_newFixedCopiesAgree hpath hacyclic selection d).measurableSet).comp
      (generalCutPhaseImageMeasurableEquiv hpath hacyclic selection d).measurableEmbedding

/-- Recovering the reader pushforward gives exactly any supplied source
measure. No finiteness, sigma-finiteness or probability normalization is used. -/
theorem map_recover_map_reader (sourceMeasure : Measure Source) :
    (sourceMeasure.map reader).map recover = sourceMeasure := by
  rw [Measure.map_map
    (measurable_recoverOriginalPhases hpath hacyclic selection d)
    (measurable_generalCutPhaseReader hpath hacyclic selection d)]
  simp only [Function.comp_def, recoverOriginalPhases_reader, Measure.map_id']

/-- Every reader pushforward is concentrated on the actual new-copy image. -/
theorem ae_newFixedCopiesAgree_map_reader (sourceMeasure : Measure Source) :
    ∀ᵐ target ∂sourceMeasure.map reader, Agrees target := by
  apply (ae_map_iff
    (measurable_generalCutPhaseReader hpath hacyclic selection d).aemeasurable
    (isClosed_newFixedCopiesAgree hpath hacyclic selection d).measurableSet).mpr
  exact Filter.Eventually.of_forall
    (newFixedCopiesAgree_reader hpath hacyclic selection d)

/-- Conversely, recovery and reconstruction leave an arbitrary target
measure unchanged if its actual new-copy equations hold almost everywhere. -/
theorem map_reader_map_recover_of_ae (targetMeasure : Measure Target)
    (agree : ∀ᵐ target ∂targetMeasure, Agrees target) :
    (targetMeasure.map recover).map reader = targetMeasure := by
  rw [Measure.map_map
    (measurable_generalCutPhaseReader hpath hacyclic selection d)
    (measurable_recoverOriginalPhases hpath hacyclic selection d)]
  calc
    targetMeasure.map (reader ∘ recover) = targetMeasure.map id := by
      apply Measure.map_congr
      filter_upwards [agree] with target constraint
      exact generalCutPhaseReader_recover_of_agree hpath hacyclic selection d target constraint
    _ = targetMeasure := Measure.map_id

/-- Genuine equality criterion: recovery of the SAME source marginal and
AE actual new-copy equations suffice to identify the entire target measure.
Neither desired equality nor any unproved cut-measure support is assumed. -/
theorem targetMeasure_eq_map_reader_of_recover_and_ae
    (sourceMeasure : Measure Source) (targetMeasure : Measure Target)
    (recovered : targetMeasure.map recover = sourceMeasure)
    (agree : ∀ᵐ target ∂targetMeasure, Agrees target) :
    targetMeasure = sourceMeasure.map reader := by
  rw [← recovered]
  exact (map_reader_map_recover_of_ae hpath hacyclic selection d targetMeasure agree).symm

/-- The marginal and image conditions are also necessary. In particular,
the image condition alone is not asserted to determine a measure. -/
theorem targetMeasure_eq_map_reader_iff
    (sourceMeasure : Measure Source) (targetMeasure : Measure Target) :
    targetMeasure = sourceMeasure.map reader ↔
      targetMeasure.map recover = sourceMeasure ∧
        (∀ᵐ target ∂targetMeasure, Agrees target) := by
  constructor
  · rintro rfl
    exact ⟨map_recover_map_reader hpath hacyclic selection d sourceMeasure,
      ae_newFixedCopiesAgree_map_reader hpath hacyclic selection d sourceMeasure⟩
  · rintro ⟨recovered, agree⟩
    exact targetMeasure_eq_map_reader_of_recover_and_ae
      hpath hacyclic selection d sourceMeasure targetMeasure recovered agree

/-- The SAME arbitrary joint test of recovered source and actual target
is transported exactly. No factorization or measurability assumption on Q
is needed, because the actual reader has been proved a measurable embedding. -/
theorem lintegral_map_reader_same_joint_test (sourceMeasure : Measure Source)
    (Q : Source × Target → ℝ≥0∞) :
    (∫⁻ target, Q (recover target, target) ∂sourceMeasure.map reader) =
      ∫⁻ source, Q (source, reader source) ∂sourceMeasure := by
  rw [(measurableEmbedding_generalCutPhaseReader hpath hacyclic selection d).lintegral_map]
  apply lintegral_congr
  intro source
  rw [recoverOriginalPhases_reader]

/-- The criterion yields the same exact joint-test identity for a target
measure supplied independently of the source reader pushforward. -/
theorem lintegral_target_same_joint_test_of_recover_and_ae
    (sourceMeasure : Measure Source) (targetMeasure : Measure Target)
    (recovered : targetMeasure.map recover = sourceMeasure)
    (agree : ∀ᵐ target ∂targetMeasure, Agrees target)
    (Q : Source × Target → ℝ≥0∞) :
    (∫⁻ target, Q (recover target, target) ∂targetMeasure) =
      ∫⁻ source, Q (source, reader source) ∂sourceMeasure := by
  rw [targetMeasure_eq_map_reader_of_recover_and_ae
    hpath hacyclic selection d sourceMeasure targetMeasure recovered agree]
  exact lintegral_map_reader_same_joint_test hpath hacyclic selection d sourceMeasure Q

end
end Boltzmann.Molecule.RawIncidence.OvSegment.GeneralCutPhaseImageMeasure
