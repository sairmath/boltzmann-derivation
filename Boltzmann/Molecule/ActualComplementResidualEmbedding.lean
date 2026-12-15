module

public import Boltzmann.Molecule.ActualComplementResidualImage
public import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-!
# The actual complementary residual as a strict measurable embedding

Locked paper: Definition 7.3 and Proposition 7.5, printed pp.64--67,
and Proposition 8.14 / Remark 8.15, printed pp.72--74.

The original causal decoder, literal full residual, and complementary
projection give a jointly measurable reduced map. Its strict domain is
the exact decoded preimage of the original strict incoming stratum.
The existing full inverse after zero insertion recovers the same decoded
outputs; their complementary projection then proves strict injectivity.

Finite native phase/scalar carriers supply the standard-Borel structure.
Thus every measurable strict subevent has a measurable exact image, both
at fixed original bottom and with the complete bottom tuple retained as
a parameter. All real epsilon, natural dimensions and empty strata remain.
No volume transport, ambient AE restriction, source law or contact premise
is supplied or asserted.

-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualComplementResidualEmbedding

open Classical MeasureTheory Set
open ActualConsumedResidualSlice ActualComplementHistoryCoordinates
open ActualComplementResidualImage ActualMaskedBranchRemainder

noncomputable section

variable {M : RawIncidence} {d : ℕ}
variable (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
  (presentations : M.Definition73AtomBranchPresentationFamily) (selection : Finset M.Atom)

instance complement_standardBorel :
    StandardBorelSpace (ComplementResidual hpath presentations selection d) := by
  letI : StandardBorelSpace (PhasePoint d) := by infer_instance
  change StandardBorelSpace
    (({coordinate : M.Atom × Bool // coordinate ∉ actualConsumedMask hpath presentations selection} →
      PhasePoint d) × (M.Atom → ℝ))
  infer_instance

instance bottom_standardBorel :
    StandardBorelSpace (Definition73BottomEndPhaseConfiguration d M) := by
  letI : StandardBorelSpace (PhasePoint d) := by infer_instance
  change StandardBorelSpace (M.BottomEnd → PhasePoint d)
  infer_instance

/-- Joint measurability includes ALL original bottom phases and the actual
causal dependence of every consumed and unconsumed phase. -/
theorem measurable_reducedResidual_joint (epsilon : ℝ) :
    Measurable (fun input : Definition73BottomEndPhaseConfiguration d M ×
        ComplementResidual hpath presentations selection d =>
      reducedResidual schedule hpath presentations selection epsilon input.1 input.2) := by
  have history : Measurable (fun input : Definition73BottomEndPhaseConfiguration d M ×
      ComplementResidual hpath presentations selection d =>
        (input.1, decodedOutputs schedule hpath presentations selection input.1 input.2)) :=
    measurable_fst.prodMk (measurable_decodedOutputs schedule hpath presentations selection d)
  have printed :=
    (measurable_definition73PrintedHistoryResidual hpath presentations epsilon).comp history
  have literal : Measurable (fun input : Definition73BottomEndPhaseConfiguration d M ×
      ComplementResidual hpath presentations selection d =>
        definition73FixedBottomLiteralPrintedResidual hpath presentations epsilon input.1
          (decodedOutputs schedule hpath presentations selection input.1 input.2)) :=
    (definition73PrintedHistoryRadiusResidualMeasurableEquiv
      (M := M) (d := d) epsilon).measurable.comp printed.snd
  exact (measurable_projectResidual hpath presentations selection).comp literal

/-- The varying strict domains form one measurable original-bottom /
complement set, not merely a family of separately measurable fibers. -/
theorem measurableSet_strictStratum_joint :
    MeasurableSet {input : Definition73BottomEndPhaseConfiguration d M ×
        ComplementResidual hpath presentations selection d |
      input.2 ∈ strictStratum schedule hpath presentations selection input.1} := by
  exact (measurableSet_definition73PrintedHistoryStrictStratum hpath presentations).preimage
    (measurable_fst.prodMk (measurable_decodedOutputs schedule hpath presentations selection d))

/-- Every supplied original bottom tuple has its exact measurable strict
domain, including an empty domain. -/
theorem measurableSet_strictStratum (bottom : Definition73BottomEndPhaseConfiguration d M) :
    MeasurableSet (strictStratum schedule hpath presentations selection bottom) := by
  exact (measurableSet_strictStratum_joint (d := d) schedule hpath presentations selection).preimage
    (f := fun coordinates : ComplementResidual hpath presentations selection d =>
      (bottom, coordinates)) (measurable_const.prodMk measurable_id)

/-- Equal reduced residuals recover the same full decoded output via the
existing full inverse, then the SAME supplied complement by projection. -/
theorem injOn_reducedResidual (epsilon : ℝ)
    (bottom : Definition73BottomEndPhaseConfiguration d M) :
    Set.InjOn (reducedResidual schedule hpath presentations selection epsilon bottom)
      (strictStratum schedule hpath presentations selection bottom) := by
  intro first hfirst second hsecond equal
  have firstInverse := fullInverse_insert_reduced
    schedule hpath presentations selection epsilon bottom first hfirst
  have secondInverse := fullInverse_insert_reduced
    schedule hpath presentations selection epsilon bottom second hsecond
  rw [equal] at firstInverse
  have decoded := firstInverse.symm.trans secondInverse
  have projected := congrArg (projectResidual hpath presentations selection) decoded
  simpa only [project_decodedOutputs] using projected

/-- The actual fixed-bottom strict restriction is a measurable embedding,
with no asserted global-volume law or extra inverse hypothesis. -/
theorem measurableEmbedding_reducedResidual (epsilon : ℝ)
    (bottom : Definition73BottomEndPhaseConfiguration d M) :
    MeasurableEmbedding
      ((strictStratum schedule hpath presentations selection bottom).domRestrict
        (reducedResidual schedule hpath presentations selection epsilon bottom)) := by
  letI : StandardBorelSpace (strictStratum schedule hpath presentations selection bottom) :=
    (measurableSet_strictStratum schedule hpath presentations selection bottom).standardBorel
  have measurable : Measurable
      (reducedResidual schedule hpath presentations selection epsilon bottom) :=
    (measurable_reducedResidual_joint schedule hpath presentations selection epsilon).comp
      (g := fun input : Definition73BottomEndPhaseConfiguration d M ×
        ComplementResidual hpath presentations selection d =>
          reducedResidual schedule hpath presentations selection epsilon input.1 input.2)
      (f := fun coordinates : ComplementResidual hpath presentations selection d =>
        (bottom, coordinates)) (measurable_const.prodMk measurable_id)
  exact (measurable.comp measurable_subtype_coe).measurableEmbedding
    (Set.injOn_iff_injective.mp
      (injOn_reducedResidual schedule hpath presentations selection epsilon bottom))

/-- Every measurable strict subevent has its exact measurable residual
image; the event may couple all original complementary coordinates. -/
theorem measurableSet_reducedResidual_image (epsilon : ℝ)
    (bottom : Definition73BottomEndPhaseConfiguration d M)
    (event : Set (ComplementResidual hpath presentations selection d))
    (measurable : MeasurableSet event)
    (strict : event ⊆ strictStratum schedule hpath presentations selection bottom) :
    MeasurableSet (reducedResidual schedule hpath presentations selection epsilon bottom '' event) := by
  exact measurable.image_of_measurable_injOn
    ((measurable_reducedResidual_joint schedule hpath presentations selection epsilon).comp
      (g := fun input : Definition73BottomEndPhaseConfiguration d M ×
        ComplementResidual hpath presentations selection d =>
          reducedResidual schedule hpath presentations selection epsilon input.1 input.2)
      (f := fun coordinates : ComplementResidual hpath presentations selection d =>
        (bottom, coordinates)) (measurable_const.prodMk measurable_id))
    ((injOn_reducedResidual schedule hpath presentations selection epsilon bottom).mono strict)

/-- Retaining the bottom tuple gives a joint measurable embedding, so the
same geometry also applies to events coupling bottom and complement data. -/
theorem measurableEmbedding_reducedResidual_joint (epsilon : ℝ) :
    MeasurableEmbedding
      (({input : Definition73BottomEndPhaseConfiguration d M ×
          ComplementResidual hpath presentations selection d |
        input.2 ∈ strictStratum schedule hpath presentations selection input.1}).domRestrict
        (fun input => (input.1,
          reducedResidual schedule hpath presentations selection epsilon input.1 input.2))) := by
  letI : StandardBorelSpace (PhasePoint d) := inferInstance
  letI : StandardBorelSpace (Definition73BottomEndPhaseConfiguration d M) :=
    StandardBorelSpace.pi_countable
  letI : StandardBorelSpace {input : Definition73BottomEndPhaseConfiguration d M ×
      ComplementResidual hpath presentations selection d |
        input.2 ∈ strictStratum schedule hpath presentations selection input.1} :=
    (measurableSet_strictStratum_joint schedule hpath presentations selection).standardBorel
  apply ((measurable_fst.prodMk
    (measurable_reducedResidual_joint schedule hpath presentations selection epsilon)).comp
      measurable_subtype_coe).measurableEmbedding
  rintro ⟨⟨bottom, first⟩, hfirst⟩ ⟨⟨otherBottom, second⟩, hsecond⟩ equal
  have sameBottom : bottom = otherBottom := congrArg Prod.fst equal
  subst otherBottom
  have sameCoordinate := (injOn_reducedResidual
    schedule hpath presentations selection epsilon bottom) hfirst hsecond (congrArg Prod.snd equal)
  exact Subtype.ext (Prod.ext rfl sameCoordinate)

private theorem measurableSet_image_of_restrict_embedding
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (domain : Set X) (forward : X → Y)
    (embedded : MeasurableEmbedding (domain.domRestrict forward))
    (event : Set X) (measurable : MeasurableSet event) (subset : event ⊆ domain) :
    MeasurableSet (forward '' event) := by
  have imageEq : forward '' event =
      (domain.domRestrict forward) '' {point : domain | point.val ∈ event} := by
    ext output
    constructor
    · rintro ⟨input, member, rfl⟩
      exact ⟨⟨input, subset member⟩, member, rfl⟩
    · rintro ⟨input, member, equal⟩
      exact ⟨input.val, member, equal⟩
  rw [imageEq]
  exact embedded.measurableSet_image'
    (measurable.preimage (measurable_subtype_coe : Measurable (fun point : domain => point.val)))

/-- The actual bottom-preserving residual image of ANY jointly measurable
strict event is measurable; no separate image regularity is supplied. -/
theorem measurableSet_reducedResidual_joint_image (epsilon : ℝ)
    (event : Set (Definition73BottomEndPhaseConfiguration d M ×
      ComplementResidual hpath presentations selection d))
    (measurable : MeasurableSet event)
    (strict : ∀ input ∈ event,
      input.2 ∈ strictStratum schedule hpath presentations selection input.1) :
    MeasurableSet ((fun input => (input.1,
      reducedResidual schedule hpath presentations selection epsilon input.1 input.2)) '' event) := by
  let X := Definition73BottomEndPhaseConfiguration d M ×
    ComplementResidual hpath presentations selection d
  let domain : Set X := {input |
    input.2 ∈ strictStratum schedule hpath presentations selection input.1}
  let forward : X → X := fun input => (input.1,
    reducedResidual schedule hpath presentations selection epsilon input.1 input.2)
  have embedded : MeasurableEmbedding (domain.domRestrict forward) :=
    measurableEmbedding_reducedResidual_joint schedule hpath presentations selection epsilon
  have subset : event ⊆ domain := strict
  exact measurableSet_image_of_restrict_embedding domain forward embedded event measurable subset

end

end Boltzmann.Molecule.ActualComplementResidualEmbedding
