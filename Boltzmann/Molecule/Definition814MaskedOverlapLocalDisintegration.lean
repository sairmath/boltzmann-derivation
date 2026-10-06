module

public import Boltzmann.Molecule.Definition814OverlapFactorCompatibility
public import Boltzmann.Molecule.Definition73LocalPhaseTimeBridge
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Kernel.Composition.Prod

/-!
# One O atom, any selected branch mask, and one genuine radial remainder

The ordered local phase pair is split through an explicit measurable
equivalence into its selected Bool coordinates and their exact complement.
False is the first original branch and true is the second. Each block is
assigned the product of its literal translated residual Diracs BEFORE any
normalization or comparison with the original regular-contact kernel.

The independent remaining base is the ORIGINAL radial-time measure times
the complementary copy product, weighted by ONE original incoming flux.
At a selected assignment, this base is reassembled into the original
ordered phase pair and original signed time. The selected-copy outer bind
is then proved equal to the actual O phase-time regular-contact fiber.

The empty mask and the mask containing both branches use the same finite
subtype products, including the empty-product unit mass. No branch is
discarded, and consuming both copies does not duplicate time or flux.
No native time volume, full-kernel Markov claim, positive radius/dimension,
contact-event premise, or independent source-input law is introduced.
This local restricted regular law is not unrestricted Delta or the global
fixed-end star-operator composition.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MaskedOverlapLocalDisintegration

open Classical MeasureTheory ProbabilityTheory
open scoped ENNReal ProbabilityTheory

noncomputable section

variable {d : ℕ}

abbrev Selected (mask : Finset Bool) := {branch : Bool // branch ∈ mask}
abbrev Remaining (mask : Finset Bool) := {branch : Bool // branch ∉ mask}
abbrev SelectedPhases (d : ℕ) (mask : Finset Bool) := Selected mask → PhasePoint d
abbrev RemainingPhases (d : ℕ) (mask : Finset Bool) := Remaining mask → PhasePoint d

/-- Exact ordered-pair coordinates: false is first and true is second. -/
def pairCoordinates (d : ℕ) : (PhasePoint d × PhasePoint d) ≃ᵐ (Bool → PhasePoint d) where
  toFun pair branch := if branch then pair.2 else pair.1
  invFun phases := (phases false, phases true)
  left_inv pair := rfl
  right_inv phases := by
    funext branch
    cases branch <;> rfl
  measurable_toFun := measurable_pi_iff.mpr fun branch => by
    cases branch
    · exact measurable_fst
    · exact measurable_snd
  measurable_invFun := (measurable_pi_apply false).prodMk (measurable_pi_apply true)

/-- Exact selected/complement split of the SAME original ordered pair. -/
def pairMaskSplit (d : ℕ) (mask : Finset Bool) :
    (PhasePoint d × PhasePoint d) ≃ᵐ
      (SelectedPhases d mask × RemainingPhases d mask) :=
  (pairCoordinates d).trans
    (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Bool => PhasePoint d)
      (fun branch => branch ∈ mask))

theorem pairMaskSplit_apply (mask : Finset Bool) (pair : PhasePoint d × PhasePoint d) :
    pairMaskSplit d mask pair =
      ((fun branch : Selected mask => pairCoordinates d pair branch.val),
        fun branch : Remaining mask => pairCoordinates d pair branch.val) := rfl

/-- The inverse writes the selected assignment at the same original branch. -/
theorem pairMaskSplit_symm_selected (mask : Finset Bool)
    (selected : SelectedPhases d mask) (remaining : RemainingPhases d mask)
    (branch : Selected mask) :
    pairCoordinates d ((pairMaskSplit d mask).symm (selected, remaining)) branch.val =
      selected branch := by
  have readback := (pairMaskSplit d mask).apply_symm_apply (selected, remaining)
  rw [pairMaskSplit_apply] at readback
  exact congrFun (congrArg Prod.fst readback) branch

/-- The inverse keeps every unselected original branch as well. -/
theorem pairMaskSplit_symm_remaining (mask : Finset Bool)
    (selected : SelectedPhases d mask) (remaining : RemainingPhases d mask)
    (branch : Remaining mask) :
    pairCoordinates d ((pairMaskSplit d mask).symm (selected, remaining)) branch.val =
      remaining branch := by
  have readback := (pairMaskSplit d mask).apply_symm_apply (selected, remaining)
  rw [pairMaskSplit_apply] at readback
  exact congrFun (congrArg Prod.snd readback) branch

/-- Independent product of the selected original translated residuals. -/
def selectedCopyMeasure (mask : Finset Bool) (incoming : PhasePoint d × PhasePoint d) :
    Measure (SelectedPhases d mask) :=
  Measure.pi (fun branch : Selected mask =>
    definition814SerialResidualDirac (pairCoordinates d incoming branch.val))

/-- Independent product of ALL remaining original translated residuals. -/
def remainingCopyMeasure (mask : Finset Bool) (incoming : PhasePoint d × PhasePoint d) :
    Measure (RemainingPhases d mask) :=
  Measure.pi (fun branch : Remaining mask =>
    definition814SerialResidualDirac (pairCoordinates d incoming branch.val))

/-- The genuine time/complement base, before normalization: the exact
radial-time measure and exactly one original incoming-flux factor. -/
def remainingRadialBase (mask : Finset Bool) (epsilon : ℝ)
    (incoming : PhasePoint d × PhasePoint d) : Measure (ℝ × RemainingPhases d mask) :=
  ((definition73RadialTimeMeasure (incoming.1.1 - incoming.2.1)
      (incoming.1.2 - incoming.2.2) epsilon).prod
        (remainingCopyMeasure mask incoming)).withDensity
    (fun point => definition73IncomingFlux epsilon (point.1, incoming))

/-- Reassemble the exact original ordered phases and retain the time. -/
def remainingReader (mask : Finset Bool)
    (point : SelectedPhases d mask × (ℝ × RemainingPhases d mask)) :
    (PhasePoint d × PhasePoint d) × ℝ :=
  ((pairMaskSplit d mask).symm (point.1, point.2.2), point.2.1)

theorem measurable_remainingReader (mask : Finset Bool) :
    Measurable (remainingReader (d := d) mask) :=
  ((pairMaskSplit d mask).symm.measurable.comp
    (measurable_fst.prodMk (measurable_snd.comp measurable_snd))).prodMk
      (measurable_fst.comp measurable_snd)

/-- Genuine conditional remainder kernel. The selected input is retained
and combined with the independently defined radial/complement measure. -/
def remainingKernel (mask : Finset Bool) (epsilon : ℝ)
    (incoming : PhasePoint d × PhasePoint d) :
    Kernel (SelectedPhases d mask) ((PhasePoint d × PhasePoint d) × ℝ) :=
  (Kernel.id ×ₖ Kernel.const (SelectedPhases d mask)
    (remainingRadialBase mask epsilon incoming)).map (remainingReader mask)

/-- Selected-copy outer integration of the independently built remainder.
This is not defined as a map or restriction of the original source kernel. -/
def maskedOverlapMeasure (mask : Finset Bool) (epsilon : ℝ)
    (incoming : PhasePoint d × PhasePoint d) : Measure ((PhasePoint d × PhasePoint d) × ℝ) :=
  (selectedCopyMeasure mask incoming).bind (remainingKernel mask epsilon incoming)

private theorem finitePiDirac {I : Type*} [Fintype I] {X : I → Type*}
    [∀ i, MeasurableSpace (X i)] [∀ i, MeasurableSingletonClass (X i)] (point : ∀ i, X i) :
    Measure.pi (fun i => Measure.dirac (point i)) = Measure.dirac point := by
  apply Measure.pi_eq
  intro sets _
  by_cases allMember : ∀ i, point i ∈ sets i
  · have member : point ∈ Set.pi Set.univ sets := fun i _ => allMember i
    rw [Measure.dirac_apply_of_mem member]
    symm
    apply Finset.prod_eq_one
    intro i _
    exact Measure.dirac_apply_of_mem (allMember i)
  · have notMember : point ∉ Set.pi Set.univ sets := by
      intro member
      exact allMember (fun i => member i (Set.mem_univ i))
    obtain ⟨i, absent⟩ := not_forall.mp allMember
    rw [Measure.dirac_apply, Set.indicator_of_notMem notMember]
    symm
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    rw [Measure.dirac_apply, Set.indicator_of_notMem absent]

/-- The selected product has unit mass, even for the empty selected mask. -/
theorem selectedCopyMeasure_eq_dirac (mask : Finset Bool)
    (incoming : PhasePoint d × PhasePoint d) :
    selectedCopyMeasure mask incoming =
      Measure.dirac (fun branch : Selected mask => pairCoordinates d incoming branch.val) := by
  unfold selectedCopyMeasure
  simp_rw [definition814SerialResidualDirac_eq_dirac]
  exact finitePiDirac _

/-- The complementary product has unit mass even when both branches were
selected; the full radial remainder is NOT thereby normalized. -/
theorem remainingCopyMeasure_eq_dirac (mask : Finset Bool)
    (incoming : PhasePoint d × PhasePoint d) :
    remainingCopyMeasure mask incoming =
      Measure.dirac (fun branch : Remaining mask => pairCoordinates d incoming branch.val) := by
  unfold remainingCopyMeasure
  simp_rw [definition814SerialResidualDirac_eq_dirac]
  exact finitePiDirac _

theorem isSFinite_remainingRadialBase (mask : Finset Bool) (epsilon : ℝ)
    (incoming : PhasePoint d × PhasePoint d) :
    SFinite (remainingRadialBase mask epsilon incoming) := by
  letI := isSFiniteKernel_definition73RadialTimeKernel d
  letI : SFinite (definition73RadialTimeMeasure (incoming.1.1 - incoming.2.1)
      (incoming.1.2 - incoming.2.2) epsilon) :=
    show SFinite (definition73RadialTimeKernel d
      ((incoming.1.1 - incoming.2.1, incoming.1.2 - incoming.2.2), epsilon)) from inferInstance
  letI : IsProbabilityMeasure (remainingCopyMeasure mask incoming) := by
    rw [remainingCopyMeasure_eq_dirac]
    infer_instance
  unfold remainingRadialBase
  infer_instance

/-- S-finiteness follows from the original radial kernel and the true
finite copy products, not from a supplied uniform mass or Markov bound. -/
theorem isSFiniteKernel_remainingKernel (mask : Finset Bool) (epsilon : ℝ)
    (incoming : PhasePoint d × PhasePoint d) :
    IsSFiniteKernel (remainingKernel mask epsilon incoming) := by
  letI := isSFinite_remainingRadialBase mask epsilon incoming
  unfold remainingKernel
  infer_instance

/-- Exact arbitrary selected-fiber formula. The real time law and one
flux remain; the complement is still integrated with its genuine copies. -/
theorem lintegral_remainingKernel (mask : Finset Bool) (epsilon : ℝ)
    (incoming : PhasePoint d × PhasePoint d) (selected : SelectedPhases d mask)
    {Q : ((PhasePoint d × PhasePoint d) × ℝ) → ℝ≥0∞} (hQ : Measurable Q) :
    ∫⁻ output, Q output ∂remainingKernel mask epsilon incoming selected =
      ∫⁻ time, definition73IncomingFlux epsilon (time, incoming) *
        ∫⁻ remaining, Q ((pairMaskSplit d mask).symm (selected, remaining), time)
          ∂remainingCopyMeasure mask incoming
        ∂definition73RadialTimeMeasure
          (incoming.1.1 - incoming.2.1) (incoming.1.2 - incoming.2.2) epsilon := by
  letI := isSFinite_remainingRadialBase mask epsilon incoming
  letI : IsProbabilityMeasure (remainingCopyMeasure mask incoming) := by
    rw [remainingCopyMeasure_eq_dirac]
    infer_instance
  have hreader : Measurable (fun point : ℝ × RemainingPhases d mask =>
      ((pairMaskSplit d mask).symm (selected, point.2), point.1)) :=
    ((pairMaskSplit d mask).symm.measurable.comp
      (measurable_const.prodMk measurable_snd)).prodMk measurable_fst
  have hflux : Measurable (fun point : ℝ × RemainingPhases d mask =>
      definition73IncomingFlux epsilon (point.1, incoming)) := by
    unfold definition73IncomingFlux HardSphere.collisionCoefficient definition73ContactNormal
    fun_prop
  rw [remainingKernel, Kernel.lintegral_map _ (measurable_remainingReader mask) _ hQ]
  refine (Kernel.lintegral_id_prod
    (show Measurable (fun point : SelectedPhases d mask × (ℝ × RemainingPhases d mask) =>
      Q (remainingReader mask point)) from hQ.comp (measurable_remainingReader mask))
    (Kernel.const (SelectedPhases d mask) (remainingRadialBase mask epsilon incoming))
    selected).trans ?_
  change (∫⁻ point, Q ((pairMaskSplit d mask).symm (selected, point.2), point.1)
    ∂remainingRadialBase mask epsilon incoming) = _
  have htest : Measurable (fun point : ℝ × RemainingPhases d mask =>
      Q ((pairMaskSplit d mask).symm (selected, point.2), point.1)) :=
    hQ.comp hreader
  rw [remainingRadialBase]
  refine (lintegral_withDensity_eq_lintegral_mul _ hflux htest).trans ?_
  refine (lintegral_prod _ (hflux.mul htest).aemeasurable).trans ?_
  apply lintegral_congr
  intro time
  exact lintegral_const_mul' (definition73IncomingFlux epsilon (time, incoming))
    (fun remaining => Q ((pairMaskSplit d mask).symm (selected, remaining), time))
    ENNReal.ofReal_ne_top

/-- The SAME joint test sees both original phases and the original clock.
No product-test or finite-integral assumption is imposed. -/
theorem lintegral_maskedOverlapMeasure (mask : Finset Bool) (epsilon : ℝ)
    (incoming : PhasePoint d × PhasePoint d)
    {Q : ((PhasePoint d × PhasePoint d) × ℝ) → ℝ≥0∞} (hQ : Measurable Q) :
    ∫⁻ output, Q output ∂maskedOverlapMeasure mask epsilon incoming =
      ∫⁻ selected, ∫⁻ time, definition73IncomingFlux epsilon (time, incoming) *
        ∫⁻ remaining, Q ((pairMaskSplit d mask).symm (selected, remaining), time)
          ∂remainingCopyMeasure mask incoming
        ∂definition73RadialTimeMeasure
          (incoming.1.1 - incoming.2.1) (incoming.1.2 - incoming.2.2) epsilon
        ∂selectedCopyMeasure mask incoming := by
  rw [maskedOverlapMeasure,
    Measure.lintegral_bind (remainingKernel mask epsilon incoming).measurable.aemeasurable
      hQ.aemeasurable]
  apply lintegral_congr
  intro selected
  exact lintegral_remainingKernel mask epsilon incoming selected hQ

/-- The independently constructed ordered law is the ACTUAL O regular
phase-time fiber for every mask, including none or both selected branches.
Only copy factors normalize; the original radial law and flux stay intact. -/
theorem maskedOverlapMeasure_eq_regular (mask : Finset Bool) (epsilon : ℝ)
    (incoming : PhasePoint d × PhasePoint d) :
    maskedOverlapMeasure mask epsilon incoming =
      definition73PhaseTimeRegularContactKernel d .O (epsilon, incoming) := by
  apply Measure.ext_of_lintegral _
  intro Q hQ
  rw [lintegral_maskedOverlapMeasure mask epsilon incoming hQ]
  simp_rw [selectedCopyMeasure_eq_dirac, remainingCopyMeasure_eq_dirac, lintegral_dirac]
  rw [lintegral_definition73PhaseTimeRegularContactKernel_eq_iterated .O epsilon incoming hQ]
  apply lintegral_congr
  intro time
  rw [lintegral_definition73FluxVectorKernel]
  simpa only [pairMaskSplit_apply, definition73SerialOutput] using
    congrArg (fun phases => definition73IncomingFlux epsilon (time, incoming) * Q (phases, time))
      ((pairMaskSplit d mask).symm_apply_apply incoming)

/-- Source-facing SAME-Q law, retaining exactly one radial/time factor and
exactly one flux independently of the number of selected serial branches. -/
theorem lintegral_regular_masked (mask : Finset Bool) (epsilon : ℝ)
    (incoming : PhasePoint d × PhasePoint d)
    {Q : ((PhasePoint d × PhasePoint d) × ℝ) → ℝ≥0∞} (hQ : Measurable Q) :
    ∫⁻ output, Q output ∂definition73PhaseTimeRegularContactKernel d .O (epsilon, incoming) =
      ∫⁻ selected, ∫⁻ time, definition73IncomingFlux epsilon (time, incoming) *
        ∫⁻ remaining, Q ((pairMaskSplit d mask).symm (selected, remaining), time)
          ∂remainingCopyMeasure mask incoming
        ∂definition73RadialTimeMeasure
          (incoming.1.1 - incoming.2.1) (incoming.1.2 - incoming.2.2) epsilon
        ∂selectedCopyMeasure mask incoming := by
  rw [← maskedOverlapMeasure_eq_regular mask epsilon incoming]
  exact lintegral_maskedOverlapMeasure mask epsilon incoming hQ

/-- Joint diameter/input measurability is DERIVED from the proved exact
fiber identity with the existing genuine source kernel, not assumed. -/
theorem measurable_maskedOverlapMeasure (mask : Finset Bool) :
    Measurable (fun input : ℝ × (PhasePoint d × PhasePoint d) =>
      maskedOverlapMeasure mask input.1 input.2) := by
  simp_rw [maskedOverlapMeasure_eq_regular]
  exact (definition73PhaseTimeRegularContactKernel d .O).measurable

/-- The constructed fiber family as a jointly measurable kernel. Its
underlying measures were defined independently before any normalization. -/
def maskedOverlapKernel (d : ℕ) (mask : Finset Bool) :
    Kernel (ℝ × (PhasePoint d × PhasePoint d)) ((PhasePoint d × PhasePoint d) × ℝ) where
  toFun input := maskedOverlapMeasure mask input.1 input.2
  measurable' := measurable_maskedOverlapMeasure mask

theorem maskedOverlapKernel_eq_regular (d : ℕ) (mask : Finset Bool) :
    maskedOverlapKernel d mask = definition73PhaseTimeRegularContactKernel d .O := by
  apply Kernel.ext
  intro input
  exact maskedOverlapMeasure_eq_regular mask input.1 input.2

theorem isSFiniteKernel_maskedOverlapKernel (d : ℕ) (mask : Finset Bool) :
    IsSFiniteKernel (maskedOverlapKernel d mask) := by
  rw [maskedOverlapKernel_eq_regular]
  exact isSFiniteKernel_definition73PhaseTimeRegularContactKernel d .O

end

end Boltzmann.Molecule.MaskedOverlapLocalDisintegration
