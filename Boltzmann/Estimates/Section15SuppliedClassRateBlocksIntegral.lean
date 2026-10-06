module

public import Boltzmann.Estimates.Section15SuppliedClassRateBlocksMeasure

/-!
# Two-block and atom-free integrals of the canonical native source

Consequences of the block identity `map_normalized_actualSource_blocks`
(locked arXiv:2408.07818v3, Definition 8.16 and (8.7), printed page 74).

* Two blocks `S, T` with `c ∈ T ↔ c ∉ S` (in particular `T = Sᶜ`): the
  normalized canonical source integrates a product `F(state|S) · G(state|T)`
  of measurable `ℝ≥0∞` tests as the product of the two normalized block
  integrals. Infinite values are allowed; no finiteness is assumed.
* A molecule with no atoms: the canonical source is bottom volume pushed
  through the Dirac fiber at the unique (vacuously regular) extension, so a
  product of measurable bottom-end tests integrates as the product of the
  one-phase integrals.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.Section15SuppliedClassRateBlocks

open Classical MeasureTheory Boltzmann.Molecule
open ActualNativeFreeSpine ComponentRestrictionConstruction
open scoped ENNReal BigOperators

noncomputable section

attribute [local instance 2000] Fintype.ofFinite

private theorem prod_bool_eq (f : Bool → ℝ≥0∞) : ∏ b, f b = f true * f false := by
  have universe_eq : (Finset.univ : Finset Bool) = {true, false} := by
    ext b
    cases b <;> simp
  rw [universe_eq, Finset.prod_insert (by simp), Finset.prod_singleton]

/-- Two complementary blocks `S, T` (`c ∈ T ↔ c ∉ S`): the normalized
canonical source integrates `F(state|S) · G(state|T)` as the product of the
two normalized block integrals. -/
theorem normalized_actualSource_compl_blocks_lintegral (data : MoleculeData)
    (wf : data.WellFormed)
    (S T : Finset data.incidence.MoleculeComponent) (hT : ∀ c, c ∈ T ↔ c ∉ S)
    (d : ℕ) (epsilon : ℝ) (he : 0 < epsilon)
    (F : Definition73AllEdgeRealAssociatedVariables d
      (componentRestrictionData data wf S).incidence → ℝ≥0∞)
    (G : Definition73AllEdgeRealAssociatedVariables d
      (componentRestrictionData data wf T).incidence → ℝ≥0∞)
    (hF : Measurable F) (hG : Measurable G) :
    ENNReal.ofReal (definition73AssociatedEpsilonFactor d data.incidence epsilon) *
        ∫⁻ state, F ((canonicalComponentRestrictionRealization wf S).pullbackAllEdgeRealAssociatedState state) *
          G ((canonicalComponentRestrictionRealization wf T).pullbackAllEdgeRealAssociatedState state)
          ∂actualSource data wf d epsilon =
      (ENNReal.ofReal (definition73AssociatedEpsilonFactor d
          (componentRestrictionData data wf S).incidence epsilon) *
          ∫⁻ x, F x ∂actualSource (componentRestrictionData data wf S)
            (canonicalRestrictionWellFormed wf S) d epsilon) *
        (ENNReal.ofReal (definition73AssociatedEpsilonFactor d
          (componentRestrictionData data wf T).incidence epsilon) *
          ∫⁻ y, G y ∂actualSource (componentRestrictionData data wf T)
            (canonicalRestrictionWellFormed wf T) d epsilon) := by
  let blocks : Bool → Finset data.incidence.MoleculeComponent := fun b => cond b S T
  let owner : data.incidence.MoleculeComponent → Bool := fun c => decide (c ∈ S)
  have mem_blocks : ∀ c b, c ∈ blocks b ↔ owner c = b := cond_mem_iff data S T hT
  let mu (b : Bool) :=
    ENNReal.ofReal (definition73AssociatedEpsilonFactor d
        (componentRestrictionData data wf (blocks b)).incidence epsilon) •
      actualSource (componentRestrictionData data wf (blocks b))
        (canonicalRestrictionWellFormed wf (blocks b)) d epsilon
  letI : ∀ b : Bool, SigmaFinite (actualSource (componentRestrictionData data wf (blocks b))
      (canonicalRestrictionWellFormed wf (blocks b)) d epsilon) := fun b =>
    (canonicalSchedule (canonicalRestrictionWellFormed wf (blocks b))).sigmaFinite_definition73ScheduledRegularJointMeasure
      (canonicalRestrictionWellFormed wf (blocks b)).linePathWellFormed
      (canonicalFamily (canonicalRestrictionWellFormed wf (blocks b))) epsilon
  letI : ∀ b : Bool, SigmaFinite (mu b) := fun b => by
    dsimp only [mu]
    rw [← withDensity_const]
    exact SigmaFinite.withDensity_of_ne_top' (fun _ => ENNReal.ofReal_ne_top)
  let tests : ∀ b : Bool, Definition73AllEdgeRealAssociatedVariables d
      (componentRestrictionData data wf (blocks b)).incidence → ℝ≥0∞ :=
    fun b => Bool.rec (motive := fun b => Definition73AllEdgeRealAssociatedVariables d
      (componentRestrictionData data wf (blocks b)).incidence → ℝ≥0∞) G F b
  have measurableTests : ∀ b, Measurable (tests b) := by
    intro b
    cases b
    · exact hG
    · exact hF
  let read := fun (state : Definition73AllEdgeRealAssociatedVariables d data.incidence)
      (b : Bool) =>
    (canonicalComponentRestrictionRealization wf (blocks b)).pullbackAllEdgeRealAssociatedState
      state
  have measurableRead : Measurable read :=
    measurable_blockRead data wf blocks owner mem_blocks d
  let H : (∀ b : Bool, Definition73AllEdgeRealAssociatedVariables d
      (componentRestrictionData data wf (blocks b)).incidence) → ℝ≥0∞ :=
    fun states => ∏ b, tests b (states b)
  have measurableH : Measurable H :=
    Finset.measurable_prod Finset.univ
      (fun b _ => (measurableTests b).comp (measurable_pi_apply b))
  have mapEq :
      (ENNReal.ofReal (definition73AssociatedEpsilonFactor d data.incidence epsilon) •
        actualSource data wf d epsilon).map read = Measure.pi mu :=
    map_normalized_actualSource_blocks data wf blocks owner mem_blocks d epsilon he
  calc
    _ = ∫⁻ state, H (read state)
        ∂(ENNReal.ofReal (definition73AssociatedEpsilonFactor d data.incidence epsilon) •
          actualSource data wf d epsilon) := by
      rw [lintegral_smul_measure, smul_eq_mul]
      congr 1
      apply lintegral_congr
      intro state
      exact (prod_bool_eq (fun b => tests b (read state b))).symm
    _ = ∫⁻ states, H states ∂Measure.pi mu := by
      rw [← mapEq]
      exact (lintegral_map measurableH measurableRead).symm
    _ = ∏ b, ∫⁻ x, tests b x ∂mu b :=
      FinitePiDensity.lintegral_pi_prod mu tests measurableTests
    _ = _ := by
      rw [prod_bool_eq]
      simp only [mu, lintegral_smul_measure, smul_eq_mul]
      try rfl

/-- Two blocks `S` and `Sᶜ`: the normalized canonical source integrates
`F(state|S) · G(state|Sᶜ)` as the product of the two normalized block
integrals (complement taken with the `Fintype.ofFinite` enumeration). -/
theorem normalized_actualSource_two_blocks_lintegral (data : MoleculeData) (wf : data.WellFormed)
    (S : Finset data.incidence.MoleculeComponent) (d : ℕ) (epsilon : ℝ) (he : 0 < epsilon)
    (F : Definition73AllEdgeRealAssociatedVariables d (componentRestrictionData data wf S).incidence → ℝ≥0∞)
    (G : Definition73AllEdgeRealAssociatedVariables d (componentRestrictionData data wf Sᶜ).incidence → ℝ≥0∞)
    (hF : Measurable F) (hG : Measurable G) :
    ENNReal.ofReal (definition73AssociatedEpsilonFactor d data.incidence epsilon) *
        ∫⁻ state, F ((canonicalComponentRestrictionRealization wf S).pullbackAllEdgeRealAssociatedState state) *
          G ((canonicalComponentRestrictionRealization wf Sᶜ).pullbackAllEdgeRealAssociatedState state)
          ∂actualSource data wf d epsilon =
      (ENNReal.ofReal (definition73AssociatedEpsilonFactor d (componentRestrictionData data wf S).incidence epsilon) *
          ∫⁻ x, F x ∂actualSource (componentRestrictionData data wf S) (canonicalRestrictionWellFormed wf S) d epsilon) *
        (ENNReal.ofReal (definition73AssociatedEpsilonFactor d (componentRestrictionData data wf Sᶜ).incidence epsilon) *
          ∫⁻ y, G y ∂actualSource (componentRestrictionData data wf Sᶜ) (canonicalRestrictionWellFormed wf Sᶜ) d epsilon) :=
  normalized_actualSource_compl_blocks_lintegral data wf S Sᶜ (fun _ => Finset.mem_compl)
    d epsilon he F G hF hG

/-- Instance-agnostic form of `normalized_actualSource_two_blocks_lintegral`:
the complement `Sᶜ` may be taken with any enumeration and decidable equality
of the components (e.g. the default `Quotient.fintype`). -/
theorem normalized_actualSource_two_blocks_lintegral' (data : MoleculeData) (wf : data.WellFormed)
    [Fintype data.incidence.MoleculeComponent] [DecidableEq data.incidence.MoleculeComponent]
    (S : Finset data.incidence.MoleculeComponent) (d : ℕ) (epsilon : ℝ) (he : 0 < epsilon)
    (F : Definition73AllEdgeRealAssociatedVariables d (componentRestrictionData data wf S).incidence → ℝ≥0∞)
    (G : Definition73AllEdgeRealAssociatedVariables d (componentRestrictionData data wf Sᶜ).incidence → ℝ≥0∞)
    (hF : Measurable F) (hG : Measurable G) :
    ENNReal.ofReal (definition73AssociatedEpsilonFactor d data.incidence epsilon) *
        ∫⁻ state, F ((canonicalComponentRestrictionRealization wf S).pullbackAllEdgeRealAssociatedState state) *
          G ((canonicalComponentRestrictionRealization wf Sᶜ).pullbackAllEdgeRealAssociatedState state)
          ∂actualSource data wf d epsilon =
      (ENNReal.ofReal (definition73AssociatedEpsilonFactor d (componentRestrictionData data wf S).incidence epsilon) *
          ∫⁻ x, F x ∂actualSource (componentRestrictionData data wf S) (canonicalRestrictionWellFormed wf S) d epsilon) *
        (ENNReal.ofReal (definition73AssociatedEpsilonFactor d (componentRestrictionData data wf Sᶜ).incidence epsilon) *
          ∫⁻ y, G y ∂actualSource (componentRestrictionData data wf Sᶜ) (canonicalRestrictionWellFormed wf Sᶜ) d epsilon) :=
  normalized_actualSource_compl_blocks_lintegral data wf S Sᶜ (fun _ => Finset.mem_compl)
    d epsilon he F G hF hG

/-- With no atoms, the regular-contact condition is vacuous: every raw bottom
fiber of the canonical source is the Dirac mass at the bottom seed, and a
product of measurable bottom-end tests integrates as the product of the
one-phase integrals. -/
theorem lintegral_actualSource_of_isEmpty_atom (P : MoleculeData) (wf : P.WellFormed)
    (noAtoms : IsEmpty P.incidence.Atom) (d : ℕ) (epsilon : ℝ)
    (g : P.incidence.BottomEnd → Boltzmann.PhasePoint d → ℝ≥0∞) (hg : ∀ e, Measurable (g e)) :
    ∫⁻ state, ∏ e, g e (definition73BottomEndPhaseRestriction state.1 e) ∂actualSource P wf d epsilon =
      ∏ e, ∫⁻ z, g e z := by
  have measurableIntegrand : Measurable
      (fun state : Definition73AllEdgeRealAssociatedVariables d P.incidence =>
        ∏ e, g e (definition73BottomEndPhaseRestriction state.1 e)) :=
    Finset.measurable_prod Finset.univ
      (fun e _ => (hg e).comp ((measurable_pi_apply e.1).comp measurable_fst))
  have fiber (bottom : Definition73BottomEndPhaseConfiguration d P.incidence) :
      (canonicalSchedule wf).definition73RawBottomBoundaryKernel (canonicalFamily wf) epsilon
          bottom =
        Measure.dirac (definition73BottomSeed bottom) :=
    (canonicalSchedule wf).definition73RawBottomBoundaryKernel_eq_dirac_of_regularContact
      wf.linePathWellFormed (canonicalFamily wf) epsilon bottom (definition73BottomSeed bottom)
      (definition73BottomEndPhaseRestriction_bottomSeed bottom)
      (fun atom => noAtoms.elim atom)
  rw [actualSource,
    (canonicalSchedule wf).lintegral_definition73ScheduledRegularJointMeasure
      (canonicalFamily wf) epsilon measurableIntegrand]
  simp_rw [fiber, lintegral_dirac' _ measurableIntegrand,
    definition73BottomEndPhaseRestriction_bottomSeed]
  rw [volume_pi]
  exact FinitePiDensity.lintegral_pi_prod _ g hg

/-- Instance-agnostic form of `lintegral_actualSource_of_isEmpty_atom`: the
bottom-end product may use any enumeration of the bottom ends. -/
theorem lintegral_actualSource_of_isEmpty_atom' (P : MoleculeData) (wf : P.WellFormed)
    (noAtoms : IsEmpty P.incidence.Atom) (d : ℕ) (epsilon : ℝ)
    [enumeration : Fintype P.incidence.BottomEnd]
    (g : P.incidence.BottomEnd → Boltzmann.PhasePoint d → ℝ≥0∞) (hg : ∀ e, Measurable (g e)) :
    ∫⁻ state, ∏ e, g e (definition73BottomEndPhaseRestriction state.1 e) ∂actualSource P wf d epsilon =
      ∏ e, ∫⁻ z, g e z := by
  obtain rfl : enumeration = Fintype.ofFinite _ := Subsingleton.elim _ _
  exact lintegral_actualSource_of_isEmpty_atom P wf noAtoms d epsilon g hg

end

end Boltzmann.Estimates.Section15SuppliedClassRateBlocks
