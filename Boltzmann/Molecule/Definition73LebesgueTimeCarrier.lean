module

public import Boltzmann.Molecule.Definition73InputMeasurability

/-!
# Definition 7.3 Lebesgue time carrier and strict-domain integration

This production module isolates the literal `dt_M` in equation (7.6) of the
locked v3 paper, pp. 64--65, and records the exact representation bridge
between the paper's full real time carrier and the implementation's
nonnegative time carrier.  There is deliberately no global canonical
`MeasureSpace` instance on `R_+` in Mathlib.  Consequently the one-coordinate
implementation measure below is defined explicitly: it is real Lebesgue
volume pulled back along the inclusion `R_+ -> R`.  Its pushforward is proved
to be real Lebesgue volume restricted to `[0, +infinity)`, so no normalization
constant is hidden in the representation.

The initial implementation atom-time measure is the exact finite `Measure.pi`
product on the actual atom index carrier.  The implementation
associated-variable measure is the product of the existing `dz_{E_*}` phase
volume and this time measure.  Restriction to the strict domain `D` from (7.5)
is kept in two explicitly equivalent implementation representations:

* the nonnegative time measure representing `dt_M` restricted to `D`; and
* the full phase-time measure restricted to `univ x D`.

The existing four inputs already contain the indicator `1_D`.  The bridges
below therefore prove that integrating those supported functions against the
full measure is identical to integrating the same functions against the
restricted measure.  On the restricted-measure side the explicit `1_D`
factor remains present syntactically; it is redundant there because it is
pointwise equal to one on `D`, so it does not change the integral again.

The locked equation (7.8) contains pointwise magnitudes `|f^A|`.  Thus the
existing `LiteralEquation78` input is the literal printed input, whereas the
existing `LiteralMinusRaw` input is retained only as an auxiliary signed
variant.  The proof-compatible plus variants remain separately named.  No raw
input is identified with a pointwise-magnitude input.

The final section restores the literal carrier `R^{|M|}` in (7.6).  It gives
an explicit measurable equivalence from nonnegative tuples to the
nonnegative orthant of real tuples, proves the exact finite-product and
phase-time pushforward identities, and transports measurable zero extensions
across those identities.  Thus an implementation input supported on
nonnegative times has exactly the same real integral, lower integral, and
integrability predicate on the paper carrier.

This module does not define any associated distribution `Delta_n`, their
product, `I_M`, equation (7.10), or Proposition 7.5.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open MeasureTheory Classical
open scoped BigOperators ENNReal NNReal

noncomputable section

/-! ## The nonnegative implementation time measures -/

/-- Lebesgue measure on the implementation's one-dimensional nonnegative
time carrier, defined without installing a global `MeasureSpace R_+`
instance. -/
def definition73NonnegativeLebesgueMeasure : Measure ℝ≥0 :=
  Measure.comap ((↑) : ℝ≥0 → ℝ) (volume : Measure ℝ)

/-- The preceding measure has exactly the intended normalization: inclusion
into `R` pushes it forward to Lebesgue volume restricted to `[0, +infinity)`.
-/
theorem definition73NonnegativeLebesgueMeasure_map_coe :
    Measure.map ((↑) : ℝ≥0 → ℝ)
        definition73NonnegativeLebesgueMeasure =
      (volume : Measure ℝ).restrict (Set.Ici 0) := by
  unfold definition73NonnegativeLebesgueMeasure
  have hEmbedding : MeasurableEmbedding ((↑) : ℝ≥0 → ℝ) :=
    NNReal.isEmbedding_coe.measurableEmbedding (by
      rw [NNReal.range_coe]
      exact measurableSet_Ici)
  rw [hEmbedding.map_comap, NNReal.range_coe]

/-- The explicit nonnegative Lebesgue measure is sigma-finite. -/
instance definition73NonnegativeLebesgueMeasure_sigmaFinite :
    SigmaFinite definition73NonnegativeLebesgueMeasure := by
  refine SigmaFinite.of_map definition73NonnegativeLebesgueMeasure
    ((show Measurable ((↑) : ℝ≥0 → ℝ) by fun_prop).aemeasurable) ?_
  rw [definition73NonnegativeLebesgueMeasure_map_coe]
  infer_instance

/-- The nonnegative implementation representation of `dt_M`: the finite
product of one-dimensional nonnegative Lebesgue measures indexed by the exact
atom carrier of the molecule.  Its relation to the paper's full real carrier
is proved in the final section. -/
def definition73AtomTimeLebesgueVolume (M : RawIncidence) :
    Measure (Definition73AtomTimes M) :=
  Measure.pi fun _ : M.Atom ↦ definition73NonnegativeLebesgueMeasure

/-- The nonnegative implementation representation of `dt_M` is literally the
indicated `Measure.pi`; this theorem freezes the representation used by every
later bridge. -/
theorem definition73AtomTimeLebesgueVolume_eq_pi (M : RawIncidence) :
    definition73AtomTimeLebesgueVolume M =
      Measure.pi (fun _ : M.Atom ↦ definition73NonnegativeLebesgueMeasure) :=
  rfl

/-- The exact finite product is sigma-finite, including the empty-atom case.
-/
instance definition73AtomTimeLebesgueVolume_sigmaFinite (M : RawIncidence) :
    SigmaFinite (definition73AtomTimeLebesgueVolume M) := by
  rw [definition73AtomTimeLebesgueVolume_eq_pi]
  exact Measure.pi.sigmaFinite _

/-- Rectangle evaluation makes explicit that `dt_M` is the product of its
one-atom coordinate measures, not merely a measure on an equinumerous type. -/
theorem definition73AtomTimeLebesgueVolume_pi
    (M : RawIncidence) (sets : M.Atom → Set ℝ≥0) :
    definition73AtomTimeLebesgueVolume M (Set.pi Set.univ sets) =
      ∏ atom : M.Atom, definition73NonnegativeLebesgueMeasure (sets atom) := by
  rw [definition73AtomTimeLebesgueVolume_eq_pi]
  exact Measure.pi_pi _ sets

/-- The exact star-phase volume is sigma-finite.  This named instance avoids
relying on reducibility of the phase carrier when applying Fubini. -/
instance definition73StarPhaseConfigurationVolume_sigmaFinite
    (d : ℕ) (M : RawIncidence) :
    SigmaFinite
      (volume : Measure (Definition73StarPhaseConfiguration d M)) := by
  rw [definition73StarPhaseConfiguration_volume_eq_pi]
  exact Measure.pi.sigmaFinite _

/-! ## Phase-time product volume and the strict domain -/

/-- The implementation-side `dz_{E_*} dt_M` product measure, before the
strict-domain indicator or any associated-distribution factor is inserted.
The final section proves its exact pushforward to the nonnegative orthant of
the literal full-real-time measure in equation (7.6). -/
def definition73AssociatedLebesgueVolume (d : ℕ) (M : RawIncidence) :
    Measure (Definition73AssociatedVariables d M) :=
  (volume : Measure (Definition73StarPhaseConfiguration d M)).prod
    (definition73AtomTimeLebesgueVolume M)

/-- The phase-time measure is explicitly the product of the two finite
`Measure.pi` blocks appearing in Definition 7.3. -/
theorem definition73AssociatedLebesgueVolume_eq_prod_pi
    (d : ℕ) (M : RawIncidence) :
    definition73AssociatedLebesgueVolume d M =
      (Measure.pi (fun _ : Definition73StarEdge M ↦
          (volume : Measure (Boltzmann.PhasePoint d)))).prod
        (Measure.pi (fun _ : M.Atom ↦
          definition73NonnegativeLebesgueMeasure)) := by
  unfold definition73AssociatedLebesgueVolume
  rw [definition73StarPhaseConfiguration_volume_eq_pi,
    definition73AtomTimeLebesgueVolume_eq_pi]

/-- The complete explicit phase-time product volume is sigma-finite. -/
instance definition73AssociatedLebesgueVolume_sigmaFinite
    (d : ℕ) (M : RawIncidence) :
    SigmaFinite (definition73AssociatedLebesgueVolume d M) := by
  unfold definition73AssociatedLebesgueVolume
  infer_instance

/-- The exact strict-domain restriction of `dt_M`. -/
def definition73StrictAtomTimeLebesgueVolume
    (data : MoleculeData) (tau : PositiveLayerWidth) :
    Measure (Definition73AtomTimes data.incidence) :=
  (definition73AtomTimeLebesgueVolume data.incidence).restrict
    (definition73AssociatedTimeDomain data.layers tau)

/-- The associated-variable measure whose time coordinate is restricted to
the strict domain `D` from equation (7.5).  This measure-level restriction is
kept explicit even when an integrand syntactically retains its own `1_D`. -/
def definition73StrictAssociatedLebesgueVolume
    (d : ℕ) (data : MoleculeData) (tau : PositiveLayerWidth) :
    Measure (Definition73AssociatedVariables d data.incidence) :=
  (volume : Measure
      (Definition73StarPhaseConfiguration d data.incidence)).prod
    (definition73StrictAtomTimeLebesgueVolume data tau)

/-- Lift the strict time domain to the actual phase-time product carrier. -/
def definition73LiftedAssociatedTimeDomain
    (d : ℕ) (data : MoleculeData) (tau : PositiveLayerWidth) :
    Set (Definition73AssociatedVariables d data.incidence) :=
  Set.univ ×ˢ definition73AssociatedTimeDomain data.layers tau

@[simp]
theorem mem_definition73LiftedAssociatedTimeDomain_iff
    {d : ℕ} {data : MoleculeData} {tau : PositiveLayerWidth}
    {input : Definition73AssociatedVariables d data.incidence} :
    input ∈ definition73LiftedAssociatedTimeDomain d data tau ↔
      input.2 ∈ definition73AssociatedTimeDomain data.layers tau := by
  simp [definition73LiftedAssociatedTimeDomain]

/-- The lifted strict domain is Borel measurable. -/
theorem measurableSet_definition73LiftedAssociatedTimeDomain
    (d : ℕ) (data : MoleculeData) (tau : PositiveLayerWidth) :
    MeasurableSet (definition73LiftedAssociatedTimeDomain d data tau) :=
  MeasurableSet.univ.prod
    (measurableSet_definition73AssociatedTimeDomain data.layers tau)

/-- Restricting only the time factor is exactly restriction of the whole
phase-time product to `univ x D`. -/
theorem definition73StrictAssociatedLebesgueVolume_eq_restrict
    (d : ℕ) (data : MoleculeData) (tau : PositiveLayerWidth) :
    definition73StrictAssociatedLebesgueVolume d data tau =
      (definition73AssociatedLebesgueVolume d data.incidence).restrict
        (definition73LiftedAssociatedTimeDomain d data tau) := by
  unfold definition73StrictAssociatedLebesgueVolume
    definition73StrictAtomTimeLebesgueVolume
    definition73AssociatedLebesgueVolume
    definition73LiftedAssociatedTimeDomain
  rw [← Measure.prod_restrict Set.univ
    (definition73AssociatedTimeDomain data.layers tau)]
  simp

/-! ## Generic indicator/restriction and Fubini bridges -/

/-- A function on associated variables is supported on the paper's strict
time domain if it vanishes whenever its time coordinate lies outside `D`. -/
def Definition73SupportedOnStrictTimeDomain
    {d : ℕ} (data : MoleculeData) (tau : PositiveLayerWidth)
    {α : Type*} [Zero α]
    (f : Definition73AssociatedVariables d data.incidence → α) : Prop :=
  ∀ input, input.2 ∉ definition73AssociatedTimeDomain data.layers tau →
    f input = 0

/-- Support on `D` is equivalent to being unchanged by the lifted-domain
indicator. -/
theorem Definition73SupportedOnStrictTimeDomain.indicator_eq
    {d : ℕ} {data : MoleculeData} {tau : PositiveLayerWidth}
    {α : Type*} [Zero α]
    {f : Definition73AssociatedVariables d data.incidence → α}
    (hf : Definition73SupportedOnStrictTimeDomain data tau f) :
    (definition73LiftedAssociatedTimeDomain d data tau).indicator f = f := by
  funext input
  by_cases hmem :
      input ∈ definition73LiftedAssociatedTimeDomain d data tau
  · simp [Set.indicator, hmem]
  · have houtside :
        input.2 ∉ definition73AssociatedTimeDomain data.layers tau := by
      simpa using hmem
    simp [Set.indicator, hmem, hf input houtside]

/-- Indicator representation and restricted-measure representation give the
same totalized real integral, without an integrability hypothesis. -/
theorem definition73_integral_indicator_eq_strict
    {d : ℕ} (data : MoleculeData) (tau : PositiveLayerWidth)
    (f : Definition73AssociatedVariables d data.incidence → ℝ) :
    (∫ input,
        (definition73LiftedAssociatedTimeDomain d data tau).indicator f input
        ∂(definition73AssociatedLebesgueVolume d data.incidence)) =
      ∫ input, f input
        ∂(definition73StrictAssociatedLebesgueVolume d data tau) := by
  rw [integral_indicator
      (measurableSet_definition73LiftedAssociatedTimeDomain d data tau),
    definition73StrictAssociatedLebesgueVolume_eq_restrict]

/-- The corresponding indicator/restriction identity for nonnegative
extended integrals. -/
theorem definition73_lintegral_indicator_eq_strict
    {d : ℕ} (data : MoleculeData) (tau : PositiveLayerWidth)
    (f : Definition73AssociatedVariables d data.incidence → ℝ≥0∞) :
    (∫⁻ input,
        (definition73LiftedAssociatedTimeDomain d data tau).indicator f input
        ∂(definition73AssociatedLebesgueVolume d data.incidence)) =
      ∫⁻ input, f input
        ∂(definition73StrictAssociatedLebesgueVolume d data tau) := by
  rw [lintegral_indicator
      (measurableSet_definition73LiftedAssociatedTimeDomain d data tau),
    definition73StrictAssociatedLebesgueVolume_eq_restrict]

/-- For a function already containing `1_D`, full-product and strict-product
integrability are equivalent. -/
theorem Definition73SupportedOnStrictTimeDomain.integrable_iff_strict
    {d : ℕ} {data : MoleculeData} {tau : PositiveLayerWidth}
    {f : Definition73AssociatedVariables d data.incidence → ℝ}
    (hf : Definition73SupportedOnStrictTimeDomain data tau f) :
    Integrable f (definition73AssociatedLebesgueVolume d data.incidence) ↔
      Integrable f
        (definition73StrictAssociatedLebesgueVolume d data tau) := by
  calc
    Integrable f (definition73AssociatedLebesgueVolume d data.incidence) ↔
        Integrable
          ((definition73LiftedAssociatedTimeDomain d data tau).indicator f)
          (definition73AssociatedLebesgueVolume d data.incidence) := by
      rw [hf.indicator_eq]
    _ ↔ Integrable f
          ((definition73AssociatedLebesgueVolume d data.incidence).restrict
            (definition73LiftedAssociatedTimeDomain d data tau)) :=
      integrable_indicator_iff
        (measurableSet_definition73LiftedAssociatedTimeDomain d data tau)
    _ ↔ Integrable f
          (definition73StrictAssociatedLebesgueVolume d data tau) := by
      rw [definition73StrictAssociatedLebesgueVolume_eq_restrict]

/-- A real function already containing `1_D` has the same totalized integral
under the full and strict measures. -/
theorem Definition73SupportedOnStrictTimeDomain.integral_eq_strict
    {d : ℕ} {data : MoleculeData} {tau : PositiveLayerWidth}
    {f : Definition73AssociatedVariables d data.incidence → ℝ}
    (hf : Definition73SupportedOnStrictTimeDomain data tau f) :
    (∫ input, f input
        ∂(definition73AssociatedLebesgueVolume d data.incidence)) =
      ∫ input, f input
        ∂(definition73StrictAssociatedLebesgueVolume d data tau) := by
  calc
    _ = ∫ input,
          (definition73LiftedAssociatedTimeDomain d data tau).indicator f input
          ∂(definition73AssociatedLebesgueVolume d data.incidence) := by
      rw [hf.indicator_eq]
    _ = _ := definition73_integral_indicator_eq_strict data tau f

/-- An extended-nonnegative function already containing `1_D` likewise has
the same lower integral under the full and strict measures. -/
theorem Definition73SupportedOnStrictTimeDomain.lintegral_eq_strict
    {d : ℕ} {data : MoleculeData} {tau : PositiveLayerWidth}
    {f : Definition73AssociatedVariables d data.incidence → ℝ≥0∞}
    (hf : Definition73SupportedOnStrictTimeDomain data tau f) :
    (∫⁻ input, f input
        ∂(definition73AssociatedLebesgueVolume d data.incidence)) =
      ∫⁻ input, f input
        ∂(definition73StrictAssociatedLebesgueVolume d data tau) := by
  calc
    _ = ∫⁻ input,
          (definition73LiftedAssociatedTimeDomain d data tau).indicator f input
          ∂(definition73AssociatedLebesgueVolume d data.incidence) := by
      rw [hf.indicator_eq]
    _ = _ := definition73_lintegral_indicator_eq_strict data tau f

/-- Fubini with phase variables outside and strict atom times inside. -/
theorem definition73_integral_strict_fubini_phase_time
    {d : ℕ} (data : MoleculeData) (tau : PositiveLayerWidth)
    (f : Definition73AssociatedVariables d data.incidence → ℝ)
    (hf : Integrable f
      (definition73StrictAssociatedLebesgueVolume d data tau)) :
    (∫ input, f input
        ∂(definition73StrictAssociatedLebesgueVolume d data tau)) =
      ∫ zEdges,
        ∫ times in definition73AssociatedTimeDomain data.layers tau,
          f (zEdges, times)
          ∂(definition73AtomTimeLebesgueVolume data.incidence)
        ∂(volume : Measure
          (Definition73StarPhaseConfiguration d data.incidence)) := by
  unfold definition73StrictAssociatedLebesgueVolume
    definition73StrictAtomTimeLebesgueVolume at hf ⊢
  exact integral_prod f hf

/-- Symmetric Fubini with strict atom times outside and phase variables
inside. -/
theorem definition73_integral_strict_fubini_time_phase
    {d : ℕ} (data : MoleculeData) (tau : PositiveLayerWidth)
    (f : Definition73AssociatedVariables d data.incidence → ℝ)
    (hf : Integrable f
      (definition73StrictAssociatedLebesgueVolume d data tau)) :
    (∫ input, f input
        ∂(definition73StrictAssociatedLebesgueVolume d data tau)) =
      ∫ times in definition73AssociatedTimeDomain data.layers tau,
        ∫ zEdges, f (zEdges, times)
          ∂(volume : Measure
            (Definition73StarPhaseConfiguration d data.incidence))
        ∂(definition73AtomTimeLebesgueVolume data.incidence) := by
  unfold definition73StrictAssociatedLebesgueVolume
    definition73StrictAtomTimeLebesgueVolume at hf ⊢
  exact integral_prod_symm f hf

/-- Tonelli with phase variables outside and strict atom times inside. -/
theorem definition73_lintegral_strict_tonelli_phase_time
    {d : ℕ} (data : MoleculeData) (tau : PositiveLayerWidth)
    (f : Definition73AssociatedVariables d data.incidence → ℝ≥0∞)
    (hf : Measurable f) :
    (∫⁻ input, f input
        ∂(definition73StrictAssociatedLebesgueVolume d data tau)) =
      ∫⁻ zEdges,
        ∫⁻ times in definition73AssociatedTimeDomain data.layers tau,
          f (zEdges, times)
          ∂(definition73AtomTimeLebesgueVolume data.incidence)
        ∂(volume : Measure
          (Definition73StarPhaseConfiguration d data.incidence)) := by
  unfold definition73StrictAssociatedLebesgueVolume
    definition73StrictAtomTimeLebesgueVolume
  exact lintegral_prod f hf.aemeasurable

/-- Symmetric Tonelli with strict atom times outside and phase variables
inside. -/
theorem definition73_lintegral_strict_tonelli_time_phase
    {d : ℕ} (data : MoleculeData) (tau : PositiveLayerWidth)
    (f : Definition73AssociatedVariables d data.incidence → ℝ≥0∞)
    (hf : Measurable f) :
    (∫⁻ input, f input
        ∂(definition73StrictAssociatedLebesgueVolume d data tau)) =
      ∫⁻ times in definition73AssociatedTimeDomain data.layers tau,
        ∫⁻ zEdges, f (zEdges, times)
          ∂(volume : Measure
            (Definition73StarPhaseConfiguration d data.incidence))
        ∂(definition73AtomTimeLebesgueVolume data.incidence) := by
  unfold definition73StrictAssociatedLebesgueVolume
    definition73StrictAtomTimeLebesgueVolume
  exact lintegral_prod_symm' f hf

/-- Taking the extended nonnegative absolute value preserves strict-time
support.  This is a transformation of a named input, not an identification of
its raw and pointwise-magnitude readings. -/
theorem Definition73SupportedOnStrictTimeDomain.ennrealOfReal_abs
    {d : ℕ} {data : MoleculeData} {tau : PositiveLayerWidth}
    {f : Definition73AssociatedVariables d data.incidence → ℝ}
    (hf : Definition73SupportedOnStrictTimeDomain data tau f) :
    Definition73SupportedOnStrictTimeDomain data tau
      (fun input ↦ ENNReal.ofReal |f input|) := by
  intro input htime
  change ENNReal.ofReal |f input| = 0
  rw [hf input htime]
  simp

/-- A supported integrable real function may be integrated over the full
measure and then expanded by Fubini over phase and strict time. -/
theorem Definition73SupportedOnStrictTimeDomain.integral_eq_fubini_phase_time
    {d : ℕ} {data : MoleculeData} {tau : PositiveLayerWidth}
    {f : Definition73AssociatedVariables d data.incidence → ℝ}
    (hsupport : Definition73SupportedOnStrictTimeDomain data tau f)
    (hintegrable : Integrable f
      (definition73AssociatedLebesgueVolume d data.incidence)) :
    (∫ input, f input
        ∂(definition73AssociatedLebesgueVolume d data.incidence)) =
      ∫ zEdges,
        ∫ times in definition73AssociatedTimeDomain data.layers tau,
          f (zEdges, times)
          ∂(definition73AtomTimeLebesgueVolume data.incidence)
        ∂(volume : Measure
          (Definition73StarPhaseConfiguration d data.incidence)) := by
  calc
    _ = ∫ input, f input
          ∂(definition73StrictAssociatedLebesgueVolume d data tau) :=
      hsupport.integral_eq_strict
    _ = _ := definition73_integral_strict_fubini_phase_time data tau f
      (hsupport.integrable_iff_strict.mp hintegrable)

/-- The symmetric full-measure Fubini expansion for a supported integrable
real function. -/
theorem Definition73SupportedOnStrictTimeDomain.integral_eq_fubini_time_phase
    {d : ℕ} {data : MoleculeData} {tau : PositiveLayerWidth}
    {f : Definition73AssociatedVariables d data.incidence → ℝ}
    (hsupport : Definition73SupportedOnStrictTimeDomain data tau f)
    (hintegrable : Integrable f
      (definition73AssociatedLebesgueVolume d data.incidence)) :
    (∫ input, f input
        ∂(definition73AssociatedLebesgueVolume d data.incidence)) =
      ∫ times in definition73AssociatedTimeDomain data.layers tau,
        ∫ zEdges, f (zEdges, times)
          ∂(volume : Measure
            (Definition73StarPhaseConfiguration d data.incidence))
        ∂(definition73AtomTimeLebesgueVolume data.incidence) := by
  calc
    _ = ∫ input, f input
          ∂(definition73StrictAssociatedLebesgueVolume d data tau) :=
      hsupport.integral_eq_strict
    _ = _ := definition73_integral_strict_fubini_time_phase data tau f
      (hsupport.integrable_iff_strict.mp hintegrable)

/-- Absolute-mass Tonelli expansion for a measurable supported real
function.  The absolute value is explicit, so this applies separately to
each raw or pointwise-magnitude input without conflating them. -/
theorem Definition73SupportedOnStrictTimeDomain.lintegral_abs_eq_tonelli_phase_time
    {d : ℕ} {data : MoleculeData} {tau : PositiveLayerWidth}
    {f : Definition73AssociatedVariables d data.incidence → ℝ}
    (hsupport : Definition73SupportedOnStrictTimeDomain data tau f)
    (hmeasurable : Measurable f) :
    (∫⁻ input, ENNReal.ofReal |f input|
        ∂(definition73AssociatedLebesgueVolume d data.incidence)) =
      ∫⁻ zEdges,
        ∫⁻ times in definition73AssociatedTimeDomain data.layers tau,
          ENNReal.ofReal |f (zEdges, times)|
          ∂(definition73AtomTimeLebesgueVolume data.incidence)
        ∂(volume : Measure
          (Definition73StarPhaseConfiguration d data.incidence)) := by
  calc
    _ = ∫⁻ input, ENNReal.ofReal |f input|
          ∂(definition73StrictAssociatedLebesgueVolume d data tau) :=
      hsupport.ennrealOfReal_abs.lintegral_eq_strict
    _ = _ := definition73_lintegral_strict_tonelli_phase_time data tau
      (fun input ↦ ENNReal.ofReal |f input|)
      hmeasurable.abs.ennreal_ofReal

/-- Symmetric absolute-mass Tonelli expansion. -/
theorem Definition73SupportedOnStrictTimeDomain.lintegral_abs_eq_tonelli_time_phase
    {d : ℕ} {data : MoleculeData} {tau : PositiveLayerWidth}
    {f : Definition73AssociatedVariables d data.incidence → ℝ}
    (hsupport : Definition73SupportedOnStrictTimeDomain data tau f)
    (hmeasurable : Measurable f) :
    (∫⁻ input, ENNReal.ofReal |f input|
        ∂(definition73AssociatedLebesgueVolume d data.incidence)) =
      ∫⁻ times in definition73AssociatedTimeDomain data.layers tau,
        ∫⁻ zEdges, ENNReal.ofReal |f (zEdges, times)|
          ∂(volume : Measure
            (Definition73StarPhaseConfiguration d data.incidence))
        ∂(definition73AtomTimeLebesgueVolume data.incidence) := by
  calc
    _ = ∫⁻ input, ENNReal.ofReal |f input|
          ∂(definition73StrictAssociatedLebesgueVolume d data tau) :=
      hsupport.ennrealOfReal_abs.lintegral_eq_strict
    _ = _ := definition73_lintegral_strict_tonelli_time_phase data tau
      (fun input ↦ ENNReal.ofReal |f input|)
      hmeasurable.abs.ennreal_ofReal

/-! ## Strict-domain support of the four existing full-molecule inputs -/

/-- The full-molecule phase carrier equivalence leaves the atom-time
coordinate literally unchanged. -/
@[simp]
theorem definition73FullAssociatedVariablesAllEdgeMeasurableEquiv_snd
    {d : ℕ} {data : MoleculeData} (hfull : data.IsFull)
    (input : Definition73AssociatedVariables d data.incidence) :
    ((definition73FullAssociatedVariablesAllEdgeMeasurableEquiv hfull)
      input).2 = input.2 :=
  rfl

/-- The auxiliary signed printed-minus input contains its explicit `1_D`
factor and hence vanishes outside the strict time domain. -/
theorem definition73FullLiteralMinusRawInput_supportedOnStrictTimeDomain
    {d : ℕ} {data : MoleculeData}
    {wellFormed : data.WellFormed} {epsilon : ℝ}
    (hfull : data.IsFull)
    (lowestLayerPositive : 1 ≤ data.layers.bounds.ellLo)
    (labels : NormalizedLineLabeling data.incidence)
    (tau : PositiveLayerWidth) (fA : ApproximateOneParticleDensity d)
    (initialLinks :
      AdmissibleInitialLinkFactor (d := d) wellFormed labels epsilon) :
    Definition73SupportedOnStrictTimeDomain data tau
      (definition73FullLiteralMinusRawInput hfull lowestLayerPositive labels tau
        fA initialLinks) := by
  intro input htime
  simp [definition73FullLiteralMinusRawInput,
    definition73AllEdgeLiteralMinusRawInput,
    associatedInputQMLiteralMinusRaw, htime]

/-- The auxiliary signed proof-compatible-plus input has the same exact
strict-time support, with no comparison to the minus reading. -/
theorem definition73FullProofPlusRawInput_supportedOnStrictTimeDomain
    {d : ℕ} {data : MoleculeData}
    {wellFormed : data.WellFormed} {epsilon : ℝ}
    (hfull : data.IsFull)
    (lowestLayerPositive : 1 ≤ data.layers.bounds.ellLo)
    (labels : NormalizedLineLabeling data.incidence)
    (tau : PositiveLayerWidth) (fA : ApproximateOneParticleDensity d)
    (initialLinks :
      AdmissibleInitialLinkFactor (d := d) wellFormed labels epsilon) :
    Definition73SupportedOnStrictTimeDomain data tau
      (definition73FullProofPlusRawInput hfull lowestLayerPositive labels tau
        fA initialLinks) := by
  intro input htime
  simp [definition73FullProofPlusRawInput,
    definition73AllEdgeProofPlusRawInput,
    associatedInputQMProofCompatiblePlus, htime]

/-- The literal pointwise-magnitude input printed in (7.8) vanishes outside
the strict time domain. -/
theorem definition73FullLiteralEquation78Input_supportedOnStrictTimeDomain
    {d : ℕ} {data : MoleculeData}
    {wellFormed : data.WellFormed} {epsilon : ℝ}
    (hfull : data.IsFull)
    (lowestLayerPositive : 1 ≤ data.layers.bounds.ellLo)
    (labels : NormalizedLineLabeling data.incidence)
    (tau : PositiveLayerWidth) (fA : ApproximateOneParticleDensity d)
    (initialLinks :
      AdmissibleInitialLinkFactor (d := d) wellFormed labels epsilon) :
    Definition73SupportedOnStrictTimeDomain data tau
      (definition73FullLiteralEquation78Input hfull lowestLayerPositive
        labels tau fA initialLinks) := by
  intro input htime
  simp [definition73FullLiteralEquation78Input,
    definition73AllEdgeLiteralEquation78Input,
    associatedInputQMLiteralEquation78, htime]

/-- The proof-compatible-plus pointwise-magnitude input vanishes outside the
strict time domain, without any claim that it equals the literal minus input.
-/
theorem definition73FullProofPlusMagnitudeInput_supportedOnStrictTimeDomain
    {d : ℕ} {data : MoleculeData}
    {wellFormed : data.WellFormed} {epsilon : ℝ}
    (hfull : data.IsFull)
    (lowestLayerPositive : 1 ≤ data.layers.bounds.ellLo)
    (labels : NormalizedLineLabeling data.incidence)
    (tau : PositiveLayerWidth) (fA : ApproximateOneParticleDensity d)
    (initialLinks :
      AdmissibleInitialLinkFactor (d := d) wellFormed labels epsilon) :
    Definition73SupportedOnStrictTimeDomain data tau
      (definition73FullProofPlusMagnitudeInput hfull lowestLayerPositive labels
        tau fA initialLinks) := by
  intro input htime
  simp [definition73FullProofPlusMagnitudeInput,
    definition73AllEdgeProofPlusMagnitudeInput,
    associatedInputQMProofCompatiblePlusMagnitude, htime]

/-! ## Bundled full-measure/restricted-measure interfaces -/

/-- The complete measure-theoretic data needed to use one named Definition
7.3 input with the explicit Lebesgue `dt_M`.  It contains only measurability
and exact strict-domain support; all integral conclusions below are derived
from those fields. -/
structure Definition73LebesgueTimeInputBridge
    {d : ℕ} (data : MoleculeData) (tau : PositiveLayerWidth)
    (f : Definition73AssociatedVariables d data.incidence → ℝ) : Prop where
  measurable : Measurable f
  supported : Definition73SupportedOnStrictTimeDomain data tau f

namespace Definition73LebesgueTimeInputBridge

/-- Full-measure integrability is exactly strict-time integrability for a
certified Definition 7.3 input. -/
theorem integrable_iff_strict
    {d : ℕ} {data : MoleculeData} {tau : PositiveLayerWidth}
    {f : Definition73AssociatedVariables d data.incidence → ℝ}
    (bridge : Definition73LebesgueTimeInputBridge data tau f) :
    Integrable f (definition73AssociatedLebesgueVolume d data.incidence) ↔
      Integrable f
        (definition73StrictAssociatedLebesgueVolume d data tau) :=
  bridge.supported.integrable_iff_strict

/-- The restricted-side integral retains the existing `1_D` syntactically.
Because that factor is pointwise one on the restricted domain, retaining it
does not change the integral a second time. -/
theorem integral_eq_strict
    {d : ℕ} {data : MoleculeData} {tau : PositiveLayerWidth}
    {f : Definition73AssociatedVariables d data.incidence → ℝ}
    (bridge : Definition73LebesgueTimeInputBridge data tau f) :
    (∫ input, f input
        ∂(definition73AssociatedLebesgueVolume d data.incidence)) =
      ∫ input, f input
        ∂(definition73StrictAssociatedLebesgueVolume d data tau) :=
  bridge.supported.integral_eq_strict

/-- Phase-then-strict-time Fubini expansion under precisely the remaining
integrability premise. -/
theorem integral_eq_fubini_phase_time
    {d : ℕ} {data : MoleculeData} {tau : PositiveLayerWidth}
    {f : Definition73AssociatedVariables d data.incidence → ℝ}
    (bridge : Definition73LebesgueTimeInputBridge data tau f)
    (hintegrable : Integrable f
      (definition73AssociatedLebesgueVolume d data.incidence)) :
    (∫ input, f input
        ∂(definition73AssociatedLebesgueVolume d data.incidence)) =
      ∫ zEdges,
        ∫ times in definition73AssociatedTimeDomain data.layers tau,
          f (zEdges, times)
          ∂(definition73AtomTimeLebesgueVolume data.incidence)
        ∂(volume : Measure
          (Definition73StarPhaseConfiguration d data.incidence)) :=
  bridge.supported.integral_eq_fubini_phase_time hintegrable

/-- Strict-time-then-phase Fubini expansion under the same exact premise. -/
theorem integral_eq_fubini_time_phase
    {d : ℕ} {data : MoleculeData} {tau : PositiveLayerWidth}
    {f : Definition73AssociatedVariables d data.incidence → ℝ}
    (bridge : Definition73LebesgueTimeInputBridge data tau f)
    (hintegrable : Integrable f
      (definition73AssociatedLebesgueVolume d data.incidence)) :
    (∫ input, f input
        ∂(definition73AssociatedLebesgueVolume d data.incidence)) =
      ∫ times in definition73AssociatedTimeDomain data.layers tau,
        ∫ zEdges, f (zEdges, times)
          ∂(volume : Measure
            (Definition73StarPhaseConfiguration d data.incidence))
        ∂(definition73AtomTimeLebesgueVolume data.incidence) :=
  bridge.supported.integral_eq_fubini_time_phase hintegrable

/-- Absolute-mass Tonelli requires no finiteness premise. -/
theorem lintegral_abs_eq_tonelli_phase_time
    {d : ℕ} {data : MoleculeData} {tau : PositiveLayerWidth}
    {f : Definition73AssociatedVariables d data.incidence → ℝ}
    (bridge : Definition73LebesgueTimeInputBridge data tau f) :
    (∫⁻ input, ENNReal.ofReal |f input|
        ∂(definition73AssociatedLebesgueVolume d data.incidence)) =
      ∫⁻ zEdges,
        ∫⁻ times in definition73AssociatedTimeDomain data.layers tau,
          ENNReal.ofReal |f (zEdges, times)|
          ∂(definition73AtomTimeLebesgueVolume data.incidence)
        ∂(volume : Measure
          (Definition73StarPhaseConfiguration d data.incidence)) :=
  bridge.supported.lintegral_abs_eq_tonelli_phase_time bridge.measurable

/-- Symmetric absolute-mass Tonelli, again with no finiteness premise. -/
theorem lintegral_abs_eq_tonelli_time_phase
    {d : ℕ} {data : MoleculeData} {tau : PositiveLayerWidth}
    {f : Definition73AssociatedVariables d data.incidence → ℝ}
    (bridge : Definition73LebesgueTimeInputBridge data tau f) :
    (∫⁻ input, ENNReal.ofReal |f input|
        ∂(definition73AssociatedLebesgueVolume d data.incidence)) =
      ∫⁻ times in definition73AssociatedTimeDomain data.layers tau,
        ∫⁻ zEdges, ENNReal.ofReal |f (zEdges, times)|
          ∂(volume : Measure
            (Definition73StarPhaseConfiguration d data.incidence))
        ∂(definition73AtomTimeLebesgueVolume data.incidence) :=
  bridge.supported.lintegral_abs_eq_tonelli_time_phase bridge.measurable

end Definition73LebesgueTimeInputBridge

/-! ## Four source-distinct input packages -/

/-- Lebesgue-time bridge for the auxiliary signed printed-minus input.  The
name says `Auxiliary` because the locked (7.8) itself contains magnitudes. -/
theorem definition73FullAuxiliaryLiteralMinusRawLebesgueTimeBridge
    {d : ℕ} {data : MoleculeData}
    {wellFormed : data.WellFormed} {epsilon : ℝ}
    (hfull : data.IsFull)
    (lowestLayerPositive : 1 ≤ data.layers.bounds.ellLo)
    (labels : NormalizedLineLabeling data.incidence)
    (tau : PositiveLayerWidth) (fA : ApproximateOneParticleDensity d)
    (initialLinks :
      AdmissibleInitialLinkFactor (d := d) wellFormed labels epsilon) :
    Definition73LebesgueTimeInputBridge data tau
      (definition73FullLiteralMinusRawInput hfull lowestLayerPositive labels tau
        fA initialLinks) where
  measurable := measurable_definition73FullLiteralMinusRawInput hfull
    lowestLayerPositive labels tau fA initialLinks
  supported := definition73FullLiteralMinusRawInput_supportedOnStrictTimeDomain
    hfull lowestLayerPositive labels tau fA initialLinks

/-- Lebesgue-time bridge for the auxiliary signed proof-compatible-plus
input. -/
theorem definition73FullAuxiliaryProofPlusRawLebesgueTimeBridge
    {d : ℕ} {data : MoleculeData}
    {wellFormed : data.WellFormed} {epsilon : ℝ}
    (hfull : data.IsFull)
    (lowestLayerPositive : 1 ≤ data.layers.bounds.ellLo)
    (labels : NormalizedLineLabeling data.incidence)
    (tau : PositiveLayerWidth) (fA : ApproximateOneParticleDensity d)
    (initialLinks :
      AdmissibleInitialLinkFactor (d := d) wellFormed labels epsilon) :
    Definition73LebesgueTimeInputBridge data tau
      (definition73FullProofPlusRawInput hfull lowestLayerPositive labels tau fA
        initialLinks) where
  measurable := measurable_definition73FullProofPlusRawInput hfull
    lowestLayerPositive labels tau fA initialLinks
  supported := definition73FullProofPlusRawInput_supportedOnStrictTimeDomain
    hfull lowestLayerPositive labels tau fA initialLinks

/-- Lebesgue-time bridge for the literal pointwise-magnitude input in locked
equation (7.8), retaining its printed minus spatial shift. -/
theorem definition73FullLiteralEquation78LebesgueTimeBridge
    {d : ℕ} {data : MoleculeData}
    {wellFormed : data.WellFormed} {epsilon : ℝ}
    (hfull : data.IsFull)
    (lowestLayerPositive : 1 ≤ data.layers.bounds.ellLo)
    (labels : NormalizedLineLabeling data.incidence)
    (tau : PositiveLayerWidth) (fA : ApproximateOneParticleDensity d)
    (initialLinks :
      AdmissibleInitialLinkFactor (d := d) wellFormed labels epsilon) :
    Definition73LebesgueTimeInputBridge data tau
      (definition73FullLiteralEquation78Input hfull lowestLayerPositive
        labels tau fA initialLinks) where
  measurable := measurable_definition73FullLiteralEquation78Input hfull
    lowestLayerPositive labels tau fA initialLinks
  supported :=
    definition73FullLiteralEquation78Input_supportedOnStrictTimeDomain
      hfull lowestLayerPositive labels tau fA initialLinks

/-- Lebesgue-time bridge for the proof-compatible-plus pointwise-magnitude
input, kept separate from the literal minus reading. -/
theorem definition73FullProofPlusMagnitudeLebesgueTimeBridge
    {d : ℕ} {data : MoleculeData}
    {wellFormed : data.WellFormed} {epsilon : ℝ}
    (hfull : data.IsFull)
    (lowestLayerPositive : 1 ≤ data.layers.bounds.ellLo)
    (labels : NormalizedLineLabeling data.incidence)
    (tau : PositiveLayerWidth) (fA : ApproximateOneParticleDensity d)
    (initialLinks :
      AdmissibleInitialLinkFactor (d := d) wellFormed labels epsilon) :
    Definition73LebesgueTimeInputBridge data tau
      (definition73FullProofPlusMagnitudeInput hfull lowestLayerPositive labels
        tau fA initialLinks) where
  measurable := measurable_definition73FullProofPlusMagnitudeInput hfull
    lowestLayerPositive labels tau fA initialLinks
  supported :=
    definition73FullProofPlusMagnitudeInput_supportedOnStrictTimeDomain
      hfull lowestLayerPositive labels tau fA initialLinks

/-! ## Exact bridge to the full real time carrier in equation (7.6) -/

/-- The literal atom-time carrier `R^{|M|}` integrated over in equation
(7.6).  This is deliberately distinct from the implementation carrier
`Definition73AtomTimes M = M.Atom -> R_+`. -/
abbrev Definition73RealAtomTimes (M : RawIncidence) := M.Atom → ℝ

/-- The literal phase-time carrier of (7.6), with the exact star-edge phase
carrier and a real time coordinate for every atom. -/
abbrev Definition73RealAssociatedVariables (d : ℕ) (M : RawIncidence) :=
  Definition73StarPhaseConfiguration d M × Definition73RealAtomTimes M

/-- Coordinatewise inclusion of the implementation's nonnegative atom times
into the paper's real atom-time carrier. -/
def definition73AtomTimeCoe (M : RawIncidence) :
    Definition73AtomTimes M → Definition73RealAtomTimes M :=
  fun times atom ↦ (times atom : ℝ)

/-- Coordinatewise measurable retraction from real atom times to
nonnegative atom times.  Outside the nonnegative orthant this clamps negative
coordinates to zero; all representation identities use it only on the
orthant. -/
def definition73AtomTimeToNNReal (M : RawIncidence) :
    Definition73RealAtomTimes M → Definition73AtomTimes M :=
  fun times atom ↦ Real.toNNReal (times atom)

/-- The nonnegative orthant inside the paper's real atom-time carrier. -/
def definition73NonnegativeTimeOrthant (M : RawIncidence) :
    Set (Definition73RealAtomTimes M) :=
  Set.univ.pi fun _ ↦ Set.Ici 0

@[simp]
theorem mem_definition73NonnegativeTimeOrthant_iff
    {M : RawIncidence} {times : Definition73RealAtomTimes M} :
    times ∈ definition73NonnegativeTimeOrthant M ↔
      ∀ atom : M.Atom, 0 ≤ times atom := by
  simp [definition73NonnegativeTimeOrthant, Pi.le_def]

/-- Coordinatewise inclusion into real atom times is measurable. -/
theorem measurable_definition73AtomTimeCoe (M : RawIncidence) :
    Measurable (definition73AtomTimeCoe M) := by
  unfold definition73AtomTimeCoe
  exact measurable_pi_lambda _ fun atom ↦
    measurable_coe_nnreal_real.comp (measurable_pi_apply atom)

/-- Coordinatewise `Real.toNNReal` is measurable. -/
theorem measurable_definition73AtomTimeToNNReal (M : RawIncidence) :
    Measurable (definition73AtomTimeToNNReal M) := by
  unfold definition73AtomTimeToNNReal
  exact measurable_pi_lambda _ fun atom ↦
    measurable_real_toNNReal.comp (measurable_pi_apply atom)

/-- The finite-dimensional nonnegative orthant is Borel measurable. -/
theorem measurableSet_definition73NonnegativeTimeOrthant
    (M : RawIncidence) :
    MeasurableSet (definition73NonnegativeTimeOrthant M) := by
  unfold definition73NonnegativeTimeOrthant
  exact MeasurableSet.univ_pi fun _ ↦ measurableSet_Ici

/-- Retraction after inclusion is exactly the identity on implementation
atom-time tuples. -/
@[simp]
theorem definition73AtomTimeToNNReal_coe
    (M : RawIncidence) (times : Definition73AtomTimes M) :
    definition73AtomTimeToNNReal M (definition73AtomTimeCoe M times) =
      times := by
  funext atom
  simp [definition73AtomTimeToNNReal, definition73AtomTimeCoe]

/-- Inclusion after retraction is exactly the identity on the nonnegative
orthant of the paper carrier. -/
theorem definition73AtomTimeCoe_toNNReal_of_mem
    (M : RawIncidence) (times : Definition73RealAtomTimes M)
    (htimes : times ∈ definition73NonnegativeTimeOrthant M) :
    definition73AtomTimeCoe M (definition73AtomTimeToNNReal M times) =
      times := by
  funext atom
  simp only [definition73AtomTimeCoe, definition73AtomTimeToNNReal]
  exact Real.coe_toNNReal (times atom)
    (mem_definition73NonnegativeTimeOrthant_iff.mp htimes atom)

/-- The implementation atom-time carrier is measurably equivalent to the
actual nonnegative orthant inside the paper's real atom-time carrier. -/
def definition73AtomTimesOrthantMeasurableEquiv (M : RawIncidence) :
    Definition73AtomTimes M ≃ᵐ
      {times : Definition73RealAtomTimes M //
        times ∈ definition73NonnegativeTimeOrthant M} where
  toEquiv :=
    { toFun := fun times ↦ ⟨definition73AtomTimeCoe M times,
          mem_definition73NonnegativeTimeOrthant_iff.mpr
            (fun atom ↦ (times atom).property)⟩
      invFun := fun times ↦ definition73AtomTimeToNNReal M times.1
      left_inv := definition73AtomTimeToNNReal_coe M
      right_inv := fun times ↦ Subtype.ext
        (definition73AtomTimeCoe_toNNReal_of_mem M times.1 times.2) }
  measurable_toFun := (measurable_definition73AtomTimeCoe M).subtype_mk
  measurable_invFun :=
    (measurable_definition73AtomTimeToNNReal M).comp measurable_subtype_coe

/-- Freeze the forward carrier equivalence: forgetting the orthant subtype is
literally coordinatewise coercion to real time. -/
@[simp]
theorem definition73AtomTimesOrthantMeasurableEquiv_apply_val
    (M : RawIncidence) (times : Definition73AtomTimes M) :
    (definition73AtomTimesOrthantMeasurableEquiv M times).1 =
      definition73AtomTimeCoe M times :=
  rfl

/-- Freeze the inverse carrier equivalence: it is literally coordinatewise
`Real.toNNReal` on the orthant. -/
@[simp]
theorem definition73AtomTimesOrthantMeasurableEquiv_symm_apply
    (M : RawIncidence)
    (times : {times : Definition73RealAtomTimes M //
      times ∈ definition73NonnegativeTimeOrthant M}) :
    (definition73AtomTimesOrthantMeasurableEquiv M).symm times =
      definition73AtomTimeToNNReal M times.1 :=
  rfl

/-- Lebesgue volume on the literal real atom-time carrier in (7.6). -/
def definition73RealAtomTimeLebesgueVolume (M : RawIncidence) :
    Measure (Definition73RealAtomTimes M) :=
  volume

/-- The real atom-time volume is literally the finite product of ordinary
one-dimensional real Lebesgue measures. -/
theorem definition73RealAtomTimeLebesgueVolume_eq_pi (M : RawIncidence) :
    definition73RealAtomTimeLebesgueVolume M =
      Measure.pi (fun _ : M.Atom ↦ (volume : Measure ℝ)) := by
  unfold definition73RealAtomTimeLebesgueVolume
  rw [volume_pi]

/-- Real atom-time Lebesgue volume is sigma-finite. -/
instance definition73RealAtomTimeLebesgueVolume_sigmaFinite
    (M : RawIncidence) :
    SigmaFinite (definition73RealAtomTimeLebesgueVolume M) := by
  unfold definition73RealAtomTimeLebesgueVolume
  infer_instance

/-- Exact finite-product normalization bridge.  Pushing the implementation's
`R_+^{|M|}` volume through coordinatewise inclusion gives ordinary volume on
`R^{|M|}` restricted to the nonnegative orthant. -/
theorem definition73AtomTimeLebesgueVolume_map_coe (M : RawIncidence) :
    Measure.map (definition73AtomTimeCoe M)
        (definition73AtomTimeLebesgueVolume M) =
      (definition73RealAtomTimeLebesgueVolume M).restrict
        (definition73NonnegativeTimeOrthant M) := by
  haveI : ∀ _ : M.Atom,
      SigmaFinite (Measure.map ((↑) : ℝ≥0 → ℝ)
        definition73NonnegativeLebesgueMeasure) := fun _ ↦ by
    rw [definition73NonnegativeLebesgueMeasure_map_coe]
    infer_instance
  unfold definition73AtomTimeLebesgueVolume definition73AtomTimeCoe
    definition73RealAtomTimeLebesgueVolume
    definition73NonnegativeTimeOrthant
  rw [Measure.pi_map_pi (hμ := this) (fun _ ↦
    measurable_coe_nnreal_real.aemeasurable)]
  simp_rw [definition73NonnegativeLebesgueMeasure_map_coe]
  rw [← Measure.restrict_pi_pi]
  rw [← volume_pi]

/-- Inclusion of implementation associated variables into the paper's
phase-times-real-time carrier. -/
def definition73AssociatedTimeCoe (d : ℕ) (M : RawIncidence) :
    Definition73AssociatedVariables d M →
      Definition73RealAssociatedVariables d M :=
  fun input ↦ (input.1, definition73AtomTimeCoe M input.2)

/-- The measurable phase-preserving retraction from the paper carrier to the
implementation carrier. -/
def definition73AssociatedTimeToNNReal (d : ℕ) (M : RawIncidence) :
    Definition73RealAssociatedVariables d M →
      Definition73AssociatedVariables d M :=
  fun input ↦ (input.1, definition73AtomTimeToNNReal M input.2)

/-- The lifted nonnegative time orthant in the complete paper carrier. -/
def definition73LiftedNonnegativeTimeOrthant (d : ℕ) (M : RawIncidence) :
    Set (Definition73RealAssociatedVariables d M) :=
  Set.univ ×ˢ definition73NonnegativeTimeOrthant M

@[simp]
theorem mem_definition73LiftedNonnegativeTimeOrthant_iff
    {d : ℕ} {M : RawIncidence}
    {input : Definition73RealAssociatedVariables d M} :
    input ∈ definition73LiftedNonnegativeTimeOrthant d M ↔
      input.2 ∈ definition73NonnegativeTimeOrthant M := by
  simp [definition73LiftedNonnegativeTimeOrthant]

/-- Associated-variable inclusion is measurable. -/
theorem measurable_definition73AssociatedTimeCoe
    (d : ℕ) (M : RawIncidence) :
    Measurable (definition73AssociatedTimeCoe d M) := by
  exact measurable_fst.prodMk
    ((measurable_definition73AtomTimeCoe M).comp measurable_snd)

/-- The associated-variable retraction is measurable. -/
theorem measurable_definition73AssociatedTimeToNNReal
    (d : ℕ) (M : RawIncidence) :
    Measurable (definition73AssociatedTimeToNNReal d M) := by
  exact measurable_fst.prodMk
    ((measurable_definition73AtomTimeToNNReal M).comp measurable_snd)

/-- The lifted nonnegative time orthant is Borel measurable. -/
theorem measurableSet_definition73LiftedNonnegativeTimeOrthant
    (d : ℕ) (M : RawIncidence) :
    MeasurableSet (definition73LiftedNonnegativeTimeOrthant d M) :=
  MeasurableSet.univ.prod
    (measurableSet_definition73NonnegativeTimeOrthant M)

/-- Associated-variable retraction after inclusion is exactly the identity.
-/
@[simp]
theorem definition73AssociatedTimeToNNReal_coe
    (d : ℕ) (M : RawIncidence)
    (input : Definition73AssociatedVariables d M) :
    definition73AssociatedTimeToNNReal d M
        (definition73AssociatedTimeCoe d M input) = input := by
  unfold definition73AssociatedTimeToNNReal definition73AssociatedTimeCoe
  exact Prod.ext (by rfl) (definition73AtomTimeToNNReal_coe M input.2)

/-- Associated-variable inclusion after retraction is exactly the identity
on the lifted orthant. -/
theorem definition73AssociatedTimeCoe_toNNReal_of_mem
    (d : ℕ) (M : RawIncidence)
    (input : Definition73RealAssociatedVariables d M)
    (hinput : input ∈ definition73LiftedNonnegativeTimeOrthant d M) :
    definition73AssociatedTimeCoe d M
        (definition73AssociatedTimeToNNReal d M input) = input := by
  unfold definition73AssociatedTimeToNNReal definition73AssociatedTimeCoe
  exact Prod.ext (by rfl) (definition73AtomTimeCoe_toNNReal_of_mem M input.2
    (mem_definition73LiftedNonnegativeTimeOrthant_iff.mp hinput))

/-- The complete implementation phase-time carrier is measurably equivalent
to the lifted nonnegative orthant of the literal paper carrier. -/
def definition73AssociatedVariablesOrthantMeasurableEquiv
    (d : ℕ) (M : RawIncidence) :
    Definition73AssociatedVariables d M ≃ᵐ
      {input : Definition73RealAssociatedVariables d M //
        input ∈ definition73LiftedNonnegativeTimeOrthant d M} where
  toEquiv :=
    { toFun := fun input ↦ ⟨definition73AssociatedTimeCoe d M input,
          mem_definition73LiftedNonnegativeTimeOrthant_iff.mpr
            (mem_definition73NonnegativeTimeOrthant_iff.mpr
              (fun atom ↦ (input.2 atom).property))⟩
      invFun := fun input ↦
        definition73AssociatedTimeToNNReal d M input.1
      left_inv := definition73AssociatedTimeToNNReal_coe d M
      right_inv := fun input ↦ Subtype.ext
        (definition73AssociatedTimeCoe_toNNReal_of_mem d M input.1 input.2) }
  measurable_toFun :=
    (measurable_definition73AssociatedTimeCoe d M).subtype_mk
  measurable_invFun :=
    (measurable_definition73AssociatedTimeToNNReal d M).comp
      measurable_subtype_coe

/-- Freeze the lifted forward equivalence: forgetting its subtype proof is
literally the phase-preserving coordinatewise time inclusion. -/
@[simp]
theorem definition73AssociatedVariablesOrthantMeasurableEquiv_apply_val
    (d : ℕ) (M : RawIncidence)
    (input : Definition73AssociatedVariables d M) :
    (definition73AssociatedVariablesOrthantMeasurableEquiv d M input).1 =
      definition73AssociatedTimeCoe d M input :=
  rfl

/-- Freeze the lifted inverse equivalence as the phase-preserving
coordinatewise `Real.toNNReal` retraction. -/
@[simp]
theorem definition73AssociatedVariablesOrthantMeasurableEquiv_symm_apply
    (d : ℕ) (M : RawIncidence)
    (input : {input : Definition73RealAssociatedVariables d M //
      input ∈ definition73LiftedNonnegativeTimeOrthant d M}) :
    (definition73AssociatedVariablesOrthantMeasurableEquiv d M).symm input =
      definition73AssociatedTimeToNNReal d M input.1 :=
  rfl

/-- The literal full-real-time `dz_{E_*} dt_M` measure appearing in (7.6).
-/
def definition73RealAssociatedLebesgueVolume (d : ℕ) (M : RawIncidence) :
    Measure (Definition73RealAssociatedVariables d M) :=
  (volume : Measure (Definition73StarPhaseConfiguration d M)).prod
    (definition73RealAtomTimeLebesgueVolume M)

/-- The literal full-real-time phase-time volume is explicitly the product
of the same star-edge phase block and one real Lebesgue factor per atom. -/
theorem definition73RealAssociatedLebesgueVolume_eq_prod_pi
    (d : ℕ) (M : RawIncidence) :
    definition73RealAssociatedLebesgueVolume d M =
      (Measure.pi (fun _ : Definition73StarEdge M ↦
          (volume : Measure (Boltzmann.PhasePoint d)))).prod
        (Measure.pi (fun _ : M.Atom ↦ (volume : Measure ℝ))) := by
  unfold definition73RealAssociatedLebesgueVolume
  rw [definition73StarPhaseConfiguration_volume_eq_pi,
    definition73RealAtomTimeLebesgueVolume_eq_pi]

/-- The literal full-real-time phase-time volume is sigma-finite. -/
instance definition73RealAssociatedLebesgueVolume_sigmaFinite
    (d : ℕ) (M : RawIncidence) :
    SigmaFinite (definition73RealAssociatedLebesgueVolume d M) := by
  unfold definition73RealAssociatedLebesgueVolume
  infer_instance

/-- Exact phase-times-time pushforward identity.  It lifts the atom-time
normalization theorem without changing or reindexing the star-edge phase
carrier. -/
theorem definition73AssociatedLebesgueVolume_map_timeCoe
    (d : ℕ) (M : RawIncidence) :
    Measure.map (definition73AssociatedTimeCoe d M)
        (definition73AssociatedLebesgueVolume d M) =
      (definition73RealAssociatedLebesgueVolume d M).restrict
        (definition73LiftedNonnegativeTimeOrthant d M) := by
  unfold definition73AssociatedTimeCoe definition73AssociatedLebesgueVolume
    definition73RealAssociatedLebesgueVolume
    definition73LiftedNonnegativeTimeOrthant
  change Measure.map (Prod.map id (definition73AtomTimeCoe M))
      ((volume : Measure (Definition73StarPhaseConfiguration d M)).prod
        (definition73AtomTimeLebesgueVolume M)) = _
  rw [← Measure.map_prod_map _ _ measurable_id
    (measurable_definition73AtomTimeCoe M)]
  rw [Measure.map_id, definition73AtomTimeLebesgueVolume_map_coe]
  calc
    (volume : Measure (Definition73StarPhaseConfiguration d M)).prod
        ((definition73RealAtomTimeLebesgueVolume M).restrict
          (definition73NonnegativeTimeOrthant M)) =
      ((volume : Measure
          (Definition73StarPhaseConfiguration d M)).restrict Set.univ).prod
        ((definition73RealAtomTimeLebesgueVolume M).restrict
          (definition73NonnegativeTimeOrthant M)) := by
            rw [Measure.restrict_univ]
    _ = ((volume : Measure
          (Definition73StarPhaseConfiguration d M)).prod
          (definition73RealAtomTimeLebesgueVolume M)).restrict
        (Set.univ ×ˢ definition73NonnegativeTimeOrthant M) :=
      Measure.prod_restrict Set.univ (definition73NonnegativeTimeOrthant M)

/-- Measurable zero extension of an implementation input to the literal
full-real-time carrier.  On the orthant it evaluates the input after the
explicit retraction; off the orthant it is zero. -/
def definition73RealTimeZeroExtension
    {d : ℕ} {M : RawIncidence} {α : Type*} [Zero α]
    (f : Definition73AssociatedVariables d M → α) :
    Definition73RealAssociatedVariables d M → α :=
  (definition73LiftedNonnegativeTimeOrthant d M).indicator
    (fun input ↦ f (definition73AssociatedTimeToNNReal d M input))

/-- A measurable implementation input has a measurable real-time zero
extension. -/
theorem measurable_definition73RealTimeZeroExtension
    {d : ℕ} {M : RawIncidence} {α : Type*}
    [MeasurableSpace α] [Zero α]
    {f : Definition73AssociatedVariables d M → α}
    (hf : Measurable f) :
    Measurable (definition73RealTimeZeroExtension f) := by
  exact (hf.comp (measurable_definition73AssociatedTimeToNNReal d M)).indicator
    (measurableSet_definition73LiftedNonnegativeTimeOrthant d M)

/-- The real-time zero extension evaluates exactly to the original input
after coordinatewise inclusion; this is a pointwise representation identity.
-/
@[simp]
theorem definition73RealTimeZeroExtension_timeCoe
    {d : ℕ} {M : RawIncidence} {α : Type*} [Zero α]
    (f : Definition73AssociatedVariables d M → α)
    (input : Definition73AssociatedVariables d M) :
    definition73RealTimeZeroExtension f
        (definition73AssociatedTimeCoe d M input) = f input := by
  have hmem : definition73AssociatedTimeCoe d M input ∈
      definition73LiftedNonnegativeTimeOrthant d M :=
    mem_definition73LiftedNonnegativeTimeOrthant_iff.mpr
      (mem_definition73NonnegativeTimeOrthant_iff.mpr
        (fun atom ↦ (input.2 atom).property))
  rw [definition73RealTimeZeroExtension, Set.indicator_of_mem hmem]
  congr 1
  exact definition73AssociatedTimeToNNReal_coe d M input

/-- Exact real-integral transport from the full paper carrier to the
implementation carrier.  No integrability premise is needed because both
sides use the same totalized Bochner integral convention. -/
theorem definition73_integral_realTimeZeroExtension_eq
    {d : ℕ} {M : RawIncidence}
    (f : Definition73AssociatedVariables d M → ℝ)
    (hf : Measurable f) :
    (∫ input, definition73RealTimeZeroExtension f input
        ∂(definition73RealAssociatedLebesgueVolume d M)) =
      ∫ input, f input
        ∂(definition73AssociatedLebesgueVolume d M) := by
  rw [definition73RealTimeZeroExtension,
    integral_indicator
      (measurableSet_definition73LiftedNonnegativeTimeOrthant d M)]
  rw [← definition73AssociatedLebesgueVolume_map_timeCoe]
  rw [integral_map
    (f := fun input ↦ f (definition73AssociatedTimeToNNReal d M input))
    (measurable_definition73AssociatedTimeCoe d M).aemeasurable
    ((hf.comp
      (measurable_definition73AssociatedTimeToNNReal d M)).aestronglyMeasurable)]
  simp only [definition73AssociatedTimeToNNReal_coe]

/-- Exact lower-integral transport for nonnegative extended inputs. -/
theorem definition73_lintegral_realTimeZeroExtension_eq
    {d : ℕ} {M : RawIncidence}
    (f : Definition73AssociatedVariables d M → ℝ≥0∞)
    (hf : Measurable f) :
    (∫⁻ input, definition73RealTimeZeroExtension f input
        ∂(definition73RealAssociatedLebesgueVolume d M)) =
      ∫⁻ input, f input
        ∂(definition73AssociatedLebesgueVolume d M) := by
  rw [definition73RealTimeZeroExtension,
    lintegral_indicator
      (measurableSet_definition73LiftedNonnegativeTimeOrthant d M)]
  rw [← definition73AssociatedLebesgueVolume_map_timeCoe]
  rw [lintegral_map
    (f := fun input ↦ f (definition73AssociatedTimeToNNReal d M input))
    (g := definition73AssociatedTimeCoe d M)
    (hf.comp (measurable_definition73AssociatedTimeToNNReal d M))
    (measurable_definition73AssociatedTimeCoe d M)]
  simp only [definition73AssociatedTimeToNNReal_coe]

/-- Exact integrability transport for the measurable real-time zero
extension. -/
theorem definition73_integrable_realTimeZeroExtension_iff
    {d : ℕ} {M : RawIncidence}
    (f : Definition73AssociatedVariables d M → ℝ)
    (hf : Measurable f) :
    Integrable (definition73RealTimeZeroExtension f)
        (definition73RealAssociatedLebesgueVolume d M) ↔
      Integrable f (definition73AssociatedLebesgueVolume d M) := by
  rw [definition73RealTimeZeroExtension,
    integrable_indicator_iff
      (measurableSet_definition73LiftedNonnegativeTimeOrthant d M)]
  change Integrable
      (fun input ↦ f (definition73AssociatedTimeToNNReal d M input))
      ((definition73RealAssociatedLebesgueVolume d M).restrict
        (definition73LiftedNonnegativeTimeOrthant d M)) ↔ _
  rw [← definition73AssociatedLebesgueVolume_map_timeCoe]
  rw [integrable_map_measure
    (g := fun input ↦ f (definition73AssociatedTimeToNNReal d M input))
    ((hf.comp
      (measurable_definition73AssociatedTimeToNNReal d M)).aestronglyMeasurable)
    (measurable_definition73AssociatedTimeCoe d M).aemeasurable]
  have hcomp :
      (fun input ↦ f (definition73AssociatedTimeToNNReal d M input)) ∘
          definition73AssociatedTimeCoe d M = f := by
    funext input
    rw [Function.comp_apply, definition73AssociatedTimeToNNReal_coe]
  rw [hcomp]

/-- Taking the extended nonnegative absolute value commutes pointwise with
real-time zero extension. -/
theorem definition73RealTimeZeroExtension_ennrealOfReal_abs
    {d : ℕ} {M : RawIncidence}
    (f : Definition73AssociatedVariables d M → ℝ) :
    definition73RealTimeZeroExtension
        (fun input ↦ ENNReal.ofReal |f input|) =
      fun input ↦ ENNReal.ofReal
        (abs (definition73RealTimeZeroExtension f input)) := by
  funext input
  by_cases hinput : input ∈
      definition73LiftedNonnegativeTimeOrthant d M
  · simp [definition73RealTimeZeroExtension, hinput]
  · simp [definition73RealTimeZeroExtension, hinput]

namespace Definition73LebesgueTimeInputBridge

/-- A certified measurable, strictly supported Definition 7.3 input has a
measurable zero extension to the literal full-real-time carrier. -/
theorem realTimeZeroExtension_measurable
    {d : ℕ} {data : MoleculeData} {tau : PositiveLayerWidth}
    {f : Definition73AssociatedVariables d data.incidence → ℝ}
    (bridge : Definition73LebesgueTimeInputBridge data tau f) :
    Measurable (definition73RealTimeZeroExtension f) :=
  measurable_definition73RealTimeZeroExtension bridge.measurable

/-- Exact integrability equivalence for a certified Definition 7.3 input on
the paper and implementation carriers. -/
theorem realTimeZeroExtension_integrable_iff
    {d : ℕ} {data : MoleculeData} {tau : PositiveLayerWidth}
    {f : Definition73AssociatedVariables d data.incidence → ℝ}
    (bridge : Definition73LebesgueTimeInputBridge data tau f) :
    Integrable (definition73RealTimeZeroExtension f)
        (definition73RealAssociatedLebesgueVolume d data.incidence) ↔
      Integrable f
        (definition73AssociatedLebesgueVolume d data.incidence) :=
  definition73_integrable_realTimeZeroExtension_iff f bridge.measurable

/-- The integral of a certified Definition 7.3 input, zero-extended to the
literal full-real-time paper carrier, equals its implementation integral
exactly. -/
theorem realTimeZeroExtension_integral_eq
    {d : ℕ} {data : MoleculeData} {tau : PositiveLayerWidth}
    {f : Definition73AssociatedVariables d data.incidence → ℝ}
    (bridge : Definition73LebesgueTimeInputBridge data tau f) :
    (∫ input, definition73RealTimeZeroExtension f input
        ∂(definition73RealAssociatedLebesgueVolume d data.incidence)) =
      ∫ input, f input
        ∂(definition73AssociatedLebesgueVolume d data.incidence) :=
  definition73_integral_realTimeZeroExtension_eq f bridge.measurable

/-- The exact absolute-mass lower-integral identity for a certified
Definition 7.3 input on the full-real-time paper carrier. -/
theorem realTimeZeroExtension_lintegral_abs_eq
    {d : ℕ} {data : MoleculeData} {tau : PositiveLayerWidth}
    {f : Definition73AssociatedVariables d data.incidence → ℝ}
    (bridge : Definition73LebesgueTimeInputBridge data tau f) :
    (∫⁻ input,
        ENNReal.ofReal |definition73RealTimeZeroExtension f input|
        ∂(definition73RealAssociatedLebesgueVolume d data.incidence)) =
      ∫⁻ input, ENNReal.ofReal |f input|
        ∂(definition73AssociatedLebesgueVolume d data.incidence) := by
  rw [← definition73RealTimeZeroExtension_ennrealOfReal_abs f]
  exact definition73_lintegral_realTimeZeroExtension_eq
    (fun input ↦ ENNReal.ofReal |f input|)
    bridge.measurable.abs.ennreal_ofReal

end Definition73LebesgueTimeInputBridge

end

end Boltzmann.Molecule
