module

public import Boltzmann.Molecule.Definition73AtomLinearization
public import Boltzmann.Molecule.Definition73LebesgueTimeCarrier

/-!
# Proposition 7.5: chronological real-time sectors

This production module separates three objects that the proof surrounding
equations (7.12)--(7.15) uses simultaneously:

* a total atom schedule extending the strict descendant relation;
* the ordering-only chronological sector on the literal real carrier; and
* its intersection with the strict layered domain (7.5).

The displayed definition (7.12) suppresses the layer-window clauses already
carried by `D`, while the surrounding prose separately requires every event
to occur after `t_min`.  The definitions below retain both dependencies
explicitly.  No total order is installed on the nominal atom carrier.

This file does not assert that the chosen Szpilrajn extension is canonical or
layer-monotone, does not partition (7.5) over all schedules, and does not
construct the state-dependent product of the `Delta_n` kernels.  In
particular it proves neither equation (7.15) nor Proposition 7.5.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Classical MeasureTheory

noncomputable section

namespace RawIncidence.Definition73AtomLinearization

variable {M : RawIncidence}

/-- The strict total relation represented by a particular finite schedule.
It is intentionally local data, not a global order on nominal atoms. -/
def Before (schedule : M.Definition73AtomLinearization)
    (first second : M.Atom) : Prop :=
  schedule.indexOf first < schedule.indexOf second

theorem before_iff_indexOf_lt
    (schedule : M.Definition73AtomLinearization)
    (first second : M.Atom) :
    schedule.Before first second ↔
      schedule.indexOf first < schedule.indexOf second :=
  Iff.rfl

theorem before_irrefl (schedule : M.Definition73AtomLinearization)
    (atom : M.Atom) : ¬schedule.Before atom atom :=
  lt_irrefl _

theorem before_trans (schedule : M.Definition73AtomLinearization)
    {first second third : M.Atom}
    (hfirst : schedule.Before first second)
    (hsecond : schedule.Before second third) :
    schedule.Before first third :=
  hfirst.trans hsecond

theorem before_asymm (schedule : M.Definition73AtomLinearization)
    {first second : M.Atom} (hbefore : schedule.Before first second) :
    ¬schedule.Before second first := by
  intro hreverse
  exact (lt_asymm hbefore hreverse)

theorem before_or_before_of_ne
    (schedule : M.Definition73AtomLinearization)
    {first second : M.Atom} (hne : first ≠ second) :
    schedule.Before first second ∨ schedule.Before second first := by
  have hindex : schedule.indexOf first ≠ schedule.indexOf second := by
    intro heq
    exact hne (schedule.indexOf_injective heq)
  exact lt_or_gt_of_ne hindex

/-- Every strict descendant precedes its ancestor in every retained
linearization, with the paper's child-to-parent orientation. -/
theorem before_of_precedes
    (schedule : M.Definition73AtomLinearization)
    {child parent : M.Atom} (hprecedes : M.Precedes child parent) :
    schedule.Before child parent :=
  schedule.indexOf_lt_of_precedes hprecedes

end RawIncidence.Definition73AtomLinearization

/-! ## Explicit schedule coordinates on the literal real carrier -/

variable {M : RawIncidence}

/-- Reindex real atom times by a retained schedule.  This is an explicit
measurable equivalence, rather than an identification of the two Pi types. -/
def definition75ScheduleRealTimesMeasurableEquiv
    (schedule : M.Definition73AtomLinearization) :
    Definition73RealAtomTimes M ≃ᵐ (Fin M.atomCount → ℝ) :=
  (MeasurableEquiv.piCongrLeft (fun _ : M.Atom ↦ ℝ)
    schedule.atomAt).symm

@[simp]
theorem definition75ScheduleRealTimesMeasurableEquiv_apply
    (schedule : M.Definition73AtomLinearization)
    (times : Definition73RealAtomTimes M) (index : Fin M.atomCount) :
    definition75ScheduleRealTimesMeasurableEquiv schedule times index =
      times (schedule.atomAt index) :=
  rfl

@[simp]
theorem definition75ScheduleRealTimesMeasurableEquiv_symm_apply
    (schedule : M.Definition73AtomLinearization)
    (times : Fin M.atomCount → ℝ) (atom : M.Atom) :
    (definition75ScheduleRealTimesMeasurableEquiv schedule).symm times atom =
      times (schedule.indexOf atom) := by
  simp [definition75ScheduleRealTimesMeasurableEquiv,
    RawIncidence.Definition73AtomLinearization.indexOf,
    MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply]

/-- A finite permutation of real time coordinates preserves the literal
Lebesgue product measure. -/
theorem measurePreserving_definition75ScheduleRealTimesMeasurableEquiv
    (schedule : M.Definition73AtomLinearization) :
    MeasurePreserving
      (definition75ScheduleRealTimesMeasurableEquiv schedule)
      (definition73RealAtomTimeLebesgueVolume M) volume := by
  unfold definition75ScheduleRealTimesMeasurableEquiv
    definition73RealAtomTimeLebesgueVolume
  exact (volume_measurePreserving_piCongrLeft
    (fun _ : M.Atom ↦ ℝ) schedule.atomAt).symm

/-! ## The strict real version of the associated domain (7.5) -/

/-- Equation (7.5) on the paper's literal real atom-time carrier. -/
def definition73RealAssociatedTimeDomain
    (layers : LayerData M) (tau : PositiveLayerWidth) :
    Set (Definition73RealAtomTimes M) :=
  {times |
    (∀ atom,
      (((layers.atomLayer atom).1 : ℝ) - 1) * (tau.1 : ℝ) <
          times atom ∧
        times atom < ((layers.atomLayer atom).1 : ℝ) * (tau.1 : ℝ)) ∧
      ∀ parent child, M.Parent parent child → times child < times parent}

theorem mem_definition73RealAssociatedTimeDomain_iff
    {layers : LayerData M} {tau : PositiveLayerWidth}
    {times : Definition73RealAtomTimes M} :
    times ∈ definition73RealAssociatedTimeDomain layers tau ↔
      (∀ atom,
        (((layers.atomLayer atom).1 : ℝ) - 1) * (tau.1 : ℝ) <
            times atom ∧
          times atom < ((layers.atomLayer atom).1 : ℝ) * (tau.1 : ℝ)) ∧
        ∀ parent child, M.Parent parent child →
          times child < times parent :=
  Iff.rfl

/-- The implementation and literal-real versions of (7.5) agree exactly
under coordinatewise inclusion. -/
theorem definition73AtomTimeCoe_mem_realAssociatedTimeDomain_iff
    (layers : LayerData M) (tau : PositiveLayerWidth)
    (times : Definition73AtomTimes M) :
    definition73AtomTimeCoe M times ∈
        definition73RealAssociatedTimeDomain layers tau ↔
      times ∈ definition73AssociatedTimeDomain layers tau := by
  simp only [definition73RealAssociatedTimeDomain,
    definition73AssociatedTimeDomain, definition73AtomTimeCoe,
    Set.mem_ofPred_eq, NNReal.coe_lt_coe]

/-- Set-level form of the exact implementation-to-paper carrier bridge. -/
theorem definition73AtomTimeCoe_preimage_realAssociatedTimeDomain
    (layers : LayerData M) (tau : PositiveLayerWidth) :
    definition73AtomTimeCoe M ⁻¹'
        definition73RealAssociatedTimeDomain layers tau =
      definition73AssociatedTimeDomain layers tau := by
  ext times
  exact definition73AtomTimeCoe_mem_realAssociatedTimeDomain_iff
    layers tau times

/-- The literal strict real domain is open. -/
theorem isOpen_definition73RealAssociatedTimeDomain
    (layers : LayerData M) (tau : PositiveLayerWidth) :
    IsOpen (definition73RealAssociatedTimeDomain layers tau) := by
  unfold definition73RealAssociatedTimeDomain
  simp only [Set.ofPred_and, Set.ofPred_forall]
  refine (isOpen_iInter_of_finite fun atom ↦ ?_).inter ?_
  · exact (isOpen_lt continuous_const (continuous_apply atom)).inter
      (isOpen_lt (continuous_apply atom) continuous_const)
  · refine isOpen_iInter_of_finite fun parent ↦
      isOpen_iInter_of_finite fun child ↦
      isOpen_iInter_of_finite fun _ ↦ ?_
    exact isOpen_lt (continuous_apply child) (continuous_apply parent)

theorem measurableSet_definition73RealAssociatedTimeDomain
    (layers : LayerData M) (tau : PositiveLayerWidth) :
    MeasurableSet (definition73RealAssociatedTimeDomain layers tau) :=
  (isOpen_definition73RealAssociatedTimeDomain layers tau).measurableSet

/-- Immediate-parent inequalities propagate along the exact transitive
descendant relation on the real carrier. -/
theorem definition73RealAssociatedTimeDomain_time_lt_of_precedes
    {layers : LayerData M} {tau : PositiveLayerWidth}
    {times : Definition73RealAtomTimes M}
    (htimes : times ∈ definition73RealAssociatedTimeDomain layers tau)
    {lower upper : M.Atom} (hprecedes : M.Precedes lower upper) :
    times lower < times upper := by
  induction hprecedes using Relation.TransGen.trans_induction_on with
  | single hparent => exact htimes.2 _ _ hparent
  | trans _ _ ihFirst ihSecond => exact ihSecond.trans ihFirst

/-- Positive physical layer indices force every real tuple in (7.5) into
the nonnegative orthant. -/
theorem definition73RealAssociatedTimeDomain_subset_nonnegativeOrthant
    (layers : LayerData M) (tau : PositiveLayerWidth)
    (lowestLayerPositive : 1 ≤ layers.bounds.ellLo) :
    definition73RealAssociatedTimeDomain layers tau ⊆
      definition73NonnegativeTimeOrthant M := by
  intro times htimes
  rw [mem_definition73NonnegativeTimeOrthant_iff]
  intro atom
  have hLayerNat : 1 ≤ (layers.atomLayer atom).1 :=
    lowestLayerPositive.trans (AtomLayer.lower_le (layers.atomLayer atom))
  have hLayerReal : (1 : ℝ) ≤ ((layers.atomLayer atom).1 : ℝ) := by
    exact_mod_cast hLayerNat
  have hLowerNonnegative :
      0 ≤ (((layers.atomLayer atom).1 : ℝ) - 1) * (tau.1 : ℝ) :=
    mul_nonneg (sub_nonneg.mpr hLayerReal) (NNReal.coe_nonneg tau.1)
  exact hLowerNonnegative.trans (le_of_lt (htimes.1 atom).1)

/-! ## The chronological sector and its layered intersection -/

/-- The ordering-only chronological sector associated with one total atom
schedule.  The first clause records the prose requirement that every event
occurs after `t_min`; retaining it separately avoids singleton vacuity. -/
def definition75ChronologicalTimeSector
    (schedule : M.Definition73AtomLinearization) (tMin : ℝ) :
    Set (Definition73RealAtomTimes M) :=
  {times |
    (∀ atom, tMin < times atom) ∧
      ∀ first second : Fin M.atomCount, first < second →
        times (schedule.atomAt first) < times (schedule.atomAt second)}

theorem mem_definition75ChronologicalTimeSector_iff
    {schedule : M.Definition73AtomLinearization} {tMin : ℝ}
    {times : Definition73RealAtomTimes M} :
    times ∈ definition75ChronologicalTimeSector schedule tMin ↔
      (∀ atom, tMin < times atom) ∧
        ∀ first second : Fin M.atomCount, first < second →
          times (schedule.atomAt first) < times (schedule.atomAt second) :=
  Iff.rfl

/-- The pairwise sector clause is exactly strict monotonicity in schedule
coordinates. -/
theorem definition75ChronologicalTimeSector_strictMono
    {schedule : M.Definition73AtomLinearization} {tMin : ℝ}
    {times : Definition73RealAtomTimes M}
    (htimes : times ∈ definition75ChronologicalTimeSector schedule tMin) :
    StrictMono (definition75ScheduleRealTimesMeasurableEquiv schedule times) := by
  intro first second hindex
  exact htimes.2 first second hindex

/-- Exact schedule-coordinate membership law. -/
theorem mem_definition75ChronologicalTimeSector_iff_scheduleCoordinates
    {schedule : M.Definition73AtomLinearization} {tMin : ℝ}
    {times : Definition73RealAtomTimes M} :
    times ∈ definition75ChronologicalTimeSector schedule tMin ↔
      (∀ index, tMin <
        definition75ScheduleRealTimesMeasurableEquiv schedule times index) ∧
      StrictMono
        (definition75ScheduleRealTimesMeasurableEquiv schedule times) := by
  constructor
  · intro htimes
    refine ⟨fun index ↦ htimes.1 (schedule.atomAt index), ?_⟩
    exact definition75ChronologicalTimeSector_strictMono htimes
  · rintro ⟨hMin, hStrict⟩
    refine ⟨?_, ?_⟩
    · intro atom
      simpa using hMin (schedule.indexOf atom)
    · intro first second hindex
      exact hStrict hindex

/-- A chronological sector is open in the literal finite real product. -/
theorem isOpen_definition75ChronologicalTimeSector
    (schedule : M.Definition73AtomLinearization) (tMin : ℝ) :
    IsOpen (definition75ChronologicalTimeSector schedule tMin) := by
  unfold definition75ChronologicalTimeSector
  simp only [Set.ofPred_and, Set.ofPred_forall]
  refine (isOpen_iInter_of_finite fun atom ↦
    isOpen_lt continuous_const (continuous_apply atom)).inter ?_
  refine isOpen_iInter_of_finite fun first ↦
    isOpen_iInter_of_finite fun second ↦
    isOpen_iInter_of_finite fun _ ↦ ?_
  exact isOpen_lt (continuous_apply (schedule.atomAt first))
    (continuous_apply (schedule.atomAt second))

theorem measurableSet_definition75ChronologicalTimeSector
    (schedule : M.Definition73AtomLinearization) (tMin : ℝ) :
    MeasurableSet (definition75ChronologicalTimeSector schedule tMin) :=
  (isOpen_definition75ChronologicalTimeSector schedule tMin).measurableSet

/-- Every descendant event occurs before its ancestor throughout the sector,
because the retained schedule extends `Precedes`. -/
theorem definition75ChronologicalTimeSector_time_lt_of_precedes
    {schedule : M.Definition73AtomLinearization} {tMin : ℝ}
    {times : Definition73RealAtomTimes M}
    (htimes : times ∈ definition75ChronologicalTimeSector schedule tMin)
    {child parent : M.Atom} (hprecedes : M.Precedes child parent) :
    times child < times parent := by
  have hordered := htimes.2 (schedule.indexOf child)
    (schedule.indexOf parent) (schedule.indexOf_lt_of_precedes hprecedes)
  simpa using hordered

theorem definition75ChronologicalTimeSector_time_lt_of_parent
    {schedule : M.Definition73AtomLinearization} {tMin : ℝ}
    {times : Definition73RealAtomTimes M}
    (htimes : times ∈ definition75ChronologicalTimeSector schedule tMin)
    {parent child : M.Atom} (hparent : M.Parent parent child) :
    times child < times parent :=
  definition75ChronologicalTimeSector_time_lt_of_precedes htimes
    (M.precedes_of_parent hparent)

/-- The proof-usable chronological domain is the ordering sector restricted
to the strict layered domain (7.5). -/
def definition75LayeredChronologicalTimeDomain
    (layers : LayerData M) (tau : PositiveLayerWidth)
    (schedule : M.Definition73AtomLinearization) (tMin : ℝ) :
    Set (Definition73RealAtomTimes M) :=
  definition73RealAssociatedTimeDomain layers tau ∩
    definition75ChronologicalTimeSector schedule tMin

theorem mem_definition75LayeredChronologicalTimeDomain_iff
    {layers : LayerData M} {tau : PositiveLayerWidth}
    {schedule : M.Definition73AtomLinearization} {tMin : ℝ}
    {times : Definition73RealAtomTimes M} :
    times ∈ definition75LayeredChronologicalTimeDomain
        layers tau schedule tMin ↔
      times ∈ definition73RealAssociatedTimeDomain layers tau ∧
        times ∈ definition75ChronologicalTimeSector schedule tMin :=
  Iff.rfl

theorem definition75LayeredChronologicalTimeDomain_subset_realAssociated
    (layers : LayerData M) (tau : PositiveLayerWidth)
    (schedule : M.Definition73AtomLinearization) (tMin : ℝ) :
    definition75LayeredChronologicalTimeDomain layers tau schedule tMin ⊆
      definition73RealAssociatedTimeDomain layers tau :=
  Set.inter_subset_left

theorem isOpen_definition75LayeredChronologicalTimeDomain
    (layers : LayerData M) (tau : PositiveLayerWidth)
    (schedule : M.Definition73AtomLinearization) (tMin : ℝ) :
    IsOpen
      (definition75LayeredChronologicalTimeDomain layers tau schedule tMin) :=
  (isOpen_definition73RealAssociatedTimeDomain layers tau).inter
    (isOpen_definition75ChronologicalTimeSector schedule tMin)

theorem measurableSet_definition75LayeredChronologicalTimeDomain
    (layers : LayerData M) (tau : PositiveLayerWidth)
    (schedule : M.Definition73AtomLinearization) (tMin : ℝ) :
    MeasurableSet
      (definition75LayeredChronologicalTimeDomain layers tau schedule tMin) :=
  (isOpen_definition75LayeredChronologicalTimeDomain
    layers tau schedule tMin).measurableSet

/-- Inside a chronological sector, the parent-order part of (7.5) is
redundant.  Only the strict layer windows have to be added. -/
theorem mem_definition75LayeredChronologicalTimeDomain_iff_layerBounds
    {layers : LayerData M} {tau : PositiveLayerWidth}
    {schedule : M.Definition73AtomLinearization} {tMin : ℝ}
    {times : Definition73RealAtomTimes M} :
    times ∈ definition75LayeredChronologicalTimeDomain
        layers tau schedule tMin ↔
      (∀ atom,
        (((layers.atomLayer atom).1 : ℝ) - 1) * (tau.1 : ℝ) <
            times atom ∧
          times atom < ((layers.atomLayer atom).1 : ℝ) * (tau.1 : ℝ)) ∧
        times ∈ definition75ChronologicalTimeSector schedule tMin := by
  constructor
  · intro htimes
    exact ⟨htimes.1.1, htimes.2⟩
  · rintro ⟨hLayerBounds, hSector⟩
    refine ⟨⟨hLayerBounds, ?_⟩, hSector⟩
    intro parent child hparent
    exact definition75ChronologicalTimeSector_time_lt_of_parent
      hSector hparent

/-! ## Compatibility between a nonempty sector and numerical layers -/

/-- A schedule is layer-compatible when its numerical atom layers are
nondecreasing.  This is not part of `Definition73AtomLinearization`: an
arbitrary total extension may reverse incomparable atoms from distinct
layers. -/
def RawIncidence.Definition73AtomLinearization.LayerCompatible
    (schedule : M.Definition73AtomLinearization) (layers : LayerData M) :
    Prop :=
  Monotone fun index ↦ (layers.atomLayer (schedule.atomAt index)).1

/-- A chronological layered sector can be inhabited only when the retained
schedule is layer-compatible.  Thus incompatible auxiliary orders contribute
the empty sector rather than an invalid induction branch. -/
theorem definition75LayerCompatible_of_nonempty_layeredChronologicalTimeDomain
    (layers : LayerData M) (tau : PositiveLayerWidth)
    (schedule : M.Definition73AtomLinearization) (tMin : ℝ)
    (hnonempty :
      (definition75LayeredChronologicalTimeDomain
        layers tau schedule tMin).Nonempty) :
    schedule.LayerCompatible layers := by
  rcases hnonempty with ⟨times, htimes⟩
  intro first second hindex
  by_cases heq : first = second
  · subst second
    exact le_rfl
  have hindexStrict : first < second := lt_of_le_of_ne hindex heq
  by_contra hLayer
  have hLayerReverse :
      (layers.atomLayer (schedule.atomAt second)).1 <
        (layers.atomLayer (schedule.atomAt first)).1 :=
    Nat.lt_of_not_ge hLayer
  have hLayerSucc :
      (layers.atomLayer (schedule.atomAt second)).1 + 1 ≤
        (layers.atomLayer (schedule.atomAt first)).1 :=
    Nat.succ_le_iff.mpr hLayerReverse
  have hLayerCast :
      (((layers.atomLayer (schedule.atomAt second)).1 : ℝ) + 1) ≤
        ((layers.atomLayer (schedule.atomAt first)).1 : ℝ) := by
    exact_mod_cast hLayerSucc
  have hSeparated :
      ((layers.atomLayer (schedule.atomAt second)).1 : ℝ) ≤
        ((layers.atomLayer (schedule.atomAt first)).1 : ℝ) - 1 := by
    linarith
  have hScaled :
      ((layers.atomLayer (schedule.atomAt second)).1 : ℝ) * (tau.1 : ℝ) ≤
        (((layers.atomLayer (schedule.atomAt first)).1 : ℝ) - 1) *
          (tau.1 : ℝ) :=
    mul_le_mul_of_nonneg_right hSeparated (NNReal.coe_nonneg tau.1)
  have hLower := (htimes.1.1 (schedule.atomAt first)).1
  have hUpper := (htimes.1.1 (schedule.atomAt second)).2
  have hTimeOrder := htimes.2.2 first second hindexStrict
  have hImpossible :
      (((layers.atomLayer (schedule.atomAt first)).1 : ℝ) - 1) *
          (tau.1 : ℝ) <
        ((layers.atomLayer (schedule.atomAt second)).1 : ℝ) *
          (tau.1 : ℝ) :=
    hLower.trans (hTimeOrder.trans hUpper)
  exact (not_lt_of_ge hScaled) hImpossible

theorem definition75LayeredChronologicalTimeDomain_eq_empty_of_not_layerCompatible
    (layers : LayerData M) (tau : PositiveLayerWidth)
    (schedule : M.Definition73AtomLinearization) (tMin : ℝ)
    (hincompatible : ¬schedule.LayerCompatible layers) :
    definition75LayeredChronologicalTimeDomain
        layers tau schedule tMin = ∅ := by
  ext times
  simp only [Set.mem_empty_iff_false, iff_false]
  intro htimes
  exact hincompatible
    (definition75LayerCompatible_of_nonempty_layeredChronologicalTimeDomain
      layers tau schedule tMin ⟨times, htimes⟩)

/-! ## Auxiliary lower time and the exact local window in (7.15) -/

/-- The additional time/layer data quantified in the induction statement of
Proposition 7.5. -/
structure Definition75AuxiliaryTimeParameters
    (layers : LayerData M) (tau : PositiveLayerWidth) where
  ellMin : ℕ
  ellMin_pos : 1 ≤ ellMin
  tMin : ℝ
  tMin_mem_layerWindow :
    tMin ∈ Set.Icc (((ellMin : ℝ) - 1) * (tau.1 : ℝ))
      ((ellMin : ℝ) * (tau.1 : ℝ))
  ellMin_le_atomLayer :
    ∀ atom, ellMin ≤ (layers.atomLayer atom).1

/-- Left endpoint of an atom's layer window. -/
def definition75AtomLayerLowerTime
    (layers : LayerData M) (tau : PositiveLayerWidth) (atom : M.Atom) : ℝ :=
  (((layers.atomLayer atom).1 : ℝ) - 1) * (tau.1 : ℝ)

/-- Right endpoint of an atom's layer window. -/
def definition75AtomLayerUpperTime
    (layers : LayerData M) (tau : PositiveLayerWidth) (atom : M.Atom) : ℝ :=
  ((layers.atomLayer atom).1 : ℝ) * (tau.1 : ℝ)

/-- The literal closed interval printed in equation (7.15): the closed atom
layer window intersected with `[t_min, +infinity)`. -/
def definition75ClosedInductionTimeWindow
    (layers : LayerData M) (tau : PositiveLayerWidth)
    (atom : M.Atom) (tMin : ℝ) : Set ℝ :=
  Set.Icc (definition75AtomLayerLowerTime layers tau atom)
      (definition75AtomLayerUpperTime layers tau atom) ∩
    Set.Ici tMin

/-- The strict counterpart forced pointwise by (7.5) and the chronological
sector.  It is deliberately not definitionally identified with (7.15). -/
def definition75StrictInductionTimeWindow
    (layers : LayerData M) (tau : PositiveLayerWidth)
    (atom : M.Atom) (tMin : ℝ) : Set ℝ :=
  Set.Ioo (definition75AtomLayerLowerTime layers tau atom)
      (definition75AtomLayerUpperTime layers tau atom) ∩
    Set.Ioi tMin

theorem mem_definition75ClosedInductionTimeWindow_iff
    {layers : LayerData M} {tau : PositiveLayerWidth}
    {atom : M.Atom} {tMin time : ℝ} :
    time ∈ definition75ClosedInductionTimeWindow layers tau atom tMin ↔
      (definition75AtomLayerLowerTime layers tau atom ≤ time ∧
        time ≤ definition75AtomLayerUpperTime layers tau atom) ∧
      tMin ≤ time := by
  rfl

theorem mem_definition75StrictInductionTimeWindow_iff
    {layers : LayerData M} {tau : PositiveLayerWidth}
    {atom : M.Atom} {tMin time : ℝ} :
    time ∈ definition75StrictInductionTimeWindow layers tau atom tMin ↔
      (definition75AtomLayerLowerTime layers tau atom < time ∧
        time < definition75AtomLayerUpperTime layers tau atom) ∧
      tMin < time := by
  rfl

theorem isClosed_definition75ClosedInductionTimeWindow
    (layers : LayerData M) (tau : PositiveLayerWidth)
    (atom : M.Atom) (tMin : ℝ) :
    IsClosed (definition75ClosedInductionTimeWindow layers tau atom tMin) :=
  isClosed_Icc.inter isClosed_Ici

theorem measurableSet_definition75ClosedInductionTimeWindow
    (layers : LayerData M) (tau : PositiveLayerWidth)
    (atom : M.Atom) (tMin : ℝ) :
    MeasurableSet
      (definition75ClosedInductionTimeWindow layers tau atom tMin) :=
  (isClosed_definition75ClosedInductionTimeWindow
    layers tau atom tMin).measurableSet

theorem isOpen_definition75StrictInductionTimeWindow
    (layers : LayerData M) (tau : PositiveLayerWidth)
    (atom : M.Atom) (tMin : ℝ) :
    IsOpen (definition75StrictInductionTimeWindow layers tau atom tMin) :=
  isOpen_Ioo.inter isOpen_Ioi

theorem measurableSet_definition75StrictInductionTimeWindow
    (layers : LayerData M) (tau : PositiveLayerWidth)
    (atom : M.Atom) (tMin : ℝ) :
    MeasurableSet
      (definition75StrictInductionTimeWindow layers tau atom tMin) :=
  (isOpen_definition75StrictInductionTimeWindow
    layers tau atom tMin).measurableSet

theorem definition75StrictInductionTimeWindow_subset_closed
    (layers : LayerData M) (tau : PositiveLayerWidth)
    (atom : M.Atom) (tMin : ℝ) :
    definition75StrictInductionTimeWindow layers tau atom tMin ⊆
      definition75ClosedInductionTimeWindow layers tau atom tMin := by
  intro time htime
  rw [mem_definition75StrictInductionTimeWindow_iff] at htime
  rw [mem_definition75ClosedInductionTimeWindow_iff]
  rcases htime with ⟨⟨hLower, hUpper⟩, hMin⟩
  exact ⟨⟨hLower.le, hUpper.le⟩, hMin.le⟩

/-- The strict and printed closed windows differ only on finitely many
endpoints for ambient one-dimensional Lebesgue volume.  This theorem does
not transport through a contact-time Dirac fiber. -/
theorem definition75StrictInductionTimeWindow_ae_eq_closed
    (layers : LayerData M) (tau : PositiveLayerWidth)
    (atom : M.Atom) (tMin : ℝ) :
    definition75StrictInductionTimeWindow layers tau atom tMin =ᵐ[volume]
      definition75ClosedInductionTimeWindow layers tau atom tMin := by
  filter_upwards
    [(Ioo_ae_eq_Icc (μ := (volume : Measure ℝ))
      (a := definition75AtomLayerLowerTime layers tau atom)
      (b := definition75AtomLayerUpperTime layers tau atom)),
     (Ioi_ae_eq_Ici (μ := (volume : Measure ℝ)) (a := tMin))]
      with time hLayer hMin
  exact congrArg₂ And hLayer hMin

/-- Away from the three possible boundary times, membership in the printed
closed window is pointwise equivalent to membership in the strict window.
These explicit hypotheses are what a Dirac-kernel rewrite requires. -/
theorem mem_definition75StrictInductionTimeWindow_iff_closed_of_ne
    {layers : LayerData M} {tau : PositiveLayerWidth}
    {atom : M.Atom} {tMin time : ℝ}
    (hLower : time ≠ definition75AtomLayerLowerTime layers tau atom)
    (hUpper : time ≠ definition75AtomLayerUpperTime layers tau atom)
    (hMin : time ≠ tMin) :
    time ∈ definition75StrictInductionTimeWindow layers tau atom tMin ↔
      time ∈ definition75ClosedInductionTimeWindow layers tau atom tMin := by
  constructor
  · intro htime
    exact definition75StrictInductionTimeWindow_subset_closed
      layers tau atom tMin htime
  · rintro ⟨⟨hLowerLe, hUpperLe⟩, hMinLe⟩
    exact ⟨⟨lt_of_le_of_ne hLowerLe hLower.symm,
      lt_of_le_of_ne hUpperLe hUpper⟩,
      lt_of_le_of_ne hMinLe hMin.symm⟩

end

end Boltzmann.Molecule
