module

public import Boltzmann.HardSphere.Proposition45
public import Boltzmann.Statistical.ContactBoundary
public import Boltzmann.Kinetic.FreeTransport
public import Mathlib.Logic.Equiv.List

/-!
# Alexander's countable exceptional-set construction

The proof of Proposition 4.5(1) in `latex/Alexander.tex`, equations
`miter_app` and `miter_app2`, pulls a null first-event bad set back through
finite words of rational-time one-collision branches.  This module proves
that measure-theoretic argument, including initial-state-dependent choices
of the word.  The word is chronological: its first entry acts first.

The branch maps and the nullity of the first-event bad set are explicit
inputs.  The existing fixed-normal collision map is not a proof that the
configuration-dependent one-collision flow branch preserves volume.  Nor
does fixed-time contact nullity prove the nullity of simultaneous first
events at an existentially quantified real time.  The concrete results at
the end prove contact nullity for supplied measure-preserving configuration
maps and for the already constructed free transport.

These results do not construct or assert
`Proposition45AlexanderRegularityInput`: the first-event geometry, actual
one-collision branch maps, and unique global trajectory construction remain
separate dependencies.  All countability claims use rational times; no
uncountable union over real event times is taken.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open MeasureTheory Set
open scoped NNReal

noncomputable section

set_option autoImplicit false
set_option warningAsError true

variable {X Branch : Type*}

/-- A no-collision branch, or a pair of distinct particle labels in canonical
order.  Thus swapping a pair does not introduce a different branch. -/
abbrev AlexanderCollisionChoice (N : ℕ) :=
  Option {p : Fin N × Fin N // p.1 < p.2}

/-- A finite chronological list of branch choices and rational elapsed
times.  Rational durations may be restricted to positive values by the
trajectory construction without changing this countable ambient carrier. -/
abbrev AlexanderRationalWord (Branch : Type*) := List (Branch × ℚ)

/-- The composition in `miter_app`, with the earliest branch acting first.
The empty word is the identity and includes the original bad set. -/
def alexanderRationalWordMap (step : Branch → ℚ → X → X) :
    AlexanderRationalWord Branch → X → X
  | [] => id
  | a :: w => alexanderRationalWordMap step w ∘ step a.1 a.2

@[simp]
theorem alexanderRationalWordMap_nil (step : Branch → ℚ → X → X) (x : X) :
    alexanderRationalWordMap step [] x = x := rfl

@[simp]
theorem alexanderRationalWordMap_cons (step : Branch → ℚ → X → X)
    (a : Branch × ℚ) (w : AlexanderRationalWord Branch) (x : X) :
    alexanderRationalWordMap step (a :: w) x =
      alexanderRationalWordMap step w (step a.1 a.2 x) := rfl

/-- Concatenation respects the time order of the two successive words. -/
theorem alexanderRationalWordMap_append (step : Branch → ℚ → X → X)
    (u v : AlexanderRationalWord Branch) (x : X) :
    alexanderRationalWordMap step (u ++ v) x =
      alexanderRationalWordMap step v (alexanderRationalWordMap step u x) := by
  induction u generalizing x with
  | nil => rfl
  | cons a u ih =>
    simpa only [List.cons_append, alexanderRationalWordMap_cons] using
      ih (step a.1 a.2 x)

/-- Every finite rational-time branch word preserves the supplied measure.
No inverse map or measurability of a word-selection function is needed. -/
theorem measurePreserving_alexanderRationalWordMap [MeasurableSpace X]
    (μ : Measure X) (step : Branch → ℚ → X → X)
    (preserving : ∀ b q, MeasurePreserving (step b q) μ μ)
    (w : AlexanderRationalWord Branch) :
    MeasurePreserving (alexanderRationalWordMap step w) μ μ := by
  induction w with
  | nil => exact MeasurePreserving.id μ
  | cons a w ih => exact ih.comp (preserving a.1 a.2)

/-- Pulling a null bad set back through a word again gives a null set;
outer-measure nullity suffices, so no additional measurability premise on
the bad set is imposed. -/
theorem measure_alexanderRationalWordMap_preimage [MeasurableSpace X]
    (μ : Measure X) (step : Branch → ℚ → X → X)
    (preserving : ∀ b q, MeasurePreserving (step b q) μ μ)
    {bad : Set X} (bad_null : μ bad = 0)
    (w : AlexanderRationalWord Branch) :
    μ (alexanderRationalWordMap step w ⁻¹' bad) = 0 :=
  (measurePreserving_alexanderRationalWordMap μ step preserving w).quasiMeasurePreserving.preimage_null
    bad_null

/-- The single exceptional set containing every initial state whose image
under some finite rational-time branch word belongs to the base bad set. -/
def alexanderExceptionalSet (step : Branch → ℚ → X → X) (bad : Set X) : Set X :=
  ⋃ w : AlexanderRationalWord Branch, alexanderRationalWordMap step w ⁻¹' bad

/-- Membership is exactly the existential word condition in `miter_app2`. -/
theorem mem_alexanderExceptionalSet_iff (step : Branch → ℚ → X → X)
    (bad : Set X) (x : X) :
    x ∈ alexanderExceptionalSet step bad ↔
      ∃ w : AlexanderRationalWord Branch, alexanderRationalWordMap step w x ∈ bad := by
  simp only [alexanderExceptionalSet, Set.mem_iUnion, Set.mem_preimage]

/-- The empty word ensures that the exceptional set includes the original
first-event bad set. -/
theorem subset_alexanderExceptionalSet (step : Branch → ℚ → X → X)
    (bad : Set X) : bad ⊆ alexanderExceptionalSet step bad := by
  intro x hx
  exact (mem_alexanderExceptionalSet_iff step bad x).2 ⟨[], hx⟩

/-- A finite or countable branch alphabet and rational times give a single
null exceptional set, simultaneously for every finite word length.  This
step itself does not require a uniform collision bound. -/
theorem measure_alexanderExceptionalSet [MeasurableSpace X] [Countable Branch]
    (μ : Measure X) (step : Branch → ℚ → X → X)
    (preserving : ∀ b q, MeasurePreserving (step b q) μ μ)
    {bad : Set X} (bad_null : μ bad = 0) :
    μ (alexanderExceptionalSet step bad) = 0 := by
  exact measure_iUnion_null fun w =>
    measure_alexanderRationalWordMap_preimage μ step preserving bad_null w

/-- Off the common exceptional set, every rational-time branch word avoids
the base bad set, with the universal quantifier inside the conclusion. -/
theorem notMem_alexanderExceptionalSet_iff (step : Branch → ℚ → X → X)
    (bad : Set X) (x : X) :
    x ∉ alexanderExceptionalSet step bad ↔
      ∀ w : AlexanderRationalWord Branch, alexanderRationalWordMap step w x ∉ bad := by
  simp only [mem_alexanderExceptionalSet_iff, not_exists]

/-- Almost every initial state avoids the bad set after every finite
rational-time branch word. -/
theorem ae_all_alexanderRationalWordMap_notMem [MeasurableSpace X] [Countable Branch]
    (μ : Measure X) (step : Branch → ℚ → X → X)
    (preserving : ∀ b q, MeasurePreserving (step b q) μ μ)
    {bad : Set X} (bad_null : μ bad = 0) :
    ∀ᵐ x ∂μ, ∀ w : AlexanderRationalWord Branch,
      alexanderRationalWordMap step w x ∉ bad := by
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp
    (measure_alexanderExceptionalSet μ step preserving bad_null)] with x hx
  exact (notMem_alexanderExceptionalSet_iff step bad x).1 hx

/-- Every word maps the complement of the common exceptional set into
itself.  This is the restart property needed when the next rational
checkpoint is chosen using the current state. -/
theorem alexanderRationalWordMap_notMem_exceptional (step : Branch → ℚ → X → X)
    (bad : Set X) {x : X} (hx : x ∉ alexanderExceptionalSet step bad)
    (u : AlexanderRationalWord Branch) :
    alexanderRationalWordMap step u x ∉ alexanderExceptionalSet step bad := by
  apply (notMem_alexanderExceptionalSet_iff step bad _).2
  intro v
  have huv := (notMem_alexanderExceptionalSet_iff step bad x).1 hx (u ++ v)
  rwa [alexanderRationalWordMap_append] at huv

/-- The actual word may depend arbitrarily on the initial state.  In
particular, rational times chosen after successive collisions do not need a
measurable choice theorem for the null-set argument. -/
theorem measure_alexander_selectedWord_bad [MeasurableSpace X] [Countable Branch]
    (μ : Measure X) (step : Branch → ℚ → X → X)
    (preserving : ∀ b q, MeasurePreserving (step b q) μ μ)
    {bad : Set X} (bad_null : μ bad = 0)
    (selected : X → AlexanderRationalWord Branch) :
    μ {x | alexanderRationalWordMap step (selected x) x ∈ bad} = 0 := by
  apply measure_mono_null _ (measure_alexanderExceptionalSet μ step preserving bad_null)
  intro x hx
  exact (mem_alexanderExceptionalSet_iff step bad x).2 ⟨selected x, hx⟩

/-- Equation `miter_app2` also applies to partially constructed trajectories:
it is enough that every bad checkpoint has some word representation.  No
value for an undefined checkpoint is required. -/
theorem measure_alexander_badCheckpointSet [MeasurableSpace X] [Countable Branch]
    (μ : Measure X) (step : Branch → ℚ → X → X)
    (preserving : ∀ b q, MeasurePreserving (step b q) μ μ)
    {bad checkpoints : Set X} (bad_null : μ bad = 0)
    (represented : ∀ x ∈ checkpoints,
      ∃ w : AlexanderRationalWord Branch, alexanderRationalWordMap step w x ∈ bad) :
    μ checkpoints = 0 := by
  apply measure_mono_null _ (measure_alexanderExceptionalSet μ step preserving bad_null)
  intro x hx
  exact (mem_alexanderExceptionalSet_iff step bad x).2 (represented x hx)

/-- The initial states on which every successive branch of a word is
defined.  Each branch domain is tested at the state reached by the earlier
branches, rather than at the original state. -/
def alexanderRationalWordDomain (domain : Branch → ℚ → Set X)
    (step : Branch → ℚ → X → X) : AlexanderRationalWord Branch → Set X
  | [] => Set.univ
  | a :: w => domain a.1 a.2 ∩ step a.1 a.2 ⁻¹' alexanderRationalWordDomain domain step w

/-- The word pullback argument remains valid for local branches.  The
explicit hypothesis is nonsingularity on each branch domain, which follows
from volume preservation between the physical branch's domain and image.
No global volume-preserving extension of a local branch is required. -/
theorem measure_alexanderRationalWordMap_localPreimage [MeasurableSpace X]
    (μ : Measure X) (domain : Branch → ℚ → Set X) (step : Branch → ℚ → X → X)
    (nonsingular : ∀ b q,
      MeasureTheory.QuasiMeasurePreserving (step b q) (μ.restrict (domain b q)) μ)
    {bad : Set X} (bad_null : μ bad = 0) (w : AlexanderRationalWord Branch) :
    μ ((alexanderRationalWordMap step w ⁻¹' bad) ∩
      alexanderRationalWordDomain domain step w) = 0 := by
  induction w with
  | nil => simpa only [alexanderRationalWordMap, alexanderRationalWordDomain,
      Set.preimage_id, Set.inter_univ] using bad_null
  | cons a w ih =>
    have hset :
        (alexanderRationalWordMap step (a :: w) ⁻¹' bad) ∩
            alexanderRationalWordDomain domain step (a :: w) =
          (step a.1 a.2 ⁻¹' ((alexanderRationalWordMap step w ⁻¹' bad) ∩
            alexanderRationalWordDomain domain step w)) ∩ domain a.1 a.2 := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_preimage, alexanderRationalWordMap_cons,
        alexanderRationalWordDomain]
      tauto
    rw [hset]
    exact Measure.measure_inter_eq_zero_of_restrict
      ((nonsingular a.1 a.2).preimage_null ih)

/-- The single exceptional set for partial branches includes only words
that are defined through all of their intermediate checkpoints. -/
def alexanderLocalExceptionalSet (domain : Branch → ℚ → Set X)
    (step : Branch → ℚ → X → X) (bad : Set X) : Set X :=
  ⋃ w : AlexanderRationalWord Branch,
    (alexanderRationalWordMap step w ⁻¹' bad) ∩ alexanderRationalWordDomain domain step w

/-- Alexander's countable exceptional set is null even when each physical
branch is defined only on its own configuration-space domain. -/
theorem measure_alexanderLocalExceptionalSet [MeasurableSpace X] [Countable Branch]
    (μ : Measure X) (domain : Branch → ℚ → Set X) (step : Branch → ℚ → X → X)
    (nonsingular : ∀ b q,
      MeasureTheory.QuasiMeasurePreserving (step b q) (μ.restrict (domain b q)) μ)
    {bad : Set X} (bad_null : μ bad = 0) :
    μ (alexanderLocalExceptionalSet domain step bad) = 0 :=
  measure_iUnion_null fun w =>
    measure_alexanderRationalWordMap_localPreimage μ domain step nonsingular bad_null w

/-- One common almost-everywhere statement controls all defined partial
words and hence every trajectory-dependent rational restart choice. -/
theorem ae_all_alexanderLocalWords_notMem [MeasurableSpace X] [Countable Branch]
    (μ : Measure X) (domain : Branch → ℚ → Set X) (step : Branch → ℚ → X → X)
    (nonsingular : ∀ b q,
      MeasureTheory.QuasiMeasurePreserving (step b q) (μ.restrict (domain b q)) μ)
    {bad : Set X} (bad_null : μ bad = 0) :
    ∀ᵐ x ∂μ, ∀ w : AlexanderRationalWord Branch,
      x ∈ alexanderRationalWordDomain domain step w →
        alexanderRationalWordMap step w x ∉ bad := by
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp
    (measure_alexanderLocalExceptionalSet μ domain step nonsingular bad_null)] with x hx
  intro w hdomain hbad
  exact hx (Set.mem_iUnion.mpr ⟨w, hbad, hdomain⟩)

/-- The partially defined checkpoint set in the footnote to `miter_app2`
is null if every checkpoint has an actual defined branch-word realization. -/
theorem measure_alexander_localBadCheckpointSet
    [MeasurableSpace X] [Countable Branch]
    (μ : Measure X) (domain : Branch → ℚ → Set X) (step : Branch → ℚ → X → X)
    (nonsingular : ∀ b q,
      MeasureTheory.QuasiMeasurePreserving (step b q) (μ.restrict (domain b q)) μ)
    {bad checkpoints : Set X} (bad_null : μ bad = 0)
    (represented : ∀ x ∈ checkpoints, ∃ w : AlexanderRationalWord Branch,
      x ∈ alexanderRationalWordDomain domain step w ∧
        alexanderRationalWordMap step w x ∈ bad) :
    μ checkpoints = 0 := by
  apply measure_mono_null _
    (measure_alexanderLocalExceptionalSet μ domain step nonsingular bad_null)
  intro x hx
  obtain ⟨w, hdomain, hbad⟩ := represented x hx
  exact Set.mem_iUnion.mpr ⟨w, hbad, hdomain⟩

/-- Any nonempty open interval after an isolated collision contains a
rational checkpoint.  The supplied strict upper endpoint is the next-event
separation needed by Alexander's argument. -/
theorem exists_rationalCheckpoint_between {collision next : ℝ}
    (separated : collision < next) :
    ∃ q : ℚ, collision < (q : ℝ) ∧ (q : ℝ) < next :=
  exists_rat_btwn separated

/-- Null-set pullback for a countable cover by local nonsingular branches.
This formulation allows the open collision-pattern domains used in
Alexander's proof of Proposition 4.5(4), with their domains kept explicit. -/
theorem measure_preimage_null_of_countable_localBranchCover
    [MeasurableSpace X] {Index : Type*} [Countable Index]
    (μ : Measure X) (flow : X → X) (domain : Index → Set X) (branch : Index → X → X)
    (nonsingular : ∀ i, MeasureTheory.QuasiMeasurePreserving (branch i) (μ.restrict (domain i)) μ)
    {exceptional bad : Set X} (exceptional_null : μ exceptional = 0)
    (bad_null : μ bad = 0)
    (covered : ∀ x, x ∉ exceptional → ∃ i, x ∈ domain i ∧ flow x = branch i x) :
    μ (flow ⁻¹' bad) = 0 := by
  have hbranches : μ (⋃ i, (branch i ⁻¹' bad) ∩ domain i) = 0 :=
    measure_iUnion_null fun i => Measure.measure_inter_eq_zero_of_restrict
      ((nonsingular i).preimage_null bad_null)
  apply measure_mono_null _ (measure_union_null exceptional_null hbranches)
  intro x hx
  by_cases he : x ∈ exceptional
  · exact Or.inl he
  · obtain ⟨i, hdomain, hi⟩ := covered x he
    exact Or.inr (Set.mem_iUnion.mpr
      ⟨i, by simpa only [Set.mem_preimage, ← hi] using hx, hdomain⟩)

/-- Countably many fixed-time branches suffice to pull back a null set,
even when the complete flow is noninjective and not measure preserving.
The branches need only cover it away from a supplied null exceptional set.
No measurable partition or measurable branch selection is required for
this nullity conclusion. -/
theorem measure_preimage_null_of_countable_branchCover
    [MeasurableSpace X] {Index : Type*} [Countable Index]
    (μ : Measure X) (flow : X → X) (branch : Index → X → X)
    (preserving : ∀ i, MeasurePreserving (branch i) μ μ)
    {exceptional bad : Set X} (exceptional_null : μ exceptional = 0)
    (bad_null : μ bad = 0)
    (covered : ∀ x, x ∉ exceptional → ∃ i, flow x = branch i x) :
    μ (flow ⁻¹' bad) = 0 := by
  have hbranches : μ (⋃ i, branch i ⁻¹' bad) = 0 :=
    measure_iUnion_null fun i => (preserving i).quasiMeasurePreserving.preimage_null bad_null
  apply measure_mono_null _ (measure_union_null exceptional_null hbranches)
  intro x hx
  by_cases he : x ∈ exceptional
  · exact Or.inl he
  · obtain ⟨i, hi⟩ := covered x he
    exact Or.inr (Set.mem_iUnion.mpr ⟨i, by simpa only [Set.mem_preimage, ← hi] using hx⟩)

/-- A configuration has some pair at the contact distance.  This set is a
fixed-time configuration-space boundary, not the set of initial states
that encounter a contact at some time. -/
def configurationContactBoundary (d N : ℕ) (epsilon : ℝ) :
    Set (Boltzmann.Configuration d N) :=
  {z | ∃ i j : Fin N,
    dist (Boltzmann.position (z i)) (Boltzmann.position (z j)) = epsilon}

/-- The contact boundary is Lebesgue null for every positive diameter. -/
theorem volume_configurationContactBoundary {d N : ℕ} {epsilon : ℝ}
    (hepsilon : 0 < epsilon) :
    volume (configurationContactBoundary d N epsilon) = 0 := by
  have hset : configurationContactBoundary d N epsilon =
      ⋃ i : Fin N, ⋃ j : Fin N,
        {z : Boltzmann.Configuration d N |
          dist (Boltzmann.position (z i)) (Boltzmann.position (z j)) = epsilon} := by
    ext z
    simp only [configurationContactBoundary, Set.mem_ofPred_eq, Set.mem_iUnion]
  rw [hset]
  exact measure_iUnion_null fun i => measure_iUnion_null fun j =>
    Boltzmann.Statistical.configurationContactSet_volume_zero hepsilon i j

/-- A supplied volume-preserving map has a null contact preimage.  Keeping
the map fixed preserves Appendix A's `forall t, null` quantifier order. -/
theorem volume_preimage_configurationContactBoundary {d N : ℕ} {epsilon : ℝ}
    (hepsilon : 0 < epsilon)
    (flow : Boltzmann.Configuration d N → Boltzmann.Configuration d N)
    (preserving : MeasurePreserving flow volume volume) :
    volume (flow ⁻¹' configurationContactBoundary d N epsilon) = 0 :=
  preserving.quasiMeasurePreserving.preimage_null
    (volume_configurationContactBoundary hepsilon)

/-- Simultaneous avoidance of contact at all finite rational-time words of
supplied hard-sphere branches.  The branch carrier uses unordered pairs. -/
theorem ae_all_alexanderCollisionWords_noContact {d N : ℕ} {epsilon : ℝ}
    (hepsilon : 0 < epsilon)
    (step : AlexanderCollisionChoice N → ℚ →
      Boltzmann.Configuration d N → Boltzmann.Configuration d N)
    (preserving : ∀ b q, MeasurePreserving (step b q) volume volume) :
    ∀ᵐ z : Boltzmann.Configuration d N ∂volume,
      ∀ w : AlexanderRationalWord (AlexanderCollisionChoice N),
        alexanderRationalWordMap step w z ∉ configurationContactBoundary d N epsilon :=
  ae_all_alexanderRationalWordMap_notMem volume step preserving
    (volume_configurationContactBoundary hepsilon)

/-- The no-collision branch on the entire labeled configuration space. -/
def configurationFreeTransport {d N : ℕ} (t : ℝ)
    (z : Boltzmann.Configuration d N) : Boltzmann.Configuration d N :=
  fun i => Boltzmann.Kinetic.freeTransport t (z i)

/-- Actual free transport of all particles preserves configuration volume. -/
theorem measurePreserving_configurationFreeTransport {d N : ℕ} (t : ℝ) :
    MeasurePreserving (configurationFreeTransport (d := d) (N := N) t)
      volume volume :=
  volume_preserving_pi fun _ : Fin N =>
    Boltzmann.Kinetic.measurePreserving_freeTransport t

/-- For each fixed real time, the set of free-flight initial states at
contact at that time has zero volume.  No branch-map premise remains. -/
theorem volume_configurationFreeTransport_contact {d N : ℕ} {epsilon : ℝ}
    (hepsilon : 0 < epsilon) (t : ℝ) :
    volume ((configurationFreeTransport (d := d) (N := N) t) ⁻¹'
      configurationContactBoundary d N epsilon) = 0 :=
  volume_preimage_configurationContactBoundary hepsilon _
    (measurePreserving_configurationFreeTransport t)

/-- The exact Definition 3.7 collision predicate forces the selected
configuration onto the contact boundary. -/
theorem modifiedCollisionAtFixedTimeInitialSet_subset_contactPreimage
    {d N : ℕ} {epsilon : ℝ}
    {Pro : ModifiedGoverningProperty d N epsilon}
    (realization : ModifiedDynamicsRealization epsilon Pro) (t : ℝ≥0) :
    modifiedCollisionAtFixedTimeInitialSet realization t ⊆
      modifiedFlowMap realization t ⁻¹' configurationContactBoundary d N epsilon := by
  intro z hz
  obtain ⟨i, j, omega, collision⟩ := hz
  exact ⟨i, j, contactAtNormal_dist
    (realization.certificate z).diameter_positive.le collision.precollisional.2.1⟩

/-- Appendix A's fixed-time collision nullity follows from a countable
volume-preserving branch cover of the actual selected modified flow.  The
fixed real time stays outside the null-set conclusion. -/
theorem volume_modifiedCollisionAtFixedTime_of_countable_branchCover
    {d N : ℕ} {epsilon : ℝ}
    {Pro : ModifiedGoverningProperty d N epsilon}
    (realization : ModifiedDynamicsRealization epsilon Pro) (t : ℝ≥0)
    {Index : Type*} [Countable Index]
    (branch : Index → Boltzmann.Configuration d N → Boltzmann.Configuration d N)
    (preserving : ∀ i, MeasurePreserving (branch i) volume volume)
    {exceptional : Set (Boltzmann.Configuration d N)}
    (exceptional_null : volume exceptional = 0)
    (covered : ∀ z, z ∉ exceptional →
      ∃ i, modifiedFlowMap realization t z = branch i z) :
    volume (modifiedCollisionAtFixedTimeInitialSet realization t) = 0 := by
  have hepsilon : 0 < epsilon :=
    (realization.certificate (fun _ => (0, 0))).diameter_positive
  exact measure_mono_null
    (modifiedCollisionAtFixedTimeInitialSet_subset_contactPreimage realization t)
    (measure_preimage_null_of_countable_branchCover volume
      (modifiedFlowMap realization t) branch preserving exceptional_null
      (volume_configurationContactBoundary hepsilon) covered)

/-- Fixed-time collision nullity for local collision-pattern branches.
This retains the domain of every branch and requires only its restricted
measure nonsingularity, which is the null-set consequence of the volume
preservation used in Alexander's proof. -/
theorem volume_modifiedCollisionAtFixedTime_of_countable_localBranchCover
    {d N : ℕ} {epsilon : ℝ}
    {Pro : ModifiedGoverningProperty d N epsilon}
    (realization : ModifiedDynamicsRealization epsilon Pro) (t : ℝ≥0)
    {Index : Type*} [Countable Index]
    (domain : Index → Set (Boltzmann.Configuration d N))
    (branch : Index → Boltzmann.Configuration d N → Boltzmann.Configuration d N)
    (nonsingular : ∀ i,
      MeasureTheory.QuasiMeasurePreserving (branch i) (volume.restrict (domain i)) volume)
    {exceptional : Set (Boltzmann.Configuration d N)}
    (exceptional_null : volume exceptional = 0)
    (covered : ∀ z, z ∉ exceptional →
      ∃ i, z ∈ domain i ∧ modifiedFlowMap realization t z = branch i z) :
    volume (modifiedCollisionAtFixedTimeInitialSet realization t) = 0 := by
  have hepsilon : 0 < epsilon :=
    (realization.certificate (fun _ => (0, 0))).diameter_positive
  exact measure_mono_null
    (modifiedCollisionAtFixedTimeInitialSet_subset_contactPreimage realization t)
    (measure_preimage_null_of_countable_localBranchCover volume
      (modifiedFlowMap realization t) domain branch nonsingular exceptional_null
      (volume_configurationContactBoundary hepsilon) covered)

/-- An initial contact with equal particle velocities cannot support an
exact E-dynamics certificate.  The non-strict gate enables the contact, but
an admissible realized collision has strictly negative coefficient.  This
is an exceptional initial state, not a counterexample to an almost-everywhere
existence statement. -/
theorem not_nonempty_extendedDynamicsCertificate_of_equalVelocity_contact
    {d N : ℕ} {epsilon : ℝ} {z : Boltzmann.Configuration d N}
    {i j : Fin N} (distinct : i ≠ j) {omega : Boltzmann.Velocity d}
    (contact : ContactAtNormal epsilon (Boltzmann.position (z i))
      (Boltzmann.position (z j)) omega)
    (equalVelocity : Boltzmann.velocity (z i) = Boltzmann.velocity (z j)) :
    ¬ Nonempty (ExtendedDynamicsCertificate epsilon z) := by
  rintro ⟨certificate⟩
  have coefficient : collisionCoefficient (Boltzmann.velocity (z i))
      (Boltzmann.velocity (z j)) omega = 0 := by
    simp [collisionCoefficient, equalVelocity]
  have hpre : PrecollisionalAt epsilon certificate.trajectory 0 i j omega := by
    rw [PrecollisionalAt, certificate.initial]
    exact ⟨distinct, contact, coefficient.le⟩
  have hstrict := certificate.enabled_collisionCoefficient_lt_zero 0 hpre rfl
  rw [certificate.initial, coefficient] at hstrict
  exact (lt_irrefl 0) hstrict

/-- For at least two particles the old total-certified E-realization
interface is uninhabited: it demands a certificate even at the exceptional
stationary-contact configurations.  Consequently Alexander's AE theorem
must be consumed through an AE or regular-domain realization interface,
with arbitrary values allowed on the null exceptional set. -/
theorem not_nonempty_extendedDynamicsRealization_of_two_le
    {d N : ℕ} {epsilon : ℝ} (hN : 2 ≤ N) :
    ¬ Nonempty (ExtendedDynamicsRealization d N epsilon) := by
  rintro ⟨realization⟩
  have hd : 2 ≤ d :=
    (realization.certificate (fun _ => (0, 0))).dimension_at_least_two
  let first : Fin N := ⟨0, by omega⟩
  let second : Fin N := ⟨1, by omega⟩
  have distinct : first ≠ second := by
    intro h
    have := congrArg Fin.val h
    simp only [first, second] at this
    omega
  let coordinate : Fin d := ⟨0, by omega⟩
  let normal : Boltzmann.Velocity d := EuclideanSpace.single coordinate (1 : ℝ)
  have normal_unit : ‖normal‖ = 1 := by simp [normal]
  let z : Boltzmann.Configuration d N :=
    fun k => (if k = first then epsilon • normal else 0, 0)
  have contact : ContactAtNormal epsilon (Boltzmann.position (z first))
      (Boltzmann.position (z second)) normal := by
    exact ⟨by simp [z, Boltzmann.position, distinct.symm], normal_unit⟩
  exact not_nonempty_extendedDynamicsCertificate_of_equalVelocity_contact
    distinct contact rfl ⟨realization.certificate z⟩

end

end Boltzmann.HardSphere
