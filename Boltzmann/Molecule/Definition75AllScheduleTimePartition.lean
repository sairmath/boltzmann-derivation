module

public import Boltzmann.Molecule.Definition75ChronologicalTimeSector
public import Mathlib.Data.Fintype.Perm

/-!
# Proposition 7.5: all chronological schedules and the null tie boundary

This production module makes the finite indexing and sector partition over
all atom schedules exact on the literal real time carrier.  A schedule is
retained as an explicit
equivalence `Fin M.atomCount ≃ M.Atom` extending `Precedes`; it is not a
permutation of an unspecified quotient carrier.  An injective, parent-ordered
time tuple induces its unique schedule through a local lifted linear order.
Consequently the chronological sectors are pairwise disjoint and their union
is exactly the parent-ordered, no-tie domain.

The collision-time tie boundary is treated separately.  For each pair of
distinct atoms, an explicit measurable coordinate split isolates the two
distinguished real coordinates, and Fubini proves that their diagonal is
null.  Finite union then gives the ambient `dt_M` almost-everywhere sector
partition of the strict real domain (7.5).  There is deliberately no
pointwise equality at tie tuples and no attempt to transport ambient
Lebesgue nullity through a contact Dirac measure or a contact kernel.

This still does not construct the state-dependent chronological composition
of the `Delta_n` kernels and therefore does not prove Proposition 7.5.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Classical MeasureTheory Set

noncomputable section

namespace RawIncidence

variable {M : RawIncidence}

/-! ## The exact finite carrier of all schedules -/

/-- The subtype presentation of all atom equivalences that extend the exact
strict descendant relation. -/
def Definition75PrecedenceRespectingAtomEquiv (M : RawIncidence) :=
  {atomAt : Fin M.atomCount ≃ M.Atom //
    ∀ (child parent : M.Atom), M.Precedes child parent →
      atomAt.symm child < atomAt.symm parent}

/-- The schedule structure is exactly the subtype of all precedence-
respecting atom equivalences. -/
def definition75AllAtomSchedulesEquiv (M : RawIncidence) :
    M.Definition73AtomLinearization ≃
      M.Definition75PrecedenceRespectingAtomEquiv where
  toFun := fun schedule ↦
    ⟨schedule.atomAt, fun child parent hprecedes ↦
      schedule.indexOf_lt_of_precedes hprecedes⟩
  invFun := fun schedule ↦
    { atomAt := schedule.1
      index_lt_of_precedes := fun {child parent} hprecedes ↦
        schedule.2 child parent hprecedes }
  left_inv := by
    intro schedule
    cases schedule
    rfl
  right_inv := by
    rintro ⟨atomAt, hprecedes⟩
    rfl

/-- There are finitely many exact atom schedules.  The instance is obtained
through the displayed representation equivalence, not by choosing an
unregistered encoding. -/
noncomputable instance definition75AllAtomSchedulesFintype (M : RawIncidence) :
    Fintype M.Definition73AtomLinearization := by
  classical
  letI : Fintype M.Definition75PrecedenceRespectingAtomEquiv :=
    Fintype.ofInjective Subtype.val Subtype.val_injective
  exact Fintype.ofEquiv M.Definition75PrecedenceRespectingAtomEquiv
    (definition75AllAtomSchedulesEquiv M).symm

theorem definition75AtomLinearization_eq_of_atomAt_eq
    {first second : M.Definition73AtomLinearization}
    (hatomAt : first.atomAt = second.atomAt) :
    first = second := by
  cases first
  cases second
  simp_all

/-! ## The unique schedule induced by a no-tie tuple -/

/-- An injective real time tuple, strictly increasing along `Precedes`,
induces the increasing enumeration for the local order lifted through that
tuple.  No order instance escapes this definition. -/
noncomputable def definition75TimeInducedAtomLinearization
    (times : Definition73RealAtomTimes M)
    (hinjective : Function.Injective times)
    (hprecedes : ∀ (child parent : M.Atom), M.Precedes child parent →
      times child < times parent) :
    M.Definition73AtomLinearization := by
  letI : LinearOrder M.Atom := LinearOrder.lift' times hinjective
  let ordered : Fin M.atomCount ≃o M.Atom :=
    Fintype.orderIsoFinOfCardEq M.Atom Identity.card
  refine
    { atomAt := ordered.toEquiv
      index_lt_of_precedes := ?_ }
  intro child parent hchild
  change ordered.symm child < ordered.symm parent
  apply ordered.symm.strictMono
  exact hprecedes child parent hchild

/-- The atom times are strictly increasing in their induced schedule. -/
theorem definition75TimeInducedAtomLinearization_strictMono
    (times : Definition73RealAtomTimes M)
    (hinjective : Function.Injective times)
    (hprecedes : ∀ (child parent : M.Atom), M.Precedes child parent →
      times child < times parent) :
    StrictMono (fun index ↦
      times ((definition75TimeInducedAtomLinearization
        times hinjective hprecedes).atomAt index)) := by
  letI : LinearOrder M.Atom := LinearOrder.lift' times hinjective
  change StrictMono (fun index ↦
    times ((Fintype.orderIsoFinOfCardEq M.Atom Identity.card) index))
  intro first second hindex
  exact (Fintype.orderIsoFinOfCardEq M.Atom Identity.card).strictMono hindex

/-- A no-tie, parent-ordered tuple lies in the sector of its induced schedule
as soon as every atom time is above the retained lower time. -/
theorem definition75TimeInducedAtomLinearization_mem_chronologicalTimeSector
    (times : Definition73RealAtomTimes M)
    (hinjective : Function.Injective times)
    (hprecedes : ∀ (child parent : M.Atom), M.Precedes child parent →
      times child < times parent)
    {tMin : ℝ} (hMin : ∀ atom : M.Atom, tMin < times atom) :
    times ∈ definition75ChronologicalTimeSector
      (definition75TimeInducedAtomLinearization
        times hinjective hprecedes) tMin := by
  refine ⟨hMin, ?_⟩
  exact definition75TimeInducedAtomLinearization_strictMono
    times hinjective hprecedes

/-- Any schedule in whose chronological sector an injective tuple lies is
the tuple's induced schedule.  The proof compares the two increasing
enumerations of the complete finite atom set. -/
theorem definition75AtomLinearization_eq_timeInduced_of_mem_sector
    (times : Definition73RealAtomTimes M)
    (hinjective : Function.Injective times)
    (hprecedes : ∀ (child parent : M.Atom), M.Precedes child parent →
      times child < times parent)
    {schedule : M.Definition73AtomLinearization} {tMin : ℝ}
    (hsector : times ∈
      definition75ChronologicalTimeSector schedule tMin) :
    schedule = definition75TimeInducedAtomLinearization
      times hinjective hprecedes := by
  letI : LinearOrder M.Atom := LinearOrder.lift' times hinjective
  have hScheduleStrict : StrictMono schedule.atomAt := by
    intro first second hindex
    exact hsector.2 first second hindex
  have hInducedStrict : StrictMono
      (definition75TimeInducedAtomLinearization
        times hinjective hprecedes).atomAt := by
    intro first second hindex
    exact definition75TimeInducedAtomLinearization_strictMono
      times hinjective hprecedes hindex
  have hScheduleEnumeration :
      (fun index ↦ schedule.atomAt index) =
        Finset.univ.orderEmbOfFin (Identity.card :
          Fintype.card M.Atom = M.atomCount) :=
    Finset.orderEmbOfFin_unique Identity.card
      (fun _ ↦ Finset.mem_univ _) hScheduleStrict
  have hInducedEnumeration :
      (fun index ↦
        (definition75TimeInducedAtomLinearization
          times hinjective hprecedes).atomAt index) =
        Finset.univ.orderEmbOfFin (Identity.card :
          Fintype.card M.Atom = M.atomCount) :=
    Finset.orderEmbOfFin_unique Identity.card
      (fun _ ↦ Finset.mem_univ _) hInducedStrict
  apply definition75AtomLinearization_eq_of_atomAt_eq
  apply Equiv.ext
  exact congrFun (hScheduleEnumeration.trans hInducedEnumeration.symm)

/-- Exact existence and uniqueness of a chronological schedule for a
no-tie, parent-ordered tuple. -/
theorem existsUnique_definition75ChronologicalTimeSector
    (times : Definition73RealAtomTimes M)
    (hinjective : Function.Injective times)
    (hprecedes : ∀ (child parent : M.Atom), M.Precedes child parent →
      times child < times parent)
    {tMin : ℝ} (hMin : ∀ atom : M.Atom, tMin < times atom) :
    ∃! schedule : M.Definition73AtomLinearization,
      times ∈ definition75ChronologicalTimeSector schedule tMin := by
  refine ⟨definition75TimeInducedAtomLinearization
    times hinjective hprecedes, ?_, ?_⟩
  · exact
      definition75TimeInducedAtomLinearization_mem_chronologicalTimeSector
        times hinjective hprecedes hMin
  · intro schedule hsector
    exact definition75AtomLinearization_eq_timeInduced_of_mem_sector
      times hinjective hprecedes hsector

/-! ## Exact disjoint sector union -/

/-- The ordering-only domain on which a unique schedule exists: every time
is above `tMin`, times are pairwise distinct, and descendants occur before
ancestors. -/
def definition75ParentOrderedNoTieTimeDomain
    (M : RawIncidence) (tMin : ℝ) :
    Set (Definition73RealAtomTimes M) :=
  {times |
    (∀ atom, tMin < times atom) ∧
      Function.Injective times ∧
      ∀ child parent, M.Precedes child parent →
        times child < times parent}

theorem mem_definition75ParentOrderedNoTieTimeDomain_iff
    {times : Definition73RealAtomTimes M} {tMin : ℝ} :
    times ∈ definition75ParentOrderedNoTieTimeDomain M tMin ↔
      (∀ atom, tMin < times atom) ∧
        Function.Injective times ∧
        ∀ child parent, M.Precedes child parent →
          times child < times parent :=
  Iff.rfl

/-- Every chronological sector consists of no-tie, parent-ordered tuples. -/
theorem definition75ChronologicalTimeSector_subset_parentOrderedNoTie
    (schedule : M.Definition73AtomLinearization) (tMin : ℝ) :
    definition75ChronologicalTimeSector schedule tMin ⊆
      definition75ParentOrderedNoTieTimeDomain M tMin := by
  intro times htimes
  refine ⟨htimes.1, ?_, ?_⟩
  · intro first second heq
    by_contra hne
    rcases schedule.before_or_before_of_ne hne with hbefore | hbefore
    · have hlt : times first < times second := by
        simpa using htimes.2 (schedule.indexOf first)
          (schedule.indexOf second) hbefore
      exact (ne_of_lt hlt) heq
    · have hlt : times second < times first := by
        simpa using htimes.2 (schedule.indexOf second)
          (schedule.indexOf first) hbefore
      exact (ne_of_gt hlt) heq
  · intro child parent hprecedes
    exact definition75ChronologicalTimeSector_time_lt_of_precedes
      htimes hprecedes

/-- The union over the finite schedule carrier is exactly the
parent-ordered no-tie domain. -/
theorem definition75ParentOrderedNoTieTimeDomain_eq_iUnion_sectors
    (M : RawIncidence) (tMin : ℝ) :
    definition75ParentOrderedNoTieTimeDomain M tMin =
      ⋃ schedule : M.Definition73AtomLinearization,
        definition75ChronologicalTimeSector schedule tMin := by
  ext times
  constructor
  · rintro ⟨hMin, hinjective, hprecedes⟩
    refine Set.mem_iUnion.mpr ⟨
      definition75TimeInducedAtomLinearization
        times hinjective hprecedes, ?_⟩
    exact definition75TimeInducedAtomLinearization_mem_chronologicalTimeSector
      times hinjective hprecedes hMin
  · intro htimes
    rcases Set.mem_iUnion.mp htimes with ⟨schedule, hsector⟩
    exact definition75ChronologicalTimeSector_subset_parentOrderedNoTie
      schedule tMin hsector

/-- Distinct schedules have disjoint chronological sectors. -/
theorem definition75ChronologicalTimeSectors_pairwiseDisjoint
    (M : RawIncidence) (tMin : ℝ) :
    (Set.univ : Set M.Definition73AtomLinearization).PairwiseDisjoint
      (fun schedule ↦ definition75ChronologicalTimeSector schedule tMin) := by
  intro first _ second _ hne
  change Disjoint
    (definition75ChronologicalTimeSector first tMin)
    (definition75ChronologicalTimeSector second tMin)
  rw [Set.disjoint_left]
  intro times hfirst hsecond
  have hinjective : Function.Injective times :=
    (definition75ChronologicalTimeSector_subset_parentOrderedNoTie
      first tMin hfirst).2.1
  have hprecedes :=
    (definition75ChronologicalTimeSector_subset_parentOrderedNoTie
      first tMin hfirst).2.2
  have hfirstEq :=
    definition75AtomLinearization_eq_timeInduced_of_mem_sector
      times hinjective hprecedes hfirst
  have hsecondEq :=
    definition75AtomLinearization_eq_timeInduced_of_mem_sector
      times hinjective hprecedes hsecond
  exact hne (hfirstEq.trans hsecondEq.symm)

/-! ## Explicit two-coordinate bridge for the tie boundary -/

/-- The two-coordinate real diagonal used after isolating a pair of atom
times. -/
def definition75TwoRealTimeDiagonal : Set (ℝ × ℝ) :=
  {pair | pair.1 = pair.2}

theorem measurableSet_definition75TwoRealTimeDiagonal :
    MeasurableSet definition75TwoRealTimeDiagonal := by
  unfold definition75TwoRealTimeDiagonal
  measurability

/-- The real diagonal is null by Fubini: every section is a singleton. -/
theorem definition75TwoRealTimeDiagonal_volume_zero :
    volume definition75TwoRealTimeDiagonal = 0 := by
  change (volume.prod volume) definition75TwoRealTimeDiagonal = 0
  rw [Measure.measure_prod_null
    measurableSet_definition75TwoRealTimeDiagonal]
  filter_upwards [] with firstTime
  have hsection :
      Prod.mk firstTime ⁻¹' definition75TwoRealTimeDiagonal =
        {firstTime} := by
    ext secondTime
    simp [definition75TwoRealTimeDiagonal, eq_comm]
  rw [hsection]
  exact Real.volume_singleton

/-- Predicate selecting exactly two distinct atom coordinates. -/
def Definition75TieCoordinate
    (first second : M.Atom) (atom : M.Atom) : Prop :=
  atom = first ∨ atom = second

private instance definition75TieCoordinateDecidable
    (first second : M.Atom) :
    DecidablePred (Definition75TieCoordinate first second) := by
  unfold Definition75TieCoordinate
  infer_instance

/-- The first distinguished member of the two-coordinate subtype. -/
def definition75FirstTieCoordinate (first second : M.Atom) :
    Subtype (Definition75TieCoordinate first second) :=
  ⟨first, Or.inl rfl⟩

/-- The second distinguished member of the two-coordinate subtype. -/
def definition75SecondTieCoordinate (first second : M.Atom) :
    Subtype (Definition75TieCoordinate first second) :=
  ⟨second, Or.inr rfl⟩

/-- Explicit equivalence from two numerical slots to the selected pair of
distinct atom coordinates. -/
def definition75TieCoordinateEquiv
    {first second : M.Atom} (hne : first ≠ second) :
    Fin 2 ≃ Subtype (Definition75TieCoordinate first second) where
  toFun := ![definition75FirstTieCoordinate first second,
    definition75SecondTieCoordinate first second]
  invFun := fun atom ↦ if (atom : M.Atom) = first then 0 else 1
  left_inv := by
    rw [Function.leftInverse_iff_comp]
    funext index
    fin_cases index
    · simp [definition75FirstTieCoordinate]
    · simp [definition75SecondTieCoordinate, Ne.symm hne]
  right_inv := by
    intro atom
    by_cases hfirst : (atom : M.Atom) = first
    · simp only [hfirst]
      exact Subtype.ext (by simp [definition75FirstTieCoordinate, hfirst])
    · have hsecond : (atom : M.Atom) = second := atom.2.resolve_left hfirst
      simp only [hfirst]
      exact Subtype.ext (by simp [definition75SecondTieCoordinate, hsecond])

/-- Measurable representation of the two selected atom times as an ordinary
pair of real numbers. -/
def definition75TiePairMeasurableEquiv
    {first second : M.Atom} (hne : first ≠ second) :
    (Subtype (Definition75TieCoordinate first second) → ℝ) ≃ᵐ
      (ℝ × ℝ) :=
  (MeasurableEquiv.arrowCongr' (definition75TieCoordinateEquiv hne)
      (MeasurableEquiv.refl ℝ)).symm.trans
    MeasurableEquiv.finTwoArrow

/-- The selected-pair representation preserves the exact product Lebesgue
measure. -/
theorem measurePreserving_definition75TiePairMeasurableEquiv
    {first second : M.Atom} (hne : first ≠ second) :
    MeasurePreserving (definition75TiePairMeasurableEquiv hne)
      volume volume :=
  (volume_preserving_finTwoArrow ℝ).comp
    ((volume_preserving_arrowCongr'
      (definition75TieCoordinateEquiv hne)
      (MeasurableEquiv.refl ℝ) (MeasurePreserving.id _)).symm _)

/-- Equality of one fixed pair of atom-time coordinates. -/
def definition75PairTimeEqualitySet
    (M : RawIncidence) (first second : M.Atom) :
    Set (Definition73RealAtomTimes M) :=
  {times | times first = times second}

theorem measurableSet_definition75PairTimeEqualitySet
    (M : RawIncidence) (first second : M.Atom) :
    MeasurableSet (definition75PairTimeEqualitySet M first second) := by
  unfold definition75PairTimeEqualitySet
  measurability

/-- A fixed equality constraint for distinct atom coordinates is null in
the full literal real time carrier.  The proof explicitly splits the two
coordinates from all remaining atom times. -/
theorem definition75PairTimeEqualitySet_volume_zero
    (M : RawIncidence) {first second : M.Atom} (hne : first ≠ second) :
    definition73RealAtomTimeLebesgueVolume M
      (definition75PairTimeEqualitySet M first second) = 0 := by
  let selectedSet : Set
      (Subtype (Definition75TieCoordinate first second) → ℝ) :=
    {times |
      times (definition75FirstTieCoordinate first second) =
        times (definition75SecondTieCoordinate first second)}
  have hSelectedSet : selectedSet =
      definition75TiePairMeasurableEquiv hne ⁻¹'
        definition75TwoRealTimeDiagonal := by
    rfl
  have hSelectedMeasurable : MeasurableSet selectedSet := by
    rw [hSelectedSet]
    exact measurableSet_definition75TwoRealTimeDiagonal.preimage
      (definition75TiePairMeasurableEquiv hne).measurable
  have hSelectedZero : volume selectedSet = 0 := by
    rw [hSelectedSet,
      (measurePreserving_definition75TiePairMeasurableEquiv hne).measure_preimage
        measurableSet_definition75TwoRealTimeDiagonal.nullMeasurableSet,
      definition75TwoRealTimeDiagonal_volume_zero]
  let split := MeasurableEquiv.piEquivPiSubtypeProd
    (fun _ : M.Atom ↦ ℝ) (Definition75TieCoordinate first second)
  have hset : definition75PairTimeEqualitySet M first second =
      split ⁻¹' (selectedSet ×ˢ Set.univ) := by
    ext times
    change (times first = times second) ↔
      (times first = times second) ∧ True
    simp only [and_true]
  haveI : SigmaFinite
      (volume : Measure
        ({atom : M.Atom //
          ¬ Definition75TieCoordinate first second atom} → ℝ)) := by
    rw [volume_pi]
    exact Measure.pi.sigmaFinite _
  have hmp := volume_preserving_piEquivPiSubtypeProd
    (fun _ : M.Atom ↦ ℝ) (Definition75TieCoordinate first second)
  unfold definition73RealAtomTimeLebesgueVolume
  rw [hset,
    hmp.measure_preimage
      (hSelectedMeasurable.prod MeasurableSet.univ).nullMeasurableSet,
    Measure.volume_eq_prod, Measure.prod_prod, hSelectedZero, zero_mul]

/-! ## The finite tie union and the ambient almost-everywhere partition -/

/-- The literal collision-time tie set: at least two distinct atoms carry
the same real time. -/
def definition75RealAtomTimeTieSet (M : RawIncidence) :
    Set (Definition73RealAtomTimes M) :=
  ⋃ first : M.Atom, ⋃ second : M.Atom, ⋃ (_ : first ≠ second),
    definition75PairTimeEqualitySet M first second

theorem mem_definition75RealAtomTimeTieSet_iff
    {times : Definition73RealAtomTimes M} :
    times ∈ definition75RealAtomTimeTieSet M ↔
      ¬ Function.Injective times := by
  rw [Function.not_injective_iff]
  constructor
  · intro htimes
    rcases Set.mem_iUnion.mp htimes with ⟨first, htimes⟩
    rcases Set.mem_iUnion.mp htimes with ⟨second, htimes⟩
    rcases Set.mem_iUnion.mp htimes with ⟨hne, heq⟩
    exact ⟨first, second, heq, hne⟩
  · rintro ⟨first, second, heq, hne⟩
    exact Set.mem_iUnion.mpr ⟨first,
      Set.mem_iUnion.mpr ⟨second,
        Set.mem_iUnion.mpr ⟨hne, heq⟩⟩⟩

theorem measurableSet_definition75RealAtomTimeTieSet
    (M : RawIncidence) :
    MeasurableSet (definition75RealAtomTimeTieSet M) := by
  unfold definition75RealAtomTimeTieSet
  exact MeasurableSet.iUnion fun first ↦
    MeasurableSet.iUnion fun second ↦
      MeasurableSet.iUnion fun _ ↦
        measurableSet_definition75PairTimeEqualitySet M first second

/-- The finite atom-time tie union has zero literal `dt_M` volume. -/
theorem definition75RealAtomTimeTieSet_volume_zero (M : RawIncidence) :
    definition73RealAtomTimeLebesgueVolume M
      (definition75RealAtomTimeTieSet M) = 0 := by
  unfold definition75RealAtomTimeTieSet
  exact measure_iUnion_null fun first ↦
    measure_iUnion_null fun second ↦
      measure_iUnion_null fun hne ↦
        definition75PairTimeEqualitySet_volume_zero M hne

/-- Almost every literal real atom-time tuple has pairwise distinct times. -/
theorem definition75RealAtomTimes_injective_ae (M : RawIncidence) :
    ∀ᵐ times : Definition73RealAtomTimes M
      ∂definition73RealAtomTimeLebesgueVolume M,
      Function.Injective times := by
  have hnotMem : ∀ᵐ times : Definition73RealAtomTimes M
      ∂definition73RealAtomTimeLebesgueVolume M,
      times ∉ definition75RealAtomTimeTieSet M :=
    measure_eq_zero_iff_ae_notMem.mp
      (definition75RealAtomTimeTieSet_volume_zero M)
  filter_upwards [hnotMem] with times htimes
  by_contra hinjective
  exact htimes (mem_definition75RealAtomTimeTieSet_iff.mpr hinjective)

/-- The strict real domain (7.5), restricted to no-tie tuples, is exactly the
disjoint union of its chronological sectors at `tMin = 0`.  Positive lowest
layer is the precise input ensuring every strict layer time is positive. -/
theorem definition73RealAssociatedTimeDomain_inter_noTie_eq_iUnion_layered
    (layers : LayerData M) (tau : PositiveLayerWidth)
    (lowestLayerPositive : 1 ≤ layers.bounds.ellLo) :
    definition73RealAssociatedTimeDomain layers tau ∩
        {times | Function.Injective times} =
      ⋃ schedule : M.Definition73AtomLinearization,
        definition75LayeredChronologicalTimeDomain
          layers tau schedule 0 := by
  ext times
  constructor
  · rintro ⟨htimes, hinjective⟩
    have hMin : ∀ atom : M.Atom, (0 : ℝ) < times atom := by
      intro atom
      have hLayerNat : 1 ≤ (layers.atomLayer atom).1 :=
        lowestLayerPositive.trans (AtomLayer.lower_le (layers.atomLayer atom))
      have hLayerReal : (1 : ℝ) ≤ ((layers.atomLayer atom).1 : ℝ) := by
        exact_mod_cast hLayerNat
      have hLowerNonnegative :
          0 ≤ (((layers.atomLayer atom).1 : ℝ) - 1) * (tau.1 : ℝ) :=
        mul_nonneg (sub_nonneg.mpr hLayerReal) (NNReal.coe_nonneg tau.1)
      exact hLowerNonnegative.trans_lt (htimes.1 atom).1
    have hprecedes :
        ∀ (child parent : M.Atom), M.Precedes child parent →
          times child < times parent := by
      intro child parent hchild
      exact definition73RealAssociatedTimeDomain_time_lt_of_precedes
        htimes hchild
    refine Set.mem_iUnion.mpr ⟨
      definition75TimeInducedAtomLinearization
        times hinjective hprecedes, htimes, ?_⟩
    exact definition75TimeInducedAtomLinearization_mem_chronologicalTimeSector
      times hinjective hprecedes hMin
  · intro htimes
    rcases Set.mem_iUnion.mp htimes with ⟨schedule, htimes⟩
    refine ⟨htimes.1, ?_⟩
    exact (definition75ChronologicalTimeSector_subset_parentOrderedNoTie
      schedule 0 htimes.2).2.1

/-- The layered chronological sectors inherit pairwise disjointness from
their ordering sectors. -/
theorem definition75LayeredChronologicalTimeDomains_pairwiseDisjoint
    (layers : LayerData M) (tau : PositiveLayerWidth) (tMin : ℝ) :
    (Set.univ : Set M.Definition73AtomLinearization).PairwiseDisjoint
      (fun schedule ↦
        definition75LayeredChronologicalTimeDomain
          layers tau schedule tMin) := by
  intro first _ second _ hne
  exact (definition75ChronologicalTimeSectors_pairwiseDisjoint M tMin
    (Set.mem_univ first) (Set.mem_univ second) hne).mono
      Set.inter_subset_right Set.inter_subset_right

/-- Ambient-Lebesgue almost-everywhere partition of the strict real domain
(7.5) into the finite family of chronological sectors.  The equality is not
pointwise at tie tuples, and this ambient null statement is not transported
through any contact Dirac measure or kernel. -/
theorem definition73RealAssociatedTimeDomain_ae_eq_iUnion_layered
    (layers : LayerData M) (tau : PositiveLayerWidth)
    (lowestLayerPositive : 1 ≤ layers.bounds.ellLo) :
    definition73RealAssociatedTimeDomain layers tau =ᵐ[
        definition73RealAtomTimeLebesgueVolume M]
      ⋃ schedule : M.Definition73AtomLinearization,
        definition75LayeredChronologicalTimeDomain
          layers tau schedule 0 := by
  have hInjective := definition75RealAtomTimes_injective_ae M
  filter_upwards [hInjective] with times hinjective
  apply propext
  change times ∈ definition73RealAssociatedTimeDomain layers tau ↔
    times ∈ ⋃ schedule : M.Definition73AtomLinearization,
      definition75LayeredChronologicalTimeDomain layers tau schedule 0
  have hExact := Set.ext_iff.mp
    (definition73RealAssociatedTimeDomain_inter_noTie_eq_iUnion_layered
      layers tau lowestLayerPositive) times
  simpa only [Set.mem_inter_iff, Set.mem_ofPred_eq, hinjective, and_true]
    using hExact

end RawIncidence

end

end Boltzmann.Molecule
