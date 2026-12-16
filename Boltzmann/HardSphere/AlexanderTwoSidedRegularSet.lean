module

public import Boltzmann.HardSphere.AlexanderExceptionalMeagreness
public import Boltzmann.HardSphere.AlexanderNonoverlapSupport
public import Boltzmann.HardSphere.AlexanderVelocityReversalMeasure

/-!
# A residual two-sided regular witness in the actual nonoverlap carrier

This module proves category statements in the literal nonoverlap subtype,
not by restricting ambient meagreness without justification. Compact null
pieces have relatively dense complements by the already proved full
support of restricted configuration volume. Their relative complements
therefore give the required residual filter membership.

The two-sided set removes the actual dynamical exceptional set and its
preimage under actual velocity reversal. It is a witness, not a new
definition of the original invariant carrier. Its inclusion in that
carrier requires the separate genuine reverse-prefix splice theorem.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Filter MeasureTheory Set
open scoped Topology

/-- A sigma-compact ambient null set is meagre in the actual nonoverlap
subtype. Full support at the collision boundary is used explicitly;
ambient meagreness alone would not justify this conclusion. -/
theorem isMeagre_nonoverlap_preimage_of_isSigmaCompact_null
    {d N : ℕ} {ε : ℝ} (hε : 0 < ε)
    {S : Set (Boltzmann.Configuration d N)}
    (compactS : IsSigmaCompact S) (nullS : volume S = 0) :
    IsMeagre ((Subtype.val : Boltzmann.nonoverlapSet d N ε →
      Boltzmann.Configuration d N) ⁻¹' S) := by
  obtain ⟨K, compact, cover⟩ := compactS
  have pieces (n : ℕ) : IsMeagre ((Subtype.val : Boltzmann.nonoverlapSet d N ε →
      Boltzmann.Configuration d N) ⁻¹' K n) := by
    have nullK : volume (K n) = 0 :=
      measure_mono_null ((subset_iUnion K n).trans cover.le) nullS
    have outside : ∀ᵐ Z : Boltzmann.Configuration d N ∂volume, Z ∉ K n :=
      measure_eq_zero_iff_ae_notMem.mp nullK
    have conull : ∀ᵐ Z : Boltzmann.Configuration d N
        ∂volume.restrict (Boltzmann.nonoverlapSet d N ε),
        Z ∈ Boltzmann.nonoverlapSet d N ε \ K n := by
      filter_upwards [ae_restrict_mem (Boltzmann.measurableSet_nonoverlapSet d N ε),
        ae_restrict_of_ae outside] with Z physical regular
      exact ⟨physical, regular⟩
    have imageEq : (Subtype.val : Boltzmann.nonoverlapSet d N ε →
        Boltzmann.Configuration d N) ''
          ((Subtype.val : Boltzmann.nonoverlapSet d N ε →
            Boltzmann.Configuration d N) ⁻¹' K n)ᶜ =
          Boltzmann.nonoverlapSet d N ε \ K n := by
      ext Z
      constructor
      · rintro ⟨Y, hY, rfl⟩
        exact ⟨Y.property, hY⟩
      · rintro ⟨physical, regular⟩
        exact ⟨⟨Z, physical⟩, regular, rfl⟩
    have dense : Dense ((Subtype.val : Boltzmann.nonoverlapSet d N ε →
        Boltzmann.Configuration d N) ⁻¹' K n)ᶜ := by
      rw [Topology.IsInducing.subtypeVal.dense_iff, imageEq]
      intro Z
      exact nonoverlap_subset_closure_of_ae hε conull Z.property
    have closed : IsClosed ((Subtype.val : Boltzmann.nonoverlapSet d N ε →
        Boltzmann.Configuration d N) ⁻¹' K n) :=
      (compact n).isClosed.preimage continuous_subtype_val
    exact ((isClosed_isNowhereDense_iff_compl.mpr
      ⟨closed.isOpen_compl, dense⟩).2).isMeagre
  rw [← cover, preimage_iUnion]
  exact isMeagre_iUnion pieces

/-- The genuine two-sided regular witness excludes the same actual bad
set at the phase and at its velocity reversal. Neither the existing
original existence domain nor its integer-past core is redefined. -/
def alexanderTwoSidedRegularSet (d N : ℕ) (ε : ℝ) :
    Set (Boltzmann.Configuration d N) :=
  Boltzmann.nonoverlapSet d N ε \ (alexanderDynamicalExceptionalSet d N ε ∪
    reverseConfigurationVelocities ⁻¹' alexanderDynamicalExceptionalSet d N ε)

/-- Membership preserves the physical carrier and both literal
exceptional-set exclusions, with actual velocity reversal. -/
theorem mem_alexanderTwoSidedRegularSet_iff
    {d N : ℕ} {ε : ℝ} {Z : Boltzmann.Configuration d N} :
    Z ∈ alexanderTwoSidedRegularSet d N ε ↔
      Z ∈ Boltzmann.nonoverlapSet d N ε ∧
      Z ∉ alexanderDynamicalExceptionalSet d N ε ∧
      reverseConfigurationVelocities Z ∉ alexanderDynamicalExceptionalSet d N ε := by
  simp only [alexanderTwoSidedRegularSet, Set.mem_sdiff, mem_union, mem_preimage,
    not_or]

/-- The actual reversed bad-set preimage is sigma-compact. This uses
continuity on the whole locally compact source, not a generally false
unrestricted preimage principle for sigma-compact sets. -/
theorem isSigmaCompact_reverse_preimage_alexanderDynamicalExceptionalSet
    (d N : ℕ) (ε : ℝ) :
    IsSigmaCompact (reverseConfigurationVelocities ⁻¹'
      alexanderDynamicalExceptionalSet d N ε) := by
  simpa only [inter_univ] using isSigmaCompact_preimage_inter_of_isOpen
    isOpen_univ (contDiff_reverseConfigurationVelocities d N).continuous.continuousOn
    (isSigmaCompact_alexanderDynamicalExceptionalSet d N ε)

/-- The witness is genuinely residual relative to the entire nonoverlap
carrier, including its boundary. The complement's two actual parts are
proved relatively meagre using sigma-compactness and nullity. -/
theorem alexanderTwoSidedRegularSet_mem_residual_nonoverlap
    {d N : ℕ} {ε : ℝ} (hε : 0 < ε) :
    (Subtype.val : Boltzmann.nonoverlapSet d N ε → Boltzmann.Configuration d N) ⁻¹'
      alexanderTwoSidedRegularSet d N ε ∈ residual (Boltzmann.nonoverlapSet d N ε) := by
  have first := isMeagre_nonoverlap_preimage_of_isSigmaCompact_null hε
    (isSigmaCompact_alexanderDynamicalExceptionalSet d N ε)
    (volume_alexanderDynamicalExceptionalSet hε)
  have second := isMeagre_nonoverlap_preimage_of_isSigmaCompact_null hε
    (isSigmaCompact_reverse_preimage_alexanderDynamicalExceptionalSet d N ε)
    ((measurePreserving_reverseConfigurationVelocities d N).quasiMeasurePreserving.preimage_null
      (volume_alexanderDynamicalExceptionalSet hε))
  have combined := first.union second
  have carrier : (Subtype.val : Boltzmann.nonoverlapSet d N ε →
      Boltzmann.Configuration d N) ⁻¹' alexanderTwoSidedRegularSet d N ε =
      (((Subtype.val : Boltzmann.nonoverlapSet d N ε → Boltzmann.Configuration d N) ⁻¹'
          alexanderDynamicalExceptionalSet d N ε) ∪
        ((Subtype.val : Boltzmann.nonoverlapSet d N ε → Boltzmann.Configuration d N) ⁻¹'
          (reverseConfigurationVelocities ⁻¹' alexanderDynamicalExceptionalSet d N ε)))ᶜ := by
    ext Z
    simp only [mem_preimage, mem_alexanderTwoSidedRegularSet_iff,
      Z.property, true_and, mem_compl_iff, mem_union, not_or]
  rw [carrier]
  exact combined

/-- The same witness is conull for the project's actual restricted
volume. This is proved independently of residuality. -/
theorem ae_mem_alexanderTwoSidedRegularSet
    {d N : ℕ} {ε : ℝ} (hε : 0 < ε) :
    ∀ᵐ Z : Boltzmann.Configuration d N
      ∂volume.restrict (Boltzmann.nonoverlapSet d N ε),
      Z ∈ alexanderTwoSidedRegularSet d N ε := by
  have first : ∀ᵐ Z : Boltzmann.Configuration d N ∂volume,
      Z ∉ alexanderDynamicalExceptionalSet d N ε :=
    measure_eq_zero_iff_ae_notMem.mp (volume_alexanderDynamicalExceptionalSet hε)
  have second : ∀ᵐ Z : Boltzmann.Configuration d N ∂volume,
      reverseConfigurationVelocities Z ∉ alexanderDynamicalExceptionalSet d N ε :=
    (measurePreserving_reverseConfigurationVelocities d N).quasiMeasurePreserving.ae first
  filter_upwards [ae_restrict_mem (Boltzmann.measurableSet_nonoverlapSet d N ε),
    ae_restrict_of_ae first, ae_restrict_of_ae second] with Z physical regular reversed
  exact mem_alexanderTwoSidedRegularSet_iff.mpr ⟨physical, regular, reversed⟩

/-- Its ambient closure contains the full physical carrier, including
contact points even though this regular witness itself excludes contact. -/
theorem nonoverlap_subset_closure_alexanderTwoSidedRegularSet
    {d N : ℕ} {ε : ℝ} (hε : 0 < ε) :
    Boltzmann.nonoverlapSet d N ε ⊆ closure (alexanderTwoSidedRegularSet d N ε) :=
  nonoverlap_subset_closure_of_ae hε (ae_mem_alexanderTwoSidedRegularSet hε)

/-- Actual initial contact is excluded by the explicit bad set, so the
two-sided witness consists of strictly separated phases. This property
is used to prove a true free-flight seam in the later physical splice. -/
theorem alexanderTwoSidedRegularSet_strictlySeparated
    {d N : ℕ} {ε : ℝ} {Z : Boltzmann.Configuration d N}
    (member : Z ∈ alexanderTwoSidedRegularSet d N ε)
    (i j : Fin N) (distinct : i ≠ j) : ε < dist (Z i).1 (Z j).1 := by
  obtain ⟨physical, regular, _reversed⟩ := mem_alexanderTwoSidedRegularSet_iff.mp member
  have unequal : dist (Z i).1 (Z j).1 ≠ ε := by
    intro contact
    exact notMem_linearExceptionalSet_of_dynamical regular
      (Or.inl (Or.inl ⟨i, j, contact⟩))
  exact lt_of_le_of_ne (physical i j distinct) unequal.symm

end Boltzmann.HardSphere
