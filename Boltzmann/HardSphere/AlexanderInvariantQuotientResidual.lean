module

public import Boltzmann.HardSphere.AlexanderFreeQuotientTopology
public import Boltzmann.HardSphere.AlexanderInvariantResidual
public import Boltzmann.HardSphere.AlexanderInvariantQuotientFlow

/-!
# Residuality in the full ordinary collision quotient

The actual two-sided regular witness is expressed as a countable
intersection of strictly free ambient open sets, each relatively dense
in nonoverlap. Its full-quotient image is residual by genuine singleton
free fibers and the actual quotient topology. Inclusion into the already
constructed invariant quotient image then proves residuality of that
SAME invariant image. Incoming contact points and disjoint simultaneous
ordinary collisions remain in the target carrier.

No incoming-slice homeomorphism, quotient Baire instance, joint flow
continuity, or smooth atlas is assumed or asserted by this category proof.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Filter Set
open scoped NNReal Topology

/-- The exact two-sided regular witness has a countable free open
presentation, with each member dense relative to the full nonoverlap
carrier. The presentation follows from the actual compact bad pieces,
not from an arbitrary full-measure-set assertion. -/
theorem exists_openDense_strictFree_iInter_twoSidedRegularSet
    {d N : ℕ} {ε : ℝ} (hε : 0 < ε) :
    ∃ S : ℕ → Set (Boltzmann.Configuration d N),
      (∀ n, IsOpen (S n)) ∧
      (∀ n, S n ⊆ originalZeroCollisionChronologyDomain d N ε 0) ∧
      (∀ n, Boltzmann.nonoverlapSet d N ε ⊆ closure (S n)) ∧
      (⋂ n, S n) = alexanderTwoSidedRegularSet d N ε := by
  obtain ⟨K, compactK, coverK⟩ := isSigmaCompact_alexanderDynamicalExceptionalSet d N ε
  obtain ⟨L, compactL, coverL⟩ :=
    isSigmaCompact_reverse_preimage_alexanderDynamicalExceptionalSet d N ε
  let S : ℕ → Set (Boltzmann.Configuration d N) := fun n =>
    originalZeroCollisionChronologyDomain d N ε 0 \ (K n ∪ L n)
  have witnessSubset (n : ℕ) : alexanderTwoSidedRegularSet d N ε ⊆ S n := by
    intro Z member
    obtain ⟨_physical, regular, reversed⟩ := mem_alexanderTwoSidedRegularSet_iff.mp member
    refine ⟨mem_originalZeroCollisionChronologyDomain_zero_iff.mpr
      (alexanderTwoSidedRegularSet_strictlySeparated member), ?_⟩
    rintro (bad | reversedBad)
    · exact regular (coverK ▸ Set.mem_iUnion.mpr ⟨n, bad⟩)
    · have inPreimage : Z ∈ reverseConfigurationVelocities ⁻¹'
          alexanderDynamicalExceptionalSet d N ε :=
        coverL ▸ Set.mem_iUnion.mpr ⟨n, reversedBad⟩
      exact reversed inPreimage
  refine ⟨S, ?_, ?_, ?_, ?_⟩
  · intro n
    exact (isOpen_originalZeroCollisionChronologyDomain d N ε 0).sdiff
      ((compactK n).isClosed.union (compactL n).isClosed)
  · intro n Z member
    exact member.1
  · intro n
    exact (nonoverlap_subset_closure_alexanderTwoSidedRegularSet hε).trans
      (closure_mono (witnessSubset n))
  · ext Z
    constructor
    · intro member
      have free := (Set.mem_iInter.mp member 0).1
      apply mem_alexanderTwoSidedRegularSet_iff.mpr
      refine ⟨?_, ?_, ?_⟩
      · intro i j distinct
        exact ((mem_originalZeroCollisionChronologyDomain_zero_iff.mp free) i j distinct).le
      · intro bad
        obtain ⟨n, badAtN⟩ := Set.mem_iUnion.mp (coverK.symm ▸ bad)
        exact (Set.mem_iInter.mp member n).2 (Or.inl badAtN)
      · intro bad
        have inPreimage : Z ∈ reverseConfigurationVelocities ⁻¹'
            alexanderDynamicalExceptionalSet d N ε := bad
        obtain ⟨n, badAtN⟩ := Set.mem_iUnion.mp (coverL.symm ▸ inPreimage)
        exact (Set.mem_iInter.mp member n).2 (Or.inr badAtN)
    · intro member
      exact Set.mem_iInter.mpr (fun n => witnessSubset n member)

/-- The actual regular witness has a residual image in the FULL existing
ordinary quotient. The proof transfers its explicit saturated open dense
presentation, not an ambient measure or an assumed section topology. -/
theorem alexanderFreeQuotientImage_twoSidedRegularSet_mem_residual
    {d N : ℕ} {ε : ℝ} (hε : 0 < ε) :
    alexanderFreeQuotientImage hε (alexanderTwoSidedRegularSet d N ε) ∈
      residual (AlexanderCollisionQuotient d N ε hε) := by
  obtain ⟨S, openS, freeS, denseS, cover⟩ :=
    exists_openDense_strictFree_iInter_twoSidedRegularSet (d := d) (N := N) hε
  rw [← cover]
  exact alexanderFreeQuotientImage_iInter_mem_residual hε S freeS openS denseS

/-- The same actual quotient projection sends the two-sided witness into
the genuine invariant quotient image, by the constructed physical pasts.
No equality of quotient classes is inferred from counts or new relations. -/
theorem alexanderFreeQuotientImage_twoSidedRegularSet_subset_invariantQuotientCarrier
    {d N : ℕ} {ε : ℝ} (hd : 2 ≤ d) (hε : 0 < ε) :
    alexanderFreeQuotientImage hε (alexanderTwoSidedRegularSet d N ε) ⊆
      alexanderOriginalInvariantQuotientCarrier d N hε := by
  rintro q ⟨z, member, rfl⟩
  let Z : alexanderOriginalInvariantCarrier d N ε :=
    ⟨z.1.1, alexanderTwoSidedRegularSet_subset_originalInvariantCarrier hd hε member⟩
  refine ⟨Z, ?_⟩
  change alexanderCollisionQuotientMk hε (alexanderInvariantCoreIncomingConfiguration hε Z).1 =
    alexanderCollisionQuotientMk hε z
  apply congrArg (alexanderCollisionQuotientMk hε)
  apply Subtype.ext
  apply Subtype.ext
  rfl

/-- The already constructed actual invariant quotient carrier is
residual in the full ordinary quotient. The carrier is unchanged and
retains its incoming collision points; only a sufficient residual
witness was chosen in the free locus. -/
theorem alexanderOriginalInvariantQuotientCarrier_mem_residual
    {d N : ℕ} {ε : ℝ} (hd : 2 ≤ d) (hε : 0 < ε) :
    alexanderOriginalInvariantQuotientCarrier d N hε ∈
      residual (AlexanderCollisionQuotient d N ε hε) :=
  Filter.mem_of_superset
    (alexanderFreeQuotientImage_twoSidedRegularSet_mem_residual hε)
    (alexanderFreeQuotientImage_twoSidedRegularSet_subset_invariantQuotientCarrier hd hε)

/-- The unchanged invariant quotient image is also dense in the full
ordinary quotient. Density is proved from the explicit free witness and
actual projection, independently of residuality and without a quotient
Baire assumption. In particular, ordinary boundary classes are included
in the closure, not removed from the ambient target. -/
theorem dense_alexanderOriginalInvariantQuotientCarrier
    {d N : ℕ} {ε : ℝ} (hd : 2 ≤ d) (hε : 0 < ε) :
    Dense (alexanderOriginalInvariantQuotientCarrier d N hε) := by
  have free : alexanderTwoSidedRegularSet d N ε ⊆
      originalZeroCollisionChronologyDomain d N ε 0 := by
    intro Z member
    exact mem_originalZeroCollisionChronologyDomain_zero_iff.mpr
      (alexanderTwoSidedRegularSet_strictlySeparated member)
  exact Dense.mono
    (alexanderFreeQuotientImage_twoSidedRegularSet_subset_invariantQuotientCarrier hd hε)
    (dense_alexanderFreeQuotientImage hε free
      (nonoverlap_subset_closure_alexanderTwoSidedRegularSet hε))

end Boltzmann.HardSphere
