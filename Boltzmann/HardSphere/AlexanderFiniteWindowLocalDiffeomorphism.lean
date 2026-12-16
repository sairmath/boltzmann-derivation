module

public import Boltzmann.HardSphere.AlexanderFiniteLocalDiffeomorphism
public import Boltzmann.HardSphere.AlexanderOrdinaryFiniteWindowOpenness

/-!
# Physical local diffeomorphisms within the full finite-window domain

The entire literal finite-window domain is now proved open. The actual
finite-time matching continuation can therefore be restricted to this
same domain around any of its points. This preserves both smooth
directions and every literal original witness. Actual physical forward
and inverse recognition then prove preservation of the correct restricted
quotient volumes, not merely equality with a global map almost everywhere.

The conclusion retains an actual source contained in the full domain,
its actual target, the real closed observation window and the unchanged
quotient topology, atlas and measure. All source and regularity interfaces
are constructed from original membership; none is a replacement premise.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace Boltzmann.HardSphere

open Set MeasureTheory
open scoped NNReal

/-- Open restriction keeps the literal original witnesses and the
same physical map values on the actual smaller source. -/
theorem OriginalIntervalTransition.restrOpen
    {d N : ℕ} {ε : ℝ} {hε : 0 < ε} {a b : ℝ}
    {e : OpenPartialHomeomorph (AlexanderCollisionQuotient d N ε hε)
      (AlexanderCollisionQuotient d N ε hε)}
    (physical : OriginalIntervalTransition hε a b e)
    (U : Set (AlexanderCollisionQuotient d N ε hε)) (openU : IsOpen U) :
    OriginalIntervalTransition hε a b (e.restrOpen U openU) := by
  intro q member
  exact physical q member.1

/-- Restriction to an actual open source set preserves both smooth
directions on the genuine restricted source and target. -/
theorem AlexanderSmoothPartialTransition.restrOpen
    {d N : ℕ} {ε : ℝ} {hε : 0 < ε}
    {e : OpenPartialHomeomorph (AlexanderCollisionQuotient d N ε hε)
      (AlexanderCollisionQuotient d N ε hε)}
    (smooth : AlexanderSmoothPartialTransition hε e)
    (U : Set (AlexanderCollisionQuotient d N ε hε)) (openU : IsOpen U) :
    AlexanderSmoothPartialTransition hε (e.restrOpen U openU) := by
  letI : ChartedSpace (Boltzmann.Configuration d N)
    (AlexanderCollisionQuotient d N ε hε) := alexanderMatchingChartedSpace hε
  exact ⟨smooth.1.mono (fun _ member => member.1), smooth.2.mono (fun _ member => member.1)⟩

/-- Every point in the entire literal finite-window domain has an
actual local volume-preserving diffeomorphism for every displayed clock
in that closed window. Its exact source is contained in the same domain.
Every source point has a literal original realization, and on the actual
global core the map is the unchanged real-time quotient action. -/
theorem exists_alexanderFiniteWindow_localDiffeomorphism
    {d N : ℕ} {ε : ℝ} (hd : 2 ≤ d) (hε : 0 < ε)
    (T : ℝ≥0) (s : ℝ) (time : s ∈ Icc (-(T : ℝ)) (T : ℝ))
    (q : AlexanderCollisionQuotient d N ε hε)
    (member : q ∈ alexanderOrdinaryFiniteWindowDomain d N hε T) :
    ∃ e : OpenPartialHomeomorph (AlexanderCollisionQuotient d N ε hε)
      (AlexanderCollisionQuotient d N ε hε),
      q ∈ e.source ∧ e.source ⊆ alexanderOrdinaryFiniteWindowDomain d N hε T ∧
      OriginalIntervalTransition hε 0 s e ∧ AlexanderSmoothPartialTransition hε e ∧
      MeasurePreserving e.toHomeomorphSourceTarget
        ((alexanderCollisionQuotientVolume d N hε).comap (Subtype.val : e.source →
          AlexanderCollisionQuotient d N ε hε))
        ((alexanderCollisionQuotientVolume d N hε).comap (Subtype.val : e.target →
          AlexanderCollisionQuotient d N ε hε)) ∧
      ∀ r ∈ e.source, r ∈ alexanderOriginalInvariantQuotientCarrier d N hε →
        e r = alexanderCollisionQuotientRealTimeFlow hε s r := by
  obtain ⟨Γ, a, b, left, right, original, z, initial, represents⟩ := member
  have zeroTime : (0 : ℝ) ∈ Ioo a b := by
    have nonnegative := T.property
    constructor <;> linarith only [left, right, nonnegative]
  have observed : s ∈ Ioo a b := ⟨left.trans_le time.1, time.2.trans_lt right⟩
  have zeroClass : original.alexanderCollisionQuotientTrajectory hε ⟨0, zeroTime⟩ = q := by
    have state : original.alexanderOrdinaryConfigurationAt hε ⟨0, zeroTime⟩ = z := by
      apply Subtype.ext
      apply Subtype.ext
      exact initial
    change alexanderCollisionQuotientMk hε
      (original.alexanderOrdinaryConfigurationAt hε ⟨0, zeroTime⟩) = q
    rw [state]
    exact represents
  obtain ⟨e, physical, smooth, _volume, source, _value⟩ :=
    original.exists_finite_local_diffeomorphism hd hε zeroTime observed
  have inSource : q ∈ e.source := by
    rw [← zeroClass]
    exact source
  let U := alexanderOrdinaryFiniteWindowDomain d N hε T
  have openU : IsOpen U := isOpen_alexanderOrdinaryFiniteWindowDomain hε T
  have inU : q ∈ U := ⟨Γ, a, b, left, right, original, z, initial, represents⟩
  let restricted := e.restrOpen U openU
  have restrictedPhysical : OriginalIntervalTransition hε 0 s restricted :=
    physical.restrOpen U openU
  refine ⟨restricted, ⟨inSource, inU⟩, (fun _ point => point.2), restrictedPhysical,
    smooth.restrOpen U openU, restrictedPhysical.measurePreserving_sourceTarget hd, ?_⟩
  intro r source core
  simpa only [sub_zero] using restrictedPhysical.eq_quotientFlow_of_mem r core source

end Boltzmann.HardSphere
