module

public import Boltzmann.HardSphere.AlexanderFiniteWindowLocalDiffeomorphism
public import Boltzmann.HardSphere.AlexanderOriginalTransitionUniqueness

/-!
# One actual finite-time evaluation on the whole literal window domain

At every point of the full domain choose one of the already constructed
physical local diffeomorphisms and evaluate it at that point. Genuine
original-transition uniqueness proves that the resulting value agrees
with EVERY actual local original transition through that point. It is
therefore one well-defined physical shift on the whole domain, including
points which do not admit a whole-real original.

Joint injectivity across independently chosen local maps proves that
this full-domain evaluation is injective. No countability, cardinality,
global-core or section-regularity premise is used to identify values.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace Boltzmann.HardSphere

open Set
open scoped NNReal

/-- Select an actually constructed local original diffeomorphism at
one point of the unchanged full finite-window domain. -/
def alexanderFiniteWindowSelectedMap
    {d N : ℕ} {ε : ℝ} (hd : 2 ≤ d) (hε : 0 < ε)
    (T : ℝ≥0) (s : ℝ) (time : s ∈ Icc (-(T : ℝ)) (T : ℝ))
    (q : alexanderOrdinaryFiniteWindowDomain d N hε T) :
    OpenPartialHomeomorph (AlexanderCollisionQuotient d N ε hε)
      (AlexanderCollisionQuotient d N ε hε) :=
  Classical.choose (exists_alexanderFiniteWindow_localDiffeomorphism hd hε T s time q.1 q.property)

/-- The selected partial map really contains its given domain point
in its actual open source. -/
theorem mem_alexanderFiniteWindowSelectedMap_source
    {d N : ℕ} {ε : ℝ} (hd : 2 ≤ d) (hε : 0 < ε)
    (T : ℝ≥0) (s : ℝ) (time : s ∈ Icc (-(T : ℝ)) (T : ℝ))
    (q : alexanderOrdinaryFiniteWindowDomain d N hε T) :
    q.1 ∈ (alexanderFiniteWindowSelectedMap hd hε T s time q).source :=
  (Classical.choose_spec
    (exists_alexanderFiniteWindow_localDiffeomorphism hd hε T s time q.1 q.property)).1

/-- The selected map has literal original witnesses at every point
of its actual source, not an assumed physical realization property. -/
theorem originalIntervalTransition_alexanderFiniteWindowSelectedMap
    {d N : ℕ} {ε : ℝ} (hd : 2 ≤ d) (hε : 0 < ε)
    (T : ℝ≥0) (s : ℝ) (time : s ∈ Icc (-(T : ℝ)) (T : ℝ))
    (q : alexanderOrdinaryFiniteWindowDomain d N hε T) :
    OriginalIntervalTransition hε 0 s (alexanderFiniteWindowSelectedMap hd hε T s time q) :=
  (Classical.choose_spec
    (exists_alexanderFiniteWindow_localDiffeomorphism hd hε T s time q.1 q.property)).2.2.1

/-- The single actual finite-time shift on the entire full-window
domain. It is not the stationary-complement global representative. -/
def alexanderFiniteWindowEvaluation
    {d N : ℕ} {ε : ℝ} (hd : 2 ≤ d) (hε : 0 < ε)
    (T : ℝ≥0) (s : ℝ) (time : s ∈ Icc (-(T : ℝ)) (T : ℝ)) :
    alexanderOrdinaryFiniteWindowDomain d N hε T → AlexanderCollisionQuotient d N ε hε :=
  fun q => alexanderFiniteWindowSelectedMap hd hε T s time q q.1

/-- Every genuine original local transition gives exactly the same
value as the full-domain evaluation on their common actual source. -/
theorem alexanderFiniteWindowEvaluation_eq_of_originalIntervalTransition
    {d N : ℕ} {ε : ℝ} (hd : 2 ≤ d) (hε : 0 < ε)
    (T : ℝ≥0) (s : ℝ) (time : s ∈ Icc (-(T : ℝ)) (T : ℝ))
    {e : OpenPartialHomeomorph (AlexanderCollisionQuotient d N ε hε)
      (AlexanderCollisionQuotient d N ε hε)}
    (physical : OriginalIntervalTransition hε 0 s e)
    (q : alexanderOrdinaryFiniteWindowDomain d N hε T) (source : q.1 ∈ e.source) :
    alexanderFiniteWindowEvaluation hd hε T s time q = e q.1 :=
  (originalIntervalTransition_alexanderFiniteWindowSelectedMap hd hε T s time q).eq_of_common_source
    physical (mem_alexanderFiniteWindowSelectedMap_source hd hε T s time q) source

/-- The actual full-domain shift is injective, by genuine incoming
phase uniqueness applied to the actual inverse local witnesses. -/
theorem injective_alexanderFiniteWindowEvaluation
    {d N : ℕ} {ε : ℝ} (hd : 2 ≤ d) (hε : 0 < ε)
    (T : ℝ≥0) (s : ℝ) (time : s ∈ Icc (-(T : ℝ)) (T : ℝ)) :
    Function.Injective (alexanderFiniteWindowEvaluation (N := N) hd hε T s time) := by
  intro q r same
  apply Subtype.ext
  exact (originalIntervalTransition_alexanderFiniteWindowSelectedMap hd hε T s time q).eq_of_eq_outputs
    (originalIntervalTransition_alexanderFiniteWindowSelectedMap hd hε T s time r)
    (mem_alexanderFiniteWindowSelectedMap_source hd hε T s time q)
    (mem_alexanderFiniteWindowSelectedMap_source hd hε T s time r) same

end Boltzmann.HardSphere
