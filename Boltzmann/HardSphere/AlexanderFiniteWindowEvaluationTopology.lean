module

public import Boltzmann.HardSphere.AlexanderFiniteWindowEvaluation

/-!
# The single whole-window evaluation is an actual open embedding

At every source point the actual evaluation agrees with a constructed
physical local diffeomorphism on a genuine open neighborhood. These
equalities prove continuity and openness of the single full-domain map.
Together with physical joint injectivity they give an actual open
embedding of the full window domain into the unchanged quotient.

All neighborhoods use the real quotient topology and the exact full
window carrier. No open-image, section, local compatibility or global
trajectory certificate is accepted as a premise.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace Boltzmann.HardSphere

open Filter Set Topology
open scoped NNReal

/-- Genuine local physical agreement proves continuity of the ONE
actual finite-time evaluation on the whole literal window domain. -/
theorem continuous_alexanderFiniteWindowEvaluation
    {d N : ℕ} {ε : ℝ} (hd : 2 ≤ d) (hε : 0 < ε)
    (T : ℝ≥0) (s : ℝ) (time : s ∈ Icc (-(T : ℝ)) (T : ℝ)) :
    Continuous (alexanderFiniteWindowEvaluation (N := N) hd hε T s time) := by
  apply continuous_iff_continuousAt.mpr
  intro q
  obtain ⟨e, source, _domain, physical, _smooth, _volume, _core⟩ :=
    exists_alexanderFiniteWindow_localDiffeomorphism hd hε T s time q.1 q.property
  have inclusion : Continuous (Subtype.val : alexanderOrdinaryFiniteWindowDomain d N hε T →
      AlexanderCollisionQuotient d N ε hε) := continuous_subtype_val
  have localContinuous : ContinuousAt
      (fun r : alexanderOrdinaryFiniteWindowDomain d N hε T => e r.1) q :=
    (e.continuousOn.continuousAt (e.open_source.mem_nhds source)).comp
      (f := Subtype.val) (g := e) inclusion.continuousAt
  have nearby : ∀ᶠ r : alexanderOrdinaryFiniteWindowDomain d N hε T in 𝓝 q, r.1 ∈ e.source :=
    inclusion.continuousAt.preimage_mem_nhds (e.open_source.mem_nhds source)
  have same : alexanderFiniteWindowEvaluation hd hε T s time =ᶠ[𝓝 q]
      (fun r => e r.1) := by
    filter_upwards [nearby] with r member
    exact alexanderFiniteWindowEvaluation_eq_of_originalIntervalTransition hd hε T s time physical r member
  exact localContinuous.congr_of_eventuallyEq same

/-- Every open subset of the FULL window domain has open actual
finite-time image. The proof uses genuine local partial-map images and
their proved physical agreement with the same evaluation. -/
theorem isOpenMap_alexanderFiniteWindowEvaluation
    {d N : ℕ} {ε : ℝ} (hd : 2 ≤ d) (hε : 0 < ε)
    (T : ℝ≥0) (s : ℝ) (time : s ∈ Icc (-(T : ℝ)) (T : ℝ)) :
    IsOpenMap (alexanderFiniteWindowEvaluation (N := N) hd hε T s time) := by
  intro W openW
  apply isOpen_iff_mem_nhds.mpr
  rintro _y ⟨q, inW, rfl⟩
  obtain ⟨e, source, _domain, physical, _smooth, _volume, _core⟩ :=
    exists_alexanderFiniteWindow_localDiffeomorphism hd hε T s time q.1 q.property
  let A := (Subtype.val : alexanderOrdinaryFiniteWindowDomain d N hε T →
    AlexanderCollisionQuotient d N ε hε) '' W
  have openA : IsOpen A :=
    (isOpen_alexanderOrdinaryFiniteWindowDomain hε T).isOpenEmbedding_subtypeVal.isOpenMap W openW
  have openImage : IsOpen (e '' (A ∩ e.source)) :=
    e.isOpen_image_of_subset_source (openA.inter e.open_source) (fun _ member => member.2)
  have observed : alexanderFiniteWindowEvaluation hd hε T s time q ∈ e '' (A ∩ e.source) :=
    ⟨q.1, ⟨⟨q, inW, rfl⟩, source⟩,
      (alexanderFiniteWindowEvaluation_eq_of_originalIntervalTransition hd hε T s time physical q source).symm⟩
  have imageSubset : e '' (A ∩ e.source) ⊆ alexanderFiniteWindowEvaluation hd hε T s time '' W := by
    rintro _y ⟨_x, ⟨⟨r, inW', rfl⟩, member⟩, rfl⟩
    exact ⟨r, inW',
      alexanderFiniteWindowEvaluation_eq_of_originalIntervalTransition hd hε T s time physical r member⟩
  exact Filter.mem_of_superset (openImage.mem_nhds observed) imageSubset

/-- The whole actual finite-window shift is an open embedding, with
injectivity supplied by actual inverse original uniqueness. -/
theorem isOpenEmbedding_alexanderFiniteWindowEvaluation
    {d N : ℕ} {ε : ℝ} (hd : 2 ≤ d) (hε : 0 < ε)
    (T : ℝ≥0) (s : ℝ) (time : s ∈ Icc (-(T : ℝ)) (T : ℝ)) :
    IsOpenEmbedding (alexanderFiniteWindowEvaluation (N := N) hd hε T s time) :=
  IsOpenEmbedding.of_continuous_injective_isOpenMap
    (continuous_alexanderFiniteWindowEvaluation hd hε T s time)
    (injective_alexanderFiniteWindowEvaluation hd hε T s time)
    (isOpenMap_alexanderFiniteWindowEvaluation hd hε T s time)

end Boltzmann.HardSphere
