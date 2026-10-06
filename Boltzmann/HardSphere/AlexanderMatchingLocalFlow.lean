module

public import Boltzmann.HardSphere.AlexanderMatchingFreeTimeShift
public import Boltzmann.HardSphere.AlexanderMatchingSmoothAtlas
public import Boltzmann.HardSphere.AlexanderOriginalZeroChart
public import Boltzmann.HardSphere.AlexanderInvariantQuotientLocalMatching
public import Mathlib.Geometry.Manifold.ContMDiff.Atlas
public import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

/-!
# Actual local chart-conjugated free-time flow

The maps below use the existing ordinary collision quotient, its actual
matching charts, and the literal invertible free shear on initial anchors.
Their source and target retain both genuine chart-domain tests. Free time
translation identifies their values with actual matching trajectory values
only on the separately displayed closed observation window. This is not a
claim that free transport of a current colliding state is physical evolution.

The local maps are actual partial homeomorphisms. Smoothness uses the proved
matching atlas, not a supplied chart-compatibility premise. The physical
agreement with the existing invariant action is proved on its unchanged
carrier; no global realization is assumed for every ordinary representative.
Volume preservation and openness of the full finite-window existence domain
are separate conclusions not asserted in this module.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace Boltzmann.HardSphere

open Set Topology
open Boltzmann.Kinetic

/-- Literal free transport of all actual labeled coordinates, with the
negative real clock as its genuine continuous inverse. -/
def configurationFreeTransportHomeomorph (d N : ℕ) (t : ℝ) :
    Boltzmann.Configuration d N ≃ₜ Boltzmann.Configuration d N where
  toEquiv := Equiv.piCongrRight fun _ : Fin N => freeTransportEquiv (d := d) t
  continuous_toFun := (configurationFreeTransportContinuousLinearMap d N t).continuous
  continuous_invFun := (configurationFreeTransportContinuousLinearMap d N (-t)).continuous

/-- The displayed homeomorphism is exactly the existing physical free
shear, not an abstract map sharing only its derivative or volume law. -/
theorem configurationFreeTransportHomeomorph_apply {d N : ℕ}
    (t : ℝ) (Z : Boltzmann.Configuration d N) :
    configurationFreeTransportHomeomorph d N t Z = configurationFreeTransport t Z := rfl

/-- The inverse free shear keeps the exact negative real clock. -/
theorem configurationFreeTransportHomeomorph_symm_apply {d N : ℕ}
    (t : ℝ) (Z : Boltzmann.Configuration d N) :
    (configurationFreeTransportHomeomorph d N t).symm Z =
      configurationFreeTransport (-t) Z := rfl

/-- An actual partial homeomorphism obtained by shifting the initial
anchor inside the same genuine matching chart. Its off-source values are
only the total extensions of the underlying partial maps. -/
def matchingLocalFlow {d N m : ℕ} {ε δ : ℝ}
    (hε : 0 < ε) (hδ : 0 < δ) (M : CollisionLabelMatching N m)
    (witness : matchingChronologyDomain (d := d) ε (2 * δ) M) (s : ℝ) :
    OpenPartialHomeomorph (AlexanderCollisionQuotient d N ε hε)
      (AlexanderCollisionQuotient d N ε hε) :=
  let chart := matchingTopologicalChart hε hδ M witness
  (chart.trans (configurationFreeTransportHomeomorph d N s).toOpenPartialHomeomorph).trans
    chart.symm

/-- The exact source tests both the original chart point and its freely
shifted anchor in the real chronology domain. No orbit certificate is a test. -/
theorem mem_matchingLocalFlow_source_iff {d N m : ℕ} {ε δ : ℝ}
    (hε : 0 < ε) (hδ : 0 < δ) (M : CollisionLabelMatching N m)
    (witness : matchingChronologyDomain (d := d) ε (2 * δ) M) (s : ℝ)
    (q : AlexanderCollisionQuotient d N ε hε) :
    q ∈ (matchingLocalFlow hε hδ M witness s).source ↔
      q ∈ (matchingTopologicalChart hε hδ M witness).source ∧
        configurationFreeTransport s (matchingTopologicalChart hε hδ M witness q) ∈
          matchingChronologyDomain ε (2 * δ) M := by
  simp only [matchingLocalFlow, OpenPartialHomeomorph.trans_source,
    OpenPartialHomeomorph.trans_apply, Homeomorph.toOpenPartialHomeomorph_source,
    OpenPartialHomeomorph.symm_source, matchingTopologicalChart_target,
    mem_inter_iff, mem_preimage, mem_univ, and_true]
  rfl

/-- The actual target tests the negative free shift of its own anchor,
retaining the same full chart source and the genuine chronology domain. -/
theorem mem_matchingLocalFlow_target_iff {d N m : ℕ} {ε δ : ℝ}
    (hε : 0 < ε) (hδ : 0 < δ) (M : CollisionLabelMatching N m)
    (witness : matchingChronologyDomain (d := d) ε (2 * δ) M) (s : ℝ)
    (q : AlexanderCollisionQuotient d N ε hε) :
    q ∈ (matchingLocalFlow hε hδ M witness s).target ↔
      q ∈ (matchingTopologicalChart hε hδ M witness).source ∧
        configurationFreeTransport (-s) (matchingTopologicalChart hε hδ M witness q) ∈
          matchingChronologyDomain ε (2 * δ) M := by
  simp only [matchingLocalFlow, OpenPartialHomeomorph.trans_target,
    OpenPartialHomeomorph.symm_target, OpenPartialHomeomorph.symm_symm,
    Homeomorph.toOpenPartialHomeomorph_target, mem_inter_iff, mem_preimage,
    mem_univ, true_and, matchingTopologicalChart_target]
  rfl

/-- The inverse partial map has the literal negative-clock formula on
its total function. Its genuine inverse domain is the separately displayed
target, not an assertion of physical realization of off-domain values. -/
theorem matchingLocalFlow_symm_apply {d N m : ℕ} {ε δ : ℝ}
    (hε : 0 < ε) (hδ : 0 < δ) (M : CollisionLabelMatching N m)
    (witness : matchingChronologyDomain (d := d) ε (2 * δ) M) (s : ℝ)
    (q : AlexanderCollisionQuotient d N ε hε) :
    (matchingLocalFlow hε hδ M witness s).symm q =
      matchingLocalFlow hε hδ M witness (-s) q := rfl

/-- At a genuine anchor, the local map is precisely the matching
trajectory's shifted observation, including an incoming collision value.
Both full chronology memberships and the actual closed clock are explicit. -/
theorem matchingLocalFlow_apply_center {d N m : ℕ} {ε δ : ℝ}
    (hε : 0 < ε) (hδ : 0 < δ) (M : CollisionLabelMatching N m)
    (witness W : matchingChronologyDomain (d := d) ε (2 * δ) M) (s : ℝ)
    (shifted : configurationFreeTransport s W.1 ∈ matchingChronologyDomain ε (2 * δ) M)
    (window : s + δ ∈ Icc (0 : ℝ) (2 * δ)) :
    matchingLocalFlow hε hδ M witness s (matchingCenteredQuotientEvaluation hε hδ M W) =
      matchingCollisionQuotientAt hε M W ⟨s + δ, window⟩ := by
  change (matchingTopologicalChart hε hδ M witness).symm
    (configurationFreeTransport s (matchingTopologicalChart hε hδ M witness
      (matchingCenteredQuotientEvaluation hε hδ M W))) = _
  rw [matchingTopologicalChart_apply_center]
  rw [matchingTopologicalChart_symm_apply hε hδ M witness
    ⟨configurationFreeTransport s W.1, shifted⟩]
  exact matchingCenteredQuotientEvaluation_configurationFreeTransport hε hδ M W s shifted window

/-- On the actual invariant quotient image the local partial map agrees
with the already constructed physical real-time action. Actual matching
comparison supplies the trajectory identity, not an assumed conjugacy. -/
theorem matchingLocalFlow_eq_invariantAction {d N m : ℕ} {ε δ : ℝ}
    (hε : 0 < ε) (hδ : 0 < δ) (M : CollisionLabelMatching N m)
    (witness W : matchingChronologyDomain (d := d) ε (2 * δ) M) (s : ℝ)
    (shifted : configurationFreeTransport s W.1 ∈ matchingChronologyDomain ε (2 * δ) M)
    (time : s ∈ Icc (-δ) δ)
    (q : alexanderOriginalInvariantQuotientCarrier d N hε)
    (center : matchingCenteredQuotientEvaluation hε hδ M W = q.1) :
    matchingLocalFlow hε hδ M witness s q.1 =
      (alexanderInvariantQuotientRealTimeEquiv hε s q : AlexanderCollisionQuotient d N ε hε) := by
  have window : s + δ ∈ Icc (0 : ℝ) (2 * δ) := by
    constructor <;> linarith only [time.1, time.2]
  rw [← center, matchingLocalFlow_apply_center hε hδ M witness W s shifted window]
  have physical := coe_alexanderInvariantQuotientRealTimeEquiv_eq_matching_centered
    hε hδ M W q center s time
  simpa only [add_comm δ s] using physical.symm

/-- Every actual centered chart point has an open neighborhood and a
uniform positive two-sided real-time radius contained in these genuine
local-flow sources. The closed physical observation range is proved at
the same time from the actual anchor-domain neighborhood. -/
theorem exists_matchingLocalFlow_neighborhood {d N m : ℕ} {ε δ : ℝ}
    (hε : 0 < ε) (hδ : 0 < δ) (M : CollisionLabelMatching N m)
    (witness W : matchingChronologyDomain (d := d) ε (2 * δ) M) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∃ U : Set (AlexanderCollisionQuotient d N ε hε),
      IsOpen U ∧ matchingCenteredQuotientEvaluation hε hδ M W ∈ U ∧
      U ⊆ (matchingTopologicalChart hε hδ M witness).source ∧
      ∀ s ∈ Ioo (-ρ) ρ, ∀ q ∈ U,
        q ∈ (matchingLocalFlow hε hδ M witness s).source ∧ s ∈ Icc (-δ) δ := by
  obtain ⟨ρ, positive, V, openV, contains, _domain, shifts⟩ :=
    exists_matchingFreeTimeShift_neighborhood hδ M W
  let chart := matchingTopologicalChart hε hδ M witness
  have centerSource : matchingCenteredQuotientEvaluation hε hδ M W ∈ chart.source := by
    rw [show chart = matchingTopologicalChart hε hδ M witness from rfl,
      matchingTopologicalChart_source]
    exact ⟨W, rfl⟩
  refine ⟨ρ, positive, chart.source ∩ chart ⁻¹' V,
    chart.isOpen_inter_preimage openV, ⟨centerSource, ?_⟩,
    fun _ member => member.1, ?_⟩
  · change matchingTopologicalChart hε hδ M witness
      (matchingCenteredQuotientEvaluation hε hδ M W) ∈ V
    rw [matchingTopologicalChart_apply_center]
    exact contains
  · intro s time q member
    obtain ⟨shifted, window⟩ := shifts s time (chart q) member.2
    refine ⟨(mem_matchingLocalFlow_source_iff hε hδ M witness s q).mpr
      ⟨member.1, shifted⟩, ?_⟩
    constructor <;> linarith only [window.1, window.2]

/-- The actual local map is differentiable on precisely its open source
for the already proved matching manifold structure. The proof composes
the genuine chart, literal free linear shear, and genuine inverse chart. -/
theorem contMDiffOn_matchingLocalFlow {d N m : ℕ} {ε δ : ℝ}
    (hε : 0 < ε) (hδ : 0 < δ) (M : CollisionLabelMatching N m)
    (witness : matchingChronologyDomain (d := d) ε (2 * δ) M) (s : ℝ) :
    letI : ChartedSpace (Boltzmann.Configuration d N)
      (AlexanderCollisionQuotient d N ε hε) := alexanderMatchingChartedSpace hε
    ContMDiffOn (modelWithCornersSelf ℝ (Boltzmann.Configuration d N))
      (modelWithCornersSelf ℝ (Boltzmann.Configuration d N)) ⊤
      (matchingLocalFlow hε hδ M witness s) (matchingLocalFlow hε hδ M witness s).source := by
  letI : ChartedSpace (Boltzmann.Configuration d N)
      (AlexanderCollisionQuotient d N ε hε) := alexanderMatchingChartedSpace hε
  letI : IsManifold (modelWithCornersSelf ℝ (Boltzmann.Configuration d N)) ⊤
      (AlexanderCollisionQuotient d N ε hε) := isManifold_alexanderMatchingChartedSpace hε
  let chart := matchingTopologicalChart hε hδ M witness
  have actual : chart ∈ atlas (Boltzmann.Configuration d N)
      (AlexanderCollisionQuotient d N ε hε) := ⟨m, M, δ, hδ, witness, rfl⟩
  have maximal := IsManifold.subset_maximalAtlas
    (I := modelWithCornersSelf ℝ (Boltzmann.Configuration d N)) (n := ⊤) actual
  intro q member
  obtain ⟨source, shifted⟩ := (mem_matchingLocalFlow_source_iff hε hδ M witness s q).mp member
  have inTarget : configurationFreeTransport s (chart q) ∈ chart.target := by
    rw [show chart = matchingTopologicalChart hε hδ M witness from rfl,
      matchingTopologicalChart_target]
    exact shifted
  have smoothChart := contMDiffAt_of_mem_maximalAtlas maximal source
  have smoothFree : ContMDiffAt (modelWithCornersSelf ℝ (Boltzmann.Configuration d N))
      (modelWithCornersSelf ℝ (Boltzmann.Configuration d N)) ⊤
      (configurationFreeTransport s) (chart q) :=
    (configurationFreeTransportContinuousLinearMap d N s).contDiff.contMDiff.contMDiffAt
  have smoothInverse := contMDiffAt_symm_of_mem_maximalAtlas maximal inTarget
  exact (smoothInverse.comp q (smoothFree.comp q smoothChart)).contMDiffWithinAt

/-- Negative time is smooth on the actual target, so the displayed
partial homeomorphism is a genuine local diffeomorphism, not just a
forward smooth map. No inverse-derivative premise is accepted. -/
theorem contMDiffOn_matchingLocalFlow_symm {d N m : ℕ} {ε δ : ℝ}
    (hε : 0 < ε) (hδ : 0 < δ) (M : CollisionLabelMatching N m)
    (witness : matchingChronologyDomain (d := d) ε (2 * δ) M) (s : ℝ) :
    letI : ChartedSpace (Boltzmann.Configuration d N)
      (AlexanderCollisionQuotient d N ε hε) := alexanderMatchingChartedSpace hε
    ContMDiffOn (modelWithCornersSelf ℝ (Boltzmann.Configuration d N))
      (modelWithCornersSelf ℝ (Boltzmann.Configuration d N)) ⊤
      (matchingLocalFlow hε hδ M witness s).symm (matchingLocalFlow hε hδ M witness s).target := by
  letI : ChartedSpace (Boltzmann.Configuration d N)
      (AlexanderCollisionQuotient d N ε hε) := alexanderMatchingChartedSpace hε
  have domain : (matchingLocalFlow hε hδ M witness s).target =
      (matchingLocalFlow hε hδ M witness (-s)).source := by
    ext q
    rw [mem_matchingLocalFlow_target_iff, mem_matchingLocalFlow_source_iff]
  have same : ((matchingLocalFlow hε hδ M witness s).symm :
      AlexanderCollisionQuotient d N ε hε → AlexanderCollisionQuotient d N ε hε) =
      matchingLocalFlow hε hδ M witness (-s) := by
    funext q
    exact matchingLocalFlow_symm_apply hε hδ M witness s q
  rw [same, domain]
  exact contMDiffOn_matchingLocalFlow hε hδ M witness (-s)

end Boltzmann.HardSphere
