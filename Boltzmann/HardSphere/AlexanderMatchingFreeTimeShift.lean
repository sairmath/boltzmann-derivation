module

public import Boltzmann.HardSphere.AlexanderOneCollisionBoundaryAlgebra
public import Boltzmann.HardSphere.AlexanderMatchingOpenEmbedding

/-!
# Real time translation of the actual matching candidate

The initial anchor is freely transported, not evolved through collisions.
For each genuinely incoming selected pair, its literal smaller root is
translated by the opposite real offset and its oriented normal is unchanged.
This is proved from its actual contact, not from a root-order or uniqueness
certificate. The piecewise candidate consequently translates on the entire
real clock, retaining the incoming value at the root.

The matching identity is coordinatewise: each used label belongs to its
unique physical edge and every unused label has one free flight. The final
quotient statement keeps both genuine matching-domain memberships and the
closed original observation window. No preservation of those domains under
arbitrary time shifts or global physical continuation is claimed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace Boltzmann.HardSphere

open Set
open Boltzmann.Kinetic
open scoped Topology

private theorem freeTransport_configuration_add {d N : ℕ}
    (s t : ℝ) (Z : Boltzmann.Configuration d N) :
    configurationFreeTransport t (configurationFreeTransport s Z) =
      configurationFreeTransport (s + t) Z := by
  funext k
  change freeTransport t (freeTransport s (Z k)) = freeTransport (s + t) (Z k)
  rw [← freeTransport_add, add_comm t s]

/-- Actual nondegenerate incoming contact determines the freely shifted
root and the same oriented normal for every real offset, even if the
shifted root is zero or negative. No shifted positive-root domain is assumed. -/
theorem oneCollision_root_normal_configurationFreeTransport
    {d N : ℕ} {ε T : ℝ} (hε : 0 < ε) (i j : Fin N)
    (Z : Boltzmann.Configuration d N)
    (domain : Z ∈ oneCollisionDomain ε T i j) (s : ℝ) :
    oneCollisionTime ε i j (configurationFreeTransport s Z) =
        oneCollisionTime ε i j Z - s ∧
      oneCollisionNormal ε i j (configurationFreeTransport s Z) =
        oneCollisionNormal ε i j Z := by
  have selected := oneCollisionDomain_precollisional hε i j Z domain
  have transported (k : Fin N) :
      freeTransport (oneCollisionTime ε i j Z - s)
          (configurationFreeTransport s Z k) =
        freeTransport (oneCollisionTime ε i j Z) (Z k) := by
    change freeTransport (oneCollisionTime ε i j Z - s) (freeTransport s (Z k)) = _
    rw [← freeTransport_add, sub_add_cancel]
  have contact : ContactAtNormal ε
      (freeTransport (oneCollisionTime ε i j Z - s)
        (configurationFreeTransport s Z i)).1
      (freeTransport (oneCollisionTime ε i j Z - s)
        (configurationFreeTransport s Z j)).1 (oneCollisionNormal ε i j Z) := by
    simpa only [transported i, transported j, Boltzmann.position] using selected.1.1
  have incoming : collisionCoefficient (configurationFreeTransport s Z i).2
      (configurationFreeTransport s Z j).2 (oneCollisionNormal ε i j Z) < 0 :=
    selected.2
  have raw := oneCollision_rawData_of_strictContact hε
    (configurationFreeTransport s Z) i j (oneCollisionNormal ε i j Z) contact incoming
  exact ⟨raw.1, raw.2.1⟩

/-- Freely translating a genuine one-pair anchor translates the actual
piecewise real-time candidate, including its incoming root value. The
formula is algebraic on all real observation times and real offsets. -/
theorem oneCollisionRealCandidate_configurationFreeTransport
    {d N : ℕ} {ε T : ℝ} (hε : 0 < ε) (i j : Fin N)
    (Z : Boltzmann.Configuration d N)
    (domain : Z ∈ oneCollisionDomain ε T i j) (s t : ℝ) :
    oneCollisionRealCandidate ε i j (configurationFreeTransport s Z) t =
      oneCollisionRealCandidate ε i j Z (s + t) := by
  obtain ⟨time, normal⟩ :=
    oneCollision_root_normal_configurationFreeTransport hε i j Z domain s
  have hit : configurationFreeTransport (oneCollisionTime ε i j Z - s)
      (configurationFreeTransport s Z) =
      configurationFreeTransport (oneCollisionTime ε i j Z) Z := by
    rw [freeTransport_configuration_add]
    congr 1
    ring
  have post : oneCollisionRealCandidatePostState ε i j (configurationFreeTransport s Z) =
      oneCollisionRealCandidatePostState ε i j Z := by
    simp only [oneCollisionRealCandidatePostState, time, normal, hit]
  by_cases before : s + t ≤ oneCollisionTime ε i j Z
  · have shifted : t ≤ oneCollisionTime ε i j (configurationFreeTransport s Z) := by
      rw [time]
      linarith
    rw [oneCollisionRealCandidate_eq_incoming ε i j _ shifted,
      oneCollisionRealCandidate_eq_incoming ε i j _ before,
      freeTransport_configuration_add]
  · have after : oneCollisionTime ε i j Z < s + t := lt_of_not_ge before
    have shifted : oneCollisionTime ε i j (configurationFreeTransport s Z) < t := by
      rw [time]
      linarith
    rw [oneCollisionRealCandidate_eq_outgoing ε i j _ shifted,
      oneCollisionRealCandidate_eq_outgoing ε i j _ after, time, post]
    congr 1
    ring

/-- Time translation for the actual finite matching, using each selected
pair's own genuine incoming root. Disjoint simultaneous roots need no
ordering, and unused particles remain on one common-clock free flight. -/
theorem matchingRealCandidate_configurationFreeTransport
    {d N m : ℕ} {ε T : ℝ} (hε : 0 < ε)
    (M : CollisionLabelMatching N m) (Z : Boltzmann.Configuration d N)
    (domains : ∀ e, Z ∈ oneCollisionDomain ε T (M.left e) (M.right e)) (s t : ℝ) :
    matchingRealCandidate ε M (configurationFreeTransport s Z) t =
      matchingRealCandidate ε M Z (s + t) := by
  funext k
  by_cases used : ∃ e, M.Contains e k
  · obtain ⟨e, contains⟩ := used
    rw [matchingRealCandidate_apply_of_contains ε M _ t e k contains,
      matchingRealCandidate_apply_of_contains ε M Z (s + t) e k contains]
    exact congrArg (fun X : Boltzmann.Configuration d N => X k)
      (oneCollisionRealCandidate_configurationFreeTransport hε
        (M.left e) (M.right e) Z (domains e) s t)
  · have unused := not_exists.mp used
    rw [matchingRealCandidate_apply_unused ε M _ t k unused,
      matchingRealCandidate_apply_unused ε M Z (s + t) k unused]
    exact congrArg (fun X : Boltzmann.Configuration d N => X k)
      (freeTransport_configuration_add s t Z)

/-- The centered quotient value at a freely shifted physical anchor is
the actual earlier anchor's shifted-time value. Both full matching-domain
memberships and the closed observation interval are retained explicitly. -/
theorem matchingCenteredQuotientEvaluation_configurationFreeTransport
    {d N m : ℕ} {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (M : CollisionLabelMatching N m)
    (W : matchingChronologyDomain (d := d) ε (2 * δ) M) (s : ℝ)
    (shiftedDomain : configurationFreeTransport s W.1 ∈ matchingChronologyDomain ε (2 * δ) M)
    (window : s + δ ∈ Icc (0 : ℝ) (2 * δ)) :
    matchingCenteredQuotientEvaluation hε hδ M
        ⟨configurationFreeTransport s W.1, shiftedDomain⟩ =
      matchingCollisionQuotientAt hε M W ⟨s + δ, window⟩ := by
  apply congrArg (alexanderCollisionQuotientMk hε)
  apply Subtype.ext
  apply Subtype.ext
  exact matchingRealCandidate_configurationFreeTransport hε M W.1 W.property.2.2.1 s δ

/-- Every actual matching anchor has an ambient open neighborhood and
a uniform positive real-time radius on which free anchor shifts stay in
the same genuine chronology domain and the shifted observation stays in
the original closed window. This follows from actual domain openness and
joint free-transport continuity; no continuation certificate is assumed. -/
theorem exists_matchingFreeTimeShift_neighborhood
    {d N m : ℕ} {ε δ : ℝ} (hδ : 0 < δ)
    (M : CollisionLabelMatching N m)
    (W : matchingChronologyDomain (d := d) ε (2 * δ) M) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∃ V : Set (Boltzmann.Configuration d N),
      IsOpen V ∧ W.1 ∈ V ∧ V ⊆ matchingChronologyDomain ε (2 * δ) M ∧
      ∀ s ∈ Ioo (-ρ) ρ, ∀ Z ∈ V,
        configurationFreeTransport s Z ∈ matchingChronologyDomain ε (2 * δ) M ∧
          s + δ ∈ Icc (0 : ℝ) (2 * δ) := by
  have joint : Continuous (fun p : ℝ × Boltzmann.Configuration d N =>
      configurationFreeTransport p.1 p.2) := by
    apply continuous_pi
    intro k
    have coordinate : Continuous
        (fun p : ℝ × Boltzmann.Configuration d N => p.2 k) :=
      (continuous_apply k).comp continuous_snd
    change Continuous (fun p : ℝ × Boltzmann.Configuration d N =>
      ((p.2 k).1 + p.1 • (p.2 k).2, (p.2 k).2))
    exact (coordinate.fst.add (continuous_fst.smul coordinate.snd)).prodMk coordinate.snd
  have zero : configurationFreeTransport (0 : ℝ) W.1 = W.1 := by
    funext k
    exact freeTransport_zero (W.1 k)
  have base : configurationFreeTransport (0 : ℝ) W.1 ∈
      matchingChronologyDomain ε (2 * δ) M := by
    rw [zero]
    exact W.property
  have neighborhood : {p : ℝ × Boltzmann.Configuration d N |
      configurationFreeTransport p.1 p.2 ∈ matchingChronologyDomain ε (2 * δ) M} ∈
      𝓝 (0, W.1) :=
    ((isOpen_matchingChronologyDomain ε (2 * δ) M).preimage
      (f := fun p : ℝ × Boltzmann.Configuration d N =>
        configurationFreeTransport p.1 p.2) joint).mem_nhds
      (x := ((0 : ℝ), W.1)) base
  obtain ⟨A, nearA, B, nearB, product⟩ := mem_nhds_prod_iff.mp neighborhood
  obtain ⟨η, positive, ballSubset⟩ := Metric.mem_nhds_iff.mp nearA
  obtain ⟨V, subset, openV, member⟩ := mem_nhds_iff.mp nearB
  refine ⟨min η δ, lt_min positive hδ,
    V ∩ matchingChronologyDomain ε (2 * δ) M,
    openV.inter (isOpen_matchingChronologyDomain ε (2 * δ) M),
    ⟨member, W.property⟩, fun _ point => point.2, ?_⟩
  intro s time Z anchor
  have distance : dist s 0 < η := by
    rw [Real.dist_eq, sub_zero]
    apply abs_lt.mpr
    exact ⟨lt_of_le_of_lt (neg_le_neg (min_le_left η δ)) time.1,
      time.2.trans_le (min_le_left η δ)⟩
  have inProduct : (s, Z) ∈ A ×ˢ B :=
    ⟨ballSubset (Metric.mem_ball.mpr distance), subset anchor.1⟩
  have shifted : configurationFreeTransport s Z ∈ matchingChronologyDomain ε (2 * δ) M :=
    @product (s, Z) inProduct
  refine ⟨shifted, ?_⟩
  have radius : min η δ ≤ δ := min_le_right η δ
  constructor <;> linarith only [time.1, time.2, radius]

end Boltzmann.HardSphere
