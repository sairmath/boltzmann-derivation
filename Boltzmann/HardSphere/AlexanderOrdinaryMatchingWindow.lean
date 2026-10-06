module

public import Boltzmann.HardSphere.AlexanderActiveContactEnumeration
public import Boltzmann.HardSphere.AlexanderMatchingChronologyDomain
public import Boltzmann.HardSphere.AlexanderOrdinaryIncomingNormalForm

/-!
# Covering ordinary incoming states by genuine matching windows

The active unordered pairs are enumerated from the actual matching law.
For an all-strict-incoming state, backward free transport by any positive
offset places every selected pair's genuine smaller root at exactly that
offset, with its original oriented contact normal. The matching candidate
takes the full supplied incoming state at their common root.

To select a physical window, center the actual unit-offset candidate at
its genuine root one. Its positions are continuous by the existing
positive-root-domain theorem. Exact common-clock covariance identifies
these positions with every other positive-offset candidate; continuity
is never asserted at an excluded zero-root domain point. Finite strict
separation of the nonselected pairs gives one compact centered window.
The exported candidate keeps its literal clock and horizon `2 * δ`.

Empty matching and tied disjoint contacts are retained. The final quotient
statement uses the genuine incoming normal form and canonical projection.
This is window coverage, not an open-image, homeomorphism, atlas, global
existence or initial-data-continuity theorem.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace Boltzmann.HardSphere

open Filter Set
open Boltzmann.Kinetic
open scoped Topology

private theorem freeTransport_backwardAnchor {d N : ℕ}
    (z : Boltzmann.Configuration d N) (δ t : ℝ) :
    configurationFreeTransport t (configurationFreeTransport (-δ) z) =
      configurationFreeTransport (t - δ) z := by
  funext k
  change freeTransport t (freeTransport (-δ) (z k)) = freeTransport (t - δ) (z k)
  rw [← freeTransport_add, sub_eq_add_neg]

private theorem freeTransport_backwardAnchor_center {d N : ℕ}
    (z : Boltzmann.Configuration d N) (δ : ℝ) :
    configurationFreeTransport δ (configurationFreeTransport (-δ) z) = z := by
  rw [freeTransport_backwardAnchor, sub_self]
  funext k
  exact freeTransport_zero (z k)

private theorem backwardAnchor_pairData
    {d N : ℕ} {ε δ : ℝ} (hε : 0 < ε) (z : Boltzmann.Configuration d N)
    (i j : Fin N) (ω : Boltzmann.Velocity d)
    (contact : ContactAtNormal ε (z i).1 (z j).1 ω)
    (incoming : collisionCoefficient (z i).2 (z j).2 ω < 0)
    (hδ : 0 < δ) :
    oneCollisionTime ε i j (configurationFreeTransport (-δ) z) = δ ∧
      oneCollisionNormal ε i j (configurationFreeTransport (-δ) z) = ω ∧
      configurationFreeTransport (-δ) z ∈ oneCollisionDomain ε (2 * δ) i j := by
  have transportedContact : ContactAtNormal ε
      (freeTransport δ (configurationFreeTransport (-δ) z i)).1
      (freeTransport δ (configurationFreeTransport (-δ) z j)).1 ω := by
    change ContactAtNormal ε
      (configurationFreeTransport δ (configurationFreeTransport (-δ) z) i).1
      (configurationFreeTransport δ (configurationFreeTransport (-δ) z) j).1 ω
    simpa only [freeTransport_backwardAnchor_center] using contact
  exact oneCollision_data_of_strictContact hε (configurationFreeTransport (-δ) z)
    i j ω transportedContact incoming hδ (by linarith)

private theorem activeEdge_of_exact_carrier
    {d N m : ℕ} {ε : ℝ} {z : Boltzmann.Configuration d N}
    (M : CollisionLabelMatching N m)
    (carrier : ∀ i j : Fin N, M.Selected i j ↔ ActiveContact ε z i j)
    (e : Fin m) : ActiveContact ε z (M.left e) (M.right e) := by
  apply (carrier (M.left e) (M.right e)).mp
  exact (M.selected_iff_exists_edge _ _).mpr ⟨e, Or.inl ⟨rfl, rfl⟩⟩

/-- A genuine common backward free offset puts every actual incoming
matching edge at the exact smaller root `δ`, with its original oriented
normal and positive-root domain of horizon `2 * δ`. The carrier is the
literal unordered active-contact relation, not an event-count surrogate. -/
theorem matchingIncomingAnchor_rootData
    {d N m : ℕ} {ε δ : ℝ} (hε : 0 < ε)
    (M : CollisionLabelMatching N m) (z : Boltzmann.Configuration d N)
    (incoming : AllActiveContactsStrictIncoming ε z)
    (carrier : ∀ i j : Fin N, M.Selected i j ↔ ActiveContact ε z i j)
    (hδ : 0 < δ) (e : Fin m) :
    oneCollisionTime ε (M.left e) (M.right e)
        (configurationFreeTransport (-δ) z) = δ ∧
      oneCollisionNormal ε (M.left e) (M.right e)
          (configurationFreeTransport (-δ) z) =
        ε⁻¹ • ((z (M.left e)).1 - (z (M.right e)).1) ∧
      configurationFreeTransport (-δ) z ∈
        oneCollisionDomain ε (2 * δ) (M.left e) (M.right e) := by
  have active := activeEdge_of_exact_carrier M carrier e
  obtain ⟨_distinct, ω, contact⟩ :=
    (activeContact_iff_exists_contactAtNormal hε z (M.left e) (M.right e)).mp active
  have negative : collisionCoefficient (z (M.left e)).2 (z (M.right e)).2 ω < 0 := by
    have scalar := incoming active
    rw [contactNormalVelocityScalar_eq_mul_collisionCoefficient
      z (M.left e) (M.right e) ω contact] at scalar
    by_contra nonnegative
    exact (not_le_of_gt scalar)
      (mul_nonneg hε.le (le_of_not_gt nonnegative))
  obtain ⟨root, normal, domain⟩ :=
    backwardAnchor_pairData hε z (M.left e) (M.right e) ω contact negative hδ
  refine ⟨root, normal.trans ?_, domain⟩
  have separation : (z (M.left e)).1 - (z (M.right e)).1 = ε • ω := contact.1
  rw [separation, smul_smul, inv_mul_cancel₀ hε.ne', one_smul]

private theorem pairCandidate_centered_eq_of_rootData
    {d N : ℕ} {ε δ η : ℝ} (z : Boltzmann.Configuration d N)
    (i j : Fin N) (ω : Boltzmann.Velocity d) (s : ℝ)
    (rootδ : oneCollisionTime ε i j (configurationFreeTransport (-δ) z) = δ)
    (normalδ : oneCollisionNormal ε i j (configurationFreeTransport (-δ) z) = ω)
    (rootη : oneCollisionTime ε i j (configurationFreeTransport (-η) z) = η)
    (normalη : oneCollisionNormal ε i j (configurationFreeTransport (-η) z) = ω) :
    oneCollisionRealCandidate ε i j (configurationFreeTransport (-δ) z) (δ + s) =
      oneCollisionRealCandidate ε i j (configurationFreeTransport (-η) z) (η + s) := by
  by_cases before : s ≤ 0
  · have firstBefore : δ + s ≤ oneCollisionTime ε i j
        (configurationFreeTransport (-δ) z) := by rw [rootδ]; linarith
    have secondBefore : η + s ≤ oneCollisionTime ε i j
        (configurationFreeTransport (-η) z) := by rw [rootη]; linarith
    rw [oneCollisionRealCandidate_eq_incoming ε i j _ firstBefore,
      oneCollisionRealCandidate_eq_incoming ε i j _ secondBefore,
      freeTransport_backwardAnchor, freeTransport_backwardAnchor]
    congr 1
    ring
  · have after : 0 < s := lt_of_not_ge before
    have firstAfter : oneCollisionTime ε i j
        (configurationFreeTransport (-δ) z) < δ + s := by rw [rootδ]; linarith
    have secondAfter : oneCollisionTime ε i j
        (configurationFreeTransport (-η) z) < η + s := by rw [rootη]; linarith
    rw [oneCollisionRealCandidate_eq_outgoing ε i j _ firstAfter,
      oneCollisionRealCandidate_eq_outgoing ε i j _ secondAfter]
    simp only [oneCollisionRealCandidatePostState, rootδ, rootη, normalδ, normalη,
      freeTransport_backwardAnchor_center, add_sub_cancel_left]

/-- The entire incoming configuration is retained at the common actual
root. All tied selected collisions use their incoming branch, and unused
labels have the same single free transport. -/
theorem matchingIncomingAnchor_at_center
    {d N m : ℕ} {ε δ : ℝ} (hε : 0 < ε)
    (M : CollisionLabelMatching N m) (z : Boltzmann.Configuration d N)
    (incoming : AllActiveContactsStrictIncoming ε z)
    (carrier : ∀ i j : Fin N, M.Selected i j ↔ ActiveContact ε z i j)
    (hδ : 0 < δ) :
    matchingRealCandidate ε M (configurationFreeTransport (-δ) z) δ = z := by
  funext k
  by_cases hasEdge : ∃ e, M.Contains e k
  · obtain ⟨e, contains⟩ := hasEdge
    have root := (matchingIncomingAnchor_rootData hε M z incoming carrier hδ e).1
    rw [matchingRealCandidate_apply_of_contains ε M _ δ e k contains,
      oneCollisionRealCandidate_eq_incoming ε (M.left e) (M.right e) _
        (show δ ≤ oneCollisionTime ε (M.left e) (M.right e)
          (configurationFreeTransport (-δ) z) by rw [root]),
      freeTransport_backwardAnchor_center]
  · rw [matchingRealCandidate_apply_unused ε M _ δ k (not_exists.mp hasEdge),
      freeTransport_backwardAnchor_center]

/-- Centering any two positive backward anchors gives exactly the same
full phase path on the common real elapsed clock. This is an algebraic
identity of the literal candidates, including their incoming root values,
not a replacement trajectory-realization premise. -/
theorem matchingIncomingAnchor_centered_eq
    {d N m : ℕ} {ε δ η : ℝ} (hε : 0 < ε)
    (M : CollisionLabelMatching N m) (z : Boltzmann.Configuration d N)
    (incoming : AllActiveContactsStrictIncoming ε z)
    (carrier : ∀ i j : Fin N, M.Selected i j ↔ ActiveContact ε z i j)
    (hδ : 0 < δ) (hη : 0 < η) (s : ℝ) :
    matchingRealCandidate ε M (configurationFreeTransport (-δ) z) (δ + s) =
      matchingRealCandidate ε M (configurationFreeTransport (-η) z) (η + s) := by
  funext k
  by_cases hasEdge : ∃ e, M.Contains e k
  · obtain ⟨e, contains⟩ := hasEdge
    have dataδ := matchingIncomingAnchor_rootData hε M z incoming carrier hδ e
    have dataη := matchingIncomingAnchor_rootData hε M z incoming carrier hη e
    rw [matchingRealCandidate_apply_of_contains ε M _ (δ + s) e k contains,
      matchingRealCandidate_apply_of_contains ε M _ (η + s) e k contains]
    exact congrArg (fun W : Boltzmann.Configuration d N => W k)
      (pairCandidate_centered_eq_of_rootData z (M.left e) (M.right e)
        (ε⁻¹ • ((z (M.left e)).1 - (z (M.right e)).1)) s
        dataδ.1 dataδ.2.1 dataη.1 dataη.2.1)
  · have unused := not_exists.mp hasEdge
    rw [matchingRealCandidate_apply_unused ε M _ (δ + s) k unused,
      matchingRealCandidate_apply_unused ε M _ (η + s) k unused]
    change freeTransport (δ + s) (freeTransport (-δ) (z k)) =
      freeTransport (η + s) (freeTransport (-η) (z k))
    rw [← freeTransport_add, ← freeTransport_add]
    congr 1
    ring

/-- Centered positions are genuinely continuous. The proof uses the
actual unit-offset positive-root domain, never an excluded root-zero
point; it makes no continuity assertion about jumping velocities. -/
theorem continuous_matchingIncomingAnchor_centered_position
    {d N m : ℕ} {ε : ℝ} (hε : 0 < ε)
    (M : CollisionLabelMatching N m) (z : Boltzmann.Configuration d N)
    (incoming : AllActiveContactsStrictIncoming ε z)
    (carrier : ∀ i j : Fin N, M.Selected i j ↔ ActiveContact ε z i j)
    (k : Fin N) :
    Continuous (fun s : ℝ =>
      (matchingRealCandidate ε M (configurationFreeTransport (-1) z) (1 + s) k).1) := by
  have roots : ∀ e, configurationFreeTransport (-1) z ∈
      oneCollisionDomain ε 2 (M.left e) (M.right e) := by
    intro e
    simpa only [mul_one] using
      (matchingIncomingAnchor_rootData hε M z incoming carrier zero_lt_one e).2.2
  exact (continuousOn_matchingRealCandidate_position ε 2 M k).comp_continuous
    (show Continuous (fun s : ℝ => (configurationFreeTransport (-1) z, 1 + s)) by fun_prop)
    (fun _ => ⟨roots, Set.mem_univ _⟩)

private theorem exists_small_matchingIncomingAnchor_domain
    {d N m : ℕ} {ε : ℝ} (hε : 0 < ε)
    (M : CollisionLabelMatching N m) (z : Boltzmann.Configuration d N)
    (nonoverlap : Boltzmann.Nonoverlap ε z)
    (incoming : AllActiveContactsStrictIncoming ε z)
    (carrier : ∀ i j : Fin N, M.Selected i j ↔ ActiveContact ε z i j) :
    ∃ δ : ℝ, 0 < δ ∧ configurationFreeTransport (-δ) z ∈
      matchingChronologyDomain ε (2 * δ) M := by
  have center : matchingRealCandidate ε M (configurationFreeTransport (-1) z) 1 = z :=
    matchingIncomingAnchor_at_center hε M z incoming carrier zero_lt_one
  have onePair : ∀ i j : Fin N, ∀ᶠ s : ℝ in 𝓝 0,
      i ≠ j → ¬ M.Selected i j →
        ε < dist
          (matchingRealCandidate ε M (configurationFreeTransport (-1) z) (1 + s) i).1
          (matchingRealCandidate ε M (configurationFreeTransport (-1) z) (1 + s) j).1 := by
    intro i j
    by_cases distinct : i ≠ j
    · by_cases other : ¬ M.Selected i j
      · have separated := nonoverlap i j distinct
        change ε ≤ dist (z i).1 (z j).1 at separated
        have strict : ε < dist (z i).1 (z j).1 := by
          apply lt_of_le_of_ne separated
          intro contact
          exact other ((carrier i j).mpr ⟨distinct, contact.symm⟩)
        have distance := (continuous_matchingIncomingAnchor_centered_position
          hε M z incoming carrier i).dist
            (continuous_matchingIncomingAnchor_centered_position hε M z incoming carrier j)
        have strictCenter : ε < dist
            (matchingRealCandidate ε M (configurationFreeTransport (-1) z) (1 + 0) i).1
            (matchingRealCandidate ε M (configurationFreeTransport (-1) z) (1 + 0) j).1 := by
          simpa only [add_zero, center] using strict
        exact (distance.continuousAt.eventually_const_lt strictCenter).mono
          (fun _ separated _ _ => separated)
      · exact Filter.Eventually.of_forall fun _ _ notSelected => (other notSelected).elim
    · exact Filter.Eventually.of_forall fun _ notEqual _ => (distinct notEqual).elim
  have allPairs : ∀ᶠ s : ℝ in 𝓝 0, ∀ i j : Fin N,
      i ≠ j → ¬ M.Selected i j →
        ε < dist
          (matchingRealCandidate ε M (configurationFreeTransport (-1) z) (1 + s) i).1
          (matchingRealCandidate ε M (configurationFreeTransport (-1) z) (1 + s) j).1 :=
    Filter.eventually_all.mpr fun i => Filter.eventually_all.mpr (onePair i)
  obtain ⟨r, positive, ball⟩ := Metric.mem_nhds_iff.mp allPairs
  let δ : ℝ := r / 2
  have hδ : 0 < δ := half_pos positive
  refine ⟨δ, hδ, hε, by positivity, ?_, ?_⟩
  · intro e
    exact (matchingIncomingAnchor_rootData hε M z incoming carrier hδ e).2.2
  · intro i j distinct other u hu
    have centeredBound : |u * (2 * δ) - δ| ≤ δ := by
      apply abs_le.mpr
      constructor <;> nlinarith only [hu.1, hu.2, hδ]
    have inside : u * (2 * δ) - δ ∈ Metric.ball (0 : ℝ) r := by
      apply Metric.mem_ball.mpr
      rw [Real.dist_eq, sub_zero]
      exact centeredBound.trans_lt (half_lt_self positive)
    have separated := ball inside i j distinct other
    have actual := matchingIncomingAnchor_centered_eq hε M z incoming carrier
      hδ zero_lt_one (u * (2 * δ) - δ)
    rw [show δ + (u * (2 * δ) - δ) = u * (2 * δ) by ring] at actual
    simpa only [actual] using separated

/-- Every genuine all-strict-incoming ordinary state is the exact common
incoming center of a physical matching window. The active edge carrier,
backward anchor, positive horizon, actual roots and oriented normals are
all explicit. The hypotheses contain no window-realization certificate. -/
theorem exists_matchingWindow_of_strictIncoming
    {d N : ℕ} {ε : ℝ} (hε : 0 < ε)
    (z : AlexanderOrdinaryConfiguration d N ε)
    (incoming : AllActiveContactsStrictIncoming ε z.1.1) :
    ∃ m : ℕ, ∃ M : CollisionLabelMatching N m, ∃ δ : ℝ,
      0 < δ ∧
      (∀ i j : Fin N, M.Selected i j ↔ ActiveContact ε z.1.1 i j) ∧
      configurationFreeTransport (-δ) z.1.1 ∈ matchingChronologyDomain ε (2 * δ) M ∧
      (∀ e, oneCollisionTime ε (M.left e) (M.right e)
            (configurationFreeTransport (-δ) z.1.1) = δ ∧
        oneCollisionNormal ε (M.left e) (M.right e)
            (configurationFreeTransport (-δ) z.1.1) =
          ε⁻¹ • ((z.1.1 (M.left e)).1 - (z.1.1 (M.right e)).1)) ∧
      matchingRealCandidate ε M (configurationFreeTransport (-δ) z.1.1) δ = z.1.1 := by
  obtain ⟨m, M, carrier⟩ :=
    (alexanderOrdinaryCollisionState_iff.mp z.2).1.exists_collisionLabelMatching
  obtain ⟨δ, hδ, domain⟩ :=
    exists_small_matchingIncomingAnchor_domain hε M z.1.1 z.1.2 incoming carrier
  refine ⟨m, M, δ, hδ, carrier, domain, ?_,
    matchingIncomingAnchor_at_center hε M z.1.1 incoming carrier hδ⟩
  intro e
  have data := matchingIncomingAnchor_rootData hε M z.1.1 incoming carrier hδ e
  exact ⟨data.1, data.2.1⟩

/-- Every point of the genuine ordinary quotient has a matching-window
incoming representative. Genuine elastic EqvGen normalization supplies
the representative; window coverage is then constructed above. This is
not a claim that the window image is open or that it is a quotient chart. -/
theorem exists_matchingWindow_of_ordinaryQuotient
    {d N : ℕ} {ε : ℝ} (hε : 0 < ε)
    (q : AlexanderCollisionQuotient d N ε hε) :
    ∃ z : AlexanderOrdinaryConfiguration d N ε,
      AllActiveContactsStrictIncoming ε z.1.1 ∧ alexanderCollisionQuotientMk hε z = q ∧
      ∃ m : ℕ, ∃ M : CollisionLabelMatching N m, ∃ δ : ℝ,
        0 < δ ∧
        (∀ i j : Fin N, M.Selected i j ↔ ActiveContact ε z.1.1 i j) ∧
        configurationFreeTransport (-δ) z.1.1 ∈ matchingChronologyDomain ε (2 * δ) M ∧
        (∀ e, oneCollisionTime ε (M.left e) (M.right e)
              (configurationFreeTransport (-δ) z.1.1) = δ ∧
          oneCollisionNormal ε (M.left e) (M.right e)
              (configurationFreeTransport (-δ) z.1.1) =
            ε⁻¹ • ((z.1.1 (M.left e)).1 - (z.1.1 (M.right e)).1)) ∧
        matchingRealCandidate ε M (configurationFreeTransport (-δ) z.1.1) δ = z.1.1 := by
  obtain ⟨raw, represents⟩ := Quotient.exists_rep q
  obtain ⟨z, related, incoming⟩ := exists_strictIncoming_eqvGen hε raw
  refine ⟨z, incoming, ?_, exists_matchingWindow_of_strictIncoming hε z incoming⟩
  exact ((alexanderCollisionQuotientMk_eq_iff raw z).mpr related).symm.trans represents

end Boltzmann.HardSphere
