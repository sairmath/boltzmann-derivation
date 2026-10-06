module

public import Boltzmann.HardSphere.AlexanderTruncatedHistoryGate
public import Boltzmann.HardSphere.AlexanderExtendedOneChronology
public import Boltzmann.HardSphere.AlexanderOneCollisionVolume

/-!
# Open chronology domains for the computed truncation rule

These are the physical branch domains needed for the truncated half of
Alexander.tex (4). Unlike E-dynamics, the enabled pair set changes at a
collision: the incoming flight is tested against the preceding word and the
outgoing flight against the word with the new event inserted. Disabled
contacts remain transparent and initial overlaps are permitted.

Only the actual local analytic domains and maps are treated here. Recognition
of the complete history-dependent flow and its conull cover are separate;
openness of branch domains alone is not called global measurable selection.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

open Classical

namespace Boltzmann.HardSphere

open Filter Set
open scoped NNReal Topology

/-- Incoming contacts of pairs enabled by the exact preceding collision graph. -/
def alexanderTruncatedEnabledContactLocus {d N : ℕ} (ε : ℝ) (Λ Γ : ℕ)
    (word : List (AlexanderBackwardPair N)) : Set (Boltzmann.Configuration d N) :=
  ⋃ i : Fin N, ⋃ j : Fin N, {Z | ActiveContact ε Z i j ∧
    contactNormalVelocityScalar Z i j ≤ 0 ∧
    AlexanderTruncatedGraphGate (alexanderCollisionWordGraph word) Λ Γ i j}

/-- The non-strict enabled-contact locus is closed for a fixed actual word. -/
theorem isClosed_alexanderTruncatedEnabledContactLocus {d N : ℕ} (ε : ℝ) (Λ Γ : ℕ)
    (word : List (AlexanderBackwardPair N)) :
    IsClosed (alexanderTruncatedEnabledContactLocus (d := d) ε Λ Γ word) := by
  apply isClosed_iUnion_of_finite
  intro i
  apply isClosed_iUnion_of_finite
  intro j
  by_cases enabled : AlexanderTruncatedGraphGate (alexanderCollisionWordGraph word) Λ Γ i j
  · simp only [enabled, and_true]
    exact (isClosed_setOf_activeContact ε i j).inter
      (isClosed_le (continuous_contactNormalVelocityScalar i j) continuous_const)
  · simp only [enabled, and_false, Set.ofPred_false]
    exact isClosed_empty

/-- Compact free-flight test with the full incoming contact convention. -/
def alexanderTruncatedFreeFlightDomain {d N : ℕ} (ε : ℝ) (Λ Γ : ℕ)
    (word : List (AlexanderBackwardPair N)) (T : ℝ≥0) : Set (Boltzmann.Configuration d N) :=
  {Z | ∀ s ∈ Icc (0 : ℝ) (T : ℝ),
    configurationFreeTransport s Z ∉ alexanderTruncatedEnabledContactLocus ε Λ Γ word}

/-- Compactness makes the literal truncated free-flight source open. -/
theorem isOpen_alexanderTruncatedFreeFlightDomain {d N : ℕ} (ε : ℝ) (Λ Γ : ℕ)
    (word : List (AlexanderBackwardPair N)) (T : ℝ≥0) :
    IsOpen (alexanderTruncatedFreeFlightDomain (d := d) ε Λ Γ word T) := by
  have joint : Continuous (fun p : Boltzmann.Configuration d N × ℝ =>
      configurationFreeTransport p.2 p.1) := by
    apply continuous_pi
    intro i
    have particle : Continuous (fun p : Boltzmann.Configuration d N × ℝ => p.1 i) :=
      (continuous_apply i).comp continuous_fst
    exact (particle.fst.add (continuous_snd.smul particle.snd)).prodMk particle.snd
  apply isOpen_iff_mem_nhds.mpr
  intro Z domain
  change ∀ᶠ W in 𝓝 Z, ∀ s ∈ Icc (0 : ℝ) (T : ℝ),
    configurationFreeTransport s W ∉ alexanderTruncatedEnabledContactLocus ε Λ Γ word
  apply isCompact_Icc.eventually_forall_of_forall_eventually
  intro s hs
  exact (joint.continuousAt (x := (Z, s))).preimage_mem_nhds
    ((isClosed_alexanderTruncatedEnabledContactLocus ε Λ Γ word).isOpen_compl.mem_nhds
      (domain s hs))

/-- Other enabled pairs, excluding the selected unordered pair in both orientations. -/
def alexanderTruncatedOtherEnabledContactLocus {d N : ℕ} (ε : ℝ) (Λ Γ : ℕ)
    (word : List (AlexanderBackwardPair N)) (p : AlexanderBackwardPair N) :
    Set (Boltzmann.Configuration d N) :=
  ⋃ i : Fin N, ⋃ j : Fin N, {Z | ActiveContact ε Z i j ∧
    contactNormalVelocityScalar Z i j ≤ 0 ∧
    (AlexanderTruncatedGraphGate (alexanderCollisionWordGraph word) Λ Γ i j ∧
      ¬ ((i = p.1.1 ∧ j = p.1.2) ∨ (i = p.1.2 ∧ j = p.1.1)))}

/-- The excluded-pair locus retains non-strict contact and is closed. -/
theorem isClosed_alexanderTruncatedOtherEnabledContactLocus {d N : ℕ}
    (ε : ℝ) (Λ Γ : ℕ) (word : List (AlexanderBackwardPair N)) (p : AlexanderBackwardPair N) :
    IsClosed (alexanderTruncatedOtherEnabledContactLocus (d := d) ε Λ Γ word p) := by
  apply isClosed_iUnion_of_finite
  intro i
  apply isClosed_iUnion_of_finite
  intro j
  by_cases enabled : AlexanderTruncatedGraphGate (alexanderCollisionWordGraph word) Λ Γ i j ∧
      ¬ ((i = p.1.1 ∧ j = p.1.2) ∨ (i = p.1.2 ∧ j = p.1.1))
  · simp only [enabled, not_false_eq_true, and_true]
    exact (isClosed_setOf_activeContact ε i j).inter
      (isClosed_le (continuous_contactNormalVelocityScalar i j) continuous_const)
  · simp only [enabled, and_false, Set.ofPred_false]
    exact isClosed_empty

/-- The history-sensitive one-collision source: different enabled sets are
tested on the full incoming and outgoing compact flights. -/
def alexanderTruncatedOneCollisionDomain {d N : ℕ} (ε T : ℝ) (Λ Γ : ℕ)
    (word : List (AlexanderBackwardPair N)) (p : AlexanderBackwardPair N) :
    Set (Boltzmann.Configuration d N) :=
  {Z | 0 < ε ∧ 0 < T ∧ Z ∈ oneCollisionDomain ε T p.1.1 p.1.2 ∧
    AlexanderTruncatedGraphGate (alexanderCollisionWordGraph word) Λ Γ p.1.1 p.1.2 ∧
    ∀ u ∈ Icc (0 : ℝ) 1,
      oneCollisionIncomingFlight ε p.1.1 p.1.2 Z u ∉
        alexanderTruncatedOtherEnabledContactLocus ε Λ Γ word p ∧
      oneCollisionOutgoingFlight ε T p.1.1 p.1.2 Z u ∉
        alexanderTruncatedOtherEnabledContactLocus ε Λ Γ (p :: word) p}

/-- Root continuity and compactness prove openness despite the change in
collision history. No semigroup or erasure of past events is used. -/
theorem isOpen_alexanderTruncatedOneCollisionDomain {d N : ℕ} (ε T : ℝ) (Λ Γ : ℕ)
    (word : List (AlexanderBackwardPair N)) (p : AlexanderBackwardPair N) :
    IsOpen (alexanderTruncatedOneCollisionDomain (d := d) ε T Λ Γ word p) := by
  apply isOpen_iff_mem_nhds.mpr
  intro Z domain
  rcases domain with ⟨hε, positive, base, enabled, other⟩
  have uniform : ∀ᶠ W in 𝓝 Z, ∀ u ∈ Icc (0 : ℝ) 1,
      oneCollisionIncomingFlight ε p.1.1 p.1.2 W u ∉
        alexanderTruncatedOtherEnabledContactLocus ε Λ Γ word p ∧
      oneCollisionOutgoingFlight ε T p.1.1 p.1.2 W u ∉
        alexanderTruncatedOtherEnabledContactLocus ε Λ Γ (p :: word) p := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro u hu
    have incoming := continuousAt_oneCollisionIncomingFlight base u
    have outgoing := continuousAt_oneCollisionOutgoingFlight (ne_of_lt p.2) base u
    have first : ∀ᶠ q : Boltzmann.Configuration d N × ℝ in 𝓝 (Z, u),
        oneCollisionIncomingFlight ε p.1.1 p.1.2 q.1 q.2 ∉
          alexanderTruncatedOtherEnabledContactLocus ε Λ Γ word p := incoming.preimage_mem_nhds
      ((isClosed_alexanderTruncatedOtherEnabledContactLocus ε Λ Γ word p).isOpen_compl.mem_nhds
        (other u hu).1)
    have second : ∀ᶠ q : Boltzmann.Configuration d N × ℝ in 𝓝 (Z, u),
        oneCollisionOutgoingFlight ε T p.1.1 p.1.2 q.1 q.2 ∉
          alexanderTruncatedOtherEnabledContactLocus ε Λ Γ (p :: word) p := outgoing.preimage_mem_nhds
        ((isClosed_alexanderTruncatedOtherEnabledContactLocus ε Λ Γ (p :: word) p).isOpen_compl.mem_nhds
          (other u hu).2)
    exact first.and second
  filter_upwards [(isOpen_oneCollisionDomain ε T p.1.1 p.1.2).mem_nhds base, uniform]
    with W root exclusions
  exact ⟨hε, positive, root, enabled, exclusions⟩

/-- On the actual open truncated source the elastic branch is injective,
has an ambient derivative and unit absolute Jacobian. -/
theorem alexanderTruncatedOneCollisionDomain_analytic {d N : ℕ} (ε T : ℝ) (Λ Γ : ℕ)
    (word : List (AlexanderBackwardPair N)) (p : AlexanderBackwardPair N) :
    InjOn (oneCollisionBranch (d := d) ε T p.1.1 p.1.2)
        (alexanderTruncatedOneCollisionDomain ε T Λ Γ word p) ∧
      ∀ Z ∈ alexanderTruncatedOneCollisionDomain (d := d) ε T Λ Γ word p,
        DifferentiableAt ℝ (oneCollisionBranch ε T p.1.1 p.1.2) Z ∧
          |(fderiv ℝ (oneCollisionBranch ε T p.1.1 p.1.2) Z).det| = 1 := by
  constructor
  · intro Z domain W other same
    exact oneCollisionBranch_injOn domain.1 p.1.1 p.1.2 (ne_of_lt p.2)
      domain.2.2.1 other.2.2.1 same
  · intro Z domain
    refine ⟨(((contDiffOn_oneCollisionBranch ε T p.1.1 p.1.2) Z domain.2.2.1).contDiffAt
      ((isOpen_oneCollisionDomain ε T p.1.1 p.1.2).mem_nhds domain.2.2.1)).differentiableAt
        (by simp), ?_⟩
    change |LinearMap.det (fderiv ℝ (oneCollisionBranch ε T p.1.1 p.1.2) Z).toLinearMap| = 1
    rw [det_fderiv_oneCollisionBranch domain.1 p.1.1 p.1.2 (ne_of_lt p.2) Z domain.2.2.1]
    norm_num

end Boltzmann.HardSphere
