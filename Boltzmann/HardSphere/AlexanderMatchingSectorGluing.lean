module

public import Boltzmann.HardSphere.AlexanderMatchingOrdinaryState
public import Boltzmann.HardSphere.AlexanderMatchingSectors
public import Boltzmann.HardSphere.AlexanderMatchingBoundaryUpdates

/-!
# Genuine collision gluing of a matching sector branch

For a point in a fixed closed sector, the branch differs from the actual
incoming-at-root matching candidate precisely on the selected edges whose
Boolean side is outgoing and whose actual root is the observation time.
These are genuine spatial contacts, not merely branch interfaces. Their
finite disjoint reflections construct the sector's ordinary state and
identify its exact canonical quotient with the actual candidate's quotient.

The ordinary lift below requires membership in its own relative sector.
No ambient branch is declared ordinary off-sector. Every coincident root
is retained independently, with its own oriented normal and true incoming
endpoint. There is no ordering of roots, nonsimultaneity, or whole-future
trajectory premise. Joint continuity is left to a separate closed-cover
assembly after this exact geometric gluing theorem.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace Boltzmann.HardSphere

open Set
open Boltzmann.Kinetic

/-- The actual boundary mask at a window point: only outgoing-chosen
edges whose genuine root equals the real observation time are reflected.
The definition retains every coincident selected root separately. -/
def matchingSectorBoundaryMask {d N m : ℕ} (ε T : ℝ)
    (M : CollisionLabelMatching N m) (σ : Fin m → Bool)
    (p : MatchingChronologyWindow (d := d) ε T M) : Finset (Fin m) := by
  classical
  exact Finset.univ.filter fun e => σ e = true ∧
    p.2.1 = oneCollisionTime ε (M.left e) (M.right e) p.1.1

/-- Boundary membership is exactly the fixed outgoing side and the
literal root equality, not an inferred equality of event counts. -/
theorem mem_matchingSectorBoundaryMask_iff {d N m : ℕ} {ε T : ℝ}
    {M : CollisionLabelMatching N m} {σ : Fin m → Bool}
    {p : MatchingChronologyWindow (d := d) ε T M} {e : Fin m} :
    e ∈ matchingSectorBoundaryMask ε T M σ p ↔
      σ e = true ∧ p.2.1 = oneCollisionTime ε (M.left e) (M.right e) p.1.1 := by
  classical
  simp only [matchingSectorBoundaryMask, Finset.mem_filter, Finset.mem_univ, true_and]

private theorem update_apply_eq_of_pair_eq {d N : ℕ}
    {z w : Boltzmann.Configuration d N} {i j k : Fin N}
    (ω : Boltzmann.Velocity d) (hij : i ≠ j)
    (first : z i = w i) (second : z j = w j) (contains : k = i ∨ k = j) :
    configurationCollisionUpdate z i j ω k = configurationCollisionUpdate w i j ω k := by
  rcases contains with selected | selected
  · subst k
    rw [configurationCollisionUpdate_apply_first z i j ω hij,
      configurationCollisionUpdate_apply_first w i j ω hij, first, second]
  · subst k
    rw [configurationCollisionUpdate_apply_second z i j ω,
      configurationCollisionUpdate_apply_second w i j ω, first, second]

private theorem fixedSide_apply_on_boundary {d N m : ℕ} {ε T : ℝ}
    (M : CollisionLabelMatching N m) (σ : Fin m → Bool)
    (p : MatchingChronologyWindow (d := d) ε T M) (e : Fin m)
    (boundary : e ∈ matchingSectorBoundaryMask ε T M σ p)
    (k : Fin N) (contains : M.Contains e k) :
    matchingFixedSideRealBranch ε M σ p.1.1 p.2.1 k =
      configurationCollisionUpdate (matchingRealCandidate ε M p.1.1 p.2.1)
        (M.left e) (M.right e) (oneCollisionNormal ε (M.left e) (M.right e) p.1.1) k := by
  obtain ⟨side, atRoot⟩ := mem_matchingSectorBoundaryMask_iff.mp boundary
  rw [matchingFixedSideRealBranch_apply_of_contains ε M σ p.1.1 p.2.1 e k contains,
    ite_eq_left side, atRoot, sub_self]
  simp only [configurationFreeTransport, freeTransport_zero]
  change configurationCollisionUpdate
      (configurationFreeTransport (oneCollisionTime ε (M.left e) (M.right e) p.1.1) p.1.1)
      (M.left e) (M.right e) (oneCollisionNormal ε (M.left e) (M.right e) p.1.1) k =
    configurationCollisionUpdate
      (matchingRealCandidate ε M p.1.1 (oneCollisionTime ε (M.left e) (M.right e) p.1.1))
      (M.left e) (M.right e) (oneCollisionNormal ε (M.left e) (M.right e) p.1.1) k
  apply update_apply_eq_of_pair_eq _ (M.left_ne_right e) ?_ ?_ contains
  · simp only [matchingRealCandidate_apply_left, oneCollisionRealCandidate_at_root]
  · simp only [matchingRealCandidate_apply_right, oneCollisionRealCandidate_at_root]

private theorem fixedSide_apply_off_boundary {d N m : ℕ} {ε T : ℝ}
    (M : CollisionLabelMatching N m) (σ : Fin m → Bool)
    (p : MatchingChronologyWindow (d := d) ε T M)
    (inSector : p ∈ matchingClosedSector ε T M σ) (e : Fin m)
    (notBoundary : e ∉ matchingSectorBoundaryMask ε T M σ p)
    (k : Fin N) (contains : M.Contains e k) :
    matchingFixedSideRealBranch ε M σ p.1.1 p.2.1 k =
      matchingRealCandidate ε M p.1.1 p.2.1 k := by
  rw [matchingFixedSideRealBranch_apply_of_contains ε M σ p.1.1 p.2.1 e k contains,
    matchingRealCandidate_apply_of_contains ε M p.1.1 p.2.1 e k contains]
  by_cases side : σ e = true
  · rw [ite_eq_left side]
    have afterWeak : oneCollisionTime ε (M.left e) (M.right e) p.1.1 ≤ p.2.1 := by
      simpa only [ite_eq_left side] using inSector e
    have notEqual : p.2.1 ≠ oneCollisionTime ε (M.left e) (M.right e) p.1.1 := by
      intro equal
      exact notBoundary (mem_matchingSectorBoundaryMask_iff.mpr ⟨side, equal⟩)
    have after : oneCollisionTime ε (M.left e) (M.right e) p.1.1 < p.2.1 :=
      lt_of_le_of_ne afterWeak notEqual.symm
    rw [oneCollisionRealCandidate_eq_outgoing ε (M.left e) (M.right e) p.1.1 after]
  · rw [ite_eq_right side]
    have before : p.2.1 ≤ oneCollisionTime ε (M.left e) (M.right e) p.1.1 := by
      simpa only [ite_eq_right side] using inSector e
    rw [oneCollisionRealCandidate_eq_incoming ε (M.left e) (M.right e) p.1.1 before]

/-- On its own sector the fixed-side branch has exactly the finite
true-boundary update formula relative to the actual incoming candidate.
Away from a boundary edge both formulas agree as actual phase points;
at equality the chosen outgoing side is exactly its genuine reflection. -/
theorem matchingFixedSideRealBranch_boundaryUpdateFormula {d N m : ℕ} {ε T : ℝ}
    (M : CollisionLabelMatching N m) (σ : Fin m → Bool)
    (p : MatchingChronologyWindow (d := d) ε T M)
    (inSector : p ∈ matchingClosedSector ε T M σ) :
    MatchingBoundaryUpdateFormula M (matchingSectorBoundaryMask ε T M σ p)
      (fun e => oneCollisionNormal ε (M.left e) (M.right e) p.1.1)
      (matchingRealCandidate ε M p.1.1 p.2.1)
      (matchingFixedSideRealBranch ε M σ p.1.1 p.2.1) := by
  classical
  constructor
  · intro e he k contains
    exact fixedSide_apply_on_boundary M σ p e he k contains
  · intro k unused
    by_cases selected : ∃ e, M.Contains e k
    · obtain ⟨e, contains⟩ := selected
      have notBoundary : e ∉ matchingSectorBoundaryMask ε T M σ p :=
        fun member => unused e member contains
      exact fixedSide_apply_off_boundary M σ p inSector e notBoundary k contains
    · have noEdge : ∀ e, ¬ M.Contains e k := not_exists.mp selected
      rw [matchingFixedSideRealBranch_apply_unused ε M σ p.1.1 p.2.1 k noEdge,
        matchingRealCandidate_apply_unused ε M p.1.1 p.2.1 k noEdge]

private theorem exists_sectorOrdinary_update {d N m : ℕ} {ε T : ℝ}
    (hε : 0 < ε) (M : CollisionLabelMatching N m) (σ : Fin m → Bool)
    (p : MatchingChronologyWindow (d := d) ε T M)
    (inSector : p ∈ matchingClosedSector ε T M σ) :
    ∃ w : AlexanderOrdinaryConfiguration d N ε,
      Relation.EqvGen (AlexanderCollisionBoundaryGluingStep ε hε)
        (matchingOrdinaryConfigurationAt M p.1 p.2) w ∧
      w.1.1 = matchingFixedSideRealBranch ε M σ p.1.1 p.2.1 := by
  classical
  have contacts : ∀ e ∈ matchingSectorBoundaryMask ε T M σ p,
      ContactAtNormal ε
        (Boltzmann.position ((matchingOrdinaryConfigurationAt M p.1 p.2).1.1 (M.left e)))
        (Boltzmann.position ((matchingOrdinaryConfigurationAt M p.1 p.2).1.1 (M.right e)))
        (oneCollisionNormal ε (M.left e) (M.right e) p.1.1) := by
    intro e member
    have atRoot := (mem_matchingSectorBoundaryMask_iff.mp member).2
    simpa only [coe_matchingOrdinaryConfigurationAt, atRoot, Boltzmann.position] using
      (matchingRealCandidate_selectedCollision hε M p.1.1 e
        (p.1.property.2.2.1 e)).contact
  obtain ⟨w, related, formula⟩ := exists_matchingBoundaryUpdates_eqvGen hε M
    (matchingSectorBoundaryMask ε T M σ p)
    (fun e => oneCollisionNormal ε (M.left e) (M.right e) p.1.1)
    (matchingOrdinaryConfigurationAt M p.1 p.2) contacts
  have branchFormula := matchingFixedSideRealBranch_boundaryUpdateFormula M σ p inSector
  refine ⟨w, related, ?_⟩
  funext k
  by_cases selected : ∃ e ∈ matchingSectorBoundaryMask ε T M σ p, M.Contains e k
  · obtain ⟨e, member, contains⟩ := selected
    exact (formula.1 e member k contains).trans (branchFormula.1 e member k contains).symm
  · have unused : ∀ e ∈ matchingSectorBoundaryMask ε T M σ p, ¬ M.Contains e k := by
      intro e member contains
      exact selected ⟨e, member, contains⟩
    exact (formula.2 k unused).trans (branchFormula.2 k unused).symm

/-- The sector branch is genuinely nonoverlapping and ordinary on its
own relative closed sector. These are consequences of the constructed
physical reflection chain, not hypotheses about an ambient extension. -/
theorem matchingFixedSideRealBranch_physicalState_on_sector {d N m : ℕ} {ε T : ℝ}
    (hε : 0 < ε) (M : CollisionLabelMatching N m) (σ : Fin m → Bool)
    (p : MatchingChronologyWindow (d := d) ε T M)
    (inSector : p ∈ matchingClosedSector ε T M σ) :
    Boltzmann.Nonoverlap ε (matchingFixedSideRealBranch ε M σ p.1.1 p.2.1) ∧
      AlexanderOrdinaryCollisionState ε (matchingFixedSideRealBranch ε M σ p.1.1 p.2.1) := by
  obtain ⟨w, _related, equal⟩ := exists_sectorOrdinary_update hε M σ p inSector
  have nonoverlap : Boltzmann.Nonoverlap ε w.1.1 := w.1.property
  constructor
  · simpa only [equal] using nonoverlap
  · simpa only [equal] using w.property

/-- The actual fixed-side branch lifted to the existing ordinary carrier
only on its own sector. No ordinary-state claim is made off-sector. -/
def matchingSectorOrdinaryConfigurationAt {d N m : ℕ} {ε T : ℝ}
    (hε : 0 < ε) (M : CollisionLabelMatching N m) (σ : Fin m → Bool)
    (p : MatchingChronologyWindow (d := d) ε T M)
    (inSector : p ∈ matchingClosedSector ε T M σ) :
    AlexanderOrdinaryConfiguration d N ε :=
  ⟨⟨matchingFixedSideRealBranch ε M σ p.1.1 p.2.1,
      (matchingFixedSideRealBranch_physicalState_on_sector hε M σ p inSector).1⟩,
    (matchingFixedSideRealBranch_physicalState_on_sector hε M σ p inSector).2⟩

/-- The sector-only lift preserves the literal fixed-side branch value,
including its chosen reflected velocity at an actual boundary root. -/
theorem coe_matchingSectorOrdinaryConfigurationAt {d N m : ℕ} {ε T : ℝ}
    (hε : 0 < ε) (M : CollisionLabelMatching N m) (σ : Fin m → Bool)
    (p : MatchingChronologyWindow (d := d) ε T M)
    (inSector : p ∈ matchingClosedSector ε T M σ) :
    (matchingSectorOrdinaryConfigurationAt hε M σ p inSector).1.1 =
      matchingFixedSideRealBranch ε M σ p.1.1 p.2.1 := rfl

/-- Every sector branch has exactly the actual candidate's existing
collision quotient. All coincident-root mixed sides are identified by
their individual physical reflections, without equating their different
ambient phase values or removing any closed observation endpoint. -/
theorem matchingSectorOrdinaryConfigurationAt_quotient {d N m : ℕ} {ε T : ℝ}
    (hε : 0 < ε) (M : CollisionLabelMatching N m) (σ : Fin m → Bool)
    (p : MatchingChronologyWindow (d := d) ε T M)
    (inSector : p ∈ matchingClosedSector ε T M σ) :
    alexanderCollisionQuotientMk hε (matchingSectorOrdinaryConfigurationAt hε M σ p inSector) =
      matchingCollisionQuotientAt hε M p.1 p.2 := by
  obtain ⟨w, related, equal⟩ := exists_sectorOrdinary_update hε M σ p inSector
  have same : matchingSectorOrdinaryConfigurationAt hε M σ p inSector = w := by
    apply Subtype.ext
    apply Subtype.ext
    exact equal.symm
  rw [same]
  exact ((alexanderCollisionQuotientMk_eq_iff (matchingOrdinaryConfigurationAt M p.1 p.2) w).mpr
    related).symm

end Boltzmann.HardSphere
