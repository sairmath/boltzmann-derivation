module

public import Boltzmann.Estimates.ActualClusterEnergyFrontier
public import Boltzmann.Estimates.ActualDescendantGaussianProduct
public import Boltzmann.Estimates.FourThirdGaussianAbsorption
public import Mathlib.Analysis.MeanInequalitiesPow

/-!
# Actual cluster feedback energy, with explicit fourth-third constants

Locked arXiv:2408.07818v3, printed93--94, (9.100)--(9.101).
The incident bonds are ORIGINAL distinct edge identities. At a selected
C-atom there are at most four. The proved cluster energy frontier and
subadditivity of the two-third power give the honest universal constant8.
Summing by the EXISTING edge-owned deleted-cluster quotient charges each
cluster at most rho times. Bonds incident to two selected roots are counted
only once on the left; the intermediate root sum is a proved upper bound.

A proof-only velocity vanishing on empty edges preserves every original
atomic velocity, local energy equality and O-serial copying equality.
It retains the stronger incident-bottom carrier before Gaussian absorption.
Thus the exponential prefactor charges at most twice the original atom
count; all original bottom ends, including isolated empty ends, remain in
the final Gaussian by nonnegative enlargement. All exponents are real.

The selected C-roots and their literal per-DeletedCluster cardinal bound
are explicit inputs. This file does not construct feedback deletion or
identify an ExactLayerCluster with this quotient. It supplies no forest,
source identity, momentum, regular-contact or physical error assumption.
For an actual layer incidence the bottom sum is its ORIGINAL layer bottom
sum, not newly created ends of a feedback-deleted molecule.

-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualClusterFeedbackEnergySum

open Classical
open scoped BigOperators

noncomputable section

attribute [local instance] Classical.propDecidable

/-- Distinct original bonds incident to one actual atom, on either side. -/
def incidentBonds (M : RawIncidence) (root : M.Atom) : Finset M.Edge :=
  M.bondEdges.filter fun edge => ∃ side : Side, M.EdgeAtAtomOnSide root side edge

/-- The literal union E-star of the bonds at the selected original roots. -/
def feedbackBonds (M : RawIncidence) (roots : Finset M.Atom) : Finset M.Edge :=
  roots.biUnion (incidentBonds M)

private def incidentBottom (M : RawIncidence) : Finset M.Edge :=
  M.bottomEndEdges.filter fun edge => ∃ atom : M.Atom, M.EdgeAtAtomOnSide atom .bottom edge

private theorem square_twoThird {x : ℝ} (nonnegative : 0 ≤ x) :
    (x ^ 2) ^ (2 / 3 : ℝ) = x ^ (4 / 3 : ℝ) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul nonnegative]
  norm_num

private theorem twoThird_sum_le_sum {ι : Type*} (s : Finset ι)
    (x : ι → ℝ) (nonnegative : ∀ i ∈ s, 0 ≤ x i) :
    (∑ i ∈ s, x i) ^ (2 / 3 : ℝ) ≤ ∑ i ∈ s, x i ^ (2 / 3 : ℝ) := by
  classical
  revert nonnegative
  induction s using Finset.induction_on with
  | empty =>
      intro _
      norm_num
  | @insert i s absent ih =>
      intro nonnegative
      have rest : ∀ j ∈ s, 0 ≤ x j :=
        fun j member => nonnegative j (Finset.mem_insert_of_mem member)
      rw [Finset.sum_insert absent, Finset.sum_insert absent]
      exact (Real.rpow_add_le_add_rpow
        (nonnegative i (Finset.mem_insert_self i s)) (Finset.sum_nonneg rest)
        (by norm_num) (by norm_num)).trans (add_le_add (le_refl _) (ih rest))

private theorem fourThird_of_energy_le {ι : Type*} (s t : Finset ι)
    (speed : ι → ℝ) (nonnegative : ∀ i, 0 ≤ speed i)
    (card : s.card ≤ 4)
    (energy : (∑ i ∈ s, speed i ^ 2) ≤ 2 * ∑ i ∈ t, speed i ^ 2) :
    (∑ i ∈ s, speed i ^ (4 / 3 : ℝ)) ≤ 8 * ∑ i ∈ t, speed i ^ (4 / 3 : ℝ) := by
  let E := ∑ i ∈ t, speed i ^ 2
  let H := ∑ i ∈ t, speed i ^ (4 / 3 : ℝ)
  have eNonnegative : 0 ≤ E := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hNonnegative : 0 ≤ H :=
    Finset.sum_nonneg (fun i _ => Real.rpow_nonneg (nonnegative i) _)
  have subadditive : E ^ (2 / 3 : ℝ) ≤ H := by
    have result := twoThird_sum_le_sum t (fun i => speed i ^ 2) (fun _ _ => sq_nonneg _)
    have powers (i : ι) : (speed i ^ 2) ^ (2 / 3 : ℝ) = speed i ^ (4 / 3 : ℝ) :=
      square_twoThird (nonnegative i)
    simpa only [powers] using result
  have each : ∀ i ∈ s, speed i ^ (4 / 3 : ℝ) ≤ 2 * H := by
    intro i member
    have single : speed i ^ 2 ≤ 2 * E :=
      (Finset.single_le_sum (fun _ _ => sq_nonneg _) member).trans energy
    calc
      _ = (speed i ^ 2) ^ (2 / 3 : ℝ) := (square_twoThird (nonnegative i)).symm
      _ ≤ (2 * E) ^ (2 / 3 : ℝ) :=
        Real.rpow_le_rpow (sq_nonneg _) single (by norm_num)
      _ = (E + E) ^ (2 / 3 : ℝ) := by congr 1; ring
      _ ≤ E ^ (2 / 3 : ℝ) + E ^ (2 / 3 : ℝ) :=
        Real.rpow_add_le_add_rpow eNonnegative eNonnegative (by norm_num) (by norm_num)
      _ ≤ _ := by linarith
  have cardReal : (s.card : ℝ) ≤ 4 := by exact_mod_cast card
  calc
    _ ≤ ∑ _i ∈ s, 2 * H := Finset.sum_le_sum each
    _ = (s.card : ℝ) * (2 * H) := by simp only [Finset.sum_const, nsmul_eq_mul]
    _ ≤ 4 * (2 * H) :=
      mul_le_mul_of_nonneg_right cardReal (mul_nonneg (by norm_num) hNonnegative)
    _ = 8 * H := by ring

private theorem incidentBonds_card_le_four (M : RawIncidence)
    (presentations : M.Definition73AtomBranchPresentationFamily) (root : M.Atom) :
    (incidentBonds M root).card ≤ 4 := by
  let incoming := M.definition73IncomingEdgeSupport presentations root
  let outgoing := M.definition73OutgoingEdgeSupport presentations root
  have subset : incidentBonds M root ⊆ incoming ∪ outgoing := by
    intro edge member
    obtain ⟨side, incidence⟩ := (Finset.mem_filter.mp member).2
    cases side with
    | bottom => exact Finset.mem_union.mpr (Or.inl
        ((M.mem_definition73IncomingEdgeSupport_iff presentations root edge).mpr incidence))
    | top => exact Finset.mem_union.mpr (Or.inr
        ((M.mem_definition73OutgoingEdgeSupport_iff presentations root edge).mpr incidence))
  have first : incoming.card ≤ 2 := Finset.card_le_two
  have second : outgoing.card ≤ 2 := Finset.card_le_two
  exact (Finset.card_le_card subset).trans
    ((Finset.card_union_le incoming outgoing).trans (by omega))

private def trimmedVelocity {d : ℕ} (M : RawIncidence)
    (velocity : M.Edge → Velocity d) : M.Edge → Velocity d :=
  fun edge => if M.edgeForm edge = .emptyEnd then 0 else velocity edge

private theorem trimmed_of_incidence {d : ℕ} (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (velocity : M.Edge → Velocity d)
    {atom : M.Atom} {side : Side} {edge : M.Edge}
    (incidence : M.EdgeAtAtomOnSide atom side edge) :
    trimmedVelocity M velocity edge = velocity edge := by
  obtain ⟨port, _atom, _side, atEdge⟩ := (M.edgeAtAtomOnSide_iff _ _ _).mp incidence
  apply ite_eq_right
  intro empty
  have member := (M.mem_portsOfEdge edge port).mpr atEdge
  rw [M.portsOfEdge_eq_empty_of_emptyEnd hpath.emptyEndArity empty] at member
  exact Finset.notMem_empty port member

private theorem trimmed_cluster_bottom_sum {d : ℕ} (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (velocity : M.Edge → Velocity d)
    (cluster : M.DeletedCluster) :
    (∑ edge ∈ M.bottomEndEdges.filter (fun edge => M.deletedClusterOfEdge edge = cluster),
      ‖trimmedVelocity M velocity edge‖ ^ (4 / 3 : ℝ)) =
      ∑ edge ∈ (incidentBottom M).filter (fun edge => M.deletedClusterOfEdge edge = cluster),
        ‖velocity edge‖ ^ (4 / 3 : ℝ) := by
  have carrier : (incidentBottom M).filter (fun edge => M.deletedClusterOfEdge edge = cluster) =
      M.bottomEndEdges.filter (fun edge => M.deletedClusterOfEdge edge = cluster ∧
        ∃ atom, M.EdgeAtAtomOnSide atom .bottom edge) := by
    ext edge
    simp only [incidentBottom, Finset.mem_filter]
    tauto
  rw [carrier, Finset.sum_filter, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro edge member
  by_cases owner : M.deletedClusterOfEdge edge = cluster
  · rw [ite_eq_left owner]
    by_cases incident : ∃ atom, M.EdgeAtAtomOnSide atom .bottom edge
    · obtain ⟨atom, incidence⟩ := incident
      rw [ite_eq_left ⟨owner, atom, incidence⟩, trimmed_of_incidence M hpath velocity incidence]
    · rw [ite_eq_right (fun both => incident both.2)]
      have empty : M.edgeForm edge = .emptyEnd := by
        rcases ((M.isBottomEnd_iff edge).mp member).2 with empty | ⟨port, atEdge, atSide⟩
        · exact empty
        · exact False.elim (incident ⟨M.portAtom port,
            (M.edgeAtAtomOnSide_iff _ _ _).mpr
              ⟨port, rfl, atSide, (M.mem_portsOfEdge edge port).mp atEdge⟩⟩)
      simp only [trimmedVelocity, empty, ite_true, norm_zero,
        Real.zero_rpow (by norm_num : (4 / 3 : ℝ) ≠ 0)]
  · rw [ite_eq_right owner, ite_eq_right (fun both => owner both.1)]

/-- The explicit finite-norm implication (9.100) to (9.101), strengthened
to original cluster bottom ends incident to atoms. Its constant8 is
universal and no fourth-third energy bound is assumed. -/
theorem incident_fourThird_le_cluster_bottom
    {d : ℕ} (M : RawIncidence) (hpath : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (velocity : M.Edge → Velocity d)
    (localEnergy : ∀ atom : M.Atom,
      ‖velocity ((presentations atom).bottomEdgeAtSlot 0)‖ ^ 2 +
          ‖velocity ((presentations atom).bottomEdgeAtSlot 1)‖ ^ 2 =
        ‖velocity ((presentations atom).topEdgeAtSlot 0)‖ ^ 2 +
          ‖velocity ((presentations atom).topEdgeAtSlot 1)‖ ^ 2)
    (oSerial : ∀ atom : M.Atom, M.atomKind atom = .O → ∀ slot : Fin 2,
      velocity ((presentations atom).bottomEdgeAtSlot slot) =
        velocity ((presentations atom).topEdgeAtSlot slot))
    (root : M.Atom) (hC : M.atomKind root = .C) :
    (∑ edge ∈ incidentBonds M root, ‖velocity edge‖ ^ (4 / 3 : ℝ)) ≤
      8 * ∑ edge ∈ (M.bottomEndEdges.filter (fun edge =>
        ∃ atom, M.EdgeAtAtomOnSide atom .bottom edge)).filter (fun edge =>
          M.deletedClusterOfEdge edge = M.deletedClusterOfEdge
            ((presentations root).bottomEdgeAtSlot 0)), ‖velocity edge‖ ^ (4 / 3 : ℝ) := by
  let v := trimmedVelocity M velocity
  have bottom (atom : M.Atom) (slot : Fin 2) :
      v ((presentations atom).bottomEdgeAtSlot slot) =
        velocity ((presentations atom).bottomEdgeAtSlot slot) :=
    trimmed_of_incidence M hpath velocity ((presentations atom).bottomEdgeAtSlot_incidence slot)
  have top (atom : M.Atom) (slot : Fin 2) :
      v ((presentations atom).topEdgeAtSlot slot) =
        velocity ((presentations atom).topEdgeAtSlot slot) :=
    trimmed_of_incidence M hpath velocity ((presentations atom).topEdgeAtSlot_incidence slot)
  have energy (atom : M.Atom) :
      ‖v ((presentations atom).bottomEdgeAtSlot 0)‖ ^ 2 +
          ‖v ((presentations atom).bottomEdgeAtSlot 1)‖ ^ 2 =
        ‖v ((presentations atom).topEdgeAtSlot 0)‖ ^ 2 +
          ‖v ((presentations atom).topEdgeAtSlot 1)‖ ^ 2 := by
    simpa only [bottom, top] using localEnergy atom
  have serial (atom : M.Atom) (kind : M.atomKind atom = .O) (slot : Fin 2) :
      v ((presentations atom).bottomEdgeAtSlot slot) =
        v ((presentations atom).topEdgeAtSlot slot) := by
    simpa only [bottom, top] using oSerial atom kind slot
  have frontier := (ActualClusterEnergyFrontier.incoming_and_incident_bond_energy_le_cluster_bottom
    M hpath acyclic presentations v energy serial root hC).2
  have fourth := fourThird_of_energy_le (incidentBonds M root)
    (M.bottomEndEdges.filter (fun edge => M.deletedClusterOfEdge edge =
      M.deletedClusterOfEdge ((presentations root).bottomEdgeAtSlot 0)))
    (fun edge => ‖v edge‖) (fun _ => norm_nonneg _)
    (incidentBonds_card_le_four M presentations root) frontier
  have original : (∑ edge ∈ incidentBonds M root, ‖v edge‖ ^ (4 / 3 : ℝ)) =
      ∑ edge ∈ incidentBonds M root, ‖velocity edge‖ ^ (4 / 3 : ℝ) := by
    apply Finset.sum_congr rfl
    intro edge member
    obtain ⟨side, incidence⟩ := (Finset.mem_filter.mp member).2
    rw [show v edge = velocity edge from trimmed_of_incidence M hpath velocity incidence]
  rw [original, trimmed_cluster_bottom_sum M hpath velocity] at fourth
  exact fourth

private theorem sum_biUnion_le_sum {ι κ : Type*} [DecidableEq κ]
    (s : Finset ι) (sets : ι → Finset κ) (f : κ → ℝ) (nonnegative : ∀ i, 0 ≤ f i) :
    (∑ i ∈ s.biUnion sets, f i) ≤ ∑ j ∈ s, ∑ i ∈ sets j, f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s absent ih =>
      rw [Finset.biUnion_insert, Finset.sum_insert absent]
      have identity := Finset.sum_union_inter (s₁ := sets j) (s₂ := s.biUnion sets) (f := f)
      have positive : 0 ≤ ∑ i ∈ sets j ∩ s.biUnion sets, f i :=
        Finset.sum_nonneg (fun i _ => nonnegative i)
      linarith

/-- Summation of (9.101) over the actual selected C-roots and canonical
cluster fibers. The left side is a UNION of original bonds, not a root
multiset. Every cluster is charged at most its supplied cardinal budget. -/
theorem feedback_fourThird_le_cluster_budget
    {d : ℕ} (M : RawIncidence) (hpath : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (velocity : M.Edge → Velocity d)
    (localEnergy : ∀ atom : M.Atom,
      ‖velocity ((presentations atom).bottomEdgeAtSlot 0)‖ ^ 2 +
          ‖velocity ((presentations atom).bottomEdgeAtSlot 1)‖ ^ 2 =
        ‖velocity ((presentations atom).topEdgeAtSlot 0)‖ ^ 2 +
          ‖velocity ((presentations atom).topEdgeAtSlot 1)‖ ^ 2)
    (oSerial : ∀ atom : M.Atom, M.atomKind atom = .O → ∀ slot : Fin 2,
      velocity ((presentations atom).bottomEdgeAtSlot slot) =
        velocity ((presentations atom).topEdgeAtSlot slot))
    (roots : Finset M.Atom) (cRoots : ∀ root ∈ roots, M.atomKind root = .C)
    (rho : ℕ) (budget : ∀ cluster : M.DeletedCluster,
      (roots.filter (fun root => M.deletedClusterOfEdge
        ((presentations root).bottomEdgeAtSlot 0) = cluster)).card ≤ rho) :
    (∑ edge ∈ feedbackBonds M roots, ‖velocity edge‖ ^ (4 / 3 : ℝ)) ≤
      (8 * (rho : ℝ)) * ∑ edge ∈ M.bottomEndEdges.filter (fun edge =>
        ∃ atom, M.EdgeAtAtomOnSide atom .bottom edge), ‖velocity edge‖ ^ (4 / 3 : ℝ) := by
  let owner := fun root : M.Atom => M.deletedClusterOfEdge ((presentations root).bottomEdgeAtSlot 0)
  let mass := fun cluster : M.DeletedCluster =>
    ∑ edge ∈ (incidentBottom M).filter (fun edge => M.deletedClusterOfEdge edge = cluster),
      ‖velocity edge‖ ^ (4 / 3 : ℝ)
  have massNonnegative : ∀ cluster, 0 ≤ mass cluster :=
    fun _ => Finset.sum_nonneg (fun _ _ => Real.rpow_nonneg (norm_nonneg _) _)
  have rootEstimate : ∀ root ∈ roots,
      (∑ edge ∈ incidentBonds M root, ‖velocity edge‖ ^ (4 / 3 : ℝ)) ≤ 8 * mass (owner root) :=
    fun root member => incident_fourThird_le_cluster_bottom M hpath acyclic presentations
      velocity localEnergy oSerial root (cRoots root member)
  have clusterEstimate (cluster : M.DeletedCluster) :
      (∑ root ∈ roots.filter (fun root => owner root = cluster), 8 * mass (owner root)) ≤
        (8 * (rho : ℝ)) * mass cluster := by
    have replace : (∑ root ∈ roots.filter (fun root => owner root = cluster),
        8 * mass (owner root)) =
        ((roots.filter (fun root => owner root = cluster)).card : ℝ) * (8 * mass cluster) := by
      calc
        _ = ∑ _root ∈ roots.filter (fun root => owner root = cluster), 8 * mass cluster :=
          Finset.sum_congr rfl (fun root member => by rw [(Finset.mem_filter.mp member).2])
        _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul]
    rw [replace]
    have count : ((roots.filter (fun root => owner root = cluster)).card : ℝ) ≤ rho := by
      exact_mod_cast budget cluster
    calc
      _ ≤ (rho : ℝ) * (8 * mass cluster) :=
        mul_le_mul_of_nonneg_right count (mul_nonneg (by norm_num) (massNonnegative cluster))
      _ = _ := by ring
  have massSum : (∑ cluster : M.DeletedCluster, mass cluster) =
      ∑ edge ∈ incidentBottom M, ‖velocity edge‖ ^ (4 / 3 : ℝ) :=
    Finset.sum_fiberwise (incidentBottom M) M.deletedClusterOfEdge _
  calc
    _ ≤ ∑ root ∈ roots, ∑ edge ∈ incidentBonds M root, ‖velocity edge‖ ^ (4 / 3 : ℝ) :=
      sum_biUnion_le_sum roots (incidentBonds M) _
        (fun _ => Real.rpow_nonneg (norm_nonneg _) _)
    _ ≤ ∑ root ∈ roots, 8 * mass (owner root) := Finset.sum_le_sum rootEstimate
    _ = ∑ cluster : M.DeletedCluster,
        ∑ root ∈ roots.filter (fun root => owner root = cluster), 8 * mass (owner root) :=
      (Finset.sum_fiberwise roots owner _).symm
    _ ≤ ∑ cluster : M.DeletedCluster, (8 * (rho : ℝ)) * mass cluster :=
      Finset.sum_le_sum (fun cluster _ => clusterEstimate cluster)
    _ = _ := by rw [← Finset.mul_sum, massSum]; rfl

/-- The feedback-bond exponential is absorbed in the ORIGINAL layer-bottom
Gaussian. Only incident ends contribute to its explicit atom-count prefactor;
isolated empty ends are preserved in the final energy sum, not charged as atoms. -/
theorem feedback_exp_le_original_bottom_gaussian
    {d : ℕ} (M : RawIncidence) (hpath : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (velocity : M.Edge → Velocity d)
    (localEnergy : ∀ atom : M.Atom,
      ‖velocity ((presentations atom).bottomEdgeAtSlot 0)‖ ^ 2 +
          ‖velocity ((presentations atom).bottomEdgeAtSlot 1)‖ ^ 2 =
        ‖velocity ((presentations atom).topEdgeAtSlot 0)‖ ^ 2 +
          ‖velocity ((presentations atom).topEdgeAtSlot 1)‖ ^ 2)
    (oSerial : ∀ atom : M.Atom, M.atomKind atom = .O → ∀ slot : Fin 2,
      velocity ((presentations atom).bottomEdgeAtSlot slot) =
        velocity ((presentations atom).topEdgeAtSlot slot))
    (roots : Finset M.Atom) (cRoots : ∀ root ∈ roots, M.atomKind root = .C)
    (rho : ℕ) (budget : ∀ cluster : M.DeletedCluster,
      (roots.filter (fun root => M.deletedClusterOfEdge
        ((presentations root).bottomEdgeAtSlot 0) = cluster)).card ≤ rho)
    {coefficient delta : ℝ} (coefficientNonnegative : 0 ≤ coefficient) (deltaPositive : 0 < delta) :
    Real.exp (coefficient * ∑ edge ∈ feedbackBonds M roots, ‖velocity edge‖ ^ (4 / 3 : ℝ)) ≤
      (Real.exp (2 * (8 * coefficient * (rho : ℝ)) ^ 3 / delta ^ 2)) ^ M.atomCount *
        Real.exp (delta * ∑ edge ∈ M.bottomEndEdges, ‖velocity edge‖ ^ 2) := by
  let A := 8 * coefficient * (rho : ℝ)
  have aNonnegative : 0 ≤ A := by dsimp only [A]; positivity
  have fourth := feedback_fourThird_le_cluster_budget M hpath acyclic presentations
    velocity localEnergy oSerial roots cRoots rho budget
  have exponent : coefficient * ∑ edge ∈ feedbackBonds M roots, ‖velocity edge‖ ^ (4 / 3 : ℝ) ≤
      A * ∑ edge ∈ incidentBottom M, ‖velocity edge‖ ^ (4 / 3 : ℝ) := by
    have multiplied := mul_le_mul_of_nonneg_left fourth coefficientNonnegative
    dsimp only [A, incidentBottom]
    nlinarith
  have absorption := Estimates.FourThirdGaussianAbsorption.exp_fourThird_sum_le_gaussian
    (incidentBottom M) (fun edge => ‖velocity edge‖) aNonnegative deltaPositive
    (fun _ _ => norm_nonneg _)
  have card : ((incidentBottom M).card : ℝ) ≤ 2 * (M.atomCount : ℝ) := by
    exact_mod_cast ActualDescendantGaussianProduct.incident_bottom_card_le_twice_atomCount
      M presentations
  have coefficientPositive : 0 ≤ A ^ 3 / delta ^ 2 :=
    div_nonneg (pow_nonneg aNonnegative _) (sq_nonneg _)
  have charge : Real.exp ((A ^ 3 / delta ^ 2) * (incidentBottom M).card) ≤
      (Real.exp (2 * A ^ 3 / delta ^ 2)) ^ M.atomCount := by
    calc
      _ ≤ Real.exp ((M.atomCount : ℝ) * (2 * A ^ 3 / delta ^ 2)) := by
        apply Real.exp_le_exp.mpr
        calc
          _ ≤ (A ^ 3 / delta ^ 2) * (2 * (M.atomCount : ℝ)) :=
            mul_le_mul_of_nonneg_left card coefficientPositive
          _ = _ := by ring
      _ = _ := Real.exp_nat_mul _ _
  have energy : Real.exp (delta * ∑ edge ∈ incidentBottom M, ‖velocity edge‖ ^ 2) ≤
      Real.exp (delta * ∑ edge ∈ M.bottomEndEdges, ‖velocity edge‖ ^ 2) := by
    apply Real.exp_le_exp.mpr
    apply mul_le_mul_of_nonneg_left _ deltaPositive.le
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun _ _ _ => sq_nonneg _)
  exact (Real.exp_le_exp.mpr exponent).trans (absorption.trans
    (mul_le_mul charge energy (Real.exp_pos _).le (pow_nonneg (Real.exp_pos _).le _)))

end

end Boltzmann.Molecule.ActualClusterFeedbackEnergySum
