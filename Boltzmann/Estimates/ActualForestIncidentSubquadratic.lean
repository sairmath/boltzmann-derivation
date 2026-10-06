module

public import Boltzmann.Estimates.ActualForestSubquadraticProduct

/-!
# Original forest 4/3 bound without charging isolated empty ends

Locked arXiv:2408.07818v3, printed93--94, (9.96),(9.102)--(9.104).
Apply the proved forest estimate to a proof-only velocity assignment that
vanishes on empty edges. Every atomic slot is unchanged, so the ORIGINAL
incoming product and local energy are unchanged. The resulting end sum is
exactly the incident original end sum on both sides. This permits layer
assembly without charging synthetic empty copies once per layer. Empty
edges are not removed from the molecule or assigned new physical values.

-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualForestIncidentSubquadratic

open Classical
open ActualAlternatingForestPartition ActualAlternatingForestOriginalBoundary
open scoped BigOperators

noncomputable section

private def trimmed {d : ℕ} (M : RawIncidence)
    (velocity : M.Edge → Velocity d) : M.Edge → Velocity d :=
  fun edge => if M.edgeForm edge = .emptyEnd then 0 else velocity edge

private theorem trimmed_at_incident {d : ℕ} (M : RawIncidence)
    (path : M.LinePathWellFormed) (velocity : M.Edge → Velocity d)
    {atom : M.Atom} {side : Side} {edge : M.Edge}
    (incident : M.EdgeAtAtomOnSide atom side edge) :
    trimmed M velocity edge = velocity edge := by
  obtain ⟨port, _, _, atEdge⟩ := (M.edgeAtAtomOnSide_iff atom side edge).mp incident
  apply ite_eq_right
  intro empty
  have member := (M.mem_portsOfEdge edge port).mpr atEdge
  rw [M.portsOfEdge_eq_empty_of_emptyEnd path.emptyEndArity empty] at member
  exact Finset.notMem_empty port member

private theorem trimmed_end_sum {d : ℕ} (M : RawIncidence)
    (path : M.LinePathWellFormed) (velocity : M.Edge → Velocity d) (side : Side) :
    (∑ edge ∈ M.endEdgesOnSide side, ‖trimmed M velocity edge‖ ^ (4 / 3 : ℝ)) =
      ∑ edge ∈ (M.endEdgesOnSide side).filter (fun edge =>
        ∃ atom, M.EdgeAtAtomOnSide atom side edge), ‖velocity edge‖ ^ (4 / 3 : ℝ) := by
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro edge member
  by_cases incident : ∃ atom, M.EdgeAtAtomOnSide atom side edge
  · obtain ⟨atom, atSide⟩ := incident
    rw [ite_eq_left ⟨atom, atSide⟩, trimmed_at_incident M path velocity atSide]
  · have empty : M.edgeForm edge = .emptyEnd := by
      rcases ((M.isEndOnSide_iff side edge).mp member).2 with empty | ⟨port, atEdge, atSide⟩
      · exact empty
      · exact False.elim (incident ⟨M.portAtom port,
          (M.edgeAtAtomOnSide_iff _ side edge).mpr
            ⟨port, rfl, atSide, (M.mem_portsOfEdge edge port).mp atEdge⟩⟩)
    rw [ite_eq_right incident]
    simp only [trimmed, empty, ite_true, norm_zero,
      Real.zero_rpow (by norm_num : (4 / 3 : ℝ) ≠ 0)]

/-- The actual forest estimate charges only incident ORIGINAL ends, on
the SAME partition. Local energy alone is needed; no no-empty assumption. -/
theorem subquadratic_product_le_incident_ends
    {d : ℕ} (data : MoleculeData) (wellFormed : data.WellFormed)
    (forest : data.incidence.NoBondCycle)
    (pieces : Finset (Bool × Finset data.incidence.Atom))
    (cover : pieces.biUnion Prod.snd = Finset.univ)
    (disjoint : Set.PairwiseDisjoint (↑pieces : Set (Bool × Finset data.incidence.Atom)) Prod.snd)
    (properties : ∀ entry ∈ pieces, BlockProperties data.incidence entry)
    (boundaries : ∀ entry ∈ pieces, OriginalBoundary data.incidence entry)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (velocity : data.incidence.Edge → Velocity d)
    (localEnergy : ∀ atom : data.incidence.Atom,
      ‖velocity ((presentations atom).bottomEdgeAtSlot 0)‖ ^ 2 +
          ‖velocity ((presentations atom).bottomEdgeAtSlot 1)‖ ^ 2 =
        ‖velocity ((presentations atom).topEdgeAtSlot 0)‖ ^ 2 +
          ‖velocity ((presentations atom).topEdgeAtSlot 1)‖ ^ 2) :
    let c := 4 + ActualAncestorWeightSummability.ancestorWeightConstant
    (∏ atom : data.incidence.Atom,
      (1 + ‖velocity ((presentations atom).bottomEdgeAtSlot 0) -
        velocity ((presentations atom).bottomEdgeAtSlot 1)‖)) ≤
      (∏ entry ∈ pieces, ActualForestGaussianProduct.blockClockFactor data.incidence entry) ^
        (5 / 6 : ℝ) * c ^ data.incidence.atomCount *
        Real.exp (c * ((∑ edge ∈ data.incidence.bottomEndEdges.filter (fun edge =>
            ∃ atom, data.incidence.EdgeAtAtomOnSide atom .bottom edge),
          ‖velocity edge‖ ^ (4 / 3 : ℝ)) +
          ∑ edge ∈ data.incidence.topEndEdges.filter (fun edge =>
            ∃ atom, data.incidence.EdgeAtAtomOnSide atom .top edge),
            ‖velocity edge‖ ^ (4 / 3 : ℝ))) := by
  let M := data.incidence
  let v := trimmed M velocity
  have bottom (atom : M.Atom) (slot : Fin 2) :
      v ((presentations atom).bottomEdgeAtSlot slot) =
        velocity ((presentations atom).bottomEdgeAtSlot slot) :=
    trimmed_at_incident M wellFormed.linePathWellFormed velocity
      ((presentations atom).bottomEdgeAtSlot_incidence slot)
  have top (atom : M.Atom) (slot : Fin 2) :
      v ((presentations atom).topEdgeAtSlot slot) =
        velocity ((presentations atom).topEdgeAtSlot slot) :=
    trimmed_at_incident M wellFormed.linePathWellFormed velocity
      ((presentations atom).topEdgeAtSlot_incidence slot)
  have energy (atom : M.Atom) :
      ‖v ((presentations atom).bottomEdgeAtSlot 0)‖ ^ 2 +
          ‖v ((presentations atom).bottomEdgeAtSlot 1)‖ ^ 2 =
        ‖v ((presentations atom).topEdgeAtSlot 0)‖ ^ 2 +
          ‖v ((presentations atom).topEdgeAtSlot 1)‖ ^ 2 := by
    simpa only [bottom, top] using localEnergy atom
  have estimate := ActualForestSubquadraticProduct.subquadratic_product_on_same_partition
    data wellFormed forest pieces cover disjoint properties boundaries presentations v energy
  dsimp only at estimate ⊢
  simp only [bottom] at estimate
  have bottomSum := trimmed_end_sum M wellFormed.linePathWellFormed velocity .bottom
  have topSum := trimmed_end_sum M wellFormed.linePathWellFormed velocity .top
  change (∑ edge ∈ M.bottomEndEdges, ‖v edge‖ ^ (4 / 3 : ℝ)) = _ at bottomSum
  change (∑ edge ∈ M.topEndEdges, ‖v edge‖ ^ (4 / 3 : ℝ)) = _ at topSum
  rw [bottomSum, topSum] at estimate
  exact estimate

end

end Boltzmann.Molecule.ActualForestIncidentSubquadratic
