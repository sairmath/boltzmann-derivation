module

public import Boltzmann.Estimates.Section14TerminalGaussianAllocation
public import Boltzmann.Molecule.Section14RootSegmentRecoveredSource
public import Boltzmann.Molecule.Section14RootSegmentCoordinates

/-!
# Point4 retains the original signed Gaussian and atom speed product

Use the actual star-coordinate bijection and ordered phase-pair readback.
The split bottom and fixed copies cancel in signed end energy. The original
relative-speed product is unchanged at every atom. The recovered equality
is asserted only on the actual Point4 source at each supplied original root.
Consumer: the original uniform B and Gaussian allocation on the actual
regularized word in14.28/P6.1, without assigning new-end Gaussians.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.Molecule.Section14RootSegmentGaussianReadback
open Classical MeasureTheory RetainedFixedTopDisintegration
open Section14RootSegment
open scoped BigOperators ENNReal
noncomputable section

private def potential {M : RawIncidence} {d : ℕ}
    (p : M.Definition73AtomBranchPresentationFamily)
    (state : Definition73AllEdgeRealAssociatedVariables d M) : ℝ :=
  (∑ edge : Definition73StarEdge M, ‖(state.1 edge.1).2‖ ^ 2) -
    ∑ atom : M.Atom, (
      ‖((p atom).outgoingPhasePair state.1).1.2‖ ^ 2 +
        ‖((p atom).outgoingPhasePair state.1).2.2‖ ^ 2)

private theorem potential_eq_ends {M : RawIncidence} {d : ℕ}
    (path : M.LinePathWellFormed) (p : M.Definition73AtomBranchPresentationFamily)
    (state : Definition73AllEdgeRealAssociatedVariables d M) :
    potential p state = (∑ edge ∈ M.bottomEndEdges, ‖(state.1 edge).2‖ ^ 2) -
      ∑ edge ∈ M.fixedEndEdges, ‖(state.1 edge).2‖ ^ 2 := by
  let energy := fun edge : M.Edge => ‖(state.1 edge).2‖ ^ 2
  letI : Fintype M.BottomEnd := Finset.fintypeCoeSort M.bottomEndEdges
  have reindex := (RawIncidence.definition73EdgeEquivBottomEndSumTopSlots path p).sum_comp energy
  have bottomSum : (∑ edge : M.BottomEnd, energy edge.1) =
      ∑ edge ∈ M.bottomEndEdges, energy edge := Finset.sum_coe_sort _ _
  have outgoing : (∑ edge : M.Edge, energy edge) =
      (∑ edge ∈ M.bottomEndEdges, energy edge) +
        ∑ atom : M.Atom, (energy ((p atom).topEdgeAtSlot 0) +
          energy ((p atom).topEdgeAtSlot 1)) := by
    simpa only [Fintype.sum_sum_type, Fintype.sum_prod_type,
      RawIncidence.definition73EdgeEquivBottomEndSumTopSlots_apply_inl,
      RawIncidence.definition73EdgeEquivBottomEndSumTopSlots_apply_inr,
      Fin.sum_univ_two, bottomSum] using reindex.symm
  have partition := Finset.sum_union (disjoint_starEdges_fixedEndEdges M) (f := energy)
  rw [starEdges_union_fixedEndEdges] at partition
  have starSum : (∑ edge : Definition73StarEdge M, energy edge.1) =
      ∑ edge ∈ M.starEdges, energy edge := Finset.sum_coe_sort _ _
  change (∑ edge : M.Edge, energy edge) = _ at partition
  dsimp only [potential, RawIncidence.Definition73AtomBranchPresentation.outgoingPhasePair]
  change (∑ edge : Definition73StarEdge M, energy edge.1) -
    (∑ atom : M.Atom, (energy ((p atom).topEdgeAtSlot 0) + energy ((p atom).topEdgeAtSlot 1))) = _
  rw [starSum]
  dsimp only [energy] at *
  linarith

/-- Point4 copying keeps the exact original signed end energy and
original atom speed product; clocks are unchanged by the existing copy. -/
theorem signed_end_and_speed_product_stateCopy {M : RawIncidence}
    (root : FixedTopEdge M) (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (p : M.Definition73AtomBranchPresentationFamily) (d : ℕ)
    (state : Definition73AllEdgeRealAssociatedVariables d M) :
    ((∑ edge ∈ (incidence root).bottomEndEdges, ‖((stateCopy root state).1 edge).2‖ ^ 2) -
      ∑ edge ∈ (incidence root).fixedEndEdges, ‖((stateCopy root state).1 edge).2‖ ^ 2) =
      (∑ edge ∈ M.bottomEndEdges, ‖(state.1 edge).2‖ ^ 2) -
        ∑ edge ∈ M.fixedEndEdges, ‖(state.1 edge).2‖ ^ 2 ∧
    (∏ atom : (incidence root).Atom, (1 +
      ‖((presentations root p atom).incomingPhasePair (stateCopy root state).1).1.2 -
        ((presentations root p atom).incomingPhasePair (stateCopy root state).1).2.2‖)) =
      ∏ atom : M.Atom, (1 + ‖((p atom).incomingPhasePair state.1).1.2 -
        ((p atom).incomingPhasePair state.1).2.2‖) := by
  have starRead (edge : Definition73StarEdge M) :
      (stateCopy root state).1 ((starEquiv root edge).val) = state.1 edge.val := by
    have identity := congrArg Subtype.val ((starEquiv root).symm_apply_apply edge)
    change originalEdge root ((edgeNaming root).symm (starTarget root edge).val) = edge.val at identity
    exact congrArg state.1 identity
  have stars : (∑ edge : Definition73StarEdge (incidence root),
      ‖((stateCopy root state).1 edge.val).2‖ ^ 2) =
      ∑ edge : Definition73StarEdge M, ‖(state.1 edge.val).2‖ ^ 2 := by
    have reindex := (starEquiv root).sum_comp
      (fun edge : Definition73StarEdge (incidence root) => ‖((stateCopy root state).1 edge.val).2‖ ^ 2)
    simpa only [starRead] using reindex.symm
  have outgoing : (∑ atom : (incidence root).Atom,
      (‖((presentations root p atom).outgoingPhasePair (stateCopy root state).1).1.2‖ ^ 2 +
        ‖((presentations root p atom).outgoingPhasePair (stateCopy root state).1).2.2‖ ^ 2)) =
      ∑ atom : M.Atom, (‖((p atom).outgoingPhasePair state.1).1.2‖ ^ 2 +
        ‖((p atom).outgoingPhasePair state.1).2.2‖ ^ 2) := by
    apply Finset.sum_congr rfl
    intro atom _
    exact congrArg (fun pair : PhasePoint d × PhasePoint d =>
      ‖pair.1.2‖ ^ 2 + ‖pair.2.2‖ ^ 2) (presentation_phasePairs root (p atom) state.1).2
  refine ⟨?_, ?_⟩
  · rw [← potential_eq_ends (incidence_linePathWellFormed root path acyclic)
      (presentations root p) (stateCopy root state), ← potential_eq_ends path p state]
    unfold potential
    rw [stars, outgoing]
  · apply Finset.prod_congr rfl
    intro atom _
    exact congrArg (fun pair : PhasePoint d × PhasePoint d =>
      (1 : ℝ) + ‖pair.1.2 - pair.2.2‖) (presentation_phasePairs root (p atom) state.1).1

/-- On the actual regularized native source, BOTH budgets read the SAME
original recovered state, at EVERY supplied original fixed root. This
makes no assertion on independently sampled arbitrary copied parameters. -/
theorem ae_retained_original_gaussian_speed_readback {M : RawIncidence}
    (root : FixedTopEdge M) (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (schedule : M.Definition73AtomLinearization)
    (uniqueFixed : ∀ edge : M.Edge, M.edgeForm edge = .nonemptyEnd .fixed → edge = root.1.1)
    (p : M.Definition73AtomBranchPresentationFamily) (d : ℕ)
    {epsilon : ℝ} (positive : 0 < epsilon) (fixed : FixedTopPhase d M) :
    ∀ᵐ state ∂retainedFixedTopKernel (Section14RootSegment.schedule root schedule)
      (incidence_linePathWellFormed root path acyclic) (presentations root p)
      epsilon (fun _ => fixed root),
      ((∑ edge ∈ (incidence root).bottomEndEdges, ‖(state.1 edge).2‖ ^ 2) -
        ∑ edge ∈ (incidence root).fixedEndEdges, ‖(state.1 edge).2‖ ^ 2) =
        (∑ edge ∈ M.bottomEndEdges, ‖((stateRecover root state).1 edge).2‖ ^ 2) -
          ∑ edge ∈ M.fixedEndEdges, ‖((stateRecover root state).1 edge).2‖ ^ 2 ∧
      (∏ atom : (incidence root).Atom, (1 + ‖((presentations root p atom).incomingPhasePair state.1).1.2 -
        ((presentations root p atom).incomingPhasePair state.1).2.2‖)) =
        ∏ atom : M.Atom, (1 + ‖((p atom).incomingPhasePair (stateRecover root state).1).1.2 -
          ((p atom).incomingPhasePair (stateRecover root state).1).2.2‖) := by
  rw [retainedFixedTopKernel_nativeComparison root schedule path acyclic uniqueFixed p positive fixed]
  have energyMeasurable (N : RawIncidence) : Measurable
      (fun state : Definition73AllEdgeRealAssociatedVariables d N =>
        (∑ edge ∈ N.bottomEndEdges, ‖(state.1 edge).2‖ ^ 2) -
          ∑ edge ∈ N.fixedEndEdges, ‖(state.1 edge).2‖ ^ 2) := by
    fun_prop
  have speedsMeasurable (N : RawIncidence) (family : N.Definition73AtomBranchPresentationFamily) :
      Measurable (fun state : Definition73AllEdgeRealAssociatedVariables d N =>
        ∏ atom : N.Atom, (1 + ‖((family atom).incomingPhasePair state.1).1.2 -
          ((family atom).incomingPhasePair state.1).2.2‖)) := by
    unfold RawIncidence.Definition73AtomBranchPresentation.incomingPhasePair
    fun_prop
  apply (ae_map_iff (measurable_stateCopy root d).aemeasurable
    ((measurableSet_eq_fun (energyMeasurable (incidence root))
      ((energyMeasurable M).comp (measurable_stateRecover root d))).inter
        (measurableSet_eq_fun (speedsMeasurable (incidence root) (presentations root p))
          ((speedsMeasurable M p).comp (measurable_stateRecover root d))))).mpr
  apply Filter.Eventually.of_forall
  intro state
  change ((∑ edge ∈ (incidence root).bottomEndEdges, ‖((stateCopy root state).1 edge).2‖ ^ 2) -
    ∑ edge ∈ (incidence root).fixedEndEdges, ‖((stateCopy root state).1 edge).2‖ ^ 2) =
      (∑ edge ∈ M.bottomEndEdges, ‖((stateRecover root (stateCopy root state)).1 edge).2‖ ^ 2) -
        ∑ edge ∈ M.fixedEndEdges, ‖((stateRecover root (stateCopy root state)).1 edge).2‖ ^ 2 ∧
    (∏ atom : (incidence root).Atom, (1 +
      ‖((presentations root p atom).incomingPhasePair (stateCopy root state).1).1.2 -
        ((presentations root p atom).incomingPhasePair (stateCopy root state).1).2.2‖)) =
      ∏ atom : M.Atom, (1 + ‖((p atom).incomingPhasePair (stateRecover root (stateCopy root state)).1).1.2 -
        ((p atom).incomingPhasePair (stateRecover root (stateCopy root state)).1).2.2‖)
  rw [stateRecover_stateCopy]
  exact signed_end_and_speed_product_stateCopy root path acyclic p d state

end
end Boltzmann.Molecule.Section14RootSegmentGaussianReadback
