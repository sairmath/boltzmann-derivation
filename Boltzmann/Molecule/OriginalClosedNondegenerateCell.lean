module

public import Boltzmann.Molecule.OriginalTwoContactGapBoundary
public import Boltzmann.Molecule.OriginalNondegenerateFrontier

/-!
# The printed closed-gap convention under the actual original joint source


Locked Proposition 9.3(2)/(9.23), printed 78--82, uses non-strict lower
gap bounds. The strict event complementary to the existing weak predicates
differs only on the actual positive clock/incident-velocity level sets.
Those levels are null under the SAME original two-contact joint source,
not by restricting ambient almost-everywhere information to that source.

All original edges, fixed labels, signed clocks, genuine presentations and
the canonical exponent are retained. Closedness and the frontier inclusion
are topological; the indicator identity uses the proved actual source law.
No finite total mass, test integrability, supplied boundary nullity, profile
convergence or every-prescribed-fixed-fiber assertion is introduced.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.OriginalClosedNondegenerateCell

open MeasureTheory

noncomputable section

/-- The literal non-strict clock and ALL distinct incident-edge velocity
lower bounds of (9.23), on the original all-edge/signed-time carrier. -/
def cell {M : RawIncidence} {d : ℕ} (F G : M.Atom) (epsilon : ℝ) :
    Set (Definition73AllEdgeRealAssociatedVariables d M) :=
  {state | epsilon ^ RawIncidence.upsilon d ≤ |state.2 F - state.2 G| ∧
    ∀ (atom : M.Atom) (edge edge' : M.Edge), edge ≠ edge' →
      (∃ side, M.EdgeAtAtomOnSide atom side edge) →
      (∃ side, M.EdgeAtAtomOnSide atom side edge') →
      epsilon ^ RawIncidence.upsilon d ≤ ‖(state.1 edge).2 - (state.1 edge').2‖}

/-- Every coordinate lower bound is closed. -/
theorem isClosed_cell {M : RawIncidence} {d : ℕ}
    (F G : M.Atom) (epsilon : ℝ) : IsClosed (cell (d := d) F G epsilon) := by
  unfold cell
  simp only [Set.ofPred_and, Set.ofPred_forall]
  refine (isClosed_le continuous_const (by fun_prop)).inter ?_
  refine isClosed_iInter fun atom =>
    isClosed_iInter fun edge =>
    isClosed_iInter fun edge' =>
    isClosed_iInter fun _ =>
    isClosed_iInter fun _ =>
    isClosed_iInter fun _ => ?_
  exact isClosed_le continuous_const (by fun_prop)

/-- The closed convention is Borel without any source assumption. -/
theorem measurableSet_cell {M : RawIncidence} {d : ℕ}
    (F G : M.Atom) (epsilon : ℝ) : MeasurableSet (cell (d := d) F G epsilon) :=
  (isClosed_cell F G epsilon).measurableSet

/-- Strict separation implies the printed non-strict lower bounds. -/
theorem strict_cell_subset {M : RawIncidence} {d : ℕ}
    (F G : M.Atom) (epsilon : ℝ) :
    OriginalPointwiseNondegenerateCell.cell (d := d) F G epsilon ⊆ cell F G epsilon := by
  intro state member
  exact ⟨member.1.le, fun atom edge edge' different incident incident' =>
    (member.2 atom edge edge' different incident incident').le⟩

private theorem mem_strict_of_away
    {M : RawIncidence} {d : ℕ} (F G : M.Atom) (epsilon : ℝ)
    (state : Definition73AllEdgeRealAssociatedVariables d M)
    (member : state ∈ cell F G epsilon)
    (away : ¬ (|state.2 F - state.2 G| = epsilon ^ RawIncidence.upsilon d ∨
      ∃ (atom : M.Atom) (edge edge' : M.Edge),
        edge ≠ edge' ∧ edge ∈ M.edgesAtAtom atom ∧ edge' ∈ M.edgesAtAtom atom ∧
        ‖(state.1 edge).2 - (state.1 edge').2‖ = epsilon ^ RawIncidence.upsilon d)) :
    state ∈ OriginalPointwiseNondegenerateCell.cell F G epsilon := by
  refine ⟨lt_of_le_of_ne member.1 ?_, ?_⟩
  · exact Ne.symm (fun equality => away (Or.inl equality))
  · intro atom edge edge' different incident incident'
    apply lt_of_le_of_ne (member.2 atom edge edge' different incident incident')
    apply Ne.symm
    intro equality
    obtain ⟨side, atEdge⟩ := incident
    obtain ⟨side', atEdge'⟩ := incident'
    exact away (Or.inr ⟨atom, edge, edge', different,
      M.mem_edgesAtAtom_of_edgeAtAtomOnSide atEdge,
      M.mem_edgesAtAtom_of_edgeAtAtomOnSide atEdge', equality⟩)

/-- The closed convention has no frontier away from the same literal
positive gap levels. This statement itself is only topological. -/
theorem frontier_cell_subset_gap_levels {M : RawIncidence} {d : ℕ}
    (F G : M.Atom) (epsilon : ℝ) :
    frontier (cell (d := d) F G epsilon) ⊆
      {state : Definition73AllEdgeRealAssociatedVariables d M |
        |state.2 F - state.2 G| = epsilon ^ RawIncidence.upsilon d ∨
        ∃ (atom : M.Atom) (edge edge' : M.Edge),
          edge ≠ edge' ∧ edge ∈ M.edgesAtAtom atom ∧ edge' ∈ M.edgesAtAtom atom ∧
          ‖(state.1 edge).2 - (state.1 edge').2‖ = epsilon ^ RawIncidence.upsilon d} := by
  intro state atFrontier
  have member : state ∈ cell F G epsilon := by
    have atClosure := atFrontier.1
    rwa [(isClosed_cell F G epsilon).closure_eq] at atClosure
  by_contra away
  have strict := mem_strict_of_away F G epsilon state member away
  have atStrictInterior :
      state ∈ interior (OriginalPointwiseNondegenerateCell.cell F G epsilon) := by
    rwa [(OriginalPointwiseNondegenerateCell.isOpen_cell F G epsilon).interior_eq]
  exact atFrontier.2 (interior_mono (strict_cell_subset F G epsilon) atStrictInterior)

/-- Arbitrary SAME signed tests have AE-equal strict and closed indicators
under the actual original scheduled joint measure. No measurability or L1
premise on the test and no conditional fixed-fiber assertion are needed. -/
theorem indicator_strict_ae_eq_closed
    {d : ℕ} (data : MoleculeData) (wellFormed : data.WellFormed)
    (F G : data.incidence.Atom) (different : F ≠ G)
    (exhaustive : ∀ atom : data.incidence.Atom, atom = F ∨ atom = G)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (bond : data.incidence.Edge) (parent : data.incidence.ParentVia bond F G)
    (uniqueBond : ∀ edge : data.incidence.Edge,
      data.incidence.edgeForm edge = .bond → edge = bond)
    (noEmpty : ∀ edge : data.incidence.Edge, data.incidence.edgeForm edge ≠ .emptyEnd)
    (schedule : data.incidence.Definition73AtomLinearization)
    (hCF : data.incidence.atomKind F = .C) (hCG : data.incidence.atomKind G = .C)
    (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon)
    (Q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ) :
    (OriginalPointwiseNondegenerateCell.cell F G epsilon).indicator Q =ᵐ[
      schedule.definition73ScheduledRegularJointMeasure presentations epsilon]
      (cell F G epsilon).indicator Q := by
  classical
  have away := measure_eq_zero_iff_ae_notMem.mp
    (OriginalTwoContactGapBoundary.joint_gap_boundary_eq_zero data wellFormed F G
      different exhaustive presentations bond parent uniqueBond noEmpty schedule hCF hCG
      hd he (Real.rpow_pos_of_pos he (RawIncidence.upsilon d)))
  filter_upwards [away] with state outside
  have sameMembership :
      state ∈ OriginalPointwiseNondegenerateCell.cell F G epsilon ↔
        state ∈ cell F G epsilon :=
    ⟨fun member => strict_cell_subset F G epsilon member, fun member =>
      mem_strict_of_away F G epsilon state member outside⟩
  by_cases member : state ∈ OriginalPointwiseNondegenerateCell.cell F G epsilon
  · rw [Set.indicator_of_mem member, Set.indicator_of_mem (sameMembership.mp member)]
  · rw [Set.indicator_of_notMem member,
      Set.indicator_of_notMem (fun inside => member (sameMembership.mpr inside))]

end

end Boltzmann.Molecule.OriginalClosedNondegenerateCell
