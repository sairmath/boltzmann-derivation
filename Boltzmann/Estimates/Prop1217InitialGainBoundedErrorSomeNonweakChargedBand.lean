module

public import Boltzmann.Estimates.Prop1217InitialGainBoundedErrorSomeNonweakPhysicalSource
public import Boltzmann.Estimates.Prop1217ActualWitnessSplitting
public import Boltzmann.Estimates.Prop1217ActualUniformWitnessGood
public import Boltzmann.Estimates.Prop1217ActualWitnessPorts
public import Boltzmann.Estimates.Prop1213InitialGainActualFourBudgetSourceClauses
public import Boltzmann.Estimates.Prop1213InitialGainActualSourceSourceClauses
public import Boltzmann.Estimates.Prop1213InitialGainOriginalHalfUpperSourceClauses
public import Boltzmann.Estimates.Prop1217ActualTallyOperationSourceClauses
public import Boltzmann.Estimates.Prop1217InitialGainBoundedErrorSomeNonweakPhysicalSourceSourceClauses
public import Boltzmann.Estimates.Prop1217InitialGainBoundedErrorSomeWeakPhysicalSourceSourceClauses

/-!
# Actual 33B credit on the same nonweak band's witness cells

The completed tally of the genuine bounded-error nonweak band may contain
33B pieces. Their literal original velocity/time witnesses produce genuine
context goodness on a measurable witness cell. The end ports, C owners,
distinct edges and nonserial condition are derived from that same witness.

This is the necessary local bridge for extending the sparse charged-tally
consumer beyond its old noB scope. It constructs no second tally, assumes
no support-wide all-good predicate, and does not identify this lower-to-upper
band with the lowest-to-upper half-band. Final refinement, NEWbad and the
single initial-gain factor are subsequent consumers of the same tally.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere
open Classical MeasureTheory Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open MoleculeData.GeneralCutComponents GeneralCutOutputRegular

noncomputable section
attribute [local instance] Classical.propDecidable Classical.decEq

/-- A fixed original 33B witness gives Definition 9.4(3c) throughout the
same cell, including its actual end-pair and literal C-atom owners. -/
theorem q1217_actual_uniform_witness_good_pairB {M : RawIncidence} {d : ℕ}
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic) (regular : M.IsRegular)
    (D : M.SplittingData d) (T : M.proposition1217Tally) (ctx : GoodnessContext d M)
    (epsilon : ctx.epsilon = D.eps)
    (sa : Finset M.Atom × Finset M.Atom) (w : q1217GoodWitness M) (kind : w.kind = 2)
    (nonempty : ctx.restriction.Nonempty)
    (uniform : ∀ z ∈ ctx.restriction, q1217GoodWitnessValid sa.1 sa.2
      (q1217_actual_tally_splittingData (q1217PhysicalStateData D z) T) w) :
    ctx.IsGoodThirtyThreeB ((CutComponent.remainderOf M sa.1).piece sa.2) := by
  rcases w with ⟨kindCode, branch, first, second, third, fixed, left, right⟩
  dsimp only at kind
  subst kindCode
  obtain ⟨z₀, member₀⟩ := nonempty
  obtain ⟨shape, distinct, pair, firstC, secondC, which, leftAt, rightAt,
    different, _far, _time⟩ := uniform z₀ member₀
  have thirdMember : third ∈ sa.2 := by
    rw [pair]
    rcases which with same | same
    · exact Finset.mem_insert.mpr (Or.inl same)
    · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr same))
  have thirdC : M.atomKind third = .C := by
    rcases which with same | same
    · change third = first at same
      rw [same]
      exact firstC
    · change third = second at same
      rw [same]
      exact secondC
  have nonserial : M.atomKind third = .O → ¬ M.SerialPortsAt left right := by
    intro isO
    rw [thirdC] at isO
    exact AtomKind.noConfusion isO
  have ending := q1217_actual_witness_end_pair path acyclic regular sa.1 sa.2
    thirdMember leftAt rightAt different nonserial
  refine ⟨(CutComponent.piece_remainderOf_isThirtyThreeB_iff M path acyclic regular sa.1 sa.2).mpr shape,
    first, second, distinct, ?_, firstC, secondC,
    ⟨third, ?_, left, right, ending, ?_⟩, ?_⟩
  · rw [CutComponent.piece_atoms]
    exact pair
  · rw [CutComponent.piece_atoms]
    exact thirdMember
  · intro z member
    rw [epsilon]
    obtain ⟨_shape, _distinct, _pair, _firstC, _secondC, _which, _leftAt, _rightAt,
      _different, far, _time⟩ := uniform z member
    exact far
  · intro z member
    rw [epsilon]
    obtain ⟨_shape, _distinct, _pair, _firstC, _secondC, _which, _leftAt, _rightAt,
      _different, _far, time⟩ := uniform z member
    exact time

/-- The actual witness dispatcher now needs only no44. Real 33B witnesses
are consumed by the preceding bridge; the remaining original alternatives
reuse the existing actual three/four/pair-A readers unchanged. -/
theorem q1217_actual_uniform_witness_good_except_fortyFour {M : RawIncidence} {d : ℕ}
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic) (regular : M.IsRegular)
    (D : M.SplittingData d) (T : M.proposition1217Tally) (ctx : GoodnessContext d M)
    (epsilon : ctx.epsilon = D.eps)
    (links : ∀ p q : M.Port, D.initialLink (M.portEdge p) (M.portEdge q) →
      LinksEdges ctx.links (M.portEdge p) (M.portEdge q))
    (layers : ∀ n : M.Atom, D.layer n = (ctx.layers.atomLayer n).val)
    {i : ℕ} {sa : Finset M.Atom × Finset M.Atom} (atIndex : T.steps[i]? = some sa)
    (no44 : ¬ M.PieceIsFortyFour sa.1 sa.2)
    (w : q1217GoodWitness M) (nonempty : ctx.restriction.Nonempty)
    (uniform : ∀ z ∈ ctx.restriction, q1217GoodWitnessValid sa.1 sa.2
      (q1217_actual_tally_splittingData (q1217PhysicalStateData D z) T) w) :
    ctx.IsGood ((q1217TallyComponents T).take i)
      ((CutComponent.remainderOf M sa.1).piece sa.2) := by
  by_cases pairB : w.kind = 2
  · exact Or.inr (Or.inr (Or.inl (q1217_actual_uniform_witness_good_pairB
      path acyclic regular D T ctx epsilon sa w pairB nonempty uniform)))
  · rcases w with ⟨kind, branch, first, second, third, fixed, left, right⟩
    fin_cases kind
    · exact Or.inl (q1217_actual_uniform_witness_good_three path acyclic regular D T ctx
        epsilon links atIndex _ rfl nonempty uniform)
    · exact Or.inr (Or.inl (q1217_actual_uniform_witness_good_pairA path acyclic regular D T ctx
        epsilon layers sa _ rfl nonempty uniform))
    · exact (pairB rfl).elim
    · obtain ⟨z, member⟩ := nonempty
      exact (no44 (uniform z member).1).elim
    · exact Or.inr (Or.inr (Or.inr (Or.inr
        (q1217_actual_uniform_witness_good_four path acyclic regular D T ctx
          epsilon links atIndex _ rfl nonempty uniform))))

/-- On the SAME literal lower-to-upper band, one actual good 33B point
in the existing measurable witness cell produces a fixed original witness
and genuine context-good 33B throughout that whole cell. Point goodness is
the exact recorded-piece field produced by 144, not a uniform-good premise. -/
private theorem nonweak_band_thirtyThreeB_witness_cell
    (data : MoleculeData) (wf : data.WellFormed) (regular : data.incidence.IsRegular)
    (R : data.layers.Refinement) (lower upper : ThinLayer data.layers.bounds)
    {d : ℕ} (D : data.incidence.SplittingData d) :
    let A := R.atomsThinIcc lower upper
    let band := generalCutOutputData data wf A true
    let bandD := p1218_actual_output_splittingData data wf A true D
    ∀ (T : band.incidence.proposition1217Tally)
      (sa : Finset band.incidence.Atom × Finset band.incidence.Atom),
      sa ∈ T.steps → band.incidence.PieceIsThirtyThreeB sa.1 sa.2 →
    ∀ (code : Fin (q1217ActualWitnessSplitting bandD T sa.1 sa.2).numCases)
      (reference : Definition94Variables d band.incidence),
      (q1217ActualWitnessSplitting bandD T sa.1 sa.2).Part code reference →
      band.incidence.IsGoodPiece sa.1 sa.2
        (q1217_actual_tally_splittingData (q1217PhysicalStateData bandD reference) T) →
    let support := {z | (q1217ActualWitnessSplitting bandD T sa.1 sa.2).Part code z}
    let ctx : GoodnessContext d band.incidence := ⟨D.eps, support, band.links, band.layers⟩
    MeasurableSet support ∧
      ∃ witness : q1217GoodWitness band.incidence,
        (∀ z ∈ support, q1217GoodWitnessValid sa.1 sa.2
          (q1217_actual_tally_splittingData (q1217PhysicalStateData bandD z) T) witness) ∧
        ctx.IsGoodThirtyThreeB ((CutComponent.remainderOf band.incidence sa.1).piece sa.2) := by
  intro A band bandD T sa _entry shape code reference referencePart good support ctx
  have wfBand := generalCutOutputData_wellFormed data wf A true
  have regularBand := generalCutOutputData_isRegular data wf A regular true
  obtain ⟨witness, uniform⟩ := q1217_actual_witness_splitting_uniform bandD T sa.1 sa.2
    code reference referencePart good
  have kind : witness.kind = 2 := by
    have valid := uniform reference referencePart
    rcases witness with ⟨kindCode, branch, first, second, third, fixed, left, right⟩
    fin_cases kindCode
    · obtain ⟨single, degree, _fixed, _cases⟩ := valid
      exact False.elim (band.incidence.false_of_pieceIsSinglePair ⟨first, single, degree⟩
        (band.incidence.pieceIsPairOfDegree_of_pieceIsThirtyThree shape.1))
    · exact False.elim (shape.2 valid.1)
    · rfl
    · exact False.elim (band.incidence.false_of_pieceIsPairOfDegree
        (band.incidence.pieceIsPairOfDegree_of_pieceIsThirtyThree shape.1)
        (band.incidence.pieceIsPairOfDegree_of_pieceIsFortyFour valid.1) (by decide))
    · obtain ⟨single, degree, _cases⟩ := valid
      exact False.elim (band.incidence.false_of_pieceIsSinglePair ⟨first, single, degree⟩
        (band.incidence.pieceIsPairOfDegree_of_pieceIsThirtyThree shape.1))
  refine ⟨?_, witness, (fun z member => uniform z member), ?_⟩
  · exact (q1217_actual_witness_splitting_measurable bandD T sa.1 sa.2)
      (measurableSet_singleton code)
  · exact q1217_actual_uniform_witness_good_pairB wfBand.linePathWellFormed wfBand.parentAcyclic
      regularBand bandD T ctx rfl sa witness kind ⟨reference, referencePart⟩
      (fun z member => uniform z member)

/-- Consume the exact recorded 33B goodness field of 144. The actual
native physical reference and its witness-cell code are selected in this
proof, and the same literal band and tally supply all witness ports.
No new good-on-the-cell or count/capacity premise is introduced. -/
theorem q1217_initialGain_nonweak_band_thirtyThreeB_cell_of_actual_good
    (data : MoleculeData) (wf : data.WellFormed) (regular : data.incidence.IsRegular)
    (R : data.layers.Refinement) (lower upper : ThinLayer data.layers.bounds)
    {d : ℕ} (D : data.incidence.SplittingData d) :
    let A := R.atomsThinIcc lower upper
    let band := generalCutOutputData data wf A true
    let bandD := p1218_actual_output_splittingData data wf A true D
    ∀ (T : band.incidence.proposition1217Tally)
      (sa : Finset band.incidence.Atom × Finset band.incidence.Atom),
      sa ∈ T.steps → band.incidence.PieceIsThirtyThreeB sa.1 sa.2 →
      band.incidence.IsGoodPiece sa.1 sa.2 (q1217_actual_tally_splittingData bandD T) →
    let reference : Definition94Variables d band.incidence :=
      (fun edge => (bandD.x edge, bandD.v edge), bandD.t)
    let splitting := q1217ActualWitnessSplitting bandD T sa.1 sa.2
    let code := splitting.subCase reference
    let support := {z | splitting.Part code z}
    let ctx : GoodnessContext d band.incidence := ⟨D.eps, support, band.links, band.layers⟩
    reference ∈ support ∧ MeasurableSet support ∧
      ∃ witness : q1217GoodWitness band.incidence,
        (∀ z ∈ support, q1217GoodWitnessValid sa.1 sa.2
          (q1217_actual_tally_splittingData (q1217PhysicalStateData bandD z) T) witness) ∧
        ctx.IsGoodThirtyThreeB ((CutComponent.remainderOf band.incidence sa.1).piece sa.2) := by
  intro A band bandD T sa entry shape good reference splitting code support ctx
  have referencePart : splitting.Part code reference := rfl
  have referenceData : q1217PhysicalStateData bandD reference = bandD := rfl
  have referenceGood : band.incidence.IsGoodPiece sa.1 sa.2
      (q1217_actual_tally_splittingData (q1217PhysicalStateData bandD reference) T) := by
    rw [referenceData]
    exact good
  exact ⟨referencePart, nonweak_band_thirtyThreeB_witness_cell data wf regular R lower upper D
    T sa entry shape code reference referencePart referenceGood⟩

end
end Boltzmann.HardSphere
