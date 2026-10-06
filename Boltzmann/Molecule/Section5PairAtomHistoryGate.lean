module

public import Boltzmann.Molecule.Section5ActualReductionHistoryGate
public import Boltzmann.HardSphere.Section5AppendStrictCollisionGraph

/-!
# Original atom-time computation of the composed pair gate

The actual native append graph is the disjoint sum of the two original
strict-past atom graphs. Its cap/rank predicate is a finite measurable
partition in both original time tuples. All particles and parallel events
remain, and the incoming query convention is unchanged.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.Molecule
open Classical MeasureTheory Boltzmann.HardSphere Boltzmann.Combinatorics RawIncidence
open scoped NNReal
noncomputable section
attribute [local instance] Fintype.ofFinite

private def appendGraphIso {n m : ℕ} {E E' F F' : Type*}
    [Fintype E] [Fintype E'] [Fintype F] [Fintype F']
    {first : FiniteUndirectedMultigraph (Fin n) E} {first' : FiniteUndirectedMultigraph (Fin n) E'}
    {second : FiniteUndirectedMultigraph (Fin m) F} {second' : FiniteUndirectedMultigraph (Fin m) F'}
    (left : FiniteUndirectedMultigraphIso first first') (right : FiniteUndirectedMultigraphIso second second')
    (leftFixed : left.vertexEquiv = Equiv.refl _) (rightFixed : right.vertexEquiv = Equiv.refl _) :
    FiniteUndirectedMultigraphIso (section5AppendPhysicalGraph first second)
      (section5AppendPhysicalGraph first' second') where
  vertexEquiv := Equiv.refl _
  edgeEquiv := Equiv.sumCongr left.edgeEquiv right.edgeEquiv
  endpoints_map := by
    intro edge
    cases edge with
    | inl edge =>
        change Sym2.map (Fin.castAdd m) (first'.endpoints (left.edgeEquiv edge)) =
          Sym2.map (Equiv.refl _) (Sym2.map (Fin.castAdd m) (first.endpoints edge))
        rw [left.endpoints_map, leftFixed]
        simp only [Sym2.map_map, Equiv.coe_refl, Function.comp_id, Function.id_comp]
    | inr edge =>
        change Sym2.map (Fin.natAdd n) (second'.endpoints (right.edgeEquiv edge)) =
          Sym2.map (Equiv.refl _) (Sym2.map (Fin.natAdd n) (second.endpoints edge))
        rw [right.endpoints_map, rightFixed]
        simp only [Sym2.map_map, Equiv.coe_refl, Function.comp_id, Function.id_comp]

/-- Actual two-molecule reductions compute the complete native pair gate
from their original strict-past C-atoms, without an assumed graph alignment. -/
theorem section5AppendReductionHistoryGate_iff_originalAtoms
    {d : ℕ} {leftData rightData : MoleculeData} {epsilon : ℝ} {tau : ℝ≥0}
    {first : RawTrajectory d leftData.incidence.lineCount}
    {second : RawTrajectory d rightData.incidence.lineCount}
    (left : AssociatedTopologicalReduction leftData epsilon first tau)
    (right : AssociatedTopologicalReduction rightData epsilon second tau)
    (leftC : leftData.incidence.IsCMolecule) (rightC : rightData.incidence.IsCMolecule)
    (query : ℝ≥0) (leftBound : query ≤ associatedTransportTime leftData tau)
    (rightBound : query ≤ associatedTransportTime rightData tau)
    (leftRegular : RegularTrajectoryOn epsilon first query)
    (rightRegular : RegularTrajectoryOn epsilon second query)
    (appendRegular : RegularTrajectoryOn epsilon (toyAppendTrajectory first second) query)
    (disjoint : Disjoint (velocityDiscontinuityTimes first ∩ Set.Icc 0 query)
      (velocityDiscontinuityTimes second ∩ Set.Icc 0 query))
    (reading : Definition43ClusterSizeReading) (Lambda Gamma : ℕ)
    (i j : Fin (leftData.incidence.lineCount + rightData.incidence.lineCount)) :
    appendRegular.section4FiniteHistoryGate reading Lambda Gamma i j ↔
      Section4UnlayeredGraphGate
        (section5AppendPhysicalGraph
          (definition73StrictCollisionAtomPhysicalGraph left.lineParticleEquiv
            left.moleculeWellFormed.definition73AtomBranchPresentationFamily
            (fun atom => (left.events.eventTime atom : ℝ)) query)
          (definition73StrictCollisionAtomPhysicalGraph right.lineParticleEquiv
            right.moleculeWellFormed.definition73AtomBranchPresentationFamily
            (fun atom => (right.events.eventTime atom : ℝ)) query)) reading Lambda Gamma i j := by
  letI := leftRegular.strictPastCollisionOccurrenceFintype
  letI := rightRegular.strictPastCollisionOccurrenceFintype
  letI := appendRegular.strictPastCollisionOccurrenceFintype
  let leftIso := leftRegular.strictPastCollisionEventGraphIso.trans
    (left.section5HistoryWordGraphIso_originalAtoms leftC query leftBound leftRegular)
  let rightIso := rightRegular.strictPastCollisionEventGraphIso.trans
    (right.section5HistoryWordGraphIso_originalAtoms rightC query rightBound rightRegular)
  let comparison := appendRegular.strictPastCollisionEventGraphIso.symm.trans
    ((section5AppendStrictCollisionGraphIso leftRegular rightRegular appendRegular disjoint).symm.trans
      (appendGraphIso leftIso rightIso rfl rfl))
  exact section4UnlayeredGraphGate_iso_iff comparison reading Lambda Gamma i j

/-- The two original time tuples and a measurable query make the exact
disjoint physical atom graph gate measurable; no graph selector is needed. -/
theorem measurableSet_section5PairAtomHistoryGate
    {X : Type*} [MeasurableSpace X] {left right : RawIncidence}
    (leftLabels : NormalizedLineLabeling left) (rightLabels : NormalizedLineLabeling right)
    (leftPresentations : left.Definition73AtomBranchPresentationFamily)
    (rightPresentations : right.Definition73AtomBranchPresentationFamily)
    (leftTimes : X → Definition73RealAtomTimes left) (rightTimes : X → Definition73RealAtomTimes right)
    (query : X → ℝ≥0) (leftMeasurable : Measurable leftTimes)
    (rightMeasurable : Measurable rightTimes) (queryMeasurable : Measurable query)
    (reading : Definition43ClusterSizeReading) (Lambda Gamma : ℕ)
    (i j : Fin (left.lineCount + right.lineCount)) :
    MeasurableSet {point | Section4UnlayeredGraphGate
      (section5AppendPhysicalGraph
        (definition73StrictCollisionAtomPhysicalGraph leftLabels leftPresentations (leftTimes point) (query point))
        (definition73StrictCollisionAtomPhysicalGraph rightLabels rightPresentations (rightTimes point) (query point)))
      reading Lambda Gamma i j} := by
  apply measurableSet_of_finiteHistoryTests
    (fun point (atom : left.CollisionAtom ⊕ right.CollisionAtom) =>
      match atom with
      | .inl atom => 0 ≤ leftTimes point atom.1 ∧ leftTimes point atom.1 < (query point : ℝ)
      | .inr atom => 0 ≤ rightTimes point atom.1 ∧ rightTimes point atom.1 < (query point : ℝ))
  · intro atom
    cases atom with
    | inl atom =>
        exact (measurableSet_le measurable_const ((measurable_pi_apply atom.1).comp leftMeasurable)).inter
          (measurableSet_lt ((measurable_pi_apply atom.1).comp leftMeasurable) queryMeasurable.coe_nnreal_real)
    | inr atom =>
        exact (measurableSet_le measurable_const ((measurable_pi_apply atom.1).comp rightMeasurable)).inter
          (measurableSet_lt ((measurable_pi_apply atom.1).comp rightMeasurable) queryMeasurable.coe_nnreal_real)
  · intro original point same
    let leftIso := originalAtomGraphIso_of_same_strictMask leftLabels leftPresentations
      (leftTimes original) (leftTimes point) (query original) (query point) (fun atom => same (.inl atom))
    let rightIso := originalAtomGraphIso_of_same_strictMask rightLabels rightPresentations
      (rightTimes original) (rightTimes point) (query original) (query point) (fun atom => same (.inr atom))
    exact section4UnlayeredGraphGate_iso_iff (appendGraphIso leftIso rightIso rfl rfl)
      reading Lambda Gamma i j

end
end Boltzmann.Molecule
