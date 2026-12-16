module

public import Boltzmann.Molecule.Definition317GeometricGateNormalForm
public import Boltzmann.Molecule.Section5LayerCutActualPast

/-!
# Every residual physical pair belongs to the actual current layer

If a relative geometric candidate omits an actually past atom, each line
through that atom still has an actual event outside the strict past. The
proved linewise event bijection gives equal finite counts; exhaustion of
the actual line would otherwise force the omitted atom to be retained.

For an original lower-open, upper-closed layer query, a past event and such
a future event bracket that layer. The original lifespan conditions then
put both particles of every initial-past residual in the SAME current
layer. No repeated-pair identity, global prefix equality, geometric source
restriction or residual exclusion is inferred.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Definition317ResidualActiveLines
open Classical Boltzmann.HardSphere
open Definition317RelativeActualLineEvents Definition317GeometricGateNormalForm
open MoleculeData.Section5LayerCutGoverning
open scoped NNReal
noncomputable section

variable {d : ℕ} {ambient : MoleculeData} {epsilon : ℝ} {tau query : ℝ≥0}
variable {labels : NormalizedLineLabeling ambient.incidence}
variable {gamma : RawTrajectory d ambient.incidence.lineCount}
variable (admissible : AdmissibleTrajectory epsilon gamma)
variable {candidate : CompletedPrescribedCMoleculeReductionCandidate epsilon
  (historyFreeContinuation (restrictTrajectory gamma query)) tau query}
variable {completed : AtomSubmolecule ambient}
variable (relative : CompletedPrescribedCandidateSubmoleculeRealization labels candidate completed)
variable (whole : AssociatedTopologicalReduction ambient epsilon gamma tau)
variable (onlyC : ambient.IsCMolecule) (bounded : query ≤ associatedTransportTime ambient tau)
variable (named : whole.lineParticleEquiv = labels)

include admissible relative onlyC bounded named in
/-- Every line through an omitted original atom has an actual uncompleted
atom. This follows from the genuine event bijection's per-line count,
not an identification of individual candidate and original atoms. -/
theorem omitted_line_has_future
    {atom : ambient.incidence.Atom} (omitted : atom ∉ completed)
    {line : ambient.incidence.Line} (onLine : ambient.incidence.AtomOnLine atom line) :
    ∃ future : ambient.incidence.Atom,
      ambient.incidence.AtomOnLine future line ∧ future ∉ whole.completedBefore query := by
  by_contra none
  push Not at none
  have allPast : whole.completedBefore query ∩ ambient.incidence.atomsOnLine line =
      ambient.incidence.atomsOnLine line := by
    ext current
    simp only [Finset.mem_inter]
    exact and_iff_right_of_imp (fun on => none current ((ambient.incidence.mem_atomsOnLine _ _).mp on))
  have card := card_retained_atoms_on_line_eq_actual admissible relative whole onlyC bounded named line
  rw [allPast] at card
  have full := Finset.eq_of_subset_of_card_le
    (Finset.inter_subset_right (s₁ := completed) (s₂ := ambient.incidence.atomsOnLine line)) card.ge
  have retained : atom ∈ completed ∩ ambient.incidence.atomsOnLine line := by
    rw [full]
    exact (ambient.incidence.mem_atomsOnLine _ _).mpr onLine
  exact omitted (Finset.mem_inter.mp retained).1

include admissible relative onlyC bounded named in
/-- An omitted actual-past atom's line occurs in the original current
layer: actual past and future event layers bracket the query's layer.
The query retains the original lower-open, upper-closed convention. -/
theorem omitted_past_line_occursAt
    {atom : ambient.incidence.Atom} (omitted : atom ∉ completed)
    (past : atom ∈ whole.completedBefore query)
    {line : ambient.incidence.Line} (onLine : ambient.incidence.AtomOnLine atom line)
    (layer : AtomLayer ambient.layers.bounds)
    (afterLower : (((layer.1 - ambient.layers.bounds.ellLo : ℕ) : ℝ≥0) * tau) < query)
    (beforeUpper : query ≤ (((layer.1 - ambient.layers.bounds.ellLo + 1 : ℕ) : ℝ≥0) * tau)) :
    line ∈ ambient.layers.linesOccurringAt layer := by
  obtain ⟨future, futureOn, futureNotPast⟩ :=
    omitted_line_has_future admissible relative whole onlyC bounded named omitted onLine
  have pastTime : whole.events.eventTime atom < query := (Finset.mem_filter.mp past).2
  have futureTime : query ≤ whole.events.eventTime future := by
    apply not_lt.mp
    intro before
    exact futureNotPast (Finset.mem_filter.mpr ⟨Finset.mem_univ _, before⟩)
  have pastLayer : (ambient.layers.atomLayer atom).1 ≤ layer.1 := by
    by_contra denied
    exact (not_lt_of_ge (query_le_eventTime_of_upper_layer ambient layer whole query beforeUpper
      (lt_of_not_ge denied))) pastTime
  have futureLayer : layer.1 ≤ (ambient.layers.atomLayer future).1 := by
    by_contra denied
    exact (not_lt_of_ge futureTime) (eventTime_lt_query_of_lower_layer ambient layer whole query afterLower
      (lt_of_not_ge denied))
  have pastSpan := whole.moleculeWellFormed.layerWellFormed.atomsWithinLifespans onLine
  have futureSpan := whole.moleculeWellFormed.layerWellFormed.atomsWithinLifespans futureOn
  apply (ambient.layers.mem_linesOccurringAt layer line).mpr
  apply (ambient.layers.lineOccursAt_iff_endpointIndex line layer).mpr
  exact ⟨pastSpan.1.trans pastLayer, futureLayer.trans
    ((FinishLayer.contains_iff_le_endpointIndex _ _).mp futureSpan.2)⟩

include admissible onlyC bounded named in
/-- Every initial-past residual uses TWO original lines actually occurring
in the current layer, with exactly the same original unordered physical
pair. This supplies the physical carrier for whole/piece residual transfer;
it does not yet transfer the geometric candidate itself. -/
theorem initialPastResidual_pair_occursAt
    (layer : AtomLayer ambient.layers.bounds)
    (afterLower : (((layer.1 - ambient.layers.bounds.ellLo : ℕ) : ℝ≥0) * tau) < query)
    (beforeUpper : query ≤ (((layer.1 - ambient.layers.bounds.ellLo + 1 : ℕ) : ℝ≥0) * tau))
    (pair : DistinctParticlePair ambient.incidence.lineCount)
    (residual : InitialPastResidual labels whole query pair) :
    ∃ first second : ambient.incidence.Line,
      pair.1 = Sym2.mk (labels first) (labels second) ∧
      first ∈ ambient.layers.linesOccurringAt layer ∧
      second ∈ ambient.layers.linesOccurringAt layer := by
  obtain ⟨selected, geometry, atom, ready, atPair, _initial, past⟩ := residual
  rcases geometry with zero | ⟨candidate, ⟨relative⟩⟩
  · have before : whole.events.eventTime atom < query := (Finset.mem_filter.mp past).2
    simp only [zero.1, not_lt_zero] at before
  · obtain ⟨first, second, pairEq, firstOn, secondOn⟩ := atPair
    exact ⟨first, second, pairEq,
      omitted_past_line_occursAt admissible relative whole onlyC bounded named ready.2.1 past firstOn
        layer afterLower beforeUpper,
      omitted_past_line_occursAt admissible relative whole onlyC bounded named ready.2.1 past secondOn
        layer afterLower beforeUpper⟩

end
end Boltzmann.Molecule.Definition317ResidualActiveLines
