module

public import Boltzmann.HardSphere.CanonicalModifiedCollisionWord

/-!
# The realized canonical word in the original physical labels

Locked source: arXiv:2408.07818v3, Definitions 3.7--3.8 and 3.15,
Definition 4.3 and Appendix A, printed pages 27--30, 35 and 186--188.
Conjugation uses the SAME line labeling, initial clock zero and actual
query clock. The realized word is the already defined canonical list of
actual strictly-past events, not an existential word of equal length.

Mapping each letter by those SAME physical labels gives exactly the
existing chronological physical-pair list. Its graph is therefore the
actual strict event graph through a proved equality of lists; repeated
particle pairs retain their separate original event positions.

The incoming query value does not execute a query-time collision.
No terminal exclusion, molecule reduction, governing-source converse,
oracle, measurable event selection, flow partition or AE claim is made.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

open scoped NNReal

noncomputable section

namespace Boltzmann.HardSphere.ModifiedDynamicsCertificate

open Boltzmann.Molecule

/-- The SAME canonical word realizes the actual physical query, and its
original chronological gate holds on the actual zero-clock input chart. -/
theorem physicalQuery_canonicalPhysicalCollisionWord_of_regularTrajectoryOn
    {M : RawIncidence} {d : ℕ} {epsilon : ℝ}
    {Pro : ModifiedGoverningProperty d M.lineCount epsilon}
    {initial : Configuration d M.lineCount}
    (certificate : ModifiedDynamicsCertificate epsilon Pro initial)
    (labels : NormalizedLineLabeling M) (query : ℝ≥0)
    (regular : RegularTrajectoryOn epsilon certificate.trajectory query) :
    let word := regular.strictPastCanonicalCollisionLineWord labels
    initial ∈ (definition73PhysicalCollisionWordBranch
        certificate.diameter_positive labels 0 (query : ℝ) word).source ∧
      definition73PhysicalCollisionWordBranch certificate.diameter_positive
        labels 0 (query : ℝ) word initial = certificate.trajectory query ∧
      definition73ActualCollisionWordChronologicalGate certificate.diameter_positive
        word 0 (query : ℝ)
          (definition73PhysicalLineClockMeasurableEquiv labels 0 initial) := by
  have realized := certificate.physicalQuery_canonicalCollisionWord_of_regularTrajectoryOn
    labels query regular
  have chart : definition73PhysicalLineClockMeasurableEquiv labels 0 initial =
      (fun line => initial (labels line)) := by
    funext line
    change Kinetic.freeTransport (-0) (initial (labels line)) = _
    rw [neg_zero, Kinetic.freeTransport_zero]
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · change definition73PhysicalLineClockMeasurableEquiv labels 0 initial ∈
      (definition73ActualCollisionWordBranch certificate.diameter_positive
        (regular.strictPastCanonicalCollisionLineWord labels)).source
    rw [chart]
    exact realized.1
  · change (definition73PhysicalLineClockMeasurableEquiv labels (query : ℝ)).symm
      (definition73ActualCollisionWordBranch certificate.diameter_positive
        (regular.strictPastCanonicalCollisionLineWord labels)
        (definition73PhysicalLineClockMeasurableEquiv labels 0 initial)) =
      certificate.trajectory query
    rw [chart, realized.2.1, MeasurableEquiv.symm_apply_apply]
  · rw [chart]
    exact realized.2.2

end Boltzmann.HardSphere.ModifiedDynamicsCertificate

namespace Boltzmann.HardSphere.RegularTrajectoryOn

open Boltzmann.Molecule Boltzmann.Combinatorics

variable {M : RawIncidence} {d : ℕ} {epsilon : ℝ}
    {gamma : RawTrajectory d M.lineCount} {query : ℝ≥0}
    (regular : RegularTrajectoryOn epsilon gamma query)
    (labels : NormalizedLineLabeling M)

/-- Apply the original physical labels to every letter of the realized
canonical line word, without changing order or removing repeated pairs. -/
def strictPastCanonicalCollisionPhysicalWord :
    List {pair : Fin M.lineCount × Fin M.lineCount // pair.1 ≠ pair.2} :=
  (regular.strictPastCanonicalCollisionLineWord labels).map
    (fun pair => ⟨(labels pair.1.1, labels pair.1.2),
      fun equal => pair.2 (labels.injective equal)⟩)

/-- The mapped realized word is literally the SAME ordered actual-event
pair list, with equality at every original event index. -/
theorem strictPastCanonicalCollisionPhysicalWord_eq_orderedPairs :
    regular.strictPastCanonicalCollisionPhysicalWord labels =
      regular.strictPastCollisionOrderedPairs := by
  unfold strictPastCanonicalCollisionPhysicalWord strictPastCanonicalCollisionLineWord
    strictPastCollisionOrderedPairs
  rw [List.map_ofFn]
  apply congrArg List.ofFn
  funext index
  apply Subtype.ext
  apply Prod.ext
  · exact regular.strictPastCollisionLinePair_first_label labels index
  · exact regular.strictPastCollisionLinePair_second_label labels index

/-- The actual strict event graph is the graph of THIS realized word.
Only the proved literal list equality transports the existing event-index
isomorphism; the physical vertices and event finite instance are unchanged. -/
def strictPastCanonicalCollisionPhysicalWordGraphIso :
    @FiniteUndirectedMultigraphIso
      (Fin M.lineCount)
      {event : CollisionOccurrenceOn epsilon gamma query // event.time < query}
      (Fin M.lineCount)
      (Fin (regular.strictPastCanonicalCollisionPhysicalWord labels).length)
      (inferInstance) regular.strictPastCollisionOccurrenceFintype
      (inferInstance) (inferInstance)
      (@strictCollisionEventGraph d M.lineCount epsilon gamma query
        regular.strictPastCollisionOccurrenceFintype)
      (orderedPhysicalCollisionWordGraph
        (regular.strictPastCanonicalCollisionPhysicalWord labels)) := by
  rw [regular.strictPastCanonicalCollisionPhysicalWord_eq_orderedPairs labels]
  exact regular.strictPastCollisionEventGraphIso

/-- The list-equality transport fixes the SAME original physical vertices.
This is proved through the dependent cast, not assumed definitionally. -/
theorem strictPastCanonicalCollisionPhysicalWordGraphIso_vertexEquiv :
    letI := regular.strictPastCollisionOccurrenceFintype
    (regular.strictPastCanonicalCollisionPhysicalWordGraphIso labels).vertexEquiv =
      Equiv.refl (Fin M.lineCount) := by
  letI := regular.strictPastCollisionOccurrenceFintype
  let IsoTo (word : List {pair : Fin M.lineCount × Fin M.lineCount // pair.1 ≠ pair.2}) :
      Type :=
    @FiniteUndirectedMultigraphIso
      (Fin M.lineCount)
      {event : CollisionOccurrenceOn epsilon gamma query // event.time < query}
      (Fin M.lineCount) (Fin word.length)
      (inferInstance) regular.strictPastCollisionOccurrenceFintype
      (inferInstance) (inferInstance)
      (@strictCollisionEventGraph d M.lineCount epsilon gamma query
        regular.strictPastCollisionOccurrenceFintype)
      (orderedPhysicalCollisionWordGraph word)
  have preserved (first second :
      List {pair : Fin M.lineCount × Fin M.lineCount // pair.1 ≠ pair.2})
      (same : first = second) (comparison : IsoTo first) :
      (cast (congrArg IsoTo same) comparison).vertexEquiv = comparison.vertexEquiv := by
    cases same
    rfl
  change (cast (congrArg IsoTo
      (regular.strictPastCanonicalCollisionPhysicalWord_eq_orderedPairs labels).symm)
      regular.strictPastCollisionEventGraphIso).vertexEquiv = Equiv.refl (Fin M.lineCount)
  exact (preserved _ _
    (regular.strictPastCanonicalCollisionPhysicalWord_eq_orderedPairs labels).symm
    regular.strictPastCollisionEventGraphIso).trans
    regular.strictPastCollisionEventGraphIso_vertexEquiv

end Boltzmann.HardSphere.RegularTrajectoryOn

end
