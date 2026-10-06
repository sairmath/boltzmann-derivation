module

public import Boltzmann.Molecule.Cutting.Section15BadPrefixAfterEvent
public import Boltzmann.Molecule.Cutting.Section15WordLiteralPartition
public import Boltzmann.Molecule.Section15WordComponentBounds

/-!
# The SAME first-bad component before and after the midpoint presentation

Source: (5.96)--(5.97). At any selected original event index, construct
the complete component of its SAME first physical participant in the
actual after-event history. The molecule is proved equal to the existing
literal take(i+1) component with the original prefix-index clocks. Thus
the new physical endpoint does not choose a different component, reorder
events, move layers, or identify only aggregate graph ranks.

This is an original-data equality. It supplies no exact-root representative,
spectator padding, time splice, or equation-(3.20) factorization.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true
set_option quotPrecheck false

namespace Boltzmann.HardSphere.RegularTrajectoryOn
noncomputable section
open Classical Boltzmann.Molecule RawIncidence ComponentRestrictionConstruction
open scoped NNReal

private theorem componentData_congr {N : ℕ}
    {word firstWord : List {pair : Fin N × Fin N // pair.1 ≠ pair.2}}
    (sameWord : word = firstWord) (ell : ℕ) (ellPositive : 1 ≤ ell) (tau : PositiveLayerWidth)
    (times : Fin word.length → ℝ≥0) (firstTimes : Fin firstWord.length → ℝ≥0)
    (bounded : ∀ event, times event ≤ (ell : ℝ≥0) * tau.1)
    (firstBounded : ∀ event, firstTimes event ≤ (ell : ℝ≥0) * tau.1)
    (chronological : StrictMono times) (firstChronological : StrictMono firstTimes)
    (sameTimes : ∀ event, times event = firstTimes (Fin.cast (congrArg List.length sameWord) event))
    (particle : Fin N) :
    section15WordComponentData word ell ellPositive tau times bounded chronological particle =
      section15WordComponentData firstWord ell ellPositive tau firstTimes firstBounded firstChronological particle := by
  subst firstWord
  have clocks : times = firstTimes := funext (fun event => by simpa only [Fin.cast_refl, id_eq] using sameTimes event)
  subst firstTimes
  rfl

variable {d N : ℕ} {epsilon : ℝ} {gamma : RawTrajectory d N} {query : ℝ≥0}
  (regular : RegularTrajectoryOn epsilon gamma query)
  (ell : ℕ) (ellPositive : 1 ≤ ell) (tau : PositiveLayerWidth)
  (queryBound : query ≤ (ell : ℝ≥0) * tau.1) (index : Fin regular.strictPastCollisionCount)

local notation "early" => regular.section15AfterEventRegular index
local notation "earlyBound" => (regular.section15AfterEventQuery_lt_query index).le.trans queryBound
local notation "source" => (early).strictPastCollisionWordMoleculeData ell ellPositive tau earlyBound
local notation "wf" => (early).strictPastCollisionWordMoleculeData_wellFormed ell ellPositive tau earlyBound
local notation "particle" => (regular.strictPastCollisionOrderedPair index).1.1

/-- The actual component contains the selected event's ORIGINAL first particle. -/
def section15FirstBadWordCuttingComponent : (source).incidence.MoleculeComponent :=
  (source).incidence.moleculeComponentOfLine (wf).lineEndWellFormed
    (physicalCollisionWordLineEquivIdentity (early).strictPastCollisionOrderedPairs particle)

/-- The canonical SAME-history, including-event component used for cutting. -/
def section15FirstBadWordCuttingData : MoleculeData :=
  componentRestrictionData source wf
    {regular.section15FirstBadWordCuttingComponent ell ellPositive tau queryBound index}

theorem section15FirstBadWordCuttingData_wellFormed :
    (regular.section15FirstBadWordCuttingData ell ellPositive tau queryBound index).WellFormed :=
  (canonicalComponentRestrictionRealization wf
    {regular.section15FirstBadWordCuttingComponent ell ellPositive tau queryBound index}).targetWellFormed

theorem section15FirstBadWordCuttingData_full :
    (regular.section15FirstBadWordCuttingData ell ellPositive tau queryBound index).IsFull :=
  section15Component_full wf
    {regular.section15FirstBadWordCuttingComponent ell ellPositive tau queryBound index}
    (physicalCollisionWordRawIncidence_isFull (early).strictPastCollisionOrderedPairs)

theorem section15FirstBadWordCuttingData_lowestLayer :
    (regular.section15FirstBadWordCuttingData ell ellPositive tau queryBound index).layers.bounds.ellLo = 1 := rfl

/-- Complete data equality with the earlier first-bad prefix construction:
same entries, literal prefix clocks, all ports, edge forms, layers and links. -/
theorem section15FirstBadWordCuttingData_eq_prefix :
    let entries := regular.strictPastCollisionOrderedPairs.take (index.val + 1)
    let inclusion : Fin entries.length → Fin regular.strictPastCollisionOrderedPairs.length :=
      Fin.castLE (by rw [List.length_take]; exact min_le_right _ _)
    let times := fun event => regular.strictPastCollisionTime
      (Fin.cast regular.strictPastCollisionOrderedPairs_length (inclusion event))
    let bounded := fun event => (regular.strictPastCollisionTime_spec
      (Fin.cast regular.strictPastCollisionOrderedPairs_length (inclusion event))).2.le.trans queryBound
    let chronological : StrictMono times := by
      intro first second before
      exact regular.strictMono_strictPastCollisionTime before
    regular.section15FirstBadWordCuttingData ell ellPositive tau queryBound index =
      section15WordComponentData entries ell ellPositive tau times bounded chronological particle := by
  dsimp only
  let earlierTimes := fun event : Fin (early).strictPastCollisionOrderedPairs.length =>
    (early).strictPastCollisionTime (Fin.cast (early).strictPastCollisionOrderedPairs_length event)
  have earlierOrder : StrictMono earlierTimes := by
    intro first second before
    exact (early).strictMono_strictPastCollisionTime before
  change section15WordComponentData (early).strictPastCollisionOrderedPairs ell ellPositive tau
    earlierTimes _ earlierOrder particle = _
  apply componentData_congr (regular.section15AfterEventQuery_word index)
  intro event
  have clock := (early).strictPastCollisionTime_castLE regular
    (regular.section15AfterEventQuery_lt_query index).le
    (Fin.cast (early).strictPastCollisionOrderedPairs_length event)
  exact clock

/-- Actual particle count is that of the literal original including-event
prefix component, not a larger ambient spectator carrier. -/
theorem section15FirstBadWordCuttingData_particle_count :
    (regular.section15FirstBadWordCuttingData ell ellPositive tau queryBound index).incidence.particleLineNumber =
      Fintype.card ((orderedPhysicalCollisionWordGraph
        (regular.strictPastCollisionOrderedPairs.take (index.val + 1))).ComponentVertex
        ((orderedPhysicalCollisionWordGraph
          (regular.strictPastCollisionOrderedPairs.take (index.val + 1))).componentOf particle)) := by
  rw [regular.section15FirstBadWordCuttingData_eq_prefix ell ellPositive tau queryBound index]
  exact section15WordComponentData_particle_count _ _ _ _ _ _ _ _

/-- Exact original recollision rank of that same prefix component. -/
theorem section15FirstBadWordCuttingData_recollision :
    (regular.section15FirstBadWordCuttingData ell ellPositive tau queryBound index).incidence.recollisionNumber
        (regular.section15FirstBadWordCuttingData_wellFormed ell ellPositive tau queryBound index).bondOrientation
        Finset.univ =
      ((orderedPhysicalCollisionWordGraph
        (regular.strictPastCollisionOrderedPairs.take (index.val + 1))).componentSubgraph
        ((orderedPhysicalCollisionWordGraph
          (regular.strictPastCollisionOrderedPairs.take (index.val + 1))).componentOf particle)).circuitRank := by
  conv_rhs => rw [← regular.section15AfterEventQuery_word index]
  let earlierTimes := fun event : Fin (early).strictPastCollisionOrderedPairs.length =>
    (early).strictPastCollisionTime (Fin.cast (early).strictPastCollisionOrderedPairs_length event)
  have earlierOrder : StrictMono earlierTimes := by
    intro first second before
    exact (early).strictMono_strictPastCollisionTime before
  exact section15WordComponentData_recollision (early).strictPastCollisionOrderedPairs
    ell ellPositive tau earlierTimes
    (fun event => ((early).strictPastCollisionTime_spec
      (Fin.cast (early).strictPastCollisionOrderedPairs_length event)).2.le.trans earlyBound)
    earlierOrder particle

end
end Boltzmann.HardSphere.RegularTrajectoryOn
