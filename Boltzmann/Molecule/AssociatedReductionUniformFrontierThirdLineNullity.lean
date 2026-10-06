module

public import Boltzmann.Molecule.ActualCollisionWordUniformThirdLineNullity
public import Boltzmann.Molecule.AssociatedReductionBoundedCollisionWord
public import Boltzmann.Molecule.AssociatedReductionPhysicalNullImage

/-!
# One physical initial AE set for all actual reduction frontiers

Locked source: arXiv:2408.07818v3, Definitions 3.7--3.8, Remark 3.24
and Appendix A, printed pages 27--28, 33 and 186--188. The fixed source
molecule, width and ORIGINAL normalized physical particle count determine
the clock origin before the physical initial AE assertion. Every genuine
normalized label bijection has a volume-preserving physical-to-line chart.
The finite label family and countable genuine word family therefore give
ONE physical full-volume set before all labels, words and actual reductions.

For ANY actual C/O reduction starting at such an initial configuration,
its original absolute bottom is proved to equal its OWN physical clock
chart. Every scheduled prefix is represented by the existing bounded
source-admissible genuine collision word: C-atoms supply actual strict
contacts and O-atoms leave the tuple unchanged. Hence all those actual
frontiers avoid the literal third-line contact sets simultaneously.

No reduction, trajectory, schedule or contact-time choice is asserted
measurable. No union over arbitrary times or reduction witnesses is used.
All complementary and atom-free original lines remain present. This is a
conditional statement about every actual finite reduction, not existence
of such a reduction for every selected flow, uniform bounds on collisions,
full E-trajectory regularity, an Alexander theorem, or separation persistence.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Classical MeasureTheory Set
open scoped NNReal

noncomputable section

/-- ONE physical initial full-volume set works for every actual normalized
label bijection and every source-admissible finite genuine collision word.
The same given real clock is fixed before the AE quantifier. -/
theorem ae_definition73PhysicalLineClock_allLabels_words_noThirdLineContact
    {M : RawIncidence} {d : ℕ} (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon)
    (origin : ℝ) :
    ∀ᵐ initial : Configuration d M.lineCount ∂volume,
      ∀ (labels : NormalizedLineLabeling M)
        (word : List {pair : M.Line × M.Line // pair.1 ≠ pair.2}),
        definition73PhysicalLineClockMeasurableEquiv labels origin initial ∈
          (definition73ActualCollisionWordBranch he word).source →
            ∀ (first second third : M.Line) (chooseFirst : Bool),
              first ≠ second → first ≠ third → second ≠ third →
                definition73ActualCollisionWordBranch he word
                    (definition73PhysicalLineClockMeasurableEquiv labels origin initial) ∉
                  definition73SelectedTimeThirdLineContactSet
                    epsilon first second third chooseFirst := by
  rw [ae_all_iff]
  intro labels
  exact (measurePreserving_definition73PhysicalLineClockMeasurableEquiv
    (d := d) labels origin).quasiMeasurePreserving.ae
      (ae_definition73ActualCollisionWordBranch_noThirdLineContact (M := M) hd he)

/-- With fixed ORIGINAL source data and width, a SINGLE physical initial
AE set controls every frontier of every actual normalized C/O reduction
starting there. The reduction's own label bijection and bottom-phase reader
derive all alignment; no chosen trajectory or witness is made measurable. -/
theorem ae_associatedReduction_allFrontiers_noThirdLineContact
    (data : MoleculeData) {d : ℕ} (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon)
    (tau : ℝ≥0) :
    ∀ᵐ initial : Configuration d data.incidence.lineCount ∂volume,
      ∀ (gamma : HardSphere.RawTrajectory d data.incidence.lineCount)
        (r : AssociatedTopologicalReduction data epsilon gamma tau),
        gamma 0 = initial →
          ∀ (schedule : data.incidence.Definition73AtomLinearization)
            (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
            (count : ℕ) (hcount : count ≤ data.incidence.atomCount)
            (first second third : data.incidence.Line) (chooseFirst : Bool),
            first ≠ second → first ≠ third → second ≠ third →
              (fun line => r.absoluteClockEdgePhase
                (schedule.definition73ScheduledFrontierEdges
                  r.moleculeWellFormed.linePathWellFormed presentations count hcount line)) ∉
                definition73SelectedTimeThirdLineContactSet
                  epsilon first second third chooseFirst := by
  let origin : ℝ := ((data.layers.bounds.ellLo : ℝ) - 1) * (tau : ℝ)
  have physical := ae_definition73PhysicalLineClock_allLabels_words_noThirdLineContact
    (M := data.incidence) hd he origin
  filter_upwards [physical] with initial allWords
  intro gamma r initialEq schedule presentations count hcount
    first second third chooseFirst firstSecond firstThird secondThird
  obtain ⟨word, _lengthBound, member, frontier⟩ :=
    r.absoluteClock_frontier_boundedCollisionWord he schedule presentations count hcount
  have bottom : (fun line => r.absoluteClockEdgePhase
      (r.moleculeWellFormed.lineEndWellFormed.bottomEndOf line).1) =
      definition73PhysicalLineClockMeasurableEquiv
        r.lineParticleEquiv origin initial := by
    exact r.absoluteBottom_eq_physicalLineClock.trans
      (congrArg (definition73PhysicalLineClockMeasurableEquiv
        r.lineParticleEquiv r.realClockOrigin) initialEq)
  rw [bottom] at member frontier
  rw [frontier]
  exact allWords r.lineParticleEquiv word member first second third chooseFirst
    firstSecond firstThird secondThird

end

end Boltzmann.Molecule
