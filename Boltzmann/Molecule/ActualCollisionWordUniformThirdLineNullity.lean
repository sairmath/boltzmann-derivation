module

public import Boltzmann.Molecule.ActualSelectedTimeThirdLineNullity
public import Boltzmann.Molecule.ActualCollisionWordBranch

/-!
# One exceptional set for all genuine finite collision words

Locked source: arXiv:2408.07818v3, Definitions 3.7--3.8, Remark 4.2
and Appendix A, printed pages 27--28, 35 and 186--188.
Every genuine finite collision word preserves full original line volume
restricted to its exact source and target. Consequently ANY reference
almost-everywhere property holds after ALL source-admissible finite words
on ONE initial full-volume set. The countable word quantifier is inside
the AE quantifier, and every source membership remains explicit.

Applied to the genuine selected-time third-line exclusion, this gives a
single initial exceptional set uniform over every finite word and every
distinct original triple. No time-indexed union is used: arbitrary real
contact times are supplied by the actual measurable pair selector.
Totalized word maps outside their exact sources need not preserve volume
and are not used. Chronology is not required for this stronger geometric
over-approximation of the actual finite histories.

Physical initial charts, actual reduction frontiers, and existence of a
reduction for an arbitrary selected E-history remain separate bridges.
There is no assertion of full selected-flow regularity, separation,
measurability, disjointness, or an Alexander theorem.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Classical MeasureTheory Set

noncomputable section

/-- A single full-volume initial set transports a reference AE property
through EVERY finite genuine word, only on that word's exact source.
No measurability of the property is required beyond its AE assertion. -/
theorem ae_definition73ActualCollisionWordBranch_all_preserve
    {M : RawIncidence} {d : ℕ} (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon)
    (property : Definition73LinePhaseConfiguration d M → Prop)
    (almost : ∀ᵐ phases ∂volume, property phases) :
    ∀ᵐ initial : Definition73LinePhaseConfiguration d M ∂volume,
      ∀ word : List {pair : M.Line × M.Line // pair.1 ≠ pair.2},
        initial ∈ (definition73ActualCollisionWordBranch he word).source →
          property (definition73ActualCollisionWordBranch he word initial) := by
  rw [ae_all_iff]
  intro word
  have preserving := measurePreserving_definition73ActualCollisionWordBranch_restrict
    (M := M) hd he word
  have onTarget : ∀ᵐ phases ∂volume.restrict
      (definition73ActualCollisionWordBranch (d := d) he word).target,
      property phases := ae_restrict_of_ae almost
  exact (ae_restrict_iff'
    (definition73ActualCollisionWordBranch_measurableData (d := d) he word).2.2.1).mp
      (preserving.quasiMeasurePreserving.ae onTarget)

/-- One full-volume set excludes third-line contacts at the genuine
selected pair time after ALL admissible finite original collision words.
The selected time and all three line labels may vary inside the AE set. -/
theorem ae_definition73ActualCollisionWordBranch_noThirdLineContact
    {M : RawIncidence} {d : ℕ} (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon) :
    ∀ᵐ initial : Definition73LinePhaseConfiguration d M ∂volume,
      ∀ word : List {pair : M.Line × M.Line // pair.1 ≠ pair.2},
        initial ∈ (definition73ActualCollisionWordBranch he word).source →
          ∀ (first second third : M.Line) (chooseFirst : Bool),
            first ≠ second → first ≠ third → second ≠ third →
              definition73ActualCollisionWordBranch he word initial ∉
                definition73SelectedTimeThirdLineContactSet
                  epsilon first second third chooseFirst :=
  ae_definition73ActualCollisionWordBranch_all_preserve hd he _
    (ae_definition73SelectedTime_noThirdLineContact (M := M) (d := d) he)

end

end Boltzmann.Molecule
