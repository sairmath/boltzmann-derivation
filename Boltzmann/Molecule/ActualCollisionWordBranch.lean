module

public import Boltzmann.Molecule.ActualCollisionBranchPartialEquiv

/-!
# Restricted-volume preserving finite words of genuine collision branches

Locked source: arXiv:2408.07818v3, Remark 3.24(1), Proposition 4.5(4),
and Appendix A, printed pages 33, 35 and 187. Each letter is an ordered
pair of DISTINCT original lines, and acts by its actual state-dependent
contact branch. The finite word is composed only on the exact domain
where every successive branch is defined. Empty words retain the identity.

A private measure-composition lemma restricts both genuine partial
equivalences to the SAME middle intersection. It uses the actual inverse
identity on the second source, not global injectivity of either totalized
function. Thus the exact source and target stay measurable, and the
composite preserves their ordinary restricted ALL-line volume.

These words are not yet a chronological branch partition of a selected
physical flow. Their contact times need not be ordered. The exact bridge
to the original finite-contact relation is a separate theorem.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Classical MeasureTheory Set

noncomputable section

private theorem measurePreserving_partialEquiv_trans
    {A : Type*} [MeasurableSpace A] (mu : Measure A)
    (first second : PartialEquiv A A)
    (firstTarget : MeasurableSet first.target)
    (secondSource : MeasurableSet second.source)
    (secondInverse : Measurable second.symm)
    (firstPreserving : MeasurePreserving first (mu.restrict first.source)
      (mu.restrict first.target))
    (secondPreserving : MeasurePreserving second (mu.restrict second.source)
      (mu.restrict second.target)) :
    MeasurePreserving (first.trans second) (mu.restrict (first.trans second).source)
      (mu.restrict (first.trans second).target) := by
  have incoming := firstPreserving.restrict_preimage secondSource
  rw [Measure.restrict_restrict (secondSource.preimage firstPreserving.measurable),
    Measure.restrict_restrict secondSource] at incoming
  have outgoing := secondPreserving.restrict_preimage
    (firstTarget.preimage secondInverse)
  rw [Measure.restrict_restrict
      ((firstTarget.preimage secondInverse).preimage secondPreserving.measurable),
    Measure.restrict_restrict (firstTarget.preimage secondInverse)] at outgoing
  have middle : second ⁻¹' (second.symm ⁻¹' first.target) ∩ second.source =
      first.target ∩ second.source := by
    rw [Set.inter_comm, second.source_inter_preimage_inv_preimage, Set.inter_comm]
  rw [middle] at outgoing
  have incoming' : MeasurePreserving first
      (mu.restrict (first.trans second).source)
      (mu.restrict (first.target ∩ second.source)) := by
    simpa only [PartialEquiv.trans_source, Set.inter_comm] using incoming
  have outgoing' : MeasurePreserving second
      (mu.restrict (first.target ∩ second.source))
      (mu.restrict (first.trans second).target) := by
    simpa only [PartialEquiv.trans_target, Set.inter_comm] using outgoing
  exact outgoing'.comp incoming'

/-- A finite literal sequence of actual original line-pair collisions,
with the exact domain of successive definedness, read from head to tail. -/
def definition73ActualCollisionWordBranch {M : RawIncidence} {d : ℕ}
    {epsilon : ℝ} (he : 0 < epsilon) :
    List {pair : M.Line × M.Line // pair.1 ≠ pair.2} →
      PartialEquiv (Definition73LinePhaseConfiguration d M)
        (Definition73LinePhaseConfiguration d M)
  | [] => PartialEquiv.refl _
  | pair :: word =>
      (definition73ActualCollisionBranch he pair.1.1 pair.1.2 pair.2).trans
        (definition73ActualCollisionWordBranch he word)

/-- The next collision must be defined, and its literal output must lie
in the exact source of the remaining word. -/
theorem definition73ActualCollisionWordBranch_source_cons
    {M : RawIncidence} {d : ℕ} {epsilon : ℝ} (he : 0 < epsilon)
    (pair : {pair : M.Line × M.Line // pair.1 ≠ pair.2})
    (word : List {pair : M.Line × M.Line // pair.1 ≠ pair.2}) :
    (definition73ActualCollisionWordBranch (d := d) he (pair :: word)).source =
      (definition73ActualCollisionBranch he pair.1.1 pair.1.2 pair.2).source ∩
        (definition73ActualCollisionBranch he pair.1.1 pair.1.2 pair.2) ⁻¹'
          (definition73ActualCollisionWordBranch he word).source := rfl

/-- The actual ordered update of the first pair precedes the remaining
word; no pair or complementary coordinate is relabeled. -/
theorem definition73ActualCollisionWordBranch_apply_cons
    {M : RawIncidence} {d : ℕ} {epsilon : ℝ} (he : 0 < epsilon)
    (pair : {pair : M.Line × M.Line // pair.1 ≠ pair.2})
    (word : List {pair : M.Line × M.Line // pair.1 ≠ pair.2})
    (phases : Definition73LinePhaseConfiguration d M) :
    definition73ActualCollisionWordBranch he (pair :: word) phases =
      definition73ActualCollisionWordBranch he word
        (definition73ActualCollisionBranch he pair.1.1 pair.1.2 pair.2 phases) := rfl

/-- Both actual maps and both exact nested domains of every finite word
are measurable. No image-of-measurable-set or selected-flow premise is used. -/
theorem definition73ActualCollisionWordBranch_measurableData
    {M : RawIncidence} {d : ℕ} {epsilon : ℝ} (he : 0 < epsilon)
    (word : List {pair : M.Line × M.Line // pair.1 ≠ pair.2}) :
    Measurable (definition73ActualCollisionWordBranch (d := d) he word) ∧
      Measurable (definition73ActualCollisionWordBranch (d := d) he word).symm ∧
      MeasurableSet (definition73ActualCollisionWordBranch (d := d) he word).source ∧
      MeasurableSet (definition73ActualCollisionWordBranch (d := d) he word).target := by
  induction word with
  | nil => exact ⟨measurable_id, measurable_id, MeasurableSet.univ, MeasurableSet.univ⟩
  | cons pair word ih =>
    have forward := measurable_definition73ActualCollisionBranch
      (d := d) he pair.1.1 pair.1.2 pair.2
    have inverse := measurable_definition73ActualCollisionBranch_symm
      (d := d) he pair.1.1 pair.1.2 pair.2
    have source := measurableSet_definition73ActualCollisionBranch_source
      (d := d) he pair.1.1 pair.1.2 pair.2
    have target := measurableSet_definition73ActualCollisionBranch_target
      (d := d) he pair.1.1 pair.1.2 pair.2
    exact ⟨ih.1.comp forward, inverse.comp ih.2.1,
      source.inter (ih.2.2.1.preimage forward), ih.2.2.2.inter (target.preimage ih.2.1)⟩

/-- Every fixed finite genuine collision word is a volume-preserving
bijection between its EXACT partial-equivalence source and target. These
are ordinary all-line measures restricted to the actual nested domains. -/
theorem measurePreserving_definition73ActualCollisionWordBranch_restrict
    {M : RawIncidence} {d : ℕ} (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon)
    (word : List {pair : M.Line × M.Line // pair.1 ≠ pair.2}) :
    MeasurePreserving (definition73ActualCollisionWordBranch (d := d) he word)
      (volume.restrict (definition73ActualCollisionWordBranch (d := d) he word).source)
      (volume.restrict (definition73ActualCollisionWordBranch (d := d) he word).target) := by
  induction word with
  | nil =>
    change MeasurePreserving id (volume.restrict Set.univ) (volume.restrict Set.univ)
    exact MeasurePreserving.id _
  | cons pair word ih =>
    exact measurePreserving_partialEquiv_trans volume
      (definition73ActualCollisionBranch he pair.1.1 pair.1.2 pair.2)
      (definition73ActualCollisionWordBranch he word)
      (measurableSet_definition73ActualCollisionBranch_target he pair.1.1 pair.1.2 pair.2)
      (definition73ActualCollisionWordBranch_measurableData he word).2.2.1
      (definition73ActualCollisionWordBranch_measurableData he word).2.1
      (measurePreserving_definition73ActualCollisionBranch_restrict hd he
        pair.1.1 pair.1.2 pair.2) ih

end

end Boltzmann.Molecule
