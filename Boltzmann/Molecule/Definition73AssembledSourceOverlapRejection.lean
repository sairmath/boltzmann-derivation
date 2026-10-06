module

public import Boltzmann.Molecule.Definition73AssembledFiniteCandidateSourceCriterion
public import Boltzmann.Molecule.Definition73AssembledClosedOverlapOccurrences
public import Boltzmann.Molecule.StrictPrefixOverlapLocality

/-!
# Actual source rejection of the original strict-window O-events

Locked source: arXiv:2408.07818v3, complete Definitions 3.7--3.9 and
3.15--3.17, Remark 3.16 and Footnote 6, printed pages 27--30; Definition
7.3 and Remark 7.4(1), printed pages 64--67.

A genuine overlap in an actual modified certificate forces the ORIGINAL
governing property to be false on its specified pair. Otherwise the exact
collision iff supplies a collision of that same pair, contradicting the
overlap's velocity continuity. This retains the source's non-strict
pre-collisional condition, including grazing, with no extra regularity.

For the concrete complete regular C/O assembly, the ALL-contact governing
catalogue criterion derives agreement with the actual source history. The
existing original O-atom embedding and strict overlap locality then give
an embedding into the SOURCE's genuine overlap occurrences, retaining
both literal time and specified unordered pair. The original source gate
is consequently false on every one of these strict-window O-events.

No prefix alignment is assumed. The full catalogue test remains explicit;
no oracle alignment, source-set measurability, overlap surjectivity or
complete source partition is claimed. Only events strictly before the
query are transported: no terminal outgoing-germ equality is asserted.
Negative times are excluded, zero is retained when the query is positive.

There is deliberately no converse from a false pair gate and precontact
to overlap. A different collision may make a shared particle discontinuous;
finite-history regularity alone does not rule this out.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule
open scoped NNReal

noncomputable section

/-- A genuine overlap rejects its SAME ordered presentation of the
unordered pair under the actual governing rule. No strict sign is needed. -/
theorem ModifiedDynamicsCertificate.governingProperty_eq_false_of_overlapAtPair
    {d N : ℕ} {epsilon : ℝ}
    {Pro : ModifiedGoverningProperty d N epsilon}
    {initial : Configuration d N}
    (certificate : ModifiedDynamicsCertificate epsilon Pro initial)
    {time : ℝ≥0} {first second : Fin N} {normal : Velocity d}
    (overlap : OverlapAtPair epsilon certificate.trajectory time first second normal) :
    Pro time (certificate.history time)
      (distinctParticlePair first second overlap.precollisional.1) = false := by
  cases answer : Pro time (certificate.history time)
      (distinctParticlePair first second overlap.precollisional.1) with
  | false => rfl
  | true =>
    obtain ⟨otherNormal, collision⟩ :=
      (certificate.exists_collisionAtPair_iff time overlap.precollisional.1).mpr
        ⟨⟨normal, overlap.precollisional⟩, answer⟩
    exact False.elim (collision.not_overlapAtPair overlap)

/-- Rejection for the literal specified unordered pair of an actual
overlap, independent of its chosen ordered witness and normal. -/
theorem ModifiedDynamicsCertificate.governingProperty_eq_false_of_overlapAtUnorderedPair
    {d N : ℕ} {epsilon : ℝ}
    {Pro : ModifiedGoverningProperty d N epsilon}
    {initial : Configuration d N}
    (certificate : ModifiedDynamicsCertificate epsilon Pro initial)
    {time : ℝ≥0} (pair : DistinctParticlePair N)
    (overlap : OverlapAtUnorderedPair epsilon certificate.trajectory time pair.1) :
    Pro time (certificate.history time) pair = false := by
  obtain ⟨first, second, normal, pairEq, actual⟩ := overlap
  have same : pair = distinctParticlePair first second actual.precollisional.1 :=
    Subtype.ext pairEq
  rw [same]
  exact certificate.governingProperty_eq_false_of_overlapAtPair actual

end

end Boltzmann.HardSphere

namespace Boltzmann.Molecule.RawIncidence.LinePathWellFormed

open Boltzmann.HardSphere
open scoped NNReal

noncomputable section

/-- The full existing governing-catalogue test DERIVES the source prefix,
then transports each original strict-window O-atom into an actual SOURCE
overlap with the same time and pair, whose ORIGINAL source gate is false.
The embedding need not exhaust incidental source overlaps. -/
theorem definition73SourceStrictOverlapEmbedding_and_rejection_of_governingCollisionCatalogue
    {M : RawIncidence} {d : ℕ}
    (hpath : M.LinePathWellFormed) (labels : NormalizedLineLabeling M)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    {epsilon : ℝ} (hepsilon : 0 < epsilon)
    (state : Definition73AllEdgeRealAssociatedVariables d M)
    (hregular : ∀ atom,
      state ∈ (presentations atom).definition73RegularContactStateSet epsilon)
    (horder : ∀ parent child, M.Parent parent child → state.2 child < state.2 parent)
    (hinjective : Function.Injective state.2)
    {Pro : ModifiedGoverningProperty d M.lineCount epsilon}
    {initial : Configuration d M.lineCount}
    (source : ModifiedDynamicsCertificate epsilon Pro initial) (query : ℝ≥0)
    (sourceRegular : RegularTrajectoryOn epsilon source.trajectory query)
    (initialEq : hpath.definition73AssembledTrajectory labels state.1 state.2 0 = initial)
    (tested :
      let candidate := hpath.definition73AssembledTrajectory labels state.1 state.2
      let admissible := hpath.admissibleTrajectory_definition73AssembledTrajectory_of_allRegular
        labels presentations hepsilon state hregular horder hinjective
      ∀ time : ℝ≥0, time < query → ∀ pair : DistinctParticlePair M.lineCount,
        (ParticlePairPrecollisionalAt epsilon candidate time pair ∧
          Pro time (admissibleHistoryOfTrajectory candidate admissible time) pair = true) ↔
        ∃ atom : M.CollisionAtom, state.2 atom.1 = (time : ℝ) ∧
          pair.1 = Sym2.mk
            (labels (M.lineOfEdge (M.portEdge (presentations atom.1).bottomFirst)))
            (labels (M.lineOfEdge (M.portEdge (presentations atom.1).bottomSecond)))) :
    ∃ embedding :
      {atom : M.OverlapAtom // 0 ≤ state.2 atom.1 ∧ state.2 atom.1 < (query : ℝ)} ↪
        {event : OverlapOccurrenceOn epsilon source.trajectory query // event.time < query},
      ∀ atom,
        (embedding atom).1.time = (⟨state.2 atom.1.1, atom.2.1⟩ : ℝ≥0) ∧
        (embedding atom).1.pair = Sym2.mk
          (labels (M.lineOfEdge (M.portEdge (presentations atom.1.1).bottomFirst)))
          (labels (M.lineOfEdge (M.portEdge (presentations atom.1.1).bottomSecond))) ∧
        ∀ pair : DistinctParticlePair M.lineCount,
          pair.1 = (embedding atom).1.pair →
          Pro (⟨state.2 atom.1.1, atom.2.1⟩ : ℝ≥0)
            (source.history ⟨state.2 atom.1.1, atom.2.1⟩) pair = false := by
  have agrees : TrajectoryPrefixEquivalent query source.trajectory
      (hpath.definition73AssembledTrajectory labels state.1 state.2) :=
    (hpath.prefixEquivalent_definition73AssembledTrajectory_iff_governingCollisionCatalogue
      labels presentations hepsilon state hregular horder hinjective
      source query sourceRegular initialEq).mpr tested
  let closed := hpath.definition73AssembledClosedOverlapOccurrenceEmbedding
    labels presentations hepsilon state hregular horder hinjective query
  let selected :
      {atom : M.OverlapAtom // 0 ≤ state.2 atom.1 ∧ state.2 atom.1 < (query : ℝ)} ↪
        {event : OverlapOccurrenceOn epsilon
          (hpath.definition73AssembledTrajectory labels state.1 state.2) query //
            event.time < query} := {
    toFun := fun atom ↦
      ⟨closed ⟨atom.1, atom.2.1, atom.2.2.le⟩, atom.2.2⟩
    inj' := by
      intro first second equal
      apply Subtype.ext
      apply Subtype.ext
      apply hinjective
      exact congrArg (fun event :
        {event : OverlapOccurrenceOn epsilon
          (hpath.definition73AssembledTrajectory labels state.1 state.2) query //
            event.time < query} ↦ (event.1.time : ℝ)) equal }
  let transported := selected.trans (agrees.symm.strictOverlapOccurrenceEquiv epsilon).toEmbedding
  refine ⟨transported, ?_⟩
  intro atom
  have timeReader : (transported atom).1.time =
      (⟨state.2 atom.1.1, atom.2.1⟩ : ℝ≥0) := rfl
  refine ⟨timeReader, rfl, ?_⟩
  intro pair pairEq
  have actual : OverlapAtUnorderedPair epsilon source.trajectory
      (transported atom).1.time pair.1 := by
    rw [pairEq]
    exact (transported atom).1.overlapAtUnorderedPair
  have rejection := source.governingProperty_eq_false_of_overlapAtUnorderedPair pair actual
  exact (congrArg (fun time : ℝ≥0 ↦ Pro time (source.history time) pair)
    timeReader).symm.trans rejection

end

end Boltzmann.Molecule.RawIncidence.LinePathWellFormed
