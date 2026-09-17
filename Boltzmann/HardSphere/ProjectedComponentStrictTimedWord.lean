import Boltzmann.HardSphere.Definition514ProjectedPairEquivalence
import Boltzmann.HardSphere.ExtendedCollisionEventCorrespondence
import Mathlib.Data.List.Sort

/-!
# Exact strict timed collision words of actual component projections

Locked source: arXiv:2408.07818v3, Definitions 3.7--3.8 and
3.15--3.17, including Footnote 6, and Definition 5.14.

The trajectory is the ACTUAL canonical component projection of a supplied
molecule-prescribed dynamics certificate. Its regularity on the query
horizon is derived from the ambient finite collision history and the
existing projection collision laws. No independent local regularity,
collision-word alignment, selected oracle agreement, or local flow is
supplied.

The existing strictPastCollisionEvent reader supplies each original real
event time and its unordered physical particle pair. The whole projected
list, mapped through the literal component particle embedding, equals the
ambient list FILTERED to pairs whose two endpoints lie in that embedding's
range. Strict ordering of the actual times upgrades exact membership to
list equality; repeated physical pairs remain separate timed entries.

A zero-time event is retained when strictly before the query. A query-time
event is excluded from BOTH words without any terminal noncollision
premise. Empty histories and empty component carriers are included. This
proves finite-event provenance, not a molecule-data isomorphism, an
independently evaluated reduction oracle, semantic restriction closure,
or a prescribed-flow factorization.
-/

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule Classical
open scoped NNReal

noncomputable section

private theorem strictTimedWord_mem_iff
    {d N : ℕ} {epsilon : ℝ} {trajectory : RawTrajectory d N}
    {query : ℝ≥0} (regular : RegularTrajectoryOn epsilon trajectory query)
    (time : ℝ≥0) (pair : DistinctParticlePair N) :
    ((time : ℝ), pair) ∈ List.ofFn regular.strictPastCollisionEvent ↔
      time < query ∧ ParticlePairCollisionAt epsilon trajectory time pair := by
  constructor
  · intro member
    obtain ⟨index, equal⟩ := List.mem_ofFn.mp member
    have timeEqReal : (regular.strictPastCollisionTime index : ℝ) = (time : ℝ) :=
      congrArg Prod.fst equal
    have timeEq : regular.strictPastCollisionTime index = time :=
      NNReal.coe_injective timeEqReal
    have pairEq : regular.strictPastCollisionPair index = pair :=
      congrArg Prod.snd equal
    refine ⟨?_, ?_⟩
    · simpa only [timeEq] using (regular.strictPastCollisionTime_spec index).2
    · have actual := regular.strictPastCollisionPair_spec index
      rwa [timeEq, pairEq] at actual
  · rintro ⟨before, collision⟩
    have actual : CollisionAt epsilon trajectory time := by
      obtain ⟨first, second, normal, _pairEq, collision⟩ := collision
      exact ⟨first, second, normal, collision⟩
    obtain ⟨index, timeEq⟩ := regular.exists_strictPastCollisionTime_iff.mpr
      ⟨actual, before⟩
    have pairEq : pair = regular.strictPastCollisionPair index := by
      apply regular.strictPastCollisionPair_eq_of_collision index
      rwa [timeEq]
    apply List.mem_ofFn.mpr
    exact ⟨index, Prod.ext
      (congrArg (fun clock : ℝ≥0 => (clock : ℝ)) timeEq) pairEq.symm⟩

private theorem strictTimedWord_pairwise
    {d N : ℕ} {epsilon : ℝ} {trajectory : RawTrajectory d N}
    {query : ℝ≥0} (regular : RegularTrajectoryOn epsilon trajectory query) :
    (List.ofFn regular.strictPastCollisionEvent).Pairwise
      (fun first second => first.1 < second.1) := by
  apply List.pairwise_ofFn.mpr
  intro first second ordered
  exact NNReal.coe_lt_coe.mpr (regular.strictMono_strictPastCollisionTime ordered)

private theorem timedLists_eq_of_mem_iff
    {N : ℕ} {first second : List (ℝ × DistinctParticlePair N)}
    (firstOrdered : first.Pairwise (fun a b => a.1 < b.1))
    (secondOrdered : second.Pairwise (fun a b => a.1 < b.1))
    (sameMembers : ∀ event, event ∈ first ↔ event ∈ second) : first = second := by
  letI : Std.Irrefl (fun a b : ℝ × DistinctParticlePair N => a.1 < b.1) :=
    ⟨fun _ => lt_irrefl _⟩
  letI : Std.Antisymm (fun a b : ℝ × DistinctParticlePair N => a.1 < b.1) :=
    ⟨fun _ _ forward backward => (lt_asymm forward backward).elim⟩
  exact firstOrdered.eq_of_mem_iff secondOrdered sameMembers

variable {parameters : Definition57Parameters} {ell : ℕ} {Q : Finset ℕ}
    (M : Definition57ExactFAtRoot parameters ell Q) (Hprev : Finset ℕ)
    {d : ℕ} {epsilon : ℝ} {tau : ℝ≥0}
    (context : CMoleculePrescriptionContext d M.1.data epsilon tau)
    (ambientLabels : NormalizedLineLabeling M.1.data.incidence)
    (z0 : Configuration d M.1.data.incidence.lineCount)
    (certificate : ModifiedDynamicsCertificate epsilon
      (moleculePrescribedGoverningProperty context ambientLabels) z0)
    (part : Option (Definition514SingleRoot M Hprev))
    (componentLabels : NormalizedLineLabeling
      (definition514ComponentPart M Hprev part).data.incidence)

/-- Ambient finite regular history gives finite regular history of the
ACTUAL component projection. Local admissibility and every local event's
ambient ancestry are derived from the existing physical projection laws. -/
theorem definition514ProjectedComponent_regularTrajectoryOn
    {query : ℝ≥0}
    (regular : RegularTrajectoryOn epsilon certificate.trajectory query) :
    RegularTrajectoryOn epsilon
      (definition514ProjectedComponentTrajectory M Hprev ambientLabels part
        componentLabels certificate.trajectory) query := by
  refine ⟨definition514ProjectedComponentTrajectory_admissible M Hprev context
    ambientLabels z0 certificate part componentLabels, ?_⟩
  apply regular.collisionTimesFinite.subset
  intro time member
  change CollisionAt epsilon
      (definition514ProjectedComponentTrajectory M Hprev ambientLabels part
        componentLabels certificate.trajectory) time ∧ time ≤ query at member
  change CollisionAt epsilon certificate.trajectory time ∧ time ≤ query
  obtain ⟨⟨first, second, normal, localCollision⟩, before⟩ := member
  obtain ⟨ambientNormal, ambientCollision⟩ :=
    (definition514ProjectedComponentExistsCollisionAtPair_iff M Hprev context
      ambientLabels z0 certificate part componentLabels time first second
      localCollision.discontinuities.distinct).mp ⟨normal, localCollision⟩
  exact ⟨⟨_, _, ambientNormal, ambientCollision⟩, before⟩

private theorem componentPair_internal_iff_exists
    (pair : DistinctParticlePair M.1.data.incidence.lineCount) :
    (∀ particle ∈ pair.1,
      particle ∈ Set.range (definition514ComponentIndexEmbedding M Hprev
        ambientLabels part componentLabels)) ↔
      ∃ localPair : DistinctParticlePair
          (definition514ComponentPart M Hprev part).data.incidence.lineCount,
        definition514MapComponentPairToAmbient M Hprev ambientLabels part
          componentLabels localPair = pair := by
  constructor
  · intro internal
    rcases pair with ⟨pair, nonDiagonal⟩
    induction pair using Sym2.inductionOn with
    | _ first second =>
      have different : first ≠ second := by simpa using nonDiagonal
      obtain ⟨localFirst, firstEq⟩ := internal first (by simp)
      obtain ⟨localSecond, secondEq⟩ := internal second (by simp)
      have localDifferent : localFirst ≠ localSecond := by
        intro equal
        exact different (firstEq.symm.trans
          ((congrArg (definition514ComponentIndexEmbedding M Hprev ambientLabels
            part componentLabels) equal).trans secondEq))
      refine ⟨distinctParticlePair localFirst localSecond localDifferent, ?_⟩
      apply Subtype.ext
      change Sym2.mk
        (definition514ComponentIndexEmbedding M Hprev ambientLabels part
          componentLabels localFirst)
        (definition514ComponentIndexEmbedding M Hprev ambientLabels part
          componentLabels localSecond) = Sym2.mk first second
      rw [firstEq, secondEq]
  · rintro ⟨localPair, rfl⟩ particle member
    change particle ∈ Sym2.map
      (definition514ComponentIndexEmbedding M Hprev ambientLabels part componentLabels)
      localPair.1 at member
    obtain ⟨localParticle, _belongs, equal⟩ := Sym2.mem_map.mp member
    exact ⟨localParticle, equal⟩

/-- Exact chronological LIST equality, retaining the actual event times,
repeated unordered pairs and literal physical labels. The local history is
independently enumerated from the actual projected trajectory; it is NOT
defined by this ambient filter. No terminal collision exclusion is needed. -/
theorem definition514ProjectedComponent_strictTimedWord_eq_filter
    {query : ℝ≥0}
    (regular : RegularTrajectoryOn epsilon certificate.trajectory query) :
    (List.ofFn
        (definition514ProjectedComponent_regularTrajectoryOn M Hprev context
          ambientLabels z0 certificate part componentLabels regular
          ).strictPastCollisionEvent).map
        (fun event => (event.1,
          definition514MapComponentPairToAmbient M Hprev ambientLabels part
            componentLabels event.2)) =
      (List.ofFn regular.strictPastCollisionEvent).filter (fun event => decide
        (∀ particle ∈ event.2.1,
          particle ∈ Set.range (definition514ComponentIndexEmbedding M Hprev
            ambientLabels part componentLabels))) := by
  let projected := definition514ProjectedComponent_regularTrajectoryOn M Hprev
    context ambientLabels z0 certificate part componentLabels regular
  change (List.ofFn projected.strictPastCollisionEvent).map
      (fun event => (event.1,
        definition514MapComponentPairToAmbient M Hprev ambientLabels part
          componentLabels event.2)) = _
  apply timedLists_eq_of_mem_iff
  · rw [List.pairwise_map]
    exact strictTimedWord_pairwise projected
  · exact (strictTimedWord_pairwise regular).sublist List.filter_sublist
  · intro event
    constructor
    · intro member
      obtain ⟨localEvent, localMember, rfl⟩ := List.mem_map.mp member
      obtain ⟨index, rfl⟩ := List.mem_ofFn.mp localMember
      apply List.mem_filter.mpr
      constructor
      · apply (strictTimedWord_mem_iff regular (projected.strictPastCollisionTime index)
          (definition514MapComponentPairToAmbient M Hprev ambientLabels part
            componentLabels (projected.strictPastCollisionPair index))).mpr
        refine ⟨(projected.strictPastCollisionTime_spec index).2, ?_⟩
        exact (definition514ProjectedComponentParticlePairCollisionAt_iff M Hprev context
          ambientLabels z0 certificate part componentLabels
          (projected.strictPastCollisionTime index)
          (projected.strictPastCollisionPair index)).mp
            (projected.strictPastCollisionPair_spec index)
      · apply decide_eq_true
        exact (componentPair_internal_iff_exists M Hprev ambientLabels part componentLabels
          _).mpr ⟨projected.strictPastCollisionPair index, rfl⟩
    · intro member
      obtain ⟨ambientMember, internalDecided⟩ := List.mem_filter.mp member
      obtain ⟨index, rfl⟩ := List.mem_ofFn.mp ambientMember
      have internal := of_decide_eq_true internalDecided
      obtain ⟨localPair, pairEq⟩ :=
        (componentPair_internal_iff_exists M Hprev ambientLabels part componentLabels
          (regular.strictPastCollisionPair index)).mp internal
      have localCollision : ParticlePairCollisionAt epsilon
          (definition514ProjectedComponentTrajectory M Hprev ambientLabels part
            componentLabels certificate.trajectory)
          (regular.strictPastCollisionTime index) localPair := by
        apply (definition514ProjectedComponentParticlePairCollisionAt_iff M Hprev context
          ambientLabels z0 certificate part componentLabels
          (regular.strictPastCollisionTime index) localPair).mpr
        rw [pairEq]
        exact regular.strictPastCollisionPair_spec index
      apply List.mem_map.mpr
      refine ⟨((regular.strictPastCollisionTime index : ℝ), localPair), ?_, ?_⟩
      · exact (strictTimedWord_mem_iff projected
          (regular.strictPastCollisionTime index) localPair).mpr
            ⟨(regular.strictPastCollisionTime_spec index).2, localCollision⟩
      · exact Prod.ext rfl pairEq

end

end Boltzmann.HardSphere
