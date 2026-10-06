module

public import Boltzmann.HardSphere.Definition514GeneralPrescriptionProjectedCertificate
public import Boltzmann.HardSphere.ExtendedCollisionEventCorrespondence
public import Mathlib.Data.List.Sort

/-!
# Exact general-prescription component strict timed words

Locked source: arXiv:2408.07818v3, Definitions 3.7--3.8 and
3.15--3.17, including Footnote 6 and the final all-O-deletion paragraph
of Definition 3.17, and Definition 5.14.

The shared list theorem uses the existing exact generic physical pair
equivalence for an arbitrary supplied ambient dynamics certificate. Its
regularity arguments are witnesses for the actual ambient trajectory and
its literal component projection, not an event-alignment assumption.

The GENERAL prescribed consumers derive projected regularity from the
existing genuine projected certificate and ambient finite regular history.
In particular they do not assume a source C-molecule, local regularity,
collision containment, or agreement of independently selected oracle views.
Every event keeps its actual time and unordered physical particle labels;
repeated pairs remain separate events. Zero-time events are included before
a positive query, and query-time events are excluded on BOTH sides without
a terminal noncollision premise. Empty histories and component carriers
are allowed.

The projected certificate uses the GLOBAL-history pullback rule. None of
these statements identifies independently prescribed local dynamics,
establishes semantic restriction closure, or gives a flow/operator
factorization. The four private list helpers are the shared implementation
for the general consumer and the existing C-only consumer.
-/

@[expose] public section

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

private theorem componentPair_internal_iff_exists
    (ambientLabels : NormalizedLineLabeling M.1.data.incidence)
    (part : Option (Definition514SingleRoot M Hprev))
    (componentLabels : NormalizedLineLabeling
      (definition514ComponentPart M Hprev part).data.incidence)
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

/-- Shared exact list theorem for an arbitrary ambient certificate. The
local trajectory is the literal actual projection; its regular witness is
independent. Pair-event correspondence is PROVED by the existing generic
physics, not supplied as an alignment hypothesis. Actual consumers below
and in the C-only module derive projected regularity themselves. -/
theorem definition514ProjectedStrictTimedWord_eq_filter_of_regular
    {d : ℕ} {epsilon : ℝ}
    (ambientLabels : NormalizedLineLabeling M.1.data.incidence)
    {Pro : ModifiedGoverningProperty d M.1.data.incidence.lineCount epsilon}
    {z0 : Configuration d M.1.data.incidence.lineCount}
    (certificate : ModifiedDynamicsCertificate epsilon Pro z0)
    (part : Option (Definition514SingleRoot M Hprev))
    (componentLabels : NormalizedLineLabeling
      (definition514ComponentPart M Hprev part).data.incidence)
    {query : ℝ≥0}
    (regular : RegularTrajectoryOn epsilon certificate.trajectory query)
    (projected : RegularTrajectoryOn epsilon
      (definition514ProjectedComponentTrajectory M Hprev ambientLabels part
        componentLabels certificate.trajectory) query) :
    (List.ofFn projected.strictPastCollisionEvent).map
        (fun event => (event.1,
          definition514MapComponentPairToAmbient M Hprev ambientLabels part
            componentLabels event.2)) =
      (List.ofFn regular.strictPastCollisionEvent).filter (fun event => decide
        (∀ particle ∈ event.2.1,
          particle ∈ Set.range (definition514ComponentIndexEmbedding M Hprev
            ambientLabels part componentLabels))) := by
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
        exact (definition514GenericProjectedComponentParticlePairCollisionAt_iff M Hprev
          ambientLabels certificate part componentLabels (projected.strictPastCollisionTime index)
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
        apply (definition514GenericProjectedComponentParticlePairCollisionAt_iff M Hprev
          ambientLabels certificate part componentLabels
          (regular.strictPastCollisionTime index) localPair).mpr
        rw [pairEq]
        exact regular.strictPastCollisionPair_spec index
      apply List.mem_map.mpr
      refine ⟨((regular.strictPastCollisionTime index : ℝ), localPair), ?_, ?_⟩
      · exact (strictTimedWord_mem_iff projected
          (regular.strictPastCollisionTime index) localPair).mpr
            ⟨(regular.strictPastCollisionTime_spec index).2, localCollision⟩
      · exact Prod.ext rfl pairEq

variable {d : ℕ} {epsilon : ℝ} {tau : ℝ≥0}
    (context : GeneralMoleculePrescriptionContext d M.1.data epsilon tau)
    (ambientLabels : NormalizedLineLabeling M.1.data.incidence)
    (z0 : Configuration d M.1.data.incidence.lineCount)
    (certificate : ModifiedDynamicsCertificate epsilon
      (generalMoleculePrescribedGoverningProperty context ambientLabels) z0)
    (part : Option (Definition514SingleRoot M Hprev))
    (componentLabels : NormalizedLineLabeling
      (definition514ComponentPart M Hprev part).data.incidence)

/-- The actual general-prescribed component projection has finite regular
history on the same query horizon. Its admissibility comes from the proved
general-prescription collision-containment law, not a new local premise. -/
theorem definition514GeneralProjectedComponent_regularTrajectoryOn
    {query : ℝ≥0}
    (regular : RegularTrajectoryOn epsilon certificate.trajectory query) :
    RegularTrajectoryOn epsilon
      (definition514ProjectedComponentTrajectory M Hprev ambientLabels part
        componentLabels certificate.trajectory) query := by
  refine ⟨(definition514GeneralPrescriptionProjectedDynamicsCertificate M Hprev context
    ambientLabels z0 certificate part componentLabels).admissible, ?_⟩
  apply regular.collisionTimesFinite.subset
  intro time member
  change CollisionAt epsilon
      (definition514ProjectedComponentTrajectory M Hprev ambientLabels part
        componentLabels certificate.trajectory) time ∧ time ≤ query at member
  change CollisionAt epsilon certificate.trajectory time ∧ time ≤ query
  obtain ⟨⟨first, second, normal, localCollision⟩, before⟩ := member
  obtain ⟨ambientNormal, ambientCollision⟩ :=
    (definition514GenericProjectedComponentExistsCollisionAtPair_iff M Hprev
      ambientLabels certificate part componentLabels time first second
      localCollision.discontinuities.distinct).mp ⟨normal, localCollision⟩
  exact ⟨⟨_, _, ambientNormal, ambientCollision⟩, before⟩

/-- Exact whole chronological list equality for a GENERAL prescribed
source, including O-containing sources. The local word is independently
enumerated from its actual projection. No local regularity, containment,
alignment, or terminal noncollision hypothesis is supplied. -/
theorem definition514GeneralProjectedComponent_strictTimedWord_eq_filter
    {query : ℝ≥0}
    (regular : RegularTrajectoryOn epsilon certificate.trajectory query) :
    (List.ofFn
        (definition514GeneralProjectedComponent_regularTrajectoryOn M Hprev context
          ambientLabels z0 certificate part componentLabels regular
          ).strictPastCollisionEvent).map
        (fun event => (event.1,
          definition514MapComponentPairToAmbient M Hprev ambientLabels part
            componentLabels event.2)) =
      (List.ofFn regular.strictPastCollisionEvent).filter (fun event => decide
        (∀ particle ∈ event.2.1,
          particle ∈ Set.range (definition514ComponentIndexEmbedding M Hprev
            ambientLabels part componentLabels))) :=
  definition514ProjectedStrictTimedWord_eq_filter_of_regular M Hprev ambientLabels
    certificate part componentLabels regular
    (definition514GeneralProjectedComponent_regularTrajectoryOn M Hprev context
      ambientLabels z0 certificate part componentLabels regular)

end

end Boltzmann.HardSphere
