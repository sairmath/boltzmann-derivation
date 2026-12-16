module

public import Boltzmann.HardSphere.Section4ActualHistoryGate
public import Boltzmann.Molecule.HistoryFreeContinuationAdmissibility

/-!
# Concrete causal gates under an isolated literal subsystem restriction

For a genuine source certificate with a finite closed collision history, first
form its literal incoming free continuation, then restrict to the supplied
particle embedding. Bounded absence of actual cross collisions constructs a
regular local history. Exact strict-event maps and component vertex/edge fibers
preserve both size readings and circuit ranks of the existing causal gate.

The auxiliary cutoff is a regular-history candidate, not a certificate for the
uncut causal rule. No legacy all-history oracle, independent local realization,
flow equality, full-graph isomorphism, or physical operator factorization is
asserted. Query zero, empty subsystems, and source terminal collisions remain
within the stated scope. This is the gate-locality step toward Lemma 5.6 part 1.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule Boltzmann.Combinatorics
open scoped NNReal

noncomputable section

section GraphCore

private theorem subsystem_graph_components
    {V E W F : Type*}
    [Fintype V] [Fintype E] [Fintype W] [Fintype F]
    (G : FiniteUndirectedMultigraph V E)
    (H : FiniteUndirectedMultigraph W F)
    (v : V ↪ W) (e : E ↪ F)
    (endpoints : ∀ edge, H.endpoints (e edge) = Sym2.map v (G.endpoints edge))
    (closed : ∀ (edge : F) (x y : W), H.Connects edge x y →
      (x ∈ Set.range v ↔ y ∈ Set.range v))
    (full : ∀ edge : F,
      (∀ x ∈ H.endpoints edge, x ∈ Set.range v) → edge ∈ Set.range e) :
    (∀ first second : V,
      G.componentOf first = G.componentOf second ↔
        H.componentOf (v first) = H.componentOf (v second)) ∧
    (∀ (base : V) (other : W),
      H.componentOf other = H.componentOf (v base) → other ∈ Set.range v) := by
  have forward : ∀ {first second : V}, G.SameComponent first second →
      H.SameComponent (v first) (v second) := by
    intro first second same
    induction same with
    | rel first second adjacent =>
        obtain ⟨edge, connected⟩ := adjacent
        refine Relation.EqvGen.rel _ _ ⟨e edge, ?_⟩
        change H.endpoints (e edge) = Sym2.mk (v first) (v second)
        rw [endpoints, connected, Sym2.map_mk]
    | refl vertex => exact Relation.EqvGen.refl _
    | symm first second _ ih => exact Relation.EqvGen.symm _ _ ih
    | trans first second third _ _ ih₁ ih₂ =>
        exact Relation.EqvGen.trans _ _ _ ih₁ ih₂
  have reverse : ∀ (x y : W), H.SameComponent x y →
      (x ∈ Set.range v ↔ y ∈ Set.range v) ∧
      (∀ (first second : V), v first = x → v second = y →
        G.SameComponent first second) := by
    intro x y same
    induction same with
    | rel x y adjacent =>
        obtain ⟨edge, connected⟩ := adjacent
        refine ⟨closed edge x y connected, ?_⟩
        intro first second firstEq secondEq
        have retained : ∀ w ∈ H.endpoints edge, w ∈ Set.range v := by
          intro w member
          rw [connected, Sym2.mem_iff] at member
          rcases member with rfl | rfl
          · exact ⟨first, firstEq⟩
          · exact ⟨second, secondEq⟩
        obtain ⟨original, originalEq⟩ := full edge retained
        refine Relation.EqvGen.rel _ _ ⟨original, ?_⟩
        change G.endpoints original = Sym2.mk first second
        apply Sym2.map.injective v.injective
        change Sym2.map v (G.endpoints original) =
          Sym2.map v (Sym2.mk first second)
        rw [← endpoints original, originalEq, Sym2.map_mk, firstEq, secondEq]
        exact connected
    | refl x =>
        refine ⟨Iff.rfl, ?_⟩
        intro first second firstEq secondEq
        have equal : first = second := v.injective (firstEq.trans secondEq.symm)
        subst second
        exact Relation.EqvGen.refl _
    | symm x y _ ih =>
        refine ⟨ih.1.symm, ?_⟩
        intro first second firstEq secondEq
        exact Relation.EqvGen.symm _ _ (ih.2 second first secondEq firstEq)
    | trans x y z _ _ ih₁ ih₂ =>
        refine ⟨ih₁.1.trans ih₂.1, ?_⟩
        intro first third firstEq thirdEq
        obtain ⟨middle, middleEq⟩ := ih₁.1.mp ⟨first, firstEq⟩
        exact Relation.EqvGen.trans _ _ _
          (ih₁.2 first middle firstEq middleEq)
          (ih₂.2 middle third middleEq thirdEq)
  constructor
  · intro first second
    rw [G.componentOf_eq_iff, H.componentOf_eq_iff]
    exact ⟨forward, fun same => (reverse _ _ same).2 first second rfl rfl⟩
  · intro base other same
    have connected : H.SameComponent (v base) other :=
      (H.componentOf_eq_iff (v base) other).mp same.symm
    exact (reverse _ _ connected).1.mp ⟨base, rfl⟩

private noncomputable def subsystem_graph_vertexEquiv
    {V E W F : Type*}
    [Fintype V] [Fintype E] [Fintype W] [Fintype F]
    (G : FiniteUndirectedMultigraph V E)
    (H : FiniteUndirectedMultigraph W F)
    (v : V ↪ W)
    (same : ∀ first second : V,
      G.componentOf first = G.componentOf second ↔
        H.componentOf (v first) = H.componentOf (v second))
    (contained : ∀ (base : V) (other : W),
      H.componentOf other = H.componentOf (v base) → other ∈ Set.range v)
    (base : V) :
    G.ComponentVertex (G.componentOf base) ≃
      H.ComponentVertex (H.componentOf (v base)) :=
  Equiv.ofBijective
    (fun vertex : G.ComponentVertex (G.componentOf base) => ⟨v vertex.1, (same vertex.1 base).mp vertex.2⟩)
    (by
      constructor
      · intro first second equal
        apply Subtype.ext
        exact v.injective (congrArg Subtype.val equal)
      · intro target
        obtain ⟨original, originalEq⟩ := contained base target.1 target.2
        have belongs : G.componentOf original = G.componentOf base := by
          apply (same original base).mpr
          rw [originalEq]
          exact target.2
        refine ⟨⟨original, belongs⟩, ?_⟩
        apply Subtype.ext
        exact originalEq)

private noncomputable def subsystem_graph_edgeEquiv
    {V E W F : Type*}
    [Fintype V] [Fintype E] [Fintype W] [Fintype F]
    (G : FiniteUndirectedMultigraph V E)
    (H : FiniteUndirectedMultigraph W F)
    (v : V ↪ W) (e : E ↪ F)
    (endpoints : ∀ edge, H.endpoints (e edge) = Sym2.map v (G.endpoints edge))
    (full : ∀ edge : F,
      (∀ x ∈ H.endpoints edge, x ∈ Set.range v) → edge ∈ Set.range e)
    (same : ∀ first second : V,
      G.componentOf first = G.componentOf second ↔
        H.componentOf (v first) = H.componentOf (v second))
    (contained : ∀ (base : V) (other : W),
      H.componentOf other = H.componentOf (v base) → other ∈ Set.range v)
    (base : V) :
    G.ComponentEdge (G.componentOf base) ≃
      H.ComponentEdge (H.componentOf (v base)) :=
  Equiv.ofBijective
    (fun edge : G.ComponentEdge (G.componentOf base) => ⟨e edge.1, by
      intro vertex member
      rw [endpoints] at member
      obtain ⟨original, originalMember, rfl⟩ := Sym2.mem_map.mp member
      exact (same original base).mp (edge.2 original originalMember)⟩)
    (by
      constructor
      · intro first second equal
        apply Subtype.ext
        exact e.injective (congrArg Subtype.val equal)
      · intro target
        have retained : ∀ vertex ∈ H.endpoints target.1,
            vertex ∈ Set.range v := by
          intro vertex member
          exact contained base vertex (target.2 vertex member)
        obtain ⟨original, originalEq⟩ := full target.1 retained
        have belongs : G.EdgeInComponent (G.componentOf base) original := by
          intro vertex member
          apply (same vertex base).mpr
          apply target.2 (v vertex)
          rw [← originalEq, endpoints]
          exact Sym2.mem_map.mpr ⟨vertex, member, rfl⟩
        refine ⟨⟨original, belongs⟩, ?_⟩
        apply Subtype.ext
        exact originalEq)

private noncomputable def subsystem_graph_componentIso
    {V E W F : Type*}
    [Fintype V] [Fintype E] [Fintype W] [Fintype F]
    (G : FiniteUndirectedMultigraph V E)
    (H : FiniteUndirectedMultigraph W F)
    (v : V ↪ W) (e : E ↪ F)
    (endpoints : ∀ edge, H.endpoints (e edge) = Sym2.map v (G.endpoints edge))
    (full : ∀ edge : F,
      (∀ x ∈ H.endpoints edge, x ∈ Set.range v) → edge ∈ Set.range e)
    (same : ∀ first second : V,
      G.componentOf first = G.componentOf second ↔
        H.componentOf (v first) = H.componentOf (v second))
    (contained : ∀ (base : V) (other : W),
      H.componentOf other = H.componentOf (v base) → other ∈ Set.range v)
    (base : V) :
    FiniteUndirectedMultigraphIso
      (G.componentSubgraph (G.componentOf base))
      (H.componentSubgraph (H.componentOf (v base))) := by
  let vertexIso : G.ComponentVertex (G.componentOf base) ≃
      H.ComponentVertex (H.componentOf (v base)) :=
    subsystem_graph_vertexEquiv G H v same contained base
  let edgeIso : G.ComponentEdge (G.componentOf base) ≃
      H.ComponentEdge (H.componentOf (v base)) :=
    subsystem_graph_edgeEquiv G H v e endpoints full same contained base
  exact
    { vertexEquiv := vertexIso
      edgeEquiv := edgeIso
      endpoints_map := by
        intro edge
        change Sym2.map (H.toComponentVertex (H.componentOf (v base)))
            (H.endpoints (e edge.1)) =
          Sym2.map vertexIso
            (Sym2.map (G.toComponentVertex (G.componentOf base)) (G.endpoints edge.1))
        rw [endpoints, Sym2.map_map, Sym2.map_map]
        apply Sym2.map_congr
        intro vertex member
        have localBelongs : G.componentOf vertex = G.componentOf base := edge.2 vertex member
        have ambientBelongs : H.componentOf (v vertex) = H.componentOf (v base) :=
          (same vertex base).mp localBelongs
        change H.toComponentVertex (H.componentOf (v base)) (v vertex) =
          vertexIso (G.toComponentVertex (G.componentOf base) vertex)
        rw [H.toComponentVertex_of_mem ambientBelongs,
          G.toComponentVertex_of_mem localBelongs]
        apply Subtype.ext
        rfl }

private theorem subsystem_graph_gate_iff
    {V E W F : Type*}
    [Fintype V] [Fintype E] [Fintype W] [Fintype F]
    (G : FiniteUndirectedMultigraph V E)
    (H : FiniteUndirectedMultigraph W F)
    (v : V ↪ W) (e : E ↪ F)
    (endpoints : ∀ edge, H.endpoints (e edge) = Sym2.map v (G.endpoints edge))
    (closed : ∀ (edge : F) (x y : W), H.Connects edge x y →
      (x ∈ Set.range v ↔ y ∈ Set.range v))
    (full : ∀ edge : F,
      (∀ x ∈ H.endpoints edge, x ∈ Set.range v) → edge ∈ Set.range e)
    (reading : Definition43ClusterSizeReading) (Lambda Gamma : ℕ)
    (first second : V) :
    Section4UnlayeredGraphGate G reading Lambda Gamma first second ↔
      Section4UnlayeredGraphGate H reading Lambda Gamma (v first) (v second) := by
  have facts := subsystem_graph_components G H v e endpoints closed full
  let comparison (base : V) :=
    subsystem_graph_componentIso G H v e endpoints full facts.1 facts.2 base
  have owners : G.componentOf first = G.componentOf second ↔
      H.componentOf (v first) = H.componentOf (v second) := facts.1 first second
  have vertices (base : V) :
      Fintype.card (G.ComponentVertex (G.componentOf base)) =
        Fintype.card (H.ComponentVertex (H.componentOf (v base))) :=
    Fintype.card_congr (comparison base).vertexEquiv
  have edges (base : V) :
      Fintype.card (G.ComponentEdge (G.componentOf base)) =
        Fintype.card (H.ComponentEdge (H.componentOf (v base))) :=
    Fintype.card_congr (comparison base).edgeEquiv
  have ranks (base : V) :
      (G.componentSubgraph (G.componentOf base)).circuitRank =
        (H.componentSubgraph (H.componentOf (v base))).circuitRank :=
    (comparison base).circuitRank_eq
  cases reading <;>
    simp only [Section4UnlayeredGraphGate, ne_eq, owners,
      edges first, edges second, vertices first, vertices second,
      ranks first, ranks second]

end GraphCore

section HistoryGeometry

private theorem subsystem_collision_restrict
    {d N K : ℕ} {epsilon : ℝ} {gamma : RawTrajectory d N}
    (embedding : Fin K ↪ Fin N)
    {time : ℝ≥0} {first second : Fin K} {normal : Velocity d}
    (collision : CollisionAtPair epsilon gamma time
      (embedding first) (embedding second) normal) :
    CollisionAtPair epsilon (fun t i => gamma t (embedding i))
      time first second normal := by
  refine ⟨?_, ?_, collision.outgoing⟩
  · exact ⟨fun equal => collision.precollisional.1 (congrArg embedding equal),
      collision.precollisional.2⟩
  · refine ⟨fun equal => collision.discontinuities.distinct (congrArg embedding equal),
      collision.discontinuities.first, collision.discontinuities.second, ?_⟩
    intro particle
    change VelocityDiscontinuousAt gamma (embedding particle) time ↔ _
    rw [collision.discontinuities.only]
    exact or_congr embedding.injective.eq_iff embedding.injective.eq_iff

private theorem subsystem_collision_reflect
    {d N K : ℕ} {epsilon : ℝ} {gamma : RawTrajectory d N}
    (admissible : AdmissibleTrajectory epsilon gamma)
    (embedding : Fin K ↪ Fin N) (time : ℝ≥0) (first second : Fin K)
    (collision : ∃ normal : Velocity d,
      CollisionAtPair epsilon (fun t i => gamma t (embedding i))
        time first second normal) :
    ∃ normal : Velocity d,
      CollisionAtPair epsilon gamma time (embedding first) (embedding second) normal := by
  obtain ⟨normal, localCollision⟩ := collision
  have firstJump : VelocityDiscontinuousAt gamma (embedding first) time :=
    localCollision.discontinuities.first
  have secondJump : VelocityDiscontinuousAt gamma (embedding second) time :=
    localCollision.discontinuities.second
  obtain ⟨i, j, ambientNormal, ambientCollision⟩ :=
    admissible.collisionLaw ⟨embedding first, firstJump⟩
  rcases (ambientCollision.discontinuities.only (embedding first)).mp firstJump
      with fi | fj <;>
    rcases (ambientCollision.discontinuities.only (embedding second)).mp secondJump
      with si | sj
  · exact (localCollision.discontinuities.distinct
      (embedding.injective (fi.trans si.symm))).elim
  · subst i
    subst j
    exact ⟨ambientNormal, ambientCollision⟩
  · subst i
    subst j
    exact ⟨-ambientNormal, ambientCollision.swap⟩
  · exact (localCollision.discontinuities.distinct
      (embedding.injective (fj.trans sj.symm))).elim

private theorem subsystem_continuation_isolated
    {d N K : ℕ} {epsilon : ℝ} {gamma : RawTrajectory d N}
    (admissible : AdmissibleTrajectory epsilon gamma)
    (embedding : Fin K ↪ Fin N) (query : ℝ≥0)
    (isolated : ∀ time ∈ Set.Icc 0 query,
      ∀ (first : Fin K) (other : Fin N) (normal : Velocity d),
        CollisionAtPair epsilon gamma time (embedding first) other normal →
          other ∈ Set.range embedding) :
    ∀ (time : ℝ≥0) (first : Fin K) (other : Fin N) (normal : Velocity d),
      CollisionAtPair epsilon
        (historyFreeContinuation (restrictTrajectory gamma query))
        time (embedding first) other normal → other ∈ Set.range embedding := by
  intro time first other normal collision
  have before : time < query :=
    ((collisionAt_historyFreeContinuation_iff admissible query time).mp
      ⟨embedding first, other, normal, collision⟩).1
  have history : TrajectoryPrefixEquivalent query
      (historyFreeContinuation (restrictTrajectory gamma query)) gamma :=
    restrictTrajectory_historyFreeContinuation (restrictTrajectory gamma query)
  have original : CollisionAtPair epsilon gamma time (embedding first) other normal :=
    (history.collisionAtPair_iff_of_lt before epsilon
      (embedding first) other normal).mp collision
  exact isolated time ⟨zero_le, before.le⟩ first other normal original

private theorem subsystem_continuation_regular
    {d N K : ℕ} {epsilon : ℝ} {gamma : RawTrajectory d N}
    (admissible : AdmissibleTrajectory epsilon gamma)
    (embedding : Fin K ↪ Fin N) (query : ℝ≥0)
    (sourceFinite : (collisionTimesUpTo epsilon gamma query).Finite)
    (isolated : ∀ time ∈ Set.Icc 0 query,
      ∀ (first : Fin K) (other : Fin N) (normal : Velocity d),
        CollisionAtPair epsilon gamma time (embedding first) other normal →
          other ∈ Set.range embedding) :
    RegularTrajectoryOn epsilon
      (fun time particle => historyFreeContinuation (restrictTrajectory gamma query)
        time (embedding particle)) query := by
  let ambient := historyFreeContinuation (restrictTrajectory gamma query)
  let restricted : RawTrajectory d K := fun time particle => ambient time (embedding particle)
  have ambientAdmissible : AdmissibleTrajectory epsilon ambient :=
    admissibleTrajectory_historyFreeContinuation admissible query
  have ambientIsolated := subsystem_continuation_isolated admissible embedding query isolated
  change RegularTrajectoryOn epsilon restricted query
  constructor
  · refine
      { piecewiseAffine := fun particle => ambientAdmissible.piecewiseAffine (embedding particle)
        positionContinuous := fun particle =>
          ambientAdmissible.positionContinuous (embedding particle)
        velocityLeftContinuous := fun particle time =>
          ambientAdmissible.velocityLeftContinuous (embedding particle) time
        discontinuityTimesDiscrete := ?_
        collisionLaw := ?_ }
    · apply ambientAdmissible.discontinuityTimesDiscrete.mono
      rintro time ⟨particle, jump⟩
      exact ⟨embedding particle, jump⟩
    · rintro time ⟨particle, jump⟩
      have ambientJump : VelocityDiscontinuousAt ambient (embedding particle) time := jump
      obtain ⟨first, second, normal, collision⟩ :=
        ambientAdmissible.collisionLaw ⟨embedding particle, ambientJump⟩
      rcases (collision.discontinuities.only (embedding particle)).mp ambientJump
          with firstEq | secondEq
      · rw [← firstEq] at collision
        obtain ⟨other, otherEq⟩ := ambientIsolated time particle second normal collision
        rw [← otherEq] at collision
        exact ⟨particle, other, normal, subsystem_collision_restrict embedding collision⟩
      · have swapped := collision.swap
        rw [← secondEq] at swapped
        obtain ⟨other, otherEq⟩ := ambientIsolated time particle first (-normal) swapped
        rw [← otherEq] at swapped
        exact ⟨particle, other, -normal, subsystem_collision_restrict embedding swapped⟩
  · apply sourceFinite.subset
    rintro time ⟨⟨first, second, normal, collision⟩, bounded⟩
    have ambientJump : VelocityDiscontinuousAt ambient (embedding first) time :=
      collision.discontinuities.first
    have ambientCollision : CollisionAt epsilon ambient time :=
      ambientAdmissible.collisionLaw ⟨embedding first, ambientJump⟩
    exact ⟨((collisionAt_historyFreeContinuation_iff admissible query time).mp
      ambientCollision).2, bounded⟩

private noncomputable def subsystem_strictEventEmbedding
    {d N K : ℕ} {epsilon : ℝ} {gamma : RawTrajectory d N}
    (admissible : AdmissibleTrajectory epsilon gamma)
    (embedding : Fin K ↪ Fin N) (query : ℝ≥0) :
    {event : CollisionOccurrenceOn epsilon
      (fun time particle => historyFreeContinuation (restrictTrajectory gamma query)
        time (embedding particle)) query // event.time < query} ↪
    {event : CollisionOccurrenceOn epsilon gamma query // event.time < query} where
  toFun event := ⟨⟨event.1.time, event.1.time_mem_window, by
    obtain ⟨first, second, normal, collision⟩ := event.1.collisionAt
    obtain ⟨ambientNormal, ambientCollision⟩ :=
      subsystem_collision_reflect
        (admissibleTrajectory_historyFreeContinuation admissible query)
        embedding event.1.time first second ⟨normal, collision⟩
    have history : TrajectoryPrefixEquivalent query
        (historyFreeContinuation (restrictTrajectory gamma query)) gamma :=
      restrictTrajectory_historyFreeContinuation (restrictTrajectory gamma query)
    exact ⟨embedding first, embedding second, ambientNormal,
      (history.collisionAtPair_iff_of_lt event.2 epsilon
        (embedding first) (embedding second) ambientNormal).mp ambientCollision⟩⟩,
    event.2⟩
  inj' first second equal := by
    apply Subtype.ext
    apply Subtype.ext
    exact congrArg
      (fun event : {event : CollisionOccurrenceOn epsilon gamma query // event.time < query} =>
        event.1.time) equal

private theorem subsystem_strictEvent_endpoints
    {d N K : ℕ} {epsilon : ℝ} {gamma : RawTrajectory d N}
    (admissible : AdmissibleTrajectory epsilon gamma)
    (embedding : Fin K ↪ Fin N) (query : ℝ≥0)
    (event : {event : CollisionOccurrenceOn epsilon
      (fun time particle => historyFreeContinuation (restrictTrajectory gamma query)
        time (embedding particle)) query // event.time < query}) :
    (subsystem_strictEventEmbedding admissible embedding query event).1.particlePair =
      Sym2.map embedding event.1.particlePair := by
  obtain ⟨first, second, normal, collision⟩ := event.1.collisionAt
  obtain ⟨ambientNormal, ambientCollision⟩ :=
    subsystem_collision_reflect
      (admissibleTrajectory_historyFreeContinuation admissible query)
      embedding event.1.time first second ⟨normal, collision⟩
  have history : TrajectoryPrefixEquivalent query
      (historyFreeContinuation (restrictTrajectory gamma query)) gamma :=
    restrictTrajectory_historyFreeContinuation (restrictTrajectory gamma query)
  have original : CollisionAtPair epsilon gamma event.1.time
      (embedding first) (embedding second) ambientNormal :=
    (history.collisionAtPair_iff_of_lt event.2 epsilon
      (embedding first) (embedding second) ambientNormal).mp ambientCollision
  let mapped := subsystem_strictEventEmbedding admissible embedding query event
  change mapped.1.particlePair = Sym2.map embedding event.1.particlePair
  rw [mapped.1.particlePair_eq_of_collisionAtPair original,
    event.1.particlePair_eq_of_collisionAtPair collision, Sym2.map_mk]

private theorem subsystem_strictEvent_full
    {d N K : ℕ} {epsilon : ℝ} {gamma : RawTrajectory d N}
    (admissible : AdmissibleTrajectory epsilon gamma)
    (embedding : Fin K ↪ Fin N) (query : ℝ≥0)
    (event : {event : CollisionOccurrenceOn epsilon gamma query // event.time < query})
    (retained : ∀ vertex ∈ event.1.particlePair, vertex ∈ Set.range embedding) :
    event ∈ Set.range (subsystem_strictEventEmbedding admissible embedding query) := by
  obtain ⟨first, second, normal, collision⟩ := event.1.collisionAt
  have firstMember : first ∈ event.1.particlePair := by
    rw [event.1.particlePair_eq_of_collisionAtPair collision]
    exact Sym2.mem_mk_left _ _
  have secondMember : second ∈ event.1.particlePair := by
    rw [event.1.particlePair_eq_of_collisionAtPair collision]
    exact Sym2.mem_mk_right _ _
  obtain ⟨localFirst, firstEq⟩ := retained first firstMember
  obtain ⟨localSecond, secondEq⟩ := retained second secondMember
  rw [← firstEq, ← secondEq] at collision
  have history : TrajectoryPrefixEquivalent query
      (historyFreeContinuation (restrictTrajectory gamma query)) gamma :=
    restrictTrajectory_historyFreeContinuation (restrictTrajectory gamma query)
  have ambientCollision : CollisionAtPair epsilon
      (historyFreeContinuation (restrictTrajectory gamma query)) event.1.time
      (embedding localFirst) (embedding localSecond) normal :=
    (history.collisionAtPair_iff_of_lt event.2 epsilon
      (embedding localFirst) (embedding localSecond) normal).mpr collision
  have localCollision := subsystem_collision_restrict embedding ambientCollision
  refine ⟨⟨⟨event.1.time, event.1.time_mem_window,
    ⟨localFirst, localSecond, normal, localCollision⟩⟩, event.2⟩, ?_⟩
  apply Subtype.ext
  apply Subtype.ext
  rfl

private theorem subsystem_strictEvent_closed
    {d N K : ℕ} {epsilon : ℝ} {gamma : RawTrajectory d N}
    (embedding : Fin K ↪ Fin N) (query : ℝ≥0)
    (isolated : ∀ time ∈ Set.Icc 0 query,
      ∀ (first : Fin K) (other : Fin N) (normal : Velocity d),
        CollisionAtPair epsilon gamma time (embedding first) other normal →
          other ∈ Set.range embedding)
    (event : {event : CollisionOccurrenceOn epsilon gamma query // event.time < query})
    (x y : Fin N) (connected : event.1.particlePair = Sym2.mk x y) :
    (x ∈ Set.range embedding ↔ y ∈ Set.range embedding) := by
  obtain ⟨first, second, normal, collision⟩ := event.1.collisionAt
  have pairClosed : first ∈ Set.range embedding ↔ second ∈ Set.range embedding := by
    constructor
    · rintro ⟨localFirst, firstEq⟩
      apply isolated event.1.time event.1.time_mem_window localFirst second normal
      simpa only [firstEq] using collision
    · rintro ⟨localSecond, secondEq⟩
      apply isolated event.1.time event.1.time_mem_window localSecond first (-normal)
      simpa only [secondEq] using collision.swap
  have pairs : Sym2.mk first second = Sym2.mk x y :=
    (event.1.particlePair_eq_of_collisionAtPair collision).symm.trans connected
  rcases Sym2.eq_iff.mp pairs with ⟨firstEq, secondEq⟩ | ⟨firstEq, secondEq⟩
  · simpa only [firstEq, secondEq] using pairClosed
  · simpa only [firstEq, secondEq] using pairClosed.symm

private theorem subsystem_finiteGate_iff
    {d N K : ℕ} {epsilon : ℝ} {gamma : RawTrajectory d N} {query : ℝ≥0}
    (sourceRegular : RegularTrajectoryOn epsilon gamma query)
    (embedding : Fin K ↪ Fin N)
    (localRegular : RegularTrajectoryOn epsilon
      (fun time particle => historyFreeContinuation (restrictTrajectory gamma query)
        time (embedding particle)) query)
    (isolated : ∀ time ∈ Set.Icc 0 query,
      ∀ (first : Fin K) (other : Fin N) (normal : Velocity d),
        CollisionAtPair epsilon gamma time (embedding first) other normal →
          other ∈ Set.range embedding)
    (reading : Definition43ClusterSizeReading) (Lambda Gamma : ℕ)
    (first second : Fin K) :
    localRegular.section4FiniteHistoryGate reading Lambda Gamma first second ↔
      sourceRegular.section4FiniteHistoryGate reading Lambda Gamma
        (embedding first) (embedding second) := by
  letI := localRegular.strictPastCollisionOccurrenceFintype
  letI := sourceRegular.strictPastCollisionOccurrenceFintype
  let G := @strictCollisionEventGraph d K epsilon
    (fun time particle => historyFreeContinuation (restrictTrajectory gamma query)
      time (embedding particle)) query localRegular.strictPastCollisionOccurrenceFintype
  let H := @strictCollisionEventGraph d N epsilon gamma query
    sourceRegular.strictPastCollisionOccurrenceFintype
  let events := subsystem_strictEventEmbedding sourceRegular.admissible embedding query
  have endpoints : ∀ event, H.endpoints (events event) =
      Sym2.map embedding (G.endpoints event) :=
    subsystem_strictEvent_endpoints sourceRegular.admissible embedding query
  have closed : ∀ event x y, H.Connects event x y →
      (x ∈ Set.range embedding ↔ y ∈ Set.range embedding) :=
    subsystem_strictEvent_closed embedding query isolated
  have full : ∀ event,
      (∀ vertex ∈ H.endpoints event, vertex ∈ Set.range embedding) →
      event ∈ Set.range events :=
    subsystem_strictEvent_full sourceRegular.admissible embedding query
  have graphComparison := subsystem_graph_gate_iff G H embedding events
    endpoints closed full reading Lambda Gamma first second
  have localRead := section4UnlayeredGraphGate_iso_iff
    localRegular.strictPastCollisionEventGraphIso reading Lambda Gamma first second
  have sourceRead := section4UnlayeredGraphGate_iso_iff
    sourceRegular.strictPastCollisionEventGraphIso reading Lambda Gamma
      (embedding first) (embedding second)
  change Section4UnlayeredGraphGate G reading Lambda Gamma first second ↔
    localRegular.section4FiniteHistoryGate reading Lambda Gamma first second at localRead
  change Section4UnlayeredGraphGate H reading Lambda Gamma
      (embedding first) (embedding second) ↔
    sourceRegular.section4FiniteHistoryGate reading Lambda Gamma
      (embedding first) (embedding second) at sourceRead
  exact localRead.symm.trans (graphComparison.trans sourceRead)

end HistoryGeometry

section PublicResult

/-- The specified incoming subsystem history is regular and its concrete causal
guard equals the ambient guard on every literal embedded distinct pair. -/
 theorem section4CausalHistoryGoverning_subsystem_of_isolated
    {d N K : ℕ} {epsilon : ℝ}
    {Pro : ModifiedGoverningProperty d N epsilon}
    {initial : Configuration d N}
    (source : ModifiedDynamicsCertificate epsilon Pro initial)
    (embedding : Fin K ↪ Fin N)
    (query : ℝ≥0)
    (sourceFinite :
      (collisionTimesUpTo epsilon source.trajectory query).Finite)
    (isolated : ∀ time ∈ Set.Icc 0 query,
      ∀ (first : Fin K) (other : Fin N) (normal : Velocity d),
        CollisionAtPair epsilon source.trajectory time
          (embedding first) other normal →
            other ∈ Set.range embedding)
    (reading : Definition43ClusterSizeReading) (Lambda Gamma : ℕ) :
    let localTrajectory : RawTrajectory d K := fun time particle =>
      historyFreeContinuation (restrictTrajectory source.trajectory query)
        time (embedding particle)
    ∃ localRegular : RegularTrajectoryOn epsilon localTrajectory query,
      ∀ (first second : Fin K) (different : first ≠ second),
        section4CausalHistoryGoverning reading Lambda Gamma query
          (admissibleHistoryOfTrajectory localTrajectory
            localRegular.admissible query)
          (distinctParticlePair first second different) =
        section4CausalHistoryGoverning reading Lambda Gamma query
          (source.history query)
          (distinctParticlePair (embedding first) (embedding second)
            (embedding.injective.ne different)) := by
  let sourceRegular : RegularTrajectoryOn epsilon source.trajectory query :=
    ⟨source.admissible, sourceFinite⟩
  let localRegular := subsystem_continuation_regular
    source.admissible embedding query sourceFinite isolated
  refine ⟨localRegular, ?_⟩
  intro first second different
  have finiteGate := subsystem_finiteGate_iff sourceRegular embedding localRegular
    isolated reading Lambda Gamma first second
  have sameDecision :
      (section4CausalHistoryGoverning reading Lambda Gamma query
        (admissibleHistoryOfTrajectory
          (fun time particle => historyFreeContinuation
            (restrictTrajectory source.trajectory query) time (embedding particle))
          localRegular.admissible query)
        (distinctParticlePair first second different) = true) ↔
      (section4CausalHistoryGoverning reading Lambda Gamma query (source.history query)
        (distinctParticlePair (embedding first) (embedding second)
          (embedding.injective.ne different)) = true) := by
    rw [section4CausalHistoryGoverning_eq_true_iff,
      section4CausalHistoryGoverning_eq_true_iff]
    rw [section4CausalHistoryGate_iff_regular localRegular reading Lambda Gamma _ rfl,
      section4CausalHistoryGate_iff_regular sourceRegular reading Lambda Gamma _ rfl]
    rw [RegularTrajectoryOn.section4FiniteHistoryPairGate_mk,
      RegularTrajectoryOn.section4FiniteHistoryPairGate_mk]
    exact finiteGate
  let left := section4CausalHistoryGoverning reading Lambda Gamma query
    (admissibleHistoryOfTrajectory
      (fun time particle => historyFreeContinuation
        (restrictTrajectory source.trajectory query) time (embedding particle))
      localRegular.admissible query)
    (distinctParticlePair first second different)
  let right := section4CausalHistoryGoverning reading Lambda Gamma query (source.history query)
    (distinctParticlePair (embedding first) (embedding second)
      (embedding.injective.ne different))
  change left = right
  change (left = true ↔ right = true) at sameDecision
  simpa using sameDecision

end PublicResult

end

end Boltzmann.HardSphere
