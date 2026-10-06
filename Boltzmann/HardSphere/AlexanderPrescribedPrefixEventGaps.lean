module

public import Boltzmann.HardSphere.AlexanderPrescribedPrefixEventSchedule

/-!
# Actual particle-local gaps between consecutive prefix atoms

The complete literal line walk and its proved chronological event map
exclude an intervening collision of the same physical particle. Collisions
of other particles and noncollisional overlaps are not excluded. The first
event has no earlier particle collision, including at time zero, and the
last event has an event-free open tail to the incoming observation.

The atom-fiber argument below is exactly the property constructed by
`exists_eventTraversal`; it is not an assumed physical reduction field.
Both the true ordered walk and the actual event map remain explicit.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

open Classical
open scoped NNReal

namespace Boltzmann.Molecule.AlexanderPrescribedPrefix

open Boltzmann.HardSphere

private theorem ordered_no_between {α : Type*} (time : α → ℝ≥0)
    {before after : List α} {first second atom : α}
    (ordered : (before ++ first :: second :: after).Pairwise (fun x y => time x < time y))
    (member : atom ∈ before ++ first :: second :: after) :
    ¬ (time first < time atom ∧ time atom < time second) := by
  rintro ⟨later, earlier⟩
  have parts := List.pairwise_append.mp ordered
  rcases List.mem_append.mp member with preceding | following
  · exact lt_asymm (parts.2.2 atom preceding first (by simp)) later
  · rcases List.mem_cons.mp following with equal | following
    · exact later.ne (congrArg time equal).symm
    · rcases List.mem_cons.mp following with equal | following
      · exact earlier.ne (congrArg time equal)
      · exact lt_asymm ((List.pairwise_cons.mp (List.pairwise_cons.mp parts.2.1).2).1
          atom following) earlier

private theorem ordered_first_le {α : Type*} (time : α → ℝ≥0)
    {first atom : α} {after : List α}
    (ordered : (first :: after).Pairwise (fun x y => time x < time y))
    (member : atom ∈ first :: after) : time first ≤ time atom := by
  rcases List.mem_cons.mp member with equal | member
  · exact le_of_eq (congrArg time equal).symm
  · exact ((List.pairwise_cons.mp ordered).1 atom member).le

private theorem ordered_le_last {α : Type*} (time : α → ℝ≥0)
    {last atom : α} {before : List α}
    (ordered : (before ++ [last]).Pairwise (fun x y => time x < time y))
    (member : atom ∈ before ++ [last]) : time atom ≤ time last := by
  rcases List.mem_append.mp member with member | member
  · exact ((List.pairwise_append.mp ordered).2.2 atom member last (by simp)).le
  · exact le_of_eq (congrArg time (List.mem_singleton.mp member))

variable {data : MoleculeData} {labels : NormalizedLineLabeling data.incidence}
  {d : ℕ} {ε : ℝ} {γ : RawTrajectory d data.incidence.lineCount} {T : ℝ≥0}
  {word : List (AlexanderBackwardPair data.incidence.lineCount)}
  {completed : AtomSubmolecule data}

/-- Consecutive literal atoms in a complete particle walk bound a genuine
nonempty open interval with no collision of that SAME physical particle. -/
theorem particleCollisionFree_between_consecutive
    (actual : ActualBackwardCollisionWord ε γ T word)
    (parsed : AlexanderPrescribedWordParse data labels word completed)
    (source : data.WellFormed) (line : data.incidence.Line)
    {lower upper : (incidence data completed).Edge} {start : (incidence data completed).Atom}
    (walk : (incidence data completed).LineTraversal lower start upper)
    (fiber : ∀ atom, atom ∈ walk.atoms ↔ (incidence data completed).AtomOnLine atom line)
    (before after : List (incidence data completed).Atom)
    (first second : (incidence data completed).Atom)
    (split : walk.atoms = before ++ first :: second :: after) :
    ParticleCollisionFreeInterval ε γ (labels line)
      (eventTime actual parsed source.parentAcyclic first)
      (eventTime actual parsed source.parentAcyclic second) := by
  have ordered := traversal_eventTime_pairwise actual parsed source.parentAcyclic walk
  rw [split] at ordered
  have order := (List.pairwise_cons.mp (List.pairwise_append.mp ordered).2.1).1 second (by simp)
  refine ⟨order, Set.disjoint_left.mpr ?_⟩
  intro t between physical
  obtain ⟨atom, member, time⟩ := (particleCollision_iff_exists_listAtom actual parsed source line
    walk.atoms fiber (between.2.trans (eventTime_lt actual parsed source.parentAcyclic second))).mp physical
  rw [split] at member
  apply ordered_no_between (eventTime actual parsed source.parentAcyclic) ordered member
  simpa only [time, Set.mem_Ioo] using between

/-- No collision of the particle precedes the actual first atom. This
statement includes zero; it does not discard a possible zero-time event. -/
theorem no_particleCollision_before_first
    (actual : ActualBackwardCollisionWord ε γ T word)
    (parsed : AlexanderPrescribedWordParse data labels word completed)
    (source : data.WellFormed) (line : data.incidence.Line)
    {lower upper : (incidence data completed).Edge} {start : (incidence data completed).Atom}
    (walk : (incidence data completed).LineTraversal lower start upper)
    (fiber : ∀ atom, atom ∈ walk.atoms ↔ (incidence data completed).AtomOnLine atom line)
    (first : (incidence data completed).Atom) (after : List (incidence data completed).Atom)
    (split : walk.atoms = first :: after) {t : ℝ≥0}
    (before : t < eventTime actual parsed source.parentAcyclic first) :
    ¬ ParticleCollisionAt ε γ (labels line) t := by
  intro physical
  obtain ⟨atom, member, time⟩ := (particleCollision_iff_exists_listAtom actual parsed source line
    walk.atoms fiber (before.trans (eventTime_lt actual parsed source.parentAcyclic first))).mp physical
  have ordered := traversal_eventTime_pairwise actual parsed source.parentAcyclic walk
  rw [split] at ordered member
  have bound := ordered_first_le (eventTime actual parsed source.parentAcyclic) ordered member
  rw [time] at bound
  exact (not_lt_of_ge bound) before

/-- The last literal atom leaves a nonempty collision-free particle tail
strictly before the observation, which may itself be a collision. -/
theorem particleCollisionFree_after_last
    (actual : ActualBackwardCollisionWord ε γ T word)
    (parsed : AlexanderPrescribedWordParse data labels word completed)
    (source : data.WellFormed) (line : data.incidence.Line)
    {lower upper : (incidence data completed).Edge} {start : (incidence data completed).Atom}
    (walk : (incidence data completed).LineTraversal lower start upper)
    (fiber : ∀ atom, atom ∈ walk.atoms ↔ (incidence data completed).AtomOnLine atom line)
    (before : List (incidence data completed).Atom) (last : (incidence data completed).Atom)
    (split : walk.atoms = before ++ [last]) :
    ParticleCollisionFreeInterval ε γ (labels line)
      (eventTime actual parsed source.parentAcyclic last) T := by
  refine ⟨eventTime_lt actual parsed source.parentAcyclic last, Set.disjoint_left.mpr ?_⟩
  intro t between physical
  obtain ⟨atom, member, time⟩ := (particleCollision_iff_exists_listAtom actual parsed source line
    walk.atoms fiber between.2).mp physical
  have ordered := traversal_eventTime_pairwise actual parsed source.parentAcyclic walk
  rw [split] at ordered member
  have bound := ordered_le_last (eventTime actual parsed source.parentAcyclic) ordered member
  rw [time] at bound
  exact (not_lt_of_ge bound) between.1

/-- A vacant particle has a free open observation interval when the
observation is positive; nonemptiness is not silently assumed at zero. -/
theorem vacant_particleCollisionFree (actual : ActualBackwardCollisionWord ε γ T word)
    (parsed : AlexanderPrescribedWordParse data labels word completed)
    (source : data.WellFormed) (line : VacantLine data completed) (positive : 0 < T) :
    ParticleCollisionFreeInterval ε γ (labels line.1) 0 T :=
  ⟨positive, Set.disjoint_left.mpr (fun _ between physical =>
    vacant_no_particleCollision actual parsed source line between.2 physical)⟩

end Boltzmann.Molecule.AlexanderPrescribedPrefix
