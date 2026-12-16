module

public import Boltzmann.HardSphere.Definition514AssociatedCarrierGluing

/-!
# General Definition 5.14 collision-occurrence embeddings

This construction uses only global admissibility and the literal component
trajectory projections.  A local collision supplies an ambient velocity
discontinuity, so the global collision law supplies an ambient collision at
the same time.  Exact two-particle discontinuity then makes the dependent
union over distinct Definition-5.14 components injective.

No C-molecule prescription is assumed; in particular, the ambient molecule
may carry overlap atoms.  The result is deliberately only an embedding.  A
surjective equivalence additionally needs an exact hypothesis saying that
every ambient collision belongs to one selected component.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule Classical
open scoped NNReal

noncomputable section

variable {parameters : Definition57Parameters} {ell : ℕ} {Q : Finset ℕ}
    (M : Definition57ExactFAtRoot parameters ell Q) (Hprev : Finset ℕ)

/-- A collision of a literal projected component trajectory is an ambient
collision at the same time whenever the ambient trajectory is admissible. -/
theorem definition514ProjectedCollisionAt_implies_ambient
    {d : ℕ} {epsilon : ℝ}
    (ambientLabels : NormalizedLineLabeling M.1.data.incidence)
    (part : Option (Definition514SingleRoot M Hprev))
    (componentLabels : NormalizedLineLabeling
      (definition514ComponentPart M Hprev part).data.incidence)
    (trajectory : RawTrajectory d M.1.data.incidence.lineCount)
    (admissible : AdmissibleTrajectory epsilon trajectory)
    (terminal : ℝ≥0)
    (hlocal : CollisionAt epsilon
      (definition514ProjectedComponentTrajectory M Hprev ambientLabels part
        componentLabels trajectory) terminal) :
    CollisionAt epsilon trajectory terminal := by
  rcases hlocal with ⟨first, second, omega, hcollision⟩
  have hfirst : VelocityDiscontinuousAt trajectory
      (definition514ComponentIndexEmbedding M Hprev ambientLabels part
        componentLabels first) terminal :=
    (definition514ProjectedComponentVelocityDiscontinuousAt_iff M Hprev
      ambientLabels part componentLabels trajectory first terminal).mp
        hcollision.discontinuities.first
  exact admissible.collisionLaw ⟨_, hfirst⟩

/-- Local-window version of the same implication.  This is the form supplied
by an associated topological reduction. -/
theorem definition514ProjectedCollisionAt_implies_ambient_of_admissibleOn
    {d : ℕ} {epsilon : ℝ} {times : Set ℝ≥0}
    (ambientLabels : NormalizedLineLabeling M.1.data.incidence)
    (part : Option (Definition514SingleRoot M Hprev))
    (componentLabels : NormalizedLineLabeling
      (definition514ComponentPart M Hprev part).data.incidence)
    (trajectory : RawTrajectory d M.1.data.incidence.lineCount)
    (admissible : AdmissibleTrajectoryOn epsilon trajectory times)
    (terminal : ℝ≥0) (hterminal : terminal ∈ times)
    (hlocal : CollisionAt epsilon
      (definition514ProjectedComponentTrajectory M Hprev ambientLabels part
        componentLabels trajectory) terminal) :
    CollisionAt epsilon trajectory terminal := by
  rcases hlocal with ⟨first, second, omega, hcollision⟩
  have hfirst : VelocityDiscontinuousAt trajectory
      (definition514ComponentIndexEmbedding M Hprev ambientLabels part
        componentLabels first) terminal :=
    (definition514ProjectedComponentVelocityDiscontinuousAt_iff M Hprev
      ambientLabels part componentLabels trajectory first terminal).mp
        hcollision.discontinuities.first
  exact admissible.collisionLaw hterminal ⟨_, hfirst⟩

/-- Time-preserving embedding of one component's collision occurrences into
the ambient collision-occurrence carrier. -/
def definition514ProjectedCollisionOccurrenceEmbedding
    {d : ℕ} {epsilon : ℝ}
    (ambientLabels : NormalizedLineLabeling M.1.data.incidence)
    (part : Option (Definition514SingleRoot M Hprev))
    (componentLabels : NormalizedLineLabeling
      (definition514ComponentPart M Hprev part).data.incidence)
    (trajectory : RawTrajectory d M.1.data.incidence.lineCount)
    (horizon : ℝ≥0)
    (admissible : AdmissibleTrajectoryOn epsilon trajectory
      (Set.Icc 0 horizon)) :
    CollisionOccurrenceOn epsilon
        (definition514ProjectedComponentTrajectory M Hprev ambientLabels part
          componentLabels trajectory) horizon ↪
      CollisionOccurrenceOn epsilon trajectory horizon where
  toFun event :=
    ⟨event.1, event.2.1,
      definition514ProjectedCollisionAt_implies_ambient_of_admissibleOn M Hprev
        ambientLabels part componentLabels trajectory admissible event.1
          event.2.1 event.2.2⟩
  inj' first second heq := by
    apply Subtype.ext
    exact congrArg
      (fun event : CollisionOccurrenceOn epsilon trajectory horizon => event.1)
        heq

@[simp]
theorem definition514ProjectedCollisionOccurrenceEmbedding_time
    {d : ℕ} {epsilon : ℝ}
    (ambientLabels : NormalizedLineLabeling M.1.data.incidence)
    (part : Option (Definition514SingleRoot M Hprev))
    (componentLabels : NormalizedLineLabeling
      (definition514ComponentPart M Hprev part).data.incidence)
    (trajectory : RawTrajectory d M.1.data.incidence.lineCount)
    (horizon : ℝ≥0)
    (admissible : AdmissibleTrajectoryOn epsilon trajectory
      (Set.Icc 0 horizon))
    (event : CollisionOccurrenceOn epsilon
      (definition514ProjectedComponentTrajectory M Hprev ambientLabels part
        componentLabels trajectory) horizon) :
    (definition514ProjectedCollisionOccurrenceEmbedding M Hprev ambientLabels
      part componentLabels trajectory horizon admissible event).1 = event.1 :=
  rfl

/-- The dependent union of projected-component collision occurrences embeds
in the ambient collision-occurrence carrier.  Cross-component injectivity is
forced by the ambient exact-two-discontinuity collision law. -/
def definition514ProjectedCollisionOccurrenceFamilyEmbedding
    {d : ℕ} {epsilon : ℝ}
    (ambientLabels : NormalizedLineLabeling M.1.data.incidence)
    (componentLabels : (part : Option (Definition514SingleRoot M Hprev)) →
      NormalizedLineLabeling
        (definition514ComponentPart M Hprev part).data.incidence)
    (trajectory : RawTrajectory d M.1.data.incidence.lineCount)
    (horizon : ℝ≥0)
    (admissible : AdmissibleTrajectoryOn epsilon trajectory
      (Set.Icc 0 horizon)) :
    (Σ part : Option (Definition514SingleRoot M Hprev),
      CollisionOccurrenceOn epsilon
        (definition514ProjectedComponentTrajectory M Hprev ambientLabels part
          (componentLabels part) trajectory) horizon) ↪
      CollisionOccurrenceOn epsilon trajectory horizon where
  toFun entry :=
    definition514ProjectedCollisionOccurrenceEmbedding M Hprev ambientLabels
      entry.1 (componentLabels entry.1) trajectory horizon admissible entry.2
  inj' := by
    rintro ⟨firstPart, firstEvent⟩ ⟨secondPart, secondEvent⟩ heq
    have htime : firstEvent.1 = secondEvent.1 :=
      congrArg Subtype.val heq
    rcases firstEvent.2.2 with
      ⟨firstA, firstB, firstOmega, firstCollision⟩
    rcases secondEvent.2.2 with
      ⟨secondA, secondB, secondOmega, secondCollision⟩
    let firstEmbedding :=
      definition514ComponentIndexEmbedding M Hprev ambientLabels firstPart
        (componentLabels firstPart)
    let secondEmbedding :=
      definition514ComponentIndexEmbedding M Hprev ambientLabels secondPart
        (componentLabels secondPart)
    have hfirstA : VelocityDiscontinuousAt trajectory
        (firstEmbedding firstA) firstEvent.1 :=
      (definition514ProjectedComponentVelocityDiscontinuousAt_iff M Hprev
        ambientLabels firstPart (componentLabels firstPart) trajectory firstA
          firstEvent.1).mp firstCollision.discontinuities.first
    have hsecondA0 : VelocityDiscontinuousAt trajectory
        (secondEmbedding secondA) secondEvent.1 :=
      (definition514ProjectedComponentVelocityDiscontinuousAt_iff M Hprev
        ambientLabels secondPart (componentLabels secondPart) trajectory secondA
          secondEvent.1).mp secondCollision.discontinuities.first
    have hsecondB0 : VelocityDiscontinuousAt trajectory
        (secondEmbedding secondB) secondEvent.1 :=
      (definition514ProjectedComponentVelocityDiscontinuousAt_iff M Hprev
        ambientLabels secondPart (componentLabels secondPart) trajectory secondB
          secondEvent.1).mp secondCollision.discontinuities.second
    have hsecondA : VelocityDiscontinuousAt trajectory
        (secondEmbedding secondA) firstEvent.1 := by
      rw [htime]
      exact hsecondA0
    have hsecondB : VelocityDiscontinuousAt trajectory
        (secondEmbedding secondB) firstEvent.1 := by
      rw [htime]
      exact hsecondB0
    obtain ⟨ambientA, ambientB, ambientOmega, ambientCollision⟩ :=
      admissible.collisionLaw firstEvent.2.1
        ⟨firstEmbedding firstA, hfirstA⟩
    have hfirstCases :=
      (ambientCollision.discontinuities.only (firstEmbedding firstA)).mp hfirstA
    have hsecondACases :=
      (ambientCollision.discontinuities.only
        (secondEmbedding secondA)).mp hsecondA
    have hsecondBCases :=
      (ambientCollision.discontinuities.only
        (secondEmbedding secondB)).mp hsecondB
    have hparts : firstPart = secondPart := by
      rcases hfirstCases with hfirstAmbientA | hfirstAmbientB
      · rcases hsecondACases with hsecondAmbientA | hsecondAmbientB
        · exact definition514ComponentIndexEmbedding_eq_implies_part_eq
            M Hprev ambientLabels (componentLabels firstPart)
              (componentLabels secondPart) firstA secondA
                (hfirstAmbientA.trans hsecondAmbientA.symm)
        · rcases hsecondBCases with hsecondBAmbientA | hsecondBAmbientB
          · exact definition514ComponentIndexEmbedding_eq_implies_part_eq
              M Hprev ambientLabels (componentLabels firstPart)
                (componentLabels secondPart) firstA secondB
                  (hfirstAmbientA.trans hsecondBAmbientA.symm)
          · exact False.elim (secondCollision.discontinuities.distinct
              (secondEmbedding.injective
                (hsecondAmbientB.trans hsecondBAmbientB.symm)))
      · rcases hsecondACases with hsecondAmbientA | hsecondAmbientB
        · rcases hsecondBCases with hsecondBAmbientA | hsecondBAmbientB
          · exact False.elim (secondCollision.discontinuities.distinct
              (secondEmbedding.injective
                (hsecondAmbientA.trans hsecondBAmbientA.symm)))
          · exact definition514ComponentIndexEmbedding_eq_implies_part_eq
              M Hprev ambientLabels (componentLabels firstPart)
                (componentLabels secondPart) firstA secondB
                  (hfirstAmbientB.trans hsecondBAmbientB.symm)
        · exact definition514ComponentIndexEmbedding_eq_implies_part_eq
            M Hprev ambientLabels (componentLabels firstPart)
              (componentLabels secondPart) firstA secondA
                (hfirstAmbientB.trans hsecondAmbientB.symm)
    subst secondPart
    have hevents : firstEvent = secondEvent := by
      apply Subtype.ext
      exact htime
    cases hevents
    rfl

@[simp]
theorem definition514ProjectedCollisionOccurrenceFamilyEmbedding_time
    {d : ℕ} {epsilon : ℝ}
    (ambientLabels : NormalizedLineLabeling M.1.data.incidence)
    (componentLabels : (part : Option (Definition514SingleRoot M Hprev)) →
      NormalizedLineLabeling
        (definition514ComponentPart M Hprev part).data.incidence)
    (trajectory : RawTrajectory d M.1.data.incidence.lineCount)
    (horizon : ℝ≥0)
    (admissible : AdmissibleTrajectoryOn epsilon trajectory
      (Set.Icc 0 horizon))
    (entry : Σ part : Option (Definition514SingleRoot M Hprev),
      CollisionOccurrenceOn epsilon
        (definition514ProjectedComponentTrajectory M Hprev ambientLabels part
          (componentLabels part) trajectory) horizon) :
    (definition514ProjectedCollisionOccurrenceFamilyEmbedding M Hprev
      ambientLabels componentLabels trajectory horizon admissible entry).1 =
        entry.2.1 :=
  rfl

/-- Exact missing hypothesis for upgrading the family embedding to an
equivalence: every ambient collision in the selected horizon occurs in one
literal projected component.  Global admissibility alone does not imply this
no-cross-component-collision statement. -/
def Definition514ProjectedCollisionOccurrenceCover
    {d : ℕ} {epsilon : ℝ}
    (ambientLabels : NormalizedLineLabeling M.1.data.incidence)
    (componentLabels : (part : Option (Definition514SingleRoot M Hprev)) →
      NormalizedLineLabeling
        (definition514ComponentPart M Hprev part).data.incidence)
    (trajectory : RawTrajectory d M.1.data.incidence.lineCount)
    (horizon : ℝ≥0) : Prop :=
  ∀ terminal : ℝ≥0, terminal ∈ Set.Icc 0 horizon →
    CollisionAt epsilon trajectory terminal →
      ∃ part : Option (Definition514SingleRoot M Hprev),
        CollisionAt epsilon
          (definition514ProjectedComponentTrajectory M Hprev ambientLabels part
            (componentLabels part) trajectory) terminal

/-- A genuine family of local labeled associated reductions supplies the
collision cover automatically.  For an ambient collision, select either
discontinuous endpoint's canonical component; the local trajectory sees the
same discontinuity, and its associated-window collision law supplies the
local event. -/
theorem definition514ProjectedCollisionOccurrenceCover_of_componentReductions
    {d : ℕ} {epsilon : ℝ}
    (layerWidth : PositiveLayerWidth)
    (ambientLabels : NormalizedLineLabeling M.1.data.incidence)
    (componentLabels : (part : Option (Definition514SingleRoot M Hprev)) →
      NormalizedLineLabeling
        (definition514ComponentPart M Hprev part).data.incidence)
    (trajectory : RawTrajectory d M.1.data.incidence.lineCount)
    (componentReductions :
      (part : Option (Definition514SingleRoot M Hprev)) →
        LabeledAssociatedTopologicalReduction
          (definition514ComponentPart M Hprev part).data epsilon
          (definition514ProjectedComponentTrajectory M Hprev ambientLabels part
            (componentLabels part) trajectory)
          layerWidth.1 (componentLabels part)) :
    Definition514ProjectedCollisionOccurrenceCover (epsilon := epsilon)
      M Hprev ambientLabels componentLabels trajectory
        (associatedTransportTime M.1.data layerWidth.1) := by
  intro terminal hterminal hcollision
  rcases hcollision with ⟨ambientA, ambientB, ambientOmega, ambientCollision⟩
  let part := definition514AmbientParticlePart M Hprev ambientLabels ambientA
  have hrange : ambientA ∈ Set.range
      (definition514ComponentIndexEmbedding M Hprev ambientLabels part
        (componentLabels part)) :=
    (definition514AmbientParticle_mem_componentIndexRange_iff_part M Hprev
      ambientLabels componentLabels part ambientA).mpr rfl
  rcases hrange with ⟨localA, hlocalA⟩
  have hlocalDiscontinuous : VelocityDiscontinuousAt
      (definition514ProjectedComponentTrajectory M Hprev ambientLabels part
        (componentLabels part) trajectory) localA terminal :=
    (definition514ProjectedComponentVelocityDiscontinuousAt_iff M Hprev
      ambientLabels part (componentLabels part) trajectory localA terminal).mpr
        (by rw [hlocalA]; exact ambientCollision.discontinuities.first)
  have hlocalWindow : terminal ∈ associatedReductionTimeWindow
      (definition514ComponentPart M Hprev part).data layerWidth.1 := by
    change terminal ∈ Set.Icc 0
      (associatedTransportTime
        (definition514ComponentPart M Hprev part).data layerWidth.1)
    rw [← definition514Ambient_component_associatedTransportTime_eq M Hprev
      layerWidth.1 part]
    exact hterminal
  exact ⟨part,
    (componentReductions part).reduction.trajectoryAdmissible.collisionLaw
      hlocalWindow ⟨localA, hlocalDiscontinuous⟩⟩

/-- The exact collision-cover hypothesis is equivalent to surjectivity of the
canonical family embedding; hence it neither loses nor adds event data. -/
theorem definition514ProjectedCollisionOccurrenceFamilyEmbedding_surjective_iff
    {d : ℕ} {epsilon : ℝ}
    (ambientLabels : NormalizedLineLabeling M.1.data.incidence)
    (componentLabels : (part : Option (Definition514SingleRoot M Hprev)) →
      NormalizedLineLabeling
        (definition514ComponentPart M Hprev part).data.incidence)
    (trajectory : RawTrajectory d M.1.data.incidence.lineCount)
    (horizon : ℝ≥0)
    (admissible : AdmissibleTrajectoryOn epsilon trajectory
      (Set.Icc 0 horizon)) :
    Function.Surjective
        (definition514ProjectedCollisionOccurrenceFamilyEmbedding M Hprev
          ambientLabels componentLabels trajectory horizon admissible) ↔
      Definition514ProjectedCollisionOccurrenceCover (epsilon := epsilon)
        M Hprev ambientLabels componentLabels trajectory horizon := by
  constructor
  · intro hsurjective terminal hwindow hcollision
    let ambientEvent : CollisionOccurrenceOn epsilon trajectory horizon :=
      ⟨terminal, hwindow, hcollision⟩
    obtain ⟨entry, hentry⟩ := hsurjective ambientEvent
    refine ⟨entry.1, ?_⟩
    have htime : entry.2.1 = terminal :=
      congrArg
        (fun event : CollisionOccurrenceOn epsilon trajectory horizon =>
          event.1) hentry
    rw [← htime]
    exact entry.2.2.2
  · intro hcover event
    obtain ⟨part, hlocal⟩ :=
      hcover event.1 event.2.1 event.2.2
    refine ⟨⟨part, ⟨event.1, event.2.1, hlocal⟩⟩, ?_⟩
    apply Subtype.ext
    rfl

/-- Under precisely the ambient-collision cover hypothesis, the dependent
union of local projected collision occurrences is equivalent to the ambient
collision-occurrence carrier. -/
def definition514ProjectedCollisionOccurrenceFamilyEquiv
    {d : ℕ} {epsilon : ℝ}
    (ambientLabels : NormalizedLineLabeling M.1.data.incidence)
    (componentLabels : (part : Option (Definition514SingleRoot M Hprev)) →
      NormalizedLineLabeling
        (definition514ComponentPart M Hprev part).data.incidence)
    (trajectory : RawTrajectory d M.1.data.incidence.lineCount)
    (horizon : ℝ≥0)
    (admissible : AdmissibleTrajectoryOn epsilon trajectory
      (Set.Icc 0 horizon))
    (cover : Definition514ProjectedCollisionOccurrenceCover (epsilon := epsilon)
      M Hprev ambientLabels componentLabels trajectory horizon) :
    (Σ part : Option (Definition514SingleRoot M Hprev),
      CollisionOccurrenceOn epsilon
        (definition514ProjectedComponentTrajectory M Hprev ambientLabels part
          (componentLabels part) trajectory) horizon) ≃
      CollisionOccurrenceOn epsilon trajectory horizon :=
  Equiv.ofBijective
    (definition514ProjectedCollisionOccurrenceFamilyEmbedding M Hprev
      ambientLabels componentLabels trajectory horizon admissible)
    ⟨(definition514ProjectedCollisionOccurrenceFamilyEmbedding M Hprev
        ambientLabels componentLabels trajectory horizon admissible).injective,
      (definition514ProjectedCollisionOccurrenceFamilyEmbedding_surjective_iff
        M Hprev ambientLabels componentLabels trajectory horizon admissible).mpr
          cover⟩

/-- In the associated-horizon setting, a family of local labeled associated
reductions discharges the exact cover premise, so the only remaining ambient
assumption is the local-window admissibility required to map local collisions
back to genuine ambient collisions. -/
def definition514ProjectedCollisionOccurrenceFamilyEquiv_of_componentReductions
    {d : ℕ} {epsilon : ℝ}
    (layerWidth : PositiveLayerWidth)
    (ambientLabels : NormalizedLineLabeling M.1.data.incidence)
    (componentLabels : (part : Option (Definition514SingleRoot M Hprev)) →
      NormalizedLineLabeling
        (definition514ComponentPart M Hprev part).data.incidence)
    (trajectory : RawTrajectory d M.1.data.incidence.lineCount)
    (ambientAdmissible : AdmissibleTrajectoryOn epsilon trajectory
      (associatedReductionTimeWindow M.1.data layerWidth.1))
    (componentReductions :
      (part : Option (Definition514SingleRoot M Hprev)) →
        LabeledAssociatedTopologicalReduction
          (definition514ComponentPart M Hprev part).data epsilon
          (definition514ProjectedComponentTrajectory M Hprev ambientLabels part
            (componentLabels part) trajectory)
          layerWidth.1 (componentLabels part)) :
    (Σ part : Option (Definition514SingleRoot M Hprev),
      CollisionOccurrenceOn epsilon
        (definition514ProjectedComponentTrajectory M Hprev ambientLabels part
          (componentLabels part) trajectory)
        (associatedTransportTime M.1.data layerWidth.1)) ≃
      CollisionOccurrenceOn epsilon trajectory
        (associatedTransportTime M.1.data layerWidth.1) :=
  definition514ProjectedCollisionOccurrenceFamilyEquiv M Hprev ambientLabels
    componentLabels trajectory (associatedTransportTime M.1.data layerWidth.1)
      ambientAdmissible
      (definition514ProjectedCollisionOccurrenceCover_of_componentReductions
        M Hprev layerWidth ambientLabels componentLabels trajectory
          componentReductions)

@[simp]
theorem definition514ProjectedCollisionOccurrenceFamilyEquiv_of_componentReductions_time
    {d : ℕ} {epsilon : ℝ}
    (layerWidth : PositiveLayerWidth)
    (ambientLabels : NormalizedLineLabeling M.1.data.incidence)
    (componentLabels : (part : Option (Definition514SingleRoot M Hprev)) →
      NormalizedLineLabeling
        (definition514ComponentPart M Hprev part).data.incidence)
    (trajectory : RawTrajectory d M.1.data.incidence.lineCount)
    (ambientAdmissible : AdmissibleTrajectoryOn epsilon trajectory
      (associatedReductionTimeWindow M.1.data layerWidth.1))
    (componentReductions :
      (part : Option (Definition514SingleRoot M Hprev)) →
        LabeledAssociatedTopologicalReduction
          (definition514ComponentPart M Hprev part).data epsilon
          (definition514ProjectedComponentTrajectory M Hprev ambientLabels part
            (componentLabels part) trajectory)
          layerWidth.1 (componentLabels part))
    (entry : Σ part : Option (Definition514SingleRoot M Hprev),
      CollisionOccurrenceOn epsilon
        (definition514ProjectedComponentTrajectory M Hprev ambientLabels part
          (componentLabels part) trajectory)
        (associatedTransportTime M.1.data layerWidth.1)) :
    (definition514ProjectedCollisionOccurrenceFamilyEquiv_of_componentReductions
      M Hprev layerWidth ambientLabels componentLabels trajectory
        ambientAdmissible componentReductions entry).1 = entry.2.1 :=
  rfl

end

end Boltzmann.HardSphere
