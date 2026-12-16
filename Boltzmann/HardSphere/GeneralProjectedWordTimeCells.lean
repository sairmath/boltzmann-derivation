module

public import Boltzmann.HardSphere.GeneralProjectedWordSideIncidence

/-!
# Exact physical-word edge-time cells under component projection

Locked source: arXiv:2408.07818v3, Definitions 3.1--3.8 and 5.14,
and Definition 7.3 / Remark 7.4(1), printed pages 25--28, 49 and 64--65.
The SAME actual edge map preserves the COMPLETE incidence-defined time
cell, with the original strictly-after / at-or-before convention. Both
word clocks come from their actual independently enumerated collisions.

The proof uses exact ranked touching atoms and unchanged actual times;
it does not infer endpoints or intervals from edge counts. Empty lines
retain their full nonnegative time cell. The last cell is NOT artificially
cut off at the observation query. Equality of these cells does not assert
free flight outside the observed history, maximal-piece agreement, phase
equality, local oracle acceptance, a reduction, or Proposition 7.5.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule Classical
open scoped NNReal

noncomputable section

private theorem gapTimeCell_eq_of_touchClocks
    {n k : ℕ}
    (source : List {pair : Fin n × Fin n // pair.1 ≠ pair.2})
    (target : List {pair : Fin k × Fin k // pair.1 ≠ pair.2})
    (sourceParticle : Fin n) (targetParticle : Fin k)
    (counts : physicalCollisionWordTouchCount source sourceParticle =
      physicalCollisionWordTouchCount target targetParticle)
    (sourceTimes : Fin source.length → ℝ) (targetTimes : Fin target.length → ℝ)
    (clock : ∀ index : Fin (physicalCollisionWordTouchCount source sourceParticle),
      targetTimes (physicalCollisionWordTouchEvent target targetParticle (Fin.cast counts index)) =
        sourceTimes (physicalCollisionWordTouchEvent source sourceParticle index))
    (gap : Fin (physicalCollisionWordTouchCount source sourceParticle + 1)) :
    definition73EdgeTimeCell
        (fun atom => targetTimes ((physicalCollisionWordAtomEquivIdentity target).symm atom))
        (physicalCollisionWordGapEdge target targetParticle
          (Fin.cast (congrArg (fun count => count + 1) counts) gap)) =
      definition73EdgeTimeCell
        (fun atom => sourceTimes ((physicalCollisionWordAtomEquivIdentity source).symm atom))
        (physicalCollisionWordGapEdge source sourceParticle gap) := by
  ext time
  rw [mem_definition73PhysicalCollisionWordGapTimeCell_iff,
    mem_definition73PhysicalCollisionWordGapTimeCell_iff]
  constructor
  · rintro ⟨lower, upper⟩
    constructor
    · intro index rank
      have bound := lower (Fin.cast counts index) rank
      rwa [clock index] at bound
    · intro index rank
      have bound := upper (Fin.cast counts index) rank
      rwa [clock index] at bound
  · rintro ⟨lower, upper⟩
    constructor
    · intro index rank
      let localIndex := Fin.cast counts.symm index
      have bound := lower localIndex rank
      have same := clock localIndex
      simp only [localIndex, Fin.cast_cast, Fin.cast_refl, id_eq] at same
      rwa [← same] at bound
    · intro index rank
      let localIndex := Fin.cast counts.symm index
      have bound := upper localIndex rank
      have same := clock localIndex
      simp only [localIndex, Fin.cast_cast, Fin.cast_refl, id_eq] at same
      rwa [← same] at bound

variable {parameters : Definition57Parameters} {ell : ℕ} {Q : Finset ℕ}
    (M : Definition57ExactFAtRoot parameters ell Q) (Hprev : Finset ℕ)
    {d : ℕ} {epsilon : ℝ} {tau : ℝ≥0}
    (context : GeneralMoleculePrescriptionContext d M.1.data epsilon tau)
    (ambientLabels : NormalizedLineLabeling M.1.data.incidence)
    (z0 : Configuration d M.1.data.incidence.lineCount)
    (certificate : ModifiedDynamicsCertificate epsilon
      (generalMoleculePrescribedGoverningProperty context ambientLabels) z0)
    (part : Option (Definition514SingleRoot M Hprev))
    (componentLabels : NormalizedLineLabeling
      (definition514ComponentPart M Hprev part).data.incidence)
    {query : ℝ≥0}
    (regular : RegularTrajectoryOn epsilon certificate.trajectory query)

local notation "Projected" => definition514GeneralProjectedComponent_regularTrajectoryOn M Hprev
  context ambientLabels z0 certificate part componentLabels regular
local notation "LocalWord" => RegularTrajectoryOn.strictPastCollisionOrderedPairs Projected
local notation "AmbientWord" => regular.strictPastCollisionOrderedPairs
local notation "Embedding" => definition514ComponentIndexEmbedding M Hprev ambientLabels
  part componentLabels
local notation "Counts" => definition514GeneralProjectedComponentWord_touchCount M Hprev context
  ambientLabels z0 certificate part componentLabels regular
local notation "AtomEquiv" => definition514GeneralProjectedComponentWordAtomEquiv M Hprev
  context ambientLabels z0 certificate part componentLabels regular
local notation "EdgeEquiv" => definition514GeneralProjectedComponentWordEdgeEquiv M Hprev
  context ambientLabels z0 certificate part componentLabels regular

/-- The original time cell of EVERY actual local gap is exactly that
of its corresponding ambient gap, including absent boundary events. -/
theorem definition514GeneralProjectedComponentWordEdgeEquiv_timeCell
    (edge : (physicalCollisionWordRawIncidence LocalWord).Edge) :
    definition73EdgeTimeCell
        (fun atom => (regular.strictPastCollisionWordAtomTime atom : ℝ))
        ((EdgeEquiv) edge).1 =
      definition73EdgeTimeCell
        (fun atom => ((Projected).strictPastCollisionWordAtomTime atom : ℝ)) edge := by
  obtain ⟨⟨particle, gap⟩, rfl⟩ :=
    (physicalCollisionWordEdgeEquivIdentity LocalWord).surjective edge
  change definition73EdgeTimeCell _
      ((EdgeEquiv) (physicalCollisionWordGapEdge LocalWord particle gap)).1 = _
  rw [definition514GeneralProjectedComponentWordEdgeEquiv_gap]
  let ambientTimes := fun event : Fin (AmbientWord).length =>
    (regular.strictPastCollisionTime
      (Fin.cast regular.strictPastCollisionOrderedPairs_length event) : ℝ)
  let localTimes := fun event : Fin (LocalWord).length =>
    ((Projected).strictPastCollisionTime
      (Fin.cast (Projected).strictPastCollisionOrderedPairs_length event) : ℝ)
  have clock (index : Fin (physicalCollisionWordTouchCount LocalWord particle)) :
      ambientTimes (physicalCollisionWordTouchEvent AmbientWord ((Embedding) particle)
        (Fin.cast ((Counts) particle) index)) =
      localTimes (physicalCollisionWordTouchEvent LocalWord particle index) := by
    have actual := definition514GeneralProjectedComponentWordAtomEquiv_time M Hprev context
      ambientLabels z0 certificate part componentLabels regular
      (physicalCollisionWordTouchAtom LocalWord particle index)
    rw [definition514GeneralProjectedComponentWordAtomEquiv_touchAtom] at actual
    simpa only [RegularTrajectoryOn.strictPastCollisionWordAtomTime,
      physicalCollisionWordTouchAtom, Equiv.symm_apply_apply] using
      congrArg (fun time : ℝ≥0 => (time : ℝ)) actual
  exact gapTimeCell_eq_of_touchClocks LocalWord AmbientWord particle
    ((Embedding) particle) ((Counts) particle) localTimes ambientTimes clock gap

end

end Boltzmann.HardSphere
