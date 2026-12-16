module

public import Boltzmann.HardSphere.Definition514AssociatedAtomCarrierGluing

/-!
# Projected occurrence pushforwards for Definition 5.14

Every overlap of a literal projected component trajectory is an overlap of
the same ambient trajectory after mapping its unordered particle pair through
the canonical component-index embedding.  This file records that map as an
embedding, both for one component and for the dependent union of all residual
and single-root components.

The construction is valid for the complete Definition-5.7 carrier: no
`CMoleculePrescriptionContext` is assumed and O-atoms are not discarded.
Only the local-to-ambient occurrence direction is asserted here.  A converse
cover, collision occurrences, event incidence, and a complete associated
reduction certificate are separate obligations; no equation (5.59), equation
(5.60), or Proposition 5.16 is claimed.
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

/-- An overlap of a projected component trajectory maps to the overlap of the
same time and the canonically embedded unordered pair in the ambient
trajectory. -/
theorem definition514ProjectedOverlapAtUnorderedPair_map
    {d : ℕ} {epsilon : ℝ}
    (ambientLabels : NormalizedLineLabeling M.1.data.incidence)
    (part : Option (Definition514SingleRoot M Hprev))
    (componentLabels : NormalizedLineLabeling
      (definition514ComponentPart M Hprev part).data.incidence)
    (trajectory : RawTrajectory d M.1.data.incidence.lineCount)
    (time : ℝ≥0)
    (pair : Sym2 (Fin
      (definition514ComponentPart M Hprev part).data.incidence.lineCount))
    (hoverlap : OverlapAtUnorderedPair epsilon
      (definition514ProjectedComponentTrajectory M Hprev ambientLabels part
        componentLabels trajectory) time pair) :
    OverlapAtUnorderedPair epsilon trajectory time
      (Sym2.map (definition514ComponentIndexEmbedding M Hprev ambientLabels
        part componentLabels) pair) := by
  let embedding := definition514ComponentIndexEmbedding M Hprev ambientLabels
    part componentLabels
  rcases hoverlap with ⟨first, second, omega, hpair, hoverlap⟩
  subst pair
  refine ⟨embedding first, embedding second, omega, ?_, ?_⟩
  · rw [Sym2.map_mk]
  · refine ⟨?_, ?_, ?_⟩
    · exact (definition514ProjectedComponentPrecollisionalAt_iff M Hprev
        ambientLabels part componentLabels trajectory time first second
          omega).mp hoverlap.precollisional
    · change ContinuousAt
        (fun terminal => Boltzmann.velocity
          (trajectory terminal (embedding first))) time
      exact hoverlap.firstContinuous
    · change ContinuousAt
        (fun terminal => Boltzmann.velocity
          (trajectory terminal (embedding second))) time
      exact hoverlap.secondContinuous

/-- Map one projected overlap occurrence to the ambient occurrence with the
same time and canonically embedded unordered particle pair. -/
def definition514MapProjectedOverlapOccurrenceToAmbient
    {d : ℕ} {epsilon : ℝ}
    (ambientLabels : NormalizedLineLabeling M.1.data.incidence)
    (part : Option (Definition514SingleRoot M Hprev))
    (componentLabels : NormalizedLineLabeling
      (definition514ComponentPart M Hprev part).data.incidence)
    (trajectory : RawTrajectory d M.1.data.incidence.lineCount)
    (horizon : ℝ≥0)
    (event : OverlapOccurrenceOn epsilon
      (definition514ProjectedComponentTrajectory M Hprev ambientLabels part
        componentLabels trajectory) horizon) :
    OverlapOccurrenceOn epsilon trajectory horizon :=
  ⟨(event.time,
      Sym2.map (definition514ComponentIndexEmbedding M Hprev ambientLabels
        part componentLabels) event.pair),
    event.time_mem_window,
    definition514ProjectedOverlapAtUnorderedPair_map M Hprev ambientLabels
      part componentLabels trajectory event.time event.pair
        event.overlapAtUnorderedPair⟩

@[simp]
theorem definition514MapProjectedOverlapOccurrenceToAmbient_time
    {d : ℕ} {epsilon : ℝ}
    (ambientLabels : NormalizedLineLabeling M.1.data.incidence)
    (part : Option (Definition514SingleRoot M Hprev))
    (componentLabels : NormalizedLineLabeling
      (definition514ComponentPart M Hprev part).data.incidence)
    (trajectory : RawTrajectory d M.1.data.incidence.lineCount)
    (horizon : ℝ≥0)
    (event : OverlapOccurrenceOn epsilon
      (definition514ProjectedComponentTrajectory M Hprev ambientLabels part
        componentLabels trajectory) horizon) :
    (definition514MapProjectedOverlapOccurrenceToAmbient M Hprev ambientLabels
      part componentLabels trajectory horizon event).time = event.time :=
  rfl

@[simp]
theorem definition514MapProjectedOverlapOccurrenceToAmbient_pair
    {d : ℕ} {epsilon : ℝ}
    (ambientLabels : NormalizedLineLabeling M.1.data.incidence)
    (part : Option (Definition514SingleRoot M Hprev))
    (componentLabels : NormalizedLineLabeling
      (definition514ComponentPart M Hprev part).data.incidence)
    (trajectory : RawTrajectory d M.1.data.incidence.lineCount)
    (horizon : ℝ≥0)
    (event : OverlapOccurrenceOn epsilon
      (definition514ProjectedComponentTrajectory M Hprev ambientLabels part
        componentLabels trajectory) horizon) :
    (definition514MapProjectedOverlapOccurrenceToAmbient M Hprev ambientLabels
      part componentLabels trajectory horizon event).pair =
      Sym2.map (definition514ComponentIndexEmbedding M Hprev ambientLabels
        part componentLabels) event.pair :=
  rfl

/-- The projected-to-ambient overlap-occurrence map for one component is
injective because it preserves time and maps pairs through an injection. -/
def definition514ProjectedOverlapOccurrenceEmbedding
    {d : ℕ} {epsilon : ℝ}
    (ambientLabels : NormalizedLineLabeling M.1.data.incidence)
    (part : Option (Definition514SingleRoot M Hprev))
    (componentLabels : NormalizedLineLabeling
      (definition514ComponentPart M Hprev part).data.incidence)
    (trajectory : RawTrajectory d M.1.data.incidence.lineCount)
    (horizon : ℝ≥0) :
    OverlapOccurrenceOn epsilon
        (definition514ProjectedComponentTrajectory M Hprev ambientLabels part
          componentLabels trajectory) horizon ↪
      OverlapOccurrenceOn epsilon trajectory horizon where
  toFun := definition514MapProjectedOverlapOccurrenceToAmbient M Hprev
    ambientLabels part componentLabels trajectory horizon
  inj' := by
    intro first second heq
    have hvalue := congrArg Subtype.val heq
    change (first.time,
        Sym2.map (definition514ComponentIndexEmbedding M Hprev ambientLabels
          part componentLabels) first.pair) =
      (second.time,
        Sym2.map (definition514ComponentIndexEmbedding M Hprev ambientLabels
          part componentLabels) second.pair) at hvalue
    have htime : first.time = second.time :=
      congrArg (fun value : ℝ≥0 × Sym2
        (Fin M.1.data.incidence.lineCount) => value.1) hvalue
    have hpair : first.pair = second.pair := by
      apply Sym2.map.injective
        (definition514ComponentIndexEmbedding M Hprev ambientLabels part
          componentLabels).injective
      exact congrArg (fun value : ℝ≥0 × Sym2
        (Fin M.1.data.incidence.lineCount) => value.2) hvalue
    apply Subtype.ext
    exact Prod.ext htime hpair

/-- The dependent union of projected component overlap occurrences embeds in
the ambient occurrence carrier.  Cross-component equalities of event images
are impossible because equality of either mapped pair endpoint determines
the exact component slot. -/
def definition514ProjectedOverlapOccurrenceFamilyEmbedding
    {d : ℕ} {epsilon : ℝ}
    (ambientLabels : NormalizedLineLabeling M.1.data.incidence)
    (componentLabels : (part : Option (Definition514SingleRoot M Hprev)) →
      NormalizedLineLabeling
        (definition514ComponentPart M Hprev part).data.incidence)
    (trajectory : RawTrajectory d M.1.data.incidence.lineCount)
    (horizon : ℝ≥0) :
    (Σ part : Option (Definition514SingleRoot M Hprev),
      OverlapOccurrenceOn epsilon
        (definition514ProjectedComponentTrajectory M Hprev ambientLabels part
          (componentLabels part) trajectory) horizon) ↪
      OverlapOccurrenceOn epsilon trajectory horizon where
  toFun entry := definition514MapProjectedOverlapOccurrenceToAmbient M Hprev
    ambientLabels entry.1 (componentLabels entry.1) trajectory horizon entry.2
  inj' := by
    rintro ⟨firstPart, firstEvent⟩ ⟨secondPart, secondEvent⟩ heq
    have hpair := congrArg OverlapOccurrenceOn.pair heq
    change Sym2.map
        (definition514ComponentIndexEmbedding M Hprev ambientLabels firstPart
          (componentLabels firstPart)) firstEvent.pair =
      Sym2.map
        (definition514ComponentIndexEmbedding M Hprev ambientLabels secondPart
          (componentLabels secondPart)) secondEvent.pair at hpair
    rcases firstEvent.overlapAtUnorderedPair with
      ⟨first, firstOther, firstOmega, hfirstPair, _⟩
    rcases secondEvent.overlapAtUnorderedPair with
      ⟨second, secondOther, secondOmega, hsecondPair, _⟩
    rw [hfirstPair, hsecondPair, Sym2.map_mk, Sym2.map_mk] at hpair
    rcases Sym2.eq_iff.mp hpair with hdirect | hreverse
    · have hpart : firstPart = secondPart :=
        definition514ComponentIndexEmbedding_eq_implies_part_eq M Hprev
          ambientLabels (componentLabels firstPart)
            (componentLabels secondPart) first second hdirect.1
      subst secondPart
      have hevent :=
        (definition514ProjectedOverlapOccurrenceEmbedding M Hprev
          ambientLabels firstPart (componentLabels firstPart) trajectory
            horizon).injective heq
      cases hevent
      rfl
    · have hpart : firstPart = secondPart :=
        definition514ComponentIndexEmbedding_eq_implies_part_eq M Hprev
          ambientLabels (componentLabels firstPart)
            (componentLabels secondPart) first secondOther hreverse.1
      subst secondPart
      have hevent :=
        (definition514ProjectedOverlapOccurrenceEmbedding M Hprev
          ambientLabels firstPart (componentLabels firstPart) trajectory
            horizon).injective heq
      cases hevent
      rfl

@[simp]
theorem definition514ProjectedOverlapOccurrenceFamilyEmbedding_time
    {d : ℕ} {epsilon : ℝ}
    (ambientLabels : NormalizedLineLabeling M.1.data.incidence)
    (componentLabels : (part : Option (Definition514SingleRoot M Hprev)) →
      NormalizedLineLabeling
        (definition514ComponentPart M Hprev part).data.incidence)
    (trajectory : RawTrajectory d M.1.data.incidence.lineCount)
    (horizon : ℝ≥0)
    (entry : Σ part : Option (Definition514SingleRoot M Hprev),
      OverlapOccurrenceOn epsilon
        (definition514ProjectedComponentTrajectory M Hprev ambientLabels part
          (componentLabels part) trajectory) horizon) :
    (definition514ProjectedOverlapOccurrenceFamilyEmbedding M Hprev
      ambientLabels componentLabels trajectory horizon entry).time =
        entry.2.time :=
  rfl

@[simp]
theorem definition514ProjectedOverlapOccurrenceFamilyEmbedding_pair
    {d : ℕ} {epsilon : ℝ}
    (ambientLabels : NormalizedLineLabeling M.1.data.incidence)
    (componentLabels : (part : Option (Definition514SingleRoot M Hprev)) →
      NormalizedLineLabeling
        (definition514ComponentPart M Hprev part).data.incidence)
    (trajectory : RawTrajectory d M.1.data.incidence.lineCount)
    (horizon : ℝ≥0)
    (entry : Σ part : Option (Definition514SingleRoot M Hprev),
      OverlapOccurrenceOn epsilon
        (definition514ProjectedComponentTrajectory M Hprev ambientLabels part
          (componentLabels part) trajectory) horizon) :
    (definition514ProjectedOverlapOccurrenceFamilyEmbedding M Hprev
      ambientLabels componentLabels trajectory horizon entry).pair =
      Sym2.map (definition514ComponentIndexEmbedding M Hprev ambientLabels
        entry.1 (componentLabels entry.1)) entry.2.pair :=
  rfl

end

end Boltzmann.HardSphere
