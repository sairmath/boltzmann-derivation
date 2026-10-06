module

public import Boltzmann.HardSphere.GeneralProjectedStrictTimedWord
public import Boltzmann.HardSphere.CanonicalCollisionWordParticleEvents
public import Boltzmann.Molecule.PhysicalCollisionWordLinePath
public import Boltzmann.Molecule.EdgeOrder

/-!
# General-prescription component collision-word events and ordered segment edges

Locked source: arXiv:2408.07818v3, Definitions 3.1--3.8 and
3.15--3.17, including Footnote 6 and the final all-O-deletion paragraph
of Definition 3.17, and Definition 5.14.

Both words below are independently constructed from their actual finite
regular physical histories. The source may contain O-atoms: its prescription
is the existing GENERAL prescription through an actual all-O deletion.
Component regularity is DERIVED from that ambient certificate, and the
internal-collision law used below is already PROVED for that general rule.
For each literal embedded particle, exact physical
collision locality identifies its touch events by their unchanged actual
times, as an order isomorphism. In particular repeated pairs remain distinct
events. This proves the equality needed to transport ALL segment gaps,
including the single empty edge of an untouched particle.

The resulting equivalence is between the actual named raw edges of the two
canonical word incidences, restricting the ambient side by literal particle
ownership. Its readers preserve the physical owner, exact gap rank, edge
form, and the full bottom-to-top EdgePrecedes relation. No terminal
noncollision premise, independently assumed word/count alignment, or
local regularity, source C-molecule, or collision-containment premise is added.
The projected trajectory is actual; its certificate uses the GLOBAL-history
pullback rule, not an independently evaluated local prescription oracle.

This is NOT yet an atom/port incidence isomorphism, a ComponentRestriction
realization, a layer/initial-link isomorphism, or Definition-3.17 semantic
restriction closure. The ordered pair witnesses used to construct the two
words may choose different orientations. The present particle/time and gap
readers do not identify those arbitrary orientations.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule Classical
open scoped NNReal

noncomputable section

private def strictWordTouchTimeOrderIso
    {d N : ℕ} {epsilon : ℝ} {trajectory : RawTrajectory d N}
    {query : ℝ≥0} (regular : RegularTrajectoryOn epsilon trajectory query)
    (particle : Fin N) :
    {event : Fin regular.strictPastCollisionOrderedPairs.length //
      event ∈ physicalCollisionWordTouches regular.strictPastCollisionOrderedPairs particle} ≃o
    {time : ℝ≥0 // ParticleCollisionAt epsilon trajectory particle time ∧ time < query} := by
  let forward := fun event :
      {event : Fin regular.strictPastCollisionOrderedPairs.length //
        event ∈ physicalCollisionWordTouches regular.strictPastCollisionOrderedPairs particle} =>
    (⟨regular.strictPastCollisionTime
        (Fin.cast regular.strictPastCollisionOrderedPairs_length event.1),
      (regular.mem_strictPastCollisionWordTouches_iff event.1 particle).mp event.2,
      (regular.strictPastCollisionTime_spec
        (Fin.cast regular.strictPastCollisionOrderedPairs_length event.1)).2⟩ :
      {time : ℝ≥0 // ParticleCollisionAt epsilon trajectory particle time ∧ time < query})
  refine { toEquiv := Equiv.ofBijective forward ⟨?_, ?_⟩, map_rel_iff' := ?_ }
  · intro first second equal
    apply Subtype.ext
    apply Fin.ext
    have clocks := congrArg
      (fun event : {time : ℝ≥0 //
        ParticleCollisionAt epsilon trajectory particle time ∧ time < query} => event.1) equal
    change regular.strictPastCollisionTime
        (Fin.cast regular.strictPastCollisionOrderedPairs_length first.1) =
      regular.strictPastCollisionTime
        (Fin.cast regular.strictPastCollisionOrderedPairs_length second.1) at clocks
    exact congrArg (fun index : Fin regular.strictPastCollisionCount => index.val)
      (regular.strictPastCollisionTime.injective clocks)
  · rintro ⟨time, collision, before⟩
    obtain ⟨partner, normal, actual⟩ := collision
    obtain ⟨index, timeEq⟩ := regular.exists_strictPastCollisionTime_iff.mpr
      ⟨⟨particle, partner, normal, actual⟩, before⟩
    let event : Fin regular.strictPastCollisionOrderedPairs.length :=
      Fin.cast regular.strictPastCollisionOrderedPairs_length.symm index
    have member : event ∈ physicalCollisionWordTouches
        regular.strictPastCollisionOrderedPairs particle := by
      apply (regular.mem_strictPastCollisionWordTouches_iff event particle).mpr
      change ParticleCollisionAt epsilon trajectory particle
        (regular.strictPastCollisionTime index)
      rw [timeEq]
      exact ⟨partner, normal, actual⟩
    refine ⟨⟨event, member⟩, ?_⟩
    exact Subtype.ext timeEq
  · intro first second
    change regular.strictPastCollisionTime
        (Fin.cast regular.strictPastCollisionOrderedPairs_length first.1) ≤
      regular.strictPastCollisionTime
        (Fin.cast regular.strictPastCollisionOrderedPairs_length second.1) ↔ first.1 ≤ second.1
    exact regular.strictPastCollisionTime.map_rel_iff

private theorem wordGapPrecedes_iff
    {N : ℕ} (word : List {pair : Fin N × Fin N // pair.1 ≠ pair.2})
    (particle : Fin N)
    (lower upper : Fin (physicalCollisionWordTouchCount word particle + 1)) :
    (physicalCollisionWordRawIncidence word).EdgePrecedes
      (physicalCollisionWordGapEdge word particle lower)
      (physicalCollisionWordGapEdge word particle upper) ↔ lower < upper := by
  have forward : ∀ (first second : Fin (physicalCollisionWordTouchCount word particle + 1)),
      first < second → (physicalCollisionWordRawIncidence word).EdgePrecedes
        (physicalCollisionWordGapEdge word particle first)
        (physicalCollisionWordGapEdge word particle second) := by
    intro first second ordered
    have positive : 0 < physicalCollisionWordTouchCount word particle := by
      have bound := second.isLt
      change first.val < second.val at ordered
      omega
    obtain ⟨walk, edgeList, _atomList, _edgeNodup, _atomNodup, _coverage⟩ :=
      physicalCollisionWordRawIncidence_exists_lineTraversal word particle positive
    have orderedList := walk.edges_pairwise_edgePrecedes
    rw [edgeList] at orderedList
    exact List.pairwise_ofFn.mp orderedList ordered
  refine ⟨?_, forward lower upper⟩
  intro precedes
  by_contra notOrdered
  rcases lt_or_eq_of_le (le_of_not_gt notOrdered) with reversed | equal
  · exact (physicalCollisionWordRawIncidence_linePathWellFormed word).edgePrecedes_asymm
      precedes (forward upper lower reversed)
  · subst upper
    exact (physicalCollisionWordRawIncidence_linePathWellFormed word).edgePrecedes_irrefl
      _ precedes

private theorem wordEdgesPrecedes_iff
    {N : ℕ} (word : List {pair : Fin N × Fin N // pair.1 ≠ pair.2})
    (first second : PhysicalCollisionWordEdge word) :
    (physicalCollisionWordRawIncidence word).EdgePrecedes
      (physicalCollisionWordEdgeEquivIdentity word first)
      (physicalCollisionWordEdgeEquivIdentity word second) ↔
      first.1 = second.1 ∧ first.2.val < second.2.val := by
  rcases first with ⟨first, lower⟩
  rcases second with ⟨second, upper⟩
  constructor
  · intro precedes
    have ownerEq := (physicalCollisionWordRawIncidence word).lineOfEdge_eq_of_edgePrecedes
      precedes
    simp only [physicalCollisionWordRawIncidence_lineOfEdge_naming] at ownerEq
    have equal := (physicalCollisionWordLineEquivIdentity word).injective ownerEq
    subst second
    exact ⟨rfl, (wordGapPrecedes_iff word first lower upper).mp precedes⟩
  · rintro ⟨equal, ordered⟩
    change first = second at equal
    subst second
    exact (wordGapPrecedes_iff word first lower upper).mpr ordered

private def wordGapEquiv
    {N K : ℕ}
    (source : List {pair : Fin N × Fin N // pair.1 ≠ pair.2})
    (target : List {pair : Fin K × Fin K // pair.1 ≠ pair.2})
    (embedding : Fin N ↪ Fin K)
    (counts : ∀ particle, physicalCollisionWordTouchCount source particle =
      physicalCollisionWordTouchCount target (embedding particle)) :
    PhysicalCollisionWordEdge source ≃
      {edge : PhysicalCollisionWordEdge target // edge.1 ∈ Set.range embedding} := by
  let forward := fun edge : PhysicalCollisionWordEdge source =>
    (⟨⟨embedding edge.1, Fin.cast (congrArg (fun count => count + 1) (counts edge.1))
      edge.2⟩, ⟨edge.1, rfl⟩⟩ :
      {edge : PhysicalCollisionWordEdge target // edge.1 ∈ Set.range embedding})
  apply Equiv.ofBijective forward
  constructor
  · rintro ⟨first, lower⟩ ⟨second, upper⟩ equal
    have owners : embedding first = embedding second :=
      congrArg (fun edge => edge.1.1) equal
    have same := embedding.injective owners
    subst second
    have gaps : lower = upper := Fin.ext (congrArg (fun edge => edge.1.2.val) equal)
    subst upper
    rfl
  · rintro ⟨⟨owner, gap⟩, particle, equal⟩
    change embedding particle = owner at equal
    subst owner
    refine ⟨⟨particle, Fin.cast (congrArg (fun count => count + 1) (counts particle).symm)
      gap⟩, ?_⟩
    apply Subtype.ext
    rfl

private def wordEdgeEquiv
    {N K : ℕ}
    (source : List {pair : Fin N × Fin N // pair.1 ≠ pair.2})
    (target : List {pair : Fin K × Fin K // pair.1 ≠ pair.2})
    (embedding : Fin N ↪ Fin K)
    (counts : ∀ particle, physicalCollisionWordTouchCount source particle =
      physicalCollisionWordTouchCount target (embedding particle)) :
    (physicalCollisionWordRawIncidence source).Edge ≃
      {edge : (physicalCollisionWordRawIncidence target).Edge //
        (physicalCollisionWordLineEquivIdentity target).symm
          ((physicalCollisionWordRawIncidence target).lineOfEdge edge) ∈ Set.range embedding} :=
  ((physicalCollisionWordEdgeEquivIdentity source).symm.trans
    (wordGapEquiv source target embedding counts)).trans
      ((physicalCollisionWordEdgeEquivIdentity target).subtypeEquiv (by
        intro edge
        simp only [physicalCollisionWordRawIncidence_lineOfEdge_naming,
          Equiv.symm_apply_apply]))

private theorem wordEdgeEquiv_gap
    {N K : ℕ}
    (source : List {pair : Fin N × Fin N // pair.1 ≠ pair.2})
    (target : List {pair : Fin K × Fin K // pair.1 ≠ pair.2})
    (embedding : Fin N ↪ Fin K)
    (counts : ∀ particle, physicalCollisionWordTouchCount source particle =
      physicalCollisionWordTouchCount target (embedding particle))
    (particle : Fin N) (gap : Fin (physicalCollisionWordTouchCount source particle + 1)) :
    (wordEdgeEquiv source target embedding counts
      (physicalCollisionWordGapEdge source particle gap)).1 =
      physicalCollisionWordGapEdge target (embedding particle)
        (Fin.cast (congrArg (fun count => count + 1) (counts particle)) gap) := by
  change physicalCollisionWordEdgeEquivIdentity target
    ((wordGapEquiv source target embedding counts)
      ((physicalCollisionWordEdgeEquivIdentity source).symm
        (physicalCollisionWordEdgeEquivIdentity source ⟨particle, gap⟩))).1 = _
  rw [Equiv.symm_apply_apply]
  rfl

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

private def projectedParticleTimeOrderIso
    (particle : Fin (definition514ComponentPart M Hprev part).data.incidence.lineCount) :
    {time : ℝ≥0 // ParticleCollisionAt epsilon
      (definition514ProjectedComponentTrajectory M Hprev ambientLabels part componentLabels
        certificate.trajectory) particle time ∧ time < query} ≃o
    {time : ℝ≥0 // ParticleCollisionAt epsilon certificate.trajectory
      ((Embedding) particle) time ∧ time < query} where
  toFun time := ⟨time.1,
    (definition514GenericProjectedComponentParticleCollisionAt_iff M Hprev ambientLabels
      certificate (definition514GeneralPrescription_internalCollisionLaw M Hprev context
        ambientLabels z0 certificate) part componentLabels particle time.1).mp time.2.1, time.2.2⟩
  invFun time := ⟨time.1,
    (definition514GenericProjectedComponentParticleCollisionAt_iff M Hprev ambientLabels
      certificate (definition514GeneralPrescription_internalCollisionLaw M Hprev context
        ambientLabels z0 certificate) part componentLabels particle time.1).mpr time.2.1, time.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

/-- The actual per-particle collision events correspond in their original
chronological order, without choosing an orientation for the physical pair. -/
def definition514GeneralProjectedComponentWordTouchOrderIso
    (particle : Fin (definition514ComponentPart M Hprev part).data.incidence.lineCount) :
    {event : Fin (LocalWord).length // event ∈ physicalCollisionWordTouches LocalWord particle} ≃o
    {event : Fin (AmbientWord).length //
      event ∈ physicalCollisionWordTouches AmbientWord ((Embedding) particle)} :=
  ((strictWordTouchTimeOrderIso Projected particle).trans
    (projectedParticleTimeOrderIso M Hprev context ambientLabels z0 certificate part
      componentLabels particle)).trans
    (strictWordTouchTimeOrderIso regular ((Embedding) particle)).symm

/-- Each mapped touch retains its actual event time, not just its ordinal rank. -/
theorem definition514GeneralProjectedComponentWordTouchOrderIso_time
    (particle : Fin (definition514ComponentPart M Hprev part).data.incidence.lineCount)
    (event : {event : Fin (LocalWord).length //
      event ∈ physicalCollisionWordTouches LocalWord particle}) :
    regular.strictPastCollisionTime (Fin.cast regular.strictPastCollisionOrderedPairs_length
      (definition514GeneralProjectedComponentWordTouchOrderIso M Hprev context ambientLabels z0
        certificate part componentLabels regular particle event).1) =
      (Projected).strictPastCollisionTime
        (Fin.cast (Projected).strictPastCollisionOrderedPairs_length event.1) := by
  exact congrArg Subtype.val
    ((strictWordTouchTimeOrderIso regular ((Embedding) particle)).apply_symm_apply
      (projectedParticleTimeOrderIso M Hprev context ambientLabels z0 certificate part
        componentLabels particle ((strictWordTouchTimeOrderIso Projected particle) event)))

/-- Counts agree as a CONSEQUENCE of the exact actual-time event equivalence. -/
theorem definition514GeneralProjectedComponentWord_touchCount
    (particle : Fin (definition514ComponentPart M Hprev part).data.incidence.lineCount) :
    physicalCollisionWordTouchCount LocalWord particle =
      physicalCollisionWordTouchCount AmbientWord ((Embedding) particle) := by
  simpa only [physicalCollisionWordTouchCount, Fintype.card_coe] using Fintype.card_congr
    (definition514GeneralProjectedComponentWordTouchOrderIso M Hprev context ambientLabels z0
      certificate part componentLabels regular particle).toEquiv

local notation "Counts" => definition514GeneralProjectedComponentWord_touchCount M Hprev context
  ambientLabels z0 certificate part componentLabels regular

/-- ALL actual named segment edges, including untouched lines, correspond
to exactly the ambient named edges owned by the literal component particles. -/
def definition514GeneralProjectedComponentWordEdgeEquiv :
    (physicalCollisionWordRawIncidence LocalWord).Edge ≃
      {edge : (physicalCollisionWordRawIncidence AmbientWord).Edge //
        (physicalCollisionWordLineEquivIdentity AmbientWord).symm
          ((physicalCollisionWordRawIncidence AmbientWord).lineOfEdge edge) ∈
            Set.range Embedding} :=
  wordEdgeEquiv LocalWord AmbientWord Embedding Counts

local notation "EdgeEquiv" => definition514GeneralProjectedComponentWordEdgeEquiv M Hprev context
  ambientLabels z0 certificate part componentLabels regular

/-- Complete named gap reader: the physical particle is embedded literally
and the gap's natural-number rank is unchanged. -/
theorem definition514GeneralProjectedComponentWordEdgeEquiv_gap
    (particle : Fin (definition514ComponentPart M Hprev part).data.incidence.lineCount)
    (gap : Fin (physicalCollisionWordTouchCount LocalWord particle + 1)) :
    ((EdgeEquiv) (physicalCollisionWordGapEdge LocalWord particle gap)).1 =
      physicalCollisionWordGapEdge AmbientWord ((Embedding) particle)
        (Fin.cast (congrArg (fun count => count + 1) ((Counts) particle)) gap) :=
  wordEdgeEquiv_gap LocalWord AmbientWord Embedding Counts particle gap

/-- Full original gap decoder, for an arbitrary actual raw edge. -/
theorem definition514GeneralProjectedComponentWordEdgeEquiv_decode
    (edge : (physicalCollisionWordRawIncidence LocalWord).Edge) :
    (physicalCollisionWordEdgeEquivIdentity AmbientWord).symm ((EdgeEquiv) edge).1 =
      ⟨(Embedding) ((physicalCollisionWordEdgeEquivIdentity LocalWord).symm edge).1,
        Fin.cast (congrArg (fun count => count + 1)
          ((Counts) ((physicalCollisionWordEdgeEquivIdentity LocalWord).symm edge).1))
          ((physicalCollisionWordEdgeEquivIdentity LocalWord).symm edge).2⟩ := by
  obtain ⟨⟨particle, gap⟩, rfl⟩ := (physicalCollisionWordEdgeEquivIdentity LocalWord).surjective edge
  rw [Equiv.symm_apply_apply]
  change (physicalCollisionWordEdgeEquivIdentity AmbientWord).symm
    ((EdgeEquiv) (physicalCollisionWordGapEdge LocalWord particle gap)).1 = _
  rw [definition514GeneralProjectedComponentWordEdgeEquiv_gap]
  exact (physicalCollisionWordEdgeEquivIdentity AmbientWord).symm_apply_apply _

/-- The line square retains the original physical particle embedding. -/
theorem definition514GeneralProjectedComponentWordEdgeEquiv_line
    (edge : (physicalCollisionWordRawIncidence LocalWord).Edge) :
    (physicalCollisionWordLineEquivIdentity AmbientWord).symm
      ((physicalCollisionWordRawIncidence AmbientWord).lineOfEdge ((EdgeEquiv) edge).1) =
      (Embedding) ((physicalCollisionWordLineEquivIdentity LocalWord).symm
        ((physicalCollisionWordRawIncidence LocalWord).lineOfEdge edge)) := by
  obtain ⟨⟨particle, gap⟩, rfl⟩ := (physicalCollisionWordEdgeEquivIdentity LocalWord).surjective edge
  change (physicalCollisionWordLineEquivIdentity AmbientWord).symm
    ((physicalCollisionWordRawIncidence AmbientWord).lineOfEdge
      ((EdgeEquiv) (physicalCollisionWordGapEdge LocalWord particle gap)).1) = _
  rw [definition514GeneralProjectedComponentWordEdgeEquiv_gap]
  simp only [physicalCollisionWordGapEdge, physicalCollisionWordRawIncidence_lineOfEdge_naming,
    Equiv.symm_apply_apply]

/-- The actual segment position, including both boundary positions, is
unchanged as a natural number. -/
theorem definition514GeneralProjectedComponentWordEdgeEquiv_rank
    (edge : (physicalCollisionWordRawIncidence LocalWord).Edge) :
    ((physicalCollisionWordEdgeEquivIdentity AmbientWord).symm ((EdgeEquiv) edge).1).2.val =
      ((physicalCollisionWordEdgeEquivIdentity LocalWord).symm edge).2.val := by
  rw [definition514GeneralProjectedComponentWordEdgeEquiv_decode]
  rfl

/-- Empty-end, free-end, and interior-bond forms are preserved exactly. -/
theorem definition514GeneralProjectedComponentWordEdgeEquiv_form
    (edge : (physicalCollisionWordRawIncidence LocalWord).Edge) :
    (physicalCollisionWordRawIncidence AmbientWord).edgeForm ((EdgeEquiv) edge).1 =
      (physicalCollisionWordRawIncidence LocalWord).edgeForm edge := by
  obtain ⟨⟨particle, gap⟩, rfl⟩ := (physicalCollisionWordEdgeEquivIdentity LocalWord).surjective edge
  change (physicalCollisionWordRawIncidence AmbientWord).edgeForm
    ((EdgeEquiv) (physicalCollisionWordGapEdge LocalWord particle gap)).1 = _
  rw [definition514GeneralProjectedComponentWordEdgeEquiv_gap]
  simp only [physicalCollisionWordGapEdge, physicalCollisionWordRawIncidence_edgeForm_naming,
    physicalCollisionWordEdgeForm, Fin.val_cast, (Counts) particle]
  rfl

/-- Exact bottom-to-top serial order on the independently constructed raw
edges. This includes the negative case of distinct physical particle lines. -/
theorem definition514GeneralProjectedComponentWordEdgeEquiv_precedes_iff
    (lower upper : (physicalCollisionWordRawIncidence LocalWord).Edge) :
    (physicalCollisionWordRawIncidence AmbientWord).EdgePrecedes
      ((EdgeEquiv) lower).1 ((EdgeEquiv) upper).1 ↔
      (physicalCollisionWordRawIncidence LocalWord).EdgePrecedes lower upper := by
  obtain ⟨⟨first, lower⟩, rfl⟩ := (physicalCollisionWordEdgeEquivIdentity LocalWord).surjective lower
  obtain ⟨⟨second, upper⟩, rfl⟩ := (physicalCollisionWordEdgeEquivIdentity LocalWord).surjective upper
  change (physicalCollisionWordRawIncidence AmbientWord).EdgePrecedes
    ((EdgeEquiv) (physicalCollisionWordGapEdge LocalWord first lower)).1
    ((EdgeEquiv) (physicalCollisionWordGapEdge LocalWord second upper)).1 ↔ _
  rw [definition514GeneralProjectedComponentWordEdgeEquiv_gap,
    definition514GeneralProjectedComponentWordEdgeEquiv_gap]
  simp only [physicalCollisionWordGapEdge, wordEdgesPrecedes_iff, Fin.val_cast,
    (Embedding).injective.eq_iff]

end

end Boltzmann.HardSphere
