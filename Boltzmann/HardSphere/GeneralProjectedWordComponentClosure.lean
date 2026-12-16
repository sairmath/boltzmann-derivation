module

public import Boltzmann.HardSphere.GeneralProjectedComponentWordEdges
public import Boltzmann.Molecule.PhysicalCollisionWordAtomPresentation

/-!
# Complete ambient collision-word components of a general projection

The selected ambient raw edges are exactly those whose literal physical
particle belongs to the actual component-index embedding range. The PROVED
general-prescription internal-collision law makes this property invariant
under every raw atom adjacency, hence under complete edge connectivity.

The component finset below lives on the AMBIENT COLLISION WORD, not on the
original prescribed molecule. It is the finite image of all selected word
edges under their actual complete-component quotient. Its exact edge, line
and atom readers include untouched particle lines and empty components.
Atom retention is precisely the original component-internal collision-time
fiber used by the actual occurrence correspondence, with the word's strict
query cutoff unchanged.

No containment or component-alignment hypothesis is added. This proves
whole-component carrier closure; it does not supply layer or initial-link
transport, a full ComponentRestriction realization, a port equivalence,
or independently evaluated local-oracle acceptance.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule Classical
open scoped NNReal

noncomputable section

private theorem wordIncident_owner
    {n : ℕ} (word : List {pair : Fin n × Fin n // pair.1 ≠ pair.2})
    (event : Fin word.length)
    (edge : (physicalCollisionWordRawIncidence word).Edge) (side : Side)
    (incident : (physicalCollisionWordRawIncidence word).EdgeAtAtomOnSide
      (physicalCollisionWordAtomEquivIdentity word event) side edge) :
    ∃ slot : Bool,
      (physicalCollisionWordLineEquivIdentity word).symm
          ((physicalCollisionWordRawIncidence word).lineOfEdge edge) =
        physicalCollisionWordParticipant word event slot := by
  obtain ⟨port, atAtom, _atSide, atEdge⟩ :=
    ((physicalCollisionWordRawIncidence word).edgeAtAtomOnSide_iff _ _ _).mp incident
  obtain ⟨⟨portEvent, slot, portSide⟩, rfl⟩ :=
    (physicalCollisionWordPortEquivIdentity word).surjective port
  rw [physicalCollisionWordRawIncidence_portAtom_naming] at atAtom
  have eventEq : portEvent = event :=
    (physicalCollisionWordAtomEquivIdentity word).injective atAtom
  subst portEvent
  refine ⟨slot, ?_⟩
  rw [← atEdge, physicalCollisionWordRawIncidence_port_owner, Equiv.symm_apply_apply]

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

local notation "Embedding" => definition514ComponentIndexEmbedding M Hprev ambientLabels
  part componentLabels

private theorem collisionParticipant_mem_range_iff_time
    (time : ℝ≥0) (first second : Fin M.1.data.incidence.lineCount)
    (normal : Velocity d)
    (collision : CollisionAtPair epsilon certificate.trajectory time first second normal) :
    first ∈ Set.range Embedding ↔
      time ∈ definition514ComponentCollisionTimes M Hprev epsilon ambientLabels
        certificate.trajectory part := by
  constructor
  · rintro ⟨localIndex, indexEq⟩
    obtain ⟨collisionPart, firstLine, secondLine, firstEq, secondEq, _⟩ :=
      definition514GeneralPrescription_internalCollisionLaw M Hprev context ambientLabels
        z0 certificate time first second normal collision
    have partEq : collisionPart = part := by
      change ambientLabels (definition514ComponentLineEmbedding M Hprev part
        (componentLabels.symm localIndex)) = first at indexEq
      exact congrArg Sigma.fst
        ((definition514ComponentLinesEquiv M Hprev).injective
          (ambientLabels.injective (firstEq.trans indexEq.symm)))
    subst collisionPart
    refine ⟨firstLine, secondLine, normal, ?_⟩
    simpa only [firstEq, secondEq] using collision
  · rintro ⟨firstLine, secondLine, otherNormal, otherCollision⟩
    have firstRange : ambientLabels (definition514ComponentLineEmbedding M Hprev part
        firstLine) ∈ Set.range Embedding := by
      refine ⟨componentLabels firstLine, ?_⟩
      change ambientLabels (definition514ComponentLineEmbedding M Hprev part
        (componentLabels.symm (componentLabels firstLine))) = _
      rw [Equiv.symm_apply_apply]
    have secondRange : ambientLabels (definition514ComponentLineEmbedding M Hprev part
        secondLine) ∈ Set.range Embedding := by
      refine ⟨componentLabels secondLine, ?_⟩
      change ambientLabels (definition514ComponentLineEmbedding M Hprev part
        (componentLabels.symm (componentLabels secondLine))) = _
      rw [Equiv.symm_apply_apply]
    rcases collision.eq_or_swap otherCollision with same | swapped
    · rw [same.1]
      exact firstRange
    · rw [swapped.1]
      exact secondRange

/-- The exact selected COMPLETE COMPONENTS of the AMBIENT WORD. They are
constructed from all selected raw edges, not copied from the source molecule. -/
def definition514GeneralProjectedWordComponents
    (part : Option (Definition514SingleRoot M Hprev))
    (componentLabels : NormalizedLineLabeling
      (definition514ComponentPart M Hprev part).data.incidence)
    (regular : RegularTrajectoryOn epsilon certificate.trajectory query) :
    Finset (physicalCollisionWordRawIncidence
      regular.strictPastCollisionOrderedPairs).MoleculeComponent := by
  let word := regular.strictPastCollisionOrderedPairs
  let incidence := physicalCollisionWordRawIncidence word
  exact (incidence.edgeFinset.filter (fun edge =>
    (physicalCollisionWordLineEquivIdentity word).symm (incidence.lineOfEdge edge) ∈
      Set.range (definition514ComponentIndexEmbedding M Hprev ambientLabels
        part componentLabels))).image incidence.moleculeComponentOfEdge

variable (regular : RegularTrajectoryOn epsilon certificate.trajectory query)

local notation "Word" => regular.strictPastCollisionOrderedPairs
local notation "Incidence" => physicalCollisionWordRawIncidence Word
local notation "Owner" => fun edge : RawIncidence.Edge Incidence =>
  Equiv.symm (physicalCollisionWordLineEquivIdentity Word)
    (RawIncidence.lineOfEdge Incidence edge)
local notation "Components" => definition514GeneralProjectedWordComponents M Hprev context
  ambientLabels z0 certificate part componentLabels regular

private theorem wordParticipant_mem_range_iff_time
    (event : Fin (Word).length) (slot : Bool) :
    physicalCollisionWordParticipant Word event slot ∈ Set.range Embedding ↔
      regular.strictPastCollisionWordAtomTime
        (physicalCollisionWordAtomEquivIdentity Word event) ∈
          definition514ComponentCollisionTimes M Hprev epsilon ambientLabels
            certificate.trajectory part := by
  let index := Fin.cast regular.strictPastCollisionOrderedPairs_length event
  obtain ⟨normal, collision⟩ := regular.strictPastCollisionOrderedPair_collision index
  cases slot with
  | false =>
    simpa only [physicalCollisionWordParticipant,
      RegularTrajectoryOn.strictPastCollisionOrderedPairs_get,
      RegularTrajectoryOn.strictPastCollisionWordAtomTime, Equiv.symm_apply_apply] using
      collisionParticipant_mem_range_iff_time M Hprev context ambientLabels z0 certificate
        part componentLabels (regular.strictPastCollisionTime index)
        (regular.strictPastCollisionOrderedPair index).1.1
        (regular.strictPastCollisionOrderedPair index).1.2 normal collision
  | true =>
    simpa only [physicalCollisionWordParticipant,
      RegularTrajectoryOn.strictPastCollisionOrderedPairs_get,
      RegularTrajectoryOn.strictPastCollisionWordAtomTime, Equiv.symm_apply_apply] using
      collisionParticipant_mem_range_iff_time M Hprev context ambientLabels z0 certificate
        part componentLabels (regular.strictPastCollisionTime index)
        (regular.strictPastCollisionOrderedPair index).1.2
        (regular.strictPastCollisionOrderedPair index).1.1 (-normal) collision.swap

/-- An actual word atom cannot join a selected physical line to an
unselected one. The fixed particle-range test is invariant under adjacency. -/
theorem definition514GeneralProjectedWord_mem_range_iff_of_adjacent
    {first second : (Incidence).Edge}
    (adjacent : (Incidence).MoleculeEdgeAdjacent first second) :
    (Owner) first ∈ Set.range Embedding ↔ (Owner) second ∈ Set.range Embedding := by
  obtain ⟨atom, firstSide, secondSide, firstAt, secondAt⟩ := adjacent
  obtain ⟨event, rfl⟩ := (physicalCollisionWordAtomEquivIdentity Word).surjective atom
  obtain ⟨firstSlot, firstOwner⟩ := wordIncident_owner Word event first firstSide firstAt
  obtain ⟨secondSlot, secondOwner⟩ := wordIncident_owner Word event second secondSide secondAt
  change (physicalCollisionWordLineEquivIdentity Word).symm
      ((Incidence).lineOfEdge first) ∈ Set.range Embedding ↔
    (physicalCollisionWordLineEquivIdentity Word).symm
      ((Incidence).lineOfEdge second) ∈ Set.range Embedding
  rw [firstOwner, secondOwner]
  exact (wordParticipant_mem_range_iff_time M Hprev context ambientLabels z0 certificate
    part componentLabels regular event firstSlot).trans
      (wordParticipant_mem_range_iff_time M Hprev context ambientLabels z0 certificate
        part componentLabels regular event secondSlot).symm

/-- Particle support is invariant on EVERY complete word edge component,
including the reflexive component of an isolated empty edge. -/
theorem definition514GeneralProjectedWord_mem_range_iff_of_sameComponent
    {first second : (Incidence).Edge}
    (connected : (Incidence).SameMoleculeComponent first second) :
    (Owner) first ∈ Set.range Embedding ↔ (Owner) second ∈ Set.range Embedding := by
  induction connected with
  | rel _ _ adjacent =>
    exact definition514GeneralProjectedWord_mem_range_iff_of_adjacent M Hprev context
      ambientLabels z0 certificate part componentLabels regular adjacent
  | refl _ => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ihFirst ihSecond => exact ihFirst.trans ihSecond

/-- The selected component finset retains EXACTLY the ambient raw-edge
fiber used by the independently constructed projected word edge equivalence. -/
theorem definition514GeneralProjectedWord_componentOfEdge_mem_iff
    (edge : (Incidence).Edge) :
    (Incidence).moleculeComponentOfEdge edge ∈ Components ↔
      (Owner) edge ∈ Set.range Embedding := by
  change (Incidence).moleculeComponentOfEdge edge ∈
    ((Incidence).edgeFinset.filter (fun other => (Owner) other ∈ Set.range Embedding)).image
      (Incidence).moleculeComponentOfEdge ↔ _
  constructor
  · intro member
    obtain ⟨other, selected, componentEq⟩ := Finset.mem_image.mp member
    exact (definition514GeneralProjectedWord_mem_range_iff_of_sameComponent M Hprev context
      ambientLabels z0 certificate part componentLabels regular
      (((Incidence).moleculeComponentOfEdge_eq_iff other edge).mp componentEq)).mp
        (Finset.mem_filter.mp selected).2
  · intro selected
    exact Finset.mem_image.mpr ⟨edge, Finset.mem_filter.mpr
      ⟨(Incidence).mem_edgeFinset edge, selected⟩, rfl⟩

/-- The exact complete-component line carrier is the SAME physical
particle range, including lines with no collision atoms at all. -/
theorem definition514GeneralProjectedWord_componentOfLine_mem_iff
    (line : (Incidence).Line) :
    (Incidence).moleculeComponentOfLine
        (physicalCollisionWordRawIncidence_linePathWellFormed Word).lineEnds line ∈
      Components ↔ (physicalCollisionWordLineEquivIdentity Word).symm line ∈
        Set.range Embedding := by
  rw [RawIncidence.moleculeComponentOfLine,
    definition514GeneralProjectedWord_componentOfEdge_mem_iff]
  change (physicalCollisionWordLineEquivIdentity Word).symm
      ((Incidence).lineOfEdge
        ((physicalCollisionWordRawIncidence_linePathWellFormed Word).lineEnds.bottomEndOf line).1) ∈
      Set.range Embedding ↔ _
  rw [(physicalCollisionWordRawIncidence_linePathWellFormed Word).lineEnds.lineOfEdge_bottomEndOf]

/-- The exact atom-retention predicate of complete-component restriction
is the actual internal-collision-time fiber, not an assumed atom alignment. -/
theorem definition514GeneralProjectedWord_atom_retained_iff
    (atom : (Incidence).Atom) :
    (∃ (edge : (Incidence).Edge) (side : Side),
      (Incidence).moleculeComponentOfEdge edge ∈ Components ∧
        (Incidence).EdgeAtAtomOnSide atom side edge) ↔
      regular.strictPastCollisionWordAtomTime atom ∈
        definition514ComponentCollisionTimes M Hprev epsilon ambientLabels
          certificate.trajectory part := by
  obtain ⟨event, rfl⟩ := (physicalCollisionWordAtomEquivIdentity Word).surjective atom
  constructor
  · rintro ⟨edge, side, selected, incident⟩
    have inRange := (definition514GeneralProjectedWord_componentOfEdge_mem_iff M Hprev
      context ambientLabels z0 certificate part componentLabels regular edge).mp selected
    obtain ⟨slot, owner⟩ := wordIncident_owner Word event edge side incident
    change (physicalCollisionWordLineEquivIdentity Word).symm
      ((Incidence).lineOfEdge edge) ∈ Set.range Embedding at inRange
    rw [owner] at inRange
    exact (wordParticipant_mem_range_iff_time M Hprev context ambientLabels z0 certificate
      part componentLabels regular event slot).mp inRange
  · intro internal
    let port := physicalCollisionWordPortEquivIdentity Word (event, false, .bottom)
    refine ⟨(Incidence).portEdge port, .bottom, ?_, ?_⟩
    · apply (definition514GeneralProjectedWord_componentOfEdge_mem_iff M Hprev context
        ambientLabels z0 certificate part componentLabels regular _).mpr
      change (physicalCollisionWordLineEquivIdentity Word).symm
        ((Incidence).lineOfEdge ((Incidence).portEdge port)) ∈ Set.range Embedding
      dsimp only [port]
      rw [physicalCollisionWordRawIncidence_port_owner, Equiv.symm_apply_apply]
      exact (wordParticipant_mem_range_iff_time M Hprev context ambientLabels z0 certificate
        part componentLabels regular event false).mpr internal
    · apply ((Incidence).edgeAtAtomOnSide_iff _ _ _).mpr
      exact ⟨port, physicalCollisionWordRawIncidence_portAtom_naming Word
        (event, false, .bottom), physicalCollisionWordRawIncidence_portSide_naming Word
        (event, false, .bottom), rfl⟩

end

end Boltzmann.HardSphere
