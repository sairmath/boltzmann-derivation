module

public import Boltzmann.HardSphere.ExactPenrosePhysicalEquation525ExtensionalSource
public import Boltzmann.HardSphere.ExactPenrosePhysicalEquation525Reconstruction
public import Boltzmann.HardSphere.ExactPenrosePhysicalIsoTransport

/-!
# Source coherence for physical equation (5.25)

A physical isomorphism of two reconstructed C-molecule bases already fixes
the renaming of every possible overlap: both ordered source-edge slots are
mapped by the base incidence isomorphism.  This file proves that this
canonical renaming also preserves the four-coordinate physical order from
Proposition 5.10.

A physical isomorphism of the two created targets, together with chosen
certified creation traces, independently reconstructs an equivalence of the
selected-overlap subtypes through the final O-atoms.  These two equivalences
need not agree merely because their finite carriers have the same cardinality.
Their agreement is isolated below as the remaining trace-relative source
coherence law.  No creation-witness transport is assumed.
-/

@[expose] public section

namespace Boltzmann.Molecule

noncomputable section

namespace RawIncidenceIso

/-! ## Transport of the physical edge order -/

/-- Exact incidence renaming preserves one serial step along a particle
line. -/
theorem serialNext_iff
    {source target : RawIncidence} (iso : RawIncidenceIso source target)
    (lower upper : source.Edge) :
    target.SerialNext (iso.edgeEquiv lower) (iso.edgeEquiv upper) ↔
      source.SerialNext lower upper := by
  constructor
  · rintro ⟨atom, hserial⟩
    refine ⟨iso.atomEquiv.symm atom, ?_⟩
    simpa [RawIncidenceIso.symm] using iso.symm.serialAt hserial
  · rintro ⟨atom, hserial⟩
    exact ⟨iso.atomEquiv atom, iso.serialAt hserial⟩

/-- Exact incidence renaming preserves and reflects the strict
bottom-to-top order of edge identities. -/
theorem edgePrecedes_iff
    {source target : RawIncidence} (iso : RawIncidenceIso source target)
    (lower upper : source.Edge) :
    target.EdgePrecedes (iso.edgeEquiv lower) (iso.edgeEquiv upper) ↔
      source.EdgePrecedes lower upper := by
  constructor
  · intro h
    have hsource : source.EdgePrecedes
        (iso.edgeEquiv.symm (iso.edgeEquiv lower))
        (iso.edgeEquiv.symm (iso.edgeEquiv upper)) :=
      h.lift iso.edgeEquiv.symm fun first second hnext =>
        (iso.symm.serialNext_iff first second).mpr hnext
    simpa using hsource
  · intro h
    exact h.lift iso.edgeEquiv fun first second hnext =>
      (iso.serialNext_iff first second).mpr hnext

/-- Edge position, hence the two positional coordinates of the physical
possible-overlap order, is invariant under exact incidence renaming. -/
theorem edgePosition_map
    {source target : RawIncidence} (iso : RawIncidenceIso source target)
    (hsource : source.LinePathWellFormed)
    (htarget : target.LinePathWellFormed)
    (edge : source.Edge) :
    htarget.edgePosition (iso.edgeEquiv edge) =
      hsource.edgePosition edge := by
  classical
  unfold RawIncidence.LinePathWellFormed.edgePosition
  let mapped := Finset.map iso.edgeEquiv.toEmbedding
    (hsource.edgePredecessors edge)
  have hset : htarget.edgePredecessors (iso.edgeEquiv edge) = mapped := by
    ext targetEdge
    constructor
    · intro hmem
      have hprecedes :=
        (htarget.mem_edgePredecessors
          (iso.edgeEquiv edge) targetEdge).mp hmem
      let sourceEdge := iso.edgeEquiv.symm targetEdge
      have hsourcePrecedes : source.EdgePrecedes sourceEdge edge := by
        apply (iso.edgePrecedes_iff sourceEdge edge).mp
        simpa [sourceEdge] using hprecedes
      apply Finset.mem_map.mpr
      exact ⟨sourceEdge,
        (hsource.mem_edgePredecessors edge sourceEdge).mpr hsourcePrecedes,
        iso.edgeEquiv.apply_symm_apply targetEdge⟩
    · intro hmem
      rcases Finset.mem_map.mp hmem with ⟨sourceEdge, hsourceMem, rfl⟩
      apply (htarget.mem_edgePredecessors
        (iso.edgeEquiv edge) (iso.edgeEquiv sourceEdge)).mpr
      exact (iso.edgePrecedes_iff sourceEdge edge).mpr
        ((hsource.mem_edgePredecessors edge sourceEdge).mp hsourceMem)
  rw [hset]
  exact Finset.card_map _

end RawIncidenceIso

end

end Boltzmann.Molecule

namespace Boltzmann.HardSphere

open Boltzmann.Molecule

noncomputable section

/-! ## The canonical possible-overlap equivalence of two physical bases -/

/-- Map a possible overlap through a physical isomorphism of the two base
C-molecules.  Physical labels preserve the canonical orientation, and exact
component transport preserves the different-component condition. -/
def definition510PossibleOverlapMapOfPhysicalBaseIso
    {N ell : ℕ}
    {firstBase secondBase : Definition55FullOneLayerCMolecule N ell}
    (baseIso : PhysicalLabeledMoleculeIso
      (definition510BaseLabeledMolecule firstBase)
      (definition510BaseLabeledMolecule secondBase))
    (overlap : Definition510PossibleOverlap firstBase) :
    Definition510PossibleOverlap secondBase := by
  let raw : RawIncidenceIso firstBase.1.data.incidence
      secondBase.1.data.incidence := baseIso.dataIso.incidenceIso
  refine ⟨⟨(raw.edgeEquiv overlap.firstEdge,
      raw.edgeEquiv overlap.secondEdge), ?_⟩, ?_⟩
  · have hfirstLabel := baseIso.label_map
      (firstBase.1.data.incidence.lineOfEdge overlap.firstEdge)
    have hsecondLabel := baseIso.label_map
      (firstBase.1.data.incidence.lineOfEdge overlap.secondEdge)
    change definition510BaseLineLabeling secondBase
        (raw.lineEquiv
          (firstBase.1.data.incidence.lineOfEdge overlap.firstEdge)) =
      definition510BaseLineLabeling firstBase
        (firstBase.1.data.incidence.lineOfEdge overlap.firstEdge) at hfirstLabel
    change definition510BaseLineLabeling secondBase
        (raw.lineEquiv
          (firstBase.1.data.incidence.lineOfEdge overlap.secondEdge)) =
      definition510BaseLineLabeling firstBase
        (firstBase.1.data.incidence.lineOfEdge overlap.secondEdge) at hsecondLabel
    change definition510BaseLineLabeling secondBase
        (secondBase.1.data.incidence.lineOfEdge
          (raw.edgeEquiv overlap.firstEdge)) <
      definition510BaseLineLabeling secondBase
        (secondBase.1.data.incidence.lineOfEdge
          (raw.edgeEquiv overlap.secondEdge))
    rw [raw.lineOfEdge_map, raw.lineOfEdge_map,
      hfirstLabel, hsecondLabel]
    exact overlap.firstEdge_line_label_lt_secondEdge_line_label
  · intro hcomponents
    change secondBase.1.data.incidence.moleculeComponentOfEdge
        (raw.edgeEquiv overlap.firstEdge) =
      secondBase.1.data.incidence.moleculeComponentOfEdge
        (raw.edgeEquiv overlap.secondEdge) at hcomponents
    apply overlap.endpoint_components_ne
    apply raw.moleculeComponentEquiv.injective
    rw [raw.moleculeComponentEquiv_componentOfEdge,
      raw.moleculeComponentEquiv_componentOfEdge]
    exact hcomponents

/-- The possible-overlap map induced by a physical base isomorphism is an
equivalence. -/
def definition510PossibleOverlapEquivOfPhysicalBaseIso
    {N ell : ℕ}
    {firstBase secondBase : Definition55FullOneLayerCMolecule N ell}
    (baseIso : PhysicalLabeledMoleculeIso
      (definition510BaseLabeledMolecule firstBase)
      (definition510BaseLabeledMolecule secondBase)) :
    Equiv (Definition510PossibleOverlap firstBase)
      (Definition510PossibleOverlap secondBase) where
  toFun := definition510PossibleOverlapMapOfPhysicalBaseIso baseIso
  invFun := definition510PossibleOverlapMapOfPhysicalBaseIso baseIso.symm
  left_inv overlap := by
    apply Subtype.ext
    apply Subtype.ext
    apply Prod.ext
    · change baseIso.dataIso.incidenceIso.edgeEquiv.symm
        (baseIso.dataIso.incidenceIso.edgeEquiv overlap.firstEdge) =
          overlap.firstEdge
      exact baseIso.dataIso.incidenceIso.edgeEquiv.symm_apply_apply _
    · change baseIso.dataIso.incidenceIso.edgeEquiv.symm
        (baseIso.dataIso.incidenceIso.edgeEquiv overlap.secondEdge) =
          overlap.secondEdge
      exact baseIso.dataIso.incidenceIso.edgeEquiv.symm_apply_apply _
  right_inv overlap := by
    apply Subtype.ext
    apply Subtype.ext
    apply Prod.ext
    · change baseIso.dataIso.incidenceIso.edgeEquiv
        (baseIso.dataIso.incidenceIso.edgeEquiv.symm overlap.firstEdge) =
          overlap.firstEdge
      exact baseIso.dataIso.incidenceIso.edgeEquiv.apply_symm_apply _
    · change baseIso.dataIso.incidenceIso.edgeEquiv
        (baseIso.dataIso.incidenceIso.edgeEquiv.symm overlap.secondEdge) =
          overlap.secondEdge
      exact baseIso.dataIso.incidenceIso.edgeEquiv.apply_symm_apply _

@[simp]
theorem definition510PossibleOverlapEquivOfPhysicalBaseIso_firstEdge
    {N ell : ℕ}
    {firstBase secondBase : Definition55FullOneLayerCMolecule N ell}
    (baseIso : PhysicalLabeledMoleculeIso
      (definition510BaseLabeledMolecule firstBase)
      (definition510BaseLabeledMolecule secondBase))
    (overlap : Definition510PossibleOverlap firstBase) :
    (definition510PossibleOverlapEquivOfPhysicalBaseIso baseIso overlap).firstEdge =
      baseIso.dataIso.incidenceIso.edgeEquiv overlap.firstEdge :=
  rfl

@[simp]
theorem definition510PossibleOverlapEquivOfPhysicalBaseIso_secondEdge
    {N ell : ℕ}
    {firstBase secondBase : Definition55FullOneLayerCMolecule N ell}
    (baseIso : PhysicalLabeledMoleculeIso
      (definition510BaseLabeledMolecule firstBase)
      (definition510BaseLabeledMolecule secondBase))
    (overlap : Definition510PossibleOverlap firstBase) :
    (definition510PossibleOverlapEquivOfPhysicalBaseIso baseIso overlap).secondEdge =
      baseIso.dataIso.incidenceIso.edgeEquiv overlap.secondEdge :=
  rfl

/-- The canonical possible-overlap equivalence preserves the exact
four-coordinate order key. -/
theorem definition510PossibleOverlapOrderKey_map_ofPhysicalBaseIso
    {N ell : ℕ}
    {firstBase secondBase : Definition55FullOneLayerCMolecule N ell}
    (baseIso : PhysicalLabeledMoleculeIso
      (definition510BaseLabeledMolecule firstBase)
      (definition510BaseLabeledMolecule secondBase))
    (overlap : Definition510PossibleOverlap firstBase) :
    definition510PossibleOverlapOrderKey secondBase
        (definition510PossibleOverlapEquivOfPhysicalBaseIso baseIso overlap) =
      definition510PossibleOverlapOrderKey firstBase overlap := by
  let raw : RawIncidenceIso firstBase.1.data.incidence
      secondBase.1.data.incidence := baseIso.dataIso.incidenceIso
  have hfirstLabel :
      definition510BaseLineLabeling secondBase
          (secondBase.1.data.incidence.lineOfEdge (raw.edgeEquiv overlap.firstEdge)) =
        definition510BaseLineLabeling firstBase
          (firstBase.1.data.incidence.lineOfEdge overlap.firstEdge) := by
    have hline := raw.lineOfEdge_map overlap.firstEdge
    have hlabel := baseIso.label_map
      (firstBase.1.data.incidence.lineOfEdge overlap.firstEdge)
    exact (congrArg (definition510BaseLineLabeling secondBase) hline).trans
      hlabel
  have hsecondLabel :
      definition510BaseLineLabeling secondBase
          (secondBase.1.data.incidence.lineOfEdge (raw.edgeEquiv overlap.secondEdge)) =
        definition510BaseLineLabeling firstBase
          (firstBase.1.data.incidence.lineOfEdge overlap.secondEdge) := by
    have hline := raw.lineOfEdge_map overlap.secondEdge
    have hlabel := baseIso.label_map
      (firstBase.1.data.incidence.lineOfEdge overlap.secondEdge)
    exact (congrArg (definition510BaseLineLabeling secondBase) hline).trans
      hlabel
  have hfirstPosition :
      secondBase.1.wellFormed.linePathWellFormed.edgePosition
          (raw.edgeEquiv overlap.firstEdge) =
        firstBase.1.wellFormed.linePathWellFormed.edgePosition
          overlap.firstEdge :=
    raw.edgePosition_map
      firstBase.1.wellFormed.linePathWellFormed
      secondBase.1.wellFormed.linePathWellFormed overlap.firstEdge
  have hsecondPosition :
      secondBase.1.wellFormed.linePathWellFormed.edgePosition
          (raw.edgeEquiv overlap.secondEdge) =
        firstBase.1.wellFormed.linePathWellFormed.edgePosition
          overlap.secondEdge :=
    raw.edgePosition_map
      firstBase.1.wellFormed.linePathWellFormed
      secondBase.1.wellFormed.linePathWellFormed overlap.secondEdge
  dsimp only [raw] at hfirstLabel hsecondLabel hfirstPosition hsecondPosition
  unfold definition510PossibleOverlapOrderKey
  change
    toLex
        (definition510BaseLineLabeling secondBase
            (secondBase.1.data.incidence.lineOfEdge
              (baseIso.dataIso.incidenceIso.edgeEquiv overlap.firstEdge)),
          toLex
            (definition510BaseLineLabeling secondBase
                (secondBase.1.data.incidence.lineOfEdge
                  (baseIso.dataIso.incidenceIso.edgeEquiv overlap.secondEdge)),
              toLex
                (secondBase.1.wellFormed.linePathWellFormed.edgePosition
                    (baseIso.dataIso.incidenceIso.edgeEquiv overlap.firstEdge),
                  secondBase.1.wellFormed.linePathWellFormed.edgePosition
                    (baseIso.dataIso.incidenceIso.edgeEquiv overlap.secondEdge)))) =
      toLex
        (definition510BaseLineLabeling firstBase
            (firstBase.1.data.incidence.lineOfEdge overlap.firstEdge),
          toLex
            (definition510BaseLineLabeling firstBase
                (firstBase.1.data.incidence.lineOfEdge overlap.secondEdge),
              toLex
                (firstBase.1.wellFormed.linePathWellFormed.edgePosition
                    overlap.firstEdge,
                  firstBase.1.wellFormed.linePathWellFormed.edgePosition
                    overlap.secondEdge)))
  apply congrArg toLex
  apply Prod.ext
  · exact hfirstLabel
  · apply congrArg toLex
    apply Prod.ext
    · exact hsecondLabel
    · apply congrArg toLex
      exact Prod.ext hfirstPosition hsecondPosition

/-- The canonical possible-overlap equivalence preserves and reflects the
paper's physical linear order. -/
theorem definition510PossibleOverlapEquivOfPhysicalBaseIso_lt_iff
    {N ell : ℕ}
    {firstBase secondBase : Definition55FullOneLayerCMolecule N ell}
    (baseIso : PhysicalLabeledMoleculeIso
      (definition510BaseLabeledMolecule firstBase)
      (definition510BaseLabeledMolecule secondBase))
    (first second : Definition510PossibleOverlap firstBase) :
    definition510PossibleOverlapEquivOfPhysicalBaseIso baseIso first <
        definition510PossibleOverlapEquivOfPhysicalBaseIso baseIso second ↔
      first < second := by
  rw [definition510PossibleOverlap_lt_iff_key_lt,
    definition510PossibleOverlap_lt_iff_key_lt,
    definition510PossibleOverlapOrderKey_map_ofPhysicalBaseIso,
    definition510PossibleOverlapOrderKey_map_ofPhysicalBaseIso]

/-- An equivalence of possible overlaps that maps both ordered source-edge
slots through a fixed physical base isomorphism is necessarily canonical. -/
theorem definition510PossibleOverlapEquiv_eq_of_edge_maps
    {N ell : ℕ}
    {firstBase secondBase : Definition55FullOneLayerCMolecule N ell}
    (baseIso : PhysicalLabeledMoleculeIso
      (definition510BaseLabeledMolecule firstBase)
      (definition510BaseLabeledMolecule secondBase))
    (overlapEquiv : Equiv (Definition510PossibleOverlap firstBase)
      (Definition510PossibleOverlap secondBase))
    (firstEdge_map : ∀ overlap,
      baseIso.dataIso.incidenceIso.edgeEquiv overlap.firstEdge =
        (overlapEquiv overlap).firstEdge)
    (secondEdge_map : ∀ overlap,
      baseIso.dataIso.incidenceIso.edgeEquiv overlap.secondEdge =
        (overlapEquiv overlap).secondEdge) :
    overlapEquiv = definition510PossibleOverlapEquivOfPhysicalBaseIso baseIso := by
  apply Equiv.ext
  intro overlap
  apply Subtype.ext
  apply Subtype.ext
  exact Prod.ext (firstEdge_map overlap).symm (secondEdge_map overlap).symm

/-! ## The remaining selected-forest coherence law -/

/-- The exact remaining law after fixing a physical isomorphism of the two
bases: its canonical possible-overlap equivalence must carry the literal
selected forest onto the second literal selected forest. -/
def Definition510Equation525PhysicalCanonicalForestCompatible
    {N ell s : ℕ} {parameters : Definition57Parameters}
    {s_le_N : s ≤ N}
    {first second : Definition510Equation525PhysicalSourceRepresentative
      N ell s parameters s_le_N}
    (baseIso : PhysicalLabeledMoleculeIso
      (definition510BaseLabeledMolecule
        (definition510Equation525PhysicalUnderlyingBase first.1))
      (definition510BaseLabeledMolecule
        (definition510Equation525PhysicalUnderlyingBase second.1))) : Prop :=
  Finset.map
      (definition510PossibleOverlapEquivOfPhysicalBaseIso baseIso).toEmbedding
      first.2.1.1 = second.2.1.1

/-- Canonical forest compatibility supplies a complete paper-facing source
isomorphism.  Endpoint slots and physical order require no further premise. -/
def definition510Equation525PhysicalExtensionalSourcePresentationIsoOfCanonicalForestCompatible
    {N ell s : ℕ} {parameters : Definition57Parameters}
    {s_le_N : s ≤ N}
    {first second : Definition510Equation525PhysicalSourceRepresentative
      N ell s parameters s_le_N}
    (baseIso : PhysicalLabeledMoleculeIso
      (definition510BaseLabeledMolecule
        (definition510Equation525PhysicalUnderlyingBase first.1))
      (definition510BaseLabeledMolecule
        (definition510Equation525PhysicalUnderlyingBase second.1)))
    (targetIso : PhysicalLabeledMoleculeIso first.2.2.1 second.2.2.1)
    (forestCompatible :
      Definition510Equation525PhysicalCanonicalForestCompatible baseIso) :
    Definition510Equation525PhysicalExtensionalSourcePresentationIso
      first second where
  baseIso := baseIso
  targetIso := targetIso
  overlapEquiv := definition510PossibleOverlapEquivOfPhysicalBaseIso baseIso
  firstEdge_map overlap := by simp
  secondEdge_map overlap := by simp
  order_iff := definition510PossibleOverlapEquivOfPhysicalBaseIso_lt_iff baseIso
  forest_map := forestCompatible

/-- Exact decomposition of paper-facing source equivalence.  Once physical
base and target isomorphisms are chosen, the canonical selected-forest law is
the only remaining field: the two endpoint laws and physical-order law are
forced by the base isomorphism. -/
theorem definition510Equation525PhysicalExtensionalSourceEquivalent_iff_exists_canonicalForestCompatible
    {N ell s : ℕ} {parameters : Definition57Parameters}
    {s_le_N : s ≤ N}
    (first second : Definition510Equation525PhysicalSourceRepresentative
      N ell s parameters s_le_N) :
    Definition510Equation525PhysicalExtensionalSourceEquivalent first second ↔
      ∃ baseIso : PhysicalLabeledMoleculeIso
          (definition510BaseLabeledMolecule
            (definition510Equation525PhysicalUnderlyingBase first.1))
          (definition510BaseLabeledMolecule
            (definition510Equation525PhysicalUnderlyingBase second.1)),
        ∃ _targetIso : PhysicalLabeledMoleculeIso first.2.2.1 second.2.2.1,
          Definition510Equation525PhysicalCanonicalForestCompatible
            baseIso := by
  constructor
  · rintro ⟨iso⟩
    refine ⟨iso.baseIso, iso.targetIso, ?_⟩
    unfold Definition510Equation525PhysicalCanonicalForestCompatible
    have hoverlap := definition510PossibleOverlapEquiv_eq_of_edge_maps
      iso.baseIso iso.overlapEquiv iso.firstEdge_map iso.secondEdge_map
    rw [← hoverlap]
    exact iso.forest_map
  · rintro ⟨baseIso, targetIso, forestCompatible⟩
    exact
      ⟨definition510Equation525PhysicalExtensionalSourcePresentationIsoOfCanonicalForestCompatible
        baseIso targetIso forestCompatible⟩

/-- Trace-relative agreement of the two independently reconstructed
selected-overlap equivalences.

The left side is fixed by the physical base isomorphism.  The right side is
fixed by the target O-atom isomorphism and the two chosen creation traces.
This proposition is the missing semantic square; equal cardinality alone
does not prove it. -/
def Definition510Equation525PhysicalSelectedOverlapBaseCompatible
    {N ell s : ℕ} {parameters : Definition57Parameters}
    {s_le_N : s ≤ N}
    {first second : Definition510Equation525PhysicalSourceRepresentative
      N ell s parameters s_le_N}
    (baseIso : PhysicalLabeledMoleculeIso
      (definition510BaseLabeledMolecule
        (definition510Equation525PhysicalUnderlyingBase first.1))
      (definition510BaseLabeledMolecule
        (definition510Equation525PhysicalUnderlyingBase second.1)))
    (targetIso : PhysicalLabeledMoleculeIso first.2.2.1 second.2.2.1)
    (firstWitness : Definition510Equation525PhysicalCreationWitness
      first.1 s_le_N first.2.1 first.2.2.1)
    (secondWitness : Definition510Equation525PhysicalCreationWitness
      second.1 s_le_N second.2.1 second.2.2.1) : Prop :=
  ∀ overlap : {overlap : Definition510PossibleOverlap
      (definition510Equation525PhysicalUnderlyingBase first.1) //
      overlap ∈ first.2.1.1},
    definition510PossibleOverlapEquivOfPhysicalBaseIso baseIso overlap.1 =
      (Definition510CreationTrace.selectedOverlapEquivOfTargetIso
        firstWitness.2 secondWitness.2 targetIso overlap).1

/-- Agreement of the base- and target-reconstructed selected-overlap maps
forces the canonical base equivalence to map the literal first forest onto
the literal second forest. -/
theorem definition510Equation525Physical_forest_map_of_selectedOverlapBaseCompatible
    {N ell s : ℕ} {parameters : Definition57Parameters}
    {s_le_N : s ≤ N}
    {first second : Definition510Equation525PhysicalSourceRepresentative
      N ell s parameters s_le_N}
    {baseIso : PhysicalLabeledMoleculeIso
      (definition510BaseLabeledMolecule
        (definition510Equation525PhysicalUnderlyingBase first.1))
      (definition510BaseLabeledMolecule
        (definition510Equation525PhysicalUnderlyingBase second.1))}
    {targetIso : PhysicalLabeledMoleculeIso first.2.2.1 second.2.2.1}
    {firstWitness : Definition510Equation525PhysicalCreationWitness
      first.1 s_le_N first.2.1 first.2.2.1}
    {secondWitness : Definition510Equation525PhysicalCreationWitness
      second.1 s_le_N second.2.1 second.2.2.1}
    (compatible : Definition510Equation525PhysicalSelectedOverlapBaseCompatible
      baseIso targetIso firstWitness secondWitness) :
    Finset.map
        (definition510PossibleOverlapEquivOfPhysicalBaseIso baseIso).toEmbedding
        first.2.1.1 = second.2.1.1 := by
  classical
  ext secondOverlap
  constructor
  · intro hmem
    rcases Finset.mem_map.mp hmem with ⟨firstOverlap, hfirstMem, hmap⟩
    let selectedFirst : {overlap : Definition510PossibleOverlap
        (definition510Equation525PhysicalUnderlyingBase first.1) //
        overlap ∈ first.2.1.1} := ⟨firstOverlap, hfirstMem⟩
    have hagree := compatible selectedFirst
    have hselected :
        (Definition510CreationTrace.selectedOverlapEquivOfTargetIso
          firstWitness.2 secondWitness.2 targetIso selectedFirst).1 =
          secondOverlap := hagree.symm.trans hmap
    rw [← hselected]
    exact (Definition510CreationTrace.selectedOverlapEquivOfTargetIso
      firstWitness.2 secondWitness.2 targetIso selectedFirst).2
  · intro hmem
    let selectedSecond : {overlap : Definition510PossibleOverlap
        (definition510Equation525PhysicalUnderlyingBase second.1) //
        overlap ∈ second.2.1.1} := ⟨secondOverlap, hmem⟩
    let selectedFirst :=
      (Definition510CreationTrace.selectedOverlapEquivOfTargetIso
        firstWitness.2 secondWitness.2 targetIso).symm selectedSecond
    apply Finset.mem_map.mpr
    refine ⟨selectedFirst.1, selectedFirst.2, ?_⟩
    have hagree := compatible selectedFirst
    have hselected :
        Definition510CreationTrace.selectedOverlapEquivOfTargetIso
            firstWitness.2 secondWitness.2 targetIso selectedFirst =
          selectedSecond :=
      (Definition510CreationTrace.selectedOverlapEquivOfTargetIso
        firstWitness.2 secondWitness.2 targetIso).apply_symm_apply selectedSecond
    exact hagree.trans (congrArg Subtype.val hselected)

/-- The trace-relative selected-overlap square implies the exact remaining
canonical forest law. -/
theorem definition510Equation525Physical_canonicalForestCompatible_of_selectedOverlapBaseCompatible
    {N ell s : ℕ} {parameters : Definition57Parameters}
    {s_le_N : s ≤ N}
    {first second : Definition510Equation525PhysicalSourceRepresentative
      N ell s parameters s_le_N}
    {baseIso : PhysicalLabeledMoleculeIso
      (definition510BaseLabeledMolecule
        (definition510Equation525PhysicalUnderlyingBase first.1))
      (definition510BaseLabeledMolecule
        (definition510Equation525PhysicalUnderlyingBase second.1))}
    {targetIso : PhysicalLabeledMoleculeIso first.2.2.1 second.2.2.1}
    {firstWitness : Definition510Equation525PhysicalCreationWitness
      first.1 s_le_N first.2.1 first.2.2.1}
    {secondWitness : Definition510Equation525PhysicalCreationWitness
      second.1 s_le_N second.2.1 second.2.2.1}
    (compatible : Definition510Equation525PhysicalSelectedOverlapBaseCompatible
      baseIso targetIso firstWitness secondWitness) :
    Definition510Equation525PhysicalCanonicalForestCompatible baseIso :=
  definition510Equation525Physical_forest_map_of_selectedOverlapBaseCompatible
    compatible

/-- Once the selected-overlap square commutes, all remaining fields of the
paper-facing source isomorphism are automatic.  In particular, neither
schedule lists nor complete witness-space transports are used. -/
def definition510Equation525PhysicalExtensionalSourcePresentationIsoOfCompatible
    {N ell s : ℕ} {parameters : Definition57Parameters}
    {s_le_N : s ≤ N}
    {first second : Definition510Equation525PhysicalSourceRepresentative
      N ell s parameters s_le_N}
    (baseIso : PhysicalLabeledMoleculeIso
      (definition510BaseLabeledMolecule
        (definition510Equation525PhysicalUnderlyingBase first.1))
      (definition510BaseLabeledMolecule
        (definition510Equation525PhysicalUnderlyingBase second.1)))
    (targetIso : PhysicalLabeledMoleculeIso first.2.2.1 second.2.2.1)
    (firstWitness : Definition510Equation525PhysicalCreationWitness
      first.1 s_le_N first.2.1 first.2.2.1)
    (secondWitness : Definition510Equation525PhysicalCreationWitness
      second.1 s_le_N second.2.1 second.2.2.1)
    (compatible : Definition510Equation525PhysicalSelectedOverlapBaseCompatible
      baseIso targetIso firstWitness secondWitness) :
    Definition510Equation525PhysicalExtensionalSourcePresentationIso
      first second :=
  definition510Equation525PhysicalExtensionalSourcePresentationIsoOfCanonicalForestCompatible
    baseIso targetIso
      (definition510Equation525Physical_canonicalForestCompatible_of_selectedOverlapBaseCompatible
        compatible)

end

end Boltzmann.HardSphere
