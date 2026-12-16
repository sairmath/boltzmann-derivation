module

public import Boltzmann.HardSphere.PhysicalRestrictionCarrierIso
public import Boltzmann.Combinatorics.RootedPenroseCarrierForest

/-!
# Actual physical restriction selection and selected-forest carriers

Locked source: COMPLETE Definition 5.7 and Proposition 5.10, printed
pages 41--47, especially the actual rooted selection on page 46. The
physical local rooted data and the original generic induced rooted data
already exist independently. Their selections and selection ranges below
are the existing definitions, not algorithms defined by pulling back a
source output. The SAME proved physical CarrierIso supplies every map.

The edge map retains ALL actual possible pairs, their original raw edges,
and the physical label/serial-edge order. The roots retain their original
numeric physical labels, including sparse surviving labels and multiple
roots with a common component owner. Finite instances are the SAME
Fintype.ofFinite values as in the physical graph and carrier bridge.

An arbitrary selected region is permitted: these statements compare two
presentations of that SAME restricted problem, not restriction of the
original full-base algorithm's output. No closure, regularity, root-coverage,
order-alignment or selection-alignment premise is added by the canonical
wrappers. This is not general Case-2 component-deletion locality. No regime,
AL-prime, physical factor, multiplier or operator identity is claimed.
The existing definitions are compared at every natural capacity without
claiming fidelity to the paper's algorithm at capacity zero.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule Boltzmann.Combinatorics

noncomputable section

@[reducible] private def physicalSelectionComponentFintype (M : LabeledMolecule) :
    Fintype M.data.incidence.MoleculeComponent := Fintype.ofFinite _

@[reducible] private def physicalSelectionPossibleOverlapFintype (M : LabeledMolecule) :
    Fintype (Definition510LabeledPossibleOverlap M) := Fintype.ofFinite _

@[reducible] private def physicalSelectionExternalRootLineFintype
    (M : LabeledMolecule) (s : ℕ) :
    Fintype (Definition510ExternalRootLine M s) := Fintype.ofFinite _

@[reducible] private def physicalSelectionComponentDecidableEq (M : LabeledMolecule) :
    DecidableEq M.data.incidence.MoleculeComponent := Classical.decEq _

attribute [local instance] physicalSelectionComponentFintype
  physicalSelectionPossibleOverlapFintype physicalSelectionExternalRootLineFintype
  physicalSelectionComponentDecidableEq

variable {N ell s : ℕ} {base : Definition55FullOneLayerCMolecule N ell}
    {target : LabeledMolecule}
    {selected : Finset base.1.data.incidence.MoleculeComponent}
    (restriction : ComponentRestrictionRealization base.1.data target.data selected)
    (labels : ∀ line, target.labels (restriction.lineEquiv line) =
      definition510BaseLineLabeling base line.1)

/-- The ACTUAL local physical selection and the independently computed
generic induced selection commute under the original all-pair map. -/
theorem definition510RestrictionPhysicalSelection_eq_map
    (s_le_N : s ≤ N) (Lambda : ℕ)
    (G : Finset (Definition510LabeledPossibleOverlap target)) :
    letI := definition510LabeledPossibleOverlapLinearOrder target
    letI := definition510ExternalRootLineLinearOrder target s
    let iso := definition510RestrictionPhysicalCarrierIso restriction labels s_le_N
    ((definition510RootedTruncatedPenroseData base s_le_N).inducedOn selected
      ).selection Lambda (iso.mapEdges G) =
      iso.mapEdges ((definition510LabeledRootedTruncatedPenroseData target s
        ).selection Lambda G) := by
  letI := definition510LabeledPossibleOverlapLinearOrder target
  letI := definition510ExternalRootLineLinearOrder target s
  exact (definition510RestrictionPhysicalCarrierIso restriction labels s_le_N
    ).selection_eq_map Lambda G

/-- Selection membership retains the literal actual pair decoder, rather
than only the number of selected physical overlaps. -/
theorem definition510RestrictionPhysicalSelection_mem_iff
    (s_le_N : s ≤ N) (Lambda : ℕ)
    (G : Finset (Definition510LabeledPossibleOverlap target))
    (overlap : Definition510LabeledPossibleOverlap target) :
    letI := definition510LabeledPossibleOverlapLinearOrder target
    letI := definition510ExternalRootLineLinearOrder target s
    let iso := definition510RestrictionPhysicalCarrierIso restriction labels s_le_N
    definition510RestrictionPossibleOverlapEquivInduced restriction labels overlap ∈
        ((definition510RootedTruncatedPenroseData base s_le_N).inducedOn selected
          ).selection Lambda (iso.mapEdges G) ↔
      overlap ∈ (definition510LabeledRootedTruncatedPenroseData target s
        ).selection Lambda G := by
  letI := definition510LabeledPossibleOverlapLinearOrder target
  letI := definition510ExternalRootLineLinearOrder target s
  exact (definition510RestrictionPhysicalCarrierIso restriction labels s_le_N
    ).mem_selection_iff Lambda G overlap

/-- Membership in the independently computed selection ranges is exact.
Every target input witness is decoded by the same physical edge inverse. -/
theorem definition510RestrictionPhysicalSelectionRange_mem_iff
    (s_le_N : s ≤ N) (Lambda : ℕ)
    (E F : Finset (Definition510LabeledPossibleOverlap target)) :
    letI := definition510LabeledPossibleOverlapLinearOrder target
    letI := definition510ExternalRootLineLinearOrder target s
    let iso := definition510RestrictionPhysicalCarrierIso restriction labels s_le_N
    iso.mapEdges F ∈
        ((definition510RootedTruncatedPenroseData base s_le_N).inducedOn selected
          ).selectionRange Lambda (iso.mapEdges E) ↔
      F ∈ (definition510LabeledRootedTruncatedPenroseData target s
        ).selectionRange Lambda E := by
  letI := definition510LabeledPossibleOverlapLinearOrder target
  letI := definition510ExternalRootLineLinearOrder target s
  let iso := definition510RestrictionPhysicalCarrierIso restriction labels s_le_N
  let localData := definition510LabeledRootedTruncatedPenroseData target s
  let inducedData := (definition510RootedTruncatedPenroseData base s_le_N).inducedOn selected
  change iso.mapEdges F ∈ (iso.mapEdges E).powerset.image (inducedData.selection Lambda) ↔
    F ∈ E.powerset.image (localData.selection Lambda)
  constructor
  · intro member
    obtain ⟨targetInput, inputMember, outputEq⟩ := Finset.mem_image.mp member
    have inputSubset : iso.unmapEdges targetInput ⊆ E := by
      apply (iso.mapEdges_subset_iff (iso.unmapEdges targetInput) E).mp
      simpa only [iso.mapEdges_unmapEdges] using Finset.mem_powerset.mp inputMember
    have mappedOutput :
        iso.mapEdges (localData.selection Lambda (iso.unmapEdges targetInput)) =
          iso.mapEdges F := by
      calc
        _ = inducedData.selection Lambda (iso.mapEdges (iso.unmapEdges targetInput)) :=
          (definition510RestrictionPhysicalSelection_eq_map restriction labels s_le_N
            Lambda (iso.unmapEdges targetInput)).symm
        _ = inducedData.selection Lambda targetInput :=
          congrArg (inducedData.selection Lambda) (iso.mapEdges_unmapEdges targetInput)
        _ = iso.mapEdges F := outputEq
    have sourceOutput : localData.selection Lambda (iso.unmapEdges targetInput) = F :=
      iso.edgeFinsetEquiv.injective mappedOutput
    exact Finset.mem_image.mpr
      ⟨iso.unmapEdges targetInput, Finset.mem_powerset.mpr inputSubset, sourceOutput⟩
  · intro member
    obtain ⟨input, inputMember, outputEq⟩ := Finset.mem_image.mp member
    refine Finset.mem_image.mpr
      ⟨iso.mapEdges input, (iso.mem_powerset_mapEdges_iff input E).mpr inputMember, ?_⟩
    exact (definition510RestrictionPhysicalSelection_eq_map restriction labels s_le_N
      Lambda input).trans (congrArg iso.mapEdges outputEq)

/-- The two ACTUAL selected-forest range subtypes are equivalent. Every
target range witness is covered by the proved generic inverse-edge map. -/
def definition510RestrictionPhysicalSelectionForestEquiv
    (s_le_N : s ≤ N) (Lambda : ℕ)
    (E : Finset (Definition510LabeledPossibleOverlap target)) :
    letI := definition510LabeledPossibleOverlapLinearOrder target
    letI := definition510ExternalRootLineLinearOrder target s
    let iso := definition510RestrictionPhysicalCarrierIso restriction labels s_le_N
    (definition510LabeledRootedTruncatedPenroseData target s).SelectionForest Lambda E ≃
      ((definition510RootedTruncatedPenroseData base s_le_N).inducedOn selected
        ).SelectionForest Lambda (iso.mapEdges E) := by
  dsimp only
  letI := definition510LabeledPossibleOverlapLinearOrder target
  letI := definition510ExternalRootLineLinearOrder target s
  let iso := definition510RestrictionPhysicalCarrierIso restriction labels s_le_N
  refine Equiv.subtypeEquiv
    (p := fun F => F ∈ (definition510LabeledRootedTruncatedPenroseData target s
      ).selectionRange Lambda E)
    (q := fun F => F ∈
      ((definition510RootedTruncatedPenroseData base s_le_N).inducedOn selected
        ).selectionRange Lambda (iso.mapEdges E)) iso.edgeFinsetEquiv ?_
  intro F
  exact (definition510RestrictionPhysicalSelectionRange_mem_iff restriction labels
    s_le_N Lambda E F).symm

/-- Forward forest values use exactly the actual original-pair decoder. -/
@[simp] theorem definition510RestrictionPhysicalSelectionForestEquiv_val
    (s_le_N : s ≤ N) (Lambda : ℕ)
    (E : Finset (Definition510LabeledPossibleOverlap target))
    (F : letI := definition510LabeledPossibleOverlapLinearOrder target
      letI := definition510ExternalRootLineLinearOrder target s
      (definition510LabeledRootedTruncatedPenroseData target s).SelectionForest Lambda E) :
    letI := definition510LabeledPossibleOverlapLinearOrder target
    letI := definition510ExternalRootLineLinearOrder target s
    (definition510RestrictionPhysicalSelectionForestEquiv restriction labels s_le_N
      Lambda E F).1 =
      F.1.map (definition510RestrictionPossibleOverlapEquivInduced restriction labels
        ).toEmbedding := rfl

/-- The inverse reads the actual target forest's original pair identities;
it does not choose an algorithm input or a range witness. -/
@[simp] theorem definition510RestrictionPhysicalSelectionForestEquiv_symm_val
    (s_le_N : s ≤ N) (Lambda : ℕ)
    (E : Finset (Definition510LabeledPossibleOverlap target))
    (F : letI := definition510LabeledPossibleOverlapLinearOrder target
      letI := definition510ExternalRootLineLinearOrder target s
      let iso := definition510RestrictionPhysicalCarrierIso restriction labels s_le_N
      ((definition510RootedTruncatedPenroseData base s_le_N).inducedOn selected
        ).SelectionForest Lambda (iso.mapEdges E)) :
    letI := definition510LabeledPossibleOverlapLinearOrder target
    letI := definition510ExternalRootLineLinearOrder target s
    ((definition510RestrictionPhysicalSelectionForestEquiv restriction labels s_le_N
      Lambda E).symm F).1 =
      F.1.map (definition510RestrictionPossibleOverlapEquivInduced restriction labels
        ).symm.toEmbedding := rfl

/-- Each mapped forest contains exactly the corresponding actual local
overlap, with no loss of parallel raw-edge identities. -/
theorem definition510RestrictionPhysicalSelectionForestEquiv_mem_iff
    (s_le_N : s ≤ N) (Lambda : ℕ)
    (E : Finset (Definition510LabeledPossibleOverlap target))
    (F : letI := definition510LabeledPossibleOverlapLinearOrder target
      letI := definition510ExternalRootLineLinearOrder target s
      (definition510LabeledRootedTruncatedPenroseData target s).SelectionForest Lambda E)
    (overlap : Definition510LabeledPossibleOverlap target) :
    letI := definition510LabeledPossibleOverlapLinearOrder target
    letI := definition510ExternalRootLineLinearOrder target s
    definition510RestrictionPossibleOverlapEquivInduced restriction labels overlap ∈
        (definition510RestrictionPhysicalSelectionForestEquiv restriction labels s_le_N
          Lambda E F).1 ↔ overlap ∈ F.1 := by
  letI := definition510LabeledPossibleOverlapLinearOrder target
  letI := definition510ExternalRootLineLinearOrder target s
  rw [definition510RestrictionPhysicalSelectionForestEquiv_val]
  exact Finset.mem_map'
    (definition510RestrictionPossibleOverlapEquivInduced restriction labels).toEmbedding

/-- In particular the pair map used in both selection and forest readers
retains BOTH original raw edges, in their original physical orientation. -/
theorem definition510RestrictionPhysicalSelection_pair_reader
    (overlap : Definition510LabeledPossibleOverlap target) :
    (definition510RestrictionPossibleOverlapEquivInduced restriction labels overlap).1.1.1 =
      ((restriction.edgeEquiv.symm overlap.1.1.1).1,
        (restriction.edgeEquiv.symm overlap.1.1.2).1) := rfl

/-- The canonical restriction's actual selection needs no extra alignment,
order, root-coverage, closure, or regularity premise. -/
theorem definition510CanonicalRestrictionPhysicalSelection_eq_map
    {N ell s : ℕ} (base : Definition55FullOneLayerCMolecule N ell)
    (s_le_N : s ≤ N)
    (selected : Finset base.1.data.incidence.MoleculeComponent) (Lambda : ℕ) :
    let localM := ComponentRestrictionConstruction.canonicalComponentRestrictionLabeledMolecule
      (definition510BaseLabeledMolecule base) selected
    letI : Fintype localM.data.incidence.MoleculeComponent := Fintype.ofFinite _
    letI : Fintype (Definition510LabeledPossibleOverlap localM) := Fintype.ofFinite _
    letI : Fintype (Definition510ExternalRootLine localM s) := Fintype.ofFinite _
    letI : DecidableEq localM.data.incidence.MoleculeComponent := Classical.decEq _
    letI := definition510LabeledPossibleOverlapLinearOrder localM
    letI := definition510ExternalRootLineLinearOrder localM s
    let iso := definition510CanonicalRestrictionPhysicalCarrierIso base s_le_N selected
    ∀ G : Finset (Definition510LabeledPossibleOverlap localM),
      ((definition510RootedTruncatedPenroseData base s_le_N).inducedOn selected
        ).selection Lambda (iso.mapEdges G) =
        iso.mapEdges ((definition510LabeledRootedTruncatedPenroseData localM s
          ).selection Lambda G) := by
  let localM := ComponentRestrictionConstruction.canonicalComponentRestrictionLabeledMolecule
    (definition510BaseLabeledMolecule base) selected
  letI : Fintype localM.data.incidence.MoleculeComponent := Fintype.ofFinite _
  letI : Fintype (Definition510LabeledPossibleOverlap localM) := Fintype.ofFinite _
  letI : Fintype (Definition510ExternalRootLine localM s) := Fintype.ofFinite _
  letI : DecidableEq localM.data.incidence.MoleculeComponent := Classical.decEq _
  letI := definition510LabeledPossibleOverlapLinearOrder localM
  letI := definition510ExternalRootLineLinearOrder localM s
  exact fun (G : Finset (Definition510LabeledPossibleOverlap localM)) =>
    RootedTruncatedPenroseData.CarrierIso.selection_eq_map
      (source := definition510LabeledRootedTruncatedPenroseData localM s)
      (target := (definition510RootedTruncatedPenroseData base s_le_N).inducedOn selected)
      (definition510CanonicalRestrictionPhysicalCarrierIso base s_le_N selected) Lambda G

/-- The canonical physical local selected-forest range has the exact
generic induced carrier, with no additional compatibility hypotheses. -/
def definition510CanonicalRestrictionPhysicalSelectionForestEquiv
    {N ell s : ℕ} (base : Definition55FullOneLayerCMolecule N ell)
    (s_le_N : s ≤ N)
    (selected : Finset base.1.data.incidence.MoleculeComponent) (Lambda : ℕ) :
    let localM := ComponentRestrictionConstruction.canonicalComponentRestrictionLabeledMolecule
      (definition510BaseLabeledMolecule base) selected
    letI : Fintype localM.data.incidence.MoleculeComponent := Fintype.ofFinite _
    letI : Fintype (Definition510LabeledPossibleOverlap localM) := Fintype.ofFinite _
    letI : Fintype (Definition510ExternalRootLine localM s) := Fintype.ofFinite _
    letI : DecidableEq localM.data.incidence.MoleculeComponent := Classical.decEq _
    letI := definition510LabeledPossibleOverlapLinearOrder localM
    letI := definition510ExternalRootLineLinearOrder localM s
    let iso := definition510CanonicalRestrictionPhysicalCarrierIso base s_le_N selected
    (E : Finset (Definition510LabeledPossibleOverlap localM)) →
      (definition510LabeledRootedTruncatedPenroseData localM s).SelectionForest Lambda E ≃
        ((definition510RootedTruncatedPenroseData base s_le_N).inducedOn selected
          ).SelectionForest Lambda (iso.mapEdges E) := by
  let localM := ComponentRestrictionConstruction.canonicalComponentRestrictionLabeledMolecule
    (definition510BaseLabeledMolecule base) selected
  letI : Fintype localM.data.incidence.MoleculeComponent := Fintype.ofFinite _
  letI : Fintype (Definition510LabeledPossibleOverlap localM) := Fintype.ofFinite _
  letI : Fintype (Definition510ExternalRootLine localM s) := Fintype.ofFinite _
  letI : DecidableEq localM.data.incidence.MoleculeComponent := Classical.decEq _
  letI := definition510LabeledPossibleOverlapLinearOrder localM
  letI := definition510ExternalRootLineLinearOrder localM s
  let h := ComponentRestrictionConstruction.canonicalRestrictionWellFormed
    (definition510BaseLabeledMolecule base).wellFormed selected
  let realization := ComponentRestrictionConstruction.realizationOfWellFormed
    (definition510BaseLabeledMolecule base).wellFormed selected h
  exact fun (E : Finset (Definition510LabeledPossibleOverlap localM)) =>
    definition510RestrictionPhysicalSelectionForestEquiv (N := N) (ell := ell) (s := s)
      (base := base) (target := localM) (selected := selected) realization
      (fun line => ComponentRestrictionConstruction.componentRestrictionLabeling_naming
        (definition510BaseLabeledMolecule base) selected line) s_le_N Lambda E

end

end Boltzmann.HardSphere
