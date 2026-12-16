module

public import Boltzmann.HardSphere.ExactPenrosePhysicalEquation525BijectionBoundary
public import Boltzmann.HardSphere.RootedPenroseCreationDeletion

/-!
# Trace-relative reconstruction for physical equation (5.25)

Proof part 1 of Proposition 5.10 says that the selected base molecule,
possible-overlap forest, and parent-child order uniquely determine the
created molecule.  The converse reindexing used in the last line of
equation (5.25) also needs the created molecule to recover that source data.

The present creation library does not yet prove that deleting every O-atom
from a created molecule has a terminal C-molecule independent of the
deletion order.  Consequently, a created target alone cannot yet be used to
construct the base isomorphism required by
`Definition510Equation525PhysicalSourcePresentationIso`.

This file builds on the existing exact reversal of a certified trace and
records the strongest additional reconstruction currently available:

* the final O-atoms recover the literal selected possible-overlap finset; and
* target isomorphisms and two traces canonically identify the two selected
  overlap subtypes as abstract finite carriers.

The last equivalence deliberately asserts neither compatibility with base
edge endpoints nor preservation of the physical overlap order.  Those laws
require a deletion-normal-form/base reconstruction theorem and are exactly
the missing semantic content, rather than consequences of equal
cardinalities.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open Boltzmann.Molecule

noncomputable section

namespace Definition510CreationTrace

variable {N ell : ℕ} {base : Definition55FullOneLayerCMolecule N ell}
  {G : Finset (Definition510PossibleOverlap base)}
  {schedule : Definition510OverlapSchedule base G}
  {target : LabeledMolecule}

/-! ## Recovering the selected overlap finset from final O-atoms -/

/-- The selected possible-overlap set reconstructed from the final O-atoms
through the canonical trace equivalence.  This map depends on the trace's
base ancestry data; it is not yet a function of the target alone. -/
def reconstructedSelectedOverlapSet
    (trace : Definition510CreationTrace base G schedule target) :
    Finset (Definition510PossibleOverlap base) :=
  Finset.univ.image fun atom : target.data.incidence.OAtom =>
    (trace.canonicalTargetOAtomEquivSet atom).1

/-- A certified trace recovers its literal selected possible-overlap finset
from the final O-atom carrier, with overlap identities rather than merely
equal cardinality. -/
theorem reconstructedSelectedOverlapSet_eq
    (trace : Definition510CreationTrace base G schedule target) :
    trace.reconstructedSelectedOverlapSet = G := by
  classical
  ext overlap
  constructor
  · intro hmem
    rcases Finset.mem_image.mp hmem with ⟨atom, _, hatom⟩
    rw [← hatom]
    exact (trace.canonicalTargetOAtomEquivSet atom).2
  · intro hmem
    let selected : {overlap : Definition510PossibleOverlap base //
        overlap ∈ G} := ⟨overlap, hmem⟩
    let atom : target.data.incidence.OAtom :=
      trace.canonicalTargetOAtomEquivSet.symm selected
    apply Finset.mem_image.mpr
    refine ⟨atom, Finset.mem_univ atom, ?_⟩
    rw [show trace.canonicalTargetOAtomEquivSet atom = selected by
      exact trace.canonicalTargetOAtomEquivSet.apply_symm_apply selected]

/-- Each literal selected possible overlap is owned by a unique final
O-atom under the canonical trace reconstruction. -/
theorem existsUnique_targetOAtom_of_mem
    (trace : Definition510CreationTrace base G schedule target)
    (overlap : Definition510PossibleOverlap base)
    (hmem : overlap ∈ G) :
    ∃! atom : target.data.incidence.OAtom,
      (trace.canonicalTargetOAtomEquivSet atom).1 = overlap := by
  let selected : {value : Definition510PossibleOverlap base // value ∈ G} :=
    ⟨overlap, hmem⟩
  let atom := trace.canonicalTargetOAtomEquivSet.symm selected
  refine ⟨atom, ?_, ?_⟩
  · change (trace.canonicalTargetOAtomEquivSet atom).1 = overlap
    rw [show trace.canonicalTargetOAtomEquivSet atom = selected by
      exact trace.canonicalTargetOAtomEquivSet.apply_symm_apply selected]
  · intro other hother
    apply trace.canonicalTargetOAtomEquivSet.injective
    apply Subtype.ext
    exact hother.trans (by
      change overlap = (trace.canonicalTargetOAtomEquivSet atom).1
      rw [show trace.canonicalTargetOAtomEquivSet atom = selected by
        exact trace.canonicalTargetOAtomEquivSet.apply_symm_apply selected])

/-! ## Abstract selected-edge reconstruction across target isomorphisms -/

/-- Two certified traces whose final targets are physically isomorphic have
canonically equivalent selected-overlap subtypes.  The equivalence is routed
through the exact final O-atom carriers.

This is the strongest unconditional target-level comparison currently
available: without a base normal-form theorem it does not extend to all
possible overlaps and does not identify their source edge endpoints. -/
def selectedOverlapEquivOfTargetIso
    {N₁ ell₁ N₂ ell₂ : ℕ}
    {base₁ : Definition55FullOneLayerCMolecule N₁ ell₁}
    {base₂ : Definition55FullOneLayerCMolecule N₂ ell₂}
    {G₁ : Finset (Definition510PossibleOverlap base₁)}
    {G₂ : Finset (Definition510PossibleOverlap base₂)}
    {schedule₁ : Definition510OverlapSchedule base₁ G₁}
    {schedule₂ : Definition510OverlapSchedule base₂ G₂}
    {target₁ target₂ : LabeledMolecule}
    (first : Definition510CreationTrace base₁ G₁ schedule₁ target₁)
    (second : Definition510CreationTrace base₂ G₂ schedule₂ target₂)
    (targetIso : PhysicalLabeledMoleculeIso target₁ target₂) :
    {overlap : Definition510PossibleOverlap base₁ // overlap ∈ G₁} ≃
      {overlap : Definition510PossibleOverlap base₂ // overlap ∈ G₂} :=
  first.canonicalTargetOAtomEquivSet.symm |>.trans
    (targetIso.dataIso.incidenceIso.oAtomEquiv.trans
      second.canonicalTargetOAtomEquivSet)

/-- The abstract selected-edge equivalence commutes with the target O-atom
renaming and both canonical trace reconstructions. -/
@[simp]
theorem selectedOverlapEquivOfTargetIso_apply_targetOAtom
    {N₁ ell₁ N₂ ell₂ : ℕ}
    {base₁ : Definition55FullOneLayerCMolecule N₁ ell₁}
    {base₂ : Definition55FullOneLayerCMolecule N₂ ell₂}
    {G₁ : Finset (Definition510PossibleOverlap base₁)}
    {G₂ : Finset (Definition510PossibleOverlap base₂)}
    {schedule₁ : Definition510OverlapSchedule base₁ G₁}
    {schedule₂ : Definition510OverlapSchedule base₂ G₂}
    {target₁ target₂ : LabeledMolecule}
    (first : Definition510CreationTrace base₁ G₁ schedule₁ target₁)
    (second : Definition510CreationTrace base₂ G₂ schedule₂ target₂)
    (targetIso : PhysicalLabeledMoleculeIso target₁ target₂)
    (atom : target₁.data.incidence.OAtom) :
    selectedOverlapEquivOfTargetIso first second targetIso
        (first.canonicalTargetOAtomEquivSet atom) =
      second.canonicalTargetOAtomEquivSet
        (targetIso.dataIso.incidenceIso.oAtomEquiv atom) := by
  simp [selectedOverlapEquivOfTargetIso]

/-- In particular, physically isomorphic realized targets force the two
scheduled possible-overlap sets to have the same number of literal edge
identities, even when their bases have not yet been reconstructed.  When
the traces arise from equation-(5.25) source representatives, these sets
are the selected Penrose forests. -/
theorem selectedOverlapSet_card_eq_of_targetIso
    {N₁ ell₁ N₂ ell₂ : ℕ}
    {base₁ : Definition55FullOneLayerCMolecule N₁ ell₁}
    {base₂ : Definition55FullOneLayerCMolecule N₂ ell₂}
    {G₁ : Finset (Definition510PossibleOverlap base₁)}
    {G₂ : Finset (Definition510PossibleOverlap base₂)}
    {schedule₁ : Definition510OverlapSchedule base₁ G₁}
    {schedule₂ : Definition510OverlapSchedule base₂ G₂}
    {target₁ target₂ : LabeledMolecule}
    (first : Definition510CreationTrace base₁ G₁ schedule₁ target₁)
    (second : Definition510CreationTrace base₂ G₂ schedule₂ target₂)
    (targetIso : PhysicalLabeledMoleculeIso target₁ target₂) :
    G₁.card = G₂.card := by
  rw [← first.card_targetOAtom_eq_card,
    ← second.card_targetOAtom_eq_card]
  exact Fintype.card_congr targetIso.dataIso.incidenceIso.oAtomEquiv

end Definition510CreationTrace

/-! ## Exact factorization of the remaining uniqueness obligation -/

/-- The deletion-normal-form part of physical equation-(5.25) uniqueness.

Among valid source presentations, physical equivalence of the final created
targets must determine the original full C-molecule up to a physical
label-preserving isomorphism.  The imported trace-induced all-O deletions show
why this is the required normal-form statement, but the current deletion
library does not prove it independently of the chosen trace. -/
def Definition510Equation525PhysicalBaseNormalFormCriterion
    (N ell s : ℕ) (parameters : Definition57Parameters)
    (s_le_N : s ≤ N) : Prop :=
  ∀ first second : Definition510Equation525PhysicalSourceRepresentative
      N ell s parameters s_le_N,
    PhysicalLabeledMoleculeEquivalent
        (definition510Equation525PhysicalForget first).1
        (definition510Equation525PhysicalForget second).1 →
      PhysicalLabeledMoleculeEquivalent
        (definition510BaseLabeledMolecule
          (definition510Equation525PhysicalUnderlyingBase first.1))
        (definition510BaseLabeledMolecule
          (definition510Equation525PhysicalUnderlyingBase second.1))

/-- Once the base normal form is known, this is the exact residual
coherence obligation: target and base equivalence must recover the selected
overlap forest, its physical order, and the creation-witness transport
stored by the strict source relation. -/
def Definition510Equation525PhysicalSourceCoherenceCriterion
    (N ell s : ℕ) (parameters : Definition57Parameters)
    (s_le_N : s ≤ N) : Prop :=
  ∀ first second : Definition510Equation525PhysicalSourceRepresentative
      N ell s parameters s_le_N,
    PhysicalLabeledMoleculeEquivalent
        (definition510Equation525PhysicalForget first).1
        (definition510Equation525PhysicalForget second).1 →
      PhysicalLabeledMoleculeEquivalent
          (definition510BaseLabeledMolecule
            (definition510Equation525PhysicalUnderlyingBase first.1))
          (definition510BaseLabeledMolecule
            (definition510Equation525PhysicalUnderlyingBase second.1)) →
        Definition510Equation525PhysicalSourceEquivalent first second

/-- Full raw uniqueness necessarily contains deletion-normal-form
uniqueness of the physical base. -/
theorem
    definition510Equation525PhysicalRawUniquenessCriterion_implies_baseNormalForm
    {N ell s : ℕ} {parameters : Definition57Parameters}
    {s_le_N : s ≤ N}
    (criterion : Definition510Equation525PhysicalRawUniquenessCriterion
      N ell s parameters s_le_N) :
    Definition510Equation525PhysicalBaseNormalFormCriterion
      N ell s parameters s_le_N := by
  intro first second targetsEquivalent
  rcases criterion first second targetsEquivalent with ⟨sourceIso⟩
  exact ⟨sourceIso.baseIso⟩

/-- Full raw uniqueness also supplies the residual source-coherence
criterion after forgetting the redundant base-equivalence premise. -/
theorem
    definition510Equation525PhysicalRawUniquenessCriterion_implies_sourceCoherence
    {N ell s : ℕ} {parameters : Definition57Parameters}
    {s_le_N : s ≤ N}
    (criterion : Definition510Equation525PhysicalRawUniquenessCriterion
      N ell s parameters s_le_N) :
    Definition510Equation525PhysicalSourceCoherenceCriterion
      N ell s parameters s_le_N := by
  intro first second targetsEquivalent _basesEquivalent
  exact criterion first second targetsEquivalent

/-- Conversely, base-normal-form uniqueness and the residual coherence
criterion together recover the exact raw uniqueness criterion. -/
theorem
    definition510Equation525PhysicalRawUniquenessCriterion_of_baseNormalForm_and_sourceCoherence
    {N ell s : ℕ} {parameters : Definition57Parameters}
    {s_le_N : s ≤ N}
    (baseNormalForm :
      Definition510Equation525PhysicalBaseNormalFormCriterion
        N ell s parameters s_le_N)
    (sourceCoherence :
      Definition510Equation525PhysicalSourceCoherenceCriterion
        N ell s parameters s_le_N) :
    Definition510Equation525PhysicalRawUniquenessCriterion
      N ell s parameters s_le_N := by
  intro first second targetsEquivalent
  exact sourceCoherence first second targetsEquivalent
    (baseNormalForm first second targetsEquivalent)

/-- Exact logical decomposition of the remaining physical equation-(5.25)
injectivity gap into deletion-normal-form uniqueness and source coherence.
Neither conjunct is asserted unconditionally. -/
theorem
    definition510Equation525PhysicalRawUniquenessCriterion_iff_baseNormalForm_and_sourceCoherence
    {N ell s : ℕ} {parameters : Definition57Parameters}
    {s_le_N : s ≤ N} :
    Definition510Equation525PhysicalRawUniquenessCriterion
        N ell s parameters s_le_N ↔
      Definition510Equation525PhysicalBaseNormalFormCriterion
          N ell s parameters s_le_N ∧
        Definition510Equation525PhysicalSourceCoherenceCriterion
          N ell s parameters s_le_N := by
  constructor
  · intro criterion
    exact
      ⟨definition510Equation525PhysicalRawUniquenessCriterion_implies_baseNormalForm
          criterion,
        definition510Equation525PhysicalRawUniquenessCriterion_implies_sourceCoherence
          criterion⟩
  · rintro ⟨baseNormalForm, sourceCoherence⟩
    exact
      definition510Equation525PhysicalRawUniquenessCriterion_of_baseNormalForm_and_sourceCoherence
        baseNormalForm sourceCoherence

end

end Boltzmann.HardSphere
