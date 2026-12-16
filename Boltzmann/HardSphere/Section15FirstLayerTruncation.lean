module

public import Boltzmann.HardSphere.Section15FirstBadTruncationTopClause
public import Boltzmann.HardSphere.ExactDefinition57Definition320Bridge
public import Boltzmann.Molecule.Section15ExactTruncationRootFiber

/-!
# Complete first-layer truncation representatives from the actual bad history

Source: Definition 3.20(4) and the including-event construction (5.96)--(5.97).
At the genuine first layer the lower-layer clauses have no indices, but the
complete raw-line lifespan and initial-link forest obligations still remain.
They are proved here for the SAME actual root-padded collision component.
The quotient constructor lies in the corrected exact root fiber H and keeps
the original representative; no global molecular enumeration is used.

The actual bad-history theorem selects its index from the supplied E history,
not from an AE assertion about arbitrary trajectories. This closes the
first-layer REPRESENTATIVE construction only. Multi-layer splicing and the
physical majorant (3.20) are separate obligations.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere
noncomputable section
open Classical Boltzmann.Molecule MoleculeData
open scoped NNReal

theorem section15FirstLayer_exactTruncation_of_topClause
    (parameters : Definition320Parameters) (first : parameters.ell = 1)
    (M : LabeledMolecule) (lower : M.data.layers.bounds.ellLo = 1)
    (upper : M.data.layers.bounds.ellHi = 1)
    (noLinks : M.data.incidence.linkCount = 0)
    (top : Definition320TruncationTopClause parameters M.data M.wellFormed) :
    ExactIsFTruncationErrorRepresentative parameters M := by
  have noLower (layer : AtomLayer M.data.layers.bounds) : ¬ layer.1 < parameters.ell := by
    have bound := (Finset.mem_Icc.mp layer.2).1
    omega
  exact ⟨lower, upper.trans first.symm,
    M.data.layers.allParticleLinesHaveNonemptyLifespan_of_ellLo_eq_ellHi
      (lower.trans upper.symm),
    fun layer before => (noLower layer before).elim,
    fun layer before => (noLower layer before).elim,
    fun layer before => (noLower layer before).elim,
    bottomInitialLinkGraphIsForest_of_linkCount_eq_zero M noLinks,
    fun layer before => (noLower layer before).elim, top⟩

theorem section15RootPadding_firstLayer_exactTruncation
    (parameters : Definition320Parameters) (first : parameters.ell = 1)
    (M : LabeledMolecule) (H : Finset ℕ) (noLinks : M.data.incidence.linkCount = 0)
    (top : Definition320TruncationTopClause parameters
      (section15RootPadding M parameters.ell H noLinks).data
      (section15RootPadding M parameters.ell H noLinks).wellFormed) :
    ExactIsFTruncationErrorRepresentative parameters
      (section15RootPadding M parameters.ell H noLinks) := by
  apply section15FirstLayer_exactTruncation_of_topClause parameters first _
  · exact first
  · exact first
  · exact (section15RootPadding_raw_counts M parameters.ell H noLinks).2.2
  · exact top

def section15RootPadding_firstLayer_exactRootFiber
    (parameters : Definition320Parameters) (first : parameters.ell = 1)
    (M : LabeledMolecule) (H : Finset ℕ) (noLinks : M.data.incidence.linkCount = 0)
    (top : Definition320TruncationTopClause parameters
      (section15RootPadding M parameters.ell H noLinks).data
      (section15RootPadding M parameters.ell H noLinks).wellFormed) :
    Section15ExactTruncationRootFiber parameters H :=
  ⟨Quotient.mk _ ⟨section15RootPadding M parameters.ell H noLinks,
      section15RootPadding_firstLayer_exactTruncation parameters first M H noLinks top⟩,
    section15RootPadding_rootLabelSet M parameters.ell H noLinks⟩

theorem section15ExtendedHistory_firstLayer_bad_exactTruncation
    {d N : ℕ} {epsilon : ℝ} {initial : Configuration d N} {query : ℝ≥0}
    (certificate : ExtendedDynamicsCertificate epsilon initial)
    (regular : RegularTrajectoryOn epsilon certificate.trajectory query)
    (tau : PositiveLayerWidth) (localBound : query ≤ tau.1)
    (parameters : Definition320Parameters) (first : parameters.ell = 1)
    (lambdaPositive : 1 ≤ parameters.clusterCap parameters.ell)
    (gammaPositive : 1 ≤ parameters.recollisionCap)
    (s : ℕ) (rootBound : s ≤ parameters.clusterCap parameters.ell)
    (bad : ¬ (orderedPhysicalCollisionWordGraph regular.strictPastCollisionOrderedPairs).Section15ComponentCaps
      (parameters.clusterCap parameters.ell) parameters.recollisionCap) :
    ∃ index : Fin regular.strictPastCollisionCount,
      let component := regular.section15FirstBadRootComponent tau localBound index
      let padded := section15RootPadding component parameters.ell (paperParticleLabelSet s)
        (regular.section15FirstBadRootComponent_noLinks tau localBound index)
      (∀ earlier ≤ index.val, (orderedPhysicalCollisionWordGraph
        (regular.strictPastCollisionOrderedPairs.take earlier)).Section15ComponentCaps
          (parameters.clusterCap parameters.ell) parameters.recollisionCap) ∧
      ExactIsFTruncationErrorRepresentative parameters padded ∧
      padded.labels.rootLabelSet padded.data.layers = paperParticleLabelSet s := by
  obtain ⟨index, prior, top, roots⟩ :=
    section15ExtendedHistory_first_bad_truncationTopClause certificate regular tau localBound
      parameters lambdaPositive gammaPositive s rootBound bad
  exact ⟨index, prior,
    section15RootPadding_firstLayer_exactTruncation parameters first _ _ _ top, roots⟩

end
end Boltzmann.HardSphere
