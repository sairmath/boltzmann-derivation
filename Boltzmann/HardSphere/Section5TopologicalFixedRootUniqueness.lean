module

public import Boltzmann.HardSphere.Section5TopologicalRerooting
public import Boltzmann.HardSphere.Section5TopologicalPhysicalUniqueness
public import Boltzmann.HardSphere.SingleLayerRerootingRecovery

/-!
# Actual body-event uniqueness with any one fixed external root set

Reroot both actual witnesses to the complete physical set and reuse the
already proved normalized C-reduction uniqueness. Actual physical-label
preservation transports any prescribed common root marking back; existing
single-layer recovery restores the original full molecule data. No new
incidence comparison, canonical trajectory or source quotient is introduced.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Section5ActualAE.Topological
open Classical MeasureTheory Boltzmann.Molecule
open scoped NNReal
noncomputable section

/-- A complete physical presentation map transports the SAME prescribed
external root set. The finish-layer equation follows from its actual label
law and original layer bounds, not an assumed root-marker compatibility. -/
def physicalIso_reroot {first second : LabeledMolecule}
    (iso : PhysicalLabeledMoleculeIso first second) (roots : Finset ℕ) :
    PhysicalLabeledMoleculeIso (definition57RerootLabeledMolecule first roots)
      (definition57RerootLabeledMolecule second roots) where
  dataIso :=
    { incidenceIso := iso.dataIso.incidenceIso
      bounds_eq := iso.dataIso.bounds_eq
      atomLayer_map := iso.dataIso.atomLayer_map
      startLayer_map := iso.dataIso.startLayer_map
      finishLayer_map := by
        intro line
        change FinishLayer.exactCode (if second.labels (iso.dataIso.incidenceIso.lineEquiv line) ∈ roots
          then .rootSentinel else .physical second.data.layers.bounds.top) =
            FinishLayer.exactCode (if first.labels line ∈ roots
              then .rootSentinel else .physical first.data.layers.bounds.top)
        rw [iso.label_map]
        split_ifs
        · rfl
        · exact congrArg (fun bounds : LayerBounds => some bounds.ellHi) iso.dataIso.bounds_eq.symm
      linkEnds_map := iso.dataIso.linkEnds_map }
  label_map := iso.label_map

/-- Two actual free-ended C-molecules with the SAME fixed external root
set and full physical particle set are isomorphic preserving EVERY physical
label. This reuses the existing all-root incidence uniqueness theorem. -/
theorem actualTopologicalMoleculeEvent_fixedRoots_unique
    {d N ell : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (Lambda Gamma : ℕ) (tau : ℝ≥0)
    (first second : Definition55FullOneLayerCMolecule N ell)
    (firstFull : first.1.data.IsFull) (secondFull : second.1.data.IsFull)
    (firstNoLinks : first.1.data.incidence.linkCount = 0)
    (secondNoLinks : second.1.data.incidence.linkCount = 0)
    (sameRoots : (definition510BaseLabeledMolecule first).labels.rootLabelSet first.1.data.layers =
      (definition510BaseLabeledMolecule second).labels.rootLabelSet second.1.data.layers)
    {initial : Definition51FullConfiguration d N}
    (firstEvent : actualTopologicalMoleculeEvent hd positive Lambda Gamma tau first.1 initial)
    (secondEvent : actualTopologicalMoleculeEvent hd positive Lambda Gamma tau second.1 initial) :
    Nonempty (PhysicalLabeledMoleculeIso (definition510BaseLabeledMolecule first)
      (definition510BaseLabeledMolecule second)) := by
  let firstAll := rerootFullC first (Finset.Icc 1 N)
  let secondAll := rerootFullC second (Finset.Icc 1 N)
  have firstRoots (line : firstAll.1.data.incidence.Line) : firstAll.1.data.layers.IsRootLine line :=
    (definition57RerootLayerData_isRootLine_iff _ _ _).mpr (first.1.particleLabel line).2
  have secondRoots (line : secondAll.1.data.incidence.Line) : secondAll.1.data.layers.IsRootLine line :=
    (definition57RerootLayerData_isRootLine_iff _ _ _).mpr (second.1.particleLabel line).2
  obtain ⟨iso, labels⟩ := actualTopologicalMoleculeEvent_normalized_unique hd positive Lambda Gamma tau
    (first := firstAll.1) (second := secondAll.1) (first.2.trans second.2.symm)
    firstFull secondFull firstNoLinks secondNoLinks firstRoots secondRoots
    ((actualTopologicalMoleculeEvent_rerootFullC_iff hd positive Lambda Gamma tau first _ initial).mpr firstEvent)
    ((actualTopologicalMoleculeEvent_rerootFullC_iff hd positive Lambda Gamma tau second _ initial).mpr secondEvent)
  let allIso : PhysicalLabeledMoleculeIso (definition510BaseLabeledMolecule firstAll)
      (definition510BaseLabeledMolecule secondAll) :=
    ⟨iso, fun line => congrArg Subtype.val (labels line)⟩
  let roots := (definition510BaseLabeledMolecule first).labels.rootLabelSet first.1.data.layers
  let firstRecovery := definition57PhysicalLabeledMoleculeIsoRerootOfSingleLayer
    (definition510BaseLabeledMolecule first) ⟨first.1.lowestLayer_eq, first.1.highestLayer_eq⟩ roots rfl
  let secondRecovery := definition57PhysicalLabeledMoleculeIsoRerootOfSingleLayer
    (definition510BaseLabeledMolecule second) ⟨second.1.lowestLayer_eq, second.1.highestLayer_eq⟩ roots sameRoots
  exact ⟨firstRecovery.trans ((physicalIso_reroot allIso roots).trans secondRecovery.symm)⟩

/-- The actual bounded representative with a specified root set is unique
up to the complete physical presentation relation. ONE original input
conull set works before all positive layers and all prescribed root sets.
No new quotient, root marking sum or nonroot averaging is inserted. -/
theorem ae_exists_unique_physical_withRoots
    {d N : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (Lambda Gamma : ℕ) (capPositive : 1 ≤ Lambda) (tau : PositiveLayerWidth) :
    ∀ᵐ initial : Definition51FullConfiguration d N ∂volume,
      ∀ (ell : ℕ), 1 ≤ ell → ∀ roots : Finset ℕ, roots ⊆ Finset.Icc 1 N →
        ∃ M : Definition55BoundedFullPhysicalOneLayerCMolecule N ell Lambda Gamma,
          M.1.1.1.data.IsFull ∧
          (definition55BoundedFullPhysicalOneLayerCMoleculeLabeled M).labels.rootLabelSet
            M.1.1.1.data.layers = roots ∧
          actualTopologicalMoleculeEvent hd positive Lambda Gamma tau.1 M.1.1.1 initial ∧
          ∀ other : Definition55BoundedFullPhysicalOneLayerCMolecule N ell Lambda Gamma,
            other.1.1.1.data.IsFull →
            (definition55BoundedFullPhysicalOneLayerCMoleculeLabeled other).labels.rootLabelSet
              other.1.1.1.data.layers = roots →
            actualTopologicalMoleculeEvent hd positive Lambda Gamma tau.1 other.1.1.1 initial →
            Nonempty (PhysicalLabeledMoleculeIso
              (definition55BoundedFullPhysicalOneLayerCMoleculeLabeled M)
              (definition55BoundedFullPhysicalOneLayerCMoleculeLabeled other)) := by
  filter_upwards [ae_exists_boundedPhysical_withRoots (N := N)
    hd positive Lambda Gamma capPositive tau] with initial existsM
  intro ell ellPositive roots included
  obtain ⟨M, full, rootSet, event⟩ := existsM ell ellPositive roots included
  refine ⟨M, full, rootSet, event, ?_⟩
  intro other otherFull otherRoots otherEvent
  exact actualTopologicalMoleculeEvent_fixedRoots_unique hd positive Lambda Gamma tau.1
    M.1.toFullOneLayerCMolecule other.1.toFullOneLayerCMolecule full otherFull
    M.1.1.2 other.1.1.2 (rootSet.trans otherRoots.symm) event otherEvent

end
end Boltzmann.HardSphere.Section5ActualAE.Topological
