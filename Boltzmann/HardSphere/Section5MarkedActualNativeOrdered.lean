module

public import Boltzmann.HardSphere.Section5MarkedActualOrderedNaturality
public import Boltzmann.HardSphere.Section5MarkedActualRootMembership
public import Boltzmann.HardSphere.Section5MarkedActualNativeLocal
public import Boltzmann.HardSphere.Section5PaperNativeDataIso
public import Boltzmann.HardSphere.Section5NativeOwnedPairDataIso

/-!
# Complete actual marked native operators under ordered data maps

The actual component's complete deletion reads its C-base native coordinates
by a volume-preserving permutation. Pointwise input locality reads every
original AL-prime factor in those coordinates, where the existing native
owned-pair theorem applies. The component's root membership is intrinsic;
only its full line order is required in addition to the data isomorphism.

The full sign, PAPER and AL-prime weight then passes through the existing
raw-operator covariance on one output conull set before all densities.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Section5ActualAE.Topological

open Classical MeasureTheory Boltzmann.Molecule
open Definition317ActualGeometricDynamics
open scoped NNReal BigOperators

noncomputable section

local instance markedNativeOrderedComplementFintype {N : ℕ} (lambda : Definition51ParticleSubset N) :
    Fintype (Definition51ComplementLabel lambda) := Subtype.fintype _

private theorem native_line_square
    {d : ℕ} {source target sourceBase targetBase : MoleculeData}
    (mixed : MoleculeDataIso source target) (base : MoleculeDataIso sourceBase targetBase)
    (sourceLines : source.incidence.Line ≃ sourceBase.incidence.Line)
    (targetLines : target.incidence.Line ≃ targetBase.incidence.Line)
    (square : ∀ line, base.incidenceIso.lineEquiv (sourceLines line) =
      targetLines (mixed.incidenceIso.lineEquiv line))
    (native : Configuration d target.incidence.lineCount) :
    (fun index : Fin sourceBase.incidence.lineCount =>
      mixed.configurationEquiv d native (sourceLines.symm (Identity.equivFin.symm index)).val) =
      base.configurationEquiv d
        (fun index => native (targetLines.symm (Identity.equivFin.symm index)).val) := by
  funext index
  change native (mixed.incidenceIso.lineEquiv (sourceLines.symm (Identity.equivFin.symm index))).val =
    native (targetLines.symm (base.incidenceIso.lineEquiv (Identity.equivFin.symm index))).val
  apply congrArg native
  apply congrArg (fun line : target.incidence.Line => line.val)
  apply targetLines.injective
  rw [Equiv.apply_symm_apply, ← square, Equiv.apply_symm_apply]

section OneComponent

variable {N ell s : ℕ} {parameters : Definition57Parameters} {fits : s ≤ N}
  (split : Definition510Equation525526PhysicalSplitBoundary N ell s parameters fits)
  (small : (definition510RootedTruncatedPenroseData (retainedBaseOriginal split) fits).AllRootComponentsSmall
    parameters.Lambda split.source.2.1.1)
  (Hprev : Finset ℕ)
  (roots : Definition510Equation525PhysicalSourceHasPaperRoots split.source)
  (part : Option (Definition514SingleRoot ((canonicalSourceSplit split).retainedOwnerMolecule small) Hprev))

private abbrev localM := definition514ActualComponentOneLayerMolecule
  ((canonicalSourceSplit split).retainedOwnerMolecule small) Hprev part
private abbrev baseM := restrictedCBaseOneLayer (retainedBaseOriginal split)
  (markedActualBaseRegion (canonicalSourceSplit split) small Hprev part)
private abbrev baseDeletion := restrictedCBaseDeletion (retainedBaseOriginal split)
  (markedActualBaseRegion (canonicalSourceSplit split) small Hprev part)
private abbrev baseBounds := restrictedActual_labelBounds (originalCBaseOneLayer (retainedBaseOriginal split))
  (markedActualBaseRegion (canonicalSourceSplit split) small Hprev part)
  (definition510CreationTrace_labelBounds (originalCBaseOneLayer (retainedBaseOriginal split))
    (originalCBaseEmptyTrace (retainedBaseOriginal split)))
private abbrev localIndex := definition57ExactPaperOAtomIndexing_of_forest (localM split small Hprev part)
  ((definition514ActualComponentRestriction ((canonicalSourceSplit split).retainedOwnerMolecule small) Hprev part).deletedClusterGraph_isForest_of_source
    ((canonicalSourceSplit split).retainedOwnerMolecule small).2.1.2.2.2.2.2)

private def baseLineEquiv : (localM split small Hprev part).molecule.data.incidence.Line ≃
    (baseM split small Hprev part).molecule.data.incidence.Line :=
  (markedActualDeletion split small Hprev roots part).deletion.lineEquiv.trans
    (markedActualTerminalPhysicalIso split small Hprev roots part).dataIso.incidenceIso.lineEquiv

private theorem base_label (line : (localM split small Hprev part).molecule.data.incidence.Line) :
    (baseM split small Hprev part).molecule.labels (baseLineEquiv split small Hprev roots part line) =
      (localM split small Hprev part).molecule.labels line := by
  exact ((markedActualTerminalPhysicalIso split small Hprev roots part).label_map
    ((markedActualDeletion split small Hprev roots part).deletion.lineEquiv line)).trans
      (AllODeletion.physicalLabeledTarget_label_map (localM split small Hprev part).molecule
        (markedActualDeletion split small Hprev roots part).deletion line)

private def baseReadEquiv : Fin (baseM split small Hprev part).molecule.data.incidence.lineCount ≃
    Fin (localM split small Hprev part).molecule.data.incidence.lineCount :=
  Identity.equivFin.symm.trans ((baseLineEquiv split small Hprev roots part).symm.trans Identity.equivFin)

private def baseNative {d : ℕ}
    (native : Configuration d (localM split small Hprev part).molecule.data.incidence.lineCount) :
    Configuration d (baseM split small Hprev part).molecule.data.incidence.lineCount :=
  fun index => native (baseReadEquiv split small Hprev roots part index)

private theorem baseNative_preserving (d : ℕ) :
    MeasurePreserving (baseNative split small Hprev roots part (d := d)) volume volume := by
  convert volume_measurePreserving_piCongrLeft
    (fun _ : Fin (baseM split small Hprev part).molecule.data.incidence.lineCount => PhasePoint d)
    (baseReadEquiv split small Hprev roots part).symm using 1
  funext native particle
  simpa only [baseNative, Equiv.symm_apply_apply] using
    (MeasurableEquiv.piCongrLeft_apply_apply (baseReadEquiv split small Hprev roots part).symm
      (β := fun _ : Fin (baseM split small Hprev part).molecule.data.incidence.lineCount => PhasePoint d)
      native (baseReadEquiv split small Hprev roots part particle)).symm

private theorem baseNative_read {d : ℕ} (initial : Definition51FullConfiguration d N) :
    canonicalPhysicalInput (baseM split small Hprev part) (baseBounds split small Hprev part) initial =
      baseNative split small Hprev roots part
        (canonicalPhysicalInput (localM split small Hprev part)
          (markedActualComponentBounds split small Hprev roots part) initial) := by
  funext index
  change initial ⟨(baseM split small Hprev part).molecule.labels (Identity.equivFin.symm index), _⟩ =
    initial ⟨(localM split small Hprev part).molecule.labels
      ((baseLineEquiv split small Hprev roots part).symm (Identity.equivFin.symm index)), _⟩
  apply congrArg initial
  apply Subtype.ext
  simpa only [Equiv.apply_symm_apply] using
    base_label split small Hprev roots part
      ((baseLineEquiv split small Hprev roots part).symm (Identity.equivFin.symm index))

variable {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)

private def baseNativeAllowed
    (native : Configuration d (baseM split small Hprev part).molecule.data.incidence.lineCount) : ℝ :=
  markedActualAllowedMultiplier (canonicalSourceSplit split) small Hprev hd positive tau.1
    ((canonicalProductCoordinates (baseM split small Hprev part) (baseBounds split small Hprev part) d).symm
      (native, 0)) part

private theorem baseNativeAllowed_readback (initial : Definition51FullConfiguration d N) :
    baseNativeAllowed split small Hprev part hd positive tau
        (canonicalPhysicalInput (baseM split small Hprev part) (baseBounds split small Hprev part) initial) =
      markedActualAllowedMultiplier (canonicalSourceSplit split) small Hprev hd positive tau.1 initial part := by
  let B := baseM split small Hprev part
  let bounds := baseBounds split small Hprev part
  let chart := canonicalProductCoordinates B bounds d
  have read : canonicalPhysicalInput B bounds
      (chart.symm (canonicalPhysicalInput B bounds initial, 0)) = canonicalPhysicalInput B bounds initial :=
    (canonicalProductCoordinates_fst B bounds _).symm.trans (congrArg Prod.fst (chart.apply_symm_apply _))
  have phases : ∀ label : Definition46ParticleLabel N, label.1 ∈ B.molecule.labels.labelSet →
      chart.symm (canonicalPhysicalInput B bounds initial, 0) label = initial label := by
    intro label member
    obtain ⟨line, equal⟩ := (B.molecule.labels.mem_labelSet _).mp member
    have labelEq : (⟨B.molecule.labels line, bounds line⟩ : Definition46ParticleLabel N) = label := Subtype.ext equal
    rw [← labelEq, ← canonicalPhysicalInput_line B bounds
      (chart.symm (canonicalPhysicalInput B bounds initial, 0)) line,
      read, canonicalPhysicalInput_line]
  unfold baseNativeAllowed markedActualAllowedMultiplier
  apply Finset.prod_congr rfl
  intro overlap _
  exact congrArg (fun event : Prop => (1 : ℝ) - definition57PropositionIndicator event)
    (propext (owned_interaction_local B _ hd positive parameters.Lambda parameters.Gamma tau.1 phases _ _))

private def nativeAllowed
    (native : Configuration d (localM split small Hprev part).molecule.data.incidence.lineCount) : ℝ :=
  baseNativeAllowed split small Hprev part hd positive tau (baseNative split small Hprev roots part native)

private theorem weight_factors
    (native : Configuration d (localM split small Hprev part).molecule.data.incidence.lineCount) :
    markedActualNativeLocalWeight split small Hprev roots hd positive tau part native =
      overlapAtomSign (localM split small Hprev part).molecule.data *
        canonicalNativePaperWeight (localM split small Hprev part)
          (markedActualDeletion split small Hprev roots part) (markedActualComponentBounds split small Hprev roots part)
          hd positive parameters.Lambda parameters.Gamma tau (localIndex split small Hprev part) native *
        nativeAllowed split small Hprev roots part hd positive tau native := by
  let chart := canonicalProductCoordinates (localM split small Hprev part)
    (markedActualComponentBounds split small Hprev roots part) d
  let point := chart.symm (native, 0)
  have read : canonicalPhysicalInput (localM split small Hprev part)
      (markedActualComponentBounds split small Hprev roots part) point = native :=
    (canonicalProductCoordinates_fst (localM split small Hprev part)
      (markedActualComponentBounds split small Hprev roots part) point).symm.trans
        (congrArg Prod.fst (chart.apply_symm_apply _))
  have allowed := baseNativeAllowed_readback split small Hprev part hd positive tau point
  rw [baseNative_read split small Hprev roots part point, read] at allowed
  have paper := canonicalNativePaperWeight_readback (localM split small Hprev part)
    (markedActualDeletion split small Hprev roots part) (markedActualComponentBounds split small Hprev roots part)
    hd positive parameters.Lambda parameters.Gamma tau (localIndex split small Hprev part) point
  rw [read] at paper
  exact congrArg₂ (fun paper allowed : ℝ =>
    overlapAtomSign (localM split small Hprev part).molecule.data * paper * allowed) paper.symm allowed.symm

end OneComponent

section Ordered

variable {N K ell s t : ℕ} {parameters : Definition57Parameters} {s_le_N : s ≤ N} {t_le_K : t ≤ K}
  {first : Definition510Equation525526PhysicalSplitBoundary N ell s parameters s_le_N}
  {second : Definition510Equation525526PhysicalSplitBoundary K ell t parameters t_le_K}
  (firstSmall : (definition510RootedTruncatedPenroseData (retainedBaseOriginal first) s_le_N).AllRootComponentsSmall
    parameters.Lambda first.source.2.1.1)
  (secondSmall : (definition510RootedTruncatedPenroseData (retainedBaseOriginal second) t_le_K).AllRootComponentsSmall
    parameters.Lambda second.source.2.1.1)
  (firstH secondH : Finset ℕ)
  (firstRoots : Definition510Equation525PhysicalSourceHasPaperRoots first.source)
  (secondRoots : Definition510Equation525PhysicalSourceHasPaperRoots second.source)
  (firstPart : Option (Definition514SingleRoot ((canonicalSourceSplit first).retainedOwnerMolecule firstSmall) firstH))
  (secondPart : Option (Definition514SingleRoot ((canonicalSourceSplit second).retainedOwnerMolecule secondSmall) secondH))
  (iso : MoleculeDataIso
    (definition514ActualComponentOneLayerMolecule
      ((canonicalSourceSplit first).retainedOwnerMolecule firstSmall) firstH firstPart).molecule.data
    (definition514ActualComponentOneLayerMolecule
      ((canonicalSourceSplit second).retainedOwnerMolecule secondSmall) secondH secondPart).molecule.data)

local notation "firstM" => localM first firstSmall firstH firstPart
local notation "secondM" => localM second secondSmall secondH secondPart
local notation "firstB" => baseM first firstSmall firstH firstPart
local notation "secondB" => baseM second secondSmall secondH secondPart
local notation "baseIso" => markedActualBaseDataIso
  firstSmall secondSmall firstH secondH firstRoots secondRoots firstPart secondPart iso

private theorem baseNative_natural {d : ℕ}
    (native : Configuration d (secondM).molecule.data.incidence.lineCount) :
    baseNative first firstSmall firstH firstRoots firstPart (iso.configurationEquiv d native) =
      (baseIso).configurationEquiv d (baseNative second secondSmall secondH secondRoots secondPart native) := by
  exact native_line_square iso baseIso
    (baseLineEquiv first firstSmall firstH firstRoots firstPart)
    (baseLineEquiv second secondSmall secondH secondRoots secondPart)
    (markedActualBaseDataIso_line firstSmall secondSmall firstH secondH firstRoots secondRoots
      firstPart secondPart iso) native

variable (order : ∀ firstLine secondLine : (localM first firstSmall firstH firstPart).molecule.data.incidence.Line,
    (localM second secondSmall secondH secondPart).molecule.labels (iso.incidenceIso.lineEquiv firstLine) <
        (localM second secondSmall secondH secondPart).molecule.labels (iso.incidenceIso.lineEquiv secondLine) ↔
      (localM first firstSmall firstH firstPart).molecule.labels firstLine <
        (localM first firstSmall firstH firstPart).molecule.labels secondLine)

local notation "rootMembership" => markedActualComponent_rootMembership_of_dataIso
  firstSmall secondSmall firstH secondH firstPart secondPart iso

variable {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)

include order in
private theorem ae_native_allowed :
    (fun native => nativeAllowed first firstSmall firstH firstRoots firstPart hd positive tau
      (iso.configurationEquiv d native)) =ᵐ[volume]
    nativeAllowed second secondSmall secondH secondRoots secondPart hd positive tau := by
  have pulled := (baseNative_preserving second secondSmall secondH secondRoots secondPart d).quasiMeasurePreserving.ae
    (ae_nativeOwnedPairInteraction_dataIso
      (baseDeletion first firstSmall firstH firstPart) (baseDeletion second secondSmall secondH secondPart)
      (baseBounds first firstSmall firstH firstPart) (baseBounds second secondSmall secondH secondPart)
      baseIso hd positive parameters.Lambda parameters.Gamma tau.1)
  filter_upwards [pulled] with native compared
  unfold nativeAllowed
  rw [baseNative_natural firstSmall secondSmall firstH secondH firstRoots secondRoots firstPart secondPart iso]
  unfold baseNativeAllowed markedActualAllowedMultiplier
  erw [← markedActualAllowedPrime_ordered_map firstSmall secondSmall firstH secondH firstRoots secondRoots
    firstPart secondPart iso order rootMembership, Finset.prod_map]
  apply Finset.prod_congr rfl
  intro overlap _
  exact congrArg (fun event : Prop => (1 : ℝ) - definition57PropositionIndicator event)
    (propext (compared overlap.1.1.1 overlap.1.1.2))

include order in
/-- Complete signed actual marked native weights are covariant under the
ordered data map, including different ambient sizes and root thresholds. -/
theorem ae_markedActualNativeLocalWeight_ordered :
    (fun native => markedActualNativeLocalWeight first firstSmall firstH firstRoots hd positive tau firstPart
      (iso.configurationEquiv d native)) =ᵐ[volume]
    markedActualNativeLocalWeight second secondSmall secondH secondRoots hd positive tau secondPart := by
  filter_upwards [ae_canonicalNativePaperWeight_dataIso
    (markedActualDeletion first firstSmall firstH firstRoots firstPart)
    (markedActualDeletion second secondSmall secondH secondRoots secondPart)
    (markedActualComponentBounds first firstSmall firstH firstRoots firstPart)
    (markedActualComponentBounds second secondSmall secondH secondRoots secondPart)
    iso hd positive parameters.Lambda parameters.Gamma tau
    (localIndex first firstSmall firstH firstPart) (localIndex second secondSmall secondH secondPart),
    ae_native_allowed firstSmall secondSmall firstH secondH firstRoots secondRoots firstPart secondPart iso order hd positive tau]
    with native paper allowed
  rw [weight_factors first firstSmall firstH firstRoots firstPart hd positive tau,
    weight_factors second secondSmall secondH secondRoots secondPart hd positive tau,
    overlapAtomSign_eq_of_moleculeDataIso iso, paper, allowed]

include order in
/-- One actual output conull set carries the complete signed operator
identity for every real density, with no extra AL-prime or root-map premise. -/
theorem ae_markedActualNativeLocalOperator_ordered :
    ∀ᵐ output : Configuration d (secondM).molecule.data.incidence.lineCount ∂volume,
      ∀ density : Configuration d (firstM).molecule.data.incidence.lineCount → ℝ,
        markedActualNativeLocalOperator first firstSmall firstH firstRoots hd positive tau firstPart density
            (iso.configurationEquiv d output) =
          markedActualNativeLocalOperator second secondSmall secondH secondRoots hd positive tau secondPart
            (fun initial => density (iso.configurationEquiv d initial)) output := by
  let firstWeight := fun initial => markedActualNativeLocalWeight first firstSmall firstH firstRoots hd positive tau firstPart
    (iso.configurationEquiv d initial)
  let secondWeight := markedActualNativeLocalWeight second secondSmall secondH secondRoots hd positive tau secondPart
  let flow := fun initial => geometricTrajectory (markedActualDeletion second secondSmall secondH secondRoots secondPart)
    Identity.equivFin hd positive tau initial tau.1
  have weights : firstWeight =ᵐ[volume] secondWeight :=
    ae_markedActualNativeLocalWeight_ordered firstSmall secondSmall firstH secondH firstRoots secondRoots
      firstPart secondPart iso order hd positive tau
  have badNull : volume (flow '' {initial | firstWeight initial ≠ secondWeight initial}) = 0 :=
    volume_image_alexanderModifiedFlow_of_null hd positive
      (allOGeometricGoverning (markedActualDeletion second secondSmall secondH secondRoots secondPart) Identity.equivFin tau)
      tau.1 (ae_iff.mp weights)
  filter_upwards [ae_nativeGeometricRawOperator_iso iso
    (markedActualDeletion first firstSmall firstH firstRoots firstPart)
    (markedActualDeletion second secondSmall secondH secondRoots secondPart) hd positive tau,
    measure_eq_zero_iff_ae_notMem.mp badNull] with output raw avoids
  intro density
  simp only [markedActualNativeLocalOperator, LinearMap.coe_mk, AddHom.coe_mk]
  refine (raw _).trans ?_
  apply tsum_congr
  intro initial
  have equal : firstWeight initial.1 = secondWeight initial.1 := by
    by_contra different
    exact avoids ⟨initial.1, different, initial.2⟩
  exact congrArg (fun weight => weight * density (iso.configurationEquiv d initial.1)) equal

end Ordered

end

end Boltzmann.HardSphere.Section5ActualAE.Topological
