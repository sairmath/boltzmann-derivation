module

public import Boltzmann.HardSphere.Section5RetainedAmbientAllowedIso
public import Boltzmann.HardSphere.Section5RetainedAmbientPenroseWeight
public import Boltzmann.HardSphere.Section5CanonicalOwnedPhysical
public import Boltzmann.HardSphere.Section5CanonicalUpdatePhysical

/-!
# Complete native weights for independent retained sector presentations

Place both physical presentations in one containing sector and use the
existing canonical physical event transport and the intrinsic full AL-prime
map. The actual cross-ambient theorem then returns to the two original
native weights. Every signed, chronological and allowed factor remains.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.HardSphere.Section5ActualAE.Topological
open Classical MeasureTheory Boltzmann.Molecule
open scoped NNReal BigOperators
noncomputable section
local instance nativePhysicalComplementFintype {N : ℕ} (lambda : Definition51ParticleSubset N) :
    Fintype (Definition51ComplementLabel lambda) := Subtype.fintype _

private theorem base_bounds {P N ell s : ℕ} {parameters : Definition57Parameters} {fits : s ≤ N}
    (split : Definition510Equation525526PhysicalSplitBoundary N ell s parameters fits)
    (bounds : ∀ line, (retainedCanonicalOneLayer split).molecule.labels line ∈ Finset.Icc 1 P)
    (line : (retainedCBaseOneLayer split).molecule.data.incidence.Line) :
    (retainedCBaseOneLayer split).molecule.labels line ∈ Finset.Icc 1 P := by
  have member : (retainedCBaseOneLayer split).molecule.labels line ∈
      (retainedCanonicalOneLayer split).molecule.labels.labelSet := by
    rw [retainedCanonical_labelSet_eq_base]
    exact ((retainedCBaseOneLayer split).molecule.labels.mem_labelSet _).mpr ⟨line, rfl⟩
  obtain ⟨original, equal⟩ := ((retainedCanonicalOneLayer split).molecule.labels.mem_labelSet _).mp member
  exact equal ▸ bounds original

private def fullAmbientWeight {d P N ell s : ℕ} {parameters : Definition57Parameters} {fits : s ≤ N}
    (split : Definition510Equation525526PhysicalSplitBoundary N ell s parameters fits)
    (small : (definition510RootedTruncatedPenroseData (retainedBaseOriginal split) fits).AllRootComponentsSmall
      parameters.Lambda split.source.2.1.1)
    (bounds : ∀ line, (retainedCanonicalOneLayer split).molecule.labels line ∈ Finset.Icc 1 P)
    (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
    (initial : Definition51FullConfiguration d P) : ℝ :=
  let M := retainedCanonicalOneLayer split
  let B := retainedCBaseOneLayer split
  let boundary := definition57ExactCanonicalCarrierBoundary_of_labels M (retainedCanonicalDeletion split) bounds M.molecule.labels.injective
  let baseBoundary := definition57ExactCanonicalCarrierBoundary_of_labels B (retainedCBaseDeletion split)
    (base_bounds split bounds) B.molecule.labels.injective
  overlapAtomSign M.molecule.data *
    (clusterSupportIndicator M boundary hd positive parameters.Lambda parameters.Gamma tau.1 initial *
      definition57PropositionIndicator (paperOrderedContactEvent M boundary hd positive parameters.Lambda parameters.Gamma
        tau.1 (retainedCanonicalIndex split) initial)) *
    ∏ overlap ∈ retainedPhysicalAllowedPrime split small,
      (1 - definition57PropositionIndicator (edgeBundleInteraction hd positive parameters.Lambda parameters.Gamma tau.1 initial
        (canonicalOwnedEdgeBundle B baseBoundary (definition57ExactClusterEdgeOfRawEdge B overlap.1.1.1))
        (canonicalOwnedEdgeBundle B baseBoundary (definition57ExactClusterEdgeOfRawEdge B overlap.1.1.2))))

variable {d P N K ell s : ℕ} {parameters : Definition57Parameters} {firstFits : s ≤ N} {secondFits : s ≤ K}
  {first : Definition510Equation525526PhysicalSplitBoundary N ell s parameters firstFits}
  {second : Definition510Equation525526PhysicalSplitBoundary K ell s parameters secondFits}
  (iso : PhysicalLabeledMoleculeIso (retainedCanonicalOneLayer first).molecule (retainedCanonicalOneLayer second).molecule)
  (firstSmall : (definition510RootedTruncatedPenroseData (retainedBaseOriginal first) firstFits).AllRootComponentsSmall
    parameters.Lambda first.source.2.1.1)
  (secondSmall : (definition510RootedTruncatedPenroseData (retainedBaseOriginal second) secondFits).AllRootComponentsSmall
    parameters.Lambda second.source.2.1.1)
  (firstBounds : ∀ line, (retainedCanonicalOneLayer first).molecule.labels line ∈ Finset.Icc 1 P)
  (secondBounds : ∀ line, (retainedCanonicalOneLayer second).molecule.labels line ∈ Finset.Icc 1 P)
  (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)

include iso in
private theorem fullAmbientWeight_physical (initial : Definition51FullConfiguration d P) :
    fullAmbientWeight first firstSmall firstBounds hd positive tau initial =
      fullAmbientWeight second secondSmall secondBounds hd positive tau initial := by
  unfold fullAmbientWeight
  dsimp only
  rw [overlapAtomSign_eq_of_moleculeDataIso iso.dataIso,
    canonicalPhysical_clusterSupport_eq (retainedCanonicalDeletion first) (retainedCanonicalDeletion second)
      firstBounds secondBounds iso hd positive parameters.Lambda parameters.Gamma tau.1 initial,
    propext (paperOrderedContactEvent_canonicalPhysical_iff hd positive parameters.Lambda parameters.Gamma tau.1
      (retainedCanonicalDeletion first) (retainedCanonicalDeletion second) firstBounds secondBounds iso
      (retainedCanonicalIndex first) (retainedCanonicalIndex second) initial),
    ← ambientRetainedAllowedPrime_map iso firstSmall secondSmall, Finset.prod_map]
  congr 1
  apply Finset.prod_congr rfl
  intro overlap _
  have compare := canonicalPhysical_ownedPairInteraction_iff
    (retainedCBaseDeletion first) (retainedCBaseDeletion second)
    (base_bounds first firstBounds) (base_bounds second secondBounds)
    (ambientRetainedBasePhysicalIso iso) hd positive parameters.Lambda parameters.Gamma tau.1 initial
    (definition57ExactClusterEdgeOfRawEdge (retainedCBaseOneLayer first) overlap.1.1.1)
    (definition57ExactClusterEdgeOfRawEdge (retainedCBaseOneLayer first) overlap.1.1.2)
  rw [definition57ExactClusterEdgeEquiv_ofRawEdge, definition57ExactClusterEdgeEquiv_ofRawEdge] at compare
  exact congrArg (fun event => 1 - definition57PropositionIndicator event) (propext compare)

private theorem zero_complement_physical
    (native : Configuration d (retainedCanonicalOneLayer second).molecule.data.incidence.lineCount) :
    (canonicalProductCoordinates (retainedCanonicalOneLayer first) firstBounds d).symm
        (iso.dataIso.configurationEquiv d native, 0) =
      (canonicalProductCoordinates (retainedCanonicalOneLayer second) secondBounds d).symm (native, 0) := by
  let firstChart := canonicalProductCoordinates (retainedCanonicalOneLayer first) firstBounds d
  let secondChart := canonicalProductCoordinates (retainedCanonicalOneLayer second) secondBounds d
  let point := firstChart.symm (iso.dataIso.configurationEquiv d native, 0)
  have read : firstChart point = (iso.dataIso.configurationEquiv d native, 0) := firstChart.apply_symm_apply _
  apply secondChart.injective
  rw [secondChart.apply_symm_apply]
  apply Prod.ext
  · rw [canonicalProductCoordinates_fst]
    apply (iso.dataIso.configurationEquiv d).injective
    rw [← canonicalPhysicalInput_physical firstBounds secondBounds iso point,
      ← canonicalProductCoordinates_fst]
    exact congrArg Prod.fst read
  · funext label
    have outside : label.1 ∉ definition510Equation517LabeledMoleculeParticleSubset P (retainedCanonicalOneLayer first).molecule := by
      intro member
      apply label.2
      apply (mem_definition510Equation517LabeledMoleculeParticleSubset_iff _ _).mpr
      rw [iso.labelSet_eq]
      exact (mem_definition510Equation517LabeledMoleculeParticleSubset_iff _ _).mp member
    let original : Definition51ComplementLabel (definition510Equation517LabeledMoleculeParticleSubset P
      (retainedCanonicalOneLayer first).molecule) := ⟨label.1, outside⟩
    exact congrArg (fun parts => parts.2 original) read

/-- In any common containing sector, independently selected retained
presentations give exactly the same full native weight after the physical
line chart. This includes the complete original AL-prime product. -/
theorem retainedNativeAmbientWeight_physical
    (native : Configuration d (retainedCanonicalOneLayer second).molecule.data.incidence.lineCount) :
    retainedNativeAmbientPenroseWeight hd positive tau first firstSmall firstBounds
        (iso.dataIso.configurationEquiv d native) =
      retainedNativeAmbientPenroseWeight hd positive tau second secondSmall secondBounds native := by
  change fullAmbientWeight first firstSmall firstBounds hd positive tau
    ((canonicalProductCoordinates (retainedCanonicalOneLayer first) firstBounds d).symm
      (iso.dataIso.configurationEquiv d native, 0)) =
    fullAmbientWeight second secondSmall secondBounds hd positive tau
      ((canonicalProductCoordinates (retainedCanonicalOneLayer second) secondBounds d).symm (native, 0))
  rw [zero_complement_physical iso firstBounds secondBounds native]
  exact fullAmbientWeight_physical iso firstSmall secondSmall firstBounds secondBounds hd positive tau _

/-- The two original native complete signed weights agree almost
 everywhere across different sectors and independent retained choices. -/
theorem ae_retainedNativeWeight_physical :
    (fun native => retainedNativePenroseWeight hd positive tau first firstSmall
      (iso.dataIso.configurationEquiv d native)) =ᵐ[volume]
      retainedNativePenroseWeight hd positive tau second secondSmall := by
  have firstBound (line : (retainedCanonicalOneLayer first).molecule.data.incidence.Line) :
      (retainedCanonicalOneLayer first).molecule.labels line ∈ Finset.Icc 1 (N + K) := by
    have bound := retainedCanonical_labelBounds first line
    exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp bound).1, by have := (Finset.mem_Icc.mp bound).2; omega⟩
  have secondBound (line : (retainedCanonicalOneLayer second).molecule.data.incidence.Line) :
      (retainedCanonicalOneLayer second).molecule.labels line ∈ Finset.Icc 1 (N + K) := by
    have bound := retainedCanonical_labelBounds second line
    exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp bound).1, by have := (Finset.mem_Icc.mp bound).2; omega⟩
  have preserving : MeasurePreserving (iso.dataIso.configurationEquiv d) volume volume := by
    convert volume_measurePreserving_piCongrLeft
      (fun _ : Fin (retainedCanonicalOneLayer first).molecule.data.incidence.lineCount => PhasePoint d)
      iso.dataIso.lineFinEquiv.symm using 1
    funext initial particle
    simpa only [MoleculeDataIso.configurationEquiv_apply, Equiv.symm_apply_apply] using
      (MeasurableEquiv.piCongrLeft_apply_apply iso.dataIso.lineFinEquiv.symm
        (β := fun _ : Fin (retainedCanonicalOneLayer first).molecule.data.incidence.lineCount => PhasePoint d)
        initial (iso.dataIso.lineFinEquiv particle)).symm
  filter_upwards [preserving.quasiMeasurePreserving.ae
    (ae_retainedNativePenroseWeight_ambient_eq hd positive tau first firstSmall firstBound),
    ae_retainedNativePenroseWeight_ambient_eq hd positive tau second secondSmall secondBound]
    with native firstEqual secondEqual
  exact firstEqual.trans ((retainedNativeAmbientWeight_physical iso firstSmall secondSmall
    firstBound secondBound hd positive tau native).trans secondEqual.symm)

end
end Boltzmann.HardSphere.Section5ActualAE.Topological
