module

public import Boltzmann.HardSphere.Section5MarkedActualAllowedNaturality
public import Boltzmann.HardSphere.Section5MarkedActualNativeLocal
public import Boltzmann.HardSphere.Section5PaperNativeOperatorIso

/-!
# Complete actual marked native operators under physical isomorphism

The chronological BODY and ordered-contact factor uses the existing native
paper-weight covariance. The full actual AL-prime product is transported
through its own terminal physical isomorphism. Its cross-sector comparison
uses the original ambient event theorem and a good complementary slice
selected by Fubini, followed by pointwise locality.

The resulting signed native weight identity passes through the existing
native raw-operator covariance and forward null-image theorem. The output
conull set precedes all input densities. This is the physical presentation
bridge for the actual marked terms in the class reassembly.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Section5ActualAE.Topological

open Classical MeasureTheory Boltzmann.Molecule
open Definition317ActualGeometricDynamics
open scoped NNReal BigOperators

noncomputable section

local instance markedNativePhysicalComplementFintype {N : ℕ} (lambda : Definition51ParticleSubset N) :
    Fintype (Definition51ComplementLabel lambda) := Subtype.fintype _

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
private abbrev localIndex := definition57ExactPaperOAtomIndexing_of_forest (localM split small Hprev part)
  ((definition514ActualComponentRestriction ((canonicalSourceSplit split).retainedOwnerMolecule small) Hprev part).deletedClusterGraph_isForest_of_source
      ((canonicalSourceSplit split).retainedOwnerMolecule small).2.1.2.2.2.2.2)

include roots in
private theorem base_bounds {P : ℕ}
    (bounds : ∀ line, (localM split small Hprev part).molecule.labels line ∈ Finset.Icc 1 P)
    (line : (baseM split small Hprev part).molecule.data.incidence.Line) :
    (baseM split small Hprev part).molecule.labels line ∈ Finset.Icc 1 P := by
  have member : (baseM split small Hprev part).molecule.labels line ∈
      (localM split small Hprev part).molecule.labels.labelSet := by
    rw [markedActualComponentLabelSet_eq_base split small Hprev roots part]
    exact ((baseM split small Hprev part).molecule.labels.mem_labelSet _).mpr ⟨line, rfl⟩
  obtain ⟨original, equal⟩ := ((localM split small Hprev part).molecule.labels.mem_labelSet _).mp member
  exact equal ▸ bounds original

variable {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
  {P : ℕ} (bounds : ∀ line, (localM split small Hprev part).molecule.labels line ∈ Finset.Icc 1 P)

private def ambientAllowed (initial : Definition51FullConfiguration d P) : ℝ :=
  let B := baseM split small Hprev part
  let boundary := definition57ExactCanonicalCarrierBoundary_of_labels B (baseDeletion split small Hprev part)
    (base_bounds split small Hprev roots part bounds) B.molecule.labels.injective
  ∏ overlap ∈ markedActualAllowedPrime (canonicalSourceSplit split) small Hprev part,
    (1 - definition57PropositionIndicator
      (edgeBundleInteraction hd positive parameters.Lambda parameters.Gamma tau.1 initial
        (canonicalOwnedEdgeBundle B boundary (definition57ExactClusterEdgeOfRawEdge B overlap.1.1.1))
        (canonicalOwnedEdgeBundle B boundary (definition57ExactClusterEdgeOfRawEdge B overlap.1.1.2))))

private def nativeAllowed (native : Configuration d (localM split small Hprev part).molecule.data.incidence.lineCount) : ℝ :=
  ambientAllowed split small Hprev roots part hd positive tau bounds
    ((canonicalProductCoordinates (localM split small Hprev part) bounds d).symm (native, 0))

private theorem ambientAllowed_congr {first second : Definition51FullConfiguration d P}
    (same : ∀ label : Definition46ParticleLabel P,
      label.1 ∈ (localM split small Hprev part).molecule.labels.labelSet → first label = second label) :
    ambientAllowed split small Hprev roots part hd positive tau bounds first =
      ambientAllowed split small Hprev roots part hd positive tau bounds second := by
  have baseSame : ∀ label : Definition46ParticleLabel P,
      label.1 ∈ (baseM split small Hprev part).molecule.labels.labelSet → first label = second label := by
    intro label member
    apply same label
    rw [markedActualComponentLabelSet_eq_base split small Hprev roots part]
    exact member
  unfold ambientAllowed
  apply Finset.prod_congr rfl
  intro overlap _
  exact congrArg (fun event : Prop => (1 : ℝ) - definition57PropositionIndicator event)
    (propext (owned_interaction_local _ _ hd positive parameters.Lambda parameters.Gamma tau.1 baseSame _ _))

private theorem nativeAllowed_readback (initial : Definition51FullConfiguration d P) :
    nativeAllowed split small Hprev roots part hd positive tau bounds
        (canonicalPhysicalInput (localM split small Hprev part) bounds initial) =
      ambientAllowed split small Hprev roots part hd positive tau bounds initial := by
  unfold nativeAllowed
  apply ambientAllowed_congr split small Hprev roots part hd positive tau bounds
  intro label member
  obtain ⟨line, equal⟩ := ((localM split small Hprev part).molecule.labels.mem_labelSet _).mp member
  have labelEq : (⟨(localM split small Hprev part).molecule.labels line, bounds line⟩ : Definition46ParticleLabel P) = label :=
    Subtype.ext equal
  let chart := canonicalProductCoordinates (localM split small Hprev part) bounds d
  have read : canonicalPhysicalInput (localM split small Hprev part) bounds
      (chart.symm (canonicalPhysicalInput (localM split small Hprev part) bounds initial, 0)) =
      canonicalPhysicalInput (localM split small Hprev part) bounds initial :=
    (canonicalProductCoordinates_fst (localM split small Hprev part) bounds _).symm.trans
      (congrArg Prod.fst (chart.apply_symm_apply _))
  rw [← labelEq, ← canonicalPhysicalInput_line (localM split small Hprev part) bounds
    (chart.symm (canonicalPhysicalInput (localM split small Hprev part) bounds initial, 0)) line,
    read, canonicalPhysicalInput_line]

private theorem allowed_allInputs :
    ∀ᵐ firstInput : Definition51FullConfiguration d N ∂volume,
      ∀ secondInput : Definition51FullConfiguration d P,
      (∀ line, secondInput ⟨(localM split small Hprev part).molecule.labels line, bounds line⟩ =
        firstInput ⟨(localM split small Hprev part).molecule.labels line,
          markedActualComponentBounds split small Hprev roots part line⟩) →
      ambientAllowed split small Hprev roots part hd positive tau
          (markedActualComponentBounds split small Hprev roots part) firstInput =
        ambientAllowed split small Hprev roots part hd positive tau bounds secondInput := by
  filter_upwards [ae_canonicalAmbient_ownedInteraction_allInputs
    (baseM split small Hprev part) (baseDeletion split small Hprev part)
    (base_bounds split small Hprev roots part (markedActualComponentBounds split small Hprev roots part))
    (base_bounds split small Hprev roots part bounds) hd positive parameters.Lambda parameters.Gamma]
    with firstInput owned
  intro secondInput phases
  have basePhases : ∀ line,
      secondInput ⟨(baseM split small Hprev part).molecule.labels line,
        base_bounds split small Hprev roots part bounds line⟩ =
      firstInput ⟨(baseM split small Hprev part).molecule.labels line,
        base_bounds split small Hprev roots part (markedActualComponentBounds split small Hprev roots part) line⟩ := by
    intro line
    have member : (baseM split small Hprev part).molecule.labels line ∈
        (localM split small Hprev part).molecule.labels.labelSet := by
      rw [markedActualComponentLabelSet_eq_base split small Hprev roots part]
      exact ((baseM split small Hprev part).molecule.labels.mem_labelSet _).mpr ⟨line, rfl⟩
    obtain ⟨original, equal⟩ := ((localM split small Hprev part).molecule.labels.mem_labelSet _).mp member
    have left : (⟨(localM split small Hprev part).molecule.labels original, bounds original⟩ : Definition46ParticleLabel P) =
        ⟨(baseM split small Hprev part).molecule.labels line, base_bounds split small Hprev roots part bounds line⟩ := Subtype.ext equal
    have right : (⟨(localM split small Hprev part).molecule.labels original,
        markedActualComponentBounds split small Hprev roots part original⟩ : Definition46ParticleLabel N) =
        ⟨(baseM split small Hprev part).molecule.labels line,
          base_bounds split small Hprev roots part (markedActualComponentBounds split small Hprev roots part) line⟩ := Subtype.ext equal
    rw [← left, ← right]
    exact phases original
  unfold ambientAllowed
  apply Finset.prod_congr rfl
  intro overlap _
  exact congrArg (fun event : Prop => (1 : ℝ) - definition57PropositionIndicator event)
    (propext (owned secondInput basePhases
      (definition57ExactClusterEdgeOfRawEdge (baseM split small Hprev part) overlap.1.1.1)
      (definition57ExactClusterEdgeOfRawEdge (baseM split small Hprev part) overlap.1.1.2) tau.1))

private theorem ae_nativeAllowed_ambient :
    nativeAllowed split small Hprev roots part hd positive tau
        (markedActualComponentBounds split small Hprev roots part) =ᵐ[volume]
      nativeAllowed split small Hprev roots part hd positive tau bounds := by
  let M := localM split small Hprev part
  let firstBounds := markedActualComponentBounds split small Hprev roots part
  let firstChart := canonicalProductCoordinates M firstBounds d
  let secondChart := canonicalProductCoordinates M bounds d
  let Complement := Definition51ComplementConfiguration d (definition510Equation517LabeledMoleculeParticleSubset N M.molecule)
  haveI : SigmaFinite (volume : Measure Complement) := Measure.pi.sigmaFinite _
  haveI : SigmaFinite (volume : Measure (PhasePoint d)) := by infer_instance
  haveI : Measure.IsOpenPosMeasure (volume : Measure Complement) := by infer_instance
  haveI : NeZero (volume : Measure Complement) := inferInstance
  haveI : SigmaFinite (volume : Measure (Configuration d M.molecule.data.incidence.lineCount)) := Measure.pi.sigmaFinite _
  have pulled := ((canonicalProductCoordinates_measurePreserving M firstBounds d).symm firstChart).quasiMeasurePreserving.ae
    (allowed_allInputs split small Hprev roots part hd positive tau bounds)
  filter_upwards [Measure.ae_ae_of_ae_prod pulled] with native good
  obtain ⟨frozen, compare⟩ := good.exists
  let source := firstChart.symm (native, frozen)
  let target := secondChart.symm (native, 0)
  have sourceRead : canonicalPhysicalInput M firstBounds source = native :=
    (canonicalProductCoordinates_fst M firstBounds source).symm.trans
      (congrArg Prod.fst (firstChart.apply_symm_apply _))
  have targetRead : canonicalPhysicalInput M bounds target = native :=
    (canonicalProductCoordinates_fst M bounds target).symm.trans
      (congrArg Prod.fst (secondChart.apply_symm_apply _))
  have phases : ∀ line, target ⟨M.molecule.labels line, bounds line⟩ = source ⟨M.molecule.labels line, firstBounds line⟩ := by
    intro line
    rw [← canonicalPhysicalInput_line M bounds target line,
      ← canonicalPhysicalInput_line M firstBounds source line, targetRead, sourceRead]
  have equal := compare target phases
  rw [← nativeAllowed_readback split small Hprev roots part hd positive tau firstBounds source,
    ← nativeAllowed_readback split small Hprev roots part hd positive tau bounds target,
    sourceRead, targetRead] at equal
  exact equal

private theorem weight_factors
    (native : Configuration d (localM split small Hprev part).molecule.data.incidence.lineCount) :
    markedActualNativeLocalWeight split small Hprev roots hd positive tau part native =
      overlapAtomSign (localM split small Hprev part).molecule.data *
        canonicalNativePaperWeight (localM split small Hprev part)
          (markedActualDeletion split small Hprev roots part) (markedActualComponentBounds split small Hprev roots part)
          hd positive parameters.Lambda parameters.Gamma tau (localIndex split small Hprev part) native *
        nativeAllowed split small Hprev roots part hd positive tau
          (markedActualComponentBounds split small Hprev roots part) native := by
  rfl

end OneComponent

section Physical

variable {N K ell s : ℕ} {parameters : Definition57Parameters} {s_le_N : s ≤ N} {s_le_K : s ≤ K}
  {first : Definition510Equation525526PhysicalSplitBoundary N ell s parameters s_le_N}
  {second : Definition510Equation525526PhysicalSplitBoundary K ell s parameters s_le_K}
  (firstSmall : (definition510RootedTruncatedPenroseData (retainedBaseOriginal first) s_le_N).AllRootComponentsSmall
    parameters.Lambda first.source.2.1.1)
  (secondSmall : (definition510RootedTruncatedPenroseData (retainedBaseOriginal second) s_le_K).AllRootComponentsSmall
    parameters.Lambda second.source.2.1.1)
  (firstH secondH : Finset ℕ)
  (firstRoots : Definition510Equation525PhysicalSourceHasPaperRoots first.source)
  (secondRoots : Definition510Equation525PhysicalSourceHasPaperRoots second.source)
  (firstPart : Option (Definition514SingleRoot ((canonicalSourceSplit first).retainedOwnerMolecule firstSmall) firstH))
  (secondPart : Option (Definition514SingleRoot ((canonicalSourceSplit second).retainedOwnerMolecule secondSmall) secondH))
  (iso : PhysicalLabeledMoleculeIso
    (definition514ActualComponentOneLayerMolecule
      ((canonicalSourceSplit first).retainedOwnerMolecule firstSmall) firstH firstPart).molecule
    (definition514ActualComponentOneLayerMolecule
      ((canonicalSourceSplit second).retainedOwnerMolecule secondSmall) secondH secondPart).molecule)

local notation "firstM" => localM first firstSmall firstH firstPart
local notation "secondM" => localM second secondSmall secondH secondPart
local notation "firstB" => baseM first firstSmall firstH firstPart
local notation "secondB" => baseM second secondSmall secondH secondPart
local notation "baseIso" => markedActualBasePhysicalIso
  firstSmall secondSmall firstH secondH firstRoots secondRoots firstPart secondPart iso

variable {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)

private theorem configuration_preserving :
    MeasurePreserving (iso.dataIso.configurationEquiv d) volume volume := by
  convert volume_measurePreserving_piCongrLeft
    (fun _ : Fin (firstM).molecule.data.incidence.lineCount => PhasePoint d) iso.dataIso.lineFinEquiv.symm using 1
  funext initial particle
  simpa only [MoleculeDataIso.configurationEquiv_apply, Equiv.symm_apply_apply] using
    (MeasurableEquiv.piCongrLeft_apply_apply iso.dataIso.lineFinEquiv.symm
      (β := fun _ : Fin (firstM).molecule.data.incidence.lineCount => PhasePoint d)
      initial (iso.dataIso.lineFinEquiv particle)).symm

include iso in
private theorem common_allowed {P : ℕ}
    (firstBounds : ∀ line, (firstM).molecule.labels line ∈ Finset.Icc 1 P)
    (secondBounds : ∀ line, (secondM).molecule.labels line ∈ Finset.Icc 1 P)
    (initial : Definition51FullConfiguration d P) :
    ambientAllowed first firstSmall firstH firstRoots firstPart hd positive tau firstBounds initial =
      ambientAllowed second secondSmall secondH secondRoots secondPart hd positive tau secondBounds initial := by
  unfold ambientAllowed
  dsimp only
  erw [← markedActualAllowedPrime_physical_map
    firstSmall secondSmall firstH secondH firstRoots secondRoots firstPart secondPart iso, Finset.prod_map]
  apply Finset.prod_congr rfl
  intro overlap _
  have compare := canonicalPhysical_ownedPairInteraction_iff
    (baseDeletion first firstSmall firstH firstPart) (baseDeletion second secondSmall secondH secondPart)
    (base_bounds first firstSmall firstH firstRoots firstPart firstBounds)
    (base_bounds second secondSmall secondH secondRoots secondPart secondBounds)
    baseIso hd positive parameters.Lambda parameters.Gamma tau.1 initial
    (definition57ExactClusterEdgeOfRawEdge firstB overlap.1.1.1)
    (definition57ExactClusterEdgeOfRawEdge firstB overlap.1.1.2)
  rw [definition57ExactClusterEdgeEquiv_ofRawEdge, definition57ExactClusterEdgeEquiv_ofRawEdge] at compare
  exact congrArg (fun event : Prop => (1 : ℝ) - definition57PropositionIndicator event) (propext compare)

private theorem common_native_allowed {P : ℕ}
    (firstBounds : ∀ line, (firstM).molecule.labels line ∈ Finset.Icc 1 P)
    (secondBounds : ∀ line, (secondM).molecule.labels line ∈ Finset.Icc 1 P)
    (native : Configuration d (secondM).molecule.data.incidence.lineCount) :
    nativeAllowed first firstSmall firstH firstRoots firstPart hd positive tau firstBounds
        (iso.dataIso.configurationEquiv d native) =
      nativeAllowed second secondSmall secondH secondRoots secondPart hd positive tau secondBounds native := by
  let chart := canonicalProductCoordinates secondM secondBounds d
  let point := chart.symm (native, 0)
  have secondRead : canonicalPhysicalInput secondM secondBounds point = native :=
    (canonicalProductCoordinates_fst secondM secondBounds point).symm.trans (congrArg Prod.fst (chart.apply_symm_apply _))
  have firstRead : canonicalPhysicalInput firstM firstBounds point = iso.dataIso.configurationEquiv d native := by
    rw [canonicalPhysicalInput_physical firstBounds secondBounds iso point, secondRead]
  have firstValue := nativeAllowed_readback first firstSmall firstH firstRoots firstPart hd positive tau firstBounds point
  have secondValue := nativeAllowed_readback second secondSmall secondH secondRoots secondPart hd positive tau secondBounds point
  rw [firstRead] at firstValue
  rw [secondRead] at secondValue
  exact firstValue.trans ((common_allowed firstSmall secondSmall firstH secondH firstRoots secondRoots
    firstPart secondPart iso hd positive tau firstBounds secondBounds point).trans secondValue.symm)

private theorem ae_native_allowed :
    (fun native => nativeAllowed first firstSmall firstH firstRoots firstPart hd positive tau
      (markedActualComponentBounds first firstSmall firstH firstRoots firstPart)
      (iso.dataIso.configurationEquiv d native)) =ᵐ[volume]
    nativeAllowed second secondSmall secondH secondRoots secondPart hd positive tau
      (markedActualComponentBounds second secondSmall secondH secondRoots secondPart) := by
  have firstBound (line : (firstM).molecule.data.incidence.Line) : (firstM).molecule.labels line ∈ Finset.Icc 1 (N + K) := by
    have bound := markedActualComponentBounds first firstSmall firstH firstRoots firstPart line
    exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp bound).1, (Finset.mem_Icc.mp bound).2.trans (Nat.le_add_right N K)⟩
  have secondBound (line : (secondM).molecule.data.incidence.Line) : (secondM).molecule.labels line ∈ Finset.Icc 1 (N + K) := by
    have bound := markedActualComponentBounds second secondSmall secondH secondRoots secondPart line
    exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp bound).1, (Finset.mem_Icc.mp bound).2.trans (Nat.le_add_left K N)⟩
  filter_upwards [(configuration_preserving (d := d) firstSmall secondSmall firstH secondH firstPart secondPart iso).quasiMeasurePreserving.ae
    (ae_nativeAllowed_ambient first firstSmall firstH firstRoots firstPart hd positive tau firstBound),
    ae_nativeAllowed_ambient second secondSmall secondH secondRoots secondPart hd positive tau secondBound]
    with native firstEqual secondEqual
  exact firstEqual.trans ((common_native_allowed firstSmall secondSmall firstH secondH firstRoots secondRoots
    firstPart secondPart iso hd positive tau firstBound secondBound native).trans secondEqual.symm)

/-- The full actual native marked weight is physically invariant AE across
independent containing sectors. Sign, BODY, all original ordered contacts
and every actual AL-prime factor are retained. -/
theorem ae_markedActualNativeLocalWeight_physical :
    (fun native => markedActualNativeLocalWeight first firstSmall firstH firstRoots hd positive tau firstPart
      (iso.dataIso.configurationEquiv d native)) =ᵐ[volume]
    markedActualNativeLocalWeight second secondSmall secondH secondRoots hd positive tau secondPart := by
  filter_upwards [ae_canonicalNativePaperWeight_physical
    (markedActualDeletion first firstSmall firstH firstRoots firstPart)
    (markedActualDeletion second secondSmall secondH secondRoots secondPart)
    (markedActualComponentBounds first firstSmall firstH firstRoots firstPart)
    (markedActualComponentBounds second secondSmall secondH secondRoots secondPart)
    iso hd positive parameters.Lambda parameters.Gamma tau
    (localIndex first firstSmall firstH firstPart) (localIndex second secondSmall secondH secondPart),
    ae_native_allowed firstSmall secondSmall firstH secondH firstRoots secondRoots firstPart secondPart iso hd positive tau]
    with native paper allowed
  rw [weight_factors first firstSmall firstH firstRoots firstPart hd positive tau,
    weight_factors second secondSmall secondH secondRoots secondPart hd positive tau,
    overlapAtomSign_eq_of_moleculeDataIso iso.dataIso, paper, allowed]

/-- On one actual output conull set, the same complete signed local native
operator commutes with the physical line chart for every real input density. -/
theorem ae_markedActualNativeLocalOperator_physical :
    ∀ᵐ output : Configuration d (secondM).molecule.data.incidence.lineCount ∂volume,
      ∀ density : Configuration d (firstM).molecule.data.incidence.lineCount → ℝ,
        markedActualNativeLocalOperator first firstSmall firstH firstRoots hd positive tau firstPart density
            (iso.dataIso.configurationEquiv d output) =
          markedActualNativeLocalOperator second secondSmall secondH secondRoots hd positive tau secondPart
            (fun initial => density (iso.dataIso.configurationEquiv d initial)) output := by
  let firstWeight := fun initial => markedActualNativeLocalWeight first firstSmall firstH firstRoots hd positive tau firstPart
    (iso.dataIso.configurationEquiv d initial)
  let secondWeight := markedActualNativeLocalWeight second secondSmall secondH secondRoots hd positive tau secondPart
  let flow := fun initial => geometricTrajectory (markedActualDeletion second secondSmall secondH secondRoots secondPart)
    Identity.equivFin hd positive tau initial tau.1
  have weights : firstWeight =ᵐ[volume] secondWeight :=
    ae_markedActualNativeLocalWeight_physical firstSmall secondSmall firstH secondH firstRoots secondRoots
      firstPart secondPart iso hd positive tau
  have badNull : volume (flow '' {initial | firstWeight initial ≠ secondWeight initial}) = 0 :=
    volume_image_alexanderModifiedFlow_of_null hd positive
      (allOGeometricGoverning (markedActualDeletion second secondSmall secondH secondRoots secondPart) Identity.equivFin tau)
      tau.1 (ae_iff.mp weights)
  filter_upwards [ae_nativeGeometricRawOperator_iso iso.dataIso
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
  exact congrArg (fun weight => weight * density (iso.dataIso.configurationEquiv d initial.1)) equal

end Physical

end

end Boltzmann.HardSphere.Section5ActualAE.Topological
