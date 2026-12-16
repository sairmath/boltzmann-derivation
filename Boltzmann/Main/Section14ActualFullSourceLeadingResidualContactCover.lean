module

public import Boltzmann.Main.Section14ActualMixedAbsoluteJointBound
public import Boltzmann.HardSphere.Section14ActualFullSourceLeadingOrderedContact
public import Boltzmann.Main.Section14ActualLeadingFullSourceBridge
public import Boltzmann.HardSphere.Section14ActualOriginalAllowedPrimeContactQualifications
public import Boltzmann.HardSphere.Section14ActualOriginalBodyFailurePrecollision
public import Boltzmann.HardSphere.Section14ActualOriginalExtraContactInsertionQualifications
public import Boltzmann.HardSphere.Section14ActualQualifiedContactJointIso
public import Boltzmann.Molecule.Definition71IsomorphismInvariance

/-!
# Original full-source qualified contacts cover its leading residual

The complete native mask and the original overlap sign are compared on
the original regular joint measure and its whole strict time domain.
The native representative is the genuine none component of the original
permutation slot. Its complete label set makes its complement a singleton;
the corresponding product source is transported using that actual Dirac
measure, before any contact is selected.

The original numerical leading branch produces the genuine fixed-root
paper boundary qualification. The unchanged full source uses only its own
zero recollision number and strict particle cutoff, transported by its
actual original data isomorphism. No fixed end is imposed on that source.

Consumer: the original leading residual in (14.3)-(14.4), followed by
the qualified-contact whole-Q majorant and original error-class sum.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Main.Section14ActualFullSourceLeadingResidualContactCover

open Classical MeasureTheory Boltzmann.Molecule Boltzmann.HardSphere
open Section5ActualAE.Topological Section14ActualSingleOOrbit
open Section14ActualMixedMaskedJointReadback
open scoped NNReal BigOperators

noncomputable section

private theorem edgeTimeCell_map {source target : RawIncidence} {d : ℕ}
    (iso : RawIncidenceIso source target)
    (state : Definition73AllEdgeRealAssociatedVariables d source)
    (edge : source.Edge) (query : ℝ≥0) :
    query ∈ definition73EdgeTimeCell
        (iso.definition73RealStateMeasurableEquiv d state).2 (iso.edgeEquiv edge) ↔
      query ∈ definition73EdgeTimeCell state.2 edge := by
  constructor
  · intro member
    constructor
    · intro atom incident
      simpa only [iso.definition73RealStateMeasurableEquiv_time] using
        member.1 (iso.atomEquiv atom) (iso.edgeAtAtomOnSide incident)
    · intro atom incident
      simpa only [iso.definition73RealStateMeasurableEquiv_time] using
        member.2 (iso.atomEquiv atom) (iso.edgeAtAtomOnSide incident)
  · intro member
    constructor
    · intro atom incident
      obtain ⟨original, rfl⟩ := iso.atomEquiv.surjective atom
      simpa only [iso.definition73RealStateMeasurableEquiv_time] using
        member.1 original ((iso.edgeAtAtomOnSide_iff original .top edge).mp incident)
    · intro atom incident
      obtain ⟨original, rfl⟩ := iso.atomEquiv.surjective atom
      simpa only [iso.definition73RealStateMeasurableEquiv_time] using
        member.2 original ((iso.edgeAtAtomOnSide_iff original .bottom edge).mp incident)

private theorem qualifiedContactAt_map {source target : MoleculeData} {d : ℕ}
    (iso : MoleculeDataIso source target) (edges : Fin 2 → source.incidence.Edge)
    (epsilon : ℝ) (tau : PositiveLayerWidth)
    (state : Definition73AllEdgeRealAssociatedVariables d source.incidence) (query : ℝ≥0) :
    ActualContactORegularExtensionMajorant.qualifiedContactAt target
        (iso.incidenceIso.edgeEquiv ∘ edges) epsilon tau
        (iso.incidenceIso.definition73RealStateMeasurableEquiv d state) query ↔
      ActualContactORegularExtensionMajorant.qualifiedContactAt source edges epsilon tau state query := by
  have upper :
      (∀ i atom, target.incidence.EdgeAtAtomOnSide atom .bottom
          (iso.incidenceIso.edgeEquiv (edges i)) →
        (query : ℝ) < (iso.incidenceIso.definition73RealStateMeasurableEquiv d state).2 atom) ↔
      (∀ i atom, source.incidence.EdgeAtAtomOnSide atom .bottom (edges i) →
        (query : ℝ) < state.2 atom) := by
    constructor
    · intro bounded i atom incident
      simpa only [iso.incidenceIso.definition73RealStateMeasurableEquiv_time] using
        bounded i (iso.incidenceIso.atomEquiv atom) (iso.incidenceIso.edgeAtAtomOnSide incident)
    · intro bounded i atom incident
      obtain ⟨original, rfl⟩ := iso.incidenceIso.atomEquiv.surjective atom
      simpa only [iso.incidenceIso.definition73RealStateMeasurableEquiv_time] using
        bounded i original ((iso.incidenceIso.edgeAtAtomOnSide_iff original .bottom (edges i)).mp incident)
  have top : (target.layers.bounds.top).1 = (source.layers.bounds.top).1 := iso.ellHi_eq.symm
  unfold ActualContactORegularExtensionMajorant.qualifiedContactAt
  simp only [Function.comp_apply, iso.incidenceIso.definition73RealStateMeasurableEquiv_phase]
  rw [top]
  exact and_congr Iff.rfl (and_congr
    (forall_congr' (fun i => edgeTimeCell_map iso.incidenceIso state (edges i) query))
    (and_congr upper Iff.rfl))

private theorem identity_equivFin_val {kind : CarrierKind} {count : ℕ}
    (identity : Identity kind count) : Identity.equivFin identity = identity.val := rfl

private def rawBottomCoordinates {raw : RawIncidence} (ends : raw.LineEndWellFormed)
    (d : ℕ) (origin : ℝ) :
    Definition73BottomEndPhaseConfiguration d raw ≃ᵐ Configuration d raw.lineCount :=
  (definition73BottomClockOriginMeasurableEquiv (M := raw) (d := d) origin).symm.trans
    (definition73BottomEndToNormalizedConfigurationMeasurableEquiv ends Identity.equivFin d)

private theorem rawBottomCoordinates_apply {raw : RawIncidence}
    (ends : raw.LineEndWellFormed) {d : ℕ} (origin : ℝ)
    (bottom : Definition73BottomEndPhaseConfiguration d raw) (line : raw.Line) :
    rawBottomCoordinates ends d origin bottom (Identity.equivFin line) =
      Kinetic.freeTransport origin (bottom (ends.bottomEndOf line)) := by
  change definition73BottomEndToNormalizedConfigurationMeasurableEquiv ends Identity.equivFin d
      ((definition73BottomClockOriginMeasurableEquiv (M := raw) (d := d) origin).symm bottom)
      (Identity.equivFin line) = _
  exact definition73BottomEndToNormalizedConfigurationMeasurableEquiv_apply
    ends Identity.equivFin d
    ((definition73BottomClockOriginMeasurableEquiv (M := raw) (d := d) origin).symm bottom) line

private theorem raw_bottomCoordinates_transport {source target : MoleculeData} {d : ℕ}
    (iso : MoleculeDataIso source target) (sourceEnds : source.incidence.LineEndWellFormed)
    (targetEnds : target.incidence.LineEndWellFormed) (origin : ℝ)
    (state : Definition73AllEdgeRealAssociatedVariables d source.incidence) :
    iso.configurationEquiv d
        (rawBottomCoordinates targetEnds d origin
          (definition73BottomEndPhaseRestriction
            ((iso.incidenceIso.definition73RealStateMeasurableEquiv d state).1))) =
      rawBottomCoordinates sourceEnds d origin (definition73BottomEndPhaseRestriction state.1) := by
  funext index
  obtain ⟨line, rfl⟩ := (Identity.equivFin : source.incidence.Line ≃ Fin source.incidence.lineCount).surjective index
  rw [iso.configurationEquiv_apply, iso.lineFinEquiv_apply]
  have indexRead : iso.incidenceIso.lineEquiv (Identity.equivFin.symm (Identity.equivFin line)) =
      iso.incidenceIso.lineEquiv line := congrArg iso.incidenceIso.lineEquiv
        (Identity.equivFin.symm_apply_apply line)
  rw [indexRead]
  have same : targetEnds = iso.incidenceIso.lineEndWellFormed sourceEnds :=
    Subsingleton.elim _ _
  calc
    _ = Kinetic.freeTransport origin
        ((iso.incidenceIso.definition73RealStateMeasurableEquiv d state).1
          (targetEnds.bottomEndOf (iso.incidenceIso.lineEquiv line)).1) := by
      simpa only [identity_equivFin_val, definition73BottomEndPhaseRestriction] using
        (rawBottomCoordinates_apply targetEnds origin
          (definition73BottomEndPhaseRestriction
            ((iso.incidenceIso.definition73RealStateMeasurableEquiv d state).1))
          (iso.incidenceIso.lineEquiv line))
    _ = Kinetic.freeTransport origin (state.1 (sourceEnds.bottomEndOf line).1) := by
      rw [same, iso.incidenceIso.bottomEndOf_map, RawIncidenceIso.coe_bottomEndEquiv,
        iso.incidenceIso.definition73RealStateMeasurableEquiv_phase]
    _ = _ := (rawBottomCoordinates_apply sourceEnds origin
      (definition73BottomEndPhaseRestriction state.1) line).symm

private theorem raw_inverse_bottomCoordinates_transport {source target : MoleculeData} {d : ℕ}
    (iso : MoleculeDataIso source target) (sourceEnds : source.incidence.LineEndWellFormed)
    (targetEnds : target.incidence.LineEndWellFormed) (origin : ℝ)
    (state : Definition73AllEdgeRealAssociatedVariables d source.incidence) :
    (iso.configurationEquiv d).symm
        (rawBottomCoordinates sourceEnds d origin (definition73BottomEndPhaseRestriction state.1)) =
      rawBottomCoordinates targetEnds d origin (definition73BottomEndPhaseRestriction
        (iso.incidenceIso.definition73RealStateMeasurableEquiv d state).1) := by
  apply (iso.configurationEquiv d).injective
  rw [Equiv.apply_symm_apply]
  exact (raw_bottomCoordinates_transport iso sourceEnds targetEnds origin state).symm

private theorem marked_allowed_failure_full {N layer rootCount d : ℕ}
    {caps : Definition57Parameters} {fits : rootCount ≤ N}
    (sourceSplit : Definition510Equation525526PhysicalSplitBoundary N layer rootCount caps fits)
    (sourceSmall : (definition510RootedTruncatedPenroseData (retainedBaseOriginal sourceSplit) fits).AllRootComponentsSmall
      caps.Lambda sourceSplit.source.2.1.1)
    (previous : Finset ℕ)
    (part : Option (Definition514SingleRoot (sourceSplit.retainedOwnerMolecule sourceSmall) previous))
    (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : ℝ≥0)
    (initial : Definition51FullConfiguration d N)
    (failed : markedActualAllowedMultiplier sourceSplit sourceSmall previous hd positive tau initial part = 0) :
    (∏ overlap ∈ definition510PenroseAllowedPrime (retainedBaseOriginal sourceSplit)
        fits caps.Lambda sourceSplit.two_le_Lambda sourceSplit.source.2.1,
      possibleOverlapNoninteractionFactor (retainedBaseOriginal sourceSplit)
        hd positive caps.Lambda caps.Gamma tau overlap initial) = 0 := by
  have localRead : markedActualAllowedMultiplier sourceSplit sourceSmall previous hd positive tau initial part =
      ∏ overlap ∈ (definition510PenroseAllowedPrime (retainedBaseOriginal sourceSplit)
          fits caps.Lambda sourceSplit.two_le_Lambda sourceSplit.source.2.1).filter
          (fun overlap => markedActualAllowedOwner sourceSplit sourceSmall previous overlap = part),
        possibleOverlapNoninteractionFactor (retainedBaseOriginal sourceSplit)
          hd positive caps.Lambda caps.Gamma tau overlap initial := by
    unfold markedActualAllowedMultiplier
    rw [← markedActualAllowedPrime_map, Finset.prod_map]
    apply Finset.prod_congr rfl
    intro overlap _
    exact restrictedCBaseNoninteractionFactor_eq_original _ _ _ _ hd positive tau initial overlap
  rw [localRead] at failed
  obtain ⟨overlap, member, zero⟩ := Finset.prod_eq_zero_iff.mp failed
  exact Finset.prod_eq_zero (Finset.mem_filter.mp member).1 zero

private theorem noninteraction_eq_one {proposition : Prop}
    (nonzero : 1 - definition57PropositionIndicator proposition ≠ 0) :
    1 - definition57PropositionIndicator proposition = 1 := by
  classical
  by_cases active : proposition
  · rw [definition57PropositionIndicator, ite_eq_left active, sub_self] at nonzero
    exact False.elim (nonzero rfl)
  · rw [definition57PropositionIndicator, ite_eq_right active, sub_zero]

private theorem numerical_transport {source target : LabeledMolecule}
    {earlier : MoleculeData.Definition320TParameters}
    (iso : MoleculeDataIso source.data target.data)
    (rhoZero : source.data.incidence.recollisionNumber source.wellFormed.bondOrientation Finset.univ = 0)
    (particleCap : source.data.incidence.lineCount < earlier.clusterCap) :
    target.data.incidence.recollisionNumber target.wellFormed.bondOrientation Finset.univ = 0 ∧
      target.data.incidence.lineCount < earlier.clusterCap := by
  have image : iso.incidenceIso.atomSetImage Finset.univ = Finset.univ := by
    ext atom
    obtain ⟨original, rfl⟩ := iso.incidenceIso.atomEquiv.surjective atom
    simp
  have rho := iso.incidenceIso.recollisionNumber_map source.wellFormed.bondOrientation Finset.univ
  rw [image] at rho
  refine ⟨rho.trans rhoZero, ?_⟩
  rw [iso.incidenceIso.lineCount_eq]
  exact particleCap

private def allMarked {parameters : Definition57Parameters} {ell : ℕ}
    (M : Definition57ExactF parameters ell 1) :
    Definition514MarkedExactFAtRoot parameters ell (Finset.Icc 1 1) where
  molecule := ⟨M.1,
    (definition57ExactIsFRepresentativeAtRoot_Icc_iff parameters ell 1 M.1).mpr M.2⟩
  previousLabels := M.1.labels.labelSet
  previousLabels_subset := Finset.Subset.refl _

variable {parameters : Definition57Parameters} {ell : ℕ}
  (M : Definition57ExactF parameters ell 1) (two : 2 ≤ parameters.Lambda)
  (supported : M.1.data.IsFull ∧ M.1.data.incidence.linkCount = 0)
  (permutation : NonrootLinePermutation
    (definition514QNormalizedMarkedExactFAtRoot (allMarked M)).molecule.1)

private abbrev presentation := actualSingleOOrbitPresentation M two supported permutation
private abbrev split := actualRealizedPairSplit two (presentation M two supported permutation).pair
private abbrev small := (presentation M two supported permutation).small
private abbrev marking := (presentation M two supported permutation).markedNone.previousLabels
private abbrev roots := actualRealizedPairSplit_hasPaperRoots two
  (presentation M two supported permutation).pair
private abbrev owner := (canonicalSourceSplit (split M two supported permutation)).retainedOwnerMolecule
  (small M two supported permutation)
private abbrev nativeM := definition514ActualComponentOneLayerMolecule
  (owner M two supported permutation) (marking M two supported permutation) none
private abbrev nativeData := (nativeM M two supported permutation).molecule.data
private abbrev ambientCount := M.1.data.incidence.particleLineNumber
private abbrev bounds := markedActualComponentBounds (split M two supported permutation)
  (small M two supported permutation) (marking M two supported permutation)
  (roots M two supported permutation) none
private abbrev deleted := markedActualDeletion (split M two supported permutation)
  (small M two supported permutation) (marking M two supported permutation)
  (roots M two supported permutation) none
private abbrev boundary := definition57ExactCanonicalCarrierBoundary_of_labels
  (nativeM M two supported permutation) (deleted M two supported permutation)
  (bounds M two supported permutation) (nativeM M two supported permutation).molecule.labels.injective

private def dataIso : MoleculeDataIso M.1.data (nativeData M two supported permutation) :=
  (presentation M two supported permutation).noneIso.dataIso

private abbrev orbit := definition514MarkedRelabelByNonrootPermutation
  (definition514QNormalizedMarkedExactFAtRoot (allMarked M)) permutation

private theorem orbitNormalized : Definition514QNormalizedLabelSet (orbit M permutation) := by
  change ((definition514QNormalizedMarkedExactFAtRoot (allMarked M)).molecule.1.relabelByNonrootPermutation
    permutation).labels.labelSet = _
  rw [relabelByNonrootPermutation_labelSet]
  exact definition514QNormalizedMarkedExactFAtRoot_isNormalized (allMarked M)

private theorem nativeRootLabels :
    (nativeM M two supported permutation).molecule.labels.rootLabelSet
      (nativeData M two supported permutation).layers = Finset.Icc 1 1 := by
  let original := (orbit M permutation).molecule.1
  have complete : original.labels.labelSet = Finset.Icc 1 original.data.incidence.particleLineNumber :=
    (definition514QNormalizedLabelSet_iff_remark513_of_Icc (orbit M permutation)).mp
      (orbitNormalized M permutation)
  have positiveLabels (line : original.data.incidence.Line) : 1 ≤ original.labels line := by
    have member := (original.labels.mem_labelSet _).mpr ⟨line, rfl⟩
    rw [complete] at member
    exact (Finset.mem_Icc.mp member).1
  have rootLabels : original.labels.rootLabelSet original.data.layers = Finset.Icc 1 1 :=
    definition57ExactFAtRoot_rootLabelSet_eq (orbit M permutation).molecule
  have rootBefore := section5ActualRootsBeforeNonroots_of_Icc original 1 positiveLabels rootLabels
  have read : (nativeM M two supported permutation).molecule.labels.rootLabelSet
      (nativeData M two supported permutation).layers =
      (section5ActualOrderedRootNormalizedMolecule original).labels.rootLabelSet
        (section5ActualOrderedRootNormalizedMolecule original).data.layers :=
    (presentation M two supported permutation).noneIso.rootLabelSet_eq
  rw [section5ActualOrderedRootNormalizedMolecule_rootLabelSet original rootBefore,
    rootLineNumber_eq_of_rootLabelSet_eq_Icc original 1 rootLabels] at read
  exact read

private theorem nativeExactF :
    Definition57ExactIsFRepresentative parameters ell 1
      (nativeM M two supported permutation).molecule := by
  have regular := definition57ExactFAtRoot_canonicalComponentRestriction
    (owner M two supported permutation)
    (definition514ActualComponentSet (owner M two supported permutation)
      (marking M two supported permutation) none)
  change Definition57ExactIsFRepresentativeAtRoot parameters ell
    ((nativeM M two supported permutation).molecule.labels.rootLabelSet
      (nativeData M two supported permutation).layers)
    (nativeM M two supported permutation).molecule at regular
  rw [nativeRootLabels M two supported permutation] at regular
  exact (definition57ExactIsFRepresentativeAtRoot_Icc_iff parameters ell 1 _).mp regular

private theorem nativeLinkFree : (nativeData M two supported permutation).incidence.linkCount = 0 :=
  (presentation M two supported permutation).noneIso.linkCount_eq.trans supported.2

private theorem nativeClusterBounds :
    Definition57ExactEveryClusterWithinBounds parameters
      (nativeM M two supported permutation).molecule :=
  (definition57ExactFAtRoot_canonicalComponentRestriction (owner M two supported permutation)
    (definition514ActualComponentSet (owner M two supported permutation)
      (marking M two supported permutation) none)).1.2.2.2.2.1

private theorem nativeForest :
    Definition57ExactClusterGraphIsForest (nativeM M two supported permutation).molecule :=
  (definition514ActualComponentRestriction (owner M two supported permutation)
    (marking M two supported permutation) none).deletedClusterGraph_isForest_of_source
      (owner M two supported permutation).2.1.2.2.2.2.2

private theorem nativeLabelsFull :
    (nativeM M two supported permutation).molecule.labels.labelSet = Finset.Icc 1 (ambientCount M) :=
  (presentation M two supported permutation).noneIso.labelSet_eq.trans
    (section5ActualOrderedRootNormalizedMolecule_labelSet _)

private abbrev complement (d : ℕ) := Definition51ComplementConfiguration d
  (definition510Equation517LabeledMoleculeParticleSubset (ambientCount M)
    (nativeM M two supported permutation).molecule)

private theorem complementLabelEmpty : IsEmpty (Definition51ComplementLabel
    (definition510Equation517LabeledMoleculeParticleSubset (ambientCount M)
      (nativeM M two supported permutation).molecule)) :=
  ⟨fun label => label.property
    ((mem_definition510Equation517LabeledMoleculeParticleSubset_iff _ label.val).mpr
      ((nativeLabelsFull M two supported permutation).symm ▸ label.val.property))⟩

private abbrev originalM := sourceOriginalOneLayer (split M two supported permutation)
private abbrev originalSelected := markedActualOriginalComponents (split M two supported permutation)
  (small M two supported permutation) (marking M two supported permutation) none

private theorem originalSelectedAll : originalSelected M two supported permutation = Finset.univ := by
  let source := (originalM M two supported permutation).molecule
  let selected := originalSelected M two supported permutation
  let restricted := ComponentRestrictionConstruction.canonicalComponentRestrictionLabeledMolecule source selected
  let flat := markedActualFlattenPhysicalIso (split M two supported permutation)
    (small M two supported permutation) (marking M two supported permutation)
    (roots M two supported permutation) none
  have restrictedLabels : restricted.labels.labelSet = Finset.Icc 1 (ambientCount M) :=
    flat.labelSet_eq.trans (nativeLabelsFull M two supported permutation)
  have allLines (line : source.data.incidence.Line) :
      line ∈ source.data.linesInMoleculeComponents source.wellFormed.lineEndWellFormed selected := by
    have member : source.labels line ∈ restricted.labels.labelSet := by
      rw [restrictedLabels]
      exact definition510CreationTrace_labelBounds (originalM M two supported permutation)
        (split M two supported permutation).trace line
    obtain ⟨localLine, equal⟩ := (restricted.labels.mem_labelSet _).mp member
    let naming := componentRestrictionLineNaming
      source.data source.wellFormed selected
    let kept := naming.symm localLine
    have named := ComponentRestrictionConstruction.componentRestrictionLabeling_naming source selected kept
    change restricted.labels (naming kept) = source.labels kept.1 at named
    dsimp only [kept] at named
    rw [Equiv.apply_symm_apply] at named
    have read : kept.1 = line := source.labels.injective (named.symm.trans equal)
    simpa only [read] using kept.2
  apply Finset.eq_univ_iff_forall.mpr
  intro component
  obtain ⟨line, rfl⟩ := source.data.incidence.moleculeComponentOfLine_surjective
    source.wellFormed.linePathWellFormed component
  exact (source.data.mem_linesInMoleculeComponents_iff
    source.wellFormed.lineEndWellFormed selected line).mp (allLines line)

private def nativeOriginalPhysicalIso : PhysicalLabeledMoleculeIso
    (nativeM M two supported permutation).molecule (originalM M two supported permutation).molecule := by
  have flat := markedActualFlattenPhysicalIso (split M two supported permutation)
    (small M two supported permutation) (marking M two supported permutation)
    (roots M two supported permutation) none
  change PhysicalLabeledMoleculeIso (nativeM M two supported permutation).molecule
    (ComponentRestrictionConstruction.canonicalComponentRestrictionLabeledMolecule (originalM M two supported permutation).molecule
      (originalSelected M two supported permutation)) at flat
  rw [originalSelectedAll M two supported permutation] at flat
  exact flat.trans ((originalM M two supported permutation).molecule.canonicalComponentRestrictionAllPhysicalIso).symm

private theorem originalPhysicalF :
    Definition57PhysicalExactIsFRepresentative parameters ell 1
      (originalM M two supported permutation).molecule :=
  ((nativeOriginalPhysicalIso M two supported permutation).physicalExactIsFRepresentative_iff
    parameters ell 1).mpr
      ⟨nativeExactF M two supported permutation, nativeLinkFree M two supported permutation⟩

private def originalDataIso : MoleculeDataIso M.1.data
    (originalM M two supported permutation).molecule.data :=
  (dataIso M two supported permutation).trans (nativeOriginalPhysicalIso M two supported permutation).dataIso

private def physicalInitial {layer d : ℕ} (L : Definition57OneLayerMolecule layer)
    (tau : PositiveLayerWidth)
    (state : Definition73AllEdgeRealAssociatedVariables d L.molecule.data.incidence) :
    Configuration d L.molecule.data.incidence.lineCount :=
  rawBottomCoordinates L.molecule.wellFormed.lineEndWellFormed d
    (((layer : ℝ) - 1) * (tau.1 : ℝ)) (definition73BottomEndPhaseRestriction state.1)

private def ambientInitial {N layer d : ℕ} (L : Definition57OneLayerMolecule layer)
    (labelBounds : ∀ line, L.molecule.labels line ∈ Finset.Icc 1 N)
    (tau : PositiveLayerWidth)
    (state : Definition73AllEdgeRealAssociatedVariables d L.molecule.data.incidence) :
    Definition51FullConfiguration d N :=
  (canonicalProductCoordinates L labelBounds d).symm (physicalInitial L tau state, 0)

private theorem ambientInitial_line {N layer d : ℕ} (L : Definition57OneLayerMolecule layer)
    (labelBounds : ∀ line, L.molecule.labels line ∈ Finset.Icc 1 N)
    (tau : PositiveLayerWidth)
    (state : Definition73AllEdgeRealAssociatedVariables d L.molecule.data.incidence)
    (line : L.molecule.data.incidence.Line) :
    ambientInitial L labelBounds tau state ⟨L.molecule.labels line, labelBounds line⟩ =
      physicalInitial L tau state (Identity.equivFin line) := by
  have chart := congrArg Prod.fst ((canonicalProductCoordinates L labelBounds d).apply_symm_apply
    (physicalInitial L tau state, 0))
  rw [canonicalProductCoordinates_fst] at chart
  change canonicalPhysicalInput L labelBounds (ambientInitial L labelBounds tau state) =
    physicalInitial L tau state at chart
  have read := canonicalPhysicalInput_line L labelBounds (ambientInitial L labelBounds tau state) line
  rw [chart] at read
  exact read.symm

private theorem ambientInitial_transport {N layer d : ℕ}
    {first second : Definition57OneLayerMolecule layer}
    (firstBounds : ∀ line, first.molecule.labels line ∈ Finset.Icc 1 N)
    (secondBounds : ∀ line, second.molecule.labels line ∈ Finset.Icc 1 N)
    (iso : PhysicalLabeledMoleculeIso first.molecule second.molecule)
    (firstLabels : first.molecule.labels.labelSet = Finset.Icc 1 N)
    (tau : PositiveLayerWidth)
    (state : Definition73AllEdgeRealAssociatedVariables d first.molecule.data.incidence) :
    ambientInitial second secondBounds tau (iso.dataIso.incidenceIso.definition73RealStateMeasurableEquiv d state) =
      ambientInitial first firstBounds tau state := by
  funext label
  have member : label.1 ∈ first.molecule.labels.labelSet := firstLabels.symm ▸ label.2
  obtain ⟨line, sameLabel⟩ := (first.molecule.labels.mem_labelSet _).mp member
  have firstLabel : (⟨first.molecule.labels line, firstBounds line⟩ : Definition46ParticleLabel N) = label :=
    Subtype.ext sameLabel
  have secondLabel : (⟨second.molecule.labels (iso.dataIso.incidenceIso.lineEquiv line),
      secondBounds (iso.dataIso.incidenceIso.lineEquiv line)⟩ : Definition46ParticleLabel N) = label :=
    Subtype.ext ((iso.label_map line).trans sameLabel)
  have transport := congrFun (raw_bottomCoordinates_transport iso.dataIso
    first.molecule.wellFormed.lineEndWellFormed second.molecule.wellFormed.lineEndWellFormed
    (((layer : ℝ) - 1) * (tau.1 : ℝ)) state) (Identity.equivFin line)
  rw [iso.dataIso.configurationEquiv_apply, iso.dataIso.lineFinEquiv_apply] at transport
  have indexRead : Identity.equivFin.symm (Identity.equivFin line) = line :=
    Identity.equivFin.symm_apply_apply line
  rw [indexRead] at transport
  calc
    _ = physicalInitial second tau
        (iso.dataIso.incidenceIso.definition73RealStateMeasurableEquiv d state)
        (Identity.equivFin (iso.dataIso.incidenceIso.lineEquiv line)) := by
      rw [← secondLabel]
      exact ambientInitial_line second secondBounds tau _ _
    _ = physicalInitial first tau state (Identity.equivFin line) := by
      simpa only [Equiv.symm_apply_apply, physicalInitial, identity_equivFin_val] using transport
    _ = _ := by
      rw [← firstLabel]
      exact (ambientInitial_line first firstBounds tau state line).symm

private abbrev originalBounds := definition510CreationTrace_labelBounds
  (originalM M two supported permutation) (split M two supported permutation).trace

private theorem originalPhysicalInitial_read {d : ℕ} (tau : PositiveLayerWidth)
    (state : Definition73AllEdgeRealAssociatedVariables d M.1.data.incidence) :
    actualMixedOrbitPhysicalInitial M tau state =
      rawBottomCoordinates M.1.wellFormed.lineEndWellFormed d
        (((ell : ℝ) - 1) * (tau.1 : ℝ)) (definition73BottomEndPhaseRestriction state.1) := rfl

private theorem nativeWeight_physical_read {N layer rootCount d : ℕ}
    {caps : Definition57Parameters} {fits : rootCount ≤ N}
    (sourceSplit : Definition510Equation525526PhysicalSplitBoundary N layer rootCount caps fits)
    (sourceSmall : (definition510RootedTruncatedPenroseData (retainedBaseOriginal sourceSplit) fits).AllRootComponentsSmall
      caps.Lambda sourceSplit.source.2.1.1)
    (previous : Finset ℕ)
    (sourceRoots : Definition510Equation525PhysicalSourceHasPaperRoots sourceSplit.source)
    (part : Option (Definition514SingleRoot ((canonicalSourceSplit sourceSplit).retainedOwnerMolecule sourceSmall) previous))
    (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
    (state : Definition73AllEdgeRealAssociatedVariables d
      (definition514ActualComponentOneLayerMolecule ((canonicalSourceSplit sourceSplit).retainedOwnerMolecule sourceSmall)
        previous part).molecule.data.incidence) :
    markedActualNativeLocalWeight sourceSplit sourceSmall previous sourceRoots hd positive tau part
        (physicalInitial
          (definition514ActualComponentOneLayerMolecule ((canonicalSourceSplit sourceSplit).retainedOwnerMolecule sourceSmall)
            previous part) tau state) =
      markedActualComponentLocalWeight sourceSplit sourceSmall previous sourceRoots hd positive tau part
        (ambientInitial
          (definition514ActualComponentOneLayerMolecule ((canonicalSourceSplit sourceSplit).retainedOwnerMolecule sourceSmall)
            previous part)
          (markedActualComponentBounds sourceSplit sourceSmall previous sourceRoots part) tau state) := rfl

private theorem realState_trans {first second third : MoleculeData} {d : ℕ}
    (left : MoleculeDataIso first second) (right : MoleculeDataIso second third)
    (state : Definition73AllEdgeRealAssociatedVariables d first.incidence) :
    (left.trans right).incidenceIso.definition73RealStateMeasurableEquiv d state =
      right.incidenceIso.definition73RealStateMeasurableEquiv d
        (left.incidenceIso.definition73RealStateMeasurableEquiv d state) := by
  apply Prod.ext
  · funext edge
    obtain ⟨original, rfl⟩ := (left.trans right).incidenceIso.edgeEquiv.surjective edge
    rw [(left.trans right).incidenceIso.definition73RealStateMeasurableEquiv_phase]
    change state.1 original =
      (right.incidenceIso.definition73RealStateMeasurableEquiv d
        (left.incidenceIso.definition73RealStateMeasurableEquiv d state)).1
        (right.incidenceIso.edgeEquiv (left.incidenceIso.edgeEquiv original))
    rw [right.incidenceIso.definition73RealStateMeasurableEquiv_phase,
      left.incidenceIso.definition73RealStateMeasurableEquiv_phase]
  · funext atom
    obtain ⟨original, rfl⟩ := (left.trans right).incidenceIso.atomEquiv.surjective atom
    rw [(left.trans right).incidenceIso.definition73RealStateMeasurableEquiv_time]
    change state.2 original =
      (right.incidenceIso.definition73RealStateMeasurableEquiv d
        (left.incidenceIso.definition73RealStateMeasurableEquiv d state)).2
        (right.incidenceIso.atomEquiv (left.incidenceIso.atomEquiv original))
    rw [right.incidenceIso.definition73RealStateMeasurableEquiv_time,
      left.incidenceIso.definition73RealStateMeasurableEquiv_time]

private theorem mask_read_native {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (tau : PositiveLayerWidth)
    (state : Definition73AllEdgeRealAssociatedVariables d M.1.data.incidence) :
    actualMixedOrbitMask M two supported permutation hd positive tau state =
      markedActualComponentLocalWeight (split M two supported permutation) (small M two supported permutation)
        (marking M two supported permutation) (roots M two supported permutation) hd positive tau none
        (ambientInitial (nativeM M two supported permutation) (bounds M two supported permutation)
          tau ((dataIso M two supported permutation).incidenceIso.definition73RealStateMeasurableEquiv d state)) := by
  let nativeState := (dataIso M two supported permutation).incidenceIso.definition73RealStateMeasurableEquiv d state
  have physicalRead : ((dataIso M two supported permutation).configurationEquiv d).symm
      (actualMixedOrbitPhysicalInitial M tau state) = physicalInitial (nativeM M two supported permutation) tau nativeState := by
    rw [originalPhysicalInitial_read M tau state]
    exact raw_inverse_bottomCoordinates_transport (dataIso M two supported permutation)
      M.1.wellFormed.lineEndWellFormed (nativeM M two supported permutation).molecule.wellFormed.lineEndWellFormed
      (((ell : ℝ) - 1) * (tau.1 : ℝ)) state
  unfold actualMixedOrbitMask
  change markedActualNativeLocalWeight (split M two supported permutation) (small M two supported permutation)
    (marking M two supported permutation) (roots M two supported permutation) hd positive tau none
      (((dataIso M two supported permutation).configurationEquiv d).symm
        (actualMixedOrbitPhysicalInitial M tau state)) = _
  rw [physicalRead]
  exact nativeWeight_physical_read (split M two supported permutation) (small M two supported permutation)
    (marking M two supported permutation) (roots M two supported permutation) none hd positive tau nativeState

private theorem mask_read_original {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (tau : PositiveLayerWidth)
    (state : Definition73AllEdgeRealAssociatedVariables d M.1.data.incidence) :
    actualMixedOrbitMask M two supported permutation hd positive tau state =
      markedActualComponentLocalWeight (split M two supported permutation) (small M two supported permutation)
        (marking M two supported permutation) (roots M two supported permutation) hd positive tau none
        (ambientInitial (originalM M two supported permutation) (originalBounds M two supported permutation)
          tau ((originalDataIso M two supported permutation).incidenceIso.definition73RealStateMeasurableEquiv d state)) := by
  rw [mask_read_native M two supported permutation hd positive tau state]
  have ambientRead := ambientInitial_transport (bounds M two supported permutation)
    (originalBounds M two supported permutation) (nativeOriginalPhysicalIso M two supported permutation)
    (nativeLabelsFull M two supported permutation) tau
    ((dataIso M two supported permutation).incidenceIso.definition73RealStateMeasurableEquiv d state)
  have stateRead := realState_trans (dataIso M two supported permutation)
    (nativeOriginalPhysicalIso M two supported permutation).dataIso state
  change (originalDataIso M two supported permutation).incidenceIso.definition73RealStateMeasurableEquiv d state = _ at stateRead
  rw [stateRead]
  rw [ambientRead]

private abbrev originalDeleted := (split M two supported permutation).trace.allODeletedCMolecule
private abbrev originalBoundary := definition510CreationTrace_carrierBoundary
  (originalM M two supported permutation) (split M two supported permutation).trace
private abbrev originalForest := (originalPhysicalF M two supported permutation).1.1.2.2.2.2.2
private abbrev originalIndex := definition57ExactPaperOAtomIndexing_of_forest
  (originalM M two supported permutation) (originalForest M two supported permutation)
private abbrev nativeIndex := definition57ExactPaperOAtomIndexing_of_forest
  (nativeM M two supported permutation) (nativeForest M two supported permutation)

private theorem originalLabelsFull :
    (originalM M two supported permutation).molecule.labels.labelSet = Finset.Icc 1 (ambientCount M) :=
  (split M two supported permutation).trace.target_labelSet_eq_full

private theorem originalComplementLabelEmpty : IsEmpty (Definition51ComplementLabel
    (definition510Equation517LabeledMoleculeParticleSubset (ambientCount M)
      (originalM M two supported permutation).molecule)) :=
  ⟨fun label => label.property
    ((mem_definition510Equation517LabeledMoleculeParticleSubset_iff _ label.val).mpr
      ((originalLabelsFull M two supported permutation).symm ▸ label.val.property))⟩

private theorem ae_original_emptyComplement {d : ℕ} (epsilon : ℝ) (tau : PositiveLayerWidth)
    (schedule : (originalM M two supported permutation).molecule.data.incidence.Definition73AtomLinearization)
    (presentations : (originalM M two supported permutation).molecule.data.incidence.Definition73AtomBranchPresentationFamily)
    {predicate : Definition73AllEdgeRealAssociatedVariables d
        (originalM M two supported permutation).molecule.data.incidence ×
      Definition51ComplementConfiguration d
        (definition510Equation517LabeledMoleculeParticleSubset (ambientCount M)
          (originalM M two supported permutation).molecule) → Prop}
    (good : ∀ᵐ input ∂(((schedule.definition73ScheduledRegularJointMeasure presentations epsilon).restrict
        {state | state.2 ∈ definition73RealAssociatedTimeDomain
          (originalM M two supported permutation).molecule.data.layers tau}).prod volume), predicate input) :
    ∀ᵐ state ∂((schedule.definition73ScheduledRegularJointMeasure presentations epsilon).restrict
        {input | input.2 ∈ definition73RealAssociatedTimeDomain
          (originalM M two supported permutation).molecule.data.layers tau}), predicate (state, 0) := by
  letI := originalComplementLabelEmpty M two supported permutation
  letI : SFinite (schedule.definition73ScheduledRegularJointMeasure (d := d) presentations epsilon) :=
    schedule.sFinite_definition73ScheduledRegularJointMeasure presentations epsilon
  letI : SigmaFinite (volume : Measure (PhasePoint d)) := by
    change SigmaFinite ((volume : Measure (Position d)).prod (volume : Measure (Velocity d)))
    infer_instance
  letI : SigmaFinite (volume : Measure (Definition51ComplementConfiguration d
      (definition510Equation517LabeledMoleculeParticleSubset (ambientCount M)
        (originalM M two supported permutation).molecule))) := Measure.pi.sigmaFinite _
  have sections := Measure.ae_ae_of_ae_prod good
  rw [Measure.volume_pi_eq_dirac (0 : Definition51ComplementConfiguration d
    (definition510Equation517LabeledMoleculeParticleSubset (ambientCount M)
      (originalM M two supported permutation).molecule))] at sections
  simpa only [ae_dirac_eq, Filter.eventually_pure] using sections

private theorem body_read_original {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (tau : PositiveLayerWidth) (initial : Definition51FullConfiguration d (ambientCount M)) :
    clusterSupportIndicator (nativeM M two supported permutation) (boundary M two supported permutation)
        hd positive parameters.Lambda parameters.Gamma tau.1 initial =
      clusterSupportIndicator (originalM M two supported permutation) (originalBoundary M two supported permutation)
        hd positive parameters.Lambda parameters.Gamma tau.1 initial := by
  exact canonicalPhysical_clusterSupport_eq
      (first := nativeM M two supported permutation) (second := originalM M two supported permutation)
      (deleted M two supported permutation)
      (originalDeleted M two supported permutation) (bounds M two supported permutation)
      (originalBounds M two supported permutation) (nativeOriginalPhysicalIso M two supported permutation)
      hd positive parameters.Lambda parameters.Gamma tau.1 initial

private theorem ordered_read_original {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (tau : PositiveLayerWidth) (initial : Definition51FullConfiguration d (ambientCount M)) :
    paperOrderedContactEvent (nativeM M two supported permutation) (boundary M two supported permutation)
        hd positive parameters.Lambda parameters.Gamma tau.1 (nativeIndex M two supported permutation) initial ↔
      paperOrderedContactEvent (originalM M two supported permutation) (originalBoundary M two supported permutation)
        hd positive parameters.Lambda parameters.Gamma tau.1 (originalIndex M two supported permutation) initial := by
  exact paperOrderedContactEvent_canonicalPhysical_iff
      (first := nativeM M two supported permutation) (second := originalM M two supported permutation)
      hd positive parameters.Lambda parameters.Gamma tau.1
      (deleted M two supported permutation) (originalDeleted M two supported permutation)
      (bounds M two supported permutation) (originalBounds M two supported permutation)
      (nativeOriginalPhysicalIso M two supported permutation) (nativeIndex M two supported permutation)
      (originalIndex M two supported permutation) initial

private theorem allowed_failure_full {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (tau : PositiveLayerWidth) (initial : Definition51FullConfiguration d (ambientCount M))
    (failed : markedActualAllowedMultiplier (canonicalSourceSplit (split M two supported permutation))
      (small M two supported permutation) (marking M two supported permutation) hd positive tau.1 initial none = 0) :
    (∏ overlap ∈ definition510PenroseAllowedPrime
        (retainedBaseOriginal (canonicalSourceSplit (split M two supported permutation)))
        _ parameters.Lambda two (canonicalSourceSplit (split M two supported permutation)).source.2.1,
      possibleOverlapNoninteractionFactor
        (retainedBaseOriginal (canonicalSourceSplit (split M two supported permutation)))
        hd positive parameters.Lambda parameters.Gamma tau.1 overlap initial) = 0 := by
  exact marked_allowed_failure_full (canonicalSourceSplit (split M two supported permutation))
    (small M two supported permutation) (marking M two supported permutation) none hd positive tau.1 initial failed

private theorem body_eq_one {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (tau : PositiveLayerWidth) (initial : Definition51FullConfiguration d (ambientCount M))
    (active : clusterSupportIndicator (nativeM M two supported permutation) (boundary M two supported permutation)
      hd positive parameters.Lambda parameters.Gamma tau.1 initial ≠ 0) :
    clusterSupportIndicator (nativeM M two supported permutation) (boundary M two supported permutation)
      hd positive parameters.Lambda parameters.Gamma tau.1 initial = 1 := by
  have events := (clusterSupportIndicator_ne_zero_iff _ _ hd positive
    parameters.Lambda parameters.Gamma tau.1 initial).mp active
  unfold clusterSupportIndicator
  apply Finset.prod_eq_one
  intro cluster _
  exact ite_eq_left (events cluster)

private theorem allowed_eq_one {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (tau : PositiveLayerWidth) (initial : Definition51FullConfiguration d (ambientCount M))
    (active : markedActualAllowedMultiplier (canonicalSourceSplit (split M two supported permutation))
      (small M two supported permutation) (marking M two supported permutation) hd positive tau.1 initial none ≠ 0) :
    markedActualAllowedMultiplier (canonicalSourceSplit (split M two supported permutation))
      (small M two supported permutation) (marking M two supported permutation) hd positive tau.1 initial none = 1 := by
  unfold markedActualAllowedMultiplier at active ⊢
  have each := Finset.prod_ne_zero_iff.mp active
  apply Finset.prod_eq_one
  intro overlap member
  have nonzero := each overlap member
  unfold restrictedCBaseNoninteractionFactor at nonzero ⊢
  exact noninteraction_eq_one nonzero

private theorem ae_original_weight_failure_contact {d : ℕ}
    {earlier : MoleculeData.Definition320TParameters}
    (agreement : Definition57320ExactTParameterAgreement parameters ell earlier)
    (rhoZero : M.1.data.incidence.recollisionNumber M.1.wellFormed.bondOrientation Finset.univ = 0)
    (particleCap : M.1.data.incidence.lineCount < earlier.clusterCap)
    (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
    (schedule : (originalM M two supported permutation).molecule.data.incidence.Definition73AtomLinearization)
    (presentations : (originalM M two supported permutation).molecule.data.incidence.Definition73AtomBranchPresentationFamily) :
    ∀ᵐ state ∂((schedule.definition73ScheduledRegularJointMeasure presentations epsilon).restrict
      {input | input.2 ∈ definition73RealAssociatedTimeDomain
        (originalM M two supported permutation).molecule.data.layers tau}),
      markedActualComponentLocalWeight (split M two supported permutation) (small M two supported permutation)
          (marking M two supported permutation) (roots M two supported permutation) hd positive tau none
          (ambientInitial (originalM M two supported permutation) (originalBounds M two supported permutation) tau state) ≠
        overlapAtomSign (nativeData M two supported permutation) →
      ∃ edges : Fin 2 → (originalM M two supported permutation).molecule.data.incidence.Edge,
        (originalM M two supported permutation).molecule.data.incidence.lineOfEdge (edges 0) ≠
          (originalM M two supported permutation).molecule.data.incidence.lineOfEdge (edges 1) ∧
        ∃ query : ℝ≥0, (∀ atom, (query : ℝ) ≠ state.2 atom) ∧
          ActualContactORegularExtensionMajorant.qualifiedContactAt
            (originalM M two supported permutation).molecule.data edges epsilon tau state query := by
  let source := originalM M two supported permutation
  have sourceNumbers := numerical_transport (source := M.1) (target := source.molecule) (earlier := earlier)
    (originalDataIso M two supported permutation) rhoZero particleCap
  let base := retainedBaseOriginal (split M two supported permutation)
  let fits : M.1.data.layers.rootLineNumber ≤ ambientCount M := by
    change M.1.data.layers.rootLineNumber ≤ M.1.data.incidence.particleLineNumber
    have partition := M.1.data.layers.rootLineNumber_add_nonrootLineNumber
    omega
  have rootCount : M.1.data.layers.rootLineNumber = 1 :=
    rootLineNumber_eq_of_rootLabelSet_eq_Icc M.1 1 M.2.1.2.2.1
  have one_le_N : 1 ≤ ambientCount M := rootCount ▸ fits
  let oldForest : Definition510SelectionForest base fits parameters.Lambda :=
    (split M two supported permutation).source.2.1
  have recast : ∀ (s : ℕ) (bound : s ≤ ambientCount M)
      (forest : Definition510SelectionForest base bound parameters.Lambda), s = 1 →
      forest.1 ∈ (definition510RootedTruncatedPenroseData base one_le_N).selectionRange
        parameters.Lambda (definition510PossibleOverlapSet base) := by
    intro s bound forest same
    subst s
    exact forest.2
  let forestOne : Definition510SelectionForest base one_le_N parameters.Lambda :=
    ⟨oldForest.1, recast _ fits oldForest rootCount⟩
  let scheduleOne : Definition510OverlapSchedule base forestOne.1 :=
    (split M two supported permutation).schedule
  let traceOne : Definition510CreationTrace base forestOne.1 scheduleOne source.molecule :=
    (split M two supported permutation).trace
  have allowedRecast : ∀ (s : ℕ) (bound : s ≤ ambientCount M)
      (forest : Definition510SelectionForest base bound parameters.Lambda) (same : s = 1),
      definition510PenroseAllowedPrime base bound parameters.Lambda two forest =
        definition510PenroseAllowedPrime base one_le_N parameters.Lambda two
          ⟨forest.1, recast s bound forest same⟩ := by
    intro s bound forest same
    subst s
    rfl
  have failures := ae_original_emptyComplement M two supported permutation epsilon tau schedule presentations
    (ae_originalExactCluster_BODY_failure_extraPrecollision source (originalDeleted M two supported permutation)
      parameters (originalPhysicalF M two supported permutation).1.1.2.2.2.2.1
      (originalBounds M two supported permutation) hd positive tau schedule presentations)
  have orders := ae_original_emptyComplement M two supported permutation epsilon tau schedule presentations
    (Section14ActualFullSourceLeadingOrderedContact.ae_originalFullSourceLeading_BODY_orderedContact
      (earlier := earlier) base source traceOne sourceNumbers.1 sourceNumbers.2 hd positive tau schedule presentations
      (originalIndex M two supported permutation))
  have allowed := ae_original_emptyComplement M two supported permutation epsilon tau schedule presentations
    (ae_originalRegular_BODY_allowedPrime_failure_qualifiedContact base source one_le_N
      parameters.Lambda parameters.Gamma two forestOne traceOne hd positive tau schedule presentations)
  have qualifications :=
    Section14ActualOriginalExtraContactInsertionQualifications.ae_originalTforest_extraContact_insertionQualifications
      source (originalDeleted M two supported permutation) (originalForest M two supported permutation)
      (originalBounds M two supported permutation) hd positive tau schedule presentations
  filter_upwards [failures, orders, allowed, qualifications] with state failure order allowedContact qualification
  intro mismatch
  let initial := ambientInitial source (originalBounds M two supported permutation) tau state
  have bodyRead := body_read_original M two supported permutation hd positive tau initial
  by_cases bodyZero : clusterSupportIndicator source (originalBoundary M two supported permutation)
      hd positive parameters.Lambda parameters.Gamma tau.1 initial = 0
  · obtain ⟨cluster, time, pair, afterZero, before, precollision, missing⟩ := failure bodyZero
    obtain ⟨edges, _edgeDistinct, lineDistinct, _clusters, _pairRead,
      cells, separated, upperStrict, _insertable, incoming, radius, window⟩ :=
        qualification.2.2.2 cluster time pair afterZero before precollision missing
    exact ⟨edges, lineDistinct,
      Section14ActualOriginalExtraContactInsertionQualifications.originalExtraContactClock (ell := ell) tau time,
      separated, window, cells, upperStrict, incoming, radius⟩
  · by_cases allowedZero : markedActualAllowedMultiplier (canonicalSourceSplit (split M two supported permutation))
        (small M two supported permutation) (marking M two supported permutation) hd positive tau.1 initial none = 0
    · have fullZero := allowed_failure_full M two supported permutation hd positive tau initial allowedZero
      change (∏ overlap ∈ definition510PenroseAllowedPrime base fits parameters.Lambda two oldForest,
        possibleOverlapNoninteractionFactor base hd positive parameters.Lambda parameters.Gamma tau.1 overlap initial) = 0
        at fullZero
      rw [allowedRecast _ fits oldForest rootCount] at fullZero
      exact allowedContact bodyZero fullZero
    · have nativeBody : clusterSupportIndicator (nativeM M two supported permutation) (boundary M two supported permutation)
          hd positive parameters.Lambda parameters.Gamma tau.1 initial ≠ 0 := by
        rw [bodyRead]
        exact bodyZero
      have earlierBody : clusterSupportIndicator source (originalBoundary M two supported permutation)
          hd positive earlier.clusterCap earlier.recollisionCap tau.1 initial ≠ 0 := by
        simpa only [agreement.clusterCap_eq, agreement.recollisionCap_eq] using bodyZero
      obtain ⟨times, _clocks, ordered⟩ := order earlierBody
      have sourceOrderEarlier : paperOrderedContactEvent source (originalBoundary M two supported permutation)
          hd positive earlier.clusterCap earlier.recollisionCap tau.1 (originalIndex M two supported permutation) initial :=
        ⟨times, ordered⟩
      have sourceOrder : paperOrderedContactEvent source (originalBoundary M two supported permutation)
          hd positive parameters.Lambda parameters.Gamma tau.1 (originalIndex M two supported permutation) initial := by
        simpa only [agreement.clusterCap_eq, agreement.recollisionCap_eq] using sourceOrderEarlier
      have nativeOrder := (ordered_read_original M two supported permutation hd positive tau initial).mpr sourceOrder
      have orderOne := (definition57PropositionIndicator_eq_one_iff _).mpr nativeOrder
      have bodyOne := body_eq_one M two supported permutation hd positive tau initial nativeBody
      have allowedOne := allowed_eq_one M two supported permutation hd positive tau initial allowedZero
      exfalso
      apply mismatch
      change overlapAtomSign (nativeData M two supported permutation) *
        (clusterSupportIndicator (nativeM M two supported permutation) (boundary M two supported permutation)
          hd positive parameters.Lambda parameters.Gamma tau.1 initial *
          definition57PropositionIndicator (paperOrderedContactEvent
            (nativeM M two supported permutation) (boundary M two supported permutation)
            hd positive parameters.Lambda parameters.Gamma tau.1 (nativeIndex M two supported permutation) initial)) *
        markedActualAllowedMultiplier (canonicalSourceSplit (split M two supported permutation))
          (small M two supported permutation) (marking M two supported permutation) hd positive tau.1 initial none = _
      rw [bodyOne, orderOne, allowedOne, one_mul, mul_one, mul_one]

/-- Every nonzero actual leading mask residual is covered on the ORIGINAL
whole joint time domain by a qualified new contact on different original
lines. All old clocks are avoided, with the same phases, width and epsilon.
The genuine paper-boundary leading condition is produced from the original
numerical branch. Neither the cover nor any target BODY, ordering, gate or
budget is a caller premise. -/
theorem ae_actualFullSourceLeading_residual_qualifiedContact
    {d : ℕ} {earlier : MoleculeData.Definition320TParameters}
    (agreement : Definition57320ExactTParameterAgreement parameters ell earlier)
    (hasAtom : Nonempty M.1.data.incidence.Atom)
    (rhoZero : M.1.data.incidence.recollisionNumber M.1.wellFormed.bondOrientation Finset.univ = 0)
    (particleCap : M.1.data.incidence.lineCount < earlier.clusterCap)
    (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
    (schedule : M.1.data.incidence.Definition73AtomLinearization)
    (presentations : M.1.data.incidence.Definition73AtomBranchPresentationFamily) :
    ∀ᵐ state ∂((schedule.definition73ScheduledRegularJointMeasure presentations epsilon).restrict
      {input | input.2 ∈ definition73RealAssociatedTimeDomain M.1.data.layers tau}),
      |actualMixedOrbitMask M two supported permutation hd positive tau state - overlapAtomSign M.1.data| ≠ 0 →
      ∃ edges : Fin 2 → M.1.data.incidence.Edge,
        M.1.data.incidence.lineOfEdge (edges 0) ≠ M.1.data.incidence.lineOfEdge (edges 1) ∧
        ∃ query : ℝ≥0, (∀ atom, (query : ℝ) ≠ state.2 atom) ∧
          ActualContactORegularExtensionMajorant.qualifiedContactAt M.1.data edges epsilon tau state query := by
  have paperLeading :=
    (Section14ActualLeadingFullSourceBridge.actualLeadingFullSourceBoundary_leading_iff
      M supported hasAtom earlier agreement).mpr ⟨rhoZero, particleCap⟩
  have sourceNumbers :=
    (Section14ActualLeadingFullSourceBridge.actualLeadingFullSourceBoundary_leading_iff
      M supported hasAtom earlier agreement).mp paperLeading
  let target := originalM M two supported permutation
  let iso := originalDataIso M two supported permutation
  let targetSchedule := target.molecule.wellFormed.parentAcyclic.definition73AtomLinearization
  let targetPresentations := target.molecule.wellFormed.definition73AtomBranchPresentationFamily
  have transport : MeasurePreserving (iso.incidenceIso.definition73RealStateMeasurableEquiv d)
      ((schedule.definition73ScheduledRegularJointMeasure presentations epsilon).restrict
        {input | input.2 ∈ definition73RealAssociatedTimeDomain M.1.data.layers tau})
      ((targetSchedule.definition73ScheduledRegularJointMeasure targetPresentations epsilon).restrict
        {input | input.2 ∈ definition73RealAssociatedTimeDomain target.molecule.data.layers tau}) :=
    ⟨(iso.incidenceIso.definition73RealStateMeasurableEquiv d).measurable,
      iso.definition73ScheduledRegularJointMeasure_restrict_domain_map_realStateMeasurableEquiv_eq
        M.1.wellFormed.linePathWellFormed schedule targetSchedule presentations targetPresentations epsilon tau⟩
  have contacts := transport.quasiMeasurePreserving.ae
    (ae_original_weight_failure_contact M two supported permutation agreement sourceNumbers.1 sourceNumbers.2 hd positive tau
      targetSchedule targetPresentations)
  filter_upwards [contacts] with state cover
  intro residual
  have mismatch : actualMixedOrbitMask M two supported permutation hd positive tau state ≠ overlapAtomSign M.1.data := by
    intro equal
    rw [equal, sub_self, abs_zero] at residual
    exact residual rfl
  have weightMismatch : markedActualComponentLocalWeight (split M two supported permutation)
      (small M two supported permutation) (marking M two supported permutation)
      (roots M two supported permutation) hd positive tau none
      (ambientInitial target (originalBounds M two supported permutation) tau
        (iso.incidenceIso.definition73RealStateMeasurableEquiv d state)) ≠
        overlapAtomSign (nativeData M two supported permutation) := by
    rw [← mask_read_original M two supported permutation hd positive tau state,
      overlapAtomSign_eq_of_moleculeDataIso (dataIso M two supported permutation)]
    exact mismatch
  obtain ⟨edges, lineDistinct, query, separated, qualified⟩ := cover weightMismatch
  let originalEdges := iso.incidenceIso.edgeEquiv.symm ∘ edges
  have mappedEdges : iso.incidenceIso.edgeEquiv ∘ originalEdges = edges := by
    funext i
    exact iso.incidenceIso.edgeEquiv.apply_symm_apply (edges i)
  refine ⟨originalEdges, ?_, query, ?_, ?_⟩
  · intro equal
    apply lineDistinct
    have mapped := congrArg iso.incidenceIso.lineEquiv equal
    simpa only [originalEdges, Function.comp_apply, ← iso.incidenceIso.lineOfEdge_map,
      Equiv.apply_symm_apply] using mapped
  · intro atom
    simpa only [iso.incidenceIso.definition73RealStateMeasurableEquiv_time] using
      separated (iso.incidenceIso.atomEquiv atom)
  · apply (qualifiedContactAt_map iso originalEdges epsilon tau state query).mp
    rw [mappedEdges]
    exact qualified

end

end Boltzmann.Main.Section14ActualFullSourceLeadingResidualContactCover
