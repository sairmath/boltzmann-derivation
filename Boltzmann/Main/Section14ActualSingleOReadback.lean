module

public import Boltzmann.HardSphere.Section14ActualSingleOPairCoordinates
public import Boltzmann.Main.Section14ActualSingleOPaperRow
public import Boltzmann.Kinetic.Mass
public import Mathlib.Algebra.BigOperators.Fin

/-!
# The original actual single-O orbit row equals its native paper row

The same none-presentation data isomorphism transports the epsilon factor,
the entire input tensor and the root/nonroot configuration. The original
one-atom F geometry supplies one root and one nonroot line. Its nonroot
phase reader preserves the literal product volume; a free shear then
identifies the original contact integral at every root phase.

The actual physical pair is read through its genuine particle labels and
cluster realization by the pair-coordinate predecessor. Its proved branch
swap preserves the same strict incoming clock. The existing whole-output
operator law reaches phase volume only through the Orbit predecessor's
root/nonroot MP and Fubini argument. No prescribed fiber is substituted in
an ambient AE statement, and no operator, kernel or row equality is an input.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Main.Section14ActualSingleOReadback

open Classical MeasureTheory Boltzmann.Molecule Boltzmann.HardSphere
open Section5ActualAE.Topological Section14ActualSingleOOrbit
open Section14ActualSingleOPairCoordinates Section14ActualSingleOPaperRow
open Boltzmann.Estimates.Section14ActualFNativePaperStep
open scoped BigOperators

noncomputable section

private def allMarked {parameters : Definition57Parameters} {ell : ℕ}
    (M : Definition57ExactF parameters ell 1) :
    Definition514MarkedExactFAtRoot parameters ell (Finset.Icc 1 1) where
  molecule := ⟨M.1, (definition57ExactIsFRepresentativeAtRoot_Icc_iff parameters ell 1 M.1).mpr M.2⟩
  previousLabels := M.1.labels.labelSet
  previousLabels_subset := Finset.Subset.refl _

variable {parameters : Definition57Parameters} {ell : ℕ}
  (M : Definition57ExactF parameters ell 1) (two : 2 ≤ parameters.Lambda)
  (supported : M.1.data.IsFull ∧ M.1.data.incidence.linkCount = 0)
  (permutation : NonrootLinePermutation
    (definition514QNormalizedMarkedExactFAtRoot (allMarked M)).molecule.1)

private abbrev presentation := actualSingleOOrbitPresentation M two supported permutation
private abbrev nativeData := (presentation M two supported permutation).markedNone.molecule.1.data
private def dataIso : MoleculeDataIso M.1.data (nativeData M two supported permutation) :=
  (presentation M two supported permutation).noneIso.dataIso

private def sourceRoot : RootLine M.1.data.layers :=
  let uniqueRoot := (definition57RootLabelsAreInitialSegment_one_iff M.1).mp M.2.1.2.2.1
  ⟨M.1.section14RootLine uniqueRoot, M.1.section14RootLine_isRoot uniqueRoot⟩

private theorem nonroot_card_one (one : M.1.data.incidence.atomCount = 1) :
    Fintype.card (NonrootLine M.1.data.layers) = 1 := by
  let uniqueRoot := (definition57RootLabelsAreInitialSegment_one_iff M.1).mp M.2.1.2.2.1
  have rootCard : Fintype.card (RootLine M.1.data.layers) = 1 :=
    Fintype.card_eq_one_iff.mpr
      ⟨sourceRoot M, fun root => Subtype.ext (uniqueRoot.1.unique root.2 (sourceRoot M).2)⟩
  have roots : M.1.data.layers.rootLineNumber = 1 := by
    simpa only [fintypeCard_rootLine] using rootCard
  have partition := M.1.data.layers.rootLineNumber_add_nonrootLineNumber
  rw [roots, M.1.data.incidence.particleLineNumber_eq_lineCount,
    Section14ActualOneAtomGeometry.actualF_oneAtom_lineCount M one] at partition
  rw [fintypeCard_nonrootLine]
  omega

private def sourceNonroot (one : M.1.data.incidence.atomCount = 1) :
    NonrootLine M.1.data.layers :=
  Classical.choose (Fintype.card_eq_one_iff.mp (nonroot_card_one M one))

private theorem sourceNonroot_unique (one : M.1.data.incidence.atomCount = 1)
    (line : NonrootLine M.1.data.layers) : line = sourceNonroot M one :=
  Classical.choose_spec (Fintype.card_eq_one_iff.mp (nonroot_card_one M one)) line

private theorem source_line_cases (one : M.1.data.incidence.atomCount = 1)
    (line : M.1.data.incidence.Line) :
    line = (sourceRoot M).1 ∨ line = (sourceNonroot M one).1 := by
  by_cases root : M.1.data.layers.IsRootLine line
  · left
    exact ((definition57RootLabelsAreInitialSegment_one_iff M.1).mp M.2.1.2.2.1).1.unique
      root (sourceRoot M).2
  · right
    exact congrArg Subtype.val (sourceNonroot_unique M one ⟨line, root⟩)

private theorem source_root_ne_nonroot (one : M.1.data.incidence.atomCount = 1) :
    (sourceRoot M).1 ≠ (sourceNonroot M one).1 := by
  intro same
  exact (sourceNonroot M one).2 (same ▸ (sourceRoot M).2)

private def sourceLinePairEquiv (one : M.1.data.incidence.atomCount = 1) :
    Fin 2 ≃ M.1.data.incidence.Line := by
  let lineAt : Fin 2 → M.1.data.incidence.Line :=
    fun slot => if slot = 0 then (sourceRoot M).1 else (sourceNonroot M one).1
  have injective : Function.Injective lineAt := by
    intro first second same
    fin_cases first <;> fin_cases second
    · rfl
    · exact (source_root_ne_nonroot M one (by simpa [lineAt] using same)).elim
    · exact (source_root_ne_nonroot M one (by simpa [lineAt] using same.symm)).elim
    · rfl
  have surjective : Function.Surjective lineAt := by
    intro line
    rcases source_line_cases M one line with root | nonroot
    · exact ⟨0, by simpa [lineAt] using root.symm⟩
    · exact ⟨1, by simpa [lineAt] using nonroot.symm⟩
  exact Equiv.ofBijective lineAt ⟨injective, surjective⟩

private theorem source_tensor_read (one : M.1.data.incidence.atomCount = 1)
    {d : ℕ} (g : PhasePoint d → ℝ)
    (initial : Configuration d M.1.data.incidence.lineCount) :
    (∏ line : M.1.data.incidence.Line, g (initial line.val)) =
      g (initial (sourceRoot M).1.val) * g (initial (sourceNonroot M one).1.val) := by
  rw [← (sourceLinePairEquiv M one).prod_comp]
  rw [Fin.prod_univ_two]
  simp [sourceLinePairEquiv]

private theorem nonroot_phase_measurePreserving
    (one : M.1.data.incidence.atomCount = 1) (d : ℕ) :
    MeasurePreserving (fun nonroot : MoleculeNonrootConfiguration d M.1.data =>
      nonroot (sourceNonroot M one)) volume volume := by
  letI : Unique (NonrootLine M.1.data.layers) :=
    { default := sourceNonroot M one
      uniq := sourceNonroot_unique M one }
  letI : Fintype (NonrootLine M.1.data.layers) := Subtype.fintype _
  have preserving := volume_preserving_funUnique (NonrootLine M.1.data.layers) (PhasePoint d)
  have fintypeSame : (Unique.fintype : Fintype (NonrootLine M.1.data.layers)) =
      Subtype.fintype _ := Subsingleton.elim _ _
  rw [fintypeSame] at preserving
  exact preserving

private theorem integral_nonroot_phase
    (one : M.1.data.incidence.atomCount = 1) {d : ℕ}
    (f : PhasePoint d → ℝ) :
    (∫ nonroot : MoleculeNonrootConfiguration d M.1.data,
      f (nonroot (sourceNonroot M one)) ∂volume) = ∫ other, f other ∂volume := by
  letI : Unique (NonrootLine M.1.data.layers) :=
    { default := sourceNonroot M one
      uniq := sourceNonroot_unique M one }
  let chart := MeasurableEquiv.funUnique (NonrootLine M.1.data.layers) (PhasePoint d)
  exact (nonroot_phase_measurePreserving M one d).integral_comp chart.measurableEmbedding f

private theorem incomingContact_swap {d : ℕ} (epsilon : ℝ) (tau : PositiveLayerWidth)
    (phases : PhasePoint d × PhasePoint d) :
    singleOPaperIncomingContact epsilon tau (Prod.swap phases) ↔
      singleOPaperIncomingContact epsilon tau phases := by
  have positionSwap : phases.2.1 - phases.1.1 = -(phases.1.1 - phases.2.1) := by abel
  have velocitySwap : phases.2.2 - phases.1.2 = -(phases.1.2 - phases.2.2) := by abel
  unfold singleOPaperIncomingContact
  simp only [Prod.swap, positionSwap, velocitySwap, definition73IncomingTimes_neg_neg,
    smul_neg, ← neg_add, norm_neg]

private theorem configuration_assembly_read {d : ℕ} (clock : ℝ) (phase : PhasePoint d)
    (nonroot : MoleculeNonrootConfiguration d (nativeData M two supported permutation)) :
    (dataIso M two supported permutation).configurationEquiv d
        (configurationFreeTransport clock
          (assembleMoleculeConfiguration
            (MoleculeDataIso.canonicalNormalizedLineLabeling (nativeData M two supported permutation))
            ((fun _ => phase), nonroot))) =
      configurationFreeTransport clock
        (assembleMoleculeConfiguration (MoleculeDataIso.canonicalNormalizedLineLabeling M.1.data)
          ((fun _ => phase), (dataIso M two supported permutation).nonrootConfigurationMeasurableEquiv d nonroot)) := by
  have constantRoot : (dataIso M two supported permutation).rootConfigurationMeasurableEquiv d
      (fun _ => phase) = fun _ => phase := by
    funext root
    exact (dataIso M two supported permutation).rootConfigurationMeasurableEquiv_apply d
      (fun _ => phase) root
  change configurationFreeTransport clock
    ((dataIso M two supported permutation).configurationEquiv d
      (assembleMoleculeConfiguration
        (MoleculeDataIso.canonicalNormalizedLineLabeling (nativeData M two supported permutation))
        ((fun _ => phase), nonroot))) = _
  rw [(dataIso M two supported permutation).configurationEquiv_assemble_canonical_target, constantRoot]

private theorem tensor_iso_read {source target : MoleculeData}
    (iso : MoleculeDataIso source target) {d : ℕ} (g : PhasePoint d → ℝ)
    (initial : Configuration d target.incidence.lineCount) :
    (∏ line : target.incidence.Line, g (initial line.val)) =
      ∏ line : source.incidence.Line, g (iso.configurationEquiv d initial line.val) := by
  symm
  apply Fintype.prod_equiv iso.incidenceIso.lineEquiv
  intro line
  apply congrArg g
  rw [iso.configurationEquiv_apply, iso.lineFinEquiv_apply]
  exact congrArg (fun oldLine => initial (iso.incidenceIso.lineEquiv oldLine).val)
    (Identity.equivFin.symm_apply_apply line)

private theorem tensor_data_read {d : ℕ} (g : PhasePoint d → ℝ)
    (initial : Configuration d (nativeData M two supported permutation).incidence.lineCount) :
    (∏ line : (nativeData M two supported permutation).incidence.Line, g (initial line.val)) =
      ∏ line : M.1.data.incidence.Line,
        g ((dataIso M two supported permutation).configurationEquiv d initial line.val) :=
  tensor_iso_read (dataIso M two supported permutation) g initial

private theorem assembly_root_read {data : MoleculeData} {d : ℕ}
    (phase : PhasePoint d) (nonroot : MoleculeNonrootConfiguration d data)
    (root : RootLine data.layers) :
    assembleMoleculeConfiguration (MoleculeDataIso.canonicalNormalizedLineLabeling data)
      ((fun _ => phase), nonroot) root.1.val = phase :=
  assembleMoleculeConfiguration_root_apply
    (MoleculeDataIso.canonicalNormalizedLineLabeling data) (fun _ => phase) nonroot root

private theorem assembly_nonroot_read {data : MoleculeData} {d : ℕ}
    (phase : PhasePoint d) (nonroot : MoleculeNonrootConfiguration d data)
    (line : NonrootLine data.layers) :
    assembleMoleculeConfiguration (MoleculeDataIso.canonicalNormalizedLineLabeling data)
      ((fun _ => phase), nonroot) line.1.val = nonroot line :=
  assembleMoleculeConfiguration_nonroot_apply
    (MoleculeDataIso.canonicalNormalizedLineLabeling data) (fun _ => phase) nonroot line

private theorem source_branch_pair_read
    (one : M.1.data.incidence.atomCount = 1) (atom : M.1.data.incidence.OAtom)
    {d : ℕ} (clock : ℝ) (phase : PhasePoint d)
    (nonroot : MoleculeNonrootConfiguration d (nativeData M two supported permutation)) :
    let initial := configurationFreeTransport clock
      (assembleMoleculeConfiguration
        (MoleculeDataIso.canonicalNormalizedLineLabeling (nativeData M two supported permutation))
        ((fun _ => phase), nonroot))
    let pair := actualSingleOOriginalBranchPhasePair M two supported permutation atom
      (M.1.section14CanonicalPresentations atom.1) initial
    let originalPair := (Kinetic.freeTransport clock phase,
      Kinetic.freeTransport clock
        (((dataIso M two supported permutation).nonrootConfigurationMeasurableEquiv d nonroot)
          (sourceNonroot M one)))
    pair = originalPair ∨ pair = Prod.swap originalPair := by
  let branches := M.1.section14CanonicalPresentations atom.1
  let first := M.1.data.incidence.lineOfEdge (M.1.data.incidence.portEdge branches.bottomFirst)
  let second := M.1.data.incidence.lineOfEdge (M.1.data.incidence.portEdge branches.bottomSecond)
  let ports : M.1.data.incidence.BottomPortPair atom.1 :=
    ⟨branches.bottomFirst, branches.bottomSecond, branches.bottomFirst_ne_second,
      branches.bottomPortsAt_eq_pair⟩
  have distinct : first ≠ second := ports.lineOfPortEdge_ne M.1.wellFormed.linePathWellFormed
  let originalNonroot := (dataIso M two supported permutation).nonrootConfigurationMeasurableEquiv d nonroot
  let original := configurationFreeTransport clock
    (assembleMoleculeConfiguration (MoleculeDataIso.canonicalNormalizedLineLabeling M.1.data)
      ((fun _ => phase), originalNonroot))
  let nativeInitial := configurationFreeTransport clock
    (assembleMoleculeConfiguration
      (MoleculeDataIso.canonicalNormalizedLineLabeling (nativeData M two supported permutation))
      ((fun _ => phase), nonroot))
  have originalRead : (dataIso M two supported permutation).configurationEquiv d nativeInitial =
      original := configuration_assembly_read M two supported permutation clock phase nonroot
  have rootRead : original (sourceRoot M).1.val = Kinetic.freeTransport clock phase := by
    change Kinetic.freeTransport clock
      (assembleMoleculeConfiguration (MoleculeDataIso.canonicalNormalizedLineLabeling M.1.data)
        ((fun _ => phase), originalNonroot) (sourceRoot M).1.val) = _
    rw [assembly_root_read]
  have nonrootRead : original (sourceNonroot M one).1.val =
      Kinetic.freeTransport clock (originalNonroot (sourceNonroot M one)) := by
    change Kinetic.freeTransport clock
      (assembleMoleculeConfiguration (MoleculeDataIso.canonicalNormalizedLineLabeling M.1.data)
        ((fun _ => phase), originalNonroot) (sourceNonroot M one).1.val) = _
    rw [assembly_nonroot_read]
  change ((dataIso M two supported permutation).configurationEquiv d nativeInitial first.val,
      (dataIso M two supported permutation).configurationEquiv d nativeInitial second.val) =
        (Kinetic.freeTransport clock phase,
          Kinetic.freeTransport clock (originalNonroot (sourceNonroot M one))) ∨
    ((dataIso M two supported permutation).configurationEquiv d nativeInitial first.val,
      (dataIso M two supported permutation).configurationEquiv d nativeInitial second.val) =
        Prod.swap (Kinetic.freeTransport clock phase,
          Kinetic.freeTransport clock (originalNonroot (sourceNonroot M one)))
  simp_rw [originalRead]
  rcases source_line_cases M one first with firstRoot | firstNonroot
  · rcases source_line_cases M one second with secondRoot | secondNonroot
    · exact (distinct (firstRoot.trans secondRoot.symm)).elim
    · left
      rw [firstRoot, secondNonroot, rootRead, nonrootRead]
  · rcases source_line_cases M one second with secondRoot | secondNonroot
    · right
      rw [firstNonroot, secondRoot, nonrootRead, rootRead]
      rfl
    · exact (distinct (firstNonroot.trans secondNonroot.symm)).elim

/-- At every original phase, the same literal tensor integral equals the
paper contact integral. The entire density, actual epsilon factor and
original permutation remain; both coordinate changes preserve real volume. -/
theorem actualSingleOOrbitTensorIntegral_eq_contactIntegral
    (one : M.1.data.incidence.atomCount = 1) (atom : M.1.data.incidence.OAtom)
    {d : ℕ} (epsilon : ℝ) (tau : PositiveLayerWidth) (g : PhasePoint d → ℝ)
    (phase : PhasePoint d) :
    actualSingleOOrbitTensorIntegral M two supported permutation atom epsilon tau g phase =
      associatedIntegralEpsilonFactor d M.1.data epsilon *
        -(∫ other : PhasePoint d,
          (if singleOPaperIncomingContact epsilon tau
              (Kinetic.freeTransport (-(tau.1 : ℝ)) phase, other) then (1 : ℝ) else 0) *
            g (Kinetic.freeTransport (-(tau.1 : ℝ)) phase) * g other ∂volume) := by
  let iso := dataIso M two supported permutation
  let clock := -(tau.1 : ℝ)
  let rootPhase := Kinetic.freeTransport clock phase
  let contactIntegrand := fun other : PhasePoint d =>
    (if singleOPaperIncomingContact epsilon tau (rootPhase, other) then (1 : ℝ) else 0) *
      g rootPhase * g other
  let sourceIntegrand := fun nonroot : MoleculeNonrootConfiguration d M.1.data =>
    -contactIntegrand (Kinetic.freeTransport clock (nonroot (sourceNonroot M one)))
  let nativeIntegrand := fun nonroot : MoleculeNonrootConfiguration d (nativeData M two supported permutation) =>
    let initial := configurationFreeTransport clock
      (assembleMoleculeConfiguration (MoleculeDataIso.canonicalNormalizedLineLabeling
        (nativeData M two supported permutation)) ((fun _ => phase), nonroot));
    -definition57PropositionIndicator
      (actualSingleOOrbitIncomingContact M two supported permutation atom epsilon tau initial) *
      ∏ line : (nativeData M two supported permutation).incidence.Line, g (initial line.val)
  have pointwise (nonroot : MoleculeNonrootConfiguration d (nativeData M two supported permutation)) :
      nativeIntegrand nonroot = sourceIntegrand (iso.nonrootConfigurationMeasurableEquiv d nonroot) := by
    let initial := configurationFreeTransport clock
      (assembleMoleculeConfiguration (MoleculeDataIso.canonicalNormalizedLineLabeling
        (nativeData M two supported permutation)) ((fun _ => phase), nonroot))
    let originalNonroot := iso.nonrootConfigurationMeasurableEquiv d nonroot
    let otherPhase := Kinetic.freeTransport clock (originalNonroot (sourceNonroot M one))
    have branch := actualSingleOOrbitIncomingContact_iff_originalBranch M two supported permutation
      one atom (M.1.section14CanonicalPresentations atom.1) epsilon tau initial
    have contact : actualSingleOOrbitIncomingContact M two supported permutation atom epsilon tau initial ↔
        singleOPaperIncomingContact epsilon tau (rootPhase, otherPhase) := by
      apply branch.trans
      change singleOPaperIncomingContact epsilon tau
        (actualSingleOOriginalBranchPhasePair M two supported permutation atom
          (M.1.section14CanonicalPresentations atom.1) initial) ↔ _
      rcases source_branch_pair_read M two supported permutation one atom clock phase nonroot with
        same | swapped
      · rw [same]
      · rw [swapped]
        exact incomingContact_swap epsilon tau _
    have tensor : (∏ line : (nativeData M two supported permutation).incidence.Line,
        g (initial line.val)) = g rootPhase * g otherPhase := by
      dsimp only [initial]
      rw [tensor_data_read, configuration_assembly_read, source_tensor_read M one]
      change g (Kinetic.freeTransport clock
          (assembleMoleculeConfiguration (MoleculeDataIso.canonicalNormalizedLineLabeling M.1.data)
            ((fun _ => phase), originalNonroot) (sourceRoot M).1.val)) *
        g (Kinetic.freeTransport clock
          (assembleMoleculeConfiguration (MoleculeDataIso.canonicalNormalizedLineLabeling M.1.data)
            ((fun _ => phase), originalNonroot) (sourceNonroot M one).1.val)) = _
      rw [assembly_root_read, assembly_nonroot_read]
    change -definition57PropositionIndicator
      (actualSingleOOrbitIncomingContact M two supported permutation atom epsilon tau initial) *
      (∏ line : (nativeData M two supported permutation).incidence.Line, g (initial line.val)) = _
    rw [tensor, propext contact]
    unfold definition57PropositionIndicator
    change -(if singleOPaperIncomingContact epsilon tau (rootPhase, otherPhase) then (1 : ℝ) else 0) *
      (g rootPhase * g otherPhase) =
      -((if singleOPaperIncomingContact epsilon tau (rootPhase, otherPhase) then (1 : ℝ) else 0) *
        g rootPhase * g otherPhase)
    ring
  have nativeSource : (∫ nonroot, nativeIntegrand nonroot ∂volume) =
      ∫ nonroot, sourceIntegrand nonroot ∂volume :=
    (integral_congr_ae (Filter.Eventually.of_forall pointwise)).trans
      (iso.integral_comp_nonrootConfigurationMeasurableEquiv d sourceIntegrand)
  have sourceOther : (∫ nonroot, sourceIntegrand nonroot ∂volume) =
      ∫ other : PhasePoint d, -contactIntegrand (Kinetic.freeTransport clock other) ∂volume :=
    integral_nonroot_phase M one (fun other => -contactIntegrand (Kinetic.freeTransport clock other))
  have freeOther : (∫ other : PhasePoint d, -contactIntegrand (Kinetic.freeTransport clock other) ∂volume) =
      ∫ other : PhasePoint d, -contactIntegrand other ∂volume :=
    MeasurePreserving.integral_comp (Kinetic.measurePreserving_freeTransport clock)
      (Kinetic.freeTransportMeasurableEquiv clock).measurableEmbedding (fun other => -contactIntegrand other)
  have integrals := nativeSource.trans (sourceOther.trans freeOther)
  change associatedIntegralEpsilonFactor d (nativeData M two supported permutation) epsilon *
    (∫ nonroot, nativeIntegrand nonroot ∂volume) = _
  rw [iso.associatedIntegralEpsilonFactor_eq d epsilon, integrals, integral_neg]

/-- Each original actual one-O permutation row equals the frozen native
paper row almost everywhere on physical phase volume. Only measurable L1
input qualification is needed by the already proved signed paper formula. -/
theorem ae_actualF_singleO_orbitTensorRow_eq_nativePaperRow
    (one : M.1.data.incidence.atomCount = 1) (atom : M.1.data.incidence.OAtom)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (tau : PositiveLayerWidth) (g : PhasePoint d → ℝ)
    (gMeasurable : Measurable g) (gIntegrable : Integrable g volume) :
    actualSingleOrbitTensorRow M two supported permutation hd positive tau g =ᵐ[volume]
      actualFNativePaperRow (actualFNativePaperGeometry parameters ell) M epsilon tau g := by
  filter_upwards [ae_actualF_singleO_orbitTensorRow M two supported permutation one atom hd positive tau g]
    with phase actual
  exact actual.trans
    ((actualSingleOOrbitTensorIntegral_eq_contactIntegral M two supported permutation one atom
      epsilon tau g phase).trans
      (actualFNativePaperRow_singleO M supported one atom epsilon tau g gMeasurable gIntegrable phase).symm)

end
end Boltzmann.Main.Section14ActualSingleOReadback
