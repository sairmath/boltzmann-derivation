module

public import Boltzmann.HardSphere.Section14ActualSingleOWeight
public import Boltzmann.HardSphere.Section5ActualSingleOrbitScalar
public import Boltzmann.Molecule.ExactClusterIsomorphism
public import Boltzmann.Molecule.AssociatedIntegralRootNonrootFubini
public import Boltzmann.Molecule.Section14RootAtom

/-!
# The original single-O orbit row in its actual none presentation

The original exact-F component-root clause makes the source connected.
Its genuine none-presentation isomorphism transports the sole original
O-atom and the physical root without selecting a top slot. The same actual
native operator consequently reads minus the strict incoming indicator,
with the entire density retained at its inverse free input.

The output conull set passes through the original root/nonroot product
chart and Fubini before the unique root is read on one-phase volume. The
literal epsilon factor, nonroot integral, permutation and tensor input are
preserved. This is the actual single-O row consumer needed by I3; the
subsequent retained contact-kernel marginal is not asserted here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Section14ActualSingleOOrbit

open Classical MeasureTheory Boltzmann.Molecule
open Section5ActualAE.Topological
open scoped BigOperators NNReal

noncomputable section

private def allMarked {parameters : Definition57Parameters} {ell : ℕ}
    (M : Definition57ExactF parameters ell 1) :
    Definition514MarkedExactFAtRoot parameters ell (Finset.Icc 1 1) where
  molecule := ⟨M.1, (definition57ExactIsFRepresentativeAtRoot_Icc_iff parameters ell 1 M.1).mpr M.2⟩
  previousLabels := M.1.labels.labelSet
  previousLabels_subset := Finset.Subset.refl _

private theorem allMarked_qualified {parameters : Definition57Parameters} {ell : ℕ}
    (M : Definition57ExactF parameters ell 1) :
    Definition514RootDescendsIntoLabels (allMarked M).molecule.1 (allMarked M).previousLabels := by
  refine ⟨Finset.Subset.refl _, ?_⟩
  intro root _
  apply Or.inr
  refine ⟨root, ?_, Or.inl rfl⟩
  apply (M.1.labels.mem_linesLabeledBy M.1.labels.labelSet root).mpr
  exact (M.1.labels.mem_labelSet _).mpr ⟨root, rfl⟩

variable {parameters : Definition57Parameters} {ell : ℕ}
  (M : Definition57ExactF parameters ell 1) (two : 2 ≤ parameters.Lambda)
  (supported : M.1.data.IsFull ∧ M.1.data.incidence.linkCount = 0)
  (permutation : NonrootLinePermutation
    (definition514QNormalizedMarkedExactFAtRoot (allMarked M)).molecule.1)

/-- The existing actual presentation of this original permutation slot.
This exposes precisely the presentation already used by the tensor row. -/
def actualSingleOOrbitPresentation :
    ActualMarkedScalarPresentation
      (definition514MarkedRelabelByNonrootPermutation
        (definition514QNormalizedMarkedExactFAtRoot (allMarked M)) permutation) two :=
  actualMarkedRepresentativeOrbitPresentation (allMarked M)
    (allMarked_qualified M) two supported permutation

private abbrev presentation := actualSingleOOrbitPresentation M two supported permutation
private abbrev split := actualRealizedPairSplit two (presentation M two supported permutation).pair
private abbrev small := (presentation M two supported permutation).small
private abbrev marking := (presentation M two supported permutation).markedNone.previousLabels
private abbrev roots := actualRealizedPairSplit_hasPaperRoots two
  (presentation M two supported permutation).pair
private abbrev nativeM := definition514ActualComponentOneLayerMolecule
  ((canonicalSourceSplit (split M two supported permutation)).retainedOwnerMolecule
    (small M two supported permutation)) (marking M two supported permutation) none

private def sourceDataIso : MoleculeDataIso M.1.data
    (nativeM M two supported permutation).molecule.data := by
  exact (presentation M two supported permutation).noneIso.dataIso

private def sourceRoot : RootLine M.1.data.layers :=
  let uniqueRoot := (definition57RootLabelsAreInitialSegment_one_iff M.1).mp M.2.1.2.2.1
  ⟨M.1.section14RootLine uniqueRoot, M.1.section14RootLine_isRoot uniqueRoot⟩

private theorem source_connected (line : M.1.data.incidence.Line) :
    definition57ExactComponentOfLine M.1 (sourceRoot M).1 =
      definition57ExactComponentOfLine M.1 line := by
  let uniqueRoot := (definition57RootLabelsAreInitialSegment_one_iff M.1).mp M.2.1.2.2.1
  obtain ⟨other, otherRoot, read⟩ :=
    M.2.1.2.2.2.1 (definition57ExactComponentOfLine M.1 line)
  have same := uniqueRoot.1.unique otherRoot (M.1.section14RootLine_isRoot uniqueRoot)
  simpa only [sourceRoot, same] using read

private def nativeRoot : (nativeM M two supported permutation).molecule.data.incidence.Line :=
  (sourceDataIso M two supported permutation).incidenceIso.lineEquiv (sourceRoot M).1

private theorem native_connected
    (line : (nativeM M two supported permutation).molecule.data.incidence.Line) :
    definition57ExactComponentOfLine (nativeM M two supported permutation).molecule
        (nativeRoot M two supported permutation) =
      definition57ExactComponentOfLine (nativeM M two supported permutation).molecule line := by
  let iso := (sourceDataIso M two supported permutation).incidenceIso
  have connected := congrArg iso.moleculeComponentEquiv
    (source_connected M (iso.lineEquiv.symm line))
  simpa only [nativeRoot, definition57ExactComponentOfLine,
    iso.moleculeComponentEquiv_componentOfLine M.1.wellFormed.lineEndWellFormed,
    Equiv.apply_symm_apply] using connected

private theorem native_one (one : M.1.data.incidence.atomCount = 1) :
    (nativeM M two supported permutation).molecule.data.incidence.atomCount = 1 := by
  have count := (Fintype.card_congr
    (sourceDataIso M two supported permutation).incidenceIso.atomEquiv).symm
  have sourceCount : Fintype.card M.1.data.incidence.Atom = 1 := by
    simpa only [Identity.card] using one
  simpa only [Identity.card] using count.trans sourceCount

/-- The supplied original raw O-atom, transported through the exact data
isomorphism and placed in the actual sole physical layer. -/
def actualSingleOOrbitLayerOAtom (atom : M.1.data.incidence.OAtom) :
    Definition57LayerOAtom (nativeM M two supported permutation) :=
  (nativeM M two supported permutation).layerOAtom
    ⟨(sourceDataIso M two supported permutation).incidenceIso.atomEquiv atom.1,
      ((sourceDataIso M two supported permutation).incidenceIso.atomKind_map atom.1).trans atom.2⟩

/-- The strict incoming contact in this same actual native slot, read at
its two original physical particle labels through its canonical chart. -/
def actualSingleOOrbitIncomingContact (atom : M.1.data.incidence.OAtom)
    {d : ℕ} (epsilon : ℝ) (tau : PositiveLayerWidth)
    (initial : Configuration d
      (presentation M two supported permutation).markedNone.molecule.1.data.incidence.lineCount) : Prop :=
  Section14ActualSingleOWeight.actualSingleONativeIncomingContact
    (split M two supported permutation) (small M two supported permutation)
    (marking M two supported permutation) (roots M two supported permutation) none
    (actualSingleOOrbitLayerOAtom M two supported permutation atom) epsilon tau initial

/-- The original one-O qualifications supply the same actual none operator
law. One output conull set works for every entire real density. -/
theorem ae_actualF_singleO_orbitNativeOperator
    (one : M.1.data.incidence.atomCount = 1) (atom : M.1.data.incidence.OAtom)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (tau : PositiveLayerWidth) :
    ∀ᵐ output : Configuration d
        (presentation M two supported permutation).markedNone.molecule.1.data.incidence.lineCount ∂volume,
      ∀ density : Configuration d
          (presentation M two supported permutation).markedNone.molecule.1.data.incidence.lineCount → ℝ,
        markedActualNativeLocalOperator (split M two supported permutation)
            (small M two supported permutation) (marking M two supported permutation)
            (roots M two supported permutation) hd positive tau none density output =
          -definition57PropositionIndicator
            (actualSingleOOrbitIncomingContact M two supported permutation atom epsilon tau
              (configurationFreeTransport (-(tau.1 : ℝ)) output)) *
            density (configurationFreeTransport (-(tau.1 : ℝ)) output) := by
  exact Section14ActualSingleOWeight.ae_actualSingleO_nativeOperator
    (split M two supported permutation) (small M two supported permutation)
    (marking M two supported permutation) (roots M two supported permutation) none
    (native_one M two supported permutation one)
    (actualSingleOOrbitLayerOAtom M two supported permutation atom)
    (nativeRoot M two supported permutation) (native_connected M two supported permutation)
    hd positive tau

private theorem native_root_phase_measurePreserving (d : ℕ) :
    MeasurePreserving (fun phase : PhasePoint d =>
      fun _ : RootLine (nativeM M two supported permutation).molecule.data.layers => phase) := by
  let uniqueRoot := (definition57RootLabelsAreInitialSegment_one_iff M.1).mp M.2.1.2.2.1
  letI : Unique (RootLine M.1.data.layers) :=
    { default := sourceRoot M
      uniq := fun root => Subtype.ext (uniqueRoot.1.unique root.2 (sourceRoot M).2) }
  let equiv := (sourceDataIso M two supported permutation).rootLineEquiv
  letI : Unique (RootLine (nativeM M two supported permutation).molecule.data.layers) :=
    { default := equiv default
      uniq := fun root => equiv.symm.injective (Subsingleton.elim _ _) }
  letI : Fintype (RootLine (nativeM M two supported permutation).molecule.data.layers) :=
    Subtype.fintype _
  have preserving := (volume_preserving_funUnique
    (RootLine (nativeM M two supported permutation).molecule.data.layers) (PhasePoint d)).symm
      (MeasurableEquiv.funUnique
        (RootLine (nativeM M two supported permutation).molecule.data.layers) (PhasePoint d))
  have fintypeSame :
      (Unique.fintype : Fintype (RootLine (nativeM M two supported permutation).molecule.data.layers)) =
        Subtype.fintype _ := Subsingleton.elim _ _
  rw [fintypeSame] at preserving
  exact preserving

/-- The literal retained input integral supplied by the actual single-O
operator. Its original epsilon factor and all input tensor factors remain. -/
def actualSingleOOrbitTensorIntegral (atom : M.1.data.incidence.OAtom)
    {d : ℕ} (epsilon : ℝ) (tau : PositiveLayerWidth)
    (g : PhasePoint d → ℝ) (phase : PhasePoint d) : ℝ :=
  let data := (presentation M two supported permutation).markedNone.molecule.1.data
  associatedIntegralEpsilonFactor d data epsilon *
    ∫ nonroot : MoleculeNonrootConfiguration d data,
      let initial := configurationFreeTransport (-(tau.1 : ℝ))
        (assembleMoleculeConfiguration (MoleculeDataIso.canonicalNormalizedLineLabeling data)
          ((fun _ => phase), nonroot));
      -definition57PropositionIndicator
        (actualSingleOOrbitIncomingContact M two supported permutation atom epsilon tau initial) *
        ∏ line : data.incidence.Line, g (initial line.val)

/-- The same original permutation tensor row has the strict native contact
integral on phase volume. The root fiber is obtained through MP and Fubini,
and no ambient AE law is evaluated on a prescribed root slice. -/
theorem ae_actualF_singleO_orbitTensorRow
    (one : M.1.data.incidence.atomCount = 1) (atom : M.1.data.incidence.OAtom)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (tau : PositiveLayerWidth) (g : PhasePoint d → ℝ) :
    actualSingleOrbitTensorRow M two supported permutation hd positive tau g =ᵐ[volume]
      actualSingleOOrbitTensorIntegral M two supported permutation atom epsilon tau g := by
  let data := (presentation M two supported permutation).markedNone.molecule.1.data
  haveI : SigmaFinite (volume : Measure (MoleculeRootConfiguration d data)) := Measure.pi.sigmaFinite _
  haveI : SigmaFinite (volume : Measure (MoleculeNonrootConfiguration d data)) := Measure.pi.sigmaFinite _
  let labels := MoleculeDataIso.canonicalNormalizedLineLabeling data
  let chart := moleculeConfigurationSplitMeasurableEquiv d data labels
  have native := ae_actualF_singleO_orbitNativeOperator M two supported permutation one atom hd positive tau
  have joint := ((measurePreserving_moleculeConfigurationSplitMeasurableEquiv d data labels).symm
    chart).quasiMeasurePreserving.ae native
  have sections := Measure.ae_ae_of_ae_prod joint
  have phases := (native_root_phase_measurePreserving M two supported permutation d).quasiMeasurePreserving.ae
    sections
  filter_upwards [phases] with phase sectionLaw
  apply congrArg (fun value : ℝ => associatedIntegralEpsilonFactor d data epsilon * value)
  apply integral_congr_ae
  filter_upwards [sectionLaw] with nonroot law
  have value := law (fun initial => ∏ line : data.incidence.Line, g (initial line.val))
  rw [moleculeConfigurationSplitMeasurableEquiv_symm_apply] at value
  exact value

end
end Boltzmann.HardSphere.Section14ActualSingleOOrbit
