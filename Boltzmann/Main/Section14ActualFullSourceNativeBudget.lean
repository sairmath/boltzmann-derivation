module

public import Boltzmann.Main.Section14ActualFullSourcePositiveLeadingResidualBudget
public import Boltzmann.Main.Section14ActualFullSourceSubleadingWholeQBudget
public import Boltzmann.Main.Section14ActualFullSourceLeadingRegularReadback
public import Boltzmann.HardSphere.Section5ActualNextLayerScalars
public import Boltzmann.HardSphere.Section14ActualAtomFreeOrbit
public import Boltzmann.Molecule.Section14ZeroOrderClass

/-!
# The complete original native source's local whole-Q budget

The original Definition 5.11 carrier has no initial-gain decoration.
Its atom-free supported part is classified through the unchanged molecule
and the original raw recollision number. No assertion about an arbitrary
decorated initial-gain factor or its corrected rank is made. In particular,
the preceding input is retained in full, including any gains already in it.

The genuine empty-word source proves existence; original molecule
isomorphisms prove uniqueness. The published actual native readback then
supplies the free term with its original permutation multiplicity. The
remaining two finite slices retain the leading signed residual and the
subleading absolute whole-Q bound. Their class sums may be infinite.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Main.Section14ActualFullSourceNativeBudget

open Classical MeasureTheory Boltzmann.Molecule Boltzmann.HardSphere Boltzmann.Statistical
open Section5ActualAE.Topological Section14ActualAtomFreeReadback Section14ActualAtomFreeOrbit
open Boltzmann.Estimates.Section14ActualFNativePaperStep
open Section14ActualLeadingFullSourceBridge Section14ActualMixedAbsoluteJointBound
open Section14ActualFullSourcePositiveLeadingResidualBudget
open Section14ActualFullSourceSubleadingWholeQBudget Section14ActualFullSourceLeadingRegularReadback
open Section14ActualPaperRowIntegrability
open scoped BigOperators ENNReal

noncomputable section

private def atomFree {parameters : Definition57Parameters} {ell : ℕ}
    (cls : Definition511T parameters ell) : Prop :=
  ((Quotient.out cls).1.data.IsFull ∧ (Quotient.out cls).1.data.incidence.linkCount = 0) ∧
    ¬ Nonempty (Quotient.out cls).1.data.incidence.Atom

private theorem atoms_zero {parameters : Definition57Parameters} {ell : ℕ}
    (M : Definition57ExactF parameters ell 1) (noAtom : ¬ Nonempty M.1.data.incidence.Atom) :
    M.1.data.incidence.atomCount = 0 := by
  letI : IsEmpty M.1.data.incidence.Atom := ⟨fun atom => noAtom ⟨atom⟩⟩
  simpa only [Identity.card] using
    (Fintype.card_eq_zero : Fintype.card M.1.data.incidence.Atom = 0)

private theorem raw_rho_zero {parameters : Definition57Parameters} {ell : ℕ}
    (M : Definition57ExactF parameters ell 1) (noAtom : ¬ Nonempty M.1.data.incidence.Atom) :
    M.1.data.incidence.recollisionNumber M.1.wellFormed.bondOrientation Finset.univ = 0 := by
  let root := M.1.section14RootLine
    ((definition57RootLabelsAreInitialSegment_one_iff M.1).mp M.2.1.2.2.1)
  have connected : ∀ line : M.1.data.incidence.Line,
      definition57ExactComponentOfLine M.1 root = definition57ExactComponentOfLine M.1 line := by
    intro line
    exact congrArg (definition57ExactComponentOfLine M.1) (actualF_atomFree_line_eq_root M noAtom line).symm
  rw [LabeledMolecule.section14_connected_rho_card M.1 root connected,
    atoms_zero M noAtom, actualF_atomFree_lineCount M noAtom]
  norm_num

private theorem atomFree_subsingleton {parameters : Definition57Parameters} {ell : ℕ}
    (earlier : MoleculeData.Definition320TParameters)
    (agreement : Definition57320ExactTParameterAgreement parameters ell earlier) :
    Subsingleton {cls : Definition511T parameters ell // atomFree cls} := by
  refine ⟨fun first second => Subtype.ext ?_⟩
  have firstT := (definition57ExactIsFRepresentative_one_and_noInitialLinks_iff_exactIsTRepresentative
    parameters ell earlier agreement (Quotient.out first.val).1).mp
      ⟨(Quotient.out first.val).2, first.property.1.2⟩
  have secondT := (definition57ExactIsFRepresentative_one_and_noInitialLinks_iff_exactIsTRepresentative
    parameters ell earlier agreement (Quotient.out second.val).1).mp
      ⟨(Quotient.out second.val).2, second.property.1.2⟩
  have iso := section14_zeroOrder_iso firstT secondT
    (raw_rho_zero _ first.property.2) (raw_rho_zero _ second.property.2)
    (atoms_zero _ first.property.2) (atoms_zero _ second.property.2)
  have same := (definition511FClass_eq_iff parameters ell 1
    (Quotient.out first.val) (Quotient.out second.val)).mpr ⟨iso⟩
  exact (Quotient.out_eq first.val).symm.trans (same.trans (Quotient.out_eq second.val))

private def freeRepresentative (parameters : Definition57Parameters) (ell : ℕ)
    (earlier : MoleculeData.Definition320TParameters)
    (agreement : Definition57320ExactTParameterAgreement parameters ell earlier)
    (two : 2 ≤ parameters.Lambda) : Definition57ExactF parameters ell 1 := by
  have particleCap : 1 < earlier.clusterCap := by rw [agreement.clusterCap_eq]; omega
  refine ⟨section15RootSpectators earlier.ell {1}, ?_⟩
  exact ((definition57ExactIsFRepresentative_one_and_noInitialLinks_iff_exactIsTRepresentative
    parameters ell earlier agreement _).mpr (section14_zeroOrder_canonical_T earlier particleCap)).1

private theorem free_support (parameters : Definition57Parameters) (ell : ℕ)
    (earlier : MoleculeData.Definition320TParameters)
    (agreement : Definition57320ExactTParameterAgreement parameters ell earlier)
    (two : 2 ≤ parameters.Lambda) :
    (freeRepresentative parameters ell earlier agreement two).1.data.IsFull ∧
      (freeRepresentative parameters ell earlier agreement two).1.data.incidence.linkCount = 0 := by
  constructor
  · change (physicalCollisionWordRawIncidence
      ([] : List {pair : Fin 1 × Fin 1 // pair.1 ≠ pair.2})).IsFull
    exact physicalCollisionWordRawIncidence_isFull _
  · rfl

private theorem free_noAtom (parameters : Definition57Parameters) (ell : ℕ)
    (earlier : MoleculeData.Definition320TParameters)
    (agreement : Definition57320ExactTParameterAgreement parameters ell earlier)
    (two : 2 ≤ parameters.Lambda) :
    ¬ Nonempty (freeRepresentative parameters ell earlier agreement two).1.data.incidence.Atom := by
  rintro ⟨atom⟩
  exact Fin.elim0 atom.val

private def freeClass (parameters : Definition57Parameters) (ell : ℕ)
    (earlier : MoleculeData.Definition320TParameters)
    (agreement : Definition57320ExactTParameterAgreement parameters ell earlier)
    (two : 2 ≤ parameters.Lambda) : {cls : Definition511T parameters ell // atomFree cls} := by
  let M := freeRepresentative parameters ell earlier agreement two
  let cls := definition511FClass parameters ell 1 M
  refine ⟨cls, ?_⟩
  obtain ⟨back⟩ : LabeledMoleculeEquivalent (Quotient.out cls).1 M.1 :=
    @Quotient.exact (Definition57ExactF parameters ell 1)
      (definition57ExactFRepresentativeSetoid parameters ell 1) _ _ (Quotient.out_eq cls)
  let iso := back.symm
  have supported := free_support parameters ell earlier agreement two
  have links : (Quotient.out cls).1.data.incidence.linkCount = M.1.data.incidence.linkCount := by
    simpa only [Identity.card] using (Fintype.card_congr iso.dataIso.incidenceIso.linkEquiv).symm
  refine ⟨⟨iso.dataIso.isFull_iff.mpr supported.1, links.trans supported.2⟩, ?_⟩
  rintro ⟨atom⟩
  exact free_noAtom parameters ell earlier agreement two ⟨iso.dataIso.incidenceIso.atomEquiv.symm atom⟩

private def atomFreeNativeSlice {parameters : Definition57Parameters} {ell d : ℕ}
    (two : 2 ≤ parameters.Lambda) (hd : 2 ≤ d) {epsilon : ℝ}
    (positive : 0 < epsilon) (tau : PositiveLayerWidth) (g : PhasePoint d → ℝ) : PhasePoint d → ℝ :=
  fun phase => ∑' cls : Definition511T parameters ell,
    if atomFree cls then actualSingleClassOrbitScalar cls two hd positive tau g phase else 0

/-- The literal supported zero-atom subtotal has exactly one original
class. Its complete actual native orbit, rather than a paper zero branch,
supplies the original free term. Decorated gain sources are not identified
with this undecorated carrier. -/
theorem ae_actualNative_atomFreeSlice_eq_free
    {parameters : Definition57Parameters} {ell d : ℕ}
    (earlier : MoleculeData.Definition320TParameters)
    (agreement : Definition57320ExactTParameterAgreement parameters ell earlier)
    (two : 2 ≤ parameters.Lambda) (hd : 2 ≤ d) {epsilon : ℝ}
    (positive : 0 < epsilon) (tau : PositiveLayerWidth) (g : PhasePoint d → ℝ) :
    (fun phase => ∑' cls : Definition511T parameters ell,
      if ((Quotient.out cls).1.data.IsFull ∧ (Quotient.out cls).1.data.incidence.linkCount = 0) ∧
          ¬ Nonempty (Quotient.out cls).1.data.incidence.Atom then
        actualSingleClassOrbitScalar cls two hd positive tau g phase else 0) =ᵐ[volume]
      fun phase => g (Kinetic.freeTransport (-(tau.val : ℝ)) phase) := by
  letI : Finite (Definition511T parameters ell) := definition511F_finite
  letI : Fintype (Definition511T parameters ell) := Fintype.ofFinite _
  letI := atomFree_subsingleton earlier agreement
  let source := freeRepresentative parameters ell earlier agreement two
  let cls := freeClass parameters ell earlier agreement two
  have read := ae_actualF_atomFree_classOrbitScalar cls.val source rfl
    (free_noAtom parameters ell earlier agreement two) two
    (free_support parameters ell earlier agreement two) hd positive tau g
  filter_upwards [read] with phase same
  rw [tsum_fintype (L := SummationFilter.unconditional (Definition511T parameters ell))]
  rw [Finset.sum_eq_single cls.val]
  · have active : ((Quotient.out cls.val).1.data.IsFull ∧ (Quotient.out cls.val).1.data.incidence.linkCount = 0) ∧
        ¬ Nonempty (Quotient.out cls.val).1.data.incidence.Atom := cls.property
    rw [ite_eq_left active]
    exact same
  · intro other _ different
    by_cases active : atomFree other
    · have equal : other = cls.val := congrArg Subtype.val
        (Subsingleton.elim (⟨other, active⟩ : {cls : Definition511T parameters ell // atomFree cls}) cls)
      exact False.elim (different equal)
    · have inactive : ¬ (((Quotient.out other).1.data.IsFull ∧ (Quotient.out other).1.data.incidence.linkCount = 0) ∧
          ¬ Nonempty (Quotient.out other).1.data.incidence.Atom) := active
      exact ite_eq_right inactive
  · intro outside
    exact False.elim (outside (Finset.mem_univ cls.val))

private def leadingSelected {parameters : Definition57Parameters} {ell d : ℕ}
    (earlier : MoleculeData.Definition320TParameters) (cls : Definition511T parameters ell)
    (row : PhasePoint d → ℝ) : PhasePoint d → ℝ :=
  fun phase =>
    if support : (Quotient.out cls).1.data.IsFull ∧ (Quotient.out cls).1.data.incidence.linkCount = 0 then
      if hasAtom : Nonempty (Quotient.out cls).1.data.incidence.Atom then
        if Section14ActualLeadingRepresentative earlier (Quotient.out cls).1.data.incidence.atomCount
            (actualLeadingFullSourceBoundary (Quotient.out cls) support hasAtom) then row phase else 0
      else 0
    else 0

private def subleadingSelected {parameters : Definition57Parameters} {ell d : ℕ}
    (earlier : MoleculeData.Definition320TParameters) (cls : Definition511T parameters ell)
    (row : PhasePoint d → ℝ) : PhasePoint d → ℝ :=
  fun phase =>
    if support : (Quotient.out cls).1.data.IsFull ∧ (Quotient.out cls).1.data.incidence.linkCount = 0 then
      if hasAtom : Nonempty (Quotient.out cls).1.data.incidence.Atom then
        if Section14ActualLeadingRepresentative earlier (Quotient.out cls).1.data.incidence.atomCount
            (actualLeadingFullSourceBoundary (Quotient.out cls) support hasAtom) then 0 else row phase
      else 0
    else 0

private def leadingSlice {parameters : Definition57Parameters} {ell d : ℕ}
    (earlier : MoleculeData.Definition320TParameters)
    (rows : Definition511T parameters ell → PhasePoint d → ℝ) : PhasePoint d → ℝ :=
  fun phase => ∑' cls : Definition511T parameters ell, leadingSelected earlier cls (rows cls) phase

private def subleadingSlice {parameters : Definition57Parameters} {ell d : ℕ}
    (earlier : MoleculeData.Definition320TParameters)
    (rows : Definition511T parameters ell → PhasePoint d → ℝ) : PhasePoint d → ℝ :=
  fun phase => ∑' cls : Definition511T parameters ell, subleadingSelected earlier cls (rows cls) phase

private def paperClassRow {parameters : Definition57Parameters} {ell d : ℕ}
    (cls : Definition511T parameters ell) (epsilon : ℝ)
    (tau : PositiveLayerWidth) (g : PhasePoint d → ℝ) : PhasePoint d → ℝ :=
  let P := definition57ExactFRemark513NormalizedRepresentative parameters ell 1 (Quotient.out cls)
  fun phase => (∑ permutation : NonrootLinePermutation P.1,
    actualFNativePaperRow (actualFNativePaperGeometry parameters ell)
      (definition57ExactFRelabelByNonrootPermutation parameters ell 1 P permutation)
      epsilon tau g phase) / ((definition537Definition511FParticleCount cls - 1).factorial : ℝ)

private theorem unsupported_zero {parameters : Definition57Parameters} {ell d : ℕ}
    (M : Definition57ExactF parameters ell 1)
    (unsupported : ¬ (M.1.data.IsFull ∧ M.1.data.incidence.linkCount = 0))
    (two : 2 ≤ parameters.Lambda) (hd : 2 ≤ d) {epsilon : ℝ}
    (positive : 0 < epsilon) (tau : PositiveLayerWidth) (g : PhasePoint d → ℝ)
    (phase : PhasePoint d) : actualSingleRepresentativeOrbitScalar M two hd positive tau g phase = 0 := by
  unfold actualSingleRepresentativeOrbitScalar actualMarkedRepresentativeOrbitScalar
  change (if supported : M.1.data.IsFull ∧ M.1.data.incidence.linkCount = 0 then _ else 0) = 0
  rw [dite_eq_right unsupported]

private theorem scalar_decomposition {parameters : Definition57Parameters} {ell d : ℕ}
    (earlier : MoleculeData.Definition320TParameters) (cls : Definition511T parameters ell)
    (two : 2 ≤ parameters.Lambda) (hd : 2 ≤ d) {epsilon : ℝ}
    (positive : 0 < epsilon) (tau : PositiveLayerWidth) (g : PhasePoint d → ℝ) (phase : PhasePoint d) :
    actualSingleClassOrbitScalar cls two hd positive tau g phase =
      leadingSelected earlier cls (actualSingleClassOrbitScalar cls two hd positive tau g) phase +
      subleadingSelected earlier cls (actualSingleClassOrbitScalar cls two hd positive tau g) phase +
      (if atomFree cls then actualSingleClassOrbitScalar cls two hd positive tau g phase else 0) := by
  by_cases support : (Quotient.out cls).1.data.IsFull ∧ (Quotient.out cls).1.data.incidence.linkCount = 0
  · by_cases hasAtom : Nonempty (Quotient.out cls).1.data.incidence.Atom
    · have notFree : ¬ atomFree cls := fun active => active.2 hasAtom
      by_cases leading : Section14ActualLeadingRepresentative earlier
          (Quotient.out cls).1.data.incidence.atomCount
          (actualLeadingFullSourceBoundary (Quotient.out cls) support hasAtom)
      · simp only [leadingSelected, subleadingSelected, dite_eq_left support, dite_eq_left hasAtom,
          ite_eq_left leading, ite_eq_right notFree, add_zero]
      · simp only [leadingSelected, subleadingSelected, dite_eq_left support, dite_eq_left hasAtom,
          ite_eq_right leading, ite_eq_right notFree, zero_add, add_zero]
    · have active : atomFree cls := ⟨support, hasAtom⟩
      simp only [leadingSelected, subleadingSelected, dite_eq_left support, dite_eq_right hasAtom,
        ite_eq_left active, zero_add]
  · have notFree : ¬ atomFree cls := fun active => support active.1
    simp only [leadingSelected, subleadingSelected, dite_eq_right support, ite_eq_right notFree, zero_add]
    exact unsupported_zero (Quotient.out cls) support two hd positive tau g phase

private theorem ae_native_decomposition {parameters : Definition57Parameters} {ell d : ℕ}
    (earlier : MoleculeData.Definition320TParameters)
    (agreement : Definition57320ExactTParameterAgreement parameters ell earlier)
    (two : 2 ≤ parameters.Lambda) (hd : 2 ≤ d) {epsilon : ℝ}
    (positive : 0 < epsilon) (tau : PositiveLayerWidth) (g : PhasePoint d → ℝ) :
    actualNextLayerFactor parameters ell two hd positive tau g =ᵐ[volume]
      fun phase => leadingSlice earlier (fun (cls : Definition511T parameters ell) => actualSingleClassOrbitScalar cls two hd positive tau g) phase +
        subleadingSlice earlier (fun (cls : Definition511T parameters ell) => actualSingleClassOrbitScalar cls two hd positive tau g) phase +
        g (Kinetic.freeTransport (-(tau.val : ℝ)) phase) := by
  letI : Finite (Definition511T parameters ell) := definition511F_finite
  letI : Fintype (Definition511T parameters ell) := Fintype.ofFinite _
  have pointwise (phase : PhasePoint d) :
      actualNextLayerFactor parameters ell two hd positive tau g phase =
        leadingSlice earlier (fun (cls : Definition511T parameters ell) => actualSingleClassOrbitScalar cls two hd positive tau g) phase +
        subleadingSlice earlier (fun (cls : Definition511T parameters ell) => actualSingleClassOrbitScalar cls two hd positive tau g) phase +
        atomFreeNativeSlice (ell := ell) two hd positive tau g phase := by
    unfold actualNextLayerFactor leadingSlice subleadingSlice atomFreeNativeSlice
    simp_rw [tsum_fintype]
    trans ∑ cls : Definition511T parameters ell,
      (leadingSelected earlier cls (actualSingleClassOrbitScalar cls two hd positive tau g) phase +
        subleadingSelected earlier cls (actualSingleClassOrbitScalar cls two hd positive tau g) phase +
        (if atomFree cls then actualSingleClassOrbitScalar cls two hd positive tau g phase else 0))
    · exact Finset.sum_congr rfl (fun cls _ => scalar_decomposition earlier cls two hd positive tau g phase)
    · rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  filter_upwards [ae_actualNative_atomFreeSlice_eq_free earlier agreement two hd positive tau g]
    with phase freeRead
  rw [pointwise phase]
  change _ + _ + (∑' cls : Definition511T parameters ell,
    if atomFree cls then actualSingleClassOrbitScalar cls two hd positive tau g phase else 0) = _
  have sameFree : (∑' cls : Definition511T parameters ell,
      if atomFree cls then actualSingleClassOrbitScalar cls two hd positive tau g phase else 0) =
      g (Kinetic.freeTransport (-(tau.val : ℝ)) phase) := by
    rw [tsum_fintype (L := SummationFilter.unconditional (Definition511T parameters ell))]
    rw [tsum_fintype (L := SummationFilter.unconditional (Definition511T parameters ell))] at freeRead
    calc
      _ = ∑ cls : Definition511T parameters ell,
          if ((Quotient.out cls).1.data.IsFull ∧ (Quotient.out cls).1.data.incidence.linkCount = 0) ∧
              ¬ Nonempty (Quotient.out cls).1.data.incidence.Atom then
            actualSingleClassOrbitScalar cls two hd positive tau g phase else 0 := by
        apply Finset.sum_congr rfl
        intro cls _
        by_cases active : atomFree cls
        · have literal : ((Quotient.out cls).1.data.IsFull ∧ (Quotient.out cls).1.data.incidence.linkCount = 0) ∧
              ¬ Nonempty (Quotient.out cls).1.data.incidence.Atom := active
          rw [ite_eq_left active, ite_eq_left literal]
        · have literal : ¬ (((Quotient.out cls).1.data.IsFull ∧ (Quotient.out cls).1.data.incidence.linkCount = 0) ∧
              ¬ Nonempty (Quotient.out cls).1.data.incidence.Atom) := active
          rw [ite_eq_right active, ite_eq_right literal]
      _ = _ := freeRead
  rw [sameFree]

private theorem leadingSlice_integrable {parameters : Definition57Parameters} {ell d : ℕ}
    (earlier : MoleculeData.Definition320TParameters)
    (rows : Definition511T parameters ell → PhasePoint d → ℝ)
    (allL1 : ∀ cls, Integrable (rows cls) volume) : Integrable (leadingSlice earlier rows) volume := by
  letI : Finite (Definition511T parameters ell) := definition511F_finite
  letI : Fintype (Definition511T parameters ell) := Fintype.ofFinite _
  unfold leadingSlice
  simp_rw [tsum_fintype]
  apply integrable_finsetSum
  intro cls _
  unfold leadingSelected
  split_ifs <;> first | exact allL1 cls | exact integrable_zero _ _ _

private theorem subleadingSlice_integrable {parameters : Definition57Parameters} {ell d : ℕ}
    (earlier : MoleculeData.Definition320TParameters)
    (rows : Definition511T parameters ell → PhasePoint d → ℝ)
    (allL1 : ∀ cls, Integrable (rows cls) volume) : Integrable (subleadingSlice earlier rows) volume := by
  letI : Finite (Definition511T parameters ell) := definition511F_finite
  letI : Fintype (Definition511T parameters ell) := Fintype.ofFinite _
  unfold subleadingSlice
  simp_rw [tsum_fintype]
  apply integrable_finsetSum
  intro cls _
  unfold subleadingSelected
  split_ifs <;> first | exact allL1 cls | exact integrable_zero _ _ _

private theorem paperClassRow_integrable {parameters : Definition57Parameters} {ell d : ℕ}
    (cls : Definition511T parameters ell) (hd : 0 < d) {epsilon : ℝ}
    (positive : 0 < epsilon) (tau : PositiveLayerWidth) (g : PhasePoint d → ℝ)
    (gMeasurable : Measurable g) (gIntegrable : Integrable g volume) :
    Integrable (paperClassRow cls epsilon tau g) volume := by
  unfold paperClassRow
  dsimp only
  apply Integrable.div_const
  apply integrable_finsetSum
  intro permutation _
  exact actualFNativePaperRow_integrable (actualFNativePaperGeometry parameters ell)
    (definition57ExactFRelabelByNonrootPermutation parameters ell 1
      (definition57ExactFRemark513NormalizedRepresentative parameters ell 1 (Quotient.out cls)) permutation)
    hd positive tau g gMeasurable gIntegrable

private def subleadingWholeQClassSum {parameters : Definition57Parameters} {ell d : ℕ}
    (earlier : MoleculeData.Definition320TParameters) (epsilon : ℝ) (tau : PositiveLayerWidth)
    (g : PhasePoint d → ℝ) (s : Set (PhasePoint d)) : ℝ≥0∞ :=
  ∑' cls : Definition511T parameters ell,
    if support : (Quotient.out cls).1.data.IsFull ∧ (Quotient.out cls).1.data.incidence.linkCount = 0 then
      if hasAtom : Nonempty (Quotient.out cls).1.data.incidence.Atom then
        if Section14ActualLeadingRepresentative earlier (Quotient.out cls).1.data.incidence.atomCount
            (actualLeadingFullSourceBoundary (Quotient.out cls) support hasAtom) then 0 else
          let M := Quotient.out cls
          ENNReal.ofReal (associatedIntegralEpsilonFactor d M.1.data epsilon) *
            ∫⁻ state, ENNReal.ofReal (actualMixedOrbitAbsoluteRootInput M tau g s state)
              ∂(M.1.wellFormed.parentAcyclic.definition73AtomLinearization.definition73ScheduledRegularJointMeasure
                (d := d) M.1.wellFormed.definition73AtomBranchPresentationFamily epsilon).restrict
                  {state | state.2 ∈ definition73RealAssociatedTimeDomain M.1.data.layers tau}
      else 0
    else 0

/-- The complete original native class sum differs from the same physical
finite tree by its genuine leading residual and positive-atom subleading
whole-Q budget. The class sums on the right may be infinite. This supplies
no numerical rate or pointwise Bol bound. -/
theorem actualNextLayerFactor_setIntegral_sub_le_wholeQBudget
    {parameters : Definition57Parameters} {ell d : ℕ}
    {earlier : MoleculeData.Definition320TParameters}
    (agreement : Definition57320ExactTParameterAgreement parameters ell earlier)
    (Lambda : ℝ) (cap : earlier.clusterCap = ⌈Lambda⌉₊) (large : 1 < Lambda)
    (two : 2 ≤ parameters.Lambda) (hd : 2 ≤ d) {epsilon : ℝ}
    (positive : 0 < epsilon) (tau : PositiveLayerWidth)
    (f0 : OneParticleProbabilityDensity d) (finite : ∀ point, f0 point ≠ ⊤)
    (g : PhasePoint d → ℝ) (gMeasurable : Measurable g) (gIntegrable : Integrable g volume)
    (s : Set (PhasePoint d)) (hs : MeasurableSet s) :
    ENNReal.ofReal |(∫ phase in s, actualNextLayerFactor parameters ell two hd positive tau g phase ∂volume) -
      ∫ phase in s, section14FinitePositiveTreeApproximation (section14PaperTreeOrderCount Lambda)
        epsilon tau tau.val g (Kinetic.freeTransport (-(tau.val : ℝ)) phase) ∂volume| ≤
      (4 * (earlier.exactTAtomBound + 1) : ℝ≥0∞) *
        Section14ActualContactOClassSumMajorant.errorWholeQClassSum earlier epsilon tau g s +
      ∑' cls : Definition511T parameters ell,
        if support : (Quotient.out cls).1.data.IsFull ∧ (Quotient.out cls).1.data.incidence.linkCount = 0 then
          if hasAtom : Nonempty (Quotient.out cls).1.data.incidence.Atom then
            if Section14ActualLeadingRepresentative earlier (Quotient.out cls).1.data.incidence.atomCount
                (actualLeadingFullSourceBoundary (Quotient.out cls) support hasAtom) then 0 else
              let M := Quotient.out cls
              ENNReal.ofReal (associatedIntegralEpsilonFactor d M.1.data epsilon) *
                ∫⁻ state, ENNReal.ofReal (actualMixedOrbitAbsoluteRootInput M tau g s state)
                  ∂(M.1.wellFormed.parentAcyclic.definition73AtomLinearization.definition73ScheduledRegularJointMeasure
                    (d := d) M.1.wellFormed.definition73AtomBranchPresentationFamily epsilon).restrict
                      {state | state.2 ∈ definition73RealAssociatedTimeDomain M.1.data.layers tau}
          else 0
        else 0 := by
  let nativeRows : Definition511T parameters ell → PhasePoint d → ℝ :=
    fun cls => actualSingleClassOrbitScalar cls two hd positive tau g
  let paperRows : Definition511T parameters ell → PhasePoint d → ℝ :=
    fun cls => paperClassRow cls epsilon tau g
  let nativeLeading := leadingSlice earlier nativeRows
  let nativeSubleading := subleadingSlice earlier nativeRows
  let paperLeading := leadingSlice earlier paperRows
  let free : PhasePoint d → ℝ := fun phase => g (Kinetic.freeTransport (-(tau.val : ℝ)) phase)
  let tree : PhasePoint d → ℝ := fun phase =>
    section14FinitePositiveTreeApproximation (section14PaperTreeOrderCount Lambda)
      epsilon tau tau.val g (Kinetic.freeTransport (-(tau.val : ℝ)) phase)
  have hdPositive : 0 < d := lt_of_lt_of_le (by decide : 0 < 2) hd
  have eachNativeL1 (cls : Definition511T parameters ell) : Integrable (nativeRows cls) volume :=
    actualSingleClassOrbitScalar_integrable cls two hd positive tau f0 finite g gIntegrable
  have eachPaperL1 (cls : Definition511T parameters ell) : Integrable (paperRows cls) volume :=
    paperClassRow_integrable cls hdPositive positive tau g gMeasurable gIntegrable
  have nativeLeadingL1 : Integrable nativeLeading volume :=
    leadingSlice_integrable earlier nativeRows eachNativeL1
  have nativeSubleadingL1 : Integrable nativeSubleading volume :=
    subleadingSlice_integrable earlier nativeRows eachNativeL1
  have paperLeadingL1 : Integrable paperLeading volume :=
    leadingSlice_integrable earlier paperRows eachPaperL1
  have freeL1 : Integrable free volume :=
    (Kinetic.measurePreserving_freeTransport (-(tau.val : ℝ))).integrable_comp_of_integrable gIntegrable
  have nativeLaw : actualNextLayerFactor parameters ell two hd positive tau g =ᵐ[volume]
      fun phase => nativeLeading phase + nativeSubleading phase + free phase :=
    ae_native_decomposition earlier agreement two hd positive tau g
  have paperLaw (phase : PhasePoint d) : paperLeading phase + free phase = tree phase :=
    actualFNativePaper_positiveLeadingSlice_add_free_eq_finite agreement Lambda cap large
      hdPositive positive tau g gMeasurable phase
  have nativeIntegral : (∫ phase in s,
      actualNextLayerFactor parameters ell two hd positive tau g phase ∂volume) =
      (∫ phase in s, nativeLeading phase ∂volume) +
        (∫ phase in s, nativeSubleading phase ∂volume) + ∫ phase in s, free phase ∂volume := by
    calc
      _ = ∫ phase in s, (nativeLeading phase + nativeSubleading phase) + free phase ∂volume :=
        integral_congr_ae (ae_restrict_of_ae nativeLaw)
      _ = _ := by
        rw [integral_add (f := fun phase => nativeLeading phase + nativeSubleading phase)
            (g := free) (nativeLeadingL1.add nativeSubleadingL1).restrict freeL1.restrict,
          integral_add (f := nativeLeading) (g := nativeSubleading)
            nativeLeadingL1.restrict nativeSubleadingL1.restrict]
  have paperIntegral : (∫ phase in s, tree phase ∂volume) =
      (∫ phase in s, paperLeading phase ∂volume) + ∫ phase in s, free phase ∂volume := by
    calc
      _ = ∫ phase in s, paperLeading phase + free phase ∂volume :=
        integral_congr_ae (Filter.Eventually.of_forall (fun phase => (paperLaw phase).symm))
      _ = _ := integral_add paperLeadingL1.restrict freeL1.restrict
  have leadingBound := actualFNativePaper_positiveLeadingSlice_setIntegral_sub_le_errorWholeQClassSum
    agreement two hd positive tau f0 finite g gMeasurable gIntegrable s hs
  change ENNReal.ofReal |(∫ phase in s, nativeLeading phase ∂volume) -
      ∫ phase in s, paperLeading phase ∂volume| ≤
    (4 * (earlier.exactTAtomBound + 1) : ℝ≥0∞) *
      Section14ActualContactOClassSumMajorant.errorWholeQClassSum earlier epsilon tau g s at leadingBound
  have subleadingBound := actualNative_positiveAtomSubleadingSlice_setIntegral_abs_le_wholeQClassSum (ell := ell)
    earlier two hd positive tau f0 finite g gMeasurable gIntegrable s hs
  change ENNReal.ofReal |∫ phase in s, nativeSubleading phase ∂volume| ≤
    subleadingWholeQClassSum (ell := ell) earlier epsilon tau g s at subleadingBound
  change ENNReal.ofReal |(∫ phase in s,
      actualNextLayerFactor parameters ell two hd positive tau g phase ∂volume) -
    ∫ phase in s, tree phase ∂volume| ≤ _
  have difference : (∫ phase in s,
      actualNextLayerFactor parameters ell two hd positive tau g phase ∂volume) -
      (∫ phase in s, tree phase ∂volume) =
      ((∫ phase in s, nativeLeading phase ∂volume) - ∫ phase in s, paperLeading phase ∂volume) +
        ∫ phase in s, nativeSubleading phase ∂volume := by
    rw [nativeIntegral, paperIntegral]
    ring
  rw [difference]
  calc
    _ ≤ ENNReal.ofReal (|(∫ phase in s, nativeLeading phase ∂volume) -
          ∫ phase in s, paperLeading phase ∂volume| +
        |∫ phase in s, nativeSubleading phase ∂volume|) := ENNReal.ofReal_le_ofReal (abs_add_le _ _)
    _ = ENNReal.ofReal |(∫ phase in s, nativeLeading phase ∂volume) -
          ∫ phase in s, paperLeading phase ∂volume| +
        ENNReal.ofReal |∫ phase in s, nativeSubleading phase ∂volume| :=
      ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)
    _ ≤ _ := add_le_add leadingBound subleadingBound

end

end Boltzmann.Main.Section14ActualFullSourceNativeBudget
