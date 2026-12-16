module

public import Boltzmann.HardSphere.Section5ActualMarkedOrderedRootTransport
public import Boltzmann.HardSphere.Section5ActualNextLayerScalars

/-!
# Increasing root normalization of the complete actual raw cumulant

The root chart depends only on the literal finite root set. For each original
eligible class, normalize its complete label carrier increasingly, then use
the existing normalized-orbit equivalence to retain every nonroot permutation
and its original factorial. The actual ordered signed presentation theorem
compares the corresponding terms. Finally the genuine eligible-class
bijection reindexes the complete original raw sum.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Section5ActualAE.Topological.Section5ActualRawCumulantRootNormalization
open Classical MeasureTheory Boltzmann.Molecule
open Definition514MarkedExactFAtRootIso Section5ActualEligibleRootRelabeling
open Equation587OriginalRootRelabeling
open scoped BigOperators
noncomputable section

/-- The fixed increasing correspondence from the original roots to the paper
interval. It depends only on `Q`, not on a class or an orbit representative. -/
def rootNames (Q : Finset ℕ) :
    {label : ℕ // label ∈ Q} ≃ {label : ℕ // label ∈ Finset.Icc 1 Q.card} :=
  (Q.orderIsoOfFin rfl).toEquiv.symm.trans (definition46ParticleLabelEquivFin Q.card).symm

private theorem rootNames_apply (Q : Finset ℕ) (label : {label : ℕ // label ∈ Q}) :
    (rootNames Q label).1 = (Q.filter (fun earlier => earlier < label.1)).card + 1 := by
  let index := (Q.orderIsoOfFin rfl).symm label
  have decode : Q.orderEmbOfFin rfl index = label.1 :=
    congrArg Subtype.val ((Q.orderIsoOfFin rfl).apply_symm_apply label)
  have rank := finiteTouchRank_orderEmbOfFin Q index
  rw [decode] at rank
  change index.1 + 1 = _
  exact congrArg (fun n : ℕ => n + 1) rank.symm

variable {caps : Definition57Parameters} {ell : ℕ} {Q : Finset ℕ}

private abbrev normal (marked : Definition514MarkedExactFAtRoot caps ell Q) :=
  definition514QNormalizedMarkedExactFAtRoot marked

private theorem normal_qualified (marked : Definition514MarkedExactFAtRoot caps ell Q)
    (qualified : Definition514RootDescendsIntoLabels marked.molecule.1 marked.previousLabels) :
    Definition514RootDescendsIntoLabels (normal marked).molecule.1 (normal marked).previousLabels := by
  have selected : (normal marked).molecule.1.labels.linesLabeledBy (normal marked).previousLabels =
      marked.molecule.1.labels.linesLabeledBy marked.previousLabels := by
    ext line
    exact ((normal marked).molecule.1.labels.mem_linesLabeledBy _ line).trans
      ((definition514_mem_previousLabelsUnderLabeling_iff _ _ _ line).trans
        (marked.molecule.1.labels.mem_linesLabeledBy _ line).symm)
  refine ⟨(normal marked).previousLabels_subset, ?_⟩
  change Definition514RootDescendsInto marked.molecule.1.data
    ((normal marked).molecule.1.labels.linesLabeledBy (normal marked).previousLabels)
  rw [selected]
  exact qualified.2

private theorem normal_root_before (marked : Definition514MarkedExactFAtRoot caps ell Q)
    (root nonroot : (normal marked).molecule.1.data.incidence.Line)
    (isRoot : (normal marked).molecule.1.data.layers.IsRootLine root)
    (notRoot : ¬ (normal marked).molecule.1.data.layers.IsRootLine nonroot) :
    (normal marked).molecule.1.labels root < (normal marked).molecule.1.labels nonroot := by
  have belongs : (normal marked).molecule.1.labels root ∈ Q := by
    exact (Iff.of_eq (congrArg (fun roots : Finset ℕ => (normal marked).molecule.1.labels root ∈ roots)
      (definition57ExactFAtRoot_rootLabelSet_eq (normal marked).molecule))).mp
        (((normal marked).molecule.1.labels.mem_rootLabelSet _ _).mpr ⟨root, isRoot, rfl⟩)
  have absent : (normal marked).molecule.1.labels nonroot ∉ Q := by
    intro member
    have original := (Iff.of_eq (congrArg
      (fun roots : Finset ℕ => (normal marked).molecule.1.labels nonroot ∈ roots)
      (definition57ExactFAtRoot_rootLabelSet_eq (normal marked).molecule))).mpr member
    obtain ⟨line, rootLine, same⟩ := ((normal marked).molecule.1.labels.mem_rootLabelSet _ _).mp original
    exact notRoot (((normal marked).molecule.1.labels.injective same) ▸ rootLine)
  have member := ((normal marked).molecule.1.labels.mem_labelSet _).mpr ⟨nonroot, rfl⟩
  rw [definition514QNormalizedMarkedExactFAtRoot_isNormalized] at member
  have lower := (Finset.mem_Icc.mp ((Finset.mem_union.mp member).resolve_left absent)).1
  have upper : (normal marked).molecule.1.labels root ≤ Q.sup id := Finset.le_sup (f := id) belongs
  exact lt_of_le_of_lt upper (lt_of_lt_of_le (Nat.lt_succ_self _) lower)

private abbrev rankPermutation (marked : Definition514MarkedExactFAtRoot caps ell Q) :=
  section5ActualOrderedRootNormalizationPermutation (normal marked).molecule.1

private theorem rank_root (marked : Definition514MarkedExactFAtRoot caps ell Q)
    (label : {label : ℕ // label ∈ Q}) :
    rankPermutation marked label.1 = (rootNames Q label).1 := by
  have belongs : label.1 ∈ (normal marked).molecule.1.labels.rootLabelSet
      (normal marked).molecule.1.data.layers := by
    exact (Iff.of_eq (congrArg (fun roots : Finset ℕ => label.1 ∈ roots)
      (definition57ExactFAtRoot_rootLabelSet_eq (normal marked).molecule))).mpr label.2
  obtain ⟨line, isRoot, equal⟩ := ((normal marked).molecule.1.labels.mem_rootLabelSet _ _).mp belongs
  rw [rootNames_apply, ← equal, section5ActualOrderedRootNormalizationPermutation_root_apply
    (normal marked).molecule.1 (normal_root_before marked) line isRoot,
    definition57ExactFAtRoot_rootLabelSet_eq]

private theorem rank_rootImage (marked : Definition514MarkedExactFAtRoot caps ell Q) :
    Q.image (rankPermutation marked) = Finset.Icc 1 Q.card := by
  ext label
  constructor
  · intro member
    obtain ⟨old, belongs, rfl⟩ := Finset.mem_image.mp member
    rw [rank_root marked ⟨old, belongs⟩]
    exact (rootNames Q ⟨old, belongs⟩).2
  · intro member
    let old := (rootNames Q).symm ⟨label, member⟩
    refine Finset.mem_image.mpr ⟨old.1, old.2, ?_⟩
    exact (rank_root marked old).trans
      (congrArg Subtype.val ((rootNames Q).apply_symm_apply ⟨label, member⟩))

private abbrev ranked (marked : Definition514MarkedExactFAtRoot caps ell Q) :=
  actualMarkedRelabel (rankPermutation marked) (rank_rootImage marked) (normal marked)

private theorem ranked_qualified (marked : Definition514MarkedExactFAtRoot caps ell Q)
    (qualified : Definition514RootDescendsIntoLabels marked.molecule.1 marked.previousLabels) :
    Definition514RootDescendsIntoLabels (ranked marked).molecule.1 (ranked marked).previousLabels :=
  (actualMarkedRelabel_qualified_iff _ _ _).mpr (normal_qualified marked qualified)

private theorem ranked_normal (marked : Definition514MarkedExactFAtRoot caps ell Q) :
    Definition514QNormalizedLabelSet (ranked marked) := by
  apply (definition514QNormalizedLabelSet_iff_remark513_of_Icc _).mpr
  exact section5ActualOrderedRootNormalizedMolecule_labelSet (normal marked).molecule.1

private abbrev orbitMap (marked : Definition514MarkedExactFAtRoot caps ell Q) :=
  (definition514QNormalizationMarkedIso (ranked marked)).normalizedOrbitEquiv
    (ranked_normal marked) (definition514QNormalizedMarkedExactFAtRoot_isNormalized (ranked marked))

private abbrev sourceOrbit (marked : Definition514MarkedExactFAtRoot caps ell Q)
    (permutation : NonrootLinePermutation (normal marked).molecule.1) :=
  definition514MarkedRelabelByNonrootPermutation (normal marked) permutation

private abbrev targetOrbit (marked : Definition514MarkedExactFAtRoot caps ell Q)
    (permutation : NonrootLinePermutation (normal marked).molecule.1) :=
  definition514MarkedRelabelByNonrootPermutation (normal (ranked marked)) (orbitMap marked permutation)

private theorem orbit_order (marked : Definition514MarkedExactFAtRoot caps ell Q)
    (permutation : NonrootLinePermutation (normal marked).molecule.1)
    (a b : (sourceOrbit marked permutation).molecule.1.data.incidence.Line) :
    rankPermutation marked ((sourceOrbit marked permutation).molecule.1.labels a) <
        rankPermutation marked ((sourceOrbit marked permutation).molecule.1.labels b) ↔
      (sourceOrbit marked permutation).molecule.1.labels a <
        (sourceOrbit marked permutation).molecule.1.labels b :=
  section5ActualOrderedRootNormalizedMolecule_lt_iff (normal marked).molecule.1
    (permutation.1 a) (permutation.1 b)

private theorem marked_ext {R : Finset ℕ}
    {first second : Definition514MarkedExactFAtRoot caps ell R}
    (molecules : first.molecule = second.molecule)
    (previous : first.previousLabels = second.previousLabels) : first = second := by
  cases first
  cases second
  cases molecules
  cases previous
  rfl

private theorem orbit_eq (marked : Definition514MarkedExactFAtRoot caps ell Q)
    (permutation : NonrootLinePermutation (normal marked).molecule.1) :
    targetOrbit marked permutation = actualMarkedRelabel (rankPermutation marked)
      (rank_rootImage marked) (sourceOrbit marked permutation) := by
  let iso := (definition514QNormalizationMarkedIso (ranked marked)).normalizedOrbitTermPhysicalIso
    (ranked_normal marked) (definition514QNormalizedMarkedExactFAtRoot_isNormalized (ranked marked)) permutation
  have labels : (targetOrbit marked permutation).molecule.1.labels =
      (actualMarkedRelabel (rankPermutation marked) (rank_rootImage marked)
        (sourceOrbit marked permutation)).molecule.1.labels := by
    apply LineLabeling.ext
    intro line
    exact iso.label_map line
  have molecules : (targetOrbit marked permutation).molecule =
      (actualMarkedRelabel (rankPermutation marked) (rank_rootImage marked)
        (sourceOrbit marked permutation)).molecule := by
    apply Subtype.ext
    change LabeledMolecule.mk (normal marked).molecule.1.data
        (normal marked).molecule.1.wellFormed _ =
      LabeledMolecule.mk (normal marked).molecule.1.data (normal marked).molecule.1.wellFormed _
    exact congrArg (LabeledMolecule.mk (normal marked).molecule.1.data
      (normal marked).molecule.1.wellFormed) labels
  have previous : (targetOrbit marked permutation).previousLabels =
      (actualMarkedRelabel (rankPermutation marked) (rank_rootImage marked)
        (sourceOrbit marked permutation)).previousLabels := by
    have selected : ∀ line : (normal marked).molecule.1.data.incidence.Line,
        (targetOrbit marked permutation).molecule.1.labels line ∈
            (targetOrbit marked permutation).previousLabels ↔
          (actualMarkedRelabel (rankPermutation marked) (rank_rootImage marked)
            (sourceOrbit marked permutation)).molecule.1.labels line ∈
            (actualMarkedRelabel (rankPermutation marked) (rank_rootImage marked)
              (sourceOrbit marked permutation)).previousLabels := by
      intro line
      exact (definition514MarkedRelabelByNonrootPermutation_previous_mem_iff
        (normal (ranked marked)) (orbitMap marked permutation) line).trans
        ((definition514_mem_previousLabelsUnderLabeling_iff _ _ _ line).trans
          ((actualMarkedRelabel_previous_mem_map _ _ (normal marked) line).trans
            ((definition514MarkedRelabelByNonrootPermutation_previous_mem_iff
              (normal marked) permutation line).symm.trans
              (actualMarkedRelabel_previous_mem_map _ _ (sourceOrbit marked permutation) line).symm)))
    ext label
    constructor
    · intro member
      obtain ⟨line, rfl⟩ := ((targetOrbit marked permutation).molecule.1.labels.mem_labelSet _).mp
        ((targetOrbit marked permutation).previousLabels_subset member)
      rw [labels]
      exact (selected line).mp member
    · intro member
      obtain ⟨line, rfl⟩ :=
        ((actualMarkedRelabel (rankPermutation marked) (rank_rootImage marked)
          (sourceOrbit marked permutation)).molecule.1.labels.mem_labelSet _).mp
          ((actualMarkedRelabel (rankPermutation marked) (rank_rootImage marked)
            (sourceOrbit marked permutation)).previousLabels_subset member)
      rw [← labels]
      exact (selected line).mpr member
  exact marked_ext molecules previous

private def presentedScalar
    {R : Finset ℕ} {marked : Definition514MarkedExactFAtRoot caps ell R} {two : 2 ≤ caps.Lambda}
    (presentation : ActualMarkedScalarPresentation marked two)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
    (fA : PhasePoint d → ℝ) (previous : Definition514MarkedLabelConfiguration d marked → ℝ)
    (z : Definition514RootLabelConfiguration d R) : ℝ :=
  let split := actualRealizedPairSplit two presentation.pair
  let roots := actualRealizedPairSplit_hasPaperRoots two presentation.pair
  associatedIntegralEpsilonFactor d presentation.markedNone.molecule.1.data epsilon *
    ∫ nonroot : MoleculeNonrootConfiguration d presentation.markedNone.molecule.1.data,
      markedActualNativeLocalOperator split presentation.small presentation.markedNone.previousLabels
        roots hd positive tau none
        (definition514MarkedEquation542Input d presentation.markedNone fA
          (presentation.pullbackCumulant d previous))
        (assembleMoleculeConfiguration
          (MoleculeDataIso.canonicalNormalizedLineLabeling presentation.markedNone.molecule.1.data)
          ((presentation.noneIso.dataIso.rootConfigurationMeasurableEquiv d).symm
            (definition514RootConfigurationOfLabels d marked z), nonroot))

private theorem presentedScalar_cast {R : Finset ℕ}
    {first second : Definition514MarkedExactFAtRoot caps ell R}
    (equal : first = second) {two : 2 ≤ caps.Lambda}
    (presentation : ActualMarkedScalarPresentation first two)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
    (fA : PhasePoint d → ℝ) (cumulant : Definition514RelabelingCoherentCumulant d)
    (z : Definition514RootLabelConfiguration d R) :
    presentedScalar (equal ▸ presentation) hd positive tau fA (cumulant.value second.previousLabels) z =
      presentedScalar presentation hd positive tau fA (cumulant.value first.previousLabels) z := by
  cases equal
  rfl

private theorem root_read (marked : Definition514MarkedExactFAtRoot caps ell Q)
    {d : ℕ} (z : Definition514RootLabelConfiguration d (Finset.Icc 1 Q.card)) :
    (fun label : {label : ℕ // label ∈ Q} => z ⟨rankPermutation marked label.1, by
      rw [← rank_rootImage marked]
      exact Finset.mem_image.mpr ⟨label.1, label.2, rfl⟩⟩) =
      fun label => z (rootNames Q label) := by
  funext label
  apply congrArg z
  exact Subtype.ext (rank_root marked label)

private theorem ae_orbit_normalization
    (marked : Definition514MarkedExactFAtRoot caps ell Q)
    (qualified : Definition514RootDescendsIntoLabels marked.molecule.1 marked.previousLabels)
    (two : 2 ≤ caps.Lambda)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
    (fA : PhasePoint d → ℝ) (cumulant : Definition514RelabelingCoherentCumulant d) :
    ∀ᵐ z : Definition514RootLabelConfiguration d (Finset.Icc 1 Q.card) ∂volume,
      actualMarkedRepresentativeOrbitScalar (ranked marked) (ranked_qualified marked qualified)
          two hd positive tau fA cumulant z =
        actualMarkedRepresentativeOrbitScalar marked qualified two hd positive tau fA cumulant
          (fun label => z (rootNames Q label)) := by
  by_cases supported : marked.molecule.1.data.IsFull ∧ marked.molecule.1.data.incidence.linkCount = 0
  · have targetSupported : (ranked marked).molecule.1.data.IsFull ∧
        (ranked marked).molecule.1.data.incidence.linkCount = 0 := supported
    have terms : ∀ᵐ z : Definition514RootLabelConfiguration d (Finset.Icc 1 Q.card) ∂volume,
        ∀ permutation : NonrootLinePermutation (normal marked).molecule.1,
          presentedScalar (actualMarkedRepresentativeOrbitPresentation (ranked marked)
            (ranked_qualified marked qualified) two supported (orbitMap marked permutation))
              hd positive tau fA (cumulant.value (targetOrbit marked permutation).previousLabels) z =
            presentedScalar (actualMarkedRepresentativeOrbitPresentation marked qualified two supported permutation)
              hd positive tau fA (cumulant.value (sourceOrbit marked permutation).previousLabels)
                (fun label => z (rootNames Q label)) := by
      apply ae_all_iff.mpr
      intro permutation
      let first := actualMarkedRepresentativeOrbitPresentation marked qualified two supported permutation
      let second := actualMarkedRepresentativeOrbitPresentation (ranked marked)
        (ranked_qualified marked qualified) two supported (orbitMap marked permutation)
      let moved : ActualMarkedScalarPresentation
          (actualMarkedRelabel (rankPermutation marked) (rank_rootImage marked)
            (sourceOrbit marked permutation)) two := orbit_eq marked permutation ▸ second
      have comparison := ae_actualMarkedPresentedScalar_ordered_root_transport
        (rankPermutation marked) (rank_rootImage marked) (sourceOrbit marked permutation)
        first moved (orbit_order marked permutation) hd positive tau fA cumulant
      filter_upwards [comparison] with z equal
      change presentedScalar moved hd positive tau fA
        (cumulant.value (actualMarkedRelabel (rankPermutation marked) (rank_rootImage marked)
          (sourceOrbit marked permutation)).previousLabels) z =
          presentedScalar first hd positive tau fA
            (cumulant.value (sourceOrbit marked permutation).previousLabels)
            (fun label : {label : ℕ // label ∈ Q} => z ⟨rankPermutation marked label.1, by
              rw [← rank_rootImage marked]
              exact Finset.mem_image.mpr ⟨label.1, label.2, rfl⟩⟩) at equal
      rw [presentedScalar_cast (orbit_eq marked permutation), root_read] at equal
      exact equal
    filter_upwards [terms] with z equal
    unfold actualMarkedRepresentativeOrbitScalar
    rw [dite_eq_left targetSupported, dite_eq_left supported]
    apply congrArg (fun numerator : ℝ => numerator /
      (marked.molecule.1.data.layers.nonrootLineNumber.factorial : ℝ))
    rw [← Equiv.sum_comp (orbitMap marked)]
    apply Finset.sum_congr rfl
    intro permutation _
    exact equal permutation
  · have targetUnsupported : ¬ ((ranked marked).molecule.1.data.IsFull ∧
        (ranked marked).molecule.1.data.incidence.linkCount = 0) := supported
    exact Filter.Eventually.of_forall (fun _ => by
      rw [actualMarkedRepresentativeOrbitScalar, dite_eq_right targetUnsupported,
        actualMarkedRepresentativeOrbitScalar, dite_eq_right supported])

private abbrev Eligible (caps : Definition57Parameters) (ell : ℕ) (Q : Finset ℕ) :=
  {c : Definition514AnyRootMarkedExactFClass caps ell //
    definition514AnyRootMarkedExactFClassRootLabels caps ell c = Q ∧
      Definition514Equation561RetainedClassEligible caps ell c}

private abbrev classMap (Q : Finset ℕ) :=
  actualEligibleClassEquiv (caps := caps) (ell := ell) (rootPermutation (rootNames Q))
    (rootPermutation_image (rootNames Q))

private theorem ranked_class (marked : Definition514MarkedExactFAtRoot caps ell Q)
    (qualified : Definition514RootDescendsIntoLabels marked.molecule.1 marked.previousLabels) :
    (classMap Q ⟨definition514AnyRootMarkedExactFClass caps ell ⟨Q, marked⟩,
      rfl, ⟨⟨Q, marked⟩, rfl, qualified⟩⟩).1 =
      definition514AnyRootMarkedExactFClass caps ell ⟨Finset.Icc 1 Q.card, ranked marked⟩ := by
  have normalClass : definition514AnyRootMarkedExactFClass caps ell ⟨Q, marked⟩ =
      definition514AnyRootMarkedExactFClass caps ell ⟨Q, normal marked⟩ :=
    Quotient.sound ⟨⟨(definition514QNormalizationMarkedIso marked).moleculeIso,
      (definition514QNormalizationMarkedIso marked).previous_mem_map⟩⟩
  have eligible : (⟨definition514AnyRootMarkedExactFClass caps ell ⟨Q, marked⟩,
      rfl, ⟨⟨Q, marked⟩, rfl, qualified⟩⟩ : Eligible caps ell Q) =
      ⟨definition514AnyRootMarkedExactFClass caps ell ⟨Q, normal marked⟩,
        rfl, ⟨⟨Q, normal marked⟩, rfl, normal_qualified marked qualified⟩⟩ :=
    Subtype.ext normalClass
  rw [eligible]
  have read := actualEligibleClassEquiv_mk (rootPermutation (rootNames Q))
    (rootPermutation_image (rootNames Q)) (normal marked) (normal_qualified marked qualified)
  exact (congrArg (fun c : Eligible caps ell (Finset.Icc 1 Q.card) => c.1) read).trans
    (actualMarkedRelabel_class_eq_of_eq_on_roots _ _ _ _ (by
      intro label member
      exact (rootPermutation_apply (rootNames Q) ⟨label, member⟩).trans
        (rank_root marked ⟨label, member⟩).symm) (normal marked))

private theorem ae_class_normalization (retained : Eligible caps ell Q)
    (two : 2 ≤ caps.Lambda)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
    (fA : PhasePoint d → ℝ) (cumulant : Definition514RelabelingCoherentCumulant d) :
    ∀ᵐ z : Definition514RootLabelConfiguration d (Finset.Icc 1 Q.card) ∂volume,
      actualEligibleMarkedClassOrbitScalar (classMap Q retained) two hd positive tau fA cumulant z =
        actualEligibleMarkedClassOrbitScalar retained two hd positive tau fA cumulant
          (fun label => z (rootNames Q label)) := by
  obtain ⟨representative, sameClass, qualified⟩ := retained.2.2
  have roots : representative.rootLabels = Q := by
    calc
      _ = definition514AnyRootMarkedExactFClassRootLabels caps ell
        (definition514AnyRootMarkedExactFClass caps ell representative) := rfl
      _ = definition514AnyRootMarkedExactFClassRootLabels caps ell retained.1 :=
        congrArg (definition514AnyRootMarkedExactFClassRootLabels caps ell) sameClass
      _ = Q := retained.2.1
  rcases representative with ⟨roots', marked⟩
  change roots' = Q at roots
  subst roots'
  have sourceRead := ae_actualEligibleMarkedClassOrbitScalar_readback retained marked sameClass
    qualified two hd positive tau fA cumulant
  have targetClass : definition514AnyRootMarkedExactFClass caps ell
      ⟨Finset.Icc 1 Q.card, ranked marked⟩ = (classMap Q retained).1 := by
    have source : (⟨definition514AnyRootMarkedExactFClass caps ell ⟨Q, marked⟩,
        rfl, ⟨⟨Q, marked⟩, rfl, qualified⟩⟩ : Eligible caps ell Q) = retained := Subtype.ext sameClass
    exact (ranked_class marked qualified).symm.trans (congrArg (fun c => (classMap Q c).1) source)
  have targetRead := ae_actualEligibleMarkedClassOrbitScalar_readback (classMap Q retained)
    (ranked marked) targetClass (ranked_qualified marked qualified) two hd positive tau fA cumulant
  have comparison := ae_orbit_normalization marked qualified two hd positive tau fA cumulant
  let chart := MeasurableEquiv.piCongrLeft (fun _ : {label : ℕ // label ∈ Q} => PhasePoint d)
    (rootNames Q).symm
  have preserving : MeasurePreserving chart := volume_measurePreserving_piCongrLeft _ (rootNames Q).symm
  have pulled := preserving.quasiMeasurePreserving.ae sourceRead
  filter_upwards [targetRead, comparison, pulled] with z targetEqual orbitEqual sourceEqual
  have chart_read : chart z = fun label => z (rootNames Q label) := by
    funext label
    change (Equiv.piCongrLeft (fun _ : {label : ℕ // label ∈ Q} => PhasePoint d)
      (rootNames Q).symm) z label = _
    simp only [Equiv.piCongrLeft_apply_eq_cast, cast_eq, Equiv.symm_symm]
  rw [chart_read] at sourceEqual
  exact targetEqual.trans (orbitEqual.trans sourceEqual.symm)

/-- The complete actual raw cumulant on arbitrary literal roots is the same
AE function as the original paper-root raw sum in increasing root coordinates.
Every eligible class, nonroot permutation and factorial is retained. -/
theorem ae_actualNextLayerRawCumulant_root_normalization
    (caps : Definition57Parameters) (ell : ℕ) (two : 2 ≤ caps.Lambda)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
    (fA : PhasePoint d → ℝ) (cumulant : Definition514NormalizedRelabelingCoherentCumulant d)
    (Q : Finset ℕ) :
    ∀ᵐ z : Definition514RootLabelConfiguration d (Finset.Icc 1 Q.card) ∂volume,
      actualNextLayerRawCumulant caps ell two hd positive tau fA cumulant (Finset.Icc 1 Q.card) z =
        actualNextLayerRawCumulant caps ell two hd positive tau fA cumulant Q
          (fun label => z (rootNames Q label)) := by
  letI : Finite (Eligible caps ell Q) := definition514Equation561EligibleRetainedClass_finite Q
  letI : Fintype (Eligible caps ell Q) := Fintype.ofFinite _
  letI : Finite (Eligible caps ell (Finset.Icc 1 Q.card)) :=
    definition514Equation561EligibleRetainedClass_finite (Finset.Icc 1 Q.card)
  letI : Fintype (Eligible caps ell (Finset.Icc 1 Q.card)) := Fintype.ofFinite _
  have terms := ae_all_iff.mpr (fun retained : Eligible caps ell Q =>
    ae_class_normalization retained two hd positive tau fA cumulant.coherent)
  filter_upwards [terms] with z equal
  unfold actualNextLayerRawCumulant
  rw [tsum_fintype, tsum_fintype,
    ← Equiv.sum_comp (classMap (caps := caps) (ell := ell) Q)]
  exact Finset.sum_congr rfl (fun retained _ => equal retained)

end
end Boltzmann.HardSphere.Section5ActualAE.Topological.Section5ActualRawCumulantRootNormalization
