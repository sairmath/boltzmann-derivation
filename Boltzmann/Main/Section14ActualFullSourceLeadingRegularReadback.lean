module

public import Boltzmann.Main.Section14ActualFullSourceLeadingClassEquivalence
public import Boltzmann.Estimates.Section14OriginalLayerLeadingRegularSum
public import Boltzmann.Molecule.MixedFixedRootCompositionTopFixedLaw

/-!
# The original positive leading paper slice

Every original paper permutation slot is read through its genuine rooted
isomorphism, with the whole strict-domain input and the printed epsilon
factor retained. The first-layer clock change is an identity at every
fixed root. Kernel independence changes only the actual finite schedule
and branch presentations, without an integrability premise.

The proved full-source class equivalence then reindexes the literal
selected Definition 5.11 sum. The existing leading tree split,
non-descendant cancellation and real cutoff identify its regular part
with the original finite tree approximation. Native weights and their
explicit residuals are not made constant by this paper-only identity.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Main.Section14ActualFullSourceLeadingRegularReadback

open Classical MeasureTheory Boltzmann.Molecule Boltzmann.HardSphere
open Boltzmann.Estimates.Section14ActualFNativePaperStep
open Section14ActualLeadingFullSourceBridge Section14ActualFullSourceLeadingClassEquivalence
open RetainedFixedTopDisintegration FixedTopIsoVolume MixedFixedRootCompositionTopFixed
open scoped BigOperators

noncomputable section

private def signedTerm {d : ℕ} (M : LabeledMolecule)
    (schedule : M.data.incidence.Definition73AtomLinearization)
    (family : M.data.incidence.Definition73AtomBranchPresentationFamily)
    (epsilon : ℝ) (tau : PositiveLayerWidth) (g : PhasePoint d → ℝ) (root : PhasePoint d) : ℝ :=
  (-1 : ℝ) ^ M.data.incidence.overlapAtoms.card *
    definition73AssociatedEpsilonFactor d M.data.incidence epsilon *
    ∫ state, M.data.section14InputQ tau g state
      ∂retainedFixedTopKernel schedule M.wellFormed.linePathWellFormed family epsilon (fun _ => root)

private theorem signedTerm_choices {d : ℕ} (M : LabeledMolecule)
    (first second : M.data.incidence.Definition73AtomLinearization)
    (firstFamily secondFamily : M.data.incidence.Definition73AtomBranchPresentationFamily)
    {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
    (g : PhasePoint d → ℝ) (root : PhasePoint d) :
    signedTerm M first firstFamily epsilon tau g root =
      signedTerm M second secondFamily epsilon tau g root := by
  unfold signedTerm
  rw [retainedFixedTopKernel_eq_of_choices first second M.wellFormed.linePathWellFormed
    firstFamily secondFamily positive]

private def regularValue {d : ℕ} (M : LabeledMolecule)
    (epsilon : ℝ) (tau : PositiveLayerWidth) (g : PhasePoint d → ℝ) (root : PhasePoint d) : ℝ :=
  signedTerm M M.wellFormed.parentAcyclic.definition73AtomLinearization
    M.section14CanonicalPresentations epsilon tau g root

private theorem atomPositive (raw : RawIncidence) (hasAtom : Nonempty raw.Atom) :
    0 < raw.atomCount := by
  obtain ⟨atom⟩ := hasAtom
  exact (Nat.zero_le atom.val.val).trans_lt atom.val.isLt

private def lastAtom (M : LabeledMolecule) (hasAtom : Nonempty M.data.incidence.Atom) :
    M.data.incidence.Atom :=
  M.wellFormed.parentAcyclic.definition73AtomLinearization.atomAt
    ⟨M.data.incidence.atomCount - 1, by have := atomPositive M.data.incidence hasAtom; omega⟩

private theorem lastAtom_noParent (M : LabeledMolecule)
    (hasAtom : Nonempty M.data.incidence.Atom) :
    ∀ parent : M.data.incidence.Atom, ¬ M.data.incidence.Parent parent (lastAtom M hasAtom) := by
  intro parent relation
  have earlier := M.wellFormed.parentAcyclic.definition73AtomLinearization.indexOf_lt_of_parent relation
  unfold lastAtom at earlier
  rw [RawIncidence.Definition73AtomLinearization.indexOf_atomAt] at earlier
  have bound := (M.wellFormed.parentAcyclic.definition73AtomLinearization.indexOf parent).isLt
  change M.data.incidence.atomCount - 1 < _ at earlier
  omega

private theorem regularValue_iso {source target : LabeledMolecule}
    (iso : LabeledMoleculeIso source target)
    (rootLine : source.data.incidence.Line) (isRoot : source.data.layers.IsRootLine rootLine)
    (connected : ∀ line : source.data.incidence.Line,
      definition57ExactComponentOfLine source rootLine = definition57ExactComponentOfLine source line)
    (hasAtom : Nonempty source.data.incidence.Atom) {d : ℕ}
    {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
    (g : PhasePoint d → ℝ) (root : PhasePoint d) :
    regularValue source epsilon tau g root = regularValue target epsilon tau g root := by
  let current := lastAtom source hasAtom
  have sourceNoParent := lastAtom_noParent source hasAtom
  have targetNoParent : ∀ parent : target.data.incidence.Atom,
      ¬ target.data.incidence.Parent parent (iso.dataIso.incidenceIso.atomEquiv current) := by
    intro parent relation
    obtain ⟨original, rfl⟩ := iso.dataIso.incidenceIso.atomEquiv.surjective parent
    exact sourceNoParent original ((iso.dataIso.incidenceIso.parent_iff original current).mp relation)
  have fixedMap : fixedPhaseEquiv iso.dataIso.incidenceIso d
      (fun _ : FixedTopEdge source.data.incidence => root) =
      (fun _ : FixedTopEdge target.data.incidence => root) := by
    funext edge
    obtain ⟨original, rfl⟩ := (fixedEdgeEquiv iso.dataIso.incidenceIso).surjective edge
    exact MeasurableEquiv.piCongrLeft_apply_apply
      (β := fun _ : FixedTopEdge target.data.incidence => PhasePoint d)
      (fixedEdgeEquiv iso.dataIso.incidenceIso) (fun _ => root) original
  have canonical := iso.section14Canonical_signed_normalized_input_map rootLine isRoot connected
    current sourceNoParent targetNoParent epsilon (fun _ => root) tau g
  rw [fixedMap] at canonical
  exact (signedTerm_choices source _ _ _ _ positive tau g root).trans
    (canonical.trans (signedTerm_choices target _ _ _ _ positive tau g root))

private theorem boundary_form (M : LabeledMolecule)
    (root : MoleculeData.HasUniqueRootLabeledOne M)
    (connected : ∀ line : M.data.incidence.Line,
      definition57ExactComponentOfLine M (M.section14RootLine root) = definition57ExactComponentOfLine M line)
    (hasAtom : Nonempty M.data.incidence.Atom)
    (fixedRootEnd : ∀ edge : M.data.incidence.Edge,
      M.data.incidence.edgeForm edge = .nonemptyEnd .fixed ↔
        edge = (M.wellFormed.lineEndWellFormed.topEndOf (M.section14RootLine root)).val) :
    (M.section14RootBoundary root connected hasAtom).data.incidence.edgeForm =
      M.data.incidence.edgeForm := by
  refine funext (fun (edge : M.data.incidence.Edge) => ?_)
  let top : M.data.incidence.Edge :=
    (M.wellFormed.lineEndWellFormed.topEndOf (M.section14RootLine root)).val
  change (if edge ∈ ({top} : Finset M.data.incidence.Edge) then EdgeForm.nonemptyEnd .fixed else
    match M.data.incidence.edgeForm edge with
    | .nonemptyEnd _ => EdgeForm.nonemptyEnd .free
    | form => form) = M.data.incidence.edgeForm edge
  simp only [Finset.mem_singleton]
  by_cases same : edge = top
  · rw [ite_eq_left same]
    exact ((fixedRootEnd edge).mpr same).symm
  · rw [ite_eq_right same]
    cases form : M.data.incidence.edgeForm edge with
    | bond => rfl
    | emptyEnd => rfl
    | nonemptyEnd status =>
      cases status with
      | free => rfl
      | fixed => exact False.elim (same ((fixedRootEnd edge).mp form))

private def fixedBoundaryIso (M : LabeledMolecule)
    (root : MoleculeData.HasUniqueRootLabeledOne M)
    (connected : ∀ line : M.data.incidence.Line,
      definition57ExactComponentOfLine M (M.section14RootLine root) = definition57ExactComponentOfLine M line)
    (hasAtom : Nonempty M.data.incidence.Atom) (noLinks : M.data.incidence.linkCount = 0)
    (fixedRootEnd : ∀ edge : M.data.incidence.Edge,
      M.data.incidence.edgeForm edge = .nonemptyEnd .fixed ↔
        edge = (M.wellFormed.lineEndWellFormed.topEndOf (M.section14RootLine root)).val) :
    LabeledMoleculeIso M (M.section14RootBoundary root connected hasAtom) where
  dataIso :=
    { incidenceIso :=
        { atomEquiv := Equiv.refl _
          edgeEquiv := Equiv.refl _
          portEquiv := Equiv.refl _
          lineEquiv := Equiv.refl _
          linkEquiv := Equiv.refl _
          atomKind_map := fun _ => rfl
          edgeForm_map := fun edge => congrFun (boundary_form M root connected hasAtom fixedRootEnd) edge
          portEdge_map := fun _ => rfl
          portAtom_map := fun _ => rfl
          portSide_map := fun _ => rfl
          lineOfEdge_map := fun _ => rfl }
      bounds_eq := rfl
      atomLayer_map := fun _ => rfl
      startLayer_map := fun _ => rfl
      finishLayer_map := fun _ => rfl
      linkEnds_map := by intro link; exact Fin.elim0 (Fin.cast noLinks link.val) }
  rootLabel_map := fun _ _ => rfl

private def leadingValue (earlier : MoleculeData.Definition320TParameters) (n : ℕ) {d : ℕ}
    (epsilon : ℝ) (tau : PositiveLayerWidth) (g : PhasePoint d → ℝ) (root : PhasePoint d)
    (positive : 0 < epsilon) : Section14ActualLeadingClass earlier n → ℝ :=
  Quotient.lift (fun M => regularValue M.1 epsilon tau g root) (by
    intro source target related
    obtain ⟨iso⟩ := related
    exact regularValue_iso iso (source.1.section14RootLine source.2.exactT.2.2.2.1)
      (source.1.section14RootLine_isRoot source.2.exactT.2.2.2.1)
      (section14_exact_T_connected source.2.exactT) source.2.hasAtom positive tau g root)

private theorem descendant_value {n d : ℕ} {M : LabeledMolecule}
    (tree : Section14DescendantTree n M) {epsilon : ℝ} (positive : 0 < epsilon)
    (tau : PositiveLayerWidth) (g : PhasePoint d → ℝ) (root : PhasePoint d) :
    regularValue M epsilon tau g root = tree.canonicalSignedPositiveInput epsilon tau tau.val g root := by
  let B := M.section14RootBoundary tree.uniqueRoot tree.connected tree.hasAtom
  have iso := fixedBoundaryIso M tree.uniqueRoot tree.connected tree.hasAtom tree.noInitialLinks tree.fixedRootEnd
  have mapped := regularValue_iso iso (M.section14RootLine tree.uniqueRoot)
    (M.section14RootLine_isRoot tree.uniqueRoot) tree.connected tree.hasAtom positive tau g root
  rw [tree.canonicalSignedPositiveInput_at_layer_end]
  rw [← mul_assoc]
  change regularValue M epsilon tau g root = signedTerm B tree.canonicalSchedule
    B.section14CanonicalPresentations epsilon tau g root
  exact mapped.trans (signedTerm_choices B _ _ _ _ positive tau g root)

private theorem nonDescendant_value {ell cap n d : ℕ} {M : LabeledMolecule}
    (tree : Section14ProperNonDescendantTree ell cap n M)
    {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
    (g : PhasePoint d → ℝ) (root : PhasePoint d) :
    regularValue M epsilon tau g root =
      M.section14TreeRegularRootTerm tree.toSection14NonDescendantTree epsilon tau g root := by
  let B := M.section14RootBoundary tree.uniqueRoot tree.connected tree.hasAtom
  have iso := fixedBoundaryIso M tree.uniqueRoot tree.connected tree.hasAtom tree.noInitialLinks tree.fixedRootEnd
  have mapped := regularValue_iso iso (M.section14RootLine tree.uniqueRoot)
    (M.section14RootLine_isRoot tree.uniqueRoot) tree.connected tree.hasAtom positive tau g root
  let current := M.section14CanonicalHighestOutside
    (M.section14RootAtom tree.uniqueRoot tree.connected tree.hasAtom) tree.outside
  have noParent : ∀ parent : B.data.incidence.Atom, ¬ B.data.incidence.Parent parent current := by
    intro parent relation
    exact (M.data.incidence.section14_highest_outside_has_no_parent _ _
      (M.section14CanonicalHighestOutside_spec _ tree.outside)).2 parent
        ((M.section14RootBoundary_parent_iff tree.uniqueRoot tree.connected tree.hasAtom parent current).mp relation)
  change regularValue M epsilon tau g root = signedTerm B
    (B.section14CanonicalLastSchedule current noParent) B.section14CanonicalPresentations epsilon tau g root
  exact mapped.trans (signedTerm_choices B _ _ _ _ positive tau g root)

private theorem leadingValue_eq_regularTerm
    (earlier : MoleculeData.Definition320TParameters) (firstLayer : earlier.ell = 1)
    {n d : ℕ} (below : n + 1 < earlier.clusterCap)
    (C : Section14ActualLeadingClass earlier n) {epsilon : ℝ} (positive : 0 < epsilon)
    (tau : PositiveLayerWidth) (g : PhasePoint d → ℝ) (root : PhasePoint d) :
    leadingValue earlier n epsilon tau g root positive C =
      section14ActualLeadingRegularTerm earlier firstLayer below C epsilon tau g root := by
  obtain ⟨branch, rfl⟩ := (section14ActualLeadingClassEquiv earlier firstLayer below).surjective C
  cases branch with
  | inl tree =>
    change leadingValue earlier n epsilon tau g root positive
        (section14DescendantClassToActualLeading earlier firstLayer below tree) =
      section14ActualLeadingRegularTerm earlier firstLayer below
        (section14DescendantClassToActualLeading earlier firstLayer below tree) epsilon tau g root
    rw [section14ActualLeadingRegularTerm_descendant]
    refine Quotient.inductionOn tree ?_
    intro M
    rw [section14TreeClassSignedPositiveInput_mk]
    exact descendant_value M.2 positive tau g root
  | inr tree =>
    change leadingValue earlier n epsilon tau g root positive
        (section14NonDescendantClassToActualLeading earlier tree) =
      section14ActualLeadingRegularTerm earlier firstLayer below
        (section14NonDescendantClassToActualLeading earlier tree) epsilon tau g root
    rw [section14ActualLeadingRegularTerm_nonDescendant]
    refine Quotient.inductionOn tree ?_
    intro M
    exact nonDescendant_value M.2 positive tau g root

private theorem paperRow_eq_boundary {parameters : Definition57Parameters} {ell d : ℕ}
    (M : Definition57ExactF parameters ell 1)
    (supported : M.1.data.IsFull ∧ M.1.data.incidence.linkCount = 0)
    (hasAtom : Nonempty M.1.data.incidence.Atom) {epsilon : ℝ} (positive : 0 < epsilon)
    (tau : PositiveLayerWidth) (g : PhasePoint d → ℝ) (phase : PhasePoint d) :
    actualFNativePaperRow (actualFNativePaperGeometry parameters ell) M epsilon tau g phase =
      regularValue (actualLeadingFullSourceBoundary M supported hasAtom) epsilon tau g
        (Kinetic.freeTransport (-((ell : ℝ) * (tau.val : ℝ))) phase) := by
  unfold actualFNativePaperRow
  rw [dite_eq_left supported, dite_eq_left hasAtom]
  dsimp only
  exact signedTerm_choices (actualLeadingFullSourceBoundary M supported hasAtom)
    _ _ _ _ positive tau g _

private theorem paperRow_iso {parameters : Definition57Parameters} {ell d : ℕ}
    (source target : Definition57ExactF parameters ell 1)
    (iso : LabeledMoleculeIso source.1 target.1)
    (sourceSupport : source.1.data.IsFull ∧ source.1.data.incidence.linkCount = 0)
    (targetSupport : target.1.data.IsFull ∧ target.1.data.incidence.linkCount = 0)
    (sourceHasAtom : Nonempty source.1.data.incidence.Atom)
    (targetHasAtom : Nonempty target.1.data.incidence.Atom)
    {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
    (g : PhasePoint d → ℝ) (phase : PhasePoint d) :
    actualFNativePaperRow (actualFNativePaperGeometry parameters ell) source epsilon tau g phase =
      actualFNativePaperRow (actualFNativePaperGeometry parameters ell) target epsilon tau g phase := by
  let first := (actualFNativePaperGeometry parameters ell).rooted source sourceSupport sourceHasAtom
  let second := (actualFNativePaperGeometry parameters ell).rooted target targetSupport targetHasAtom
  let lifted := iso.section14RootBoundary sourceSupport.2 first.uniqueRoot second.uniqueRoot
    first.connected second.connected sourceHasAtom targetHasAtom
  rw [paperRow_eq_boundary source sourceSupport sourceHasAtom positive,
    paperRow_eq_boundary target targetSupport targetHasAtom positive]
  exact regularValue_iso lifted (source.1.section14RootLine first.uniqueRoot)
    (source.1.section14RootLine_isRoot first.uniqueRoot)
    (source.1.section14RootBoundary_connected first.uniqueRoot first.connected sourceHasAtom)
    sourceHasAtom positive tau g _

private theorem paperRow_iso_from_source {parameters : Definition57Parameters} {ell d : ℕ}
    (source target : Definition57ExactF parameters ell 1)
    (iso : LabeledMoleculeIso source.1 target.1)
    (supported : source.1.data.IsFull ∧ source.1.data.incidence.linkCount = 0)
    (hasAtom : Nonempty source.1.data.incidence.Atom)
    {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
    (g : PhasePoint d → ℝ) (phase : PhasePoint d) :
    actualFNativePaperRow (actualFNativePaperGeometry parameters ell) source epsilon tau g phase =
      actualFNativePaperRow (actualFNativePaperGeometry parameters ell) target epsilon tau g phase := by
  have links : target.1.data.incidence.linkCount = source.1.data.incidence.linkCount := by
    simpa only [Identity.card] using (Fintype.card_congr iso.dataIso.incidenceIso.linkEquiv).symm
  have targetSupport : target.1.data.IsFull ∧ target.1.data.incidence.linkCount = 0 :=
    ⟨iso.dataIso.isFull_iff.mpr supported.1, links.trans supported.2⟩
  have targetHasAtom : Nonempty target.1.data.incidence.Atom :=
    Nonempty.map iso.dataIso.incidenceIso.atomEquiv hasAtom
  exact paperRow_iso source target iso supported targetSupport hasAtom targetHasAtom positive tau g phase

private theorem paperRow_firstLayer {parameters : Definition57Parameters} {ell d : ℕ}
    {earlier : MoleculeData.Definition320TParameters}
    (agreement : Definition57320ExactTParameterAgreement parameters ell earlier)
    (M : Definition57ExactF parameters ell 1)
    (supported : M.1.data.IsFull ∧ M.1.data.incidence.linkCount = 0)
    (hasAtom : Nonempty M.1.data.incidence.Atom) {n : ℕ}
    (leading : Section14ActualLeadingRepresentative earlier n
      (actualLeadingFullSourceBoundary M supported hasAtom))
    {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
    (g : PhasePoint d → ℝ) (phase : PhasePoint d) :
    actualFNativePaperRow (actualFNativePaperGeometry parameters ell) M epsilon tau g phase =
      leadingValue earlier.section14FirstLayer n epsilon tau g
        (Kinetic.freeTransport (-(tau.val : ℝ)) phase) positive
        (section14LeadingClassFirstLayer earlier (Quotient.mk _
          ⟨actualLeadingFullSourceBoundary M supported hasAtom, leading⟩)) := by
  let B := actualLeadingFullSourceBoundary M supported hasAtom
  have noLinks : B.data.incidence.linkCount = 0 := leading.exactT.2.2.1
  let N := B.section14FirstLayer noLinks
  rw [paperRow_eq_boundary M supported hasAtom positive]
  change regularValue B epsilon tau g (Kinetic.freeTransport (-((ell : ℝ) * (tau.val : ℝ))) phase) =
    regularValue N epsilon tau g (Kinetic.freeTransport (-(tau.val : ℝ)) phase)
  have lower : B.data.layers.bounds.ellLo = ell := leading.exactT.1.trans agreement.layer_eq
  have upper : B.data.layers.bounds.ellHi = ell := leading.exactT.2.1.trans agreement.layer_eq
  have clock := B.section14FirstLayer_retainedRootIntegral noLinks
    (lower.trans upper.symm) B.wellFormed.parentAcyclic.definition73AtomLinearization
    B.section14CanonicalPresentations epsilon tau g phase
  have rootClock : Kinetic.freeTransport (-((B.data.layers.bounds.ellLo : ℝ) * (tau.val : ℝ))) phase =
      Kinetic.freeTransport (-((ell : ℝ) * (tau.val : ℝ))) phase := by rw [lower]
  rw [rootClock] at clock
  calc
    _ = signedTerm N B.wellFormed.parentAcyclic.definition73AtomLinearization
        B.section14CanonicalPresentations epsilon tau g (Kinetic.freeTransport (-(tau.val : ℝ)) phase) :=
      congrArg (fun integral : ℝ => (-1 : ℝ) ^ B.data.incidence.overlapAtoms.card *
        definition73AssociatedEpsilonFactor d B.data.incidence epsilon * integral) clock.symm
    _ = _ := signedTerm_choices N _ _ _ _ positive tau g _

private def paperClassRow {parameters : Definition57Parameters} {ell d : ℕ}
    (cls : Definition511T parameters ell) (epsilon : ℝ)
    (tau : PositiveLayerWidth) (g : PhasePoint d → ℝ) (phase : PhasePoint d) : ℝ :=
  let P := definition57ExactFRemark513NormalizedRepresentative parameters ell 1 (Quotient.out cls)
  (∑ permutation : NonrootLinePermutation P.1,
    actualFNativePaperRow (actualFNativePaperGeometry parameters ell)
      (definition57ExactFRelabelByNonrootPermutation parameters ell 1 P permutation)
      epsilon tau g phase) / ((definition537Definition511FParticleCount cls - 1).factorial : ℝ)

private theorem paperClassRow_eq {parameters : Definition57Parameters} {ell d : ℕ}
    (cls : Definition511T parameters ell)
    (supported : (Quotient.out cls).1.data.IsFull ∧ (Quotient.out cls).1.data.incidence.linkCount = 0)
    (hasAtom : Nonempty (Quotient.out cls).1.data.incidence.Atom)
    {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
    (g : PhasePoint d → ℝ) (phase : PhasePoint d) :
    paperClassRow cls epsilon tau g phase =
      actualFNativePaperRow (actualFNativePaperGeometry parameters ell) (Quotient.out cls) epsilon tau g phase := by
  let M := Quotient.out cls
  let P := definition57ExactFRemark513NormalizedRepresentative parameters ell 1 M
  have each (permutation : NonrootLinePermutation P.1) :
      actualFNativePaperRow (actualFNativePaperGeometry parameters ell)
        (definition57ExactFRelabelByNonrootPermutation parameters ell 1 P permutation) epsilon tau g phase =
      actualFNativePaperRow (actualFNativePaperGeometry parameters ell) M epsilon tau g phase := by
    let slot : Definition57ExactF parameters ell 1 :=
      definition57ExactFRelabelByNonrootPermutation parameters ell 1 P permutation
    let normalization : LabeledMoleculeIso M.1 P.1 :=
      definition57ExactFRemark513NormalizationIso parameters ell 1 M
    let relabeling : LabeledMoleculeIso P.1 slot.1 := P.1.relabelByNonrootPermutationIso permutation
    let iso : LabeledMoleculeIso M.1 slot.1 := normalization.trans relabeling
    change actualFNativePaperRow (actualFNativePaperGeometry parameters ell) slot epsilon tau g phase =
      actualFNativePaperRow (actualFNativePaperGeometry parameters ell) M epsilon tau g phase
    exact (paperRow_iso_from_source M slot iso supported hasAtom positive tau g phase).symm
  have count : definition537Definition511FParticleCount cls = M.1.data.incidence.particleLineNumber := by
    rw [← Quotient.out_eq cls]
    rfl
  have roots : P.1.labels.rootLabelSet P.1.data.layers = Finset.Icc 1 1 := P.2.1.2.2.1
  have nonroot := nonrootLineNumber_eq_particleLineNumber_sub_of_rootLabelSet_eq_Icc P.1 1 roots
  change (∑ permutation : NonrootLinePermutation P.1,
    actualFNativePaperRow (actualFNativePaperGeometry parameters ell)
      (definition57ExactFRelabelByNonrootPermutation parameters ell 1 P permutation)
      epsilon tau g phase) / ((definition537Definition511FParticleCount cls - 1).factorial : ℝ) = _
  have sumRead : (∑ permutation : NonrootLinePermutation P.1,
      actualFNativePaperRow (actualFNativePaperGeometry parameters ell)
        (definition57ExactFRelabelByNonrootPermutation parameters ell 1 P permutation)
        epsilon tau g phase) =
      ∑ _ : NonrootLinePermutation P.1,
        actualFNativePaperRow (actualFNativePaperGeometry parameters ell) M epsilon tau g phase := by
    apply Finset.sum_congr rfl
    intro permutation _
    exact each permutation
  rw [sumRead]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, NonrootLinePermutation.card, nonroot, count]
  change (((M.1.data.incidence.particleLineNumber - 1).factorial : ℝ) * _) /
    ((M.1.data.incidence.particleLineNumber - 1).factorial : ℝ) = _
  exact mul_div_cancel_left₀ _ (by exact_mod_cast Nat.factorial_ne_zero _)

private def selected {parameters : Definition57Parameters} {ell : ℕ}
    (earlier : MoleculeData.Definition320TParameters) (cls : Definition511T parameters ell) : Prop :=
  ∃ (supported : (Quotient.out cls).1.data.IsFull ∧ (Quotient.out cls).1.data.incidence.linkCount = 0)
    (hasAtom : Nonempty (Quotient.out cls).1.data.incidence.Atom),
    Section14ActualLeadingRepresentative earlier (Quotient.out cls).1.data.incidence.atomCount
      (actualLeadingFullSourceBoundary (Quotient.out cls) supported hasAtom)

private def selectedRow {parameters : Definition57Parameters} {ell d : ℕ}
    (earlier : MoleculeData.Definition320TParameters) (cls : Definition511T parameters ell)
    (epsilon : ℝ) (tau : PositiveLayerWidth) (g : PhasePoint d → ℝ) (phase : PhasePoint d) : ℝ :=
  if support : (Quotient.out cls).1.data.IsFull ∧ (Quotient.out cls).1.data.incidence.linkCount = 0 then
    if hasAtom : Nonempty (Quotient.out cls).1.data.incidence.Atom then
      if Section14ActualLeadingRepresentative earlier (Quotient.out cls).1.data.incidence.atomCount
          (actualLeadingFullSourceBoundary (Quotient.out cls) support hasAtom) then
        paperClassRow cls epsilon tau g phase
      else 0
    else 0
  else 0

private theorem selectedRow_active {parameters : Definition57Parameters} {ell d : ℕ}
    (earlier : MoleculeData.Definition320TParameters) (cls : Definition511T parameters ell)
    (active : selected earlier cls) (epsilon : ℝ) (tau : PositiveLayerWidth)
    (g : PhasePoint d → ℝ) (phase : PhasePoint d) :
    selectedRow earlier cls epsilon tau g phase = paperClassRow cls epsilon tau g phase := by
  obtain ⟨support, hasAtom, leading⟩ := active
  simp only [selectedRow, dite_eq_left support, dite_eq_left hasAtom, ite_eq_left leading]

private theorem selectedRow_inactive {parameters : Definition57Parameters} {ell d : ℕ}
    (earlier : MoleculeData.Definition320TParameters) (cls : Definition511T parameters ell)
    (inactive : ¬ selected earlier cls) (epsilon : ℝ) (tau : PositiveLayerWidth)
    (g : PhasePoint d → ℝ) (phase : PhasePoint d) : selectedRow earlier cls epsilon tau g phase = 0 := by
  unfold selectedRow
  split_ifs with support hasAtom leading
  · exact False.elim (inactive ⟨support, hasAtom, leading⟩)
  all_goals rfl

private theorem selected_order {parameters : Definition57Parameters} {ell : ℕ}
    (earlier : MoleculeData.Definition320TParameters) (Lambda : ℝ)
    (cap : earlier.clusterCap = ⌈Lambda⌉₊)
    (cls : {cls : Definition511T parameters ell // selected earlier cls}) :
    1 ≤ (Quotient.out cls.val).1.data.incidence.atomCount ∧
      ((Quotient.out cls.val).1.data.incidence.atomCount : ℝ) < Lambda - 1 := by
  obtain ⟨support, hasAtom, leading⟩ := cls.property
  let B := actualLeadingFullSourceBoundary (Quotient.out cls.val) support hasAtom
  have particle := section14_tree_particle_count B (B.section14RootLine leading.exactT.2.2.2.1)
    (section14_exact_T_connected leading.exactT) leading.rhoZero
  have below := leading.particleCap
  rw [particle, cap] at below
  change ((Quotient.out cls.val).1.data.incidence.atomCount + 1 : ℕ) < ⌈Lambda⌉₊ at below
  have realBelow' : (((Quotient.out cls.val).1.data.incidence.atomCount + 1 : ℕ) : ℝ) < Lambda :=
    Nat.lt_ceil.mp below
  refine ⟨atomPositive _ hasAtom, ?_⟩
  push_cast at realBelow'
  linarith

private def selectedIndex {parameters : Definition57Parameters} {ell : ℕ}
    (earlier : MoleculeData.Definition320TParameters) (Lambda : ℝ)
    (cap : earlier.clusterCap = ⌈Lambda⌉₊) (large : 1 < Lambda)
    (cls : {cls : Definition511T parameters ell // selected earlier cls}) :
    Fin (section14PaperTreeOrderCount Lambda) :=
  (section14PaperTreeOrderEquiv large).symm
    ⟨(Quotient.out cls.val).1.data.incidence.atomCount, selected_order earlier Lambda cap cls⟩

private theorem selectedIndex_read {parameters : Definition57Parameters} {ell : ℕ}
    (earlier : MoleculeData.Definition320TParameters) (Lambda : ℝ)
    (cap : earlier.clusterCap = ⌈Lambda⌉₊) (large : 1 < Lambda)
    (cls : {cls : Definition511T parameters ell // selected earlier cls}) :
    (selectedIndex earlier Lambda cap large cls).val + 1 =
      (Quotient.out cls.val).1.data.incidence.atomCount :=
  congrArg Subtype.val ((section14PaperTreeOrderEquiv large).apply_symm_apply
    ⟨(Quotient.out cls.val).1.data.incidence.atomCount, selected_order earlier Lambda cap cls⟩)

private def selectedToSigma {parameters : Definition57Parameters} {ell : ℕ}
    (earlier : MoleculeData.Definition320TParameters) (Lambda : ℝ)
    (cap : earlier.clusterCap = ⌈Lambda⌉₊) (large : 1 < Lambda)
    (cls : {cls : Definition511T parameters ell // selected earlier cls}) :
    Σ i : Fin (section14PaperTreeOrderCount Lambda),
      actualFullSourceLeadingClass parameters ell earlier (i.val + 1) := by
  refine ⟨selectedIndex earlier Lambda cap large cls, cls.val, ?_⟩
  obtain ⟨support, hasAtom, leading⟩ := cls.property
  refine ⟨support, hasAtom, ?_⟩
  rw [selectedIndex_read]
  exact leading

private def sigmaToSelected {parameters : Definition57Parameters} {ell : ℕ}
    (earlier : MoleculeData.Definition320TParameters) (Lambda : ℝ)
    (entry : Σ i : Fin (section14PaperTreeOrderCount Lambda),
      actualFullSourceLeadingClass parameters ell earlier (i.val + 1)) :
    {cls : Definition511T parameters ell // selected earlier cls} := by
  refine ⟨entry.2.val, ?_⟩
  obtain ⟨support, hasAtom, leading⟩ := entry.2.property
  have count : (Quotient.out entry.2.val).1.data.incidence.atomCount = entry.1.val + 1 := leading.atomCount
  refine ⟨support, hasAtom, ?_⟩
  rw [count]
  exact leading

private def selectedEquiv {parameters : Definition57Parameters} {ell : ℕ}
    (earlier : MoleculeData.Definition320TParameters) (Lambda : ℝ)
    (cap : earlier.clusterCap = ⌈Lambda⌉₊) (large : 1 < Lambda) :
    {cls : Definition511T parameters ell // selected earlier cls} ≃
      Σ i : Fin (section14PaperTreeOrderCount Lambda),
        actualFullSourceLeadingClass parameters ell earlier (i.val + 1) where
  toFun := selectedToSigma earlier Lambda cap large
  invFun := sigmaToSelected earlier Lambda
  left_inv cls := by apply Subtype.ext; rfl
  right_inv entry := by
    rcases entry with ⟨index, cls⟩
    have count : (Quotient.out cls.val).1.data.incidence.atomCount = index.val + 1 := by
      obtain ⟨support, hasAtom, leading⟩ := cls.property
      exact leading.atomCount
    have read := selectedIndex_read earlier Lambda cap large (sigmaToSelected earlier Lambda ⟨index, cls⟩)
    have indexSame : selectedIndex earlier Lambda cap large
        (sigmaToSelected earlier Lambda ⟨index, cls⟩) = index := by
      apply Fin.ext
      change (selectedIndex earlier Lambda cap large
        (sigmaToSelected earlier Lambda ⟨index, cls⟩)).val + 1 =
          (Quotient.out cls.val).1.data.incidence.atomCount at read
      omega
    apply Sigma.ext indexSame
    refine (Subtype.heq_iff_coe_eq ?_).mpr rfl
    intro original
    change
      (∃ (support : (Quotient.out original).1.data.IsFull ∧
          (Quotient.out original).1.data.incidence.linkCount = 0)
        (hasAtom : Nonempty (Quotient.out original).1.data.incidence.Atom),
        Section14ActualLeadingRepresentative earlier
          ((selectedIndex earlier Lambda cap large (sigmaToSelected earlier Lambda ⟨index, cls⟩)).val + 1)
          (actualLeadingFullSourceBoundary (Quotient.out original) support hasAtom)) ↔
      (∃ (support : (Quotient.out original).1.data.IsFull ∧
          (Quotient.out original).1.data.incidence.linkCount = 0)
        (hasAtom : Nonempty (Quotient.out original).1.data.incidence.Atom),
        Section14ActualLeadingRepresentative earlier (index.val + 1)
          (actualLeadingFullSourceBoundary (Quotient.out original) support hasAtom))
    rw [indexSame]

private theorem fiber_readback {parameters : Definition57Parameters} {ell d : ℕ}
    (earlier : MoleculeData.Definition320TParameters)
    (agreement : Definition57320ExactTParameterAgreement parameters ell earlier)
    {n : ℕ} (below : n + 1 < earlier.clusterCap)
    (cls : actualFullSourceLeadingClass parameters ell earlier n)
    {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
    (g : PhasePoint d → ℝ) (phase : PhasePoint d) :
    paperClassRow cls.val epsilon tau g phase =
      section14ActualLeadingRegularTerm earlier.section14FirstLayer rfl below
        (section14LeadingClassFirstLayer earlier
          (actualFullSourceLeadingClassEquiv parameters ell earlier agreement n cls))
        epsilon tau g (Kinetic.freeTransport (-(tau.val : ℝ)) phase) := by
  obtain ⟨support, hasAtom, leading⟩ := cls.property
  exact (paperClassRow_eq cls.val support hasAtom positive tau g phase).trans
    ((paperRow_firstLayer agreement (Quotient.out cls.val) support hasAtom leading positive tau g phase).trans
      (leadingValue_eq_regularTerm earlier.section14FirstLayer rfl below _ positive tau g _))

private theorem selected_sum_eq_original {parameters : Definition57Parameters} {ell d : ℕ}
    (earlier : MoleculeData.Definition320TParameters)
    (agreement : Definition57320ExactTParameterAgreement parameters ell earlier)
    (Lambda : ℝ) (cap : earlier.clusterCap = ⌈Lambda⌉₊) (large : 1 < Lambda)
    {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
    (g : PhasePoint d → ℝ) (phase : PhasePoint d) :
    (∑' cls : Definition511T parameters ell, selectedRow earlier cls epsilon tau g phase) =
      ∑ i : Fin (section14PaperTreeOrderCount Lambda),
        section14OriginalLayerLeadingRegularSum earlier (i.val + 1)
          (section14PaperLeading_order_below earlier cap large i) epsilon tau g
          (Kinetic.freeTransport (-(tau.val : ℝ)) phase) := by
  letI : Finite (Definition511T parameters ell) := definition511F_finite
  letI : Fintype (Definition511T parameters ell) := Fintype.ofFinite _
  letI : Fintype {cls : Definition511T parameters ell // selected earlier cls} := Fintype.ofFinite _
  letI : ∀ n, Fintype (actualFullSourceLeadingClass parameters ell earlier n) :=
    fun _ => Fintype.ofFinite _
  letI : ∀ n, Finite (Section14ActualLeadingClass earlier n) := section14ActualLeadingClass_finite earlier
  letI : ∀ n, Fintype (Section14ActualLeadingClass earlier n) := fun _ => Fintype.ofFinite _
  rw [tsum_fintype (L := SummationFilter.unconditional (Definition511T parameters ell))]
  rw [Finset.sum_congr_set {cls | selected earlier cls}
    (fun cls => selectedRow earlier cls epsilon tau g phase)
    (fun cls => paperClassRow cls.val epsilon tau g phase)
    (fun cls active => selectedRow_active earlier cls active epsilon tau g phase)
    (fun cls inactive => selectedRow_inactive earlier cls inactive epsilon tau g phase)]
  trans (∑ cls : {cls : Definition511T parameters ell // selected earlier cls},
    paperClassRow cls.val epsilon tau g phase)
  · apply Finset.sum_congr
    · ext cls
      simp only [Finset.mem_univ]
      exact iff_of_true trivial
        (@Finset.mem_univ {cls : Definition511T parameters ell // selected earlier cls}
          (Fintype.ofFinite _) cls)
    · intro cls _
      rfl
  trans (∑ entry : (Σ i : Fin (section14PaperTreeOrderCount Lambda),
    actualFullSourceLeadingClass parameters ell earlier (i.val + 1)),
    paperClassRow entry.2.val epsilon tau g phase)
  · exact Fintype.sum_equiv (selectedEquiv earlier Lambda cap large)
      (fun cls => paperClassRow cls.val epsilon tau g phase)
      (fun entry => paperClassRow entry.2.val epsilon tau g phase) (fun _ => rfl)
  rw [Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro index _
  simp_rw [fiber_readback earlier agreement (section14PaperLeading_order_below earlier cap large index)
    _ positive tau g phase]
  exact (actualFullSourceLeadingClassEquiv parameters ell earlier agreement (index.val + 1)).sum_comp
    (fun C => section14ActualLeadingRegularTerm earlier.section14FirstLayer rfl
      (section14PaperLeading_order_below earlier cap large index)
      (section14LeadingClassFirstLayer earlier C) epsilon tau g
      (Kinetic.freeTransport (-(tau.val : ℝ)) phase))

/-- The literal original positive leading paper slice, with every printed
permutation slot and its original factorial, is the existing finite tree
approximation after adding the original inverse free term. The source
qualification, class bijections, clocks and fixed-root integral values
are proved; no matching, L1, rate or class-sum equality is supplied. -/
theorem actualFNativePaper_positiveLeadingSlice_add_free_eq_finite
    {parameters : Definition57Parameters} {ell d : ℕ}
    {earlier : MoleculeData.Definition320TParameters}
    (agreement : Definition57320ExactTParameterAgreement parameters ell earlier)
    (Lambda : ℝ) (cap : earlier.clusterCap = ⌈Lambda⌉₊) (large : 1 < Lambda)
    (hd : 0 < d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
    (g : PhasePoint d → ℝ) (gMeasurable : Measurable g) (phase : PhasePoint d) :
    let selector := fun (cls : Definition511T parameters ell) (row : PhasePoint d → ℝ) =>
      fun phase =>
        if support : (Quotient.out cls).1.data.IsFull ∧ (Quotient.out cls).1.data.incidence.linkCount = 0 then
          if hasAtom : Nonempty (Quotient.out cls).1.data.incidence.Atom then
            if Section14ActualLeadingRepresentative earlier (Quotient.out cls).1.data.incidence.atomCount
                (actualLeadingFullSourceBoundary (Quotient.out cls) support hasAtom) then row phase else 0
          else 0
        else 0
    let originalPaperClassRow := fun (cls : Definition511T parameters ell) =>
      let P := definition57ExactFRemark513NormalizedRepresentative parameters ell 1 (Quotient.out cls)
      fun phase => (∑ permutation : NonrootLinePermutation P.1,
        actualFNativePaperRow (actualFNativePaperGeometry parameters ell)
          (definition57ExactFRelabelByNonrootPermutation parameters ell 1 P permutation)
          epsilon tau g phase) / ((definition537Definition511FParticleCount cls - 1).factorial : ℝ)
    let paperSlice := fun phase => ∑' cls : Definition511T parameters ell,
      selector cls (originalPaperClassRow cls) phase
    paperSlice phase + g (Kinetic.freeTransport (-(tau.val : ℝ)) phase) =
      section14FinitePositiveTreeApproximation (section14PaperTreeOrderCount Lambda)
        epsilon tau tau.val g (Kinetic.freeTransport (-(tau.val : ℝ)) phase) := by
  change (∑' cls : Definition511T parameters ell, selectedRow earlier cls epsilon tau g phase) +
    g (Kinetic.freeTransport (-(tau.val : ℝ)) phase) = _
  rw [selected_sum_eq_original earlier agreement Lambda cap large positive tau g phase, add_comm]
  exact section14OriginalLayerLeadingRegularApproximation_eq_finite earlier Lambda cap large
    hd positive tau g gMeasurable phase

end

end Boltzmann.Main.Section14ActualFullSourceLeadingRegularReadback
