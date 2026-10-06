module

public import Boltzmann.Main.Section14ActualLeadingFullSourceBridge
public import Boltzmann.Molecule.Section14RootBoundaryIso
public import Boltzmann.Molecule.Section14TreeClassEmbedding
public import Boltzmann.Molecule.Definition71IsomorphismInvariance

/-!
# Original full-source leading classes and fixed-root leading classes

The source remains a subtype of the original Definition 5.11 quotient.
Its actual boundary, rather than its full representative, has the frozen
fixed-root leading qualification and the original fixed atom count.

The inverse frees the original leading T's nonempty ends. Its unchanged
layers, labels, endpoint readers and connectivity produce the original
zero-rho tree qualification, hence genuine exact T and exact F membership.
The two roundtrips restore every molecule field and the original labels.
Only the roundtrips are isomorphisms; the end-decoration change itself is
never identified with an edge-form-preserving DataIso.

This supplies the actual class reindexing needed by the regular leading
paper sum. It does not assert regular-value equality or a rate budget.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Main.Section14ActualFullSourceLeadingClassEquivalence

open Classical Boltzmann.Molecule Boltzmann.HardSphere
open Boltzmann.Estimates.Section14ActualFNativePaperStep
open Section14ActualLeadingFullSourceBridge

noncomputable section

/-- The literal original positive-atom leading subfamily at fixed order.
Its original full representative is qualified through its actual boundary. -/
abbrev actualFullSourceLeadingClass (parameters : Definition57Parameters) (ell : ℕ)
    (earlier : MoleculeData.Definition320TParameters) (n : ℕ) :=
  {cls : Definition511T parameters ell //
    ∃ (supported : (Quotient.out cls).1.data.IsFull ∧ (Quotient.out cls).1.data.incidence.linkCount = 0)
      (hasAtom : Nonempty (Quotient.out cls).1.data.incidence.Atom),
      Section14ActualLeadingRepresentative earlier n
        (actualLeadingFullSourceBoundary (Quotient.out cls) supported hasAtom)}

private def freeMolecule (M : LabeledMolecule) : LabeledMolecule where
  data := M.data.definition73FreeEndRetag
  wellFormed := M.wellFormed.definition73FreeEndRetag
  labels := ⟨M.labels.toEmbedding⟩

private theorem free_uniqueRoot (M : LabeledMolecule)
    (root : MoleculeData.HasUniqueRootLabeledOne M) :
    MoleculeData.HasUniqueRootLabeledOne (freeMolecule M) := root

private theorem free_end_readers (M : LabeledMolecule) (line : M.data.incidence.Line) :
    ((freeMolecule M).wellFormed.lineEndWellFormed.bottomEndOf line).val =
        (M.wellFormed.lineEndWellFormed.bottomEndOf line).val ∧
      ((freeMolecule M).wellFormed.lineEndWellFormed.topEndOf line).val =
        (M.wellFormed.lineEndWellFormed.topEndOf line).val := by
  constructor
  · apply (M.wellFormed.lineEndWellFormed.existsUnique_bottomEnd line).unique
    · exact ⟨(M.data.incidence.definition73FreeEndRetag_isEndOnSide_iff .bottom _).mp
        ((freeMolecule M).wellFormed.lineEndWellFormed.bottomEndOf line).2,
        (freeMolecule M).wellFormed.lineEndWellFormed.lineOfEdge_bottomEndOf line⟩
    · exact ⟨(M.wellFormed.lineEndWellFormed.bottomEndOf line).2,
        M.wellFormed.lineEndWellFormed.lineOfEdge_bottomEndOf line⟩
  · apply (M.wellFormed.lineEndWellFormed.existsUnique_topEnd line).unique
    · exact ⟨(M.data.incidence.definition73FreeEndRetag_isEndOnSide_iff .top _).mp
        ((freeMolecule M).wellFormed.lineEndWellFormed.topEndOf line).2,
        (freeMolecule M).wellFormed.lineEndWellFormed.lineOfEdge_topEndOf line⟩
    · exact ⟨(M.wellFormed.lineEndWellFormed.topEndOf line).2,
        M.wellFormed.lineEndWellFormed.lineOfEdge_topEndOf line⟩

private theorem free_rootLine (M : LabeledMolecule)
    (root : MoleculeData.HasUniqueRootLabeledOne M) :
    (freeMolecule M).section14RootLine (free_uniqueRoot M root) = M.section14RootLine root := by
  exact (Classical.choose_spec root.1).2 _
    ((freeMolecule M).section14RootLine_isRoot (free_uniqueRoot M root))

private theorem free_root_top (M : LabeledMolecule)
    (root : MoleculeData.HasUniqueRootLabeledOne M) :
    ((freeMolecule M).wellFormed.lineEndWellFormed.topEndOf
        ((freeMolecule M).section14RootLine (free_uniqueRoot M root))).val =
      (M.wellFormed.lineEndWellFormed.topEndOf (M.section14RootLine root)).val := by
  rw [free_rootLine]
  exact (free_end_readers M (M.section14RootLine root)).2

private theorem free_component (M : LabeledMolecule) (line : M.data.incidence.Line) :
    definition57ExactComponentOfLine (freeMolecule M) line = definition57ExactComponentOfLine M line :=
  congrArg M.data.incidence.moleculeComponentOfEdge (free_end_readers M line).1

private theorem free_connected (M : LabeledMolecule)
    (root : MoleculeData.HasUniqueRootLabeledOne M)
    (connected : ∀ line : M.data.incidence.Line,
      definition57ExactComponentOfLine M (M.section14RootLine root) = definition57ExactComponentOfLine M line) :
    ∀ line : (freeMolecule M).data.incidence.Line,
      definition57ExactComponentOfLine (freeMolecule M)
          ((freeMolecule M).section14RootLine (free_uniqueRoot M root)) =
        definition57ExactComponentOfLine (freeMolecule M) line := by
  intro line
  rw [free_component, free_component]
  exact connected line

private theorem free_rho (M : LabeledMolecule)
    (root : MoleculeData.HasUniqueRootLabeledOne M)
    (connected : ∀ line : M.data.incidence.Line,
      definition57ExactComponentOfLine M (M.section14RootLine root) = definition57ExactComponentOfLine M line) :
    (freeMolecule M).data.incidence.recollisionNumber
        (freeMolecule M).wellFormed.bondOrientation Finset.univ =
      M.data.incidence.recollisionNumber M.wellFormed.bondOrientation Finset.univ := by
  rw [LabeledMolecule.section14_connected_rho_card (freeMolecule M)
      ((freeMolecule M).section14RootLine (free_uniqueRoot M root)) (free_connected M root connected),
    LabeledMolecule.section14_connected_rho_card M (M.section14RootLine root) connected]
  rfl

private theorem free_exactT {earlier : MoleculeData.Definition320TParameters} {n : ℕ}
    (M : LabeledMolecule) (leading : Section14ActualLeadingRepresentative earlier n M) :
    MoleculeData.ExactIsTRepresentative earlier (freeMolecule M) :=
  section14_tree_is_exact_T earlier (freeMolecule M) leading.exactT.1 leading.exactT.2.1
    leading.exactT.2.2.1 (free_uniqueRoot M leading.exactT.2.2.2.1)
    (free_connected M leading.exactT.2.2.2.1 (section14_exact_T_connected leading.exactT))
    ((free_rho M leading.exactT.2.2.2.1 (section14_exact_T_connected leading.exactT)).trans leading.rhoZero)
    leading.particleCap

private def freeExactF {parameters : Definition57Parameters} {ell : ℕ}
    {earlier : MoleculeData.Definition320TParameters}
    (agreement : Definition57320ExactTParameterAgreement parameters ell earlier) {n : ℕ}
    (M : LabeledMolecule) (leading : Section14ActualLeadingRepresentative earlier n M) :
    Definition57ExactF parameters ell 1 :=
  ⟨freeMolecule M,
    ((definition57ExactIsFRepresentative_one_and_noInitialLinks_iff_exactIsTRepresentative
      parameters ell earlier agreement (freeMolecule M)).mpr (free_exactT M leading)).1⟩

private theorem free_support {parameters : Definition57Parameters} {ell : ℕ}
    {earlier : MoleculeData.Definition320TParameters}
    (agreement : Definition57320ExactTParameterAgreement parameters ell earlier) {n : ℕ}
    (M : LabeledMolecule) (leading : Section14ActualLeadingRepresentative earlier n M) :
    (freeExactF agreement M leading).1.data.IsFull ∧
      (freeExactF agreement M leading).1.data.incidence.linkCount = 0 :=
  ⟨M.data.definition73FreeEndRetag_isFull, leading.exactT.2.2.1⟩

private def free_iso {source target : LabeledMolecule}
    (iso : LabeledMoleculeIso source target) (noLinks : source.data.incidence.linkCount = 0) :
    LabeledMoleculeIso (freeMolecule source) (freeMolecule target) where
  dataIso :=
    { incidenceIso :=
        { atomEquiv := iso.dataIso.incidenceIso.atomEquiv
          edgeEquiv := iso.dataIso.incidenceIso.edgeEquiv
          portEquiv := iso.dataIso.incidenceIso.portEquiv
          lineEquiv := iso.dataIso.incidenceIso.lineEquiv
          linkEquiv := iso.dataIso.incidenceIso.linkEquiv
          atomKind_map := iso.dataIso.incidenceIso.atomKind_map
          edgeForm_map := by
            intro edge
            change (match target.data.incidence.edgeForm (iso.dataIso.incidenceIso.edgeEquiv edge) with
              | .nonemptyEnd _ => EdgeForm.nonemptyEnd .free
              | form => form) =
              (match source.data.incidence.edgeForm edge with
              | .nonemptyEnd _ => EdgeForm.nonemptyEnd .free
              | form => form)
            rw [iso.dataIso.incidenceIso.edgeForm_map]
          portEdge_map := iso.dataIso.incidenceIso.portEdge_map
          portAtom_map := iso.dataIso.incidenceIso.portAtom_map
          portSide_map := iso.dataIso.incidenceIso.portSide_map
          lineOfEdge_map := iso.dataIso.incidenceIso.lineOfEdge_map }
      bounds_eq := iso.dataIso.bounds_eq
      atomLayer_map := iso.dataIso.atomLayer_map
      startLayer_map := iso.dataIso.startLayer_map
      finishLayer_map := iso.dataIso.finishLayer_map
      linkEnds_map := by intro link; exact Fin.elim0 (Fin.cast noLinks link.val) }
  rootLabel_map := iso.rootLabel_map

private def formAt (data : MoleculeData) (index : ℕ) : EdgeForm :=
  if valid : index < data.incidence.edgeCount then
    data.incidence.edgeForm (Identity.equivFin.symm ⟨index, valid⟩) else .emptyEnd

private theorem formAt_read (data : MoleculeData) (edge : data.incidence.Edge) :
    formAt data edge.val.val = data.incidence.edgeForm edge := by
  unfold formAt
  rw [dite_eq_left edge.val.isLt]
  rfl

private theorem noLink_false (raw : RawIncidence) (noLinks : raw.linkCount = 0)
    (link : raw.Link) : False :=
  Fin.elim0 (Fin.cast noLinks link.val)

private def free_boundary_dataIso {parameters : Definition57Parameters} {ell : ℕ}
    (M : Definition57ExactF parameters ell 1)
    (supported : M.1.data.IsFull ∧ M.1.data.incidence.linkCount = 0)
    (hasAtom : Nonempty M.1.data.incidence.Atom) :
    MoleculeDataIso (freeMolecule (actualLeadingFullSourceBoundary M supported hasAtom)).data M.1.data where
  incidenceIso :=
        { atomEquiv := Equiv.refl _
          edgeEquiv := Equiv.refl _
          portEquiv := Equiv.refl _
          lineEquiv := Equiv.refl _
          linkEquiv := Equiv.refl _
          atomKind_map := fun _ => rfl
          edgeForm_map := by
            intro edge
            have equal := congrArg (fun data => formAt data edge.val.val)
              (actualLeadingFullSourceBoundary_freeEndRetag M supported hasAtom)
            rw [formAt_read (actualLeadingFullSourceBoundary M supported hasAtom).data.definition73FreeEndRetag edge,
              formAt_read M.1.data edge] at equal
            exact equal.symm
          portEdge_map := fun _ => rfl
          portAtom_map := fun _ => rfl
          portSide_map := fun _ => rfl
          lineOfEdge_map := fun _ => rfl }
  bounds_eq := rfl
  atomLayer_map := fun _ => rfl
  startLayer_map := fun _ => rfl
  finishLayer_map := fun _ => rfl
  linkEnds_map := fun (link : M.1.data.incidence.Link) =>
    False.elim (noLink_false M.1.data.incidence supported.2 link)

private def free_boundary_iso {parameters : Definition57Parameters} {ell : ℕ}
    (M : Definition57ExactF parameters ell 1)
    (supported : M.1.data.IsFull ∧ M.1.data.incidence.linkCount = 0)
    (hasAtom : Nonempty M.1.data.incidence.Atom) :
    LabeledMoleculeIso (freeMolecule (actualLeadingFullSourceBoundary M supported hasAtom)) M.1 where
  dataIso := free_boundary_dataIso M supported hasAtom
  rootLabel_map := fun (line : M.1.data.incidence.Line) (_ : M.1.data.layers.IsRootLine line) =>
    show M.1.labels line = M.1.labels line from rfl

private theorem boundary_free_form_core (M : LabeledMolecule)
    (root : MoleculeData.HasUniqueRootLabeledOne M)
    (connected : ∀ line : M.data.incidence.Line,
      definition57ExactComponentOfLine M (M.section14RootLine root) = definition57ExactComponentOfLine M line)
    (hasAtom : Nonempty M.data.incidence.Atom)
    (fixedRootEnd : ∀ edge : M.data.incidence.Edge,
      M.data.incidence.edgeForm edge = .nonemptyEnd .fixed ↔
        edge = (M.wellFormed.lineEndWellFormed.topEndOf (M.section14RootLine root)).val) :
    ((freeMolecule M).section14RootBoundary (free_uniqueRoot M root)
      (free_connected M root connected) hasAtom).data.incidence.edgeForm = M.data.incidence.edgeForm := by
  refine funext (fun (edge : M.data.incidence.Edge) => ?_)
  let top : M.data.incidence.Edge := ((freeMolecule M).wellFormed.lineEndWellFormed.topEndOf
    ((freeMolecule M).section14RootLine (free_uniqueRoot M root))).val
  have topRead : top = (M.wellFormed.lineEndWellFormed.topEndOf (M.section14RootLine root)).val :=
    free_root_top M root
  change (if edge ∈ ({top} : Finset M.data.incidence.Edge) then EdgeForm.nonemptyEnd .fixed else
      match (match M.data.incidence.edgeForm edge with
        | .nonemptyEnd _ => EdgeForm.nonemptyEnd .free
        | form => form) with
      | .nonemptyEnd _ => EdgeForm.nonemptyEnd .free
      | form => form) = M.data.incidence.edgeForm edge
  rw [topRead]
  simp only [Finset.mem_singleton]
  by_cases same : edge = (M.wellFormed.lineEndWellFormed.topEndOf
      (M.section14RootLine root)).val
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

private theorem boundary_free_form {earlier : MoleculeData.Definition320TParameters} {n : ℕ}
    (M : LabeledMolecule) (leading : Section14ActualLeadingRepresentative earlier n M) :
    ((freeMolecule M).section14RootBoundary (free_uniqueRoot M leading.exactT.2.2.2.1)
      (free_connected M leading.exactT.2.2.2.1 (section14_exact_T_connected leading.exactT))
      leading.hasAtom).data.incidence.edgeForm = M.data.incidence.edgeForm :=
  boundary_free_form_core M leading.exactT.2.2.2.1 (section14_exact_T_connected leading.exactT)
    leading.hasAtom leading.fixedRootEnd

private def boundary_free_iso {parameters : Definition57Parameters} {ell : ℕ}
    {earlier : MoleculeData.Definition320TParameters}
    (agreement : Definition57320ExactTParameterAgreement parameters ell earlier) {n : ℕ}
    (M : LabeledMolecule) (leading : Section14ActualLeadingRepresentative earlier n M) :
    LabeledMoleculeIso
      (actualLeadingFullSourceBoundary (freeExactF agreement M leading)
        (free_support agreement M leading) leading.hasAtom) M where
  dataIso :=
    { incidenceIso :=
        { atomEquiv := Equiv.refl _
          edgeEquiv := Equiv.refl _
          portEquiv := Equiv.refl _
          lineEquiv := Equiv.refl _
          linkEquiv := Equiv.refl _
          atomKind_map := fun _ => rfl
          edgeForm_map := fun edge => (congrFun (boundary_free_form M leading) edge).symm
          portEdge_map := fun _ => rfl
          portAtom_map := fun _ => rfl
          portSide_map := fun _ => rfl
          lineOfEdge_map := fun _ => rfl }
      bounds_eq := rfl
      atomLayer_map := fun _ => rfl
      startLayer_map := fun _ => rfl
      finishLayer_map := fun _ => rfl
      linkEnds_map := by intro link; exact Fin.elim0 (Fin.cast leading.exactT.2.2.1 link.val) }
  rootLabel_map := fun _ _ => rfl

private def boundary_iso {parameters : Definition57Parameters} {ell : ℕ}
    {source target : Definition57ExactF parameters ell 1}
    (iso : LabeledMoleculeIso source.1 target.1)
    (sourceSupport : source.1.data.IsFull ∧ source.1.data.incidence.linkCount = 0)
    (targetSupport : target.1.data.IsFull ∧ target.1.data.incidence.linkCount = 0)
    (sourceHasAtom : Nonempty source.1.data.incidence.Atom)
    (targetHasAtom : Nonempty target.1.data.incidence.Atom) :
    LabeledMoleculeIso (actualLeadingFullSourceBoundary source sourceSupport sourceHasAtom)
      (actualLeadingFullSourceBoundary target targetSupport targetHasAtom) :=
  iso.section14RootBoundary sourceSupport.2
    ((actualFNativePaperGeometry parameters ell).rooted source sourceSupport sourceHasAtom).uniqueRoot
    ((actualFNativePaperGeometry parameters ell).rooted target targetSupport targetHasAtom).uniqueRoot
    ((actualFNativePaperGeometry parameters ell).rooted source sourceSupport sourceHasAtom).connected
    ((actualFNativePaperGeometry parameters ell).rooted target targetSupport targetHasAtom).connected
    sourceHasAtom targetHasAtom

private theorem numerical_transport {source target : LabeledMolecule}
    (iso : LabeledMoleculeIso source target)
    (rhoZero : source.data.incidence.recollisionNumber source.wellFormed.bondOrientation Finset.univ = 0)
    {cap n : ℕ} (particleCap : source.data.incidence.lineCount < cap)
    (count : source.data.incidence.atomCount = n) :
    target.data.incidence.recollisionNumber target.wellFormed.bondOrientation Finset.univ = 0 ∧
      target.data.incidence.lineCount < cap ∧ target.data.incidence.atomCount = n := by
  let raw := iso.dataIso.incidenceIso
  have image : raw.atomSetImage Finset.univ = Finset.univ := by
    ext atom
    obtain ⟨old, rfl⟩ := raw.atomEquiv.surjective atom
    simp
  have rho := raw.recollisionNumber_map source.wellFormed.bondOrientation Finset.univ
  rw [image] at rho
  exact ⟨rho.trans rhoZero, by rw [raw.lineCount_eq]; exact particleCap, iso.atomCount_eq.trans count⟩

private theorem sourceSupport {parameters : Definition57Parameters} {ell : ℕ}
    {earlier : MoleculeData.Definition320TParameters} {n : ℕ}
    (cls : actualFullSourceLeadingClass parameters ell earlier n) :
    (Quotient.out cls.val).1.data.IsFull ∧ (Quotient.out cls.val).1.data.incidence.linkCount = 0 :=
  Classical.choose cls.property

private theorem sourceHasAtom {parameters : Definition57Parameters} {ell : ℕ}
    {earlier : MoleculeData.Definition320TParameters} {n : ℕ}
    (cls : actualFullSourceLeadingClass parameters ell earlier n) :
    Nonempty (Quotient.out cls.val).1.data.incidence.Atom :=
  Classical.choose (Classical.choose_spec cls.property)

private theorem sourceLeading {parameters : Definition57Parameters} {ell : ℕ}
    {earlier : MoleculeData.Definition320TParameters} {n : ℕ}
    (cls : actualFullSourceLeadingClass parameters ell earlier n) :
    Section14ActualLeadingRepresentative earlier n
      (actualLeadingFullSourceBoundary (Quotient.out cls.val) (sourceSupport cls) (sourceHasAtom cls)) :=
  Classical.choose_spec (Classical.choose_spec cls.property)

private def forward {parameters : Definition57Parameters} {ell : ℕ}
    {earlier : MoleculeData.Definition320TParameters} {n : ℕ}
    (cls : actualFullSourceLeadingClass parameters ell earlier n) : Section14ActualLeadingClass earlier n :=
  Quotient.mk _ ⟨actualLeadingFullSourceBoundary (Quotient.out cls.val)
    (sourceSupport cls) (sourceHasAtom cls), sourceLeading cls⟩

private theorem class_membership {parameters : Definition57Parameters} {ell : ℕ}
    {earlier : MoleculeData.Definition320TParameters}
    (agreement : Definition57320ExactTParameterAgreement parameters ell earlier) {n : ℕ}
    (M : Definition57ExactF parameters ell 1)
    (supported : M.1.data.IsFull ∧ M.1.data.incidence.linkCount = 0)
    (hasAtom : Nonempty M.1.data.incidence.Atom)
    (rhoZero : M.1.data.incidence.recollisionNumber M.1.wellFormed.bondOrientation Finset.univ = 0)
    (particleCap : M.1.data.incidence.lineCount < earlier.clusterCap)
    (count : M.1.data.incidence.atomCount = n) :
    ∃ (outSupport : (Quotient.out (definition511FClass parameters ell 1 M)).1.data.IsFull ∧
        (Quotient.out (definition511FClass parameters ell 1 M)).1.data.incidence.linkCount = 0)
      (outHasAtom : Nonempty (Quotient.out (definition511FClass parameters ell 1 M)).1.data.incidence.Atom),
      Section14ActualLeadingRepresentative earlier n
        (actualLeadingFullSourceBoundary (Quotient.out (definition511FClass parameters ell 1 M))
          outSupport outHasAtom) := by
  let cls := definition511FClass parameters ell 1 M
  obtain ⟨back⟩ : LabeledMoleculeEquivalent (Quotient.out cls).1 M.1 :=
    @Quotient.exact (Definition57ExactF parameters ell 1)
      (definition57ExactFRepresentativeSetoid parameters ell 1) _ _ (Quotient.out_eq cls)
  let iso := back.symm
  have links : (Quotient.out cls).1.data.incidence.linkCount = M.1.data.incidence.linkCount := by
    simpa only [Identity.card] using (Fintype.card_congr iso.dataIso.incidenceIso.linkEquiv).symm
  have outSupport : (Quotient.out cls).1.data.IsFull ∧ (Quotient.out cls).1.data.incidence.linkCount = 0 :=
    ⟨iso.dataIso.isFull_iff.mpr supported.1, links.trans supported.2⟩
  have outHasAtom : Nonempty (Quotient.out cls).1.data.incidence.Atom :=
    Nonempty.map iso.dataIso.incidenceIso.atomEquiv hasAtom
  have numeric := numerical_transport iso rhoZero particleCap count
  have leading := (actualLeadingFullSourceBoundary_leading_iff (Quotient.out cls) outSupport
    outHasAtom earlier agreement).mpr ⟨numeric.1, numeric.2.1⟩
  refine ⟨outSupport, outHasAtom, ?_⟩
  rw [← numeric.2.2]
  exact leading

private def backwardRepresentative {parameters : Definition57Parameters} {ell : ℕ}
    {earlier : MoleculeData.Definition320TParameters}
    (agreement : Definition57320ExactTParameterAgreement parameters ell earlier) {n : ℕ}
    (M : {M : LabeledMolecule // Section14ActualLeadingRepresentative earlier n M}) :
    actualFullSourceLeadingClass parameters ell earlier n :=
  ⟨definition511FClass parameters ell 1 (freeExactF agreement M.1 M.2),
    class_membership agreement (freeExactF agreement M.1 M.2) (free_support agreement M.1 M.2)
      M.2.hasAtom
      ((free_rho M.1 M.2.exactT.2.2.2.1 (section14_exact_T_connected M.2.exactT)).trans M.2.rhoZero)
      M.2.particleCap M.2.atomCount⟩

private def backward {parameters : Definition57Parameters} {ell : ℕ}
    {earlier : MoleculeData.Definition320TParameters}
    (agreement : Definition57320ExactTParameterAgreement parameters ell earlier) {n : ℕ} :
    Section14ActualLeadingClass earlier n → actualFullSourceLeadingClass parameters ell earlier n :=
  Quotient.lift (backwardRepresentative agreement) (by
    intro first second related
    obtain ⟨iso⟩ := related
    apply Subtype.ext
    exact Quotient.sound ⟨free_iso iso first.2.exactT.2.2.1⟩)

private theorem backward_forward {parameters : Definition57Parameters} {ell : ℕ}
    {earlier : MoleculeData.Definition320TParameters}
    (agreement : Definition57320ExactTParameterAgreement parameters ell earlier) {n : ℕ}
    (cls : actualFullSourceLeadingClass parameters ell earlier n) : backward agreement (forward cls) = cls := by
  apply Subtype.ext
  change definition511FClass parameters ell 1
      (freeExactF agreement (actualLeadingFullSourceBoundary (Quotient.out cls.val)
        (sourceSupport cls) (sourceHasAtom cls)) (sourceLeading cls)) = cls.val
  exact (show definition511FClass parameters ell 1
      (freeExactF agreement (actualLeadingFullSourceBoundary (Quotient.out cls.val)
        (sourceSupport cls) (sourceHasAtom cls)) (sourceLeading cls)) =
        definition511FClass parameters ell 1 (Quotient.out cls.val) from
    Quotient.sound ⟨free_boundary_iso (Quotient.out cls.val) (sourceSupport cls) (sourceHasAtom cls)⟩).trans
      (Quotient.out_eq cls.val)

private theorem forward_backward {parameters : Definition57Parameters} {ell : ℕ}
    {earlier : MoleculeData.Definition320TParameters}
    (agreement : Definition57320ExactTParameterAgreement parameters ell earlier) {n : ℕ}
    (C : Section14ActualLeadingClass earlier n) : forward (backward agreement C) = C := by
  refine Quotient.inductionOn C ?_
  intro original
  let source := backwardRepresentative agreement original
  let M := freeExactF agreement original.1 original.2
  have related : LabeledMoleculeEquivalent (Quotient.out source.val).1 M.1 :=
    @Quotient.exact (Definition57ExactF parameters ell 1)
      (definition57ExactFRepresentativeSetoid parameters ell 1) _ _ (Quotient.out_eq source.val)
  obtain ⟨iso⟩ := related
  exact Quotient.sound ⟨(boundary_iso iso (sourceSupport source) (free_support agreement original.1 original.2)
    (sourceHasAtom source) original.2.hasAtom).trans (boundary_free_iso agreement original.1 original.2)⟩

/-- The original full-source leading subtype and the original fixed-root
leading T classes are genuinely equivalent. The forward representative
is exactly the actual boundary of the source class's original out value. -/
def actualFullSourceLeadingClassEquiv (parameters : Definition57Parameters) (ell : ℕ)
    (earlier : MoleculeData.Definition320TParameters)
    (agreement : Definition57320ExactTParameterAgreement parameters ell earlier) (n : ℕ) :
    actualFullSourceLeadingClass parameters ell earlier n ≃ Section14ActualLeadingClass earlier n where
  toFun := forward
  invFun := backward agreement
  left_inv := backward_forward agreement
  right_inv := forward_backward agreement

end

end Boltzmann.Main.Section14ActualFullSourceLeadingClassEquivalence
