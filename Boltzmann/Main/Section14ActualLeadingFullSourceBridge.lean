module

public import Boltzmann.Estimates.Section14ActualFNativePaperStep
public import Boltzmann.HardSphere.ExactDefinition57Definition320Bridge
public import Boltzmann.Molecule.Section14ActualLeadingFamily
public import Boltzmann.Molecule.Section14RegularizedPairCount
public import Boltzmann.Molecule.Section14RootBoundaryBackward
public import Boltzmann.Molecule.Section14RootBoundaryInput
public import Boltzmann.Molecule.Section14PhysicalPrefactor

/-!
# The numerical leading branch of the original full F source

The original full source keeps all its free ends. The paper's root-boundary
construction fixes its original root top. The original zero-rho and strict
particle cutoff produce the genuine fixed-root leading qualification of
that constructed boundary, rather than a fixed-root qualification of the
full source itself.

Freeing the boundary restores the original complete data on the no-link
locus. Its complete regular joint measure, whole input, original physical
root reader, overlap sign and epsilon factor retain the original source.
No equality of the native mask with the regular kernel is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Main.Section14ActualLeadingFullSourceBridge

open Classical MeasureTheory ProbabilityTheory Boltzmann.Molecule Boltzmann.HardSphere
open Boltzmann.Estimates.Section14ActualFNativePaperStep RegularJointBackwardAssembly
open scoped ProbabilityTheory

noncomputable section

private abbrev sourceRoot {parameters : Definition57Parameters} {ell : ℕ}
    (M : Definition57ExactF parameters ell 1)
    (supported : M.1.data.IsFull ∧ M.1.data.incidence.linkCount = 0)
    (hasAtom : Nonempty M.1.data.incidence.Atom) : NativePaperRootData M.1 :=
  (actualFNativePaperGeometry parameters ell).rooted M supported hasAtom

/-- The exact boundary used by the actual full-F paper row. The original
finite carriers, labels and root line are retained. -/
def actualLeadingFullSourceBoundary {parameters : Definition57Parameters} {ell : ℕ}
    (M : Definition57ExactF parameters ell 1)
    (supported : M.1.data.IsFull ∧ M.1.data.incidence.linkCount = 0)
    (hasAtom : Nonempty M.1.data.incidence.Atom) : LabeledMolecule :=
  M.1.section14RootBoundary (sourceRoot M supported hasAtom).uniqueRoot
    (sourceRoot M supported hasAtom).connected hasAtom

private theorem boundary_rho (M : LabeledMolecule)
    (uniqueRoot : MoleculeData.HasUniqueRootLabeledOne M)
    (connected : ∀ line : M.data.incidence.Line,
      definition57ExactComponentOfLine M (M.section14RootLine uniqueRoot) =
        definition57ExactComponentOfLine M line)
    (hasAtom : Nonempty M.data.incidence.Atom) :
    (M.section14RootBoundary uniqueRoot connected hasAtom).data.incidence.recollisionNumber
        (M.section14RootBoundary uniqueRoot connected hasAtom).wellFormed.bondOrientation
        Finset.univ =
      M.data.incidence.recollisionNumber M.wellFormed.bondOrientation Finset.univ := by
  rw [LabeledMolecule.section14_connected_rho_card
      (M.section14RootBoundary uniqueRoot connected hasAtom)
      (M.section14RootLine uniqueRoot)
      (M.section14RootBoundary_connected uniqueRoot connected hasAtom),
    LabeledMolecule.section14_connected_rho_card M (M.section14RootLine uniqueRoot) connected]
  rfl

/-- The original numerical leading branch is exactly the frozen leading
qualification of its genuine fixed-root paper boundary. No descendant
condition or target leading qualification is supplied. -/
theorem actualLeadingFullSourceBoundary_leading_iff
    {parameters : Definition57Parameters} {ell : ℕ}
    (M : Definition57ExactF parameters ell 1)
    (supported : M.1.data.IsFull ∧ M.1.data.incidence.linkCount = 0)
    (hasAtom : Nonempty M.1.data.incidence.Atom)
    (earlier : MoleculeData.Definition320TParameters)
    (agreement : Definition57320ExactTParameterAgreement parameters ell earlier) :
    Section14ActualLeadingRepresentative earlier M.1.data.incidence.atomCount
        (actualLeadingFullSourceBoundary M supported hasAtom) ↔
      M.1.data.incidence.recollisionNumber M.1.wellFormed.bondOrientation Finset.univ = 0 ∧
        M.1.data.incidence.lineCount < earlier.clusterCap := by
  let r := sourceRoot M supported hasAtom
  let B := actualLeadingFullSourceBoundary M supported hasAtom
  have rho : B.data.incidence.recollisionNumber B.wellFormed.bondOrientation Finset.univ =
      M.1.data.incidence.recollisionNumber M.1.wellFormed.bondOrientation Finset.univ :=
    boundary_rho M.1 r.uniqueRoot r.connected hasAtom
  constructor
  · intro leading
    exact ⟨rho.symm.trans leading.rhoZero, leading.particleCap⟩
  · rintro ⟨rhoZero, particleCap⟩
    have sourceExactT : MoleculeData.ExactIsTRepresentative earlier M.1 :=
      (definition57ExactIsFRepresentative_one_and_noInitialLinks_iff_exactIsTRepresentative
        parameters ell earlier agreement M.1).mp ⟨M.2, supported.2⟩
    have boundaryRoot : MoleculeData.HasUniqueRootLabeledOne B :=
      M.1.section14RootBoundary_uniqueRoot r.uniqueRoot r.connected hasAtom
    have boundaryConnected : ∀ line : B.data.incidence.Line,
        definition57ExactComponentOfLine B (B.section14RootLine boundaryRoot) =
          definition57ExactComponentOfLine B line :=
      M.1.section14RootBoundary_connected r.uniqueRoot r.connected hasAtom
    have boundaryRho : B.data.incidence.recollisionNumber B.wellFormed.bondOrientation
        Finset.univ = 0 := rho.trans rhoZero
    have exactT : MoleculeData.ExactIsTRepresentative earlier B :=
      section14_tree_is_exact_T earlier B sourceExactT.1 sourceExactT.2.1
        sourceExactT.2.2.1 boundaryRoot boundaryConnected boundaryRho particleCap
    refine ⟨exactT, boundaryRho, particleCap, rfl, hasAtom, ?_⟩
    intro edge
    have rootTop : (B.wellFormed.lineEndWellFormed.topEndOf
        (B.section14RootLine exactT.2.2.2.1)).val =
        (M.1.wellFormed.lineEndWellFormed.topEndOf (M.1.section14RootLine r.uniqueRoot)).val :=
      M.1.section14RootBoundary_root_top r.uniqueRoot r.connected hasAtom
    exact (M.1.section14RootBoundary_fixed_iff r.uniqueRoot r.connected hasAtom edge).trans
      (congrArg (fun top => edge = top) rootTop.symm).to_iff

private theorem initialLinkData_eq_of_no_links (raw : RawIncidence)
    (noLinks : raw.linkCount = 0) (first second : InitialLinkData raw) : first = second := by
  cases first with
  | mk firstEnds =>
    cases second with
    | mk secondEnds =>
      apply congrArg InitialLinkData.mk
      funext link
      exact Fin.elim0 (Fin.cast noLinks link.val)

private def noLinkDataWithForm (data : MoleculeData)
    (noLinks : data.incidence.linkCount = 0)
    (form : data.incidence.Edge → EdgeForm) : MoleculeData where
  incidence := { data.incidence with edgeForm := form }
  layers :=
    { bounds := data.layers.bounds
      atomLayer := data.layers.atomLayer
      startLayer := data.layers.startLayer
      finishLayer := data.layers.finishLayer }
  links := { linkEnds := fun link => Fin.elim0 (Fin.cast noLinks link.val) }

private theorem noLinkDataWithForm_original (data : MoleculeData)
    (noLinks : data.incidence.linkCount = 0) :
    noLinkDataWithForm data noLinks data.incidence.edgeForm = data := by
  change MoleculeData.mk data.incidence data.layers _ =
    MoleculeData.mk data.incidence data.layers data.links
  exact congrArg (MoleculeData.mk data.incidence data.layers)
    (initialLinkData_eq_of_no_links data.incidence noLinks _ _)

private theorem boundary_free_form (M : LabeledMolecule)
    (uniqueRoot : MoleculeData.HasUniqueRootLabeledOne M)
    (connected : ∀ line : M.data.incidence.Line,
      definition57ExactComponentOfLine M (M.section14RootLine uniqueRoot) =
        definition57ExactComponentOfLine M line)
    (hasAtom : Nonempty M.data.incidence.Atom) (full : M.data.IsFull) :
    (M.section14RootBoundary uniqueRoot connected hasAtom).data.incidence.definition73FreeEndRetag.edgeForm =
      M.data.incidence.edgeForm := by
  have noFixed := (M.data.incidence.isFull_iff_no_fixedEnd).mp full
  let rootTop := (M.wellFormed.lineEndWellFormed.topEndOf (M.section14RootLine uniqueRoot)).val
  have rootFree : M.data.incidence.edgeForm rootTop = .nonemptyEnd .free := by
    have isEnd := ((M.data.incidence.isTopEnd_iff _).mp
      (M.wellFormed.lineEndWellFormed.topEndOf (M.section14RootLine uniqueRoot)).2).1
    obtain ⟨port, _, attached⟩ := (M.section14RootAtom_spec uniqueRoot connected hasAtom).1
    have notEmpty : M.data.incidence.edgeForm rootTop ≠ .emptyEnd := by
      change M.data.incidence.edgeForm
        (M.wellFormed.lineEndWellFormed.topEndOf (M.section14RootLine uniqueRoot)).val ≠ .emptyEnd
      rw [← attached]
      exact M.data.incidence.portEdge_ne_emptyEnd M.wellFormed.linePathWellFormed port
    rcases (M.data.incidence.mem_endEdges rootTop).mp isEnd with form | form | form
    · exact form
    · exact False.elim (noFixed rootTop form)
    · exact False.elim (notEmpty form)
  refine funext (fun edge : M.data.incidence.Edge => ?_)
  change (match (if edge ∈ ({rootTop} : Finset M.data.incidence.Edge)
      then EdgeForm.nonemptyEnd .fixed else
        match M.data.incidence.edgeForm edge with
        | .nonemptyEnd _ => .nonemptyEnd .free
        | other => other) with
      | .nonemptyEnd _ => .nonemptyEnd .free
      | other => other) = M.data.incidence.edgeForm edge
  simp only [Finset.mem_singleton]
  by_cases same : edge = rootTop
  · rw [ite_eq_left same, same, rootFree]
  · rw [ite_eq_right same]
    cases form : M.data.incidence.edgeForm edge with
    | bond => rfl
    | emptyEnd => rfl
    | nonemptyEnd status =>
      cases status with
      | free => rfl
      | fixed => exact False.elim (noFixed edge form)

private theorem boundary_free_data (M : LabeledMolecule)
    (uniqueRoot : MoleculeData.HasUniqueRootLabeledOne M)
    (connected : ∀ line : M.data.incidence.Line,
      definition57ExactComponentOfLine M (M.section14RootLine uniqueRoot) =
        definition57ExactComponentOfLine M line)
    (hasAtom : Nonempty M.data.incidence.Atom)
    (supported : M.data.IsFull ∧ M.data.incidence.linkCount = 0) :
    (M.section14RootBoundary uniqueRoot connected hasAtom).data.definition73FreeEndRetag = M.data := by
  let B := M.section14RootBoundary uniqueRoot connected hasAtom
  let raw : RawIncidence := { M.data.incidence with edgeForm := B.data.incidence.definition73FreeEndRetag.edgeForm }
  let layers : LayerData raw :=
    { bounds := M.data.layers.bounds
      atomLayer := M.data.layers.atomLayer
      startLayer := M.data.layers.startLayer
      finishLayer := M.data.layers.finishLayer }
  have asForm : B.data.definition73FreeEndRetag =
      noLinkDataWithForm M.data supported.2 B.data.incidence.definition73FreeEndRetag.edgeForm := by
    change MoleculeData.mk raw layers _ = MoleculeData.mk raw layers _
    exact congrArg (MoleculeData.mk raw layers)
      (initialLinkData_eq_of_no_links raw supported.2 _ _)
  exact asForm.trans ((congrArg (noLinkDataWithForm M.data supported.2)
    (boundary_free_form M uniqueRoot connected hasAtom supported.1)).trans
      (noLinkDataWithForm_original M.data supported.2))

/-- Freeing the genuine paper boundary restores the complete original
full source, including its original layers and all empty link data. -/
theorem actualLeadingFullSourceBoundary_freeEndRetag
    {parameters : Definition57Parameters} {ell : ℕ}
    (M : Definition57ExactF parameters ell 1)
    (supported : M.1.data.IsFull ∧ M.1.data.incidence.linkCount = 0)
    (hasAtom : Nonempty M.1.data.incidence.Atom) :
    (actualLeadingFullSourceBoundary M supported hasAtom).data.definition73FreeEndRetag = M.1.data :=
  boundary_free_data M.1 (sourceRoot M supported hasAtom).uniqueRoot
    (sourceRoot M supported hasAtom).connected hasAtom supported

private theorem boundary_jointMeasure (M : LabeledMolecule)
    (uniqueRoot : MoleculeData.HasUniqueRootLabeledOne M)
    (connected : ∀ line : M.data.incidence.Line,
      definition57ExactComponentOfLine M (M.section14RootLine uniqueRoot) =
        definition57ExactComponentOfLine M line)
    (hasAtom : Nonempty M.data.incidence.Atom) {d : ℕ}
    (originalSchedule : M.data.incidence.Definition73AtomLinearization)
    (boundarySchedule : (M.section14RootBoundary uniqueRoot connected hasAtom).data.incidence.Definition73AtomLinearization)
    (presentations : M.data.incidence.Definition73AtomBranchPresentationFamily)
    (hd : 0 < d) {epsilon : ℝ} (positive : 0 < epsilon) :
    boundarySchedule.definition73ScheduledRegularJointMeasure (d := d)
        (fun atom => M.section14RootBoundaryPresentationEquiv uniqueRoot connected hasAtom atom
          (presentations atom)) epsilon =
      originalSchedule.definition73ScheduledRegularJointMeasure presentations epsilon := by
  let B := M.section14RootBoundary uniqueRoot connected hasAtom
  let family : B.data.incidence.Definition73AtomBranchPresentationFamily :=
    fun atom => M.section14RootBoundaryPresentationEquiv uniqueRoot connected hasAtom atom
      (presentations atom)
  change boundarySchedule.definition73ScheduledRegularJointMeasure family epsilon =
    originalSchedule.definition73ScheduledRegularJointMeasure presentations epsilon
  have kernels : backwardRegularStateKernel (d := d) boundarySchedule B.wellFormed.linePathWellFormed family epsilon =
      backwardRegularStateKernel (d := d) originalSchedule M.wellFormed.linePathWellFormed presentations epsilon := by
    apply Kernel.ext
    intro top
    exact M.section14RootBoundary_backward_eq uniqueRoot connected hasAtom
      originalSchedule boundarySchedule presentations positive top
  rw [regularJointMeasure_eq_backwardRegularStateKernel_comp
      boundarySchedule B.wellFormed.linePathWellFormed family hd positive,
    regularJointMeasure_eq_backwardRegularStateKernel_comp
      originalSchedule M.wellFormed.linePathWellFormed presentations hd positive, kernels]
  rfl

/-- Every original schedule and genuine branch family have exactly the
same complete raw regular joint measure after the root decoration. This
retains all bottom phases, all edge phases and all real atom times. -/
theorem actualLeadingFullSourceBoundary_jointMeasure
    {parameters : Definition57Parameters} {ell d : ℕ}
    (M : Definition57ExactF parameters ell 1)
    (supported : M.1.data.IsFull ∧ M.1.data.incidence.linkCount = 0)
    (hasAtom : Nonempty M.1.data.incidence.Atom)
    (originalSchedule : M.1.data.incidence.Definition73AtomLinearization)
    (boundarySchedule : (actualLeadingFullSourceBoundary M supported hasAtom).data.incidence.Definition73AtomLinearization)
    (presentations : M.1.data.incidence.Definition73AtomBranchPresentationFamily)
    (hd : 0 < d) {epsilon : ℝ} (positive : 0 < epsilon) :
    boundarySchedule.definition73ScheduledRegularJointMeasure (d := d)
        (fun atom => M.1.section14RootBoundaryPresentationEquiv
          (sourceRoot M supported hasAtom).uniqueRoot (sourceRoot M supported hasAtom).connected hasAtom atom
          (presentations atom)) epsilon =
      originalSchedule.definition73ScheduledRegularJointMeasure presentations epsilon :=
  boundary_jointMeasure M.1 (sourceRoot M supported hasAtom).uniqueRoot
    (sourceRoot M supported hasAtom).connected hasAtom originalSchedule boundarySchedule presentations hd positive

/-- The whole strict-domain input, original physical root at ell*tau,
overlap sign and single outside epsilon factor retain their literal
original values. No state or density factor is discarded. -/
theorem actualLeadingFullSourceBoundary_readers
    {parameters : Definition57Parameters} {ell d : ℕ}
    (M : Definition57ExactF parameters ell 1)
    (supported : M.1.data.IsFull ∧ M.1.data.incidence.linkCount = 0)
    (hasAtom : Nonempty M.1.data.incidence.Atom)
    (tau : PositiveLayerWidth) (g : PhasePoint d → ℝ) (epsilon : ℝ)
    (state : Definition73AllEdgeRealAssociatedVariables d M.1.data.incidence) :
    let r := sourceRoot M supported hasAtom
    let B := actualLeadingFullSourceBoundary M supported hasAtom
    B.data.section14InputQ tau g state = M.1.data.section14InputQ tau g state ∧
      Kinetic.freeTransport ((ell : ℝ) * (tau.val : ℝ))
          (state.1 (B.wellFormed.lineEndWellFormed.topEndOf (B.section14RootLine r.uniqueRoot)).val) =
        Kinetic.freeTransport ((ell : ℝ) * (tau.val : ℝ))
          (state.1 (M.1.wellFormed.lineEndWellFormed.topEndOf (M.1.section14RootLine r.uniqueRoot)).val) ∧
      overlapAtomSign B.data = overlapAtomSign M.1.data ∧
      definition73AssociatedEpsilonFactor d B.data.incidence epsilon =
        associatedIntegralEpsilonFactor d M.1.data epsilon := by
  dsimp only
  let r := sourceRoot M supported hasAtom
  refine ⟨M.1.section14RootBoundary_inputQ r.uniqueRoot r.connected hasAtom tau g state, ?_, rfl,
    M.1.section14RootBoundary_epsilonFactor r.uniqueRoot r.connected hasAtom d epsilon⟩
  exact congrArg (fun edge => Kinetic.freeTransport ((ell : ℝ) * (tau.val : ℝ)) (state.1 edge))
    (M.1.section14RootBoundary_root_top r.uniqueRoot r.connected hasAtom)

end

end Boltzmann.Main.Section14ActualLeadingFullSourceBridge
