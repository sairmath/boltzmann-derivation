module

public import Boltzmann.Estimates.Prop97QualifiedInterface
public import Boltzmann.Estimates.Prop1217ActualOutputStateMeasurability
public import Boltzmann.Molecule.ActualPartialDeletionJointDomination
public import Boltzmann.Molecule.ActualOffLayerAuxiliary
public import Boltzmann.Molecule.ActualCutClassReflection
public import Boltzmann.Molecule.ComponentRestrictionTimeDomain
public import Boltzmann.Molecule.Definition73RegularOvSegmentPhases
public import Boltzmann.Molecule.Definition73ODeletionRetainedRegularity
public import Boltzmann.Molecule.Definition83GeneralCutParent
public import Boltzmann.Molecule.Cutting.Prop122Four
public import Boltzmann.Molecule.Cutting.Lemma126

/-!
# Refinement inputs on the actual original-leaf free image

Read the original two-family forest fields and preserve them through the
actual partial O-deletion prefix. Original nonzero PLUS support supplies
its whole strict clock domain and genuine regular-contact states. The
published actual state maps preserve the retained clocks and edge phases.

The forest conclusion concerns the parent N before the free cut. The
free target F has segment-constant phases and monotone times on precisely
the image of the original full-chart leaf support, with no supplied source
law, phase equality, target forest or time-order premise.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Proposition97Qualified

open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open RawIncidence.OvSegment.GeneralCutParent
open RawIncidence.Definition73AtomBranchPresentation

noncomputable section
attribute [local instance] Classical.propDecidable Classical.decEq

private theorem qualified_source_forests
    {source : InitialGainMolecule} {family : Family}
    (parameters : MoleculeData.Definition320Parameters)
    (member : QualifiedMember parameters family source) :
    ∀ layer, source.molecule.data.ExactLayerClusterGraphIsForest
      source.molecule.wellFormed layer := by
  cases family with
  | regular => exact member.1.2.2.2.2.2.1.1
  | error => exact member.1.1.2.2.2.2.2.2.1.1

private theorem prefix_forests {source target : MoleculeData}
    (trace : ODeletionPrefix source target)
    (forest : ∀ layer, source.ExactLayerClusterGraphIsForest trace.source_wellFormed layer) :
    ∀ layer, target.ExactLayerClusterGraphIsForest trace.target_wellFormed layer := by
  revert forest
  induction trace with
  | done data wf => intro forest; exact forest
  | @step source middle target first rest ih =>
    intro forest
    apply ih
    intro layer
    let original := AtomLayer.cast first.bounds_eq.symm layer
    have castBack : AtomLayer.cast first.bounds_eq original = layer := by
      apply Subtype.ext
      simp only [original, AtomLayer.val_cast]
    by_cases same : source.layers.atomLayer first.site.atom = original
    · simpa only [castBack] using
        first.exactLayerClusterGraphIsForest_target original same (forest original)
    · simpa only [castBack] using
        (first.exactLayerClusterGraphIsForest_iff_of_site_ne original same).mp (forest original)

private theorem prefix_regular_contact {d : ℕ} :
    ∀ {source target : MoleculeData} (trace : ODeletionPrefix source target)
      (sourcePresentations : source.incidence.Definition73AtomBranchPresentationFamily)
      (targetPresentations : target.incidence.Definition73AtomBranchPresentationFamily)
      (epsilon : ℝ) (state : Definition73AllEdgeRealAssociatedVariables d source.incidence),
      (∀ atom, state ∈
        (sourcePresentations atom).definition73RegularContactStateSet epsilon) →
      ∀ atom, trace.stateTransport state ∈
        (targetPresentations atom).definition73RegularContactStateSet epsilon
  | _, _, .done data pathWf, sourcePresentations, targetPresentations, epsilon, state, contact => by
      intro atom
      rw [← definition73RegularContactStateSet_eq_of_presentation pathWf.linePathWellFormed
        (sourcePresentations atom) (targetPresentations atom) epsilon]
      exact contact atom
  | _, _, .step first rest, sourcePresentations, targetPresentations, epsilon, state, contact => by
      let middlePresentations := first.targetWellFormed.definition73AtomBranchPresentationFamily
      have next := first.all_mem_regularContactStateSet_upperRepresentativePhaseTransport
        sourcePresentations middlePresentations epsilon state contact
      exact prefix_regular_contact rest middlePresentations targetPresentations epsilon
        (first.definition73RealAssociatedStateTransport state) next

private theorem free_image_segment_constant
    (data : MoleculeData) (wf : data.WellFormed) (A : Finset data.incidence.Atom)
    {d : ℕ} (support : Set (Definition94Variables d data.incidence))
    (constant : data.incidence.SegmentConstant support) :
    let F := generalCutOutputData data wf A true
    F.incidence.SegmentConstant ((q1217ActualOutputState data wf A true d) '' support) := by
  intro F state member first second same
  obtain ⟨original, originalMember, rfl⟩ := member
  let realization := generalCutOutputRealization data wf A true
  have phase (edge : F.incidence.Edge) :
      (q1217ActualOutputState data wf A true d original).1 edge =
        original.1 (ActualCutClassReflection.originalEdge wf.linePathWellFormed
          wf.parentAcyclic A (realization.edgeEquiv.symm edge).val) :=
    ActualCutClassReflection.phaseReader_eq_original wf.linePathWellFormed
      wf.parentAcyclic A (realization.edgeEquiv.symm edge).val d original.1
  have originalSame := ActualCutClassReflection.originalEdge_sameClass
    wf.linePathWellFormed wf.parentAcyclic A
      (realization.sameMaximalOvSegment_reflect same)
  exact (phase first).trans
    ((constant original originalMember _ _ originalSame).trans (phase second).symm)

private theorem actual_free_output_time_domain
    (data : MoleculeData) (wf : data.WellFormed) (A : Finset data.incidence.Atom)
    {d : ℕ} (tau : PositiveLayerWidth)
    (state : Definition73AllEdgeRealAssociatedVariables d data.incidence)
    (domain : state.2 ∈ definition73RealAssociatedTimeDomain data.layers tau) :
    (q1217ActualOutputState data wf A true d state).2 ∈
      definition73RealAssociatedTimeDomain (generalCutOutputData data wf A true).layers tau := by
  have whole : state.2 ∈ definition73RealAssociatedTimeDomain (generalCutData data wf A).layers tau := by
    refine ⟨domain.1, ?_⟩
    intro parent child relation
    have chain := generalCutRaw_parent_original_transGen wf.linePathWellFormed wf.parentAcyclic
      A parent child relation
    clear relation
    induction chain with
    | single step => exact domain.2 _ _ step
    | tail _ step ih => exact (domain.2 _ _ step).trans ih
  exact (generalCutOutputRealization data wf A true).pullbackRealAtomTimes_mem_realAssociatedTimeDomain
    tau state.2 whole

/-- The actual leaf free-image has all physical refinement inputs. The
parent forests come from the original qualified member; phase and time
conditions are produced on the SAME full-chart original support image. -/
theorem actual_leaf_free_refinement_inputs
    {source : InitialGainMolecule} {family : Family} {d : ℕ} {epsilon : ℝ}
    (parameters : MoleculeData.Definition320Parameters)
    (member : QualifiedMember parameters family source)
    (input : QualifiedSourceInput source family d epsilon)
    (word : Word source d) (leaf : Leaf word)
    (A : Finset (word.target leaf.1).incidence.Atom) :
    let N := word.target leaf.1
    let wf := (word.trace leaf.1).target_wellFormed
    let F := generalCutOutputData N wf A true
    let originalBase := definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv
      input.full '' (input.support ∩ originalCell input word leaf)
    let R : Set (Definition94Variables d F.incidence) :=
      (q1217ActualOutputState N wf A true d ∘ (word.trace leaf.1).stateTransport) '' originalBase
    N.IsFull ∧ N.incidence.IsRegular ∧
      (∀ layer, N.ExactLayerClusterGraphIsForest wf layer) ∧
      F.incidence.SegmentConstant R ∧ F.incidence.TimeMonotone R := by
  intro N wf F originalBase R
  let trace := word.trace leaf.1
  have full : N.IsFull := trace.target_isFull input.full
  have forests : ∀ layer, N.ExactLayerClusterGraphIsForest wf layer :=
    prefix_forests trace (qualified_source_forests parameters member)
  let presentations := wf.definition73AtomBranchPresentationFamily
  let parentImage := trace.stateTransport '' originalBase
  have constant : N.incidence.SegmentConstant parentImage := by
    intro state inImage first second same
    obtain ⟨original, inBase, rfl⟩ := inImage
    obtain ⟨originalState, ⟨inSupport, _inLeaf⟩, rfl⟩ := inBase
    have contact := prefix_regular_contact trace input.presentations presentations epsilon
      (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv input.full originalState)
      inSupport.2
    exact wf.linePathWellFormed.definition73EdgePhase_eq_of_regular_sameMaximalOvSegment
      presentations epsilon _ contact same
  have freeConstant := free_image_segment_constant N wf A parentImage constant
  refine ⟨full, N.incidence.isRegular_of_isFull full, forests, ?_, ?_⟩
  · intro state inR first second same
    obtain ⟨original, inBase, rfl⟩ := inR
    exact freeConstant _ ⟨trace.stateTransport original, ⟨original, inBase, rfl⟩, rfl⟩
      first second same
  · intro state inR parent child related
    obtain ⟨original, inBase, rfl⟩ := inR
    obtain ⟨originalState, ⟨inSupport, _inLeaf⟩, rfl⟩ := inBase
    have originalDomain : originalState.2 ∈
        definition73RealAssociatedTimeDomain source.molecule.data.layers input.tau := by
      by_contra outside
      have zero : input.originalPlusQ originalState = 0 := by
        simp only [QualifiedSourceInput.originalPlusQ, ite_eq_right outside, mul_zero]
      exact inSupport.1 zero
    have domain := trace.stateTransport_mem_realTimeDomain input.tau
      (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv input.full originalState)
      originalDomain
    have freeDomain := actual_free_output_time_domain N wf A input.tau
      (trace.stateTransport
        (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv input.full originalState)) domain
    exact (freeDomain.2 parent child related).le

end
end Boltzmann.HardSphere.Proposition97Qualified
