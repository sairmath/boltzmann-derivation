module

public import Boltzmann.Molecule.ActualDeletedFullSelection
public import Boltzmann.Molecule.Definition812GeneralCutOutputFactors
public import Boltzmann.Molecule.Definition814GeneralCutOriginalFactors
public import Boltzmann.Molecule.ComponentRestrictionContactCovariance

/-!
# The actual all-selected free output and the whole original state

The proved original edge decoder, actual atom/port decoders and exact bottom
decoder retain every original coordinate. The state chart's inverse is the
existing whole-cut phase reader followed by the genuine free restriction.
Universal selection has no affected class, so its diagonal condition is
proved internally for every state. Existing serial and component covariance
then give contact equivalence, with arbitrary genuine presentation families.
No link isomorphism, source identity, contact or normalization is assumed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualAllSelectedState

open Classical MeasureTheory Set
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutOutputCarriers MoleculeData.GeneralCutOutputFactors
open RawIncidence.OvSegment.AffectedSegmentPorts RawIncidence.OvSegment.GeneralCutRaw
open RawIncidence.OvSegment.GeneralCutPhaseReader
open RawIncidence.OvSegment.GeneralCutOriginalFactors
open ActualDeletedFullSelection

noncomputable section
attribute [local instance] Classical.propDecidable

private def eraseTrueSubtype {α : Type*} (p : α → Prop) (all : ∀ value, p value) :
    {value : α // p value} ≃ α where
  toFun := Subtype.val
  invFun value := ⟨value, all value⟩
  left_inv _ := rfl
  right_inv _ := rfl

private theorem no_affected_univ {M : RawIncidence} (path : M.LinePathWellFormed)
    (edgeClass : M.MaximalOvSegment) :
    ¬ OriginalClassAffected path Finset.univ edgeClass := by
  rintro ⟨_, atom, _, outside⟩
  exact outside (Finset.mem_univ atom)

/-- Decode the actual all-selected free atom to its literal original atom. -/
def allSelectedFreeAtomEquiv (data : MoleculeData) (wf : data.WellFormed) :
    (generalCutOutputData data wf Finset.univ true).incidence.Atom ≃ data.incidence.Atom :=
  (generalCutOutputAtomEquiv data wf Finset.univ true).trans
    (eraseTrueSubtype _ (fun _ => by simp))

/-- Decode the actual all-selected free port to its literal original port,
not a chosen same-cardinality four-port model. -/
def allSelectedFreePortEquiv (data : MoleculeData) (wf : data.WellFormed) :
    (generalCutOutputData data wf Finset.univ true).incidence.Port ≃ data.incidence.Port :=
  (generalCutOutputPortEquiv data wf Finset.univ true).trans
    (eraseTrueSubtype _ (fun _ => by simp))

/-- Complete phase/time equivalence using the SAME genuine original edge
and atom decoders, including fixed/empty edges and all signed clocks. -/
def allSelectedFreeStateEquiv (data : MoleculeData) (wf : data.WellFormed) (d : ℕ) :
    Definition73AllEdgeRealAssociatedVariables d
        (generalCutOutputData data wf Finset.univ true).incidence ≃ᵐ
      Definition73AllEdgeRealAssociatedVariables d data.incidence :=
  (MeasurableEquiv.piCongrLeft (fun _ => PhasePoint d)
    (allSelectedFreeEdgeEquiv data wf)).prodCongr
      (MeasurableEquiv.piCongrLeft (fun _ => ℝ) (allSelectedFreeAtomEquiv data wf))

/-- Every literal edge coordinate is retained, without a support premise. -/
theorem allSelectedFreeStateEquiv_phase (data : MoleculeData) (wf : data.WellFormed) {d : ℕ}
    (state : Definition73AllEdgeRealAssociatedVariables d
      (generalCutOutputData data wf Finset.univ true).incidence)
    (edge : (generalCutOutputData data wf Finset.univ true).incidence.Edge) :
    (allSelectedFreeStateEquiv data wf d state).1 (allSelectedFreeEdgeEquiv data wf edge) =
      state.1 edge :=
  MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ => PhasePoint d)
    (allSelectedFreeEdgeEquiv data wf) state.1 edge

/-- Every literal original atom clock is retained, not integrated again. -/
theorem allSelectedFreeStateEquiv_time (data : MoleculeData) (wf : data.WellFormed) {d : ℕ}
    (state : Definition73AllEdgeRealAssociatedVariables d
      (generalCutOutputData data wf Finset.univ true).incidence)
    (atom : (generalCutOutputData data wf Finset.univ true).incidence.Atom) :
    (allSelectedFreeStateEquiv data wf d state).2 (allSelectedFreeAtomEquiv data wf atom) =
      state.2 atom :=
  MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ => ℝ)
    (allSelectedFreeAtomEquiv data wf) state.2 atom

private theorem allSelected_phase_reader (data : MoleculeData) (wf : data.WellFormed) {d : ℕ}
    (phases : Definition73AllEdgePhaseConfiguration d data.incidence)
    (edge : (generalCutOutputData data wf Finset.univ true).incidence.Edge) :
    generalCutPhaseReader wf.linePathWellFormed wf.parentAcyclic Finset.univ d phases
        (generalCutOutputEdgeEquiv data wf Finset.univ true edge).val =
      phases (allSelectedFreeEdgeEquiv data wf edge) := by
  obtain ⟨original, rfl⟩ := (allSelectedFreeEdgeEquiv data wf).symm.surjective edge
  rw [Equiv.apply_symm_apply]
  let untouched : UntouchedOriginalEdge wf.linePathWellFormed Finset.univ :=
    ⟨original, fun affected => no_affected_univ wf.linePathWellFormed _ affected.2⟩
  simp only [allSelectedFreeEdgeEquiv, Equiv.symm_trans_apply, Equiv.apply_symm_apply]
  change generalCutPhaseReader wf.linePathWellFormed wf.parentAcyclic Finset.univ d phases
    (generalCutEdgeNaming wf.linePathWellFormed wf.parentAcyclic Finset.univ
      (Sum.inl untouched)) = phases original
  exact generalCutPhaseReader_named_untouched wf.linePathWellFormed wf.parentAcyclic
    Finset.univ d phases untouched

/-- The chart inverse is the existing actual original-to-cut reader and
component restriction, proved on ALL original states and edges. -/
theorem allSelectedFreeStateEquiv_symm (data : MoleculeData) (wf : data.WellFormed) {d : ℕ}
    (state : Definition73AllEdgeRealAssociatedVariables d data.incidence) :
    (allSelectedFreeStateEquiv data wf d).symm state =
      generalCutOutputState data wf Finset.univ true
        (generalCutOriginalState wf.linePathWellFormed wf.parentAcyclic Finset.univ state) := by
  apply (allSelectedFreeStateEquiv data wf d).injective
  rw [MeasurableEquiv.apply_symm_apply]
  symm
  apply Prod.ext
  · funext edge
    obtain ⟨original, rfl⟩ := (allSelectedFreeEdgeEquiv data wf).surjective edge
    rw [allSelectedFreeStateEquiv_phase]
    exact allSelected_phase_reader data wf state.1 original
  · funext atom
    obtain ⟨original, rfl⟩ := (allSelectedFreeAtomEquiv data wf).surjective atom
    rw [allSelectedFreeStateEquiv_time]
    rfl

private theorem contact_symm_iff (data : MoleculeData) (wf : data.WellFormed) {d : ℕ}
    (pA : (generalCutOutputData data wf Finset.univ true).incidence.Definition73AtomBranchPresentationFamily)
    (pM : data.incidence.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (state : Definition73AllEdgeRealAssociatedVariables d data.incidence)
    (atom : (generalCutOutputData data wf Finset.univ true).incidence.Atom) :
    (allSelectedFreeStateEquiv data wf d).symm state ∈
        (pA atom).definition73RegularContactStateSet epsilon ↔
      state ∈ (pM (allSelectedFreeAtomEquiv data wf atom)).definition73RegularContactStateSet epsilon := by
  rw [allSelectedFreeStateEquiv_symm]
  let presentation := generalCutOriginalBranchPresentation wf.linePathWellFormed
    wf.parentAcyclic Finset.univ (pM (allSelectedFreeAtomEquiv data wf atom))
  have restricted := (generalCutOutputRealization data wf Finset.univ true).definition73RegularContactStateSet_pullback_iff
    (pA atom) presentation
    (generalCutOriginalState wf.linePathWellFormed wf.parentAcyclic Finset.univ state) epsilon
  refine restricted.trans ?_
  have diagonal : OriginalAffectedBondDiagonal wf.linePathWellFormed Finset.univ d state.1 := by
    intro edgeClass
    exact False.elim (no_affected_univ wf.linePathWellFormed edgeClass.val edgeClass.property)
  have pairs := generalCutOriginalBranchPresentation_phasePairs wf.linePathWellFormed
    wf.parentAcyclic Finset.univ (pM (allSelectedFreeAtomEquiv data wf atom)) state.1 diagonal
  change generalCutOriginalState wf.linePathWellFormed wf.parentAcyclic Finset.univ state ∈
    (generalCutOriginalBranchPresentation wf.linePathWellFormed wf.parentAcyclic Finset.univ
      (pM (allSelectedFreeAtomEquiv data wf atom))).definition73RegularContactStateSet epsilon ↔ _
  simp only [RawIncidence.Definition73AtomBranchPresentation.definition73RegularContactStateSet,
    mem_ofPred_eq, generalCutOriginalState]
  simp only [pairs.1, pairs.2]
  rfl

/-- Every O/C contact equation is equivalent under the complete actual
all-selected chart, for independent genuine presentations and arbitrary d/ε. -/
theorem all_regularContact_allSelectedFreeState_iff (data : MoleculeData)
    (wf : data.WellFormed) {d : ℕ}
    (pA : (generalCutOutputData data wf Finset.univ true).incidence.Definition73AtomBranchPresentationFamily)
    (pM : data.incidence.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (state : Definition73AllEdgeRealAssociatedVariables d
      (generalCutOutputData data wf Finset.univ true).incidence) :
    (∀ atom, allSelectedFreeStateEquiv data wf d state ∈
      (pM atom).definition73RegularContactStateSet epsilon) ↔
    (∀ atom, state ∈ (pA atom).definition73RegularContactStateSet epsilon) := by
  have same (atom : (generalCutOutputData data wf Finset.univ true).incidence.Atom) :
      state ∈ (pA atom).definition73RegularContactStateSet epsilon ↔
      allSelectedFreeStateEquiv data wf d state ∈
        (pM (allSelectedFreeAtomEquiv data wf atom)).definition73RegularContactStateSet epsilon := by
    simpa only [MeasurableEquiv.symm_apply_apply] using
      contact_symm_iff data wf pA pM epsilon (allSelectedFreeStateEquiv data wf d state) atom
  constructor
  · intro regular atom
    exact (same atom).mpr (regular (allSelectedFreeAtomEquiv data wf atom))
  · intro regular atom
    obtain ⟨original, rfl⟩ := (allSelectedFreeAtomEquiv data wf).surjective atom
    exact (same original).mp (regular original)

/-- The same genuine original bottom decoder as C2176, now on phase tuples. -/
def allSelectedFreeBottomPhaseEquiv (data : MoleculeData) (wf : data.WellFormed) (d : ℕ) :
    Definition73BottomEndPhaseConfiguration d
        (generalCutOutputData data wf Finset.univ true).incidence ≃ᵐ
      Definition73BottomEndPhaseConfiguration d data.incidence :=
  MeasurableEquiv.piCongrLeft (fun _ => PhasePoint d) (allSelectedFreeBottomEquiv data wf)

/-- Bottom restriction commutes with the complete state chart, preserving
every fixed/empty bottom independently of any contact equations. -/
theorem allSelectedFreeStateEquiv_bottom (data : MoleculeData) (wf : data.WellFormed) {d : ℕ}
    (state : Definition73AllEdgeRealAssociatedVariables d
      (generalCutOutputData data wf Finset.univ true).incidence) :
    definition73BottomEndPhaseRestriction (allSelectedFreeStateEquiv data wf d state).1 =
      allSelectedFreeBottomPhaseEquiv data wf d (definition73BottomEndPhaseRestriction state.1) := by
  funext edge
  obtain ⟨original, rfl⟩ := (allSelectedFreeBottomEquiv data wf).surjective edge
  change (allSelectedFreeStateEquiv data wf d state).1 (allSelectedFreeEdgeEquiv data wf original.val) = _
  rw [allSelectedFreeStateEquiv_phase]
  exact (MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ => PhasePoint d)
    (allSelectedFreeBottomEquiv data wf) (definition73BottomEndPhaseRestriction state.1) original).symm

end

end Boltzmann.Molecule.ActualAllSelectedState
