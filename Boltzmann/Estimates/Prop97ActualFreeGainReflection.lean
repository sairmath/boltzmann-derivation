module

public import Boltzmann.Estimates.Prop1217ActualInitialGainTransport
public import Boltzmann.Estimates.Prop97QualifiedInterface
public import Boltzmann.Molecule.Cutting.Prop1218StageFourSecondFreePorts
public import Boltzmann.Molecule.Cutting.Prop1218ActualFreeOutputDeletion

/-!
# Original gain witnesses on the actual free output

Decode the actual inherited bottom identity and its unique original port.
The selected marks on the free output are exactly the original marks at
its decoded atoms. Cut-created ends receive no mark, and original EMPTY
marks retain the published free-side convention. The gain factor remains
the existing exact free/fixed partition, with no second payment.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents GeneralCutOutputRegular
open OvSegment.GeneralCutInheritedEnds

noncomputable section
attribute [local instance] Classical.propDecidable Classical.decEq

private theorem actual_free_port_edge_read
    (data : MoleculeData) (wf : data.WellFormed) (A : Finset data.incidence.Atom)
    (p : (generalCutOutputData data wf A true).incidence.Port) :
    ((generalCutOutputRealization data wf A true).edgeEquiv.symm
      ((generalCutOutputData data wf A true).incidence.portEdge p)).val =
        (generalCutData data wf A).incidence.portEdge
          (generalCutOutputPortEquiv data wf A true p).val := by
  let r := generalCutOutputRealization data wf A true
  have mapped := congrArg (fun edge => (r.edgeEquiv.symm edge).val)
    (r.portEdge_map (r.portEquiv.symm p))
  calc
    _ = (r.portEquiv.symm p).edge.val := by
      simpa only [Equiv.apply_symm_apply, Equiv.symm_apply_apply] using mapped
    _ = _ := rfl

private theorem actual_free_bottom_edge_read
    (data : MoleculeData) (wf : data.WellFormed) (A : Finset data.incidence.Atom)
    (ending : (generalCutOutputData data wf A true).incidence.BottomEnd) :
    ((generalCutOutputRealization data wf A true).edgeEquiv.symm ending.val).val =
      ((generalCutOutputRealization data wf A true).bottomEndEquiv.symm ending).val.val := by
  let r := generalCutOutputRealization data wf A true
  have mapped := congrArg (fun edge => (r.edgeEquiv.symm edge).val)
    (r.bottomEndEquiv_edge (r.bottomEndEquiv.symm ending))
  simpa only [Equiv.apply_symm_apply, Equiv.symm_apply_apply] using mapped

/-- A marked free-output atom set reads exactly the SAME original paying
identities at its literal atom image. This uses actual bottom and port
decoders and requires no geometry or goodness conclusion as input. -/
theorem q97_actual_free_output_hasGainAt_iff
    (data : MoleculeData) (wf : data.WellFormed) (A : Finset data.incidence.Atom)
    (gain : InitialGainSet data) :
    let F := generalCutOutputData data wf A true
    let atoms := generalCutOutputAtomEquiv data wf A true
    let decode := fun a : F.incidence.Atom => (atoms a).val
    ∀ B : Finset F.incidence.Atom,
      InitialGainGoodness.HasGainAt (q1217ActualOutputGain data wf A gain true) B ↔
        InitialGainGoodness.HasGainAt gain (B.image decode) := by
  intro F atoms decode B
  let r := generalCutOutputRealization data wf A true
  let ports := generalCutOutputPortEquiv data wf A true
  let embed := generalCutBottomEndEmbedding wf.linePathWellFormed wf.parentAcyclic A
  obtain ⟨_kinds, owners, _forms, _sides, _serial⟩ :=
    p1218_actual_output_literal_decoders data wf A true
  change ∀ p : F.incidence.Port,
    data.incidence.portAtom (ports p).val = decode (F.incidence.portAtom p) at owners
  constructor
  · rintro ⟨ending, marked, p, incident, atAtoms⟩
    have retained := (q1217_actual_output_gain_mem data wf A gain true ending).mp marked
    change (r.bottomEndEquiv.symm ending).val ∈ gain.ends.map embed at retained
    obtain ⟨original, originalMarked, originalRead⟩ := Finset.mem_map.mp retained
    have rawIncident : (generalCutData data wf A).incidence.portEdge (ports p).val =
        (embed original).val := by
      calc
        (generalCutData data wf A).incidence.portEdge (ports p).val =
            (r.edgeEquiv.symm (F.incidence.portEdge p)).val :=
          (actual_free_port_edge_read data wf A p).symm
        _ = (r.edgeEquiv.symm ending.val).val := congrArg (fun edge => (r.edgeEquiv.symm edge).val) incident
        _ = (r.bottomEndEquiv.symm ending).val.val := actual_free_bottom_edge_read data wf A ending
        _ = (embed original).val := congrArg Subtype.val originalRead.symm
    have originalIncident : data.incidence.portEdge (ports p).val = original.val :=
      (generalCutRetainedEnd_portEdge_iff wf.linePathWellFormed wf.parentAcyclic A
        ⟨original.val, ((data.incidence.isBottomEnd_iff original.val).mp original.property).1⟩
        (ports p).val).mp rawIncident
    refine ⟨original, originalMarked, (ports p).val, originalIncident, ?_⟩
    rw [owners p]
    exact Finset.mem_image_of_mem decode atAtoms
  · rintro ⟨original, originalMarked, p, incident, atAtoms⟩
    obtain ⟨a, aMember, aRead⟩ := Finset.mem_image.mp atAtoms
    have selected : decide (data.incidence.portAtom p ∈ A) = true := by
      rw [← aRead]
      exact (atoms a).property
    let nativePort := ports.symm ⟨p, selected⟩
    have portRead : (ports nativePort).val = p :=
      congrArg Subtype.val (ports.apply_symm_apply ⟨p, selected⟩)
    have ownerRead : F.incidence.portAtom nativePort = a := by
      apply atoms.injective
      apply Subtype.ext
      exact (owners nativePort).symm.trans
        ((congrArg data.incidence.portAtom portRead).trans aRead.symm)
    have rawIncident : (generalCutData data wf A).incidence.portEdge p =
        (embed original).val :=
      (generalCutRetainedEnd_portEdge_iff wf.linePathWellFormed wf.parentAcyclic A
        ⟨original.val, ((data.incidence.isBottomEnd_iff original.val).mp original.property).1⟩ p).mpr incident
    have edgeRead : (r.edgeEquiv.symm (F.incidence.portEdge nativePort)).val =
        (embed original).val := by
      exact (actual_free_port_edge_read data wf A nativePort).trans
        ((congrArg (generalCutData data wf A).incidence.portEdge portRead).trans rawIncident)
    have inComponents : (generalCutData data wf A).incidence.moleculeComponentOfEdge
        (embed original).val ∈ generalCutOutputComponents data wf A true := by
      have member := ((generalCutData data wf A).mem_edgesInMoleculeComponents_iff _ _).mp
        (r.edgeEquiv.symm (F.incidence.portEdge nativePort)).property
      rwa [edgeRead] at member
    let retained : ComponentRestrictionBottomEnd (generalCutData data wf A)
        (generalCutOutputComponents data wf A true) := ⟨embed original, inComponents⟩
    let ending := r.bottomEndEquiv retained
    have endingRead : ending.val = F.incidence.portEdge nativePort := by
      change (r.bottomEndEquiv retained).val = F.incidence.portEdge nativePort
      rw [r.bottomEndEquiv_edge]
      have same : (⟨(embed original).val,
          ((generalCutData data wf A).mem_edgesInMoleculeComponents_iff _ _).mpr inComponents⟩ :
          ComponentRestrictionEdge (generalCutData data wf A)
            (generalCutOutputComponents data wf A true)) =
          r.edgeEquiv.symm (F.incidence.portEdge nativePort) := Subtype.ext edgeRead.symm
      rw [same, Equiv.apply_symm_apply]
    have nativeMarked : ending ∈ (q1217ActualOutputGain data wf A gain true).ends := by
      rw [q1217_actual_output_gain_mem]
      change (r.bottomEndEquiv.symm (r.bottomEndEquiv retained)).val ∈
        (q1217ActualWholeCutGain data wf A gain).ends
      rw [Equiv.symm_apply_apply]
      exact (q1217_actual_whole_cut_gain_mem data wf A gain original).mpr originalMarked
    exact ⟨ending, nativeMarked, nativePort, endingRead.symm, ownerRead.symm ▸ aMember⟩

private theorem actual_free_component_degree
    (data : MoleculeData) (wf : data.WellFormed) (regular : data.incidence.IsRegular)
    (A : Finset data.incidence.Atom) :
    let F := generalCutOutputData data wf A true
    let atoms := generalCutOutputAtomEquiv data wf A true
    let decode := fun a : F.incidence.Atom => (atoms a).val
    ∀ (V B : Finset F.incidence.Atom) (a : F.incidence.Atom), a ∈ B →
      ((CutComponent.remainderOf data.incidence
        (Finset.univ \ (A \ V.image decode))).piece (B.image decode)).degree (decode a) =
        ((CutComponent.remainderOf F.incidence V).piece B).degree a := by
  intro F atoms decode V B a member
  let wfF := generalCutOutputData_wellFormed data wf A true
  have regularF := generalCutOutputData_isRegular data wf A regular true
  have originalMember : decode a ∈ B.image decode := Finset.mem_image_of_mem decode member
  rw [CutComponent.piece_remainderOf_degree data.incidence wf.linePathWellFormed
      wf.parentAcyclic regular _ _ originalMember,
    CutComponent.piece_remainderOf_degree F.incidence wfF.linePathWellFormed
      wfF.parentAcyclic regularF V B member,
    data.incidence.pieceDegree_eq_degreeIn wf.linePathWellFormed regular originalMember,
    F.incidence.pieceDegree_eq_degreeIn wfF.linePathWellFormed regularF member]
  have injective : Function.Injective decode := fun _ _ same => atoms.injective (Subtype.ext same)
  have state : (Finset.univ.filter (fun b : F.incidence.Atom =>
      decode b ∉ A \ V.image decode)) = V := by
    ext b
    have selected : decode b ∈ A := of_decide_eq_true (atoms b).property
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff, selected,
      true_and, not_not, Finset.mem_image, injective.eq_iff, exists_eq_right]
  have read := p1218_actual_free_output_degree_sdiff data wf A (A \ V.image decode)
    Finset.sdiff_subset a
  rw [state] at read
  exact read.symm

private theorem actual_free_component_three_four
    (data : MoleculeData) (wf : data.WellFormed) (regular : data.incidence.IsRegular)
    (A : Finset data.incidence.Atom) :
    let F := generalCutOutputData data wf A true
    let atoms := generalCutOutputAtomEquiv data wf A true
    let decode := fun a : F.incidence.Atom => (atoms a).val
    ∀ (V B : Finset F.incidence.Atom),
      (((CutComponent.remainderOf F.incidence V).piece B).IsThree ∨
        ((CutComponent.remainderOf F.incidence V).piece B).IsFour) →
      (((CutComponent.remainderOf data.incidence
          (Finset.univ \ (A \ V.image decode))).piece (B.image decode)).IsThree ∨
        ((CutComponent.remainderOf data.incidence
          (Finset.univ \ (A \ V.image decode))).piece (B.image decode)).IsFour) := by
  intro F atoms decode V B shape
  rcases shape with ⟨a, singleton, degree⟩ | ⟨a, singleton, degree⟩
  · have member : a ∈ B := by change B = {a} at singleton; rw [singleton]; simp
    refine Or.inl ⟨decode a, ?_, ?_⟩
    · change B.image decode = {decode a}
      change B = {a} at singleton
      rw [singleton, Finset.image_singleton]
    · exact (actual_free_component_degree data wf regular A V B a member).trans degree
  · have member : a ∈ B := by change B = {a} at singleton; rw [singleton]; simp
    refine Or.inr ⟨decode a, ?_, ?_⟩
    · change B.image decode = {decode a}
      change B = {a} at singleton
      rw [singleton, Finset.image_singleton]
    · exact (actual_free_component_degree data wf regular A V B a member).trans degree

namespace Proposition97Qualified

/-- The actual marked Three/Four branch on F is corrected-good at its
literal original component and actual leaf index on N. The source shape
is derived from the physical free-output degree; it is not an input.
The context and earlier prefix are the SAME qualified original leaf. -/
theorem q97_actual_leaf_free_marked_component_good
    {source : InitialGainMolecule} {family : Family} {d : ℕ} {epsilon : ℝ}
    (input : QualifiedSourceInput source family d epsilon)
    (word : Word source d) (leaf : Leaf word)
    (A : Finset (word.target leaf.1).incidence.Atom) :
    let N := word.target leaf.1
    let wf := (word.trace leaf.1).target_wellFormed
    let F := generalCutOutputData N wf A true
    let atoms := generalCutOutputAtomEquiv N wf A true
    let decode := fun a : F.incidence.Atom => (atoms a).val
    let gainF := q1217ActualOutputGain N wf A (inheritedGain word leaf) true
    ∀ (V B : Finset F.incidence.Atom),
      (((CutComponent.remainderOf F.incidence V).piece B).IsThree ∨
        ((CutComponent.remainderOf F.incidence V).piece B).IsFour) →
      InitialGainGoodness.HasGainAt gainF B → ∀ index : ℕ,
      let X := (CutComponent.remainderOf N.incidence
        (Finset.univ \ (A \ V.image decode))).piece (B.image decode)
      (outputMolecule word leaf)[index]? = some X →
      (X.IsThree ∨ X.IsFour) ∧ InitialGainGoodness.HasGainAt (inheritedGain word leaf) X.atoms ∧
        InitialGainGoodness.Component.IsGood (inheritedGain word leaf)
          (goodnessContext input word leaf) ((outputMolecule word leaf).take index) X := by
  intro N wf F atoms decode gainF V B shape marked index X _actual
  have full : N.IsFull := (word.trace leaf.1).target_isFull input.full
  have originalShape := actual_free_component_three_four N wf
    (N.incidence.isRegular_of_isFull full) A V B shape
  have originalMarked := (q97_actual_free_output_hasGainAt_iff N wf A
    (inheritedGain word leaf) B).mp marked
  exact ⟨originalShape, originalMarked, Or.inr ⟨originalShape, originalMarked⟩⟩

end Proposition97Qualified

end
end Boltzmann.HardSphere
