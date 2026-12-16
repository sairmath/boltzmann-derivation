module

public import Boltzmann.Estimates.Prop1217ActualChoiceOneShortenedTallyTransport

/-!
# Literal nested-head readers on the actual current Choice1 source

The SAME original two head atoms survive the final Three. Their actual
current free output is cut at the literal finite preimage of those atoms.
Both atom and port maps are constructed through the two actual decoders.
Every original empty carrier is retained by the complete empty equivalences,
and every signed clock is read at the same original atom.

The produced whole-current reader agrees with the original head reader on
the original source. On the CURRENT source it factors through the genuine
nested head output. Both AE statements come from the corresponding actual
scheduled regular-contact source, rather than an assumed commuting cut law.
No whole molecule equality, source estimate or all-good premise is used.

The only copied proof closure is the literal retained-reader construction
from Prop1217ActualChoiceOneNormalRestCurrentTransport. The new proof is its
factorization through the second actual free cut. This is the necessary
reader dependency for recursively applying that module's final-Three budget.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical MeasureTheory Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutOutputCarriers MoleculeData.GeneralCutOutputFactors
open MoleculeData.GeneralCutOutputVolume
open RawIncidence.OvSegment.GeneralCutOriginalFactors
open RawIncidence.OvSegment.GeneralCutPhaseReader
open RawIncidence.OvSegment.GeneralCutRegularContactSupport
open ActualDeletedFreeCutEdges ActualNativeFreeSpine ActualNativeKeptFreeReadback

noncomputable section
attribute [local instance] Classical.propDecidable Classical.decEq

private theorem actual_free_port_phase
    (data : MoleculeData) (wf : data.WellFormed)
    (S : Finset data.incidence.Atom) {d : ℕ}
    (state : Definition73AllEdgeRealAssociatedVariables d data.incidence)
    (diagonal : OriginalAffectedBondDiagonal wf.linePathWellFormed S d state.1)
    (port : (generalCutOutputData data wf S true).incidence.Port) :
    (freeReader data wf S d state).1
        ((generalCutOutputData data wf S true).incidence.portEdge port) =
      state.1 (data.incidence.portEdge
        (generalCutOutputPortEquiv data wf S true port).val) := by
  let realization := generalCutOutputRealization data wf S true
  have mapped := realization.portEdge_map (realization.portEquiv.symm port)
  rw [realization.portEquiv.apply_symm_apply] at mapped
  have decoded := (congrArg (fun edge => (realization.edgeEquiv.symm edge).val) mapped).trans
    (congrArg Subtype.val (realization.edgeEquiv.symm_apply_apply
      (realization.portEquiv.symm port).edge))
  change generalCutPhaseReader wf.linePathWellFormed wf.parentAcyclic S d state.1
    (realization.edgeEquiv.symm
      ((generalCutOutputData data wf S true).incidence.portEdge port)).val = _
  rw [decoded]
  exact generalCutPhaseReader_port wf.linePathWellFormed wf.parentAcyclic S d
    state.1 diagonal (generalCutOutputPortEquiv data wf S true port).val

private theorem actual_free_empty_phase
    (data : MoleculeData) (wf : data.WellFormed)
    (S : Finset data.incidence.Atom) {d : ℕ}
    (state : Definition73AllEdgeRealAssociatedVariables d data.incidence)
    (edge : {edge : (generalCutOutputData data wf S true).incidence.Edge //
      (generalCutOutputData data wf S true).incidence.edgeForm edge = .emptyEnd}) :
    (freeReader data wf S d state).1 edge.val =
      state.1 (freeCutEmptyOriginalEquiv data wf S edge).val := by
  let star : Definition73StarEdge (generalCutOutputData data wf S true).incidence :=
    ⟨edge.val, (RawIncidence.mem_starEdges _ _).mpr (Or.inr (Or.inr edge.property))⟩
  change generalCutPhaseReader wf.linePathWellFormed wf.parentAcyclic S d state.1
    (generalCutOutputStarSumEquiv data wf S (Sum.inl star)).val =
      state.1 (generalCutOutputOriginalStarSumEquiv data wf S (Sum.inl star)).val
  exact generalCutPhaseReader_star wf.linePathWellFormed wf.parentAcyclic S d state.1 _

private def retained_port
    (data : MoleculeData) (wf : data.WellFormed)
    (A S : Finset data.incidence.Atom) (inside : A ⊆ S)
    (port : (generalCutOutputData data wf A true).incidence.Port) :
    (generalCutOutputData data wf S true).incidence.Port :=
  (generalCutOutputPortEquiv data wf S true).symm
    ⟨(generalCutOutputPortEquiv data wf A true port).val,
      decide_eq_true (inside (of_decide_eq_true
        (generalCutOutputPortEquiv data wf A true port).property))⟩

private theorem retained_port_decode
    (data : MoleculeData) (wf : data.WellFormed)
    (A S : Finset data.incidence.Atom) (inside : A ⊆ S)
    (port : (generalCutOutputData data wf A true).incidence.Port) :
    (generalCutOutputPortEquiv data wf S true
      (retained_port data wf A S inside port)).val =
        (generalCutOutputPortEquiv data wf A true port).val :=
  congrArg Subtype.val ((generalCutOutputPortEquiv data wf S true).apply_symm_apply _)

private def retained_atom
    (data : MoleculeData) (wf : data.WellFormed)
    (A S : Finset data.incidence.Atom) (inside : A ⊆ S)
    (atom : (generalCutOutputData data wf A true).incidence.Atom) :
    (generalCutOutputData data wf S true).incidence.Atom :=
  (generalCutOutputAtomEquiv data wf S true).symm
    ⟨(generalCutOutputAtomEquiv data wf A true atom).val,
      decide_eq_true (inside (of_decide_eq_true
        (generalCutOutputAtomEquiv data wf A true atom).property))⟩

private theorem retained_atom_decode
    (data : MoleculeData) (wf : data.WellFormed)
    (A S : Finset data.incidence.Atom) (inside : A ⊆ S)
    (atom : (generalCutOutputData data wf A true).incidence.Atom) :
    (generalCutOutputAtomEquiv data wf S true
      (retained_atom data wf A S inside atom)).val =
        (generalCutOutputAtomEquiv data wf A true atom).val :=
  congrArg Subtype.val ((generalCutOutputAtomEquiv data wf S true).apply_symm_apply _)

private def incident_port
    (data : MoleculeData) (wf : data.WellFormed)
    (A : Finset data.incidence.Atom)
    (edge : (generalCutOutputData data wf A true).incidence.Edge)
    (nonempty : (generalCutOutputData data wf A true).incidence.edgeForm edge ≠ .emptyEnd) :
    (generalCutOutputData data wf A true).incidence.Port :=
  Classical.choose (((generalCutOutputData data wf A true).incidence.edge_ne_emptyEnd_iff_exists_port
    (generalCutOutputData_wellFormed data wf A true).linePathWellFormed edge).mp nonempty)

private theorem incident_port_edge
    (data : MoleculeData) (wf : data.WellFormed)
    (A : Finset data.incidence.Atom)
    (edge : (generalCutOutputData data wf A true).incidence.Edge)
    (nonempty : (generalCutOutputData data wf A true).incidence.edgeForm edge ≠ .emptyEnd) :
    (generalCutOutputData data wf A true).incidence.portEdge
      (incident_port data wf A edge nonempty) = edge :=
  Classical.choose_spec (((generalCutOutputData data wf A true).incidence.edge_ne_emptyEnd_iff_exists_port
    (generalCutOutputData_wellFormed data wf A true).linePathWellFormed edge).mp nonempty)

private def retained_edge
    (data : MoleculeData) (wf : data.WellFormed)
    (A S : Finset data.incidence.Atom) (inside : A ⊆ S)
    (edge : (generalCutOutputData data wf A true).incidence.Edge) :
    (generalCutOutputData data wf S true).incidence.Edge :=
  if empty : (generalCutOutputData data wf A true).incidence.edgeForm edge = .emptyEnd then
    ((freeCutEmptyOriginalEquiv data wf S).symm
      (freeCutEmptyOriginalEquiv data wf A ⟨edge, empty⟩)).val
  else
    (generalCutOutputData data wf S true).incidence.portEdge
      (retained_port data wf A S inside (incident_port data wf A edge empty))

private def retained_head_reader
    (data : MoleculeData) (wf : data.WellFormed)
    (A S : Finset data.incidence.Atom) (inside : A ⊆ S) (d : ℕ)
    (state : Definition73AllEdgeRealAssociatedVariables d
      (generalCutOutputData data wf S true).incidence) :
    Definition73AllEdgeRealAssociatedVariables d
      (generalCutOutputData data wf A true).incidence :=
  (fun edge => state.1 (retained_edge data wf A S inside edge),
    fun atom => state.2 (retained_atom data wf A S inside atom))

private theorem measurable_retained_head_reader
    (data : MoleculeData) (wf : data.WellFormed)
    (A S : Finset data.incidence.Atom) (inside : A ⊆ S) (d : ℕ) :
    Measurable (retained_head_reader data wf A S inside d) := by
  apply Measurable.prodMk
  · exact Measurable.of_eval fun edge =>
      (measurable_pi_apply (retained_edge data wf A S inside edge)).comp measurable_fst
  · exact Measurable.of_eval fun atom =>
      (measurable_pi_apply (retained_atom data wf A S inside atom)).comp measurable_snd

private theorem retained_head_reader_of_regular
    (data : MoleculeData) (wf : data.WellFormed)
    (A S : Finset data.incidence.Atom) (inside : A ⊆ S) {d : ℕ}
    (p : data.incidence.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (state : Definition73AllEdgeRealAssociatedVariables d data.incidence)
    (contact : ∀ atom : data.incidence.Atom,
      state ∈ (p atom).definition73RegularContactStateSet epsilon) :
    retained_head_reader data wf A S inside d (freeReader data wf S d state) =
      freeReader data wf A d state := by
  have headDiagonal := originalAffectedBondDiagonal_of_regularContact
    wf.linePathWellFormed A d p epsilon state contact
  have currentDiagonal := originalAffectedBondDiagonal_of_regularContact
    wf.linePathWellFormed S d p epsilon state contact
  apply Prod.ext
  · funext edge
    by_cases empty : (generalCutOutputData data wf A true).incidence.edgeForm edge = .emptyEnd
    · let headEmpty : {edge : (generalCutOutputData data wf A true).incidence.Edge //
          (generalCutOutputData data wf A true).incidence.edgeForm edge = .emptyEnd} :=
        ⟨edge, empty⟩
      let currentEmpty := (freeCutEmptyOriginalEquiv data wf S).symm
        (freeCutEmptyOriginalEquiv data wf A headEmpty)
      change (freeReader data wf S d state).1 (retained_edge data wf A S inside edge) = _
      rw [retained_edge, dite_eq_left empty]
      have first := actual_free_empty_phase data wf S state currentEmpty
      have second := actual_free_empty_phase data wf A state headEmpty
      rw [(freeCutEmptyOriginalEquiv data wf S).apply_symm_apply] at first
      exact first.trans second.symm
    · let port := incident_port data wf A edge empty
      change (freeReader data wf S d state).1 (retained_edge data wf A S inside edge) = _
      rw [retained_edge, dite_eq_right empty]
      have first := actual_free_port_phase data wf S state currentDiagonal
        (retained_port data wf A S inside port)
      rw [retained_port_decode] at first
      have second := actual_free_port_phase data wf A state headDiagonal port
      have incident : (generalCutOutputData data wf A true).incidence.portEdge port = edge :=
        incident_port_edge data wf A edge empty
      rw [incident] at second
      exact first.trans second.symm
  · funext atom
    change (freeReader data wf S d state).2 (retained_atom data wf A S inside atom) =
      (freeReader data wf A d state).2 atom
    change state.2 (generalCutOutputAtomEquiv data wf S true
      (retained_atom data wf A S inside atom)).val =
        state.2 (generalCutOutputAtomEquiv data wf A true atom).val
    rw [retained_atom_decode]

section Nested

variable (data : MoleculeData) (wf : data.WellFormed)
  (site n n' : data.incidence.Atom)

local notation "U" => (Finset.univ.erase site : Finset data.incidence.Atom)
local notation "H" => (insert n (Singleton.singleton n' : Finset data.incidence.Atom))
local notation "Current" => generalCutOutputData data wf U true
local notation "CurrentWF" => generalCutOutputData_wellFormed data wf U true
local notation "Head" => generalCutOutputData data wf H true
local notation "HeadAtoms" => q1217ActualChoiceOneShortenedAtoms data wf site H
local notation "Nested" => generalCutOutputData Current CurrentWF HeadAtoms true

private theorem current_atom_inside (inside : H ⊆ U) (atom : (Head).incidence.Atom) :
    retained_atom data wf H U inside atom ∈ HeadAtoms := by
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _, ?_⟩
  rw [retained_atom_decode]
  exact of_decide_eq_true (generalCutOutputAtomEquiv data wf H true atom).property

private theorem current_port_inside (inside : H ⊆ U) (port : (Head).incidence.Port) :
    (Current).incidence.portAtom (retained_port data wf H U inside port) ∈ HeadAtoms := by
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _, ?_⟩
  obtain ⟨_, owners, _, _, _⟩ := p1218_actual_output_literal_decoders data wf U true
  have belongs : data.incidence.portAtom
      (generalCutOutputPortEquiv data wf H true port).val ∈ H :=
    of_decide_eq_true (generalCutOutputPortEquiv data wf H true port).property
  have same : data.incidence.portAtom
      (generalCutOutputPortEquiv data wf H true port).val =
      (generalCutOutputAtomEquiv data wf U true
        ((Current).incidence.portAtom (retained_port data wf H U inside port))).val :=
    (congrArg data.incidence.portAtom
      (retained_port_decode data wf H U inside port)).symm.trans
        (owners (retained_port data wf H U inside port))
  exact same ▸ belongs

private def nested_atom (inside : H ⊆ U) (atom : (Head).incidence.Atom) : (Nested).incidence.Atom :=
  (generalCutOutputAtomEquiv Current CurrentWF HeadAtoms true).symm
    ⟨retained_atom data wf H U inside atom,
      decide_eq_true (current_atom_inside data wf site n n' inside atom)⟩

private theorem nested_atom_decode (inside : H ⊆ U) (atom : (Head).incidence.Atom) :
    (generalCutOutputAtomEquiv Current CurrentWF HeadAtoms true
      (nested_atom data wf site n n' inside atom)).val =
      retained_atom data wf H U inside atom :=
  congrArg Subtype.val ((generalCutOutputAtomEquiv Current CurrentWF HeadAtoms true).apply_symm_apply _)

private def nested_port (inside : H ⊆ U) (port : (Head).incidence.Port) : (Nested).incidence.Port :=
  (generalCutOutputPortEquiv Current CurrentWF HeadAtoms true).symm
    ⟨retained_port data wf H U inside port,
      decide_eq_true (current_port_inside data wf site n n' inside port)⟩

private theorem nested_port_decode (inside : H ⊆ U) (port : (Head).incidence.Port) :
    (generalCutOutputPortEquiv Current CurrentWF HeadAtoms true
      (nested_port data wf site n n' inside port)).val =
      retained_port data wf H U inside port :=
  congrArg Subtype.val ((generalCutOutputPortEquiv Current CurrentWF HeadAtoms true).apply_symm_apply _)

private theorem current_port_owner (inside : H ⊆ U) (port : (Head).incidence.Port) :
    (Current).incidence.portAtom (retained_port data wf H U inside port) =
      retained_atom data wf H U inside ((Head).incidence.portAtom port) := by
  obtain ⟨_, currentOwner, _, _, _⟩ := p1218_actual_output_literal_decoders data wf U true
  obtain ⟨_, headOwner, _, _, _⟩ := p1218_actual_output_literal_decoders data wf H true
  apply (generalCutOutputAtomEquiv data wf U true).injective
  apply Subtype.ext
  exact (currentOwner (retained_port data wf H U inside port)).symm.trans
    ((congrArg data.incidence.portAtom (retained_port_decode data wf H U inside port)).trans
      ((headOwner port).trans (retained_atom_decode data wf H U inside _).symm))

private theorem nested_port_owner (inside : H ⊆ U) (port : (Head).incidence.Port) :
    (Nested).incidence.portAtom (nested_port data wf site n n' inside port) =
      nested_atom data wf site n n' inside ((Head).incidence.portAtom port) := by
  obtain ⟨_, owners, _, _, _⟩ :=
    p1218_actual_output_literal_decoders Current CurrentWF HeadAtoms true
  apply (generalCutOutputAtomEquiv Current CurrentWF HeadAtoms true).injective
  apply Subtype.ext
  exact (owners (nested_port data wf site n n' inside port)).symm.trans
    ((congrArg (Current).incidence.portAtom
        (nested_port_decode data wf site n n' inside port)).trans
      ((current_port_owner data wf site n n' inside port).trans
        (nested_atom_decode data wf site n n' inside _).symm))

private def nested_empty_equiv :
    {edge : (Head).incidence.Edge // (Head).incidence.edgeForm edge = .emptyEnd} ≃
      {edge : (Nested).incidence.Edge // (Nested).incidence.edgeForm edge = .emptyEnd} :=
  (freeCutEmptyOriginalEquiv data wf H).trans
    ((freeCutEmptyOriginalEquiv data wf U).symm.trans
      (freeCutEmptyOriginalEquiv Current CurrentWF HeadAtoms).symm)

private theorem nested_empty_decode
    (edge : {edge : (Head).incidence.Edge // (Head).incidence.edgeForm edge = .emptyEnd}) :
    freeCutEmptyOriginalEquiv Current CurrentWF HeadAtoms
      (nested_empty_equiv data wf site n n' edge) =
      (freeCutEmptyOriginalEquiv data wf U).symm (freeCutEmptyOriginalEquiv data wf H edge) := by
  change (freeCutEmptyOriginalEquiv Current CurrentWF HeadAtoms)
    ((freeCutEmptyOriginalEquiv Current CurrentWF HeadAtoms).symm _) = _
  exact Equiv.apply_symm_apply _ _

private def nested_edge (inside : H ⊆ U) (edge : (Head).incidence.Edge) : (Nested).incidence.Edge :=
  if empty : (Head).incidence.edgeForm edge = .emptyEnd then
    (nested_empty_equiv data wf site n n' ⟨edge, empty⟩).val
  else
    (Nested).incidence.portEdge
      (nested_port data wf site n n' inside (incident_port data wf H edge empty))

private def nested_reader (inside : H ⊆ U) (d : ℕ)
    (state : Definition73AllEdgeRealAssociatedVariables d (Nested).incidence) :
    Definition73AllEdgeRealAssociatedVariables d (Head).incidence :=
  (fun edge => state.1 (nested_edge data wf site n n' inside edge),
    fun atom => state.2 (nested_atom data wf site n n' inside atom))

private theorem measurable_nested_reader (inside : H ⊆ U) (d : ℕ) :
    Measurable (nested_reader data wf site n n' inside d) := by
  apply Measurable.prodMk
  · exact Measurable.of_eval fun edge =>
      (measurable_pi_apply (nested_edge data wf site n n' inside edge)).comp measurable_fst
  · exact Measurable.of_eval fun atom =>
      (measurable_pi_apply (nested_atom data wf site n n' inside atom)).comp measurable_snd

private theorem nested_reader_of_current_regular
    (inside : H ⊆ U) {d : ℕ}
    (presentations : (Current).incidence.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (state : Definition73AllEdgeRealAssociatedVariables d (Current).incidence)
    (contact : ∀ atom : (Current).incidence.Atom,
      state ∈ (presentations atom).definition73RegularContactStateSet epsilon) :
    nested_reader data wf site n n' inside d (freeReader Current CurrentWF HeadAtoms d state) =
      retained_head_reader data wf H U inside d state := by
  have diagonal := originalAffectedBondDiagonal_of_regularContact
    (CurrentWF).linePathWellFormed HeadAtoms d presentations epsilon state contact
  apply Prod.ext
  · funext edge
    by_cases empty : (Head).incidence.edgeForm edge = .emptyEnd
    · change (freeReader Current CurrentWF HeadAtoms d state).1
        (nested_edge data wf site n n' inside edge) =
        state.1 (retained_edge data wf H U inside edge)
      rw [nested_edge, dite_eq_left empty, retained_edge, dite_eq_left empty]
      have read := actual_free_empty_phase Current CurrentWF HeadAtoms state
        (nested_empty_equiv data wf site n n' ⟨edge, empty⟩)
      rw [nested_empty_decode] at read
      exact read
    · change (freeReader Current CurrentWF HeadAtoms d state).1
        (nested_edge data wf site n n' inside edge) =
        state.1 (retained_edge data wf H U inside edge)
      rw [nested_edge, dite_eq_right empty, retained_edge, dite_eq_right empty]
      have read := actual_free_port_phase Current CurrentWF HeadAtoms state diagonal
        (nested_port data wf site n n' inside (incident_port data wf H edge empty))
      rw [nested_port_decode] at read
      exact read
  · funext atom
    change (freeReader Current CurrentWF HeadAtoms d state).2
      (nested_atom data wf site n n' inside atom) =
      state.2 (retained_atom data wf H U inside atom)
    change state.2 (generalCutOutputAtomEquiv Current CurrentWF HeadAtoms true
      (nested_atom data wf site n n' inside atom)).val = _
    rw [nested_atom_decode]

/-- Construct the literal nested head carrier and factor the SAME original
head reader through it on the genuine CURRENT source. All original empty
edges, every retained port and signed clocks remain in the exact payload. -/
theorem q1217_actual_choice_one_nested_head_readers
    (inside : H ⊆ U) (d : ℕ) :
    ∃ atomMap : (Head).incidence.Atom → (Nested).incidence.Atom,
      ∃ portMap : (Head).incidence.Port → (Nested).incidence.Port,
      ∃ emptyMap : {edge : (Head).incidence.Edge // (Head).incidence.edgeForm edge = .emptyEnd} ≃
          {edge : (Nested).incidence.Edge // (Nested).incidence.edgeForm edge = .emptyEnd},
        ∃ currentRead : Definition73AllEdgeRealAssociatedVariables d (Current).incidence →
            Definition73AllEdgeRealAssociatedVariables d (Head).incidence,
          ∃ nestedRead : Definition73AllEdgeRealAssociatedVariables d (Nested).incidence →
              Definition73AllEdgeRealAssociatedVariables d (Head).incidence,
            Measurable currentRead ∧ Measurable nestedRead ∧
            (∀ atom : (Head).incidence.Atom,
              (generalCutOutputAtomEquiv data wf U true
                (generalCutOutputAtomEquiv Current CurrentWF HeadAtoms true (atomMap atom)).val).val =
                (generalCutOutputAtomEquiv data wf H true atom).val) ∧
            (∀ port : (Head).incidence.Port,
              (generalCutOutputPortEquiv data wf U true
                (generalCutOutputPortEquiv Current CurrentWF HeadAtoms true (portMap port)).val).val =
                (generalCutOutputPortEquiv data wf H true port).val) ∧
            (∀ port : (Head).incidence.Port,
              (Nested).incidence.portAtom (portMap port) = atomMap ((Head).incidence.portAtom port)) ∧
            (∀ (state : Definition73AllEdgeRealAssociatedVariables d (Nested).incidence)
              (atom : (Head).incidence.Atom), (nestedRead state).2 atom = state.2 (atomMap atom)) ∧
            (∀ edge : {edge : (Head).incidence.Edge // (Head).incidence.edgeForm edge = .emptyEnd},
              freeCutEmptyOriginalEquiv data wf U
                (freeCutEmptyOriginalEquiv Current CurrentWF HeadAtoms (emptyMap edge)) =
                freeCutEmptyOriginalEquiv data wf H edge) ∧
            (∀ (state : Definition73AllEdgeRealAssociatedVariables d (Nested).incidence)
              (edge : {edge : (Head).incidence.Edge // (Head).incidence.edgeForm edge = .emptyEnd}),
              (nestedRead state).1 edge.val = state.1 (emptyMap edge).val) ∧
            (∀ (edge : (Head).incidence.Edge), (Head).incidence.edgeForm edge ≠ .emptyEnd →
              ∃ port : (Head).incidence.Port, (Head).incidence.portEdge port = edge ∧
                ∀ state : Definition73AllEdgeRealAssociatedVariables d (Nested).incidence,
                  (nestedRead state).1 edge = state.1 ((Nested).incidence.portEdge (portMap port))) ∧
            (∀ epsilon : ℝ,
              ∀ᵐ state ∂actualSource data wf d epsilon,
                currentRead (freeReader data wf U d state) = freeReader data wf H d state) ∧
            (∀ epsilon : ℝ,
              ∀ᵐ state ∂actualSource Current CurrentWF d epsilon,
                nestedRead (freeReader Current CurrentWF HeadAtoms d state) = currentRead state ∧
                  ∀ port : (Head).incidence.Port,
                    (freeReader Current CurrentWF HeadAtoms d state).1
                      ((Nested).incidence.portEdge (portMap port)) =
                      state.1 ((Current).incidence.portEdge
                        (generalCutOutputPortEquiv Current CurrentWF HeadAtoms true (portMap port)).val)) := by
  refine ⟨nested_atom data wf site n n' inside, nested_port data wf site n n' inside,
    nested_empty_equiv data wf site n n', retained_head_reader data wf H U inside d,
    nested_reader data wf site n n' inside d,
    measurable_retained_head_reader data wf H U inside d,
    measurable_nested_reader data wf site n n' inside d, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro atom
    rw [nested_atom_decode, retained_atom_decode]
  · intro port
    rw [nested_port_decode, retained_port_decode]
  · exact nested_port_owner data wf site n n' inside
  · intro state atom
    rfl
  · intro edge
    rw [nested_empty_decode, Equiv.apply_symm_apply]
  · intro state edge
    change state.1 (nested_edge data wf site n n' inside edge.val) = _
    rw [nested_edge, dite_eq_left edge.property]
  · intro edge nonempty
    refine ⟨incident_port data wf H edge nonempty,
      incident_port_edge data wf H edge nonempty, ?_⟩
    intro state
    change state.1 (nested_edge data wf site n n' inside edge) = _
    rw [nested_edge, dite_eq_right nonempty]
  · intro epsilon
    filter_upwards [(canonicalSchedule wf).ae_definition73ScheduledRegularJointMeasure_contact
      wf.linePathWellFormed (canonicalFamily wf) epsilon] with state contact
    exact retained_head_reader_of_regular data wf H U inside
      (canonicalFamily wf) epsilon state contact
  · intro epsilon
    filter_upwards [(canonicalSchedule CurrentWF).ae_definition73ScheduledRegularJointMeasure_contact
      (CurrentWF).linePathWellFormed (canonicalFamily CurrentWF) epsilon] with state contact
    refine ⟨nested_reader_of_current_regular data wf site n n' inside
      (canonicalFamily CurrentWF) epsilon state contact, ?_⟩
    intro port
    exact actual_free_port_phase Current CurrentWF HeadAtoms state
      (originalAffectedBondDiagonal_of_regularContact (CurrentWF).linePathWellFormed
        HeadAtoms d (canonicalFamily CurrentWF) epsilon state contact)
      (nested_port data wf site n n' inside port)

end «Nested»

end

end Boltzmann.HardSphere
