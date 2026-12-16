module

public import Boltzmann.Estimates.Prop1217ActualChoiceOneNestedHeadSourceIso
public import Boltzmann.Estimates.Prop1217ActualChoiceOneNestedHeadReaders

/-!
# The actual nested head reader is the exact source-isomorphism reader

The literal atom, port and complete EMPTY decoders determine the entire
all-edge real state chart. The arbitrary reader produced in the actual
CURRENT AE square is identified pointwise with this chart's inverse.
No source identity, successful phase comparison or physical gain is an
input. This is the necessary compatibility for retaining arbitrary head W
through genuine co-singleton CURRENT cuts.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical MeasureTheory Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open MoleculeData.GeneralCutComponents GeneralCutOutputRegular
open ActualNativeFreeSpine ActualNativeKeptFreeReadback ActualDeletedFreeCutEdges
open MoleculeData.GeneralCutOutputCarriers

noncomputable section
attribute [local instance] Classical.propDecidable Classical.decEq

private theorem inverse_iso_phase {M N : RawIncidence}
    (iso : RawIncidenceIso M N) (d : ℕ)
    (state : Definition73AllEdgeRealAssociatedVariables d N) (edge : M.Edge) :
    ((iso.definition73RealStateMeasurableEquiv d).symm state).1 edge =
      state.1 (iso.edgeEquiv edge) := by
  have read := iso.definition73RealStateMeasurableEquiv_phase
    ((iso.definition73RealStateMeasurableEquiv d).symm state) edge
  simpa only [MeasurableEquiv.apply_symm_apply] using read.symm

private theorem inverse_iso_time {M N : RawIncidence}
    (iso : RawIncidenceIso M N) (d : ℕ)
    (state : Definition73AllEdgeRealAssociatedVariables d N) (atom : M.Atom) :
    ((iso.definition73RealStateMeasurableEquiv d).symm state).2 atom =
      state.2 (iso.atomEquiv atom) := by
  have read := iso.definition73RealStateMeasurableEquiv_time
    ((iso.definition73RealStateMeasurableEquiv d).symm state) atom
  simpa only [MeasurableEquiv.apply_symm_apply] using read.symm

private theorem reader_eq_iso_inverse
    (data : MoleculeData) (wf : data.WellFormed) (regular : data.incidence.IsRegular)
    (site n n' : data.incidence.Atom) (different : n ≠ n')
    (inside : ({n, n'} : Finset data.incidence.Atom) ⊆ Finset.univ.erase site) (d : ℕ) :
    let current := generalCutOutputData data wf (Finset.univ.erase site) true
    let currentWF := generalCutOutputData_wellFormed data wf (Finset.univ.erase site) true
    let H := q1217ActualChoiceOneShortenedAtoms data wf site {n, n'}
    let oldHead := generalCutOutputData data wf {n, n'} true
    let nextHead := generalCutOutputData current currentWF H true
    let iso := q1217ActualChoiceOneNestedHeadDataIso data wf regular site n n' different inside
    ∀ (atomMap : oldHead.incidence.Atom → nextHead.incidence.Atom)
      (portMap : oldHead.incidence.Port → nextHead.incidence.Port)
      (emptyMap : {edge : oldHead.incidence.Edge // oldHead.incidence.edgeForm edge = .emptyEnd} ≃
        {edge : nextHead.incidence.Edge // nextHead.incidence.edgeForm edge = .emptyEnd})
      (nextRead : Definition73AllEdgeRealAssociatedVariables d nextHead.incidence →
        Definition73AllEdgeRealAssociatedVariables d oldHead.incidence),
      (∀ atom : oldHead.incidence.Atom,
        (generalCutOutputAtomEquiv data wf (Finset.univ.erase site) true
          (generalCutOutputAtomEquiv current currentWF H true (atomMap atom)).val).val =
            (generalCutOutputAtomEquiv data wf {n, n'} true atom).val) →
      (∀ port : oldHead.incidence.Port,
        (generalCutOutputPortEquiv data wf (Finset.univ.erase site) true
          (generalCutOutputPortEquiv current currentWF H true (portMap port)).val).val =
            (generalCutOutputPortEquiv data wf {n, n'} true port).val) →
      (∀ (state : Definition73AllEdgeRealAssociatedVariables d nextHead.incidence)
        (atom : oldHead.incidence.Atom), (nextRead state).2 atom = state.2 (atomMap atom)) →
      (∀ edge : {edge : oldHead.incidence.Edge // oldHead.incidence.edgeForm edge = .emptyEnd},
        freeCutEmptyOriginalEquiv data wf (Finset.univ.erase site)
          (freeCutEmptyOriginalEquiv current currentWF H (emptyMap edge)) =
            freeCutEmptyOriginalEquiv data wf {n, n'} edge) →
      (∀ (state : Definition73AllEdgeRealAssociatedVariables d nextHead.incidence)
        (edge : {edge : oldHead.incidence.Edge // oldHead.incidence.edgeForm edge = .emptyEnd}),
        (nextRead state).1 edge.val = state.1 (emptyMap edge).val) →
      (∀ edge : oldHead.incidence.Edge, oldHead.incidence.edgeForm edge ≠ .emptyEnd →
        ∃ port : oldHead.incidence.Port, oldHead.incidence.portEdge port = edge ∧
          ∀ state : Definition73AllEdgeRealAssociatedVariables d nextHead.incidence,
            (nextRead state).1 edge = state.1 (nextHead.incidence.portEdge (portMap port))) →
      nextRead = (iso.incidenceIso.definition73RealStateMeasurableEquiv d).symm := by
  intro current currentWF H oldHead nextHead iso atomMap portMap emptyMap nextRead
    atomDecode portDecode clockRead emptyDecode emptyRead nonemptyRead
  obtain ⟨isoAtoms, isoPorts, isoEmpty⟩ :=
    q1217_actual_choice_one_nested_head_dataIso_literal_readers
      data wf regular site n n' different inside
  have atomEqual (atom : oldHead.incidence.Atom) : atomMap atom = iso.incidenceIso.atomEquiv atom := by
    apply (generalCutOutputAtomEquiv current currentWF H true).injective
    apply Subtype.ext
    apply (generalCutOutputAtomEquiv data wf (Finset.univ.erase site) true).injective
    apply Subtype.ext
    exact (atomDecode atom).trans (isoAtoms atom).symm
  have portEqual (port : oldHead.incidence.Port) : portMap port = iso.incidenceIso.portEquiv port := by
    apply (generalCutOutputPortEquiv current currentWF H true).injective
    apply Subtype.ext
    apply (generalCutOutputPortEquiv data wf (Finset.univ.erase site) true).injective
    apply Subtype.ext
    exact (portDecode port).trans (isoPorts port).symm
  funext state
  apply Prod.ext
  · funext edge
    by_cases empty : oldHead.incidence.edgeForm edge = .emptyEnd
    · let oldEmpty : {e : oldHead.incidence.Edge // oldHead.incidence.edgeForm e = .emptyEnd} :=
        ⟨edge, empty⟩
      let mappedEmpty : {e : nextHead.incidence.Edge // nextHead.incidence.edgeForm e = .emptyEnd} :=
        ⟨iso.incidenceIso.edgeEquiv edge, (iso.incidenceIso.edgeForm_map edge).trans empty⟩
      have equal : emptyMap oldEmpty = mappedEmpty := by
        apply ((freeCutEmptyOriginalEquiv current currentWF H).trans
          (freeCutEmptyOriginalEquiv data wf (Finset.univ.erase site))).injective
        exact (emptyDecode oldEmpty).trans (isoEmpty oldEmpty).symm
      calc
        (nextRead state).1 edge = state.1 (emptyMap oldEmpty).val := emptyRead state oldEmpty
        _ = state.1 (iso.incidenceIso.edgeEquiv edge) := congrArg state.1 (congrArg Subtype.val equal)
        _ = _ := (inverse_iso_phase iso.incidenceIso d state edge).symm
    · obtain ⟨port, portEdge, read⟩ := nonemptyRead edge empty
      calc
        (nextRead state).1 edge = state.1 (nextHead.incidence.portEdge (portMap port)) := read state
        _ = state.1 (iso.incidenceIso.edgeEquiv edge) := by
          rw [portEqual, iso.incidenceIso.portEdge_map, portEdge]
        _ = _ := (inverse_iso_phase iso.incidenceIso d state edge).symm
  · funext atom
    rw [clockRead, atomEqual]
    exact (inverse_iso_time iso.incidenceIso d state atom).symm

/-- Produce the actual CURRENT and nested head readers, with the nested
reader proved equal to the inverse of the produced actual data/source iso.
Both AE squares use their own complete canonical CURRENT joint sources. -/
theorem q1217_actual_choice_one_nested_head_iso_readers
    (data : MoleculeData) (wf : data.WellFormed) (regular : data.incidence.IsRegular)
    (site n n' : data.incidence.Atom) (different : n ≠ n')
    (inside : ({n, n'} : Finset data.incidence.Atom) ⊆ Finset.univ.erase site) (d : ℕ) :
    let current := generalCutOutputData data wf (Finset.univ.erase site) true
    let currentWF := generalCutOutputData_wellFormed data wf (Finset.univ.erase site) true
    let H := q1217ActualChoiceOneShortenedAtoms data wf site {n, n'}
    let oldHead := generalCutOutputData data wf {n, n'} true
    let nextHead := generalCutOutputData current currentWF H true
    let iso := q1217ActualChoiceOneNestedHeadDataIso data wf regular site n n' different inside
    ∃ atomMap : oldHead.incidence.Atom → nextHead.incidence.Atom,
      ∃ emptyMap : {edge : oldHead.incidence.Edge // oldHead.incidence.edgeForm edge = .emptyEnd} ≃
          {edge : nextHead.incidence.Edge // nextHead.incidence.edgeForm edge = .emptyEnd},
      ∃ currentRead : Definition73AllEdgeRealAssociatedVariables d current.incidence →
        Definition73AllEdgeRealAssociatedVariables d oldHead.incidence,
      ∃ nextRead : Definition73AllEdgeRealAssociatedVariables d nextHead.incidence →
          Definition73AllEdgeRealAssociatedVariables d oldHead.incidence,
        Measurable currentRead ∧ Measurable nextRead ∧
        (∀ atom : oldHead.incidence.Atom,
          (generalCutOutputAtomEquiv data wf (Finset.univ.erase site) true
            (generalCutOutputAtomEquiv current currentWF H true (atomMap atom)).val).val =
              (generalCutOutputAtomEquiv data wf {n, n'} true atom).val) ∧
        (∀ (state : Definition73AllEdgeRealAssociatedVariables d nextHead.incidence)
          (atom : oldHead.incidence.Atom), (nextRead state).2 atom = state.2 (atomMap atom)) ∧
        (∀ (state : Definition73AllEdgeRealAssociatedVariables d nextHead.incidence)
          (edge : {edge : oldHead.incidence.Edge // oldHead.incidence.edgeForm edge = .emptyEnd}),
          (nextRead state).1 edge.val = state.1 (emptyMap edge).val) ∧
        (∀ edge : {edge : oldHead.incidence.Edge // oldHead.incidence.edgeForm edge = .emptyEnd},
          freeCutEmptyOriginalEquiv data wf (Finset.univ.erase site)
            (freeCutEmptyOriginalEquiv current currentWF H (emptyMap edge)) =
              freeCutEmptyOriginalEquiv data wf {n, n'} edge) ∧
        (∀ epsilon : ℝ, ∀ᵐ original ∂actualSource data wf d epsilon,
          currentRead (freeReader data wf (Finset.univ.erase site) d original) =
            freeReader data wf {n, n'} d original) ∧
        (∀ epsilon : ℝ, ∀ᵐ state ∂actualSource current currentWF d epsilon,
          nextRead (freeReader current currentWF H d state) = currentRead state) ∧
        nextRead = (iso.incidenceIso.definition73RealStateMeasurableEquiv d).symm := by
  intro current currentWF H oldHead nextHead iso
  obtain ⟨atomMap, portMap, emptyMap, currentRead, nextRead, measurableCurrent,
    measurableNext, atoms, ports, _owners, times, emptyDecode, emptyRead,
    edgeRead, originalSquare, currentSquare⟩ :=
    q1217_actual_choice_one_nested_head_readers data wf site n n' inside d
  refine ⟨atomMap, emptyMap, currentRead, nextRead, measurableCurrent, measurableNext,
    atoms, times, emptyRead, emptyDecode, originalSquare, ?_, ?_⟩
  · intro epsilon
    exact (currentSquare epsilon).mono fun _ read => read.1
  · exact reader_eq_iso_inverse data wf regular site n n' different inside d
      atomMap portMap emptyMap nextRead atoms ports times emptyDecode emptyRead edgeRead

end
end Boltzmann.HardSphere
