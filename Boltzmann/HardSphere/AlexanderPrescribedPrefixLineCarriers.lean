module

public import Boltzmann.HardSphere.AlexanderPrescribedPrefixIncidenceLaws

/-!
# No missing particles in the all-line raw prefix construction

An atom meets exactly the same literal ambient lines after naming. A line
with no retained atoms has exactly its one synthetic empty edge, whereas
every other line has a genuine retained incident edge. Thus every ambient
particle still owns an edge and vacant particles have exact one-edge fibers.
These statements use actual witnesses, not equality of particle counts.
The nonempty line-path and layered physical realization are separate.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

open Classical

namespace Boltzmann.Molecule.AlexanderPrescribedPrefix

variable {data : MoleculeData} {completed : AtomSubmolecule data}

/-- The target port's particle line is its literal ambient port's line. -/
@[simp] theorem lineOfEdge_portEdge_naming (port : RetainedSubmoleculePort data completed) :
    (incidence data completed).lineOfEdge
        ((incidence data completed).portEdge (portNaming data completed port)) =
      data.incidence.lineOfEdge (data.incidence.portEdge port.1) := by
  exact (congrArg (incidence data completed).lineOfEdge (portEdge_naming port)).trans
    (lineOfEdge_retained port.edge)

/-- Retained atoms meet exactly their original particle lines, with both
directions witnessed by the corresponding literal retained port. -/
theorem atomOnLine_naming_iff (atom : RetainedSubmoleculeAtom data completed)
    (line : data.incidence.Line) :
    (incidence data completed).AtomOnLine (atomNaming data completed atom) line ↔
      data.incidence.AtomOnLine atom.1 line := by
  constructor
  · rintro ⟨port, based, owner⟩
    let retained := (portNaming data completed).symm port
    have named : portNaming data completed retained = port :=
      (portNaming data completed).apply_symm_apply port
    refine ⟨retained.1, (portAtom_eq_naming_iff retained atom).mp ?_, ?_⟩
    · simpa only [named] using based
    · exact (lineOfEdge_portEdge_naming retained).symm.trans (by simpa only [named] using owner)
  · rintro ⟨port, based, owner⟩
    let retained : RetainedSubmoleculePort data completed := ⟨port, based.symm ▸ atom.2⟩
    exact ⟨portNaming data completed retained,
      (portAtom_eq_naming_iff retained atom).mpr based,
      (lineOfEdge_portEdge_naming retained).trans owner⟩

/-- No retained atom can meet a vacant target line. -/
theorem not_atomOnLine_vacant (line : VacantLine data completed)
    (atom : (incidence data completed).Atom) :
    ¬ (incidence data completed).AtomOnLine atom line.1 := by
  obtain ⟨retained, rfl⟩ := (atomNaming data completed).surjective atom
  intro onLine
  exact line.2 retained.1 ((atomOnLine_naming_iff retained line.1).mp onLine) retained.2

/-- A vacant particle owns exactly its own empty edge, not any retained
incident edge or another particle's empty edge. -/
theorem edgesOfLine_vacant_eq_singleton (line : VacantLine data completed) :
    (incidence data completed).edgesOfLine line.1 =
      {edgeNaming data completed (.inr line)} := by
  ext edge
  rw [(incidence data completed).mem_edgesOfLine line.1 edge, Finset.mem_singleton]
  constructor
  · intro owner
    obtain ⟨raw, rfl⟩ := (edgeNaming data completed).surjective edge
    cases raw with
    | inl retained =>
        have originalOwner := (lineOfEdge_retained retained).symm.trans owner
        obtain ⟨port, incident, inside⟩ := retained.2
        exact False.elim (line.2 (data.incidence.portAtom port)
          ⟨port, rfl, by simpa only [incident] using originalOwner⟩ inside)
    | inr other =>
        have originalOwner := (lineOfEdge_vacant other).symm.trans owner
        exact congrArg (fun vacant => edgeNaming data completed (.inr vacant)) (Subtype.ext originalOwner)
  · intro same
    exact (congrArg (incidence data completed).lineOfEdge same).trans (lineOfEdge_vacant line)

/-- Every original particle still owns an edge in the constructed prefix,
including particles which have not yet participated in any retained event. -/
theorem lineOfEdge_surjective : Function.Surjective (incidence data completed).lineOfEdge := by
  intro line
  by_cases vacant : ∀ atom, data.incidence.AtomOnLine atom line → atom ∉ completed
  · exact ⟨edgeNaming data completed (.inr ⟨line, vacant⟩), lineOfEdge_vacant _⟩
  · push Not at vacant
    obtain ⟨atom, onLine, inside⟩ := vacant
    obtain ⟨port, based, owner⟩ := onLine
    let retained : RetainedSubmoleculeEdge data completed :=
      ⟨data.incidence.portEdge port, ⟨port, rfl, based.symm ▸ inside⟩⟩
    exact ⟨edgeNaming data completed (.inl retained), (lineOfEdge_retained retained).trans owner⟩

/-- The literal vacant edge is simultaneously the bottom and top end of
that particle, as required by the paper's empty-line convention. -/
theorem vacant_isBottomEnd_and_isTopEnd (line : VacantLine data completed) :
    (incidence data completed).IsBottomEnd (edgeNaming data completed (.inr line)) ∧
      (incidence data completed).IsTopEnd (edgeNaming data completed (.inr line)) :=
  ⟨(incidence data completed).isBottomEnd_of_emptyEnd (edgeForm_vacant line),
    (incidence data completed).isTopEnd_of_emptyEnd (edgeForm_vacant line)⟩

end Boltzmann.Molecule.AlexanderPrescribedPrefix
