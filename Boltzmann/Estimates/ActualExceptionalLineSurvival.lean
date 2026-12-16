module

public import Boltzmann.Molecule.ActualODeletionPrefixReaders
public import Boltzmann.Estimates.ActualRefiningPrefixCount
public import Boltzmann.Molecule.LineCollisionGraph

/-!
# Actual retained atoms outside at most two lines per O-deletion

Proposition 12.9(7), proof Part 3, printed138 of arXiv:2408.07818v3:
each deleted O-atom meets at most two particle lines. Induct on the SAME
actual finite surgery prefix. The exceptional original lines are the
first site's two literal lines union the inverse actual-line image of
the remaining exceptions. Outside them, every incident original atom
is in the image of the SAME retained-atom embedding.

The witness is proved for any actual prefix, with no full/regular/forest
or refinement input. Empty prefixes, empty lines and repeated encounters
with a line are retained; union only decreases the exception bound. This
is the survival step, not the later actual thin-layer consumer or (8).
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ODeletionPrefix

noncomputable section

/-- At most twice the actual number of surgeries are exceptional ORIGINAL
particle lines. Every original atom incident to a line outside this finite
set survives as the SAME retained-atom reader's image. No atom-survival,
line-exception, fullness, forest or successful-refinement premise is used. -/
theorem exists_exceptionalLines_retainedAtoms
    {source target : MoleculeData} (trace : ODeletionPrefix source target) :
    ∃ exceptional : Finset source.incidence.Line,
      exceptional.card ≤ 2 * trace.stepCount ∧
      ∀ line : source.incidence.Line, line ∉ exceptional →
        ∀ atom : source.incidence.Atom, source.incidence.AtomOnLine atom line →
          ∃ finalAtom : target.incidence.Atom, trace.retainedAtomEmbedding finalAtom = atom := by
  classical
  induction trace with
  | done data wf =>
      refine ⟨∅, by simp [stepCount], ?_⟩
      intro line _ atom _
      exact ⟨atom, rfl⟩
  | @step source middle target first rest ih =>
      obtain ⟨later, laterBound, laterSurvival⟩ := ih
      let firstLines := source.incidence.linesAtAtom first.site.atom
      let pulled := later.map first.lineEquiv.symm.toEmbedding
      refine ⟨firstLines ∪ pulled, ?_, ?_⟩
      · calc
          (firstLines ∪ pulled).card ≤ firstLines.card + pulled.card :=
            Finset.card_union_le _ _
          _ = 2 + later.card := by
            rw [Finset.card_map]
            rw [source.incidence.card_linesAtAtom first.sourceWellFormed.linePathWellFormed
              first.sourceWellFormed.atomsHaveTwoTopPorts first.sourceWellFormed.atomsHaveTwoBottomPorts]
          _ ≤ 2 + 2 * rest.stepCount := Nat.add_le_add_left laterBound 2
          _ = 2 * (ODeletionPrefix.step first rest).stepCount := by
            simp only [stepCount]
            omega
      · intro line outside atom incident
        have notFirst : line ∉ firstLines :=
          fun member => outside (Finset.mem_union.mpr (Or.inl member))
        have notLater : first.lineEquiv line ∉ later := by
          intro member
          apply outside
          apply Finset.mem_union.mpr
          right
          exact Finset.mem_map.mpr
            ⟨first.lineEquiv line, member, first.lineEquiv.symm_apply_apply line⟩
        have different : atom ≠ first.site.atom := by
          intro same
          apply notFirst
          apply (source.incidence.mem_linesAtAtom first.site.atom line).mpr
          simpa only [same] using incident
        let retained : RetainedODeletionAtom first.site := ⟨atom, different⟩
        have nextIncident : middle.incidence.AtomOnLine (first.atomEquiv retained)
            (first.lineEquiv line) :=
          (first.atomOnLine_atomEquiv_iff retained line).mpr incident
        obtain ⟨finalAtom, read⟩ :=
          laterSurvival (first.lineEquiv line) notLater (first.atomEquiv retained) nextIncident
        refine ⟨finalAtom, ?_⟩
        change (first.atomEquiv.symm (rest.retainedAtomEmbedding finalAtom)).val = atom
        rw [read, Equiv.symm_apply_apply]

end

end Boltzmann.Molecule.ODeletionPrefix
