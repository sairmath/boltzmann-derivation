module

public import Boltzmann.Molecule.AllODeletionNormalForm

/-!
# Exact atom-line incidence through O-deletion

Definition 3.10 preserves particle lines when it deletes an O-atom. The
actual port equivalence, port-atom and port-edge laws, and line-owner law
prove that every retained atom lies on exactly the transported lines.
In particular this applies to every C-atom, which cannot be the O-deletion
site. Induction then gives the same statement for the existing actual
`AllODeletion.cAtomEquiv` and `AllODeletion.lineEquiv`.

All maps are the maps already present in the certified surgery. There is
no additional numeric identification or atom-line transport premise. This
file proves only incidence transport, not a governing-property comparison,
flow conjugacy, or compatibility of deletion with component restriction.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

noncomputable section

namespace ODeletion

/-- A retained atom lies on a transported particle line exactly when the
original atom lies on the original line. The proof uses actual retained
ports, including remote ports rerouted from the spliced edges. -/
theorem atomOnLine_atomEquiv_iff
    {source target : MoleculeData} (deletion : ODeletion source target)
    (atom : RetainedODeletionAtom deletion.site)
    (line : source.incidence.Line) :
    target.incidence.AtomOnLine (deletion.atomEquiv atom)
        (deletion.lineEquiv line) ↔
      source.incidence.AtomOnLine atom.1 line := by
  constructor
  · rintro ⟨port, hatom, hline⟩
    obtain ⟨retainedPort, rfl⟩ := deletion.portEquiv.surjective port
    refine ⟨retainedPort.1, ?_, ?_⟩
    · have image_eq : deletion.atomEquiv
          ⟨source.incidence.portAtom retainedPort.1, retainedPort.2⟩ =
            deletion.atomEquiv atom :=
        (deletion.portAtom_map retainedPort).symm.trans hatom
      exact congrArg Subtype.val (deletion.atomEquiv.injective image_eq)
    · apply deletion.lineEquiv.injective
      calc
        deletion.lineEquiv
            (source.incidence.lineOfEdge
              (source.incidence.portEdge retainedPort.1)) =
            target.incidence.lineOfEdge
              (target.incidence.portEdge (deletion.portEquiv retainedPort)) := by
          rw [deletion.portEdge_map, deletion.lineOfEdge_map]
        _ = deletion.lineEquiv line := hline
  · rintro ⟨port, hatom, hline⟩
    let retainedPort : RetainedODeletionPort deletion.site :=
      ⟨port, fun hsite => atom.2 (hatom.symm.trans hsite)⟩
    refine ⟨deletion.portEquiv retainedPort, ?_, ?_⟩
    · rw [deletion.portAtom_map]
      apply congrArg deletion.atomEquiv
      exact Subtype.ext hatom
    · rw [deletion.portEdge_map, deletion.lineOfEdge_map]
      exact congrArg deletion.lineEquiv hline

/-- One actual O-deletion preserves and reflects C-atom incidence on the
actual particle-line equivalence, with no extra well-formedness premise. -/
theorem cAtomOnLine_map_iff
    {source target : MoleculeData} (deletion : ODeletion source target)
    (atom : source.incidence.CAtom) (line : source.incidence.Line) :
    target.incidence.AtomOnLine (deletion.cAtomEquiv atom).1
        (deletion.lineEquiv line) ↔
      source.incidence.AtomOnLine atom.1 line :=
  deletion.atomOnLine_atomEquiv_iff
    ⟨atom.1, deletion.cAtom_ne_site atom⟩ line

end ODeletion

namespace AllODeletion

/-- Exact C-atom/particle-line incidence through the actual complete
deletion sequence. Both equivalences are composed in the same order as
the certified O-deletions. -/
theorem cAtomOnLine_map_iff
    {source target : MoleculeData} (deletion : AllODeletion source target)
    (atom : source.incidence.CAtom) (line : source.incidence.Line) :
    target.incidence.AtomOnLine (deletion.cAtomEquiv atom).1
        (deletion.lineEquiv line) ↔
      source.incidence.AtomOnLine atom.1 line := by
  induction deletion with
  | done _ _ _ => rfl
  | step first rest ih =>
      exact (ih (first.cAtomEquiv atom) (first.lineEquiv line)).trans
        (first.cAtomOnLine_map_iff atom line)

/-- The inverse-reader form pulls an arbitrary terminal C-atom and line
back to the original source, using the exact inverse carrier maps. -/
theorem cAtomOnLine_pullback_iff
    {source target : MoleculeData} (deletion : AllODeletion source target)
    (atom : target.incidence.CAtom) (line : target.incidence.Line) :
    target.incidence.AtomOnLine atom.1 line ↔
      source.incidence.AtomOnLine (deletion.cAtomEquiv.symm atom).1
        (deletion.lineEquiv.symm line) := by
  simpa only [Equiv.apply_symm_apply] using
    deletion.cAtomOnLine_map_iff
      (deletion.cAtomEquiv.symm atom) (deletion.lineEquiv.symm line)

end AllODeletion

end

end Boltzmann.Molecule
