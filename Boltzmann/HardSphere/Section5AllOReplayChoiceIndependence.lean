module

public import Boltzmann.HardSphere.Section5CausalReplayAtomLineTransport
public import Boltzmann.Molecule.ODeletionAtomLineTransport

/-!
# Selected AllO replay is independent of the actual deletion sequence

The two complete deletion sequences have the same oriented C-skeleton and
the same original particle lines. These proved carrier facts determine the
causal replay, including empty lines. No full molecular normal-form or
terminal-diamond assumption is needed, and no fixed end is changed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.AllODeletion
open Classical MeasureTheory Boltzmann.HardSphere
open scoped NNReal
noncomputable section

private theorem parent_of_edge_side_correspondence
    {S T : RawIncidence} (atoms : S.Atom ≃ T.Atom) (edges : S.Edge ≃ T.Edge)
    (path : T.LinePathWellFormed)
    (incidence : ∀ edge atom side,
      T.EdgeAtAtomOnSide (atoms atom) side (edges edge) ↔ S.EdgeAtAtomOnSide atom side edge)
    {parent child : S.Atom} (relation : S.Parent parent child) :
    T.Parent (atoms parent) (atoms child) := by
  obtain ⟨edge, _form, bottom, top⟩ := relation
  have bottom' := (incidence edge parent .bottom).mpr bottom
  have top' := (incidence edge child .top).mpr top
  exact ⟨edges edge, path.edgeForm_eq_bond_of_bottom_top_incidence bottom' top', bottom', top'⟩

private theorem terminal_parent_iff
    {source firstTarget secondTarget : MoleculeData}
    (first : AllODeletion source firstTarget) (second : AllODeletion source secondTarget)
    (parent child : firstTarget.incidence.Atom) :
    secondTarget.incidence.Parent (terminalAtomEquiv first second parent)
        (terminalAtomEquiv first second child) ↔ firstTarget.incidence.Parent parent child := by
  let atoms := terminalAtomEquiv first second
  let edges := terminalEdgeEquiv first second
  constructor
  · intro relation
    have inverse (edge : secondTarget.incidence.Edge) (atom : secondTarget.incidence.Atom)
        (side : Side) : firstTarget.incidence.EdgeAtAtomOnSide (atoms.symm atom) side
          (edges.symm edge) ↔ secondTarget.incidence.EdgeAtAtomOnSide atom side edge := by
      simpa only [atoms, edges, Equiv.apply_symm_apply] using
        (terminalEdgeAtAtomOnSide_iff first second (edges.symm edge) (atoms.symm atom) side).symm
    have back := parent_of_edge_side_correspondence atoms.symm edges.symm
      first.target_wellFormed.linePathWellFormed inverse relation
    simpa only [atoms, Equiv.symm_apply_apply] using back
  · exact parent_of_edge_side_correspondence atoms edges
      second.target_wellFormed.linePathWellFormed (terminalEdgeAtAtomOnSide_iff first second)

private theorem terminal_atomOnLine_iff
    {source firstTarget secondTarget : MoleculeData}
    (first : AllODeletion source firstTarget) (second : AllODeletion source secondTarget)
    (atom : firstTarget.incidence.Atom) (line : firstTarget.incidence.Line) :
    secondTarget.incidence.AtomOnLine (terminalAtomEquiv first second atom)
        ((first.lineEquiv.symm.trans second.lineEquiv) line) ↔
      firstTarget.incidence.AtomOnLine atom line := by
  let cAtom : firstTarget.incidence.CAtom := first.target_isCMolecule.cAtomEquivAtom.symm atom
  have move := second.cAtomOnLine_map_iff (first.cAtomEquiv.symm cAtom)
    (first.lineEquiv.symm line)
  exact move.trans (first.cAtomOnLine_pullback_iff cAtom line).symm

/-- For two genuine complete O-deletion sequences from the same original
mixed molecule, the selected C-target flows agree through the actual
original-line particle map on one initial-volume conull set before all
times. This includes original and terminal empty particle lines. -/
theorem ae_selectedReplay_independent_of_allODeletion
    {source firstTarget secondTarget : MoleculeData} {d : ℕ} {epsilon : ℝ}
    (first : AllODeletion source firstTarget) (second : AllODeletion source secondTarget)
    (firstLabels : NormalizedLineLabeling firstTarget.incidence)
    (secondLabels : NormalizedLineLabeling secondTarget.incidence)
    (hd : 2 ≤ d) (positive : 0 < epsilon) :
    let particles := firstLabels.symm.trans
      ((first.lineEquiv.symm.trans second.lineEquiv).trans secondLabels)
    ∀ᵐ initial : Configuration d secondTarget.incidence.lineCount ∂volume,
      ∀ time : ℝ≥0, ∀ particle : Fin firstTarget.incidence.lineCount,
        (alexanderModifiedDynamicsRegularRealization hd positive
          (section5CausalReplayGoverning firstLabels)).trajectory
            (fun p => initial (particles p)) time particle =
          (alexanderModifiedDynamicsRegularRealization hd positive
            (section5CausalReplayGoverning secondLabels)).trajectory initial time (particles particle) := by
  let lines := first.lineEquiv.symm.trans second.lineEquiv
  let particles := firstLabels.symm.trans (lines.trans secondLabels)
  exact Section5AtomLineTransport.ae_selectedReplay_of_atomLineCorrespondence
    (terminalAtomEquiv first second) lines
    (fun atom => (second.target_isCMolecule _).trans (first.target_isCMolecule atom).symm)
    (terminal_parent_iff first second) (terminal_atomOnLine_iff first second)
    first.target_wellFormed.linePathWellFormed second.target_wellFormed.linePathWellFormed
    firstLabels secondLabels particles (fun line => by
      simp only [particles, Equiv.trans_apply, Equiv.symm_apply_apply]) hd positive

end
end Boltzmann.Molecule.AllODeletion
