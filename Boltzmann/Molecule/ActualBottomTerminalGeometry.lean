module

public import Boltzmann.Molecule.SmallBottomCutStep
public import Boltzmann.Molecule.SoleComponentBottomSource
public import Boltzmann.Molecule.ActualSingleFixedComponentPresentation
public import Boltzmann.Molecule.Definition818ActualCutTreeFinalComponentOrder
public import Boltzmann.Molecule.Definition73EdgeOutputDecomposition

/-!
# Bottom-fixed geometry at the actual terminal components

The existing CutTree supplies every terminal as an actual complete component
of its literal leaf. Smallness and noEmpty descend through the actual child
carriers. The proved EMPTY/TOTAL bottom orientation step and the actual
sole-component restriction then give bottom-only fixed ends at each terminal.

For a terminal satisfying the literal whole-{3} condition, the production
component presentation provider derives its atom count and a genuine family.
Its canonical schedule is EXACTLY the parent-acyclic schedule used by the
retained terminal local law. Bottom-only fixed ends exclude the provider's
top-anchored alternative, so fixed ends are precisely bottom slot0 and the
complete bottom carrier is the two displayed bottom slots.

The chosen family is not assumed to equal the inherited family. This module
proves only actual terminal geometry; presentation covariance and local
angular source substitution are separate consumers. No source, matching,
all-C, fullness, positivity, or additional shape premise is introduced.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualBottomTerminalGeometry

open Classical
open ActualProfileCutTree ActualCutTreeFinalComponentOrder
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open SmallCutGeometry ActualEmptyCutCollapse

noncomputable section

/-- Every fixed edge of every ACTUAL terminal remains bottom. The child and
component orientation facts are proved internally from the original ones. -/
theorem terminal_fixedEndsAreBottom
    {data : MoleculeData} {wf : data.WellFormed}
    (tree : CutTree data wf) :
    ∀ (_small : data.incidence.atomCount ≤ 1)
      (_noEmpty : ∀ edge : data.incidence.Edge, data.incidence.edgeForm edge ≠ .emptyEnd)
      (_fixedAreBottom : ∀ edge : data.incidence.Edge,
        edge ∈ data.incidence.fixedEndEdges → data.incidence.IsBottomEnd edge)
      (terminal : TerminalComponent tree)
      (edge : (terminalData tree terminal).incidence.Edge),
      edge ∈ (terminalData tree terminal).incidence.fixedEndEdges →
        (terminalData tree terminal).incidence.IsBottomEnd edge := by
  induction tree with
  | leaf data wf =>
      intro small noEmpty fixedAreBottom component
      exact SoleComponentBottomSource.soleComponent_fixedEndsAreBottom
        data wf small noEmpty component fixedAreBottom
  | @cut data wf selection free fixed ihFree ihFixed =>
      intro small noEmpty fixedAreBottom terminal
      cases terminal with
      | inl terminal =>
          exact ihFree ((output_atomCount_le data wf selection true).trans small)
            (generalCutOutput_noEmpty data wf noEmpty selection true)
            (SmallBottomCutStep.output_fixedEndsAreBottom
              data wf small noEmpty fixedAreBottom selection true) terminal
      | inr terminal =>
          exact ihFixed ((output_atomCount_le data wf selection false).trans small)
            (generalCutOutput_noEmpty data wf noEmpty selection false)
            (SmallBottomCutStep.output_fixedEndsAreBottom
              data wf small noEmpty fixedAreBottom selection false) terminal

/-- Apply the EXISTING component provider at the literal leaf and retain
the entire chosen family on the canonical terminal schedule. -/
private theorem terminal_single_fixed_family
    {data : MoleculeData} {wf : data.WellFormed}
    (tree : CutTree data wf) :
    ∀ (terminal : TerminalComponent tree),
      (terminalData tree terminal).incidence.PieceIsThree Finset.univ Finset.univ →
      ∃ one : (terminalData tree terminal).incidence.atomCount = 1,
        let atom := (terminalWellFormed tree terminal).parentAcyclic.definition73AtomLinearization.atomAt
          (Fin.cast one.symm (0 : Fin 1))
        ∃ chosen : (terminalData tree terminal).incidence.Definition73AtomBranchPresentationFamily,
          ((∀ edge : (terminalData tree terminal).incidence.Edge,
            edge ∈ (terminalData tree terminal).incidence.fixedEndEdges ↔
              edge = (chosen atom).topEdgeAtSlot 0) ∨
           (∀ edge : (terminalData tree terminal).incidence.Edge,
            edge ∈ (terminalData tree terminal).incidence.fixedEndEdges ↔
              edge = (chosen atom).bottomEdgeAtSlot 0)) ∧
          (∀ edge : (terminalData tree terminal).incidence.Edge,
            (terminalData tree terminal).incidence.IsBottomEnd edge ↔
              edge = (chosen atom).bottomEdgeAtSlot 0 ∨
                edge = (chosen atom).bottomEdgeAtSlot 1) := by
  induction tree with
  | leaf data wf =>
      intro component shape
      let schedule :=
        (terminalWellFormed (.leaf data wf) component).parentAcyclic.definition73AtomLinearization
      obtain ⟨one, _port, chosen, _atAtom, _form, _unique, sides, bottom, _top⟩ :=
        ActualSingleFixedComponentPresentation.exists_original_single_fixed_family_and_carriers
          data wf component schedule shape
      refine ⟨one, chosen, ?_, bottom⟩
      rcases sides with ⟨_side, _anchor, fixed⟩ | ⟨_side, _anchor, fixed⟩
      · exact Or.inl fixed
      · exact Or.inr fixed
  | @cut data wf selection free fixed ihFree ihFixed =>
      intro terminal
      cases terminal with
      | inl terminal => exact ihFree terminal
      | inr terminal => exact ihFixed terminal

/-- Literal selected whole-{3} terminal geometry supplies a genuine family
anchored on its original bottom side. The atom is the sole atom of the SAME
canonical schedule used by retainedTerminalLocalKernel; no inherited-family
anchoring or equality with the chosen family is assumed. -/
theorem exists_terminal_bottom_anchored_family
    {data : MoleculeData} {wf : data.WellFormed}
    (tree : CutTree data wf)
    (small : data.incidence.atomCount ≤ 1)
    (noEmpty : ∀ edge : data.incidence.Edge, data.incidence.edgeForm edge ≠ .emptyEnd)
    (fixedAreBottom : ∀ edge : data.incidence.Edge,
      edge ∈ data.incidence.fixedEndEdges → data.incidence.IsBottomEnd edge)
    (terminal : TerminalComponent tree)
    (shape : (terminalData tree terminal).incidence.PieceIsThree Finset.univ Finset.univ) :
    ∃ one : (terminalData tree terminal).incidence.atomCount = 1,
      let atom := (terminalWellFormed tree terminal).parentAcyclic.definition73AtomLinearization.atomAt
        (Fin.cast one.symm (0 : Fin 1))
      ∃ chosen : (terminalData tree terminal).incidence.Definition73AtomBranchPresentationFamily,
        (∀ edge : (terminalData tree terminal).incidence.Edge,
          (terminalData tree terminal).incidence.IsBottomEnd edge ↔
            edge = (chosen atom).bottomEdgeAtSlot 0 ∨
              edge = (chosen atom).bottomEdgeAtSlot 1) ∧
        (∀ edge : (terminalData tree terminal).incidence.Edge,
          edge ∈ (terminalData tree terminal).incidence.fixedEndEdges ↔
            edge = (chosen atom).bottomEdgeAtSlot 0) := by
  obtain ⟨one, chosen, sides, bottom⟩ := terminal_single_fixed_family tree terminal shape
  let atom := (terminalWellFormed tree terminal).parentAcyclic.definition73AtomLinearization.atomAt
    (Fin.cast one.symm (0 : Fin 1))
  refine ⟨one, chosen, bottom, ?_⟩
  rcases sides with fixedTop | fixedBottom
  · have bottomAtTop : (terminalData tree terminal).incidence.IsBottomEnd
        ((chosen atom).topEdgeAtSlot 0) :=
      terminal_fixedEndsAreBottom tree small noEmpty fixedAreBottom terminal _
        ((fixedTop _).mpr rfl)
    exact False.elim ((chosen atom).not_isBottomEnd_topEdgeAtSlot
      (terminalWellFormed tree terminal).linePathWellFormed 0 bottomAtTop)
  · exact fixedBottom

end

end Boltzmann.Molecule.ActualBottomTerminalGeometry
