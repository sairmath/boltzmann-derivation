module

public import Boltzmann.Molecule.Definition818ActualTerminalCoordinateChart
public import Mathlib.Logic.Equiv.Sum

/-!
# Literal original star labels of all actual terminal component edges

Formalization of the final-component edge witness required by
Definition 8.12(3) and Remark 8.17, locked arXiv:2408.07818v3, pages 72--74.

The existing actual CutTree and terminalData are unchanged. At a leaf
the carrier map is the existing complete-component starSigmaEquiv. At a
cut it is the actual output original-star equivalence after the literal
sum/sigma partition and the two recursive maps. Every isolated empty edge
and atom-free component remains in the carrier.

The existing terminalMeasurableEquiv reads and reassembles the SAME phase
at the resulting original star label, in every dimension and at every
tuple. No equality of edge forms across a cut is asserted: a bond can
become a free end. Fixed-end origin classification, earlier-rank witnesses,
the singleton-lowest-C printed-bottom identification and all source or
singular-measure assertions remain separate.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualTerminalStarOrigin

open ActualProfileCutTree ActualCutTreeFinalComponentOrder
open ActualComponentCarrierPartition ActualTerminalCoordinateChart
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutOutputVolume

noncomputable section

/-- The exact terminal star-edge partition recovers each original
integrated edge label once, using the actual recursive cut carriers. -/
def terminalStarSigmaEquiv {data : MoleculeData} {wellFormed : data.WellFormed}
    (tree : CutTree data wellFormed) :
    (Σ terminal : TerminalComponent tree,
      Definition73StarEdge (terminalData tree terminal).incidence) ≃
      Definition73StarEdge data.incidence :=
  match tree with
  | .leaf data wellFormed => starSigmaEquiv data wellFormed
  | .cut selection free fixed =>
      (Equiv.sumSigmaDistrib
        (α := TerminalComponent free) (β := TerminalComponent fixed)
        (fun terminal : TerminalComponent free ⊕ TerminalComponent fixed =>
          Definition73StarEdge
            (terminalData (.cut selection free fixed) terminal).incidence)).trans
        ((Equiv.sumCongr (terminalStarSigmaEquiv free)
          (terminalStarSigmaEquiv fixed)).trans
          (generalCutOutputOriginalStarSumEquiv data wellFormed selection))

/-- A leaf uses exactly the existing canonical complete-component map,
including components without atoms. -/
theorem terminalStarSigmaEquiv_leaf (data : MoleculeData)
    (wellFormed : data.WellFormed) :
    terminalStarSigmaEquiv (.leaf data wellFormed) =
      starSigmaEquiv data wellFormed := rfl

section Cut

variable {data : MoleculeData} {wellFormed : data.WellFormed}
  (selection : Finset data.incidence.Atom)
  (free : CutTree (generalCutOutputData data wellFormed selection true)
    (generalCutOutputData_wellFormed data wellFormed selection true))
  (fixed : CutTree (generalCutOutputData data wellFormed selection false)
    (generalCutOutputData_wellFormed data wellFormed selection false))

/-- A free descendant retains its literal child star label, then uses
the actual free-output original-star map of this cut. -/
theorem terminalStarSigmaEquiv_inl (terminal : TerminalComponent free)
    (edge : Definition73StarEdge (terminalData free terminal).incidence) :
    terminalStarSigmaEquiv (.cut selection free fixed) ⟨Sum.inl terminal, edge⟩ =
      generalCutOutputOriginalStarSumEquiv data wellFormed selection
        (Sum.inl (terminalStarSigmaEquiv free ⟨terminal, edge⟩)) := rfl

/-- A fixed descendant's integrated edge is distinct from its supplied
fixed ends; its actual star label uses the fixed-output summand. -/
theorem terminalStarSigmaEquiv_inr (terminal : TerminalComponent fixed)
    (edge : Definition73StarEdge (terminalData fixed terminal).incidence) :
    terminalStarSigmaEquiv (.cut selection free fixed) ⟨Sum.inr terminal, edge⟩ =
      generalCutOutputOriginalStarSumEquiv data wellFormed selection
        (Sum.inr (terminalStarSigmaEquiv fixed ⟨terminal, edge⟩)) := rfl

end Cut

/-- Every actual terminal phase of the EXISTING chart reads the exact
original star edge produced by the literal finite-carrier equivalence. -/
theorem terminalMeasurableEquiv_phase
    {data : MoleculeData} {wellFormed : data.WellFormed}
    (tree : CutTree data wellFormed) (d : ℕ) :
    ∀ (input : Definition73RealAssociatedVariables d data.incidence)
      (terminal : TerminalComponent tree)
      (edge : Definition73StarEdge (terminalData tree terminal).incidence),
      (terminalMeasurableEquiv tree d input terminal).1 edge =
        input.1 (terminalStarSigmaEquiv tree ⟨terminal, edge⟩) := by
  induction tree with
  | leaf data wellFormed =>
      intro input terminal edge
      exact terminalMeasurableEquiv_leaf_phase data wellFormed d input terminal edge
  | @cut data wellFormed selection free fixed ihFree ihFixed =>
      intro input terminal edge
      cases terminal with
      | inl terminal =>
          rw [terminalMeasurableEquiv_inl, terminalStarSigmaEquiv_inl]
          exact (ihFree
            (generalCutOutputRealAssociatedMeasurableEquiv data wellFormed selection d input).1
            terminal edge).trans
            (generalCutOutputRealAssociatedMeasurableEquiv_free_phase
              data wellFormed selection d input
              (terminalStarSigmaEquiv free ⟨terminal, edge⟩))
      | inr terminal =>
          rw [terminalMeasurableEquiv_inr, terminalStarSigmaEquiv_inr]
          exact (ihFixed
            (generalCutOutputRealAssociatedMeasurableEquiv data wellFormed selection d input).2
            terminal edge).trans
            (generalCutOutputRealAssociatedMeasurableEquiv_fixed_phase
              data wellFormed selection d input
              (terminalStarSigmaEquiv fixed ⟨terminal, edge⟩))

/-- Reassembly of ANY complete terminal tuple restores the original
star phase from that same literal terminal edge, with all clocks retained. -/
theorem terminalMeasurableEquiv_symm_phase
    {data : MoleculeData} {wellFormed : data.WellFormed}
    (tree : CutTree data wellFormed) (d : ℕ)
    (inputs : (terminal : TerminalComponent tree) →
      Definition73RealAssociatedVariables d (terminalData tree terminal).incidence)
    (terminal : TerminalComponent tree)
    (edge : Definition73StarEdge (terminalData tree terminal).incidence) :
    ((terminalMeasurableEquiv tree d).symm inputs).1
        (terminalStarSigmaEquiv tree ⟨terminal, edge⟩) =
      (inputs terminal).1 edge := by
  have forward := terminalMeasurableEquiv_phase tree d
    ((terminalMeasurableEquiv tree d).symm inputs) terminal edge
  have same := congrArg (fun output => (output terminal).1 edge)
    ((terminalMeasurableEquiv tree d).apply_symm_apply inputs)
  exact forward.symm.trans same

end

end Boltzmann.Molecule.ActualTerminalStarOrigin
