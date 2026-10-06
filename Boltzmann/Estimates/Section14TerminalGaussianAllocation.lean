module

public import Boltzmann.Estimates.Section14TerminalInputGaussian
public import Boltzmann.Molecule.ActualThreeOriginalAtomReadback

/-!
# The original Gaussian budget on the complete actual terminal word

The signed end energy is bottom-end energy minus supplied fixed-end
energy. It is star energy minus the actual outgoing energy at every atom.
The original star partition and the original ordered outgoing-pair
readback therefore transport it through BOTH actual cut children and all
complete components. Copied fixed parameters are accounted for once.

The actual single-root physical input then receives these terminal
Gaussian factors directly from (14.29), with all other original factors
retained. This is pointwise Gaussian allocation at actual contacts;
native source identification and weighted native integrations remain.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Section14TerminalGaussianAllocation
open Classical Kinetic
open ActualProfileCutTree ActualCutTreeFinalComponentOrder ActualTerminalLocalLaws
open ActualTerminalCoordinateChart ActualCutTreeRegularContact
open ActualComponentCarrierPartition ActualTerminalAtomPartition ActualThreeOriginalAtomReadback
open MoleculeData.GeneralCutComponents MoleculeData.GeneralCutOutputVolume
open scoped BigOperators ENNReal
noncomputable section

private def potential {M : RawIncidence} {d : ℕ}
    (p : M.Definition73AtomBranchPresentationFamily)
    (state : Definition73AllEdgeRealAssociatedVariables d M) : ℝ :=
  (∑ edge : Definition73StarEdge M, ‖(state.1 edge.1).2‖ ^ 2) -
    ∑ atom : M.Atom, (
      ‖((p atom).outgoingPhasePair state.1).1.2‖ ^ 2 +
        ‖((p atom).outgoingPhasePair state.1).2.2‖ ^ 2)

private theorem potential_eq_ends {M : RawIncidence} {d : ℕ}
    (path : M.LinePathWellFormed) (p : M.Definition73AtomBranchPresentationFamily)
    (state : Definition73AllEdgeRealAssociatedVariables d M) :
    potential p state = (∑ edge ∈ M.bottomEndEdges, ‖(state.1 edge).2‖ ^ 2) -
      ∑ edge ∈ M.fixedEndEdges, ‖(state.1 edge).2‖ ^ 2 := by
  let energy := fun edge : M.Edge => ‖(state.1 edge).2‖ ^ 2
  letI : Fintype M.BottomEnd := Finset.fintypeCoeSort M.bottomEndEdges
  have reindex := (RawIncidence.definition73EdgeEquivBottomEndSumTopSlots path p).sum_comp energy
  have bottomSum : (∑ edge : M.BottomEnd, energy edge.1) =
      ∑ edge ∈ M.bottomEndEdges, energy edge := Finset.sum_coe_sort _ _
  have outgoing : (∑ edge : M.Edge, energy edge) =
      (∑ edge ∈ M.bottomEndEdges, energy edge) +
        ∑ atom : M.Atom, (energy ((p atom).topEdgeAtSlot 0) +
          energy ((p atom).topEdgeAtSlot 1)) := by
    simpa only [Fintype.sum_sum_type, Fintype.sum_prod_type,
      RawIncidence.definition73EdgeEquivBottomEndSumTopSlots_apply_inl,
      RawIncidence.definition73EdgeEquivBottomEndSumTopSlots_apply_inr,
      Fin.sum_univ_two, bottomSum] using reindex.symm
  have partition := Finset.sum_union (disjoint_starEdges_fixedEndEdges M) (f := energy)
  rw [starEdges_union_fixedEndEdges] at partition
  have starSum : (∑ edge : Definition73StarEdge M, energy edge.1) =
      ∑ edge ∈ M.starEdges, energy edge := Finset.sum_coe_sort _ _
  change (∑ edge : M.Edge, energy edge) = _ at partition
  dsimp only [potential, RawIncidence.Definition73AtomBranchPresentation.outgoingPhasePair]
  change (∑ edge : Definition73StarEdge M, energy edge.1) -
    (∑ atom : M.Atom, (energy ((p atom).topEdgeAtSlot 0) + energy ((p atom).topEdgeAtSlot 1))) = _
  rw [starSum]
  dsimp only [energy] at *
  linarith

private theorem terminal_star_energy
    {data : MoleculeData} {wf : data.WellFormed} (tree : CutTree data wf) (d : ℕ) :
    ∀ input : Definition73RealAssociatedVariables d data.incidence,
      (∑ terminal : TerminalComponent tree,
        ∑ edge : Definition73StarEdge (terminalData tree terminal).incidence,
          ‖((terminalMeasurableEquiv tree d input terminal).1 edge).2‖ ^ 2) =
        ∑ edge : Definition73StarEdge data.incidence, ‖(input.1 edge).2‖ ^ 2 := by
  induction tree with
  | leaf data wf =>
      intro input
      have reindex := (starSigmaEquiv data wf).sum_comp
        (fun edge => ‖(input.1 edge).2‖ ^ 2)
      calc
        _ = ∑ component : data.incidence.MoleculeComponent,
            ∑ edge : Definition73StarEdge (componentRestrictionData data wf {component}).incidence,
              ‖(input.1 (starSigmaEquiv data wf ⟨component, edge⟩)).2‖ ^ 2 := by
          apply Finset.sum_congr
          · exact congrArg
              (fun enumeration : Fintype data.incidence.MoleculeComponent =>
                @Finset.univ data.incidence.MoleculeComponent enumeration)
              (Subsingleton.elim _ _)
          · intro component _
            apply Finset.sum_congr
            · exact congrArg
                (fun enumeration : Fintype (Definition73StarEdge
                    (componentRestrictionData data wf {component}).incidence) =>
                  @Finset.univ _ enumeration) (Subsingleton.elim _ _)
            · intro edge _
              rw [terminalMeasurableEquiv_leaf_phase]
        _ = _ := by simpa only [Fintype.sum_sigma] using reindex
  | @cut data wf selection free fixed ihFree ihFixed =>
      intro input
      calc
        _ = ∑ terminal : TerminalComponent free ⊕ TerminalComponent fixed,
            ∑ edge : Definition73StarEdge (terminalData (.cut selection free fixed) terminal).incidence,
              ‖((terminalMeasurableEquiv (.cut selection free fixed) d input terminal).1 edge).2‖ ^ 2 := by
          apply Finset.sum_congr
          · exact congrArg
              (fun enumeration : Fintype (TerminalComponent free ⊕ TerminalComponent fixed) =>
                @Finset.univ _ enumeration) (Subsingleton.elim _ _)
          · intro terminal _
            rfl
        _ = (∑ terminal : TerminalComponent free,
            ∑ edge : Definition73StarEdge (terminalData free terminal).incidence,
              ‖((terminalMeasurableEquiv free d
                (generalCutOutputRealAssociatedMeasurableEquiv data wf selection d input).1 terminal).1 edge).2‖ ^ 2) +
            (∑ terminal : TerminalComponent fixed,
              ∑ edge : Definition73StarEdge (terminalData fixed terminal).incidence,
                ‖((terminalMeasurableEquiv fixed d
                  (generalCutOutputRealAssociatedMeasurableEquiv data wf selection d input).2 terminal).1 edge).2‖ ^ 2) := by
          rw [Fintype.sum_sum_type]
          apply congrArg₂ (fun left right : ℝ => left + right)
          · apply Finset.sum_congr rfl
            intro terminal _
            apply Finset.sum_congr
            · exact congrArg
                (fun enumeration : Fintype (Definition73StarEdge (terminalData free terminal).incidence) =>
                  @Finset.univ _ enumeration) (Subsingleton.elim _ _)
            · intro edge _
              rfl
          · apply Finset.sum_congr rfl
            intro terminal _
            apply Finset.sum_congr
            · exact congrArg
                (fun enumeration : Fintype (Definition73StarEdge (terminalData fixed terminal).incidence) =>
                  @Finset.univ _ enumeration) (Subsingleton.elim _ _)
            · intro edge _
              rfl
        _ = _ := by
          rw [ihFree, ihFixed]
          have reindex := (generalCutOutputOriginalStarSumEquiv data wf selection).sum_comp
            (fun edge => ‖(input.1 edge).2‖ ^ 2)
          simpa only [Fintype.sum_sum_type, generalCutOutputRealAssociatedMeasurableEquiv_free_phase,
            generalCutOutputRealAssociatedMeasurableEquiv_fixed_phase] using reindex

/-- The complete actual terminal Gaussian product retains exactly the
original signed end budget at EVERY supplied copied boundary tuple. -/
theorem terminal_endGaussian_product
    {data : MoleculeData} {wf : data.WellFormed} (tree : CutTree data wf) (d : ℕ)
    (p : data.incidence.Definition73AtomBranchPresentationFamily) (epsilon gamma : ℝ)
    (fixed : Definition73FixedPhaseConfiguration d data.incidence)
    (input : Definition73RealAssociatedVariables d data.incidence)
    (contacts : ∀ (terminal : TerminalComponent tree) (atom : (terminalData tree terminal).incidence.Atom),
      terminalState tree d fixed input terminal ∈
        (terminalPresentations tree p terminal atom).definition73RegularContactStateSet epsilon) :
    (∏ terminal : TerminalComponent tree,
      Real.exp (-gamma * ((∑ edge ∈ (terminalData tree terminal).incidence.bottomEndEdges,
        ‖((terminalState tree d fixed input terminal).1 edge).2‖ ^ 2) -
          ∑ edge ∈ (terminalData tree terminal).incidence.fixedEndEdges,
            ‖((terminalState tree d fixed input terminal).1 edge).2‖ ^ 2))) =
      Real.exp (-gamma * ((∑ edge ∈ data.incidence.bottomEndEdges,
        ‖(definition73GlueFixedPhase d data.incidence fixed input.1 edge).2‖ ^ 2) -
          ∑ edge ∈ data.incidence.fixedEndEdges,
            ‖(definition73GlueFixedPhase d data.incidence fixed input.1 edge).2‖ ^ 2)) := by
  let original : Definition73AllEdgeRealAssociatedVariables d data.incidence :=
    (definition73GlueFixedPhase d data.incidence fixed input.1, input.2)
  have regular := (HardSphere.q1217_actual_terminal_contact_iff tree d p epsilon fixed input).mpr contacts
  have star := terminal_star_energy tree d input
  have outgoing : (∑ terminal : TerminalComponent tree,
      ∑ atom : (terminalData tree terminal).incidence.Atom,
        (‖((terminalPresentations tree p terminal atom).outgoingPhasePair
          (terminalState tree d fixed input terminal).1).1.2‖ ^ 2 +
          ‖((terminalPresentations tree p terminal atom).outgoingPhasePair
            (terminalState tree d fixed input terminal).1).2.2‖ ^ 2)) =
      ∑ atom : data.incidence.Atom,
        (‖((p atom).outgoingPhasePair original.1).1.2‖ ^ 2 +
          ‖((p atom).outgoingPhasePair original.1).2.2‖ ^ 2) := by
    calc
      _ = ∑ terminal : TerminalComponent tree,
          ∑ atom : (terminalData tree terminal).incidence.Atom,
            (‖((p (terminalAtomSigmaEquiv tree ⟨terminal, atom⟩)).outgoingPhasePair original.1).1.2‖ ^ 2 +
              ‖((p (terminalAtomSigmaEquiv tree ⟨terminal, atom⟩)).outgoingPhasePair original.1).2.2‖ ^ 2) := by
        apply Finset.sum_congr rfl
        intro terminal _
        apply Finset.sum_congr rfl
        intro atom _
        rw [(terminal_atom_readback_of_regular tree d p epsilon fixed input regular terminal atom).2.2.2]
      _ = _ := by
        simpa only [Fintype.sum_sigma] using (terminalAtomSigmaEquiv tree).sum_comp
          (fun atom => ‖((p atom).outgoingPhasePair original.1).1.2‖ ^ 2 +
            ‖((p atom).outgoingPhasePair original.1).2.2‖ ^ 2)
  have total : (∑ terminal : TerminalComponent tree,
      potential (terminalPresentations tree p terminal) (terminalState tree d fixed input terminal)) =
        potential p original := by
    simp only [potential, Finset.sum_sub_distrib]
    rw [outgoing]
    have terminalStar : (∑ terminal : TerminalComponent tree,
        ∑ edge : Definition73StarEdge (terminalData tree terminal).incidence,
          ‖((terminalState tree d fixed input terminal).1 edge.1).2‖ ^ 2) =
        ∑ edge : Definition73StarEdge data.incidence, ‖(original.1 edge.1).2‖ ^ 2 := by
      simpa only [terminalState, definition73GlueFixedPhase_apply_star, original] using star
    rw [terminalStar]
  simp_rw [← potential_eq_ends (terminalWellFormed tree _).linePathWellFormed
    (terminalPresentations tree p _) (terminalState tree d fixed input _)]
  rw [← Real.exp_sum, ← Finset.mul_sum, total, potential_eq_ends wf.linePathWellFormed p original]

end
end Boltzmann.Molecule.Section14TerminalGaussianAllocation
