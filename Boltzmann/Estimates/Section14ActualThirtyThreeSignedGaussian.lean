module

public import Boltzmann.Estimates.Section14ActualThirtyThreeNormalBound
public import Boltzmann.Estimates.Section14FixedBottomGaussian
public import Boltzmann.Molecule.Definition93IncomingOMixedTopChart
public import Boltzmann.Molecule.Definition93OutgoingOMixedBottomChart
public import Boltzmann.Molecule.Definition73RegularPresentationInvariance

/-!
# The actual regular 33A original Gaussian needs no fixed-bottom payment

The four original fixed-side branches have nonnegative signed end energy
on genuine contact. In the opposed mixed branch regularity forces an O
atom and its serial law cancels the fixed end. Actual terminal geometry
supplies the anchored presentation and no-empty condition internally.
Consumer: the original undamped 33A factor in (14.28)/Proposition 6.1.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.Molecule.Section14ActualThirtyThreeSignedGaussian
open Classical MeasureTheory HardSphere
open ActualProfileCutTree ActualCutTreeFinalComponentOrder ActualTerminalLocalLaws
open scoped BigOperators
noncomputable section

private def swapPresentation {M : RawIncidence} {atom : M.Atom}
    (p : M.Definition73AtomBranchPresentation atom) :
    M.Definition73AtomBranchPresentation atom where
  bottomFirst := p.bottomSecond
  bottomSecond := p.bottomFirst
  topFirst := p.topSecond
  topSecond := p.topFirst
  bottomFirst_mem := p.bottomSecond_mem
  bottomSecond_mem := p.bottomFirst_mem
  topFirst_mem := p.topSecond_mem
  topSecond_mem := p.topFirst_mem
  bottomFirst_ne_second := Ne.symm p.bottomFirst_ne_second
  topFirst_ne_second := Ne.symm p.topFirst_ne_second
  first_serial := p.second_serial
  second_serial := p.first_serial
  bottom_exhaustive port member := (p.bottom_exhaustive port member).symm
  top_exhaustive port member := (p.top_exhaustive port member).symm

private theorem bottom_edges_ne {M : RawIncidence} (path : M.LinePathWellFormed)
    (p : M.Definition73AtomBranchPresentationFamily) {F G : M.Atom} (different : F ≠ G)
    (i j : Fin 2) : (p F).bottomEdgeAtSlot i ≠ (p G).bottomEdgeAtSlot j := by
  intro same
  have first := (M.mem_bottomPortsAt F _).mp ((p F).bottomPortAtSlot_mem i)
  have second := (M.mem_bottomPortsAt G _).mp ((p G).bottomPortAtSlot_mem j)
  have ports := path.eq_port_of_same_edge_on_side same first.2 second.2
  exact different (first.1.symm.trans ((congrArg M.portAtom ports).trans second.1))

private theorem top_three_sum (data : MoleculeData) (wf : data.WellFormed)
    (F G : data.incidence.Atom) (different : F ≠ G)
    (exhaustive : ∀ atom : data.incidence.Atom, atom = F ∨ atom = G)
    (p : data.incidence.Definition73AtomBranchPresentationFamily)
    (bond : data.incidence.Edge) (bondForm : data.incidence.edgeForm bond = .bond)
    (uniqueBond : ∀ edge, data.incidence.edgeForm edge = .bond → edge = bond)
    (secondBond : (p G).topEdgeAtSlot 0 = bond)
    (noEmpty : ∀ edge, data.incidence.edgeForm edge ≠ .emptyEnd)
    (E : data.incidence.Edge → ℝ) :
    (∑ edge ∈ data.incidence.topEndEdges, E edge) =
      E ((p F).topEdgeAtSlot 0) + E ((p F).topEdgeAtSlot 1) + E ((p G).topEdgeAtSlot 1) := by
  have shape : data.incidence.topEndEdges =
      {(p F).topEdgeAtSlot 0, (p F).topEdgeAtSlot 1, (p G).topEdgeAtSlot 1} := by
    ext edge
    simpa only [data.incidence.mem_topEndEdges, RawIncidence.IsTopEnd,
      Finset.mem_insert, Finset.mem_singleton] using
      IncomingOMixedTopChart.top_end_iff data wf F G different exhaustive p bond
        bondForm uniqueBond secondBond noEmpty edge
  have first_second : (p F).topEdgeAtSlot 0 ≠ (p F).topEdgeAtSlot 1 := by
    intro same
    exact (by decide : (0 : Fin 2) ≠ 1) ((p F).topEdgeAtSlot_injective wf.linePathWellFormed same)
  have first_last : (p F).topEdgeAtSlot 0 ≠ (p G).topEdgeAtSlot 1 := by
    intro same
    have owners : (F, (0 : Fin 2)) = (G, (1 : Fin 2)) :=
      RawIncidence.definition73TopEdgeAtSlot_injective wf.linePathWellFormed p same
    exact different (congrArg Prod.fst owners)
  have second_last : (p F).topEdgeAtSlot 1 ≠ (p G).topEdgeAtSlot 1 := by
    intro same
    have owners : (F, (1 : Fin 2)) = (G, (1 : Fin 2)) :=
      RawIncidence.definition73TopEdgeAtSlot_injective wf.linePathWellFormed p same
    exact different (congrArg Prod.fst owners)
  have firstNot : (p F).topEdgeAtSlot 0 ∉ ({(p F).topEdgeAtSlot 1, (p G).topEdgeAtSlot 1} : Finset data.incidence.Edge) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨first_second, first_last⟩
  rw [shape, Finset.sum_insert firstNot, Finset.sum_pair second_last]
  ring

private theorem bottom_three_sum (data : MoleculeData) (wf : data.WellFormed)
    (F G : data.incidence.Atom) (different : F ≠ G)
    (exhaustive : ∀ atom : data.incidence.Atom, atom = F ∨ atom = G)
    (p : data.incidence.Definition73AtomBranchPresentationFamily)
    (bond : data.incidence.Edge) (bondForm : data.incidence.edgeForm bond = .bond)
    (uniqueBond : ∀ edge, data.incidence.edgeForm edge = .bond → edge = bond)
    (firstBond : (p F).bottomEdgeAtSlot 1 = bond)
    (noEmpty : ∀ edge, data.incidence.edgeForm edge ≠ .emptyEnd)
    (E : data.incidence.Edge → ℝ) :
    (∑ edge ∈ data.incidence.bottomEndEdges, E edge) =
      E ((p F).bottomEdgeAtSlot 0) + E ((p G).bottomEdgeAtSlot 0) + E ((p G).bottomEdgeAtSlot 1) := by
  let swapped := fun atom => swapPresentation (p atom)
  have shape : data.incidence.bottomEndEdges =
      {(p F).bottomEdgeAtSlot 0, (p G).bottomEdgeAtSlot 0, (p G).bottomEdgeAtSlot 1} := by
    ext edge
    have classification := OutgoingOMixedBottomChart.bottom_end_iff data wf G F different.symm
      (fun atom => (exhaustive atom).symm) swapped bond bondForm uniqueBond firstBond noEmpty edge
    change data.incidence.IsBottomEnd edge ↔ edge = (p G).bottomEdgeAtSlot 1 ∨
      edge = (p G).bottomEdgeAtSlot 0 ∨ edge = (p F).bottomEdgeAtSlot 0 at classification
    have reordered : data.incidence.IsBottomEnd edge ↔
        edge = (p F).bottomEdgeAtSlot 0 ∨ edge = (p G).bottomEdgeAtSlot 0 ∨ edge = (p G).bottomEdgeAtSlot 1 :=
      classification.trans (by tauto)
    simpa only [data.incidence.mem_bottomEndEdges, RawIncidence.IsBottomEnd,
      Finset.mem_insert, Finset.mem_singleton] using reordered
  have lastDifferent : (p G).bottomEdgeAtSlot 0 ≠ (p G).bottomEdgeAtSlot 1 := by
    intro same
    exact (by decide : (0 : Fin 2) ≠ 1) ((p G).bottomEdgeAtSlot_injective wf.linePathWellFormed same)
  have firstNot : (p F).bottomEdgeAtSlot 0 ∉ ({(p G).bottomEdgeAtSlot 0, (p G).bottomEdgeAtSlot 1} : Finset data.incidence.Edge) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨bottom_edges_ne wf.linePathWellFormed p different 0 0,
      bottom_edges_ne wf.linePathWellFormed p different 0 1⟩
  rw [shape, Finset.sum_insert firstNot, Finset.sum_pair lastDifferent]
  ring

private theorem fixed_side_end {M : RawIncidence} {atom : M.Atom}
    (p : M.Definition73AtomBranchPresentation atom) (side : Side) (slot : Fin 2)
    (fixed : M.edgeForm (if side = .bottom then p.bottomEdgeAtSlot slot else p.topEdgeAtSlot slot) =
      .nonemptyEnd .fixed) :
    (if side = .bottom then p.bottomEdgeAtSlot slot else p.topEdgeAtSlot slot) ∈
      (if side = .bottom then M.bottomEndEdges else M.topEndEdges) := by
  cases side with
  | bottom =>
      exact (M.mem_bottomEndEdges _).mpr
        ⟨(M.mem_endEdges _).mpr (Or.inr (Or.inl fixed)), Or.inr ⟨p.bottomPortAtSlot slot,
          (M.mem_portsOfEdge _ _).mpr rfl, ((M.mem_bottomPortsAt atom _).mp (p.bottomPortAtSlot_mem slot)).2⟩⟩
  | top =>
      exact (M.mem_topEndEdges _).mpr
        ⟨(M.mem_endEdges _).mpr (Or.inr (Or.inl fixed)), Or.inr ⟨p.topPortAtSlot slot,
          (M.mem_portsOfEdge _ _).mpr rfl, ((M.mem_topPortsAt atom _).mp (p.topPortAtSlot_mem slot)).2⟩⟩

private theorem top_slot_zero (data : MoleculeData) (wf : data.WellFormed)
    (regular : data.incidence.IsRegular) (G : data.incidence.Atom)
    (kind : data.incidence.atomKind G = .O)
    (p : data.incidence.Definition73AtomBranchPresentation G)
    (fixed : data.incidence.edgeForm (p.bottomEdgeAtSlot 1) = .nonemptyEnd .fixed)
    (j : Fin 2) (bond : data.incidence.edgeForm (p.topEdgeAtSlot j) = .bond) : j = 0 := by
  let swapped := swapPresentation p
  let other : Fin 2 := if j = 0 then 1 else 0
  have otherBond : data.incidence.edgeForm (swapped.topEdgeAtSlot other) = .bond := by
    fin_cases j <;> exact bond
  have otherOne := OriginalRegularOBondSlots.top_bond_slot_eq_one_of_bottom_zero_fixed
    data.incidence wf.linePathWellFormed wf.parentAcyclic regular G kind swapped fixed other otherBond
  fin_cases j
  · rfl
  · change (0 : Fin 2) = 1 at otherOne
    exact False.elim ((by decide : (0 : Fin 2) ≠ 1) otherOne)

private theorem anchored_signed_energy (data : MoleculeData) (wf : data.WellFormed)
    (regular : data.incidence.IsRegular)
    (shape : data.incidence.PieceIsThirtyThreeA Finset.univ Finset.univ)
    (F G : data.incidence.Atom) (different : F ≠ G)
    (exhaustive : ∀ atom : data.incidence.Atom, atom = F ∨ atom = G)
    (p : data.incidence.Definition73AtomBranchPresentationFamily)
    (firstSide secondSide : Side) (i j : Fin 2) (bond : data.incidence.Edge)
    (bondForm : data.incidence.edgeForm bond = .bond)
    (uniqueBond : ∀ edge, data.incidence.edgeForm edge = .bond → edge = bond)
    (firstBond : (p F).bottomEdgeAtSlot i = bond) (secondBond : (p G).topEdgeAtSlot j = bond)
    (fixedDifferent : (if firstSide = .bottom then (p F).bottomEdgeAtSlot 0 else (p F).topEdgeAtSlot 0) ≠
      (if secondSide = .bottom then (p G).bottomEdgeAtSlot 1 else (p G).topEdgeAtSlot 1))
    (fixedShape : ∀ edge, edge ∈ data.incidence.fixedEndEdges ↔
      edge = (if firstSide = .bottom then (p F).bottomEdgeAtSlot 0 else (p F).topEdgeAtSlot 0) ∨
      edge = (if secondSide = .bottom then (p G).bottomEdgeAtSlot 1 else (p G).topEdgeAtSlot 1))
    (noEmpty : ∀ edge, data.incidence.edgeForm edge ≠ .emptyEnd)
    {d : ℕ} (epsilon : ℝ) (state : Definition73AllEdgeRealAssociatedVariables d data.incidence)
    (contact : ∀ atom, state ∈ (p atom).definition73RegularContactStateSet epsilon) :
    0 ≤ (∑ edge ∈ data.incidence.bottomEndEdges, ‖(state.1 edge).2‖ ^ 2) -
      ∑ edge ∈ data.incidence.fixedEndEdges, ‖(state.1 edge).2‖ ^ 2 := by
  let E := fun edge : data.incidence.Edge => ‖(state.1 edge).2‖ ^ 2
  have firstFixed := (data.incidence.mem_fixedEndEdges _).mp ((fixedShape _).mpr (Or.inl rfl))
  have secondFixed := (data.incidence.mem_fixedEndEdges _).mp ((fixedShape _).mpr (Or.inr rfl))
  have fixedSet : data.incidence.fixedEndEdges =
      {if firstSide = .bottom then (p F).bottomEdgeAtSlot 0 else (p F).topEdgeAtSlot 0,
       if secondSide = .bottom then (p G).bottomEdgeAtSlot 1 else (p G).topEdgeAtSlot 1} := by
    ext edge
    simpa only [Finset.mem_insert, Finset.mem_singleton] using fixedShape edge
  have fixedSum := congrArg (fun s => ∑ edge ∈ s, E edge) fixedSet
  rw [Finset.sum_pair fixedDifferent] at fixedSum
  have balance := ActualWholeEndEnergyBalance.sum_topEnd_energy_eq_sum_bottomEnd_energy
    data.incidence wf.linePathWellFormed p (fun edge => (state.1 edge).2)
    (fun atom => ActualRegularLocalEnergy.local_energy_eq_of_regularContact (p atom) epsilon state (contact atom))
  change 0 ≤ (∑ edge ∈ data.incidence.bottomEndEdges, E edge) - ∑ edge ∈ data.incidence.fixedEndEdges, E edge
  cases firstSide with
  | bottom =>
      cases secondSide with
      | bottom =>
          apply sub_nonneg.mpr
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro edge member
            rcases (fixedShape edge).mp member with rfl | rfl
            · exact fixed_side_end (p F) .bottom 0 firstFixed
            · exact fixed_side_end (p G) .bottom 1 secondFixed
          · intro edge _ _
            exact sq_nonneg _
      | top =>
          have jZero : j = 0 := by
            fin_cases j
            · rfl
            · have conflict := (congrArg data.incidence.edgeForm secondBond).trans bondForm
              exact False.elim (EdgeForm.noConfusion (secondFixed.symm.trans conflict))
          have topSum := top_three_sum data wf F G different exhaustive p bond bondForm uniqueBond
            (by simpa only [jZero] using secondBond) noEmpty E
          have localEnergy := ActualRegularLocalEnergy.local_energy_eq_of_regularContact (p F) epsilon state (contact F)
          dsimp only [E] at fixedSum topSum
          rw [fixedSum]
          change 0 ≤ (∑ edge ∈ data.incidence.bottomEndEdges, ‖(state.1 edge).2‖ ^ 2) -
            (‖(state.1 ((p F).bottomEdgeAtSlot 0)).2‖ ^ 2 + ‖(state.1 ((p G).topEdgeAtSlot 1)).2‖ ^ 2)
          linarith [sq_nonneg ‖(state.1 ((p F).bottomEdgeAtSlot 1)).2‖]
  | top =>
      cases secondSide with
      | top =>
          rw [← balance]
          apply sub_nonneg.mpr
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro edge member
            rcases (fixedShape edge).mp member with rfl | rfl
            · exact fixed_side_end (p F) .top 0 firstFixed
            · exact fixed_side_end (p G) .top 1 secondFixed
          · intro edge _ _
            exact sq_nonneg _
      | bottom =>
          cases kind : data.incidence.atomKind F with
          | O =>
              have iOne := OriginalRegularOBondSlots.bottom_bond_slot_eq_one_of_top_zero_fixed
                data.incidence wf.linePathWellFormed wf.parentAcyclic regular F kind (p F) firstFixed i
                (by rw [firstBond]; exact bondForm)
              have bottomSum := bottom_three_sum data wf F G different exhaustive p bond bondForm uniqueBond
                (by simpa only [iOne] using firstBond) noEmpty E
              have serial : (p F).outgoingPhasePair state.1 = (p F).incomingPhasePair state.1 := by
                simpa only [kind, definition73SerialOutput] using (contact F).2.2
              have velocity := congrArg (fun pair : PhasePoint d × PhasePoint d => pair.1.2) serial
              change (state.1 ((p F).topEdgeAtSlot 0)).2 = (state.1 ((p F).bottomEdgeAtSlot 0)).2 at velocity
              rw [bottomSum, fixedSum]
              change 0 ≤ ‖(state.1 ((p F).bottomEdgeAtSlot 0)).2‖ ^ 2 +
                ‖(state.1 ((p G).bottomEdgeAtSlot 0)).2‖ ^ 2 + ‖(state.1 ((p G).bottomEdgeAtSlot 1)).2‖ ^ 2 -
                (‖(state.1 ((p F).topEdgeAtSlot 0)).2‖ ^ 2 + ‖(state.1 ((p G).bottomEdgeAtSlot 1)).2‖ ^ 2)
              rw [velocity]
              linarith [sq_nonneg ‖(state.1 ((p G).bottomEdgeAtSlot 0)).2‖]
          | C =>
              have firstPort := (data.incidence.mem_topPortsAt F (p F).topFirst).mp (p F).topFirst_mem
              have secondPort := (data.incidence.mem_bottomPortsAt G (p G).bottomSecond).mp (p G).bottomSecond_mem
              have opposed := OriginalThirtyThreeAOrientation.one_atom_is_O_of_opposed_fixed_ports
                data.incidence wf.linePathWellFormed regular shape F G different (p F).topFirst (p G).bottomSecond
                firstPort.1 secondPort.1 firstFixed secondFixed firstPort.2 secondPort.2 bond
                (by rw [← firstBond]; exact (p F).bottomEdgeAtSlot_incidence i)
                (by rw [← secondBond]; exact (p G).topEdgeAtSlot_incidence j)
              have kindG : data.incidence.atomKind G = .O := opposed.resolve_left (by rw [kind]; decide)
              have jZero := top_slot_zero data wf regular G kindG (p G) secondFixed j
                (by rw [secondBond]; exact bondForm)
              have topSum := top_three_sum data wf F G different exhaustive p bond bondForm uniqueBond
                (by simpa only [jZero] using secondBond) noEmpty E
              have serial : (p G).outgoingPhasePair state.1 = (p G).incomingPhasePair state.1 := by
                simpa only [kindG, definition73SerialOutput] using (contact G).2.2
              have velocity := congrArg (fun pair : PhasePoint d × PhasePoint d => pair.2.2) serial
              change (state.1 ((p G).topEdgeAtSlot 1)).2 = (state.1 ((p G).bottomEdgeAtSlot 1)).2 at velocity
              dsimp only [E] at fixedSum topSum
              rw [← balance, topSum, fixedSum]
              change 0 ≤ ‖(state.1 ((p F).topEdgeAtSlot 0)).2‖ ^ 2 +
                ‖(state.1 ((p F).topEdgeAtSlot 1)).2‖ ^ 2 + ‖(state.1 ((p G).topEdgeAtSlot 1)).2‖ ^ 2 -
                (‖(state.1 ((p F).topEdgeAtSlot 0)).2‖ ^ 2 + ‖(state.1 ((p G).bottomEdgeAtSlot 1)).2‖ ^ 2)
              rw [velocity]
              linarith [sq_nonneg ‖(state.1 ((p F).topEdgeAtSlot 1)).2‖]

private theorem terminal_seven {data : MoleculeData} {wf : data.WellFormed} (tree : CutTree data wf) :
    ∀ terminal : TerminalComponent tree,
      (terminalData tree terminal).incidence.PieceIsThirtyThreeA Finset.univ Finset.univ →
      (terminalData tree terminal).incidence.IsRegular → (terminalData tree terminal).incidence.edgeCount = 7 := by
  induction tree with
  | leaf data wellFormed =>
      intro terminal shape regular
      exact ActualThirtyThreeAComponentEdgeCount.canonical_singleton_edgeCount_eq_seven data wellFormed terminal shape regular
  | @cut data wellFormed selection free fixed ihFree ihFixed =>
      intro terminal shape regular
      cases terminal with
      | inl terminal => exact ihFree terminal shape regular
      | inr terminal => exact ihFixed terminal shape regular

/-- Actual regular terminal33A has nonnegative original signed end energy
on every genuine contact state, for any original presentation. -/
theorem signed_energy_nonnegative {data : MoleculeData} {wf : data.WellFormed}
    (tree : CutTree data wf) (terminal : TerminalComponent tree)
    (shape : (terminalData tree terminal).incidence.PieceIsThirtyThreeA Finset.univ Finset.univ)
    (regular : (terminalData tree terminal).incidence.IsRegular)
    (p : (terminalData tree terminal).incidence.Definition73AtomBranchPresentationFamily)
    {d : ℕ} (epsilon : ℝ) (state : Definition73AllEdgeRealAssociatedVariables d (terminalData tree terminal).incidence)
    (contact : ∀ atom, state ∈ (p atom).definition73RegularContactStateSet epsilon) :
    0 ≤ (∑ edge ∈ (terminalData tree terminal).incidence.bottomEndEdges, ‖(state.1 edge).2‖ ^ 2) -
      ∑ edge ∈ (terminalData tree terminal).incidence.fixedEndEdges, ‖(state.1 edge).2‖ ^ 2 := by
  let target := terminalData tree terminal
  let targetWF : target.WellFormed := terminalWellFormed tree terminal
  obtain ⟨F, G, different, exhaustive, bond, firstSide, secondSide, firstPort, secondPort, q,
    i, j, _parent, bondShape, _firstAtom, _secondAtom, _firstSide, _secondSide,
    _firstFixed, _secondFixed, firstRead, secondRead, fixedDifferent, fixedShape, firstBond, secondBond⟩ :=
    OriginalOrientedFixedPresentation.exists_oriented_anchored_original_fixed_ports target.incidence
      targetWF.linePathWellFormed targetWF.parentAcyclic targetWF.atomsHaveTwoTopPorts
      targetWF.atomsHaveTwoBottomPorts regular shape
  have firstEdge : (if firstSide = .bottom then (q F).bottomEdgeAtSlot 0 else (q F).topEdgeAtSlot 0) =
      target.incidence.portEdge firstPort := by
    cases firstSide <;> exact congrArg target.incidence.portEdge firstRead
  have secondEdge : (if secondSide = .bottom then (q G).bottomEdgeAtSlot 1 else (q G).topEdgeAtSlot 1) =
      target.incidence.portEdge secondPort := by
    cases secondSide <;> exact congrArg target.incidence.portEdge secondRead
  have noEmpty := (OriginalThirtyThreeAEdgeCount.edgeCount_eq_seven_iff_no_empty target.incidence
    targetWF.linePathWellFormed targetWF.parentAcyclic regular targetWF.atomsHaveTwoTopPorts
    targetWF.atomsHaveTwoBottomPorts shape).mp (terminal_seven tree terminal shape regular)
  have qContact : ∀ atom, state ∈ (q atom).definition73RegularContactStateSet epsilon := by
    intro atom
    rw [← RawIncidence.Definition73AtomBranchPresentation.definition73RegularContactStateSet_eq_of_presentation
      targetWF.linePathWellFormed (p atom) (q atom) epsilon]
    exact contact atom
  exact anchored_signed_energy target targetWF regular shape F G different exhaustive q firstSide secondSide i j
    bond ((bondShape bond).mpr rfl) (fun edge form => (bondShape edge).mp form) firstBond secondBond
    (by rw [firstEdge, secondEdge]; exact fixedDifferent) fixedShape noEmpty epsilon state qContact

/-- The complete original supported actual33A factor is bounded by one
without an extra Maxwellian, at every state and any nonnegative weight. -/
theorem factor_bound {data : MoleculeData} {wf : data.WellFormed}
    (tree : CutTree data wf) (terminal : TerminalComponent tree)
    (shape : (terminalData tree terminal).incidence.PieceIsThirtyThreeA Finset.univ Finset.univ)
    (regular : (terminalData tree terminal).incidence.IsRegular)
    (p : (terminalData tree terminal).incidence.Definition73AtomBranchPresentationFamily)
    (tau : PositiveLayerWidth) (epsilon : ℝ) {weight : ℝ} (nonnegative : 0 ≤ weight) {d : ℕ}
    (state : Definition73AllEdgeRealAssociatedVariables d (terminalData tree terminal).incidence) :
    0 ≤ Section14SupportedTerminalAmplitude.factor (terminalData tree terminal) p tau epsilon weight state ∧
      |Section14SupportedTerminalAmplitude.factor (terminalData tree terminal) p tau epsilon weight state| ≤ 1 := by
  unfold Section14SupportedTerminalAmplitude.factor
  split_ifs with support
  · change 0 ≤ Real.exp _ / (∏ atom : (terminalData tree terminal).incidence.Atom,
      ((1 : ℝ) + ‖(state.1 ((p atom).bottomEdgeAtSlot 0)).2 - (state.1 ((p atom).bottomEdgeAtSlot 1)).2‖)) ∧ _
    have energy := signed_energy_nonnegative tree terminal shape regular p epsilon state support.2
    have denominator : 1 ≤ (∏ atom : (terminalData tree terminal).incidence.Atom,
        ((1 : ℝ) + ‖(state.1 ((p atom).bottomEdgeAtSlot 0)).2 - (state.1 ((p atom).bottomEdgeAtSlot 1)).2‖)) := by
      apply Finset.one_le_prod₀
      intro atom _
      exact le_add_of_nonneg_right (norm_nonneg _)
    have positiveDenominator : 0 < (∏ atom : (terminalData tree terminal).incidence.Atom,
        ((1 : ℝ) + ‖(state.1 ((p atom).bottomEdgeAtSlot 0)).2 - (state.1 ((p atom).bottomEdgeAtSlot 1)).2‖)) := lt_of_lt_of_le zero_lt_one denominator
    have positiveFactor := div_nonneg (Real.exp_nonneg (-weight *
      ((∑ edge ∈ (terminalData tree terminal).incidence.bottomEndEdges, ‖(state.1 edge).2‖ ^ 2) -
       ∑ edge ∈ (terminalData tree terminal).incidence.fixedEndEdges, ‖(state.1 edge).2‖ ^ 2))) positiveDenominator.le
    refine ⟨positiveFactor, ?_⟩
    change |Real.exp _ / (∏ atom : (terminalData tree terminal).incidence.Atom,
      ((1 : ℝ) + ‖(state.1 ((p atom).bottomEdgeAtSlot 0)).2 - (state.1 ((p atom).bottomEdgeAtSlot 1)).2‖))| ≤ 1
    rw [abs_of_nonneg positiveFactor]
    apply (div_le_one positiveDenominator).mpr
    exact (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr nonnegative) energy)).trans denominator
  · simp only [abs_zero, le_refl, zero_le_one, and_self]

end
end Boltzmann.Molecule.Section14ActualThirtyThreeSignedGaussian
