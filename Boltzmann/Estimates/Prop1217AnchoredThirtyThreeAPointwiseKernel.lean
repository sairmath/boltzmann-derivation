module

public import Boltzmann.Estimates.Prop1217ActualParentAllBottomNativeKernelGain
public import Boltzmann.Estimates.Prop1217ActualOpposedONativeKernelGain
public import Boltzmann.Estimates.Prop1217ActualOrientedCutNativeKernelGain
public import Boltzmann.Estimates.Prop1217ActualIncomingMixedNativeKernelGain
public import Boltzmann.Estimates.Prop1217ActualTwoTopNativeKernelGain
public import Boltzmann.Molecule.Definition93OriginalThirtyThreeAOrientation

/-!
# All anchored original thirty-three-A orientations with pointwise native kernels

Finite original fixed-side/kind dispatch chooses one true s-finite kernel
BEFORE tau, gain exponent and test. Every branch supplies its entire
original fixed/state joint law and genuine EVERY-boundary L1, signed and
finite absolute lower-integral bounds. Regularity derives O bond slots;
actual whole 33A excludes the opposed C/C geometry through its own cut.

No RN representative or trace of an ambient null set is used. Original
fixed flags, raw coordinates, signed clocks, D and literal either-case
conditions remain unchanged, at the common original threshold and full
p+3 exponent. Actual arbitrary ancestor/recursive-tail source compatibility
and physical witness production remain separate obligations.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical MeasureTheory ProbabilityTheory Boltzmann.Molecule
open scoped ENNReal ProbabilityTheory

noncomputable section

private def swapPresentation {M : RawIncidence} {atom : M.Atom}
    (presentation : M.Definition73AtomBranchPresentation atom) :
    M.Definition73AtomBranchPresentation atom where
  bottomFirst := presentation.bottomSecond
  bottomSecond := presentation.bottomFirst
  topFirst := presentation.topSecond
  topSecond := presentation.topFirst
  bottomFirst_mem := presentation.bottomSecond_mem
  bottomSecond_mem := presentation.bottomFirst_mem
  topFirst_mem := presentation.topSecond_mem
  topSecond_mem := presentation.topFirst_mem
  bottomFirst_ne_second := Ne.symm presentation.bottomFirst_ne_second
  topFirst_ne_second := Ne.symm presentation.topFirst_ne_second
  first_serial := presentation.second_serial
  second_serial := presentation.first_serial
  bottom_exhaustive port member := (presentation.bottom_exhaustive port member).symm
  top_exhaustive port member := (presentation.top_exhaustive port member).symm

private theorem top_bond_slot_eq_zero_of_bottom_one_fixed
    (M : RawIncidence) (hpath : M.LinePathWellFormed)
    (hacyclic : M.ParentAcyclic) (regular : M.IsRegular)
    (atom : M.Atom) (kind : M.atomKind atom = .O)
    (presentation : M.Definition73AtomBranchPresentation atom)
    (fixedForm : M.edgeForm (presentation.bottomEdgeAtSlot 1) = .nonemptyEnd .fixed)
    (slot : Fin 2) (bondForm : M.edgeForm (presentation.topEdgeAtSlot slot) = .bond) :
    slot = 0 := by
  let swapped := swapPresentation presentation
  let other : Fin 2 := if slot = 0 then 1 else 0
  have fixedSwapped : M.edgeForm (swapped.bottomEdgeAtSlot 0) = .nonemptyEnd .fixed :=
    fixedForm
  have bondSwapped : M.edgeForm (swapped.topEdgeAtSlot other) = .bond := by
    fin_cases slot <;> exact bondForm
  have otherOne := OriginalRegularOBondSlots.top_bond_slot_eq_one_of_bottom_zero_fixed
    M hpath hacyclic regular atom kind swapped fixedSwapped other bondSwapped
  fin_cases slot
  · rfl
  · change (0 : Fin 2) = 1 at otherOne
    exact False.elim ((by decide : (0 : Fin 2) ≠ 1) otherOne)

/-- All original anchored 33A fixed-side and atom-kind branches admit one
native joint kernel before tests with genuine gains at every fixed tuple. -/
theorem q1217_anchored_thirtyThreeA_pointwise_native_kernel
    {d : ℕ} (data : MoleculeData) (wellFormed : data.WellFormed)
    (regular : data.incidence.IsRegular)
    (shape : data.incidence.PieceIsThirtyThreeA Finset.univ Finset.univ)
    (F G : data.incidence.Atom) (different : F ≠ G)
    (exhaustive : ∀ atom : data.incidence.Atom, atom = F ∨ atom = G)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (firstSide secondSide : Side) (firstSlot secondSlot : Fin 2)
    (bond : data.incidence.Edge)
    (bondForm : data.incidence.edgeForm bond = .bond)
    (uniqueBond : ∀ edge : data.incidence.Edge,
      data.incidence.edgeForm edge = .bond → edge = bond)
    (firstBond : (presentations F).bottomEdgeAtSlot firstSlot = bond)
    (secondBond : (presentations G).topEdgeAtSlot secondSlot = bond)
    (fixed_shape : ∀ edge : data.incidence.Edge,
      edge ∈ data.incidence.fixedEndEdges ↔
        edge = (if firstSide = .bottom then (presentations F).bottomEdgeAtSlot 0
          else (presentations F).topEdgeAtSlot 0) ∨
        edge = (if secondSide = .bottom then (presentations G).bottomEdgeAtSlot 1
          else (presentations G).topEdgeAtSlot 1))
    (noEmpty : ∀ edge : data.incidence.Edge, data.incidence.edgeForm edge ≠ .emptyEnd)
    (schedule : data.incidence.Definition73AtomLinearization)
    (hd2 : 2 ≤ d) {epsilon : ℝ} (he : 0 < epsilon) :
    ∃ K : Kernel (Definition73FixedPhaseConfiguration d data.incidence)
        (Definition73AllEdgeRealAssociatedVariables d data.incidence),
      IsSFiniteKernel K ∧
      (∀ T : Definition73FixedPhaseConfiguration d data.incidence ×
          Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞,
        Measurable T →
        (∫⁻ state, T (definition73RestrictFixedPhase d data.incidence state.1, state)
          ∂schedule.definition73ScheduledRegularJointMeasure presentations epsilon) =
          ∫⁻ originalFixed, ∫⁻ state, T (originalFixed, state) ∂K originalFixed ∂volume) ∧
      ∀ (tau : PositiveLayerWidth),
        epsilon ≤ OriginalThirtyThreeCommonThreshold.commonThreshold
          d data.layers.bounds.ellHi (tau.1 : ℝ) →
        ∀ (upsilon : ℝ), (0 < upsilon ∧ upsilon < 1 / 3) →
          ∀ (Cstar : ℝ) (Q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ),
            Measurable Q → ∀ (B : ℝ), 0 ≤ B → (∀ state, |Q state| ≤ B) →
            (∀ state, Q state ≠ 0 →
              (∀ edge : data.incidence.Edge, ‖(state.1 edge).2‖ ≤ |Real.log epsilon| ^ Cstar) ∧
              state.2 ∈ definition73RealAssociatedTimeDomain data.layers tau) →
            (data.layers.atomLayer F ≠ data.layers.atomLayer G ∨
              ∀ state, Q state ≠ 0 →
                (epsilon ^ (1 - upsilon) ≤
                  max ‖(state.1 (if firstSide = .bottom then (presentations F).bottomEdgeAtSlot 0 else (presentations F).topEdgeAtSlot 0)).1 -
                      (state.1 (if secondSide = .bottom then (presentations G).bottomEdgeAtSlot 1 else (presentations G).topEdgeAtSlot 1)).1‖
                    ‖(state.1 (if firstSide = .bottom then (presentations F).bottomEdgeAtSlot 0 else (presentations F).topEdgeAtSlot 0)).2 -
                      (state.1 (if secondSide = .bottom then (presentations G).bottomEdgeAtSlot 1 else (presentations G).topEdgeAtSlot 1)).2‖ ∨
                  epsilon ^ upsilon ≤ |state.2 F - state.2 G|)) →
            let output := fun fixed => definition73AssociatedEpsilonFactor d data.incidence epsilon *
              ∫ state, Q state ∂K fixed
            let bound := B * epsilon ^ upsilon *
              |Real.log epsilon| ^ (((d : ℝ) + 1) * max 0 Cstar + 3)
            Measurable output ∧ ∀ fixed, Integrable Q (K fixed) ∧ |output fixed| ≤ bound ∧
              definition73AssociatedEpsilonFactor d data.incidence epsilon *
                (∫⁻ state, ENNReal.ofReal |Q state| ∂K fixed).toReal ≤ bound := by
  cases firstSide with
  | bottom =>
      have firstFixed : data.incidence.edgeForm ((presentations F).bottomEdgeAtSlot 0) =
          .nonemptyEnd .fixed :=
        (data.incidence.mem_fixedEndEdges _).mp ((fixed_shape _).mpr (Or.inl rfl))
      have firstSlotOne : firstSlot = 1 := by
        fin_cases firstSlot
        · have firstForm : data.incidence.edgeForm ((presentations F).bottomEdgeAtSlot 0) =
              .bond := (congrArg data.incidence.edgeForm firstBond).trans bondForm
          exact False.elim (EdgeForm.noConfusion (firstFixed.symm.trans firstForm))
        · rfl
      have firstBondOne : (presentations F).bottomEdgeAtSlot 1 = bond := by
        simpa only [firstSlotOne] using firstBond
      cases secondSide with
      | bottom =>
          obtain ⟨K, hK, source, gains⟩ := q1217_actual_parent_all_bottom_native_kernel_gain
            data wellFormed regular F G different exhaustive presentations secondSlot bond
            bondForm uniqueBond firstBondOne secondBond fixed_shape noEmpty schedule hd2 he
          refine ⟨K, hK, ?_, gains⟩
          have sameFintype : Fintype.ofFinite (Definition73FixedEdge data.incidence) =
              Finset.Subtype.fintype data.incidence.fixedEndEdges := Subsingleton.elim _ _
          let volumeFor : Fintype (Definition73FixedEdge data.incidence) →
              Measure (Definition73FixedPhaseConfiguration d data.incidence) := fun index =>
            @volume (Definition73FixedPhaseConfiguration d data.incidence)
              (@MeasureSpace.pi (Definition73FixedEdge data.incidence) index
                (fun _ => PhasePoint d) (fun _ => inferInstance))
          have volumeEq := congrArg volumeFor sameFintype
          dsimp only [volumeFor] at volumeEq
          rw [volumeEq] at source
          exact source
      | top =>
          have secondFixed : data.incidence.edgeForm ((presentations G).topEdgeAtSlot 1) =
              .nonemptyEnd .fixed :=
            (data.incidence.mem_fixedEndEdges _).mp ((fixed_shape _).mpr (Or.inr rfl))
          have secondSlotZero : secondSlot = 0 := by
            fin_cases secondSlot
            · rfl
            · have secondForm : data.incidence.edgeForm ((presentations G).topEdgeAtSlot 1) =
                  .bond := (congrArg data.incidence.edgeForm secondBond).trans bondForm
              exact False.elim (EdgeForm.noConfusion (secondFixed.symm.trans secondForm))
          have secondBondZero : (presentations G).topEdgeAtSlot 0 = bond := by
            simpa only [secondSlotZero] using secondBond
          obtain ⟨K, hK, source, gains⟩ := q1217_actual_oriented_cut_native_kernel_gain
            data wellFormed F G different exhaustive presentations bond bondForm uniqueBond
            firstBondOne secondBondZero fixed_shape noEmpty schedule hd2 he
          refine ⟨K, hK, source, ?_⟩
          intro tau small upsilon hu Cstar Q hQ B hB bounded support cases
          have result := gains tau small upsilon hu Cstar Q hQ B hB bounded support cases
          have upgrade := OriginalThirtyThreeCommonThreshold.bounded_log_power_two_le_three
            d data.layers.bounds.ellHi (tau.1 : ℝ) he small upsilon Cstar B hB
          refine ⟨result.1, ?_⟩
          intro fixed
          exact ⟨(result.2 fixed).1, (result.2 fixed).2.1.trans upgrade,
            (result.2 fixed).2.2.trans upgrade⟩
  | top =>
      have firstFixed : data.incidence.edgeForm ((presentations F).topEdgeAtSlot 0) =
          .nonemptyEnd .fixed :=
        (data.incidence.mem_fixedEndEdges _).mp ((fixed_shape _).mpr (Or.inl rfl))
      cases secondSide with
      | bottom =>
          cases firstKind : data.incidence.atomKind F with
          | O =>
              exact q1217_actual_opposed_o_native_kernel_gain
                data wellFormed regular F G different exhaustive presentations firstSlot secondSlot
                bond bondForm uniqueBond firstBond secondBond fixed_shape noEmpty schedule firstKind hd2 he
          | C =>
              have secondFixed : data.incidence.edgeForm ((presentations G).bottomEdgeAtSlot 1) =
                  .nonemptyEnd .fixed :=
                (data.incidence.mem_fixedEndEdges _).mp ((fixed_shape _).mpr (Or.inr rfl))
              have firstPort := (data.incidence.mem_topPortsAt F (presentations F).topFirst).mp
                (presentations F).topFirst_mem
              have secondPort := (data.incidence.mem_bottomPortsAt G (presentations G).bottomSecond).mp
                (presentations G).bottomSecond_mem
              have opposed := OriginalThirtyThreeAOrientation.one_atom_is_O_of_opposed_fixed_ports
                data.incidence wellFormed.linePathWellFormed regular shape F G different
                (presentations F).topFirst (presentations G).bottomSecond firstPort.1 secondPort.1
                firstFixed secondFixed firstPort.2 secondPort.2 bond
                (by rw [← firstBond]; exact (presentations F).bottomEdgeAtSlot_incidence firstSlot)
                (by rw [← secondBond]; exact (presentations G).topEdgeAtSlot_incidence secondSlot)
              have secondKind : data.incidence.atomKind G = .O :=
                opposed.resolve_left (by rw [firstKind]; decide)
              have secondSlotZero := top_bond_slot_eq_zero_of_bottom_one_fixed data.incidence
                wellFormed.linePathWellFormed wellFormed.parentAcyclic regular G secondKind
                (presentations G) secondFixed secondSlot (by rw [secondBond]; exact bondForm)
              have secondBondZero : (presentations G).topEdgeAtSlot 0 = bond := by
                simpa only [secondSlotZero] using secondBond
              exact q1217_actual_incoming_mixed_native_kernel_gain
                data wellFormed F G different exhaustive presentations firstSlot bond bondForm uniqueBond
                firstBond secondBondZero fixed_shape noEmpty schedule firstKind secondKind hd2 he
      | top =>
          have secondFixed : data.incidence.edgeForm ((presentations G).topEdgeAtSlot 1) =
              .nonemptyEnd .fixed :=
            (data.incidence.mem_fixedEndEdges _).mp ((fixed_shape _).mpr (Or.inr rfl))
          have secondSlotZero : secondSlot = 0 := by
            fin_cases secondSlot
            · rfl
            · have secondForm : data.incidence.edgeForm ((presentations G).topEdgeAtSlot 1) =
                  .bond := (congrArg data.incidence.edgeForm secondBond).trans bondForm
              exact False.elim (EdgeForm.noConfusion (secondFixed.symm.trans secondForm))
          have secondBondZero : (presentations G).topEdgeAtSlot 0 = bond := by
            simpa only [secondSlotZero] using secondBond
          have branch : data.incidence.atomKind F = .C ∨
              (data.incidence.atomKind F = .O ∧ firstSlot = 1) := by
            cases kind : data.incidence.atomKind F with
            | C => exact Or.inl rfl
            | O => exact Or.inr ⟨rfl,
                OriginalRegularOBondSlots.bottom_bond_slot_eq_one_of_top_zero_fixed
                  data.incidence wellFormed.linePathWellFormed wellFormed.parentAcyclic regular
                  F kind (presentations F) firstFixed firstSlot (by rw [firstBond]; exact bondForm)⟩
          exact q1217_actual_two_top_native_kernel_gain
            data wellFormed F G different exhaustive presentations firstSlot bond bondForm uniqueBond
            firstBond secondBondZero fixed_shape noEmpty schedule branch hd2 he

end

end Boltzmann.HardSphere
