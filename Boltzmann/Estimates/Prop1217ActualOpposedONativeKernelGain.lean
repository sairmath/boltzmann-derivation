module

public import Boltzmann.Estimates.Prop1217ActualOutgoingMixedNativeKernelGain
public import Boltzmann.Molecule.Definition93OriginalRegularOBondSlots
public import Boltzmann.Molecule.Definition73RegularConstructionChoiceIndependence

/-!
# Opposed O/C and O/O native kernels with every-boundary gains

The original F.top0/G.bottom1 fixed flags and incoming bond are retained.
Regularity fixes the original O bond slot. Exchanging the two theorem
names and swapping serial branches supplies an outgoing explicit kernel
BEFORE tests; original joint-choice independence proves its entire joint
law for the original family. The SAME kernel has true every-input L1,
signed and finite absolute lower-integral gains at the original common
threshold, complete p+3 exponent and literal paper alternatives.

No pointwise identification with a separately chosen incoming kernel,
restriction of an outer null set, or arbitrary ancestor/tail law is used.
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

/-- The actual opposed mixed O/C and O/O geometries admit one native
joint kernel before tests with genuine gains at every original fixed tuple. -/
theorem q1217_actual_opposed_o_native_kernel_gain
    {d : ℕ} (data : MoleculeData) (wellFormed : data.WellFormed)
    (regular : data.incidence.IsRegular)
    (F G : data.incidence.Atom) (different : F ≠ G)
    (exhaustive : ∀ atom : data.incidence.Atom, atom = F ∨ atom = G)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (firstSlot secondSlot : Fin 2) (bond : data.incidence.Edge)
    (bondForm : data.incidence.edgeForm bond = .bond)
    (uniqueBond : ∀ edge : data.incidence.Edge,
      data.incidence.edgeForm edge = .bond → edge = bond)
    (firstBond : (presentations F).bottomEdgeAtSlot firstSlot = bond)
    (secondBond : (presentations G).topEdgeAtSlot secondSlot = bond)
    (fixed_shape : ∀ edge : data.incidence.Edge,
      edge ∈ data.incidence.fixedEndEdges ↔
        edge = (presentations F).topEdgeAtSlot 0 ∨
        edge = (presentations G).bottomEdgeAtSlot 1)
    (noEmpty : ∀ edge : data.incidence.Edge, data.incidence.edgeForm edge ≠ .emptyEnd)
    (schedule : data.incidence.Definition73AtomLinearization)
    (hO : data.incidence.atomKind F = .O)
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
                  max ‖(state.1 ((presentations F).topEdgeAtSlot 0)).1 -
                      (state.1 ((presentations G).bottomEdgeAtSlot 1)).1‖
                    ‖(state.1 ((presentations F).topEdgeAtSlot 0)).2 -
                      (state.1 ((presentations G).bottomEdgeAtSlot 1)).2‖ ∨
                  epsilon ^ upsilon ≤ |state.2 F - state.2 G|)) →
            let output := fun fixed => definition73AssociatedEpsilonFactor d data.incidence epsilon *
              ∫ state, Q state ∂K fixed
            let bound := B * epsilon ^ upsilon *
              |Real.log epsilon| ^ (((d : ℝ) + 1) * max 0 Cstar + 3)
            Measurable output ∧ ∀ fixed, Integrable Q (K fixed) ∧ |output fixed| ≤ bound ∧
              definition73AssociatedEpsilonFactor d data.incidence epsilon *
                (∫⁻ state, ENNReal.ofReal |Q state| ∂K fixed).toReal ≤ bound := by
  let swapped : data.incidence.Definition73AtomBranchPresentationFamily :=
    fun atom => swapPresentation (presentations atom)
  have reversedExhaustive : ∀ atom : data.incidence.Atom, atom = G ∨ atom = F :=
    fun atom => (exhaustive atom).symm
  have firstFixed : data.incidence.edgeForm ((presentations F).topEdgeAtSlot 0) =
      .nonemptyEnd .fixed :=
    (data.incidence.mem_fixedEndEdges _).mp ((fixed_shape _).mpr (Or.inl rfl))
  have firstSlotOne := OriginalRegularOBondSlots.bottom_bond_slot_eq_one_of_top_zero_fixed
    data.incidence wellFormed.linePathWellFormed wellFormed.parentAcyclic regular
    F hO (presentations F) firstFixed firstSlot (by rw [firstBond]; exact bondForm)
  let outgoingSlot : Fin 2 := if secondSlot = 0 then 1 else 0
  have outgoingFirst : (swapped G).topEdgeAtSlot outgoingSlot = bond := by
    fin_cases secondSlot <;> exact secondBond
  have outgoingSecond : (swapped F).bottomEdgeAtSlot 0 = bond := by
    change (presentations F).bottomEdgeAtSlot 1 = bond
    simpa only [firstSlotOne] using firstBond
  have outgoingFixed : ∀ edge : data.incidence.Edge,
      edge ∈ data.incidence.fixedEndEdges ↔
        edge = (swapped G).bottomEdgeAtSlot 0 ∨
        edge = (swapped F).topEdgeAtSlot 1 := by
    intro edge
    exact (fixed_shape edge).trans or_comm
  have branch : data.incidence.atomKind G = .C ∨
      (data.incidence.atomKind G = .O ∧ outgoingSlot = 1) := by
    cases kind : data.incidence.atomKind G with
    | C => exact Or.inl rfl
    | O =>
        have fixedGForm : data.incidence.edgeForm ((swapped G).bottomEdgeAtSlot 0) =
            .nonemptyEnd .fixed :=
          (data.incidence.mem_fixedEndEdges _).mp ((fixed_shape _).mpr (Or.inr rfl))
        exact Or.inr ⟨rfl,
          OriginalRegularOBondSlots.top_bond_slot_eq_one_of_bottom_zero_fixed
            data.incidence wellFormed.linePathWellFormed wellFormed.parentAcyclic regular
            G kind (swapped G) fixedGForm outgoingSlot (by rw [outgoingFirst]; exact bondForm)⟩
  obtain ⟨K, hK, source, gains⟩ := q1217_actual_outgoing_mixed_native_kernel_gain
    data wellFormed G F different.symm reversedExhaustive swapped outgoingSlot bond bondForm uniqueBond
    outgoingFirst outgoingSecond outgoingFixed noEmpty schedule branch hO hd2 he
  refine ⟨K, hK, ?_, ?_⟩
  · intro T hT
    have sameSource := schedule.definition73ScheduledRegularJointMeasure_eq_of_choices
      (d := d) schedule wellFormed.linePathWellFormed swapped presentations epsilon
    rw [← sameSource]
    exact source T hT
  · intro tau small upsilon hu Cstar Q hQ B hB bounded support cases
    have outgoingCases : data.layers.atomLayer G ≠ data.layers.atomLayer F ∨
        ∀ state : Definition73AllEdgeRealAssociatedVariables d data.incidence, Q state ≠ 0 →
          (epsilon ^ (1 - upsilon) ≤
            max ‖(state.1 ((swapped G).bottomEdgeAtSlot 0)).1 -
                (state.1 ((swapped F).topEdgeAtSlot 1)).1‖
              ‖(state.1 ((swapped G).bottomEdgeAtSlot 0)).2 -
                (state.1 ((swapped F).topEdgeAtSlot 1)).2‖ ∨
            epsilon ^ upsilon ≤ |state.2 G - state.2 F|) := by
      rcases cases with differentLayers | separated
      · exact Or.inl differentLayers.symm
      · right
        intro state nonzero
        change (epsilon ^ (1 - upsilon) ≤
          max ‖(state.1 ((presentations G).bottomEdgeAtSlot 1)).1 -
              (state.1 ((presentations F).topEdgeAtSlot 0)).1‖
            ‖(state.1 ((presentations G).bottomEdgeAtSlot 1)).2 -
              (state.1 ((presentations F).topEdgeAtSlot 0)).2‖ ∨
          epsilon ^ upsilon ≤ |state.2 G - state.2 F|)
        rw [norm_sub_rev (state.1 ((presentations G).bottomEdgeAtSlot 1)).1
            (state.1 ((presentations F).topEdgeAtSlot 0)).1,
          norm_sub_rev (state.1 ((presentations G).bottomEdgeAtSlot 1)).2
            (state.1 ((presentations F).topEdgeAtSlot 0)).2,
          abs_sub_comm (state.2 G) (state.2 F)]
        exact separated state nonzero
    exact gains tau small upsilon hu Cstar Q hQ B hB bounded support outgoingCases

end

end Boltzmann.HardSphere
