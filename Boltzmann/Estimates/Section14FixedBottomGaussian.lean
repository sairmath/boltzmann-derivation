module

public import Boltzmann.Estimates.Section14SupportedTerminalInput

/-!
# The precise fixed-bottom Gaussian cost of the supported original factor

At genuine contact the signed end potential is free-top energy minus
fixed-bottom energy. Multiplication by the EXACT fixed-bottom Maxwellian
makes the complete supported original factor bounded by one. This is the
amplitude consumed by the actual33A normal/far native estimates for14.28.
The cost remains explicit; it is not discarded or paid by a log cutoff.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.Molecule.Section14FixedBottomGaussian
open Classical MeasureTheory HardSphere
open scoped BigOperators
noncomputable section

/-- Only the genuine bottom members of the supplied ALL-fixed tuple
contribute to the Gaussian cost. Fixed top ends incur no cost. -/
def energy (data : MoleculeData) {d : ℕ}
    (fixed : Definition73FixedPhaseConfiguration d data.incidence) : ℝ :=
  ∑ edge : Definition73FixedEdge data.incidence,
    if edge.val ∈ data.incidence.bottomEndEdges then ‖(fixed edge).2‖ ^ 2 else 0

private theorem energy_readback (data : MoleculeData) {d : ℕ}
    (state : Definition73AllEdgeRealAssociatedVariables d data.incidence) :
    energy data (definition73RestrictFixedPhase d data.incidence state.1) =
      ∑ edge ∈ data.incidence.fixedEndEdges ∩ data.incidence.bottomEndEdges,
        ‖(state.1 edge).2‖ ^ 2 := by
  unfold energy
  change (∑ edge : ↥data.incidence.fixedEndEdges,
    if edge.val ∈ data.incidence.bottomEndEdges then ‖(state.1 edge.val).2‖ ^ 2 else 0) = _
  calc
    _ = ∑ edge ∈ data.incidence.fixedEndEdges,
        if edge ∈ data.incidence.bottomEndEdges then ‖(state.1 edge).2‖ ^ 2 else 0 :=
      Finset.sum_coe_sort _ _
    _ = _ := by rw [← Finset.sum_filter]; rfl

private theorem signed_energy (data : MoleculeData) (path : data.incidence.LinePathWellFormed)
    (p : data.incidence.Definition73AtomBranchPresentationFamily) (epsilon : ℝ) {d : ℕ}
    (state : Definition73AllEdgeRealAssociatedVariables d data.incidence)
    (contact : ∀ atom, state ∈ (p atom).definition73RegularContactStateSet epsilon) :
    ((∑ edge ∈ data.incidence.bottomEndEdges, ‖(state.1 edge).2‖ ^ 2) -
      ∑ edge ∈ data.incidence.fixedEndEdges, ‖(state.1 edge).2‖ ^ 2) +
      energy data (definition73RestrictFixedPhase d data.incidence state.1) =
      ∑ edge ∈ data.incidence.topEndEdges \ data.incidence.fixedEndEdges, ‖(state.1 edge).2‖ ^ 2 := by
  let M := data.incidence
  let E := fun edge : M.Edge => ‖(state.1 edge).2‖ ^ 2
  have partition : (M.fixedEndEdges ∩ M.bottomEndEdges) ∪
      (M.fixedEndEdges ∩ M.topEndEdges) = M.fixedEndEdges := by
    rw [← Finset.inter_union_distrib_left, M.bottomEndEdges_union_topEndEdges path]
    apply Finset.inter_eq_left.mpr
    intro edge member
    exact (M.mem_endEdges edge).mpr (Or.inr (Or.inl ((M.mem_fixedEndEdges edge).mp member)))
  have disjoint : Disjoint (M.fixedEndEdges ∩ M.bottomEndEdges) (M.fixedEndEdges ∩ M.topEndEdges) := by
    apply Finset.disjoint_left.mpr
    intro edge bottom top
    have empty : edge ∈ M.emptyEndEdges := by
      rw [← M.bottomEndEdges_inter_topEndEdges path]
      exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp bottom).2, (Finset.mem_inter.mp top).2⟩
    have fixed := (M.mem_fixedEndEdges edge).mp (Finset.mem_inter.mp bottom).1
    have emptyForm := (M.mem_emptyEndEdges edge).mp empty
    rw [fixed] at emptyForm
    cases emptyForm
  have fixedPartition := Finset.sum_union disjoint (f := E)
  rw [partition] at fixedPartition
  have topPartition := Finset.sum_inter_add_sum_sdiff M.topEndEdges M.fixedEndEdges E
  have inter : M.topEndEdges ∩ M.fixedEndEdges = M.fixedEndEdges ∩ M.topEndEdges := Finset.inter_comm _ _
  rw [inter] at topPartition
  have balance := ActualWholeEndEnergyBalance.sum_topEnd_energy_eq_sum_bottomEnd_energy
    M path p (fun edge => (state.1 edge).2)
    (fun atom => ActualRegularLocalEnergy.local_energy_eq_of_regularContact (p atom) epsilon state (contact atom))
  rw [energy_readback]
  dsimp only [M, E] at *
  linarith

/-- The exact original supported factor with its fixed-bottom Maxwellian.
No selected event, source, analytic gain or cutoff is assumed here. -/
def dampedFactor (data : MoleculeData)
    (p : data.incidence.Definition73AtomBranchPresentationFamily)
    (tau : PositiveLayerWidth) (epsilon weight : ℝ) {d : ℕ}
    (state : Definition73AllEdgeRealAssociatedVariables d data.incidence) : ℝ :=
  Real.exp (-weight * energy data (definition73RestrictFixedPhase d data.incidence state.1)) *
    Section14SupportedTerminalAmplitude.factor data p tau epsilon weight state

private theorem measurable_energy (data : MoleculeData) (d : ℕ) :
    Measurable (energy (d := d) data) := by
  unfold energy
  apply Finset.measurable_sum
  intro edge _
  by_cases bottom : edge.val ∈ data.incidence.bottomEndEdges
  · simp only [bottom, ite_true]
    fun_prop
  · simp only [bottom, ite_false]
    exact measurable_const

theorem measurable_factor (data : MoleculeData)
    (p : data.incidence.Definition73AtomBranchPresentationFamily)
    (tau : PositiveLayerWidth) (epsilon weight : ℝ) (d : ℕ) :
    Measurable (dampedFactor (d := d) data p tau epsilon weight) := by
  have contact : MeasurableSet {state : Definition73AllEdgeRealAssociatedVariables d data.incidence |
      ∀ atom, state ∈ (p atom).definition73RegularContactStateSet epsilon} := by
    rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun atom => (p atom).measurableSet_definition73RegularContactStateSet epsilon
  have amplitude : Measurable (Section14NormalizedTerminalAmplitude.amplitude (d := d) data p weight) := by
    unfold Section14NormalizedTerminalAmplitude.amplitude
    change Measurable (fun state : Definition73AllEdgeRealAssociatedVariables d data.incidence =>
      Real.exp (-weight * ((∑ edge ∈ data.incidence.bottomEndEdges, ‖(state.1 edge).2‖ ^ 2) -
        ∑ edge ∈ data.incidence.fixedEndEdges, ‖(state.1 edge).2‖ ^ 2)) /
        (∏ atom : data.incidence.Atom, ((1 : ℝ) + ‖(state.1 ((p atom).bottomEdgeAtSlot 0)).2 -
          (state.1 ((p atom).bottomEdgeAtSlot 1)).2‖)))
    fun_prop
  have factor : Measurable (Section14SupportedTerminalAmplitude.factor (d := d) data p tau epsilon weight) :=
    Measurable.ite
    (((measurableSet_definition73RealAssociatedTimeDomain data.layers tau).preimage measurable_snd).inter contact)
    amplitude measurable_const
  exact ((measurable_const.mul ((measurable_energy data d).comp
    ((measurable_definition73RestrictFixedPhase d data.incidence).comp measurable_fst))).exp).mul factor

theorem factor_bound (data : MoleculeData) (path : data.incidence.LinePathWellFormed)
    (p : data.incidence.Definition73AtomBranchPresentationFamily)
    (tau : PositiveLayerWidth) (epsilon : ℝ) {weight : ℝ} (nonnegative : 0 ≤ weight) {d : ℕ}
    (state : Definition73AllEdgeRealAssociatedVariables d data.incidence) :
    0 ≤ dampedFactor data p tau epsilon weight state ∧
      |dampedFactor data p tau epsilon weight state| ≤ 1 := by
  unfold dampedFactor Section14SupportedTerminalAmplitude.factor
  split_ifs with support
  · change 0 ≤ Real.exp _ * (Real.exp _ / (∏ atom : data.incidence.Atom,
        ((1 : ℝ) + ‖(state.1 ((p atom).bottomEdgeAtSlot 0)).2 -
          (state.1 ((p atom).bottomEdgeAtSlot 1)).2‖))) ∧ _
    rw [← mul_div_assoc, ← Real.exp_add]
    have exponent : -weight * energy data (definition73RestrictFixedPhase d data.incidence state.1) +
        -weight * ((∑ edge ∈ data.incidence.bottomEndEdges, ‖(state.1 edge).2‖ ^ 2) -
          ∑ edge ∈ data.incidence.fixedEndEdges, ‖(state.1 edge).2‖ ^ 2) =
        -weight * (∑ edge ∈ data.incidence.topEndEdges \ data.incidence.fixedEndEdges,
          ‖(state.1 edge).2‖ ^ 2) := by
      rw [← signed_energy data path p epsilon state support.2]
      ring
    rw [exponent]
    have positiveDenominator : 0 < (∏ atom : data.incidence.Atom,
        ((1 : ℝ) + ‖(state.1 ((p atom).bottomEdgeAtSlot 0)).2 -
          (state.1 ((p atom).bottomEdgeAtSlot 1)).2‖)) := Finset.prod_pos fun _ _ => by positivity
    have denominator : 1 ≤ (∏ atom : data.incidence.Atom,
        ((1 : ℝ) + ‖(state.1 ((p atom).bottomEdgeAtSlot 0)).2 -
          (state.1 ((p atom).bottomEdgeAtSlot 1)).2‖)) := by
      apply Finset.one_le_prod₀
      intro atom _
      exact le_add_of_nonneg_right (norm_nonneg ((state.1 ((p atom).bottomEdgeAtSlot 0)).2 -
        (state.1 ((p atom).bottomEdgeAtSlot 1)).2))
    have positiveFactor : 0 ≤ Real.exp (-weight * (∑ edge ∈ data.incidence.topEndEdges \ data.incidence.fixedEndEdges,
        ‖(state.1 edge).2‖ ^ 2)) / (∏ atom : data.incidence.Atom,
        ((1 : ℝ) + ‖(state.1 ((p atom).bottomEdgeAtSlot 0)).2 -
          (state.1 ((p atom).bottomEdgeAtSlot 1)).2‖)) :=
      div_nonneg (Real.exp_nonneg _) positiveDenominator.le
    refine ⟨positiveFactor, ?_⟩
    change |Real.exp (-weight * energy data (definition73RestrictFixedPhase d data.incidence state.1)) *
      (Real.exp (-weight * ((∑ edge ∈ data.incidence.bottomEndEdges, ‖(state.1 edge).2‖ ^ 2) -
        ∑ edge ∈ data.incidence.fixedEndEdges, ‖(state.1 edge).2‖ ^ 2)) /
        (∏ atom : data.incidence.Atom,
          ((1 : ℝ) + ‖(state.1 ((p atom).bottomEdgeAtSlot 0)).2 -
            (state.1 ((p atom).bottomEdgeAtSlot 1)).2‖)))| ≤ 1
    rw [← mul_div_assoc, ← Real.exp_add, exponent, abs_of_nonneg positiveFactor]
    apply (div_le_one positiveDenominator).mpr
    exact (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith)
      (Finset.sum_nonneg fun _ _ => sq_nonneg _))).trans denominator
  · simp only [mul_zero, abs_zero, le_refl, zero_le_one, and_self]

end
end Boltzmann.Molecule.Section14FixedBottomGaussian
