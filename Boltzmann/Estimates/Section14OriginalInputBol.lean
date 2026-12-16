module

public import Boltzmann.Estimates.Section14OriginalTreeLocalizedBol

/-!
# Proposition 14.3: original input factors with the velocity cutoff

Localize the root-bottom input in the original lattice cells and bound
the remaining original bottom factors by their Bol norms. The cell
weights sum to exactly the product of input norms. Combining these
measurable majorants with the actual localized tree estimate proves the
cutoff version of (14.8). The velocity-tail step remains separate.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Classical MeasureTheory Kinetic RetainedFixedTopDisintegration
open scoped ENNReal BigOperators

noncomputable section

private def rootCellWeight {N : RawIncidence} {d : ℕ} (beta : ℝ)
    (h : N.BottomEnd → PhasePoint d → ℝ≥0∞) (root : N.BottomEnd) (cell : Fin d → ℤ) : ℝ≥0∞ :=
  bolLocalSup beta (h root) cell *
    ∏ edge ∈ (Finset.univ : Finset N.BottomEnd).erase root, bolNorm beta (h edge)

private theorem rootCellWeight_sum {N : RawIncidence} {d : ℕ} (beta : ℝ)
    (h : N.BottomEnd → PhasePoint d → ℝ≥0∞) (root : N.BottomEnd) :
    (∑' cell, rootCellWeight beta h root cell) = ∏ edge, bolNorm beta (h edge) := by
  unfold rootCellWeight
  rw [ENNReal.tsum_mul_right]
  exact Finset.mul_prod_erase Finset.univ (fun edge => bolNorm beta (h edge)) (Finset.mem_univ root)

private theorem rootCellWeight_ne_top {N : RawIncidence} {d : ℕ} (beta : ℝ)
    (h : N.BottomEnd → PhasePoint d → ℝ≥0∞)
    (finite : ∀ edge, bolNorm beta (h edge) ≠ ⊤) (root : N.BottomEnd) (cell : Fin d → ℤ) :
    rootCellWeight beta h root cell ≠ ⊤ :=
  ENNReal.mul_ne_top
    (ne_top_of_le_ne_top (finite root) (ENNReal.le_tsum cell))
    (ENNReal.prod_ne_top (fun edge _ => finite edge))

private theorem input_product_cell {N : RawIncidence} {d : ℕ} (beta : ℝ)
    (h : N.BottomEnd → PhasePoint d → ℝ≥0∞) (root : N.BottomEnd)
    (state : Definition73AllEdgeRealAssociatedVariables d N) (cell : Fin d → ℤ)
    (inside : ‖(state.1 root.1).1 - latticePosition cell‖ ≤ Real.sqrt (d : ℝ)) :
    (∏ edge, h edge (state.1 edge.1)) ≤ rootCellWeight beta h root cell *
      ENNReal.ofReal (Real.exp (-beta * ∑ edge ∈ N.bottomEndEdges, ‖(state.1 edge).2‖ ^ 2)) := by
  let coefficient := fun edge : N.BottomEnd =>
    if edge = root then bolLocalSup beta (h root) cell else bolNorm beta (h edge)
  have one (edge : N.BottomEnd) : h edge (state.1 edge.1) ≤
      ENNReal.ofReal (Real.exp (-beta * ‖(state.1 edge.1).2‖ ^ 2)) * coefficient edge := by
    by_cases same : edge = root
    · subst edge
      simpa only [coefficient, ite_eq_left rfl] using Estimates.le_gaussian_mul_bolLocalSup (h root) cell inside
    · obtain ⟨otherCell, member⟩ := Estimates.latticeBallsCover_all_dimensions d (state.1 edge.1).1
      exact (Estimates.le_gaussian_mul_bolLocalSup (beta := beta) (h edge) otherCell member).trans
        (mul_le_mul_right (ENNReal.le_tsum otherCell) _ |>.trans_eq
          (by simp only [coefficient, ite_eq_right same, bolNorm]))
  have coefficients : (∏ edge, coefficient edge) = rootCellWeight beta h root cell := by
    rw [← Finset.mul_prod_erase Finset.univ coefficient (Finset.mem_univ root)]
    simp only [coefficient, ite_eq_left rfl, rootCellWeight]
    congr 1
    apply Finset.prod_congr rfl
    intro edge member
    exact ite_eq_right (Finset.mem_erase.mp member).1
  have energy : (∑ edge : N.BottomEnd, ‖(state.1 edge.1).2‖ ^ 2) =
      ∑ edge ∈ N.bottomEndEdges, ‖(state.1 edge).2‖ ^ 2 := by
    let index : N.BottomEnd ≃ ↥N.bottomEndEdges := Equiv.refl _
    exact (Fintype.sum_equiv index (fun edge => ‖(state.1 edge.1).2‖ ^ 2)
      (fun edge => ‖(state.1 edge.1).2‖ ^ 2) (fun _ => rfl)).trans
        (Finset.sum_coe_sort N.bottomEndEdges (fun edge => ‖(state.1 edge).2‖ ^ 2))
  have gaussian : (∏ edge : N.BottomEnd, ENNReal.ofReal (Real.exp (-beta * ‖(state.1 edge.1).2‖ ^ 2))) =
      ENNReal.ofReal (Real.exp (-beta * ∑ edge ∈ N.bottomEndEdges, ‖(state.1 edge).2‖ ^ 2)) := by
    rw [← energy, Finset.mul_sum, Real.exp_sum]
    exact (ENNReal.ofReal_prod_of_nonneg (fun _ _ => (Real.exp_pos _).le)).symm
  calc
    _ ≤ ∏ edge, ENNReal.ofReal (Real.exp (-beta * ‖(state.1 edge.1).2‖ ^ 2)) * coefficient edge :=
      Finset.prod_le_prod (fun edge _ => one edge)
    _ = _ := by rw [Finset.prod_mul_distrib, gaussian, coefficients, mul_comm]

private theorem bol_tsum_le {I : Type*} [Countable I] {d : ℕ}
    (beta : ℝ) (f : I → PhasePoint d → ℝ≥0∞) :
    bolNorm beta (fun phase => ∑' index, f index phase) ≤ ∑' index, bolNorm beta (f index) := by
  calc
    _ ≤ ∑' cell : Fin d → ℤ, ∑' index, bolLocalSup beta (f index) cell := by
      apply ENNReal.tsum_le_tsum
      intro cell
      apply iSup_le
      intro phase
      change maxwellianWeight beta phase.1 * (∑' index, f index phase.1) ≤ _
      rw [← ENNReal.tsum_mul_left]
      apply ENNReal.tsum_le_tsum
      intro index
      exact le_iSup (fun point : {z : PhasePoint d //
        ‖z.1 - latticePosition cell‖ ≤ Real.sqrt (d : ℝ)} => bolIntegrand beta (f index) point.1) phase
    _ = _ := ENNReal.tsum_comm

/-- Reuse the original lattice-supremum summation proof for the actual
mixed-input localization in Section 14.3 Point 2. -/
theorem section14_bolNorm_tsum_le {I : Type*} [Countable I] {d : ℕ}
    (beta : ℝ) (f : I → PhasePoint d → ℝ≥0∞) :
    bolNorm beta (fun phase => ∑' index, f index phase) ≤ ∑' index, bolNorm beta (f index) :=
  bol_tsum_le beta f

namespace LabeledMolecule

variable (M : LabeledMolecule)
  (uniqueRoot : MoleculeData.HasUniqueRootLabeledOne M)
  (connected : ∀ line : M.data.incidence.Line,
    HardSphere.definition57ExactComponentOfLine M (M.section14RootLine uniqueRoot) =
      HardSphere.definition57ExactComponentOfLine M line)
  (hasAtom : Nonempty M.data.incidence.Atom)
  (allDescendants : M.data.incidence.descendantsOf
    (M.section14RootAtom uniqueRoot connected hasAtom) = Finset.univ)
  (rhoZero : M.data.incidence.recollisionNumber M.wellFormed.bondOrientation Finset.univ = 0)
  (schedule : (M.section14RootBoundary uniqueRoot connected hasAtom).data.incidence.Definition73AtomLinearization)
  (presentations : (M.section14RootBoundary uniqueRoot connected hasAtom).data.incidence.Definition73AtomBranchPresentationFamily)

variable {d : ℕ}

local notation "B" => (M.section14RootBoundary uniqueRoot connected hasAtom)
local notation "State" => Definition73AllEdgeRealAssociatedVariables d M.data.incidence

include allDescendants rhoZero in
/-- The velocity-cutoff form of the original (14.8), with the actual
product of individual bottom-input Bol norms. The spatial localization
and its summable weights are constructed inside the proof. -/
theorem section14_originalTree_inputProduct_cutoff_bol_bound
    {L : ℕ} (hd : 0 < d) (positiveLayers : 0 < L) {beta : ℝ} (betaPositive : 0 < beta)
    (largeLayers : beta ≤ 40 * (L : ℝ))
    (tau : PositiveLayerWidth) {T : ℝ} (timeBudget : (L : ℝ) * (tau.1 : ℝ) ≤ T)
    (layer : ℕ) (singleLayer : ∀ atom : M.data.incidence.Atom, (M.data.layers.atomLayer atom).1 = layer)
    {epsilon : ℝ} (he : 0 < epsilon) (previous : ℕ) (inRange : previous + 1 ≤ L)
    (query : ℝ) (h : (B).data.incidence.BottomEnd → PhasePoint d → ℝ≥0∞)
    (finite : ∀ edge, bolNorm (Boltzmann.layerBeta L beta previous) (h edge) ≠ ⊤)
    (Q : State → ℝ≥0∞)
    (inputBound : ∀ state, Q state ≤ ∏ edge, h edge (state.1 edge.1))
    {R : ℝ} (nonnegativeR : 0 ≤ R)
    (supported : ∀ state, Q state ≠ 0 →
      state.2 ∈ definition73RealAssociatedTimeDomain (B).data.layers tau ∧
      ∀ edge, ‖(state.1 edge).2‖ ≤ R) :
    let c := 4 + ActualAncestorWeightSummability.ancestorWeightConstant
    let C := c * Real.exp (2 * c ^ 3)
    let radius := (2 * (((layer : ℝ) + 1) * (tau.1 : ℝ)) * M.data.incidence.atomCount + |query|) * R + Real.sqrt (d : ℝ)
    bolNorm (section14IntermediateBeta L beta previous)
      (M.section14OriginalTreeRetainedDensity uniqueRoot connected hasAtom schedule presentations epsilon query Q) ≤
      (((2 * (Int.ceil (radius + ((d : ℝ) + 1))).toNat + 1) ^ d : ℕ) : ℝ≥0∞) *
        ((∏ edge, bolNorm (Boltzmann.layerBeta L beta previous) (h edge)) *
          (Estimates.collisionLocalizationMass (9 * beta / 20) d ^ M.data.incidence.atomCount *
            ENNReal.ofReal ((C * Real.sqrt (40 * T / beta) * Real.sqrt (tau.1 : ℝ)) ^ M.data.incidence.atomCount))) := by
  dsimp only
  let initial := Boltzmann.layerBeta L beta previous
  let root := (B).wellFormed.lineEndWellFormed.bottomEndOf (M.section14RootLine uniqueRoot)
  let A := rootCellWeight initial h root
  let region := fun cell : Fin d → ℤ => {state : State |
    state.2 ∈ definition73RealAssociatedTimeDomain (B).data.layers tau ∧
    (∀ edge, ‖(state.1 edge).2‖ ≤ R) ∧
    ‖(state.1 root.1).1 - latticePosition cell‖ ≤ Real.sqrt (d : ℝ)}
  let gaussian := fun state : State => ENNReal.ofReal (Real.exp (-initial *
    ∑ edge ∈ (B).data.incidence.bottomEndEdges, ‖(state.1 edge).2‖ ^ 2))
  let localized := fun cell (state : State) => if state ∈ region cell then ENNReal.ofReal (A cell).toReal * gaussian state else 0
  have finiteA (cell) : A cell ≠ ⊤ := rootCellWeight_ne_top initial h finite root cell
  have hregion (cell) : MeasurableSet (region cell) := by
    have clocks : MeasurableSet {state : State | state.2 ∈ definition73RealAssociatedTimeDomain (B).data.layers tau} :=
      (measurableSet_definition73RealAssociatedTimeDomain (B).data.layers tau).preimage measurable_snd
    have velocity : MeasurableSet {state : State | ∀ edge, ‖(state.1 edge).2‖ ≤ R} := by
      simp only [Set.ofPred_forall]
      exact MeasurableSet.iInter (fun edge => measurableSet_le (by fun_prop) measurable_const)
    have position : MeasurableSet {state : State |
        ‖(state.1 root.1).1 - latticePosition cell‖ ≤ Real.sqrt (d : ℝ)} :=
      measurableSet_le (show Measurable (fun state : State =>
        ‖(state.1 root.1).1 - latticePosition cell‖) by fun_prop) measurable_const
    exact clocks.inter (velocity.inter position)
  have hlocalized (cell) : Measurable (localized cell) :=
    (measurable_const.mul (show Measurable gaussian by dsimp only [gaussian]; fun_prop)).piecewise (hregion cell) measurable_const
  have localSupported (cell) (state : State) (nonzero : localized cell state ≠ 0) : state ∈ region cell := by
    by_contra outside
    exact nonzero (ite_eq_right outside)
  have localGaussian (cell) (state : State) : localized cell state ≤ ENNReal.ofReal (A cell).toReal * gaussian state := by
    dsimp only [localized]
    split_ifs <;> simp only [le_refl, zero_le]
  have pointwise (state : State) : Q state ≤ ∑' cell, localized cell state := by
    by_cases zero : Q state = 0
    · rw [zero]
      exact zero_le
    obtain ⟨domain, velocity⟩ := supported state zero
    obtain ⟨cell, inside⟩ := Estimates.latticeBallsCover_all_dimensions d (state.1 root.1).1
    have member : state ∈ region cell := ⟨domain, velocity, inside⟩
    calc
      _ ≤ A cell * gaussian state := (inputBound state).trans (input_product_cell initial h root state cell inside)
      _ = localized cell state := by rw [show localized cell state = _ from ite_eq_left member, ENNReal.ofReal_toReal (finiteA cell)]
      _ ≤ _ := ENNReal.le_tsum (f := fun c => localized c state) cell
  let density : (State → ℝ≥0∞) → PhasePoint d → ℝ≥0∞ :=
    M.section14OriginalTreeRetainedDensity uniqueRoot connected hasAtom schedule presentations epsilon query
  have densityBound (phase : PhasePoint d) : density Q phase ≤ ∑' cell, density (localized cell) phase := by
    let prefactor := ENNReal.ofReal (definition73AssociatedEpsilonFactor d (B).data.incidence epsilon)
    let source : Measure State := retainedFixedTopKernel schedule (B).wellFormed.linePathWellFormed presentations epsilon
      (fun _ => freeTransport (-query) phase)
    calc
      _ ≤ prefactor * ∫⁻ state, ∑' cell, localized cell state ∂source := mul_le_mul_right (lintegral_mono pointwise) prefactor
      _ = prefactor * ∑' cell, ∫⁻ state, localized cell state ∂source :=
        congrArg (fun value => prefactor * value) (lintegral_tsum (fun cell => (hlocalized cell).aemeasurable))
      _ = _ := ENNReal.tsum_mul_left.symm
  let c := 4 + ActualAncestorWeightSummability.ancestorWeightConstant
  let C := c * Real.exp (2 * c ^ 3)
  let K := Estimates.collisionLocalizationMass (9 * beta / 20) d ^ M.data.incidence.atomCount *
    ENNReal.ofReal ((C * Real.sqrt (40 * T / beta) * Real.sqrt (tau.1 : ℝ)) ^ M.data.incidence.atomCount)
  let radius := (2 * (((layer : ℝ) + 1) * (tau.1 : ℝ)) * M.data.incidence.atomCount + |query|) * R + Real.sqrt (d : ℝ)
  let count : ℝ≥0∞ := (((2 * (Int.ceil (radius + ((d : ℝ) + 1))).toNat + 1) ^ d : ℕ) : ℝ≥0∞)
  have localBound (cell) : bolNorm (section14IntermediateBeta L beta previous) (density (localized cell)) ≤ count * (A cell * K) := by
    have actual := M.section14_originalTree_localized_bol_bound uniqueRoot connected hasAtom allDescendants rhoZero
      schedule presentations hd positiveLayers betaPositive largeLayers tau timeBudget layer singleLayer he previous inRange
      query (A cell).toReal (localized cell) (localGaussian cell) cell nonnegativeR (Real.sqrt_nonneg _) (localSupported cell)
    exact actual.trans_eq (by rw [ENNReal.ofReal_toReal (finiteA cell)])
  calc
    _ ≤ bolNorm (section14IntermediateBeta L beta previous) (fun phase => ∑' cell, density (localized cell) phase) :=
      bolNorm_mono densityBound
    _ ≤ ∑' cell, bolNorm (section14IntermediateBeta L beta previous) (density (localized cell)) := bol_tsum_le _ _
    _ ≤ ∑' cell, count * (A cell * K) := ENNReal.tsum_le_tsum localBound
    _ = count * ((∑' cell, A cell) * K) := by rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_right]
    _ = _ := congrArg (fun value => count * (value * K)) (rootCellWeight_sum initial h root)

end LabeledMolecule

end

end Boltzmann.Molecule
