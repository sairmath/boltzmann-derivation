module

public import Boltzmann.Estimates.ActualForestBlockGaussian
public import Boltzmann.Molecule.ActualAlternatingForestOriginalBoundary
public import Boltzmann.Estimates.ActualWholeEndEnergyBalance

/-!
# The original Gaussian product on the same alternating forest partition

Locked arXiv:2408.07818v3, printed92--93, equation(9.96).
The partition is an explicit input to this finite-product consumer, so the
clock estimate and velocity estimate can use the SAME constructed blocks.
C1688 supplies its original-boundary property without an extra geometric
assumption. The prefactor is fixed before the velocity is quantified.

An incident edge of a block on its controlled side cannot be a crossing
bond: original boundary orientation and same-side incidence uniqueness
would put its omitted endpoint back in the block. For either fixed side,
disjoint atom blocks charge each original incident end at most once.
The two side sums are bounded by ALL original top and bottom end energies.
Whole-end energy conservation, with empty ends retained on both sides,
then turns the block Gaussians at gamma/2 into the original bottom Gaussian.

Only literal local energy conservation is used, not momentum. There is no
new source identity, arbitrary weight replacement, or assumed boundary-sum
law. Isolated empty edges are never charged to blocks and are retained by
nonnegative enlargement in the final original-end Gaussian.

-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualForestGaussianProduct

open Classical
open scoped BigOperators
open ActualAlternatingForestPartition ActualAlternatingForestOriginalBoundary

noncomputable section

attribute [local instance] Classical.propDecidable

private def controlledSide (upwards : Bool) : Side :=
  if upwards then .top else .bottom

private def incidentOriginalEnds (M : RawIncidence)
    (entry : Bool × Finset M.Atom) : Finset M.Edge :=
  (M.endEdgesOnSide (controlledSide entry.1)).filter fun edge =>
    ∃ atom ∈ entry.2, M.EdgeAtAtomOnSide atom (controlledSide entry.1) edge

/-- The exact original descendant/ancestor denominator used by the clock
estimate on this same block, without a newly chosen partition or naming. -/
def blockClockFactor (M : RawIncidence) (entry : Bool × Finset M.Atom) : ℝ :=
  ∏ atom ∈ entry.2,
    ((if entry.1 then M.ancestorsIn entry.2 atom else M.descendantsIn entry.2 atom).card : ℝ)

/-- A velocity-independent prefactor for the specified original partition.
The universal scalar is the one already proved for each actual block. -/
def forestGaussianPrefactor (M : RawIncidence)
    (pieces : Finset (Bool × Finset M.Atom)) (gamma : ℝ) : ℝ :=
  let c := 4 + ActualAncestorWeightSummability.ancestorWeightConstant
  let C := c * Real.exp (2 * c ^ 3)
  ∏ entry ∈ pieces, blockClockFactor M entry ^ (5 / 6 : ℝ) *
    (C / Real.sqrt (gamma / 2)) ^ entry.2.card

private theorem controlled_crossing_impossible
    (data : MoleculeData) (wellFormed : data.WellFormed)
    (entry : Bool × Finset data.incidence.Atom) (boundary : OriginalBoundary data.incidence entry)
    {inside : data.incidence.Atom} (insideMember : inside ∈ entry.2)
    {edge : data.incidence.Edge}
    (incident : data.incidence.EdgeAtAtomOnSide inside (controlledSide entry.1) edge) :
    ¬ BondCrossesAtomSubmolecule data entry.2 edge := by
  intro crossing
  obtain ⟨port, portMember, omitted⟩ := crossing.2.2
  have portEdge : data.incidence.portEdge port = edge :=
    (data.incidence.mem_portsOfEdge edge port).mp portMember
  have omittedIncident : data.incidence.EdgeAtAtomOnSide
      (data.incidence.portAtom port) (data.incidence.portSide port) edge :=
    (data.incidence.edgeAtAtomOnSide_iff _ _ _).mpr ⟨port, rfl, rfl, portEdge⟩
  have notSameSide : data.incidence.portSide port ≠ controlledSide entry.1 := by
    intro same
    rw [same] at omittedIncident
    have equal := wellFormed.linePathWellFormed.eq_atom_of_edgeAtAtomOnSide
      incident omittedIncident
    exact omitted (equal ▸ insideMember)
  rcases entry with ⟨upwards, selected⟩
  cases upwards with
  | false =>
      have portSide : data.incidence.portSide port = .top := by
        cases side : data.incidence.portSide port with
        | bottom => exact False.elim (notSameSide side)
        | top => rfl
      rw [portSide] at omittedIncident
      have via : data.incidence.ParentVia edge inside (data.incidence.portAtom port) :=
        ⟨crossing.1, incident, omittedIncident⟩
      have reverse : data.incidence.ParentVia edge (data.incidence.portAtom port) inside :=
        boundary inside insideMember _ omitted edge (Or.inl via)
      have equal := wellFormed.linePathWellFormed.eq_atom_of_edgeAtAtomOnSide
        incident reverse.2.1
      exact omitted (equal ▸ insideMember)
  | true =>
      have portSide : data.incidence.portSide port = .bottom := by
        cases side : data.incidence.portSide port with
        | bottom => rfl
        | top => exact False.elim (notSameSide side)
      rw [portSide] at omittedIncident
      have via : data.incidence.ParentVia edge (data.incidence.portAtom port) inside :=
        ⟨crossing.1, omittedIncident, incident⟩
      have reverse : data.incidence.ParentVia edge inside (data.incidence.portAtom port) :=
        boundary inside insideMember _ omitted edge (Or.inr via)
      have equal := wellFormed.linePathWellFormed.eq_atom_of_edgeAtAtomOnSide
        incident reverse.2.2
      exact omitted (equal ▸ insideMember)

private theorem named_boundary_sum_eq_original
    {d : ℕ} (data : MoleculeData) (wellFormed : data.WellFormed)
    (entry : Bool × Finset data.incidence.Atom) (boundary : OriginalBoundary data.incidence entry)
    (velocity : data.incidence.Edge → Velocity d) :
    (∑ edge : RetainedSubmoleculeEdge data entry.2,
      if (data.incidence.IsEndOnSide (controlledSide entry.1) edge.1 ∨
          BondCrossesAtomSubmolecule data entry.2 edge.1) ∧
          ∃ atom ∈ entry.2, data.incidence.EdgeAtAtomOnSide atom (controlledSide entry.1) edge.1
      then ‖velocity edge.1‖ ^ 2 else 0) =
      ∑ edge ∈ incidentOriginalEnds data.incidence entry, ‖velocity edge‖ ^ 2 := by
  rw [← Finset.sum_filter]
  refine Finset.sum_bij (fun edge _ => edge.1) ?_ ?_ ?_ ?_
  · intro edge member
    obtain ⟨_, endsOrCrossing, atom, atomMember, incident⟩ := Finset.mem_filter.mp member
    have ends : data.incidence.IsEndOnSide (controlledSide entry.1) edge.1 :=
      endsOrCrossing.resolve_right
        (controlled_crossing_impossible data wellFormed entry boundary atomMember incident)
    exact Finset.mem_filter.mpr ⟨ends, atom, atomMember, incident⟩
  · intro first _ second _ equal
    exact Subtype.ext equal
  · intro edge member
    obtain ⟨ends, atom, atomMember, incident⟩ := Finset.mem_filter.mp member
    obtain ⟨port, portAtom, _portSide, portEdge⟩ :=
      (data.incidence.edgeAtAtomOnSide_iff _ _ _).mp incident
    have meets : EdgeMeetsAtomSubmolecule data entry.2 edge :=
      ⟨port, portEdge, portAtom.symm ▸ atomMember⟩
    refine ⟨⟨edge, meets⟩, Finset.mem_filter.mpr ?_, rfl⟩
    exact ⟨Finset.mem_univ _, Or.inl ends, atom, atomMember, incident⟩
  · intro edge _
    rfl

private theorem same_side_ends_disjoint
    (M : RawIncidence) (hpath : M.LinePathWellFormed)
    (pieces : Finset (Bool × Finset M.Atom))
    (disjoint : Set.PairwiseDisjoint (↑pieces : Set (Bool × Finset M.Atom)) Prod.snd) (upwards : Bool) :
    Set.PairwiseDisjoint (↑(pieces.filter fun entry => entry.1 = upwards) : Set (Bool × Finset M.Atom))
      (incidentOriginalEnds M) := by
  intro first firstMem second secondMem different
  apply Finset.disjoint_left.mpr
  intro edge firstEdge secondEdge
  obtain ⟨firstIn, firstSide⟩ := Finset.mem_filter.mp firstMem
  obtain ⟨secondIn, secondSide⟩ := Finset.mem_filter.mp secondMem
  obtain ⟨_, firstAtom, firstAtomMem, firstIncident⟩ := Finset.mem_filter.mp firstEdge
  obtain ⟨_, secondAtom, secondAtomMem, secondIncident⟩ := Finset.mem_filter.mp secondEdge
  rw [firstSide] at firstIncident
  rw [secondSide] at secondIncident
  have equal := hpath.eq_atom_of_edgeAtAtomOnSide firstIncident secondIncident
  exact (Finset.disjoint_left.mp (disjoint firstIn secondIn different))
    firstAtomMem (equal.symm ▸ secondAtomMem)

private theorem original_boundary_energy_sum_le
    {d : ℕ} (M : RawIncidence) (hpath : M.LinePathWellFormed)
    (pieces : Finset (Bool × Finset M.Atom))
    (disjoint : Set.PairwiseDisjoint (↑pieces : Set (Bool × Finset M.Atom)) Prod.snd)
    (velocity : M.Edge → Velocity d) :
    (∑ entry ∈ pieces, ∑ edge ∈ incidentOriginalEnds M entry, ‖velocity edge‖ ^ 2) ≤
      (∑ edge ∈ M.bottomEndEdges, ‖velocity edge‖ ^ 2) +
        ∑ edge ∈ M.topEndEdges, ‖velocity edge‖ ^ 2 := by
  have bySide : ∀ upwards : Bool,
      (∑ entry ∈ pieces.filter (fun entry => entry.1 = upwards),
        ∑ edge ∈ incidentOriginalEnds M entry, ‖velocity edge‖ ^ 2) ≤
        ∑ edge ∈ M.endEdgesOnSide (controlledSide upwards), ‖velocity edge‖ ^ 2 := by
    intro upwards
    rw [← Finset.sum_biUnion (same_side_ends_disjoint M hpath pieces disjoint upwards)]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro edge member
      obtain ⟨entry, entryMem, edgeMem⟩ := Finset.mem_biUnion.mp member
      have sideEqual := (Finset.mem_filter.mp entryMem).2
      have ends := (Finset.mem_filter.mp edgeMem).1
      simpa only [sideEqual] using ends
    · intro edge _ _
      exact sq_nonneg _
  calc
    _ = ∑ upwards : Bool, ∑ entry ∈ pieces.filter (fun entry => entry.1 = upwards),
          ∑ edge ∈ incidentOriginalEnds M entry, ‖velocity edge‖ ^ 2 :=
      (Finset.sum_fiberwise pieces Prod.fst _).symm
    _ ≤ ∑ upwards : Bool,
        ∑ edge ∈ M.endEdgesOnSide (controlledSide upwards), ‖velocity edge‖ ^ 2 :=
      Finset.sum_le_sum (fun upwards _ => bySide upwards)
    _ = _ := by simp [controlledSide, RawIncidence.bottomEndEdges,
        RawIncidence.topEndEdges, add_comm]

private theorem block_gaussian_on_original_ends
    {d : ℕ} (data : MoleculeData) (wellFormed : data.WellFormed)
    (forest : data.incidence.NoBondCycle)
    (entry : Bool × Finset data.incidence.Atom)
    (properties : BlockProperties data.incidence entry)
    (boundary : OriginalBoundary data.incidence entry)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (velocity : data.incidence.Edge → Velocity d)
    (localEnergy : ∀ atom : data.incidence.Atom,
      ‖velocity ((presentations atom).bottomEdgeAtSlot 0)‖ ^ 2 +
          ‖velocity ((presentations atom).bottomEdgeAtSlot 1)‖ ^ 2 =
        ‖velocity ((presentations atom).topEdgeAtSlot 0)‖ ^ 2 +
          ‖velocity ((presentations atom).topEdgeAtSlot 1)‖ ^ 2)
    {gamma : ℝ} (gammaPositive : 0 < gamma) (gammaLeOne : gamma ≤ 1) :
    let c := 4 + ActualAncestorWeightSummability.ancestorWeightConstant
    let C := c * Real.exp (2 * c ^ 3)
    let B := blockClockFactor data.incidence entry ^ (5 / 6 : ℝ) *
      (C / Real.sqrt gamma) ^ entry.2.card
    1 ≤ B ∧
      (∏ atom ∈ entry.2, (1 + ‖velocity ((presentations atom).bottomEdgeAtSlot 0) -
        velocity ((presentations atom).bottomEdgeAtSlot 1)‖)) ≤
        B * Real.exp (gamma *
          ∑ edge ∈ incidentOriginalEnds data.incidence entry, ‖velocity edge‖ ^ 2) := by
  have branching : match controlledSide entry.1 with
      | .bottom => ∀ {child first second : RetainedSubmoleculeAtom data entry.2},
          data.incidence.Parent first.1 child.1 → data.incidence.Parent second.1 child.1 →
            first = second
      | .top => ∀ {parent first second : RetainedSubmoleculeAtom data entry.2},
          data.incidence.Parent parent.1 first.1 → data.incidence.Parent parent.1 second.1 →
            first = second := by
    rcases entry with ⟨upwards, selected⟩
    cases upwards <;> exact properties.2.2
  have result := ActualForestBlockGaussian.original_product_le_named_block_gaussian
    data wellFormed forest entry.2 properties.2.1 (controlledSide entry.1) branching
    presentations velocity (fun atom _ => localEnergy atom) gammaPositive gammaLeOne
  dsimp only at result ⊢
  rw [Finset.sum_filter, named_boundary_sum_eq_original data wellFormed entry boundary velocity]
    at result
  rcases entry with ⟨upwards, selected⟩
  cases upwards <;> exact result

/-- The original incoming velocity product on ANY one supplied actual
alternating partition satisfies the Gaussian estimate (9.96). The partition
is not re-chosen here: apply this to the very same pieces as the projected
clock theorem. The explicit prefactor precedes the velocity quantifier.
Only local energy is assumed, and the final sum includes ALL original
bottom ends, including isolated empty ends. -/
theorem gaussian_product_on_same_partition
    {d : ℕ} (data : MoleculeData) (wellFormed : data.WellFormed)
    (forest : data.incidence.NoBondCycle)
    (pieces : Finset (Bool × Finset data.incidence.Atom))
    (cover : pieces.biUnion Prod.snd = Finset.univ)
    (disjoint : Set.PairwiseDisjoint (↑pieces : Set (Bool × Finset data.incidence.Atom)) Prod.snd)
    (properties : ∀ entry ∈ pieces, BlockProperties data.incidence entry)
    (boundaries : ∀ entry ∈ pieces, OriginalBoundary data.incidence entry)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    {gamma : ℝ} (gammaPositive : 0 < gamma) (gammaLeOne : gamma ≤ 1) :
    let B := forestGaussianPrefactor data.incidence pieces gamma
    1 ≤ B ∧ ∀ velocity : data.incidence.Edge → Velocity d,
      (∀ atom : data.incidence.Atom,
        ‖velocity ((presentations atom).bottomEdgeAtSlot 0)‖ ^ 2 +
            ‖velocity ((presentations atom).bottomEdgeAtSlot 1)‖ ^ 2 =
          ‖velocity ((presentations atom).topEdgeAtSlot 0)‖ ^ 2 +
            ‖velocity ((presentations atom).topEdgeAtSlot 1)‖ ^ 2) →
      (∏ atom : data.incidence.Atom,
        (1 + ‖velocity ((presentations atom).bottomEdgeAtSlot 0) -
          velocity ((presentations atom).bottomEdgeAtSlot 1)‖)) ≤
        B * Real.exp (gamma * ∑ edge ∈ data.incidence.bottomEndEdges, ‖velocity edge‖ ^ 2) := by
  let c := 4 + ActualAncestorWeightSummability.ancestorWeightConstant
  let C := c * Real.exp (2 * c ^ 3)
  let blockB := fun entry : Bool × Finset data.incidence.Atom =>
    blockClockFactor data.incidence entry ^ (5 / 6 : ℝ) *
      (C / Real.sqrt (gamma / 2)) ^ entry.2.card
  have halfPositive : 0 < gamma / 2 := by positivity
  have halfLeOne : gamma / 2 ≤ 1 := by linarith
  have blockOne : ∀ entry ∈ pieces, 1 ≤ blockB entry := by
    intro entry member
    exact (block_gaussian_on_original_ends data wellFormed forest entry
      (properties entry member) (boundaries entry member) presentations
      (fun _ => (0 : Velocity d)) (fun _ => by simp) halfPositive halfLeOne).1
  have prefactorOne : 1 ≤ ∏ entry ∈ pieces, blockB entry := Finset.one_le_prod₀ blockOne
  refine ⟨prefactorOne, ?_⟩
  intro velocity localEnergy
  let blockEnergy := fun entry : Bool × Finset data.incidence.Atom =>
    ∑ edge ∈ incidentOriginalEnds data.incidence entry, ‖velocity edge‖ ^ 2
  have blockEstimate : ∀ entry ∈ pieces,
      (∏ atom ∈ entry.2, (1 + ‖velocity ((presentations atom).bottomEdgeAtSlot 0) -
        velocity ((presentations atom).bottomEdgeAtSlot 1)‖)) ≤
        blockB entry * Real.exp ((gamma / 2) * blockEnergy entry) := by
    intro entry member
    exact (block_gaussian_on_original_ends data wellFormed forest entry
      (properties entry member) (boundaries entry member) presentations velocity localEnergy
      halfPositive halfLeOne).2
  have energySum : (∑ entry ∈ pieces, blockEnergy entry) ≤
      2 * ∑ edge ∈ data.incidence.bottomEndEdges, ‖velocity edge‖ ^ 2 := by
    have estimate := original_boundary_energy_sum_le data.incidence wellFormed.linePathWellFormed
      pieces disjoint velocity
    rw [ActualWholeEndEnergyBalance.sum_topEnd_energy_eq_sum_bottomEnd_energy
      data.incidence wellFormed.linePathWellFormed presentations velocity localEnergy] at estimate
    dsimp only [blockEnergy]
    linarith
  have exponent : (∑ entry ∈ pieces, (gamma / 2) * blockEnergy entry) ≤
      gamma * ∑ edge ∈ data.incidence.bottomEndEdges, ‖velocity edge‖ ^ 2 := by
    rw [← Finset.mul_sum]
    have multiplied := mul_le_mul_of_nonneg_left energySum halfPositive.le
    nlinarith
  calc
    _ = ∏ entry ∈ pieces, ∏ atom ∈ entry.2,
        (1 + ‖velocity ((presentations atom).bottomEdgeAtSlot 0) -
          velocity ((presentations atom).bottomEdgeAtSlot 1)‖) := by
      rw [← Finset.prod_biUnion disjoint, cover]
    _ ≤ ∏ entry ∈ pieces, blockB entry * Real.exp ((gamma / 2) * blockEnergy entry) :=
      Finset.prod_le_prod₀
        (fun entry _ => Finset.prod_nonneg (fun _ _ => add_nonneg zero_le_one (norm_nonneg _)))
        blockEstimate
    _ = (∏ entry ∈ pieces, blockB entry) *
        Real.exp (∑ entry ∈ pieces, (gamma / 2) * blockEnergy entry) := by
      rw [Finset.prod_mul_distrib, ← Real.exp_sum]
    _ ≤ (∏ entry ∈ pieces, blockB entry) *
        Real.exp (gamma * ∑ edge ∈ data.incidence.bottomEndEdges, ‖velocity edge‖ ^ 2) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr exponent) (by linarith)
    _ = _ := rfl

end

end Boltzmann.Molecule.ActualForestGaussianProduct
