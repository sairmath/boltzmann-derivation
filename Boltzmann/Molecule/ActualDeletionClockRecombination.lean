module

public import Boltzmann.Molecule.ActualSplitDeletionClock
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Recombining the retained and deleted original clock coordinates

Paper page 93, Proposition 9.8, Part 3, equation (9.99). Split the ORIGINAL
atom coordinates into the retained atoms and the removed atoms. A whole
projected-domain witness witnesses both literal projected block domains.
The existing partition projection theorem supplies the volume inequality;
it does not assume independence or discard the existential omitted clocks.

The removed block is contained in the product of its actual original
physical layer intervals. Each interval has width tau, even when the
removed atoms have different layers. Hence the loss is exactly the box
factor tau raised to the number of removed but NOT omitted atoms. The
retained-block factor equals the native split-deletion output's projected
clock volume by the actual scalar-one coordinate correspondence.

No single-layer, forest, C-kind, target well-formedness, finiteness or
clock-volume law is an input. This is a clock projection bound only,
not a factorization of a global source measure.

-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualDeletionClockRecombination

open Classical MeasureTheory Set MoleculeData
open ActualPartitionProjectedClockVolume ActualSplitDeletionClock
open scoped ENNReal BigOperators

noncomputable section

/-- Discarding internal parent constraints bounds any projected original
block by its physical layer box, with one tau factor per retained clock. -/
theorem volume_projectedBlockClockDomain_le_physical_box
    {M : RawIncidence} (layers : LayerData M) (tau : PositiveLayerWidth)
    (block omitted : Finset M.Atom) :
    volume (projectedBlockClockDomain layers tau block omitted) ≤
      ENNReal.ofReal ((tau.1 : ℝ) ^ (block \ omitted).card) := by
  let kept := block \ omitted
  let lower (atom : ↥kept) : ℝ :=
    (((layers.atomLayer atom.1).1 : ℝ) - 1) * (tau.1 : ℝ)
  let upper (atom : ↥kept) : ℝ :=
    ((layers.atomLayer atom.1).1 : ℝ) * (tau.1 : ℝ)
  have contained : projectedBlockClockDomain layers tau block omitted ⊆
      Set.pi Set.univ (fun atom : ↥kept => Set.Ioo (lower atom) (upper atom)) := by
    rintro retained ⟨times, member, equal⟩ atom _
    have window := member.1 atom.1 (Finset.mem_sdiff.mp atom.2).1
    have read : times atom.1 = retained atom := congrFun equal atom
    change lower atom < retained atom ∧ retained atom < upper atom
    simpa only [lower, upper, read] using window
  have width (atom : ↥kept) : upper atom - lower atom = (tau.1 : ℝ) := by
    dsimp only [upper, lower]
    ring
  calc
    _ ≤ volume (Set.pi Set.univ
        (fun atom : ↥kept => Set.Ioo (lower atom) (upper atom))) := measure_mono contained
    _ = ∏ atom : ↥kept, ENNReal.ofReal (upper atom - lower atom) := Real.volume_pi_Ioo
    _ = ∏ _atom : ↥kept, ENNReal.ofReal (tau.1 : ℝ) := by
      apply Finset.prod_congr rfl
      intro atom _
      rw [width]
    _ = ENNReal.ofReal (tau.1 : ℝ) ^ kept.card := by
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_coe]
    _ = ENNReal.ofReal ((tau.1 : ℝ) ^ (block \ omitted).card) :=
      (ENNReal.ofReal_pow (NNReal.coe_nonneg tau.1) kept.card).symm

/-- The original whole projected clock volume is bounded by the native
split-deletion projection times the physical box for the removed,
non-omitted coordinates. Cross-block constraints are relaxed only through
the proved original partition inequality. -/
theorem volume_projectedDomain_le_splitDeletion_mul_removed_box
    (data : MoleculeData) (hdata : data.WellFormed)
    (removed omitted : Finset data.incidence.Atom) (tau : PositiveLayerWidth) :
    let selected := (Finset.univ : Finset data.incidence.Atom) \ removed
    volume (ActualProjectedClockDomain.projectedDomain data.layers tau omitted) ≤
      volume (ActualProjectedClockDomain.projectedDomain
        (data.toyCutOutput hdata selected true).layers tau
        (nativeOmitted data hdata selected omitted)) *
          ENNReal.ofReal ((tau.1 : ℝ) ^ (removed \ omitted).card) := by
  let selected := (Finset.univ : Finset data.incidence.Atom) \ removed
  let block : Bool → Finset data.incidence.Atom :=
    fun choice => if choice then selected else removed
  have cover : (Finset.univ : Finset Bool).biUnion block = Finset.univ := by
    ext atom
    constructor
    · intro _
      exact Finset.mem_univ atom
    · intro _
      by_cases member : atom ∈ removed
      · exact Finset.mem_biUnion.mpr ⟨false, Finset.mem_univ _, by
          change atom ∈ removed
          exact member⟩
      · exact Finset.mem_biUnion.mpr ⟨true, Finset.mem_univ _, by
          change atom ∈ Finset.univ \ removed
          exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, member⟩⟩
  have disjoint : Set.PairwiseDisjoint (↑(Finset.univ : Finset Bool)) block := by
    intro first _ second _ different
    cases first <;> cases second
    · exact False.elim (different rfl)
    · exact Finset.disjoint_sdiff
    · exact Finset.disjoint_sdiff.symm
    · exact False.elim (different rfl)
  have split := volume_projectedDomain_le_block_product
    data.layers tau (Finset.univ : Finset Bool) block cover disjoint omitted
  have split' : volume (ActualProjectedClockDomain.projectedDomain data.layers tau omitted) ≤
      volume (projectedBlockClockDomain data.layers tau selected omitted) *
        volume (projectedBlockClockDomain data.layers tau removed omitted) := by
    rw [Fintype.prod_bool] at split
    exact split
  calc
    _ ≤ volume (projectedBlockClockDomain data.layers tau selected omitted) *
        volume (projectedBlockClockDomain data.layers tau removed omitted) := split'
    _ ≤ volume (projectedBlockClockDomain data.layers tau selected omitted) *
        ENNReal.ofReal ((tau.1 : ℝ) ^ (removed \ omitted).card) :=
      mul_le_mul_right
        (volume_projectedBlockClockDomain_le_physical_box data.layers tau removed omitted) _
    _ = _ := by
      rw [volume_projectedBlockClockDomain_eq_native data hdata selected omitted tau]

end

end Boltzmann.Molecule.ActualDeletionClockRecombination
