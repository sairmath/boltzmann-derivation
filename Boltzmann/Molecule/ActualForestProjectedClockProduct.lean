module

public import Boltzmann.Molecule.ActualAlternatingForestPartition
public import Boltzmann.Molecule.ActualForestAncestorBlockClock
public import Boltzmann.Molecule.ActualAlternatingForestOriginalBoundary

/-!
# Actual alternating forest projected-clock product

Locked arXiv:2408.07818v3, printed92--93, equation(9.97).
The finite cover is constructed by the original forest peeling, not
assumed. Every emitted block is a literal surviving descendant or ancestor
block, so its proved original-label factorial volume bound applies.
The original projected domain is then bounded by the product of these
local bounds. Omitted coordinates remain existential image witnesses.
This is the single-layer forest clock estimate, before multiplication by
the Gaussian prefactor, removal of recollisions and multilayer assembly.
Empty atom carriers are included; no empty edges are erased or integrated.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualForestProjectedClockProduct

open Classical MeasureTheory
open ActualAlternatingForestPartition ActualPartitionProjectedClockVolume
open ActualAlternatingForestOriginalBoundary
open scoped ENNReal BigOperators

noncomputable section

private theorem peeling_blocks_are_rooted
    (M : RawIncidence) {carrier : Finset M.Atom} {upwards : Bool} {root : M.Atom}
    {pieces : Finset (Bool × Finset M.Atom)}
    (trace : Peeling M carrier upwards root pieces)
    (connected : (M.bondSimpleGraph carrier).Preconnected) :
    ∀ entry ∈ pieces, ∃ surviving : Finset M.Atom, ∃ chosen ∈ surviving,
      (M.bondSimpleGraph surviving).Preconnected ∧
        entry.2 = rootedBlock M surviving entry.1 chosen := by
  induction trace with
  | @step carrier upwards root rootMember roots pieces rootMembers attachments absorbed children ih =>
      intro entry member
      rcases Finset.mem_insert.mp member with rfl | inRest
      · exact ⟨carrier, root, rootMember, connected, rfl⟩
      · obtain ⟨component, _, inBranch⟩ := Finset.mem_biUnion.mp inRest
        exact ih component (M.toyBondComponentAtoms_preconnected _ component) entry inBranch

/-- The actual single-layer forest admits a proved finite alternating
partition whose explicit local factorial bounds control every original
clock projection. The partition is chosen BEFORE the omitted atom set. -/
theorem exists_partition_projected_clock_product_bound
    (data : MoleculeData) (wellFormed : data.WellFormed)
    (forest : data.incidence.NoBondCycle) (tau : PositiveLayerWidth)
    (layer : ℕ) (singleLayer : ∀ atom : data.incidence.Atom,
      (data.layers.atomLayer atom).1 = layer) :
    ∃ pieces : Finset (Bool × Finset data.incidence.Atom),
      pieces.biUnion Prod.snd = Finset.univ ∧
      Set.PairwiseDisjoint (↑pieces : Set (Bool × Finset data.incidence.Atom)) Prod.snd ∧
      (∀ entry ∈ pieces, BlockProperties data.incidence entry ∧
        OriginalBoundary data.incidence entry) ∧
      ∀ omitted : Finset data.incidence.Atom,
        volume (ActualProjectedClockDomain.projectedDomain data.layers tau omitted) ≤
          ∏ entry ∈ pieces, ENNReal.ofReal
            ((tau.1 : ℝ) ^ (entry.2.card - (entry.2 ∩ omitted).card) /
              (∏ atom ∈ entry.2,
                ((if entry.1 then data.incidence.ancestorsIn entry.2 atom
                  else data.incidence.descendantsIn entry.2 atom).card : ℝ)) *
              (entry.2.card.factorial : ℝ) /
              ((entry.2.card - (entry.2 ∩ omitted).card).factorial : ℝ)) := by
  let M := data.incidence
  obtain ⟨pieces, cover, disjoint, properties, families, assembled, traces⟩ :=
    exists_forest_alternating_partition M wellFormed.parentAcyclic forest Finset.univ
  have originalBoundary (entry : Bool × Finset M.Atom) (member : entry ∈ pieces) :
      OriginalBoundary M entry := by
    rw [assembled] at member
    obtain ⟨component, _, inFamily⟩ := Finset.mem_biUnion.mp member
    obtain ⟨root, _, trace⟩ := traces component
    exact peeling_component_original_boundary M wellFormed.parentAcyclic forest component
      trace entry inFamily
  refine ⟨pieces, cover, disjoint, fun entry member =>
    ⟨properties entry member, originalBoundary entry member⟩, ?_⟩
  intro omitted
  have localBound (entry : Bool × Finset M.Atom) (member : entry ∈ pieces) :
      volume (projectedBlockClockDomain data.layers tau entry.2 omitted) ≤
        ENNReal.ofReal
          ((tau.1 : ℝ) ^ (entry.2.card - (entry.2 ∩ omitted).card) /
            (∏ atom ∈ entry.2,
              ((if entry.1 then M.ancestorsIn entry.2 atom
                else M.descendantsIn entry.2 atom).card : ℝ)) *
            (entry.2.card.factorial : ℝ) /
            ((entry.2.card - (entry.2 ∩ omitted).card).factorial : ℝ)) := by
    rw [assembled] at member
    obtain ⟨component, _, inFamily⟩ := Finset.mem_biUnion.mp member
    obtain ⟨root, _, trace⟩ := traces component
    obtain ⟨surviving, chosen, chosenMember, connected, shape⟩ :=
      peeling_blocks_are_rooted M trace (M.toyBondComponentAtoms_preconnected _ component)
        entry inFamily
    rcases entry with ⟨upwards, block⟩
    cases upwards with
    | false =>
        simp only [rootedBlock, Bool.false_eq_true, ↓reduceIte] at shape
        subst block
        exact ActualForestBlockClockTransport.volume_descendantBlock_projection_le_factorial_quotient
          data wellFormed wellFormed.parentAcyclic forest surviving connected chosen chosenMember
          tau layer (fun atom _ => singleLayer atom) omitted
    | true =>
        simp only [rootedBlock, ↓reduceIte] at shape
        subst block
        exact ActualForestAncestorBlockClock.volume_ancestorBlock_projection_le_factorial_quotient
          data wellFormed wellFormed.parentAcyclic forest surviving connected chosen chosenMember
          tau layer (fun atom _ => singleLayer atom) omitted
  exact (volume_projectedDomain_le_block_product data.layers tau pieces Prod.snd
    cover disjoint omitted).trans (Finset.prod_le_prod' localBound)

end

end Boltzmann.Molecule.ActualForestProjectedClockProduct
