module

public import Boltzmann.Molecule.ActualForestBlockClockTransport
public import Boltzmann.Molecule.ActualOriginalAncestorClockBounds

/-!
# Original projected clocks of a surviving ancestor block

Locked arXiv:2408.07818v3, printed92--93, Proposition9.8 part2,
Figure17 and equation(9.97). The upside-down block is the literal
surviving ancestor set, with original atom labels, layers and Parent
inequalities. No new reversal of the original clock domain is defined.

The existing arbitrary-block chart identifies its projection volume
with that of the actual finite-named raw restriction. Forest path
convexity identifies named ancestors with the original surviving
ancestors. The proved rooted-block lemma derives one-child uniqueness
ONLY inside this block, and the original upside-down clock theorem
already supplies its time-reflection measure argument and factorial
estimate. Thus neither a global one-child condition nor a new volume
law or target well-formedness certificate is supplied.

Single-layer membership is required only on the displayed block. Every
omitted clock in the block remains part of the full existential witness,
and the final count removes precisely the original omitted intersection.
Empty retained carriers are included. Alternating partition coverage,
multilayer assembly, source kernels and full Proposition9.8 remain outside
this local clock estimate.

-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualForestAncestorBlockClock

open Classical MeasureTheory Set MoleculeData
open ActualPartitionProjectedClockVolume ActualForestBlockClockTransport
open scoped ENNReal BigOperators

noncomputable section

private theorem mem_ancestorsIn_iff_ancestor
    (M : RawIncidence) (selected : Finset M.Atom) (root atom : M.Atom) :
    atom ∈ M.ancestorsIn selected root ↔ atom ∈ selected ∧ M.IsAncestor atom root := by
  rw [M.mem_ancestorsIn, M.isAncestor_iff_eq_or_precedes]
  exact and_congr Iff.rfl (or_congr eq_comm Iff.rfl)

private theorem named_ancestor_iff
    (data : MoleculeData) (hWF : data.WellFormed)
    (acyclic : data.incidence.ParentAcyclic) (forest : data.incidence.NoBondCycle)
    (selected : Finset data.incidence.Atom)
    (connected : (data.incidence.bondSimpleGraph selected).Preconnected)
    (first last : RetainedSubmoleculeAtom data selected) :
    (data.allLineAtomPrefixRawIncidence selected).IsAncestor
        (data.allLineAtomPrefixAtomEquivIdentity selected first)
        (data.allLineAtomPrefixAtomEquivIdentity selected last) ↔
      data.incidence.IsAncestor first.1 last.1 := by
  let e := data.allLineAtomPrefixAtomEquivIdentity selected
  constructor
  · intro chain
    change Relation.ReflTransGen _ (e first) (e last) at chain
    change Relation.ReflTransGen data.incidence.Parent first.1 last.1
    simpa only [Function.onFun, e, Equiv.symm_apply_apply] using
      chain.lift (fun atom => (e.symm atom).1)
        (fun parent child relation =>
          data.allLineAtomPrefixRawIncidence_parent_decode selected parent child relation)
  · intro chain
    have inside :=
      (ActualForestPathConvexity.isDescendant_iff_restricted_parent
        data.incidence acyclic forest selected connected first last).mp chain
    exact inside.lift e (fun parent child relation =>
      (named_parent_iff data hWF selected parent child).mpr relation)

private theorem named_ancestor_card
    (data : MoleculeData) (hWF : data.WellFormed)
    (acyclic : data.incidence.ParentAcyclic) (forest : data.incidence.NoBondCycle)
    (selected : Finset data.incidence.Atom)
    (connected : (data.incidence.bondSimpleGraph selected).Preconnected)
    (atom : RetainedSubmoleculeAtom data selected) :
    ((data.allLineAtomPrefixRawIncidence selected).ancestorsOf
      (data.allLineAtomPrefixAtomEquivIdentity selected atom)).card =
      (data.incidence.ancestorsIn selected atom.1).card := by
  let N := data.allLineAtomPrefixRawIncidence selected
  let e := data.allLineAtomPrefixAtomEquivIdentity selected
  symm
  apply Finset.card_bij
    (fun original member => e ⟨original,
      data.incidence.ancestorsIn_subset selected atom.1 member⟩)
  · intro original member
    exact (N.mem_ancestorsOf _ _).mpr
      ((named_ancestor_iff data hWF acyclic forest selected connected _ atom).mpr
        ((mem_ancestorsIn_iff_ancestor data.incidence selected atom.1 original).mp member).2)
  · intro first firstMember second secondMember equal
    exact congrArg Subtype.val (e.injective equal)
  · intro named member
    refine ⟨(e.symm named).1, ?_, e.apply_symm_apply named⟩
    apply (mem_ancestorsIn_iff_ancestor data.incidence selected atom.1 _).mpr
    refine ⟨(e.symm named).2, ?_⟩
    apply (named_ancestor_iff data hWF acyclic forest selected connected
      (e.symm named) atom).mp
    simpa only [e, Equiv.apply_symm_apply] using (N.mem_ancestorsOf _ _).mp member

/-- The upside-down projected estimate on a literal surviving forest
block, with original ancestor counts and original omitted coordinates. -/
theorem volume_ancestorBlock_projection_le_factorial_quotient
    (data : MoleculeData) (hWF : data.WellFormed)
    (acyclic : data.incidence.ParentAcyclic) (forest : data.incidence.NoBondCycle)
    (carrier : Finset data.incidence.Atom)
    (connected : (data.incidence.bondSimpleGraph carrier).Preconnected)
    (root : data.incidence.Atom) (rootMember : root ∈ carrier)
    (tau : PositiveLayerWidth) (layer : ℕ)
    (singleLayer : ∀ atom ∈ data.incidence.ancestorsIn carrier root,
      (data.layers.atomLayer atom).1 = layer)
    (omitted : Finset data.incidence.Atom) :
    let block := data.incidence.ancestorsIn carrier root
    volume (projectedBlockClockDomain data.layers tau block omitted) ≤
      ENNReal.ofReal
        ((tau.1 : ℝ) ^ (block.card - (block ∩ omitted).card) /
          (∏ atom ∈ block, ((data.incidence.ancestorsIn block atom).card : ℝ)) *
          (block.card.factorial : ℝ) /
          ((block.card - (block ∩ omitted).card).factorial : ℝ)) := by
  let M := data.incidence
  let block := M.ancestorsIn carrier root
  let N := data.allLineAtomPrefixRawIncidence block
  let e := data.allLineAtomPrefixAtomEquivIdentity block
  let removed : Finset N.Atom := Finset.univ.filter fun atom => (e.symm atom).1 ∈ omitted
  have rootInBlock : root ∈ block := M.mem_ancestorsIn_self rootMember
  let namedRoot : N.Atom := e ⟨root, rootInBlock⟩
  have structureFacts := ActualForestRootedBlocks.ancestorsIn_nonempty_preconnected_oneChild
    M acyclic forest carrier connected root rootMember
  have namedAcyclic : N.ParentAcyclic :=
    data.allLineAtomPrefixRawIncidence_parentAcyclic block acyclic
  have namedOneChild : ∀ {parent first second : N.Atom},
      N.Parent parent first → N.Parent parent second → first = second := by
    intro parent first second firstChild secondChild
    apply e.symm.injective
    exact structureFacts.2.2
      (data.allLineAtomPrefixRawIncidence_parent_decode block parent first firstChild)
      (data.allLineAtomPrefixRawIncidence_parent_decode block parent second secondChild)
  have allAncestors : N.ancestorsOf namedRoot = Finset.univ := by
    apply Finset.eq_univ_of_forall
    intro atom
    apply (N.mem_ancestorsOf _ _).mpr
    have original := (mem_ancestorsIn_iff_ancestor M carrier root (e.symm atom).1).mp
      (e.symm atom).2
    have path := (named_ancestor_iff data hWF acyclic forest block structureFacts.2.1
      (e.symm atom) ⟨root, rootInBlock⟩).mpr original.2
    simpa only [e, Equiv.apply_symm_apply] using path
  have namedSingleLayer (atom : N.Atom) :
      ((data.allLineAtomPrefixOriginalBoundsLayerData block).atomLayer atom).1 = layer :=
    singleLayer (e.symm atom).1 (e.symm atom).2
  have cardinal : Fintype.card N.Atom = block.card := by
    calc
      _ = Fintype.card (RetainedSubmoleculeAtom data block) := Fintype.card_congr e.symm
      _ = _ := Fintype.card_coe block
  have removedCard : removed.card = (block ∩ omitted).card := by
    symm
    apply Finset.card_bij
      (fun original member => e ⟨original, (Finset.mem_inter.mp member).1⟩)
    · intro original member
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, ?_⟩
      simpa only [e, Equiv.symm_apply_apply] using (Finset.mem_inter.mp member).2
    · intro first firstMember second secondMember equal
      exact congrArg Subtype.val (e.injective equal)
    · intro named member
      refine ⟨(e.symm named).1, Finset.mem_inter.mpr ⟨(e.symm named).2, ?_⟩,
        e.apply_symm_apply named⟩
      exact (Finset.mem_filter.mp member).2
  have denominator :
      (∏ atom : N.Atom, ((N.ancestorsOf atom).card : ℝ)) =
        ∏ atom ∈ block, ((M.ancestorsIn block atom).card : ℝ) := by
    calc
      _ = ∏ atom : RetainedSubmoleculeAtom data block,
          ((M.ancestorsIn block atom.1).card : ℝ) := by
        refine Fintype.prod_equiv e.symm _ _ ?_
        intro atom
        have counts := named_ancestor_card data hWF acyclic forest block
          structureFacts.2.1 (e.symm atom)
        simpa only [e, Equiv.apply_symm_apply] using congrArg (fun count : ℕ => (count : ℝ)) counts
      _ = _ := Finset.prod_coe_sort block (fun atom => ((M.ancestorsIn block atom).card : ℝ))
  calc
    _ = volume (ActualProjectedClockDomain.projectedDomain
        (data.allLineAtomPrefixOriginalBoundsLayerData block) tau removed) :=
      volume_projectedBlockClockDomain_eq_named data hWF block omitted tau
    _ ≤ ENNReal.ofReal
        ((tau.1 : ℝ) ^ (Fintype.card N.Atom - removed.card) /
          (∏ atom : N.Atom, ((N.ancestorsOf atom).card : ℝ)) *
          ((Fintype.card N.Atom).factorial : ℝ) /
          ((Fintype.card N.Atom - removed.card).factorial : ℝ)) :=
      ActualOriginalAncestorClockBounds.volume_projectedDomain_le_ancestor_factorial_quotient
        N namedAcyclic namedOneChild (data.allLineAtomPrefixOriginalBoundsLayerData block)
        tau namedRoot allAncestors layer namedSingleLayer removed
    _ = _ := by rw [cardinal, removedCard, denominator]

end

end Boltzmann.Molecule.ActualForestAncestorBlockClock
