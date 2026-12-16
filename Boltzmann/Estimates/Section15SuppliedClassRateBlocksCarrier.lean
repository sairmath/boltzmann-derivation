module

public import Boltzmann.Molecule.Definition818ActualComponentCarrierPartition
public import Boltzmann.Molecule.Definition818ActualComponentNormalization

/-!
# Block partitions of the actual complete components: carriers and normalization

Locked arXiv:2408.07818v3, Definition 8.16 and (8.7), printed page 74.
The singleton-component partition of `Definition818ActualComponentCarrierPartition`
and `Definition818ActualComponentNormalization` is generalized from the singletons
`{c}` to an arbitrary block partition of the complete components: a finite index
`ι`, blocks `blocks : ι → Finset C` and an owner map `owner : C → ι` with
`c ∈ blocks i ↔ owner c = i`. Block `i` is the canonical restriction
`componentRestrictionData data wf (blocks i)`.

The canonical block restrictions partition the original atom, edge and
integrated (star) edge carriers through their literal inverse decoders, so the
integer epsilon exponents add and the printed real factors multiply. Empty
blocks, atom-free components and isolated empty edges are retained; no
connectivity or nonemptiness premise is imposed. The two-block case
`S, Sᶜ` is recorded explicitly.

These are finite-carrier and scalar statements only.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.Section15SuppliedClassRateBlocks

open Classical Boltzmann.Molecule
open ComponentRestrictionConstruction
open scoped BigOperators

noncomputable section

/-- An atom lies in the canonical restriction of block `i` exactly when the
owner of its actual complete component is `i`. -/
theorem atom_mem_block_iff (data : MoleculeData) (wf : data.WellFormed)
    {ι : Type*} (blocks : ι → Finset data.incidence.MoleculeComponent)
    (owner : data.incidence.MoleculeComponent → ι)
    (mem_blocks : ∀ c i, c ∈ blocks i ↔ owner c = i)
    (i : ι) (atom : data.incidence.Atom) :
    atom ∈ data.atomsInMoleculeComponents (blocks i) ↔
      owner (data.incidence.moleculeComponentOfAtom wf.atomsHaveTwoBottomPorts atom) = i := by
  rw [data.mem_atomsInMoleculeComponents_iff, ← mem_blocks]
  constructor
  · rintro ⟨edge, side, retained, incident⟩
    have same := data.incidence.moleculeComponentOfEdge_eq_componentOfAtom_of_incidence
      wf.atomsHaveTwoBottomPorts atom side edge incident
    have member : data.incidence.moleculeComponentOfEdge edge ∈ blocks i := retained
    rwa [same] at member
  · intro member
    let pair := data.incidence.bottomPortPair wf.atomsHaveTwoBottomPorts atom
    refine ⟨data.incidence.portEdge pair.first, .bottom, ?_,
      RawIncidence.edgeAtAtomOnBottom_portEdge pair.first_mem⟩
    simpa only [MoleculeData.EdgeInMoleculeComponents,
      RawIncidence.moleculeComponentOfAtom, pair] using member

/-- An edge lies in the canonical restriction of block `i` exactly when the
owner of its actual complete component is `i`. -/
theorem edge_mem_block_iff (data : MoleculeData)
    {ι : Type*} (blocks : ι → Finset data.incidence.MoleculeComponent)
    (owner : data.incidence.MoleculeComponent → ι)
    (mem_blocks : ∀ c i, c ∈ blocks i ↔ owner c = i)
    (i : ι) (edge : data.incidence.Edge) :
    edge ∈ data.edgesInMoleculeComponents (blocks i) ↔
      owner (data.incidence.moleculeComponentOfEdge edge) = i := by
  rw [data.mem_edgesInMoleculeComponents_iff, MoleculeData.EdgeInMoleculeComponents,
    mem_blocks]

/-- All canonical block atoms recover the original atom carrier, with block
membership read from the owner of the actual complete component. -/
def blockAtomSigmaEquiv (data : MoleculeData) (wf : data.WellFormed)
    {ι : Type*} (blocks : ι → Finset data.incidence.MoleculeComponent)
    (owner : data.incidence.MoleculeComponent → ι)
    (mem_blocks : ∀ c i, c ∈ blocks i ↔ owner c = i) :
    (Σ i : ι, (componentRestrictionData data wf (blocks i)).incidence.Atom) ≃
      data.incidence.Atom :=
  (Equiv.sigmaCongrRight fun i =>
    (canonicalComponentRestrictionRealization wf (blocks i)).atomEquiv.symm.trans
      (Equiv.subtypeEquivRight fun atom =>
        atom_mem_block_iff data wf blocks owner mem_blocks i atom)).trans
    (Equiv.sigmaFiberEquiv
      (fun atom => owner (data.incidence.moleculeComponentOfAtom
        wf.atomsHaveTwoBottomPorts atom)))

/-- The atom partition uses the SAME canonical block restriction's inverse name. -/
theorem blockAtomSigmaEquiv_apply (data : MoleculeData) (wf : data.WellFormed)
    {ι : Type*} (blocks : ι → Finset data.incidence.MoleculeComponent)
    (owner : data.incidence.MoleculeComponent → ι)
    (mem_blocks : ∀ c i, c ∈ blocks i ↔ owner c = i)
    (i : ι) (atom : (componentRestrictionData data wf (blocks i)).incidence.Atom) :
    blockAtomSigmaEquiv data wf blocks owner mem_blocks ⟨i, atom⟩ =
      ((canonicalComponentRestrictionRealization wf (blocks i)).atomEquiv.symm atom).val :=
  rfl

/-- All canonical block edges recover every original edge once, including
isolated empty edges in atom-free components. -/
def blockEdgeSigmaEquiv (data : MoleculeData) (wf : data.WellFormed)
    {ι : Type*} (blocks : ι → Finset data.incidence.MoleculeComponent)
    (owner : data.incidence.MoleculeComponent → ι)
    (mem_blocks : ∀ c i, c ∈ blocks i ↔ owner c = i) :
    (Σ i : ι, (componentRestrictionData data wf (blocks i)).incidence.Edge) ≃
      data.incidence.Edge :=
  (Equiv.sigmaCongrRight fun i =>
    (canonicalComponentRestrictionRealization wf (blocks i)).edgeEquiv.symm.trans
      (Equiv.subtypeEquivRight fun edge =>
        edge_mem_block_iff data blocks owner mem_blocks i edge)).trans
    (Equiv.sigmaFiberEquiv
      (fun edge => owner (data.incidence.moleculeComponentOfEdge edge)))

/-- Edge recovery is the literal original edge. -/
theorem blockEdgeSigmaEquiv_apply (data : MoleculeData) (wf : data.WellFormed)
    {ι : Type*} (blocks : ι → Finset data.incidence.MoleculeComponent)
    (owner : data.incidence.MoleculeComponent → ι)
    (mem_blocks : ∀ c i, c ∈ blocks i ↔ owner c = i)
    (i : ι) (edge : (componentRestrictionData data wf (blocks i)).incidence.Edge) :
    blockEdgeSigmaEquiv data wf blocks owner mem_blocks ⟨i, edge⟩ =
      ((canonicalComponentRestrictionRealization wf (blocks i)).edgeEquiv.symm edge).val :=
  rfl

/-- Bonds, fixed/free nonempty ends and empty ends retain their stored form. -/
theorem blockEdgeSigmaEquiv_form (data : MoleculeData) (wf : data.WellFormed)
    {ι : Type*} (blocks : ι → Finset data.incidence.MoleculeComponent)
    (owner : data.incidence.MoleculeComponent → ι)
    (mem_blocks : ∀ c i, c ∈ blocks i ↔ owner c = i)
    (i : ι) (edge : (componentRestrictionData data wf (blocks i)).incidence.Edge) :
    data.incidence.edgeForm (blockEdgeSigmaEquiv data wf blocks owner mem_blocks ⟨i, edge⟩) =
      (componentRestrictionData data wf (blocks i)).incidence.edgeForm edge := by
  rw [blockEdgeSigmaEquiv_apply]
  have form := (canonicalComponentRestrictionRealization wf (blocks i)).edgeForm_map
    ((canonicalComponentRestrictionRealization wf (blocks i)).edgeEquiv.symm edge)
  simpa only [Equiv.apply_symm_apply] using form.symm

private def sigmaSubtypeEquiv {ι : Type*} (β : ι → Type*)
    (predicate : ∀ index, β index → Prop) :
    (Σ index, {value : β index // predicate index value}) ≃
      {point : Σ index, β index // predicate point.1 point.2} where
  toFun point := ⟨⟨point.1, point.2.val⟩, point.2.property⟩
  invFun point := ⟨point.val.1, ⟨point.val.2, point.property⟩⟩
  left_inv point := by rcases point with ⟨index, value, property⟩; rfl
  right_inv point := by rcases point with ⟨⟨index, value⟩, property⟩; rfl

/-- The literal integrated-edge partition across the blocks, including every
isolated empty edge and excluding every fixed end. -/
def blockStarSigmaEquiv (data : MoleculeData) (wf : data.WellFormed)
    {ι : Type*} (blocks : ι → Finset data.incidence.MoleculeComponent)
    (owner : data.incidence.MoleculeComponent → ι)
    (mem_blocks : ∀ c i, c ∈ blocks i ↔ owner c = i) :
    (Σ i : ι, Definition73StarEdge
        (componentRestrictionData data wf (blocks i)).incidence) ≃
      Definition73StarEdge data.incidence :=
  (sigmaSubtypeEquiv
    (fun i : ι => (componentRestrictionData data wf (blocks i)).incidence.Edge)
    (fun i edge =>
      edge ∈ (componentRestrictionData data wf (blocks i)).incidence.starEdges)).trans
    ((blockEdgeSigmaEquiv data wf blocks owner mem_blocks).subtypeEquiv (by
      intro point
      rcases point with ⟨i, edge⟩
      rw [RawIncidence.mem_starEdges, RawIncidence.mem_starEdges,
        blockEdgeSigmaEquiv_form]))

/-- The canonical block restrictions partition the original atom carrier. -/
theorem blocks_atomCount_sum (data : MoleculeData) (wf : data.WellFormed)
    {ι : Type*} [Fintype ι] (blocks : ι → Finset data.incidence.MoleculeComponent)
    (owner : data.incidence.MoleculeComponent → ι)
    (mem_blocks : ∀ c i, c ∈ blocks i ↔ owner c = i) :
    (∑ i, (componentRestrictionData data wf (blocks i)).incidence.atomCount) =
      data.incidence.atomCount := by
  simpa only [Fintype.card_sigma, Identity.card] using
    Fintype.card_congr (blockAtomSigmaEquiv data wf blocks owner mem_blocks)

/-- The original integrated-edge count is the sum over the blocks. -/
theorem blocks_starEdges_card_sum (data : MoleculeData) (wf : data.WellFormed)
    {ι : Type*} [Fintype ι] (blocks : ι → Finset data.incidence.MoleculeComponent)
    (owner : data.incidence.MoleculeComponent → ι)
    (mem_blocks : ∀ c i, c ∈ blocks i ↔ owner c = i) :
    (∑ i, (componentRestrictionData data wf (blocks i)).incidence.starEdges.card) =
      data.incidence.starEdges.card := by
  simpa only [Fintype.card_sigma, fintypeCard_definition73StarEdge] using
    Fintype.card_congr (blockStarSigmaEquiv data wf blocks owner mem_blocks)

/-- The integer exponents of (7.6) add across the blocks. -/
theorem associatedEpsilonExponent_blocks_sum (data : MoleculeData) (wf : data.WellFormed)
    {ι : Type*} [Fintype ι] (blocks : ι → Finset data.incidence.MoleculeComponent)
    (owner : data.incidence.MoleculeComponent → ι)
    (mem_blocks : ∀ c i, c ∈ blocks i ↔ owner c = i) (d : ℕ) :
    (∑ i, definition73AssociatedEpsilonExponent d
        (componentRestrictionData data wf (blocks i)).incidence) =
      definition73AssociatedEpsilonExponent d data.incidence := by
  have edges : (∑ i, ((componentRestrictionData data wf (blocks i)).incidence.starEdges.card
      : ℤ)) = (data.incidence.starEdges.card : ℤ) := by
    exact_mod_cast blocks_starEdges_card_sum data wf blocks owner mem_blocks
  have atoms : (∑ i, ((componentRestrictionData data wf (blocks i)).incidence.atomCount
      : ℤ)) = (data.incidence.atomCount : ℤ) := by
    exact_mod_cast blocks_atomCount_sum data wf blocks owner mem_blocks
  unfold definition73AssociatedEpsilonExponent
  simp only [RawIncidence.atomNumber_eq_atomCount]
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum, edges, atoms]

/-- Each canonical block carries its own printed real factor, and these
multiply to the original factor (nonzero epsilon, any dimension). -/
theorem associatedEpsilonFactor_blocks_prod (data : MoleculeData) (wf : data.WellFormed)
    {ι : Type*} [Fintype ι] (blocks : ι → Finset data.incidence.MoleculeComponent)
    (owner : data.incidence.MoleculeComponent → ι)
    (mem_blocks : ∀ c i, c ∈ blocks i ↔ owner c = i) (d : ℕ) {epsilon : ℝ}
    (nonzero : epsilon ≠ 0) :
    (∏ i, definition73AssociatedEpsilonFactor d
        (componentRestrictionData data wf (blocks i)).incidence epsilon) =
      definition73AssociatedEpsilonFactor d data.incidence epsilon := by
  have multiplication (indices : Finset ι) :
      (∏ i ∈ indices, epsilon ^ definition73AssociatedEpsilonExponent d
        (componentRestrictionData data wf (blocks i)).incidence) =
      epsilon ^ (∑ i ∈ indices, definition73AssociatedEpsilonExponent d
        (componentRestrictionData data wf (blocks i)).incidence) := by
    induction indices using Finset.induction_on with
    | empty => simp
    | @insert i indices absent induction =>
        rw [Finset.prod_insert absent, Finset.sum_insert absent, induction,
          zpow_add₀ nonzero]
  exact (multiplication Finset.univ).trans
    (congrArg (fun exponent : ℤ => epsilon ^ exponent)
      (associatedEpsilonExponent_blocks_sum data wf blocks owner mem_blocks d))

/-- The two-block family `b ↦ cond b S T` of a complementary pair `S, T`
(`c ∈ T ↔ c ∉ S`) is a block partition with owner `c ↦ decide (c ∈ S)`. -/
theorem cond_mem_iff (data : MoleculeData)
    (S T : Finset data.incidence.MoleculeComponent) (hT : ∀ c, c ∈ T ↔ c ∉ S) :
    ∀ c (b : Bool), c ∈ cond b S T ↔ decide (c ∈ S) = b := by
  intro c b
  cases b
  · simp only [Bool.cond_false, hT, decide_eq_false_iff_not]
  · simp only [Bool.cond_true, decide_eq_true_iff]

/-- The printed factor splits over an arbitrary complementary pair of
component sets `S, T` (`c ∈ T ↔ c ∉ S`), for nonzero epsilon. -/
theorem associatedEpsilonFactor_eq_mul_of_compl (data : MoleculeData) (wf : data.WellFormed)
    (S T : Finset data.incidence.MoleculeComponent) (hT : ∀ c, c ∈ T ↔ c ∉ S)
    (d : ℕ) {epsilon : ℝ} (nonzero : epsilon ≠ 0) :
    definition73AssociatedEpsilonFactor d data.incidence epsilon =
      definition73AssociatedEpsilonFactor d (componentRestrictionData data wf S).incidence
          epsilon *
        definition73AssociatedEpsilonFactor d (componentRestrictionData data wf T).incidence
          epsilon := by
  have product := associatedEpsilonFactor_blocks_prod data wf (fun b => cond b S T)
    (fun c => decide (c ∈ S)) (cond_mem_iff data S T hT) d nonzero
  exact product.symm.trans (Fintype.prod_bool _)

section Complement

attribute [local instance 2000] Fintype.ofFinite

/-- The printed factor splits over `S` and its complement `Sᶜ`
(complement taken with the `Fintype.ofFinite` enumeration of the components,
as in the actual component measure files). -/
theorem associatedEpsilonFactor_eq_mul_compl (data : MoleculeData) (wf : data.WellFormed)
    (S : Finset data.incidence.MoleculeComponent) (d : ℕ) {epsilon : ℝ}
    (nonzero : epsilon ≠ 0) :
    definition73AssociatedEpsilonFactor d data.incidence epsilon =
      definition73AssociatedEpsilonFactor d (componentRestrictionData data wf S).incidence
          epsilon *
        definition73AssociatedEpsilonFactor d (componentRestrictionData data wf Sᶜ).incidence
          epsilon :=
  associatedEpsilonFactor_eq_mul_of_compl data wf S Sᶜ (fun _ => Finset.mem_compl) d nonzero

end Complement

end

end Boltzmann.Estimates.Section15SuppliedClassRateBlocks
