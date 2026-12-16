module

public import Boltzmann.Estimates.Prop1217ActualUniformStrongPairPorts
public import Boltzmann.Estimates.Prop1217ClassifiedFamilyDenseLayer
public import Boltzmann.Estimates.Prop1217ActualCertifiedChargeRefinement
public import Boltzmann.Estimates.Prop97ActualProfileOwnerFamily
public import Boltzmann.Estimates.Prop1217ActualUniformDenseOwnedPairFamily
public import Boltzmann.Estimates.Prop1217ActualCertifiedChargeRefinementSourceClauses
public import Boltzmann.Estimates.Prop1217ActualPrimitivePortCellSplittingSourceClauses

/-!
# The original dense owned family on a whole actual physical cell

Read the SAME final actual component list after its genuine fixed-port
profile restriction. Recompute its final bad indices with that cell's
context. Their literal original atom images form a disjoint family with
EXACTLY the NEW bad cardinality. The real cell producer supplies one
uniform original physical-port certificate per pair before any layer
selection or primitive orientation.

Finite layer fibers and orientation keep these certificates. Original
support owners and primitive directions are retained. Old good witnesses
and charged positions restrict monotonically to this cell; no equality
between the old and new bad counts is used.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open MoleculeData.GeneralCutComponents GeneralCutOutputRegular
open scoped BigOperators

noncomputable section

private def profile_tree
    (data : MoleculeData) (wf : data.WellFormed)
    (mol : data.incidence.CutMolecule) (d : ℕ) (epsilon : ℝ) :
    OperationTree data.incidence (Definition94Variables d data.incidence) :=
  let splitting := q1217ActualPrimitivePortCellSplitting data wf mol d epsilon
  .split splitting.numCases (fun code => {z | splitting.Part code z}) (fun _ => .leaf)

private theorem profile_certified
    (data : MoleculeData) (wf : data.WellFormed)
    (mol : data.incidence.CutMolecule) (d : ℕ) (epsilon : ℝ) :
    OperationTree.P818.SplitCertified (profile_tree data wf mol d epsilon) := by
  let splitting := q1217ActualPrimitivePortCellSplitting data wf mol d epsilon
  refine ⟨(fun z => splitting.existsUnique_part z), ?_, fun _ => True.intro⟩
  intro code
  exact (measurableSet_singleton code).preimage
    (q1217_actual_primitive_port_cell_splitting_measurable data wf mol d epsilon)

private theorem compose_certified {M : RawIncidence} {V : Type} [MeasurableSpace V] :
    ∀ (tree : OperationTree M V) (next : tree.Branch → OperationTree M V),
      OperationTree.P818.SplitCertified tree →
      (∀ branch, OperationTree.P818.SplitCertified (next branch)) →
      OperationTree.P818.SplitCertified (q1217RefinementTreeCompose tree next)
  | .leaf, _, _, certified => certified .leaf
  | .cut _ _ tree, next, certified, tails =>
      compose_certified tree (fun branch => next (.cut branch)) certified
        (fun branch => tails (.cut branch))
  | .split _ _ trees, next, certified, tails =>
      ⟨certified.1, certified.2.1, fun j =>
        compose_certified (trees j) (fun branch => next (.split j branch))
          (certified.2.2 j) (fun branch => tails (.split j branch))⟩

private theorem uniform_dense_layer
    (source : MoleculeData) {d : ℕ} (D : source.incidence.SplittingData d)
    (R : Set (Definition94Variables d source.incidence))
    (pairs : Finset (Finset source.incidence.Atom))
    (classified : ∀ pair ∈ pairs, ∃ n n', n ≠ n' ∧ pair = {n, n'} ∧
      source.layers.atomLayer n = source.layers.atomLayer n' ∧
      source.incidence.ActualUniformStrongPairPorts D R n n' ∧
      (source.incidence.PrimitivePair source.layers n n' ∨
        source.incidence.PrimitivePair source.layers n' n))
    (L : ℕ) (lowest : source.layers.bounds.ellLo = 1)
    (highest : source.layers.bounds.ellHi ≤ L) :
    ∃ layer : AtomLayer source.layers.bounds,
      ∃ selected : Finset (Finset source.incidence.Atom),
        selected ⊆ pairs ∧ pairs.card ≤ L * selected.card ∧
        (∀ pair ∈ selected, ∀ atom ∈ pair, source.layers.atomLayer atom = layer) := by
  let tag : Finset source.incidence.Atom → AtomLayer source.layers.bounds := fun pair =>
    if h : pair.Nonempty then source.layers.atomLayer (Classical.choose h)
    else source.layers.bounds.bottom
  have uniform (pair : Finset source.incidence.Atom) (member : pair ∈ pairs)
      (atom : source.incidence.Atom) (belongs : atom ∈ pair) :
      source.layers.atomLayer atom = tag pair := by
    obtain ⟨n, n', _different, carrier, same, _certificate, _primitive⟩ := classified pair member
    have nonempty : pair.Nonempty := ⟨atom, belongs⟩
    have chosen : Classical.choose nonempty ∈ pair := Classical.choose_spec nonempty
    have onLayer : ∀ a ∈ pair, source.layers.atomLayer a = source.layers.atomLayer n := by
      intro a ha
      simp only [carrier, Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl
      · rfl
      · exact same.symm
    simpa only [tag, dite_eq_left nonempty] using (onLayer atom belongs).trans (onLayer _ chosen).symm
  have layers : Fintype.card (AtomLayer source.layers.bounds) ≤ L := by
    let encode (layer : AtomLayer source.layers.bounds) : Fin L := ⟨layer.val - 1, by
      have low := AtomLayer.lower_le layer
      have high := AtomLayer.le_upper layer
      omega⟩
    have injective : Function.Injective encode := by
      intro a b h
      have values := congrArg Fin.val h
      have lowA := AtomLayer.lower_le a
      have lowB := AtomLayer.lower_le b
      apply Subtype.ext
      change a.val - 1 = b.val - 1 at values
      omega
    simpa only [Fintype.card_fin] using Fintype.card_le_of_injective encode injective
  obtain ⟨layer, _layerMem, maximal⟩ := Finset.exists_max_image
    (Finset.univ : Finset (AtomLayer source.layers.bounds))
    (fun ell => (pairs.filter fun pair => tag pair = ell).card)
    ⟨source.layers.bounds.bottom, Finset.mem_univ _⟩
  let selected := pairs.filter fun pair => tag pair = layer
  have sum : pairs.card = ∑ ell : AtomLayer source.layers.bounds,
      (pairs.filter fun pair => tag pair = ell).card :=
    Finset.card_eq_sum_card_fiberwise (fun _ _ => Finset.mem_univ _)
  have density : pairs.card ≤ L * selected.card := by
    calc
      pairs.card = ∑ ell : AtomLayer source.layers.bounds,
          (pairs.filter fun pair => tag pair = ell).card := sum
      _ ≤ ∑ _ell : AtomLayer source.layers.bounds, selected.card :=
        Finset.sum_le_sum (fun ell member => maximal ell member)
      _ = Fintype.card (AtomLayer source.layers.bounds) * selected.card := by simp
      _ ≤ L * selected.card := Nat.mul_le_mul_right _ layers
  refine ⟨layer, selected, Finset.filter_subset _ _, density, ?_⟩
  intro pair member atom belongs
  have flags := Finset.mem_filter.mp member
  exact (uniform pair flags.1 atom belongs).trans flags.2

private theorem uniform_family_orientation
    (source : MoleculeData) {d : ℕ} (D : source.incidence.SplittingData d)
    (R : Set (Definition94Variables d source.incidence))
    (pairs : Finset (Finset source.incidence.Atom))
    (classified : ∀ pair ∈ pairs, ∃ n n', n ≠ n' ∧ pair = {n, n'} ∧
      source.layers.atomLayer n = source.layers.atomLayer n' ∧
      source.incidence.ActualUniformStrongPairPorts D R n n' ∧
      (source.incidence.PrimitivePair source.layers n n' ∨
        source.incidence.PrimitivePair source.layers n' n))
    (apart : ∀ first ∈ pairs, ∀ second ∈ pairs, first ≠ second → Disjoint first second) :
    ∃ oriented : Finset (source.incidence.Atom × source.incidence.Atom),
      oriented.card = pairs.card ∧ oriented.image pairAtoms = pairs ∧
      (∀ pr ∈ oriented, source.incidence.PrimitivePair source.layers pr.1 pr.2 ∧
        source.incidence.ActualUniformStrongPairPorts D R pr.1 pr.2) ∧
      (∀ pr ∈ oriented, ∀ pr' ∈ oriented, pr ≠ pr' →
        Disjoint (pairAtoms pr) (pairAtoms pr')) := by
  let Index := {pair // pair ∈ pairs}
  have existsOrient (i : Index) : ∃ pr : source.incidence.Atom × source.incidence.Atom,
      pairAtoms pr = i.val ∧ source.incidence.PrimitivePair source.layers pr.1 pr.2 ∧
        source.incidence.ActualUniformStrongPairPorts D R pr.1 pr.2 := by
    obtain ⟨n, n', _different, carrier, _layers, certificate, primitive⟩ := classified i.val i.property
    rcases primitive with forward | backward
    · exact ⟨(n, n'), carrier.symm, forward, certificate⟩
    · refine ⟨(n', n), ?_, backward, certificate.symm⟩
      simpa only [pairAtoms, Finset.pair_comm n' n] using carrier.symm
  let orient (i : Index) := Classical.choose (existsOrient i)
  have spec (i : Index) := Classical.choose_spec (existsOrient i)
  have injective : Function.Injective orient := by
    intro i j h
    apply Subtype.ext
    exact (spec i).1.symm.trans ((congrArg pairAtoms h).trans (spec j).1)
  let oriented := (Finset.univ : Finset Index).image orient
  have sameCard : oriented.card = pairs.card := by
    rw [Finset.card_image_of_injective _ injective, Finset.card_univ]
    exact Fintype.card_coe pairs
  have image : oriented.image pairAtoms = pairs := by
    ext pair
    constructor
    · intro member
      obtain ⟨pr, inOriented, rfl⟩ := Finset.mem_image.mp member
      obtain ⟨i, _inUniv, rfl⟩ := Finset.mem_image.mp inOriented
      rw [(spec i).1]
      exact i.property
    · intro member
      let i : Index := ⟨pair, member⟩
      exact Finset.mem_image.mpr ⟨orient i,
        Finset.mem_image_of_mem orient (Finset.mem_univ i), (spec i).1⟩
  refine ⟨oriented, sameCard, image, ?_, ?_⟩
  · intro pr member
    obtain ⟨i, _inUniv, rfl⟩ := Finset.mem_image.mp member
    exact (spec i).2
  · intro pr member pr' member' different
    obtain ⟨i, _inUniv, rfl⟩ := Finset.mem_image.mp member
    obtain ⟨j, _inUniv', rfl⟩ := Finset.mem_image.mp member'
    rw [(spec i).1, (spec j).1]
    exact apart i.val i.property j.val j.property (fun h => different
      (congrArg orient (Subtype.ext h)))


/-- The actual certified wide-support refinement followed by its real
fixed-port profile cells produces one certified tree of at most 8^atoms
cases. Every branch retains the actual inventory, Four count, charges and
old good subsequence, and produces the dense family from its NEW bad count. -/
theorem q1217_actual_free_uniform_dense_owned_pair_family_with_profile_owners_and_empty_charges_of_arbitrary_support
    (source : MoleculeData) (wf : source.WellFormed)
    (regular : source.incidence.IsRegular) (full : source.IsFull)
    (noTwo : source.incidence.NoTwoOvSegments)
    (forest : ∀ layer, source.ExactLayerClusterGraphIsForest wf layer)
    (A : Finset source.incidence.Atom)
    (convex : ∀ a ∈ A, ∀ b ∈ A, ∀ c,
      Relation.TransGen source.incidence.Parent a c →
      Relation.TransGen source.incidence.Parent c b → c ∈ A)
    {d : ℕ} (D : source.incidence.SplittingData d)
    (L : ℕ) (lowest : source.layers.bounds.ellLo = 1)
    (highest : source.layers.bounds.ellHi ≤ L) :
    let F := generalCutOutputData source wf A true
    let nativeD := p1218_actual_output_splittingData source wf A true D
    ∀ (R : Set (Definition94Variables d F.incidence))
      (gain : InitialGainSet F)
      (_phase : ∀ z ∈ R, ∀ e f, F.incidence.SameMaximalOvSegment e f → z.1 e = z.1 f)
      (_monotone : TimeMonotone F.incidence R)
      (T : F.incidence.proposition1217Tally) (_whole : T.start = Finset.univ),
    let ctx : GoodnessContext d F.incidence := ⟨nativeD.eps, R, F.links, F.layers⟩
    ∃ tree : OperationTree F.incidence (Definition94Variables d F.incidence),
      tree.subCases ≤ 8 ^ Fintype.card F.incidence.Atom ∧
      OperationTree.P818.SplitCertified tree ∧
      ∀ branch : tree.Branch,
        branch.Legal ⟨q1217TallyComponents T, R⟩ ∧
        (branch.run ⟨q1217TallyComponents T, R⟩).molecule.Sound ∧
        (branch.run ⟨q1217TallyComponents T, R⟩).restriction ⊆ R ∧
        (∀ Y ∈ (branch.run ⟨q1217TallyComponents T, R⟩).molecule, Y.IsElementary) ∧
        GoodnessContext.fourCount (branch.run ⟨q1217TallyComponents T, R⟩).molecule = T.fourCount ∧
        (q1217ActualRefinementChargedPositions gain ctx ⟨q1217TallyComponents T, R⟩).card ≤
          (q1217ActualRefinementChargedPositions gain ctx
            (branch.run ⟨q1217TallyComponents T, R⟩)).card ∧
        (let output := branch.run ⟨q1217TallyComponents T, R⟩
         let outputCtx : GoodnessContext d F.incidence := { ctx with restriction := output.restriction }
         let bad := q1217FinalBadIndices F gain outputCtx output.molecule
         let originalCell := (q1217ActualOutputState source wf A true d) ⁻¹' output.restriction
         (((∃ layer : AtomLayer source.layers.bounds,
          ∃ family : Finset (source.incidence.Atom × source.incidence.Atom),
            bad.card ≤ L * family.card ∧
            (∀ pr ∈ family, pr.1 ∈ A ∧ pr.2 ∈ A ∧
              source.layers.atomLayer pr.1 = layer ∧ source.layers.atomLayer pr.2 = layer ∧
              source.incidence.PrimitivePair source.layers pr.1 pr.2 ∧
              source.incidence.ActualUniformStrongPairPorts D originalCell pr.1 pr.2 ∧
              ∀ z ∈ originalCell, source.incidence.definition124IsStronglyDegenerate source.layers
                (q1217PhysicalStateData D z) pr.1 pr.2) ∧
            (∀ pr ∈ family, ∀ pr' ∈ family, pr ≠ pr' →
              Disjoint (pairAtoms pr) (pairAtoms pr'))) ∧
         ∃ index : ℕ → ℕ, StrictMono index ∧ ∀ j Y,
           (q1217TallyComponents T)[j]? = some Y →
           InitialGainGoodness.Component.IsGood gain ctx ((q1217TallyComponents T).take j) Y →
             ∃ Z, output.molecule[index j]? = some Z ∧
               InitialGainGoodness.Component.IsGood gain outputCtx (output.molecule.take (index j)) Z) ∧
         (∀ Y ∈ output.molecule, 2 ≤ Y.atoms.card → Y ∈ q1217TallyComponents T)) ∧
         q97ActualProfileOwnerFamily source wf A D nativeD.eps gain output) ∧
        (q1217ActualRefinementChargedPositions gain ctx ⟨q1217TallyComponents T, ∅⟩).card ≤
          (q1217ActualRefinementChargedPositions gain ctx
            ⟨(branch.run ⟨q1217TallyComponents T, R⟩).molecule, ∅⟩).card := by
  intro F nativeD R gain phase monotone T whole ctx
  let wfF := generalCutOutputData_wellFormed source wf A true
  let initial : OperationTree.State F.incidence (Definition94Variables d F.incidence) :=
    ⟨q1217TallyComponents T, R⟩
  obtain ⟨prior, priorBound, priorCertified, outputs⟩ :=
    q1217_actual_free_finite_ov_certified_charge_refinement_with_occurrences_and_empty_charges source wf regular full forest A
      nativeD nativeD.eps R gain phase monotone T whole
  let tails (b : prior.Branch) := profile_tree F wfF (b.run initial).molecule d nativeD.eps
  let tree := q1217RefinementTreeCompose prior tails
  have tailCertified : ∀ b, OperationTree.P818.SplitCertified (tails b) :=
    fun b => profile_certified F wfF (b.run initial).molecule d nativeD.eps
  have certified : OperationTree.P818.SplitCertified tree :=
    compose_certified prior tails priorCertified tailCertified
  have tailCost : ∀ b, (tails b).subCases ≤ 4 ^ Fintype.card F.incidence.Atom := by
    intro b
    have sound := (outputs b).2.1
    simpa [tails, profile_tree, OperationTree.subCases] using
      q1217_actual_primitive_port_cell_splitting_cost F wfF (b.run initial).molecule
        sound d nativeD.eps
  have cost : tree.subCases ≤ 8 ^ Fintype.card F.incidence.Atom := by
    calc
      tree.subCases ≤ prior.subCases * 4 ^ Fintype.card F.incidence.Atom :=
        q1217_refinement_tree_compose_subCases prior tails _ tailCost
      _ ≤ 2 ^ Fintype.card F.incidence.Atom * 4 ^ Fintype.card F.incidence.Atom :=
        Nat.mul_le_mul_right _ priorBound
      _ = 8 ^ Fintype.card F.incidence.Atom := by rw [← mul_pow]; norm_num
  refine ⟨tree, cost, certified, ?_⟩
  intro branch
  obtain ⟨b, c, same, legalIff⟩ := q1217_refinement_tree_compose_decode prior tails branch initial
  obtain ⟨legal, sound, subset, elementary, four, charge, packet, emptyCharge⟩ := outputs b
  obtain ⟨⟨finished, kept⟩, origins⟩ := packet
  let output := b.run initial
  change (profile_tree F wfF output.molecule d nativeD.eps).Branch at c
  cases c with
  | split code tailLeaf =>
    cases tailLeaf
    let cell := q1217ActualPrimitivePortCell F wfF output.molecule d nativeD.eps output.restriction code
    change branch.run initial = ⟨output.molecule, cell⟩ at same
    obtain ⟨_cellCost, restrictedCharge, restrictedGood, layer, family, density, physical, apart⟩ :=
      q1217_actual_free_uniform_cell_dense_owned_pair_family source wf regular full noTwo A convex
        D L lowest highest output.molecule sound output.restriction gain finished code
    have owners := q97_actual_same_profile_owner_family source wf regular full noTwo A convex
      D nativeD.eps rfl output.molecule sound output.restriction gain finished code
    have cellSubset : cell ⊆ output.restriction :=
      q1217_actual_primitive_port_cell_subset F wfF output.molecule d nativeD.eps output.restriction code
    have legalNew : branch.Legal initial := legalIff.mpr
      ⟨legal, (profile_certified F wfF output.molecule d nativeD.eps).1, True.intro⟩
    have keptNew : ∃ index : ℕ → ℕ, StrictMono index ∧ ∀ j Y,
        (q1217TallyComponents T)[j]? = some Y →
        InitialGainGoodness.Component.IsGood gain ctx ((q1217TallyComponents T).take j) Y →
        ∃ Z, output.molecule[index j]? = some Z ∧
          InitialGainGoodness.Component.IsGood gain
            ({ctx with restriction := cell} : GoodnessContext d F.incidence)
            (output.molecule.take (index j)) Z := by
      obtain ⟨index, increasing, survives⟩ := kept
      refine ⟨index, increasing, ?_⟩
      intro j Y member good
      obtain ⟨Z, atZ, credit⟩ := survives j Y member good
      exact ⟨Z, atZ, restrictedGood (index j) Z atZ credit⟩
    refine ⟨legalNew, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [same]
      exact sound
    · rw [same]
      exact cellSubset.trans subset
    · rw [same]
      exact elementary
    · rw [same]
      exact four
    · rw [same]
      exact charge.trans restrictedCharge
    · rw [same]
      exact ⟨⟨⟨⟨layer, family, density, physical, apart⟩, keptNew⟩, origins⟩, owners⟩
    · rw [same]
      exact emptyCharge

/-- On measurable input supports, the same producer also retains measurable outputs. -/
theorem q1217_actual_free_uniform_dense_owned_pair_family_with_profile_owners_and_empty_charges
    (source : MoleculeData) (wf : source.WellFormed)
    (regular : source.incidence.IsRegular) (full : source.IsFull)
    (noTwo : source.incidence.NoTwoOvSegments)
    (forest : ∀ layer, source.ExactLayerClusterGraphIsForest wf layer)
    (A : Finset source.incidence.Atom)
    (convex : ∀ a ∈ A, ∀ b ∈ A, ∀ c,
      Relation.TransGen source.incidence.Parent a c →
      Relation.TransGen source.incidence.Parent c b → c ∈ A)
    {d : ℕ} (D : source.incidence.SplittingData d)
    (L : ℕ) (lowest : source.layers.bounds.ellLo = 1)
    (highest : source.layers.bounds.ellHi ≤ L) :
    let F := generalCutOutputData source wf A true
    let nativeD := p1218_actual_output_splittingData source wf A true D
    ∀ (R : Set (Definition94Variables d F.incidence)) (_measurable : MeasurableSet R)
      (gain : InitialGainSet F)
      (_phase : ∀ z ∈ R, ∀ e f, F.incidence.SameMaximalOvSegment e f → z.1 e = z.1 f)
      (_monotone : TimeMonotone F.incidence R)
      (T : F.incidence.proposition1217Tally) (_whole : T.start = Finset.univ),
    let ctx : GoodnessContext d F.incidence := ⟨nativeD.eps, R, F.links, F.layers⟩
    ∃ tree : OperationTree F.incidence (Definition94Variables d F.incidence),
      tree.subCases ≤ 8 ^ Fintype.card F.incidence.Atom ∧
      OperationTree.P818.SplitCertified tree ∧
      ∀ branch : tree.Branch,
        branch.Legal ⟨q1217TallyComponents T, R⟩ ∧
        (branch.run ⟨q1217TallyComponents T, R⟩).molecule.Sound ∧
        (branch.run ⟨q1217TallyComponents T, R⟩).restriction ⊆ R ∧
        MeasurableSet (branch.run ⟨q1217TallyComponents T, R⟩).restriction ∧
        (∀ Y ∈ (branch.run ⟨q1217TallyComponents T, R⟩).molecule, Y.IsElementary) ∧
        GoodnessContext.fourCount (branch.run ⟨q1217TallyComponents T, R⟩).molecule = T.fourCount ∧
        (q1217ActualRefinementChargedPositions gain ctx ⟨q1217TallyComponents T, R⟩).card ≤
          (q1217ActualRefinementChargedPositions gain ctx
            (branch.run ⟨q1217TallyComponents T, R⟩)).card ∧
        (let output := branch.run ⟨q1217TallyComponents T, R⟩
         let outputCtx : GoodnessContext d F.incidence := { ctx with restriction := output.restriction }
         let bad := q1217FinalBadIndices F gain outputCtx output.molecule
         let originalCell := (q1217ActualOutputState source wf A true d) ⁻¹' output.restriction
         (((∃ layer : AtomLayer source.layers.bounds,
          ∃ family : Finset (source.incidence.Atom × source.incidence.Atom),
            bad.card ≤ L * family.card ∧
            (∀ pr ∈ family, pr.1 ∈ A ∧ pr.2 ∈ A ∧
              source.layers.atomLayer pr.1 = layer ∧ source.layers.atomLayer pr.2 = layer ∧
              source.incidence.PrimitivePair source.layers pr.1 pr.2 ∧
              source.incidence.ActualUniformStrongPairPorts D originalCell pr.1 pr.2 ∧
              ∀ z ∈ originalCell, source.incidence.definition124IsStronglyDegenerate source.layers
                (q1217PhysicalStateData D z) pr.1 pr.2) ∧
            (∀ pr ∈ family, ∀ pr' ∈ family, pr ≠ pr' →
              Disjoint (pairAtoms pr) (pairAtoms pr'))) ∧
         ∃ index : ℕ → ℕ, StrictMono index ∧ ∀ j Y,
           (q1217TallyComponents T)[j]? = some Y →
           InitialGainGoodness.Component.IsGood gain ctx ((q1217TallyComponents T).take j) Y →
             ∃ Z, output.molecule[index j]? = some Z ∧
               InitialGainGoodness.Component.IsGood gain outputCtx (output.molecule.take (index j)) Z) ∧
         (∀ Y ∈ output.molecule, 2 ≤ Y.atoms.card → Y ∈ q1217TallyComponents T)) ∧
         q97ActualProfileOwnerFamily source wf A D nativeD.eps gain output) ∧
        (q1217ActualRefinementChargedPositions gain ctx ⟨q1217TallyComponents T, ∅⟩).card ≤
          (q1217ActualRefinementChargedPositions gain ctx
            ⟨(branch.run ⟨q1217TallyComponents T, R⟩).molecule, ∅⟩).card := by
  intro F nativeD R measurable gain phase monotone T whole ctx
  obtain ⟨tree, bound, certified, outputs⟩ :=
    q1217_actual_free_uniform_dense_owned_pair_family_with_profile_owners_and_empty_charges_of_arbitrary_support
      source wf regular full noTwo forest A convex D L lowest highest
      R gain phase monotone T whole
  refine ⟨tree, bound, certified, ?_⟩
  intro branch
  obtain ⟨legal, sound, subset, elementary, four, charge, packet, emptyCharge⟩ := outputs branch
  refine ⟨legal, sound, subset, ?_, elementary, four, charge, packet, emptyCharge⟩
  rw [OperationTree.P818.Branch.run_restriction]
  exact measurable.inter (OperationTree.P818.Branch.measurableSet_cells certified branch)

/-- Exact owner projection from the same empty-charge-preserving refiner/profile. -/
theorem q1217_actual_free_uniform_dense_owned_pair_family_with_profile_owners
    (source : MoleculeData) (wf : source.WellFormed)
    (regular : source.incidence.IsRegular) (full : source.IsFull)
    (noTwo : source.incidence.NoTwoOvSegments)
    (forest : ∀ layer, source.ExactLayerClusterGraphIsForest wf layer)
    (A : Finset source.incidence.Atom)
    (convex : ∀ a ∈ A, ∀ b ∈ A, ∀ c,
      Relation.TransGen source.incidence.Parent a c →
      Relation.TransGen source.incidence.Parent c b → c ∈ A)
    {d : ℕ} (D : source.incidence.SplittingData d)
    (L : ℕ) (lowest : source.layers.bounds.ellLo = 1)
    (highest : source.layers.bounds.ellHi ≤ L) :
    let F := generalCutOutputData source wf A true
    let nativeD := p1218_actual_output_splittingData source wf A true D
    ∀ (R : Set (Definition94Variables d F.incidence)) (_measurable : MeasurableSet R)
      (gain : InitialGainSet F)
      (_phase : ∀ z ∈ R, ∀ e f, F.incidence.SameMaximalOvSegment e f → z.1 e = z.1 f)
      (_monotone : TimeMonotone F.incidence R)
      (T : F.incidence.proposition1217Tally) (_whole : T.start = Finset.univ),
    let ctx : GoodnessContext d F.incidence := ⟨nativeD.eps, R, F.links, F.layers⟩
    ∃ tree : OperationTree F.incidence (Definition94Variables d F.incidence),
      tree.subCases ≤ 8 ^ Fintype.card F.incidence.Atom ∧
      OperationTree.P818.SplitCertified tree ∧
      ∀ branch : tree.Branch,
        branch.Legal ⟨q1217TallyComponents T, R⟩ ∧
        (branch.run ⟨q1217TallyComponents T, R⟩).molecule.Sound ∧
        (branch.run ⟨q1217TallyComponents T, R⟩).restriction ⊆ R ∧
        MeasurableSet (branch.run ⟨q1217TallyComponents T, R⟩).restriction ∧
        (∀ Y ∈ (branch.run ⟨q1217TallyComponents T, R⟩).molecule, Y.IsElementary) ∧
        GoodnessContext.fourCount (branch.run ⟨q1217TallyComponents T, R⟩).molecule = T.fourCount ∧
        (q1217ActualRefinementChargedPositions gain ctx ⟨q1217TallyComponents T, R⟩).card ≤
          (q1217ActualRefinementChargedPositions gain ctx
            (branch.run ⟨q1217TallyComponents T, R⟩)).card ∧
        (let output := branch.run ⟨q1217TallyComponents T, R⟩
         let outputCtx : GoodnessContext d F.incidence := { ctx with restriction := output.restriction }
         let bad := q1217FinalBadIndices F gain outputCtx output.molecule
         let originalCell := (q1217ActualOutputState source wf A true d) ⁻¹' output.restriction
         (((∃ layer : AtomLayer source.layers.bounds,
          ∃ family : Finset (source.incidence.Atom × source.incidence.Atom),
            bad.card ≤ L * family.card ∧
            (∀ pr ∈ family, pr.1 ∈ A ∧ pr.2 ∈ A ∧
              source.layers.atomLayer pr.1 = layer ∧ source.layers.atomLayer pr.2 = layer ∧
              source.incidence.PrimitivePair source.layers pr.1 pr.2 ∧
              source.incidence.ActualUniformStrongPairPorts D originalCell pr.1 pr.2 ∧
              ∀ z ∈ originalCell, source.incidence.definition124IsStronglyDegenerate source.layers
                (q1217PhysicalStateData D z) pr.1 pr.2) ∧
            (∀ pr ∈ family, ∀ pr' ∈ family, pr ≠ pr' →
              Disjoint (pairAtoms pr) (pairAtoms pr'))) ∧
         ∃ index : ℕ → ℕ, StrictMono index ∧ ∀ j Y,
           (q1217TallyComponents T)[j]? = some Y →
           InitialGainGoodness.Component.IsGood gain ctx ((q1217TallyComponents T).take j) Y →
             ∃ Z, output.molecule[index j]? = some Z ∧
               InitialGainGoodness.Component.IsGood gain outputCtx (output.molecule.take (index j)) Z) ∧
         (∀ Y ∈ output.molecule, 2 ≤ Y.atoms.card → Y ∈ q1217TallyComponents T)) ∧
         q97ActualProfileOwnerFamily source wf A D nativeD.eps gain output) := by
  intro _F _nativeD R measurable gain phase monotone T whole _ctx
  obtain ⟨tree, bound, certified, outputs⟩ :=
    q1217_actual_free_uniform_dense_owned_pair_family_with_profile_owners_and_empty_charges source wf regular full
      noTwo forest A convex D L lowest highest R measurable gain phase monotone T whole
  refine ⟨tree, bound, certified, ?_⟩
  intro branch
  obtain ⟨legal, sound, subset, measurableOutput, elementary, four, charge, packet, _emptyCharge⟩ := outputs branch
  exact ⟨legal, sound, subset, measurableOutput, elementary, four, charge, packet⟩

/-- Exact occurrence projection from the same owner-producing execution. -/
theorem q1217_actual_free_uniform_dense_owned_pair_family_with_occurrences
    (source : MoleculeData) (wf : source.WellFormed)
    (regular : source.incidence.IsRegular) (full : source.IsFull)
    (noTwo : source.incidence.NoTwoOvSegments)
    (forest : ∀ layer, source.ExactLayerClusterGraphIsForest wf layer)
    (A : Finset source.incidence.Atom)
    (convex : ∀ a ∈ A, ∀ b ∈ A, ∀ c,
      Relation.TransGen source.incidence.Parent a c →
      Relation.TransGen source.incidence.Parent c b → c ∈ A)
    {d : ℕ} (D : source.incidence.SplittingData d)
    (L : ℕ) (lowest : source.layers.bounds.ellLo = 1)
    (highest : source.layers.bounds.ellHi ≤ L) :
    let F := generalCutOutputData source wf A true
    let nativeD := p1218_actual_output_splittingData source wf A true D
    ∀ (R : Set (Definition94Variables d F.incidence)) (_measurable : MeasurableSet R)
      (gain : InitialGainSet F)
      (_phase : ∀ z ∈ R, ∀ e f, F.incidence.SameMaximalOvSegment e f → z.1 e = z.1 f)
      (_monotone : TimeMonotone F.incidence R)
      (T : F.incidence.proposition1217Tally) (_whole : T.start = Finset.univ),
    let ctx : GoodnessContext d F.incidence := ⟨nativeD.eps, R, F.links, F.layers⟩
    ∃ tree : OperationTree F.incidence (Definition94Variables d F.incidence),
      tree.subCases ≤ 8 ^ Fintype.card F.incidence.Atom ∧
      OperationTree.P818.SplitCertified tree ∧
      ∀ branch : tree.Branch,
        branch.Legal ⟨q1217TallyComponents T, R⟩ ∧
        (branch.run ⟨q1217TallyComponents T, R⟩).molecule.Sound ∧
        (branch.run ⟨q1217TallyComponents T, R⟩).restriction ⊆ R ∧
        MeasurableSet (branch.run ⟨q1217TallyComponents T, R⟩).restriction ∧
        (∀ Y ∈ (branch.run ⟨q1217TallyComponents T, R⟩).molecule, Y.IsElementary) ∧
        GoodnessContext.fourCount (branch.run ⟨q1217TallyComponents T, R⟩).molecule = T.fourCount ∧
        (q1217ActualRefinementChargedPositions gain ctx ⟨q1217TallyComponents T, R⟩).card ≤
          (q1217ActualRefinementChargedPositions gain ctx
            (branch.run ⟨q1217TallyComponents T, R⟩)).card ∧
        (let output := branch.run ⟨q1217TallyComponents T, R⟩
         let outputCtx : GoodnessContext d F.incidence := { ctx with restriction := output.restriction }
         let bad := q1217FinalBadIndices F gain outputCtx output.molecule
         let originalCell := (q1217ActualOutputState source wf A true d) ⁻¹' output.restriction
         ((∃ layer : AtomLayer source.layers.bounds,
          ∃ family : Finset (source.incidence.Atom × source.incidence.Atom),
            bad.card ≤ L * family.card ∧
            (∀ pr ∈ family, pr.1 ∈ A ∧ pr.2 ∈ A ∧
              source.layers.atomLayer pr.1 = layer ∧ source.layers.atomLayer pr.2 = layer ∧
              source.incidence.PrimitivePair source.layers pr.1 pr.2 ∧
              source.incidence.ActualUniformStrongPairPorts D originalCell pr.1 pr.2 ∧
              ∀ z ∈ originalCell, source.incidence.definition124IsStronglyDegenerate source.layers
                (q1217PhysicalStateData D z) pr.1 pr.2) ∧
            (∀ pr ∈ family, ∀ pr' ∈ family, pr ≠ pr' →
              Disjoint (pairAtoms pr) (pairAtoms pr'))) ∧
         ∃ index : ℕ → ℕ, StrictMono index ∧ ∀ j Y,
           (q1217TallyComponents T)[j]? = some Y →
           InitialGainGoodness.Component.IsGood gain ctx ((q1217TallyComponents T).take j) Y →
             ∃ Z, output.molecule[index j]? = some Z ∧
               InitialGainGoodness.Component.IsGood gain outputCtx (output.molecule.take (index j)) Z) ∧
         (∀ Y ∈ output.molecule, 2 ≤ Y.atoms.card → Y ∈ q1217TallyComponents T)) := by
  intro _F _nativeD R measurable gain phase monotone T whole _ctx
  obtain ⟨tree, bound, certified, outputs⟩ :=
    q1217_actual_free_uniform_dense_owned_pair_family_with_profile_owners source wf regular full
      noTwo forest A convex D L lowest highest R measurable gain phase monotone T whole
  refine ⟨tree, bound, certified, ?_⟩
  intro branch
  obtain ⟨legal, sound, subset, measurableOutput, elementary, four, charge, packet⟩ := outputs branch
  refine ⟨legal, sound, subset, measurableOutput, elementary, four, charge, ?_⟩
  intro _output _outputCtx _bad _originalCell
  exact packet.1


end
end Boltzmann.HardSphere
