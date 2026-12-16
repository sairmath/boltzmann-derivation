module

public import Boltzmann.Estimates.Prop97ActualProfileOwnerChoice13Gain
public import Boltzmann.Estimates.Prop1217ActualHalfbandOwnedLayers
public import Boltzmann.Estimates.Prop1217ActualCertifiedChargeRefinementSourceClauses
public import Boltzmann.Estimates.Prop1217ActualPrimitivePortCellSplittingSourceClauses
public import Boltzmann.Estimates.Prop1217ActualTallyOperationSourceClauses
public import Boltzmann.Estimates.Prop1217ActualUniformDenseOwnedPairFamilySourceClauses
public import Boltzmann.Estimates.Prop1217CompletedOriginalChoiceOneRunSourceClauses
public import Boltzmann.Estimates.Prop1217CompletedOriginalFamilyChoiceOneRunSourceClauses
public import Boltzmann.Estimates.Prop1217OriginalComponentChoiceOneTallySourceClauses
public import Boltzmann.Estimates.Prop97ActualClassAtomLogBoundSourceClauses
public import Boltzmann.Estimates.Prop97ClassSizeBoundsSourceClauses

/-!
# Chosen-completed full profile owners on the SAME actual SOME word

Consume the owner certificate of the actual once-produced profile output
at a genuine Word leaf. Halfband ownership confines the largest fiber
to the original layers actually completed by that same O-prefix; Choice13
then executes on the literal leaf cell and literal prefix datum. This
reader serves the sparse-before-refinement producer without selecting a
new tally, refiner or profile. Remaining completion and EMPTY payment
remain explicit.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical MeasureTheory Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open MoleculeData.GeneralCutComponents GeneralCutOutputRegular
open ActualProfileCutTree ActualProfileCutTree.P818
open Boltzmann.Molecule.RawIncidence.OperationTree.P818
open Proposition97Qualified
open scoped BigOperators

noncomputable section
attribute [local instance] Classical.propDecidable Classical.decEq

/-- The original selected layer is retained along with the actual
higher-gain partial Run. Its optional remaining piece is not classified
by this certificate. -/
def q97ActualChosenOwnerFamilyChoice13Gain
    (M N : LabeledMolecule) (one : AtomLayer M.data.layers.bounds)
    (trace : ODeletionPrefix M.data N.data) {d : ℕ}
    (D : N.data.incidence.SplittingData d)
    (support : Set (Definition94Variables d N.data.incidence))
    (family : Finset (N.data.incidence.Atom × N.data.incidence.Atom)) (gamma L : ℕ) : Prop :=
  let chosen := Finset.univ.filter
    (fun layer : AtomLayer M.data.layers.bounds => layer.val ≤ one.val)
  let ctx : GoodnessContext d N.data.incidence := ⟨D.eps, support, N.data.links, N.data.layers⟩
  support = ∅ ∨ ∃ layer : AtomLayer M.data.layers.bounds, layer ∈ chosen ∧
    let targetLayer := AtomLayer.cast trace.bounds_eq layer
    let fiber := family.filter (fun pr => N.data.layers.atomLayer pr.1 = targetLayer)
    ∃ result : ActualUniformOriginalChoice13Runs N.data (N.data.layers.atomsAt targetLayer)
        D support fiber gamma,
      family.card ≤ L * fiber.card ∧
      q97ActualPrimitivePortRunProgram N.data d result.one ∧
      q97ActualPrimitivePortRunProgram N.data d result.three ∧
      result.one.remaining = result.three.remaining ∧
      let selectedRun := actualNativePrimitivePortChoice13Run result
      selectedRun.start = Finset.univ ∧
      selectedRun.remaining = result.one.remaining ∧
      q97ActualPrimitivePortRunProgram N.data d selectedRun ∧
      upsilon d ^ 2 / (8 * (upsilon d * ((gamma : ℝ) + 1) + (d : ℝ)) * (L : ℝ)) *
        (family.card : ℝ) ≤ proposition1217Gain d
          (ctx.goodCount (selectedRun.steps.map (fun sa =>
            (CutComponent.remainderOf N.data.incidence sa.1).piece sa.2))) selectedRun.fourCount

private theorem largest_chosen_layer
    (M N : LabeledMolecule) (one : AtomLayer M.data.layers.bounds)
    (trace : ODeletionPrefix M.data N.data)
    (family : Finset (N.data.incidence.Atom × N.data.incidence.Atom))
    (owned : ∀ pr ∈ family, ∃ layer ∈ (Finset.univ.filter
        (fun layer : AtomLayer M.data.layers.bounds => layer.val ≤ one.val)),
      N.data.layers.atomLayer pr.1 = AtomLayer.cast trace.bounds_eq layer)
    (L : ℕ) (lowest : M.data.layers.bounds.ellLo = 1)
    (highest : M.data.layers.bounds.ellHi ≤ L) :
    ∃ layer : AtomLayer M.data.layers.bounds,
      layer ∈ (Finset.univ.filter (fun layer : AtomLayer M.data.layers.bounds => layer.val ≤ one.val)) ∧
      family.card ≤ L * (family.filter
        (fun pr => N.data.layers.atomLayer pr.1 = AtomLayer.cast trace.bounds_eq layer)).card := by
  let chosen := Finset.univ.filter
    (fun layer : AtomLayer M.data.layers.bounds => layer.val ≤ one.val)
  let owner := fun pr : N.data.incidence.Atom × N.data.incidence.Atom =>
    AtomLayer.cast trace.bounds_eq.symm (N.data.layers.atomLayer pr.1)
  have present : ∀ pr ∈ family, owner pr ∈ chosen := by
    intro pr member
    obtain ⟨layer, inChosen, same⟩ := owned pr member
    have equal : owner pr = layer := by
      apply Subtype.ext
      simp only [owner, AtomLayer.val_cast]
      simpa only [AtomLayer.val_cast] using congrArg Subtype.val same
    exact equal.symm ▸ inChosen
  let fibers := fun layer => (family.filter (fun pr => owner pr = layer)).card
  have live : chosen.Nonempty := ⟨one, by simp only [chosen, Finset.mem_filter,
    Finset.mem_univ, true_and, le_refl]⟩
  obtain ⟨layer, inChosen, largest⟩ := Finset.exists_max_image chosen fibers live
  have total : family.card = ∑ layer ∈ chosen, fibers layer :=
    Finset.card_eq_sum_card_fiberwise present
  have layerCount : chosen.card ≤ L := by
    have bounded : chosen.card ≤ Fintype.card (AtomLayer M.data.layers.bounds) :=
      (Finset.card_le_card (Finset.filter_subset _ _)).trans_eq (Finset.card_univ)
    rw [LayerBounds.card_atomLayer, lowest] at bounded
    have nonempty := M.data.layers.bounds.nonempty
    omega
  have sameFiber : (family.filter (fun pr => owner pr = layer)) =
      family.filter (fun pr => N.data.layers.atomLayer pr.1 = AtomLayer.cast trace.bounds_eq layer) := by
    ext pr
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨member, same⟩
      refine ⟨member, ?_⟩
      apply Subtype.ext
      simpa only [owner, AtomLayer.val_cast] using congrArg Subtype.val same
    · rintro ⟨member, same⟩
      refine ⟨member, ?_⟩
      apply Subtype.ext
      simpa only [owner, AtomLayer.val_cast] using congrArg Subtype.val same
  refine ⟨layer, inChosen, ?_⟩
  calc
    family.card = ∑ other ∈ chosen, fibers other := total
    _ ≤ ∑ _other ∈ chosen, fibers layer :=
      Finset.sum_le_sum (fun other member => largest other member)
    _ = chosen.card * fibers layer := by
      simp only [Finset.sum_const, nsmul_eq_mul, Nat.cast_id]
    _ ≤ L * fibers layer := Nat.mul_le_mul_right _ layerCount
    _ = _ := congrArg (fun set => L * set.card) sameFiber

private theorem chosen_owner_gain_of_completed_layers
    {parameters : MoleculeData.Definition320Parameters} (M N : LabeledMolecule)
    (one : AtomLayer M.data.layers.bounds)
    (completedLayers : Finset (AtomLayer M.data.layers.bounds))
    (ownerLayers : (Finset.univ.filter
        (fun layer : AtomLayer M.data.layers.bounds => layer.val ≤ one.val)) ⊆ completedLayers)
    (trace : ODeletionPrefix M.data N.data)
    (sourceForests : ∀ layer, M.data.ExactLayerClusterGraphIsForest M.wellFormed layer)
    (sourceCaps : ∀ layer ∈ completedLayers,
      ∀ cluster : M.data.ExactLayerCluster layer,
        M.data.exactLayerClusterRecollisionNumber M.wellFormed layer cluster ≤
          (parameters.recollisionCap : ℤ))
    (completed : trace.IsCompletedOriginalLayerRefinement rfl completedLayers.toList)
    (full : N.data.IsFull) (noTwo : N.data.incidence.NoTwoOvSegments)
    {d : ℕ} (D : N.data.incidence.SplittingData d)
    (support : Set (Definition94Variables d N.data.incidence))
    (constant : N.data.incidence.SegmentConstant support)
    (family : Finset (N.data.incidence.Atom × N.data.incidence.Atom))
    (owned : ∀ pr ∈ family, ∃ layer ∈ (Finset.univ.filter
        (fun layer : AtomLayer M.data.layers.bounds => layer.val ≤ one.val)),
      N.data.layers.atomLayer pr.1 = AtomLayer.cast trace.bounds_eq layer)
    (evidence : ∀ pr ∈ family,
      N.data.incidence.ActualUniformStrongPairPorts D support pr.1 pr.2 ∧
        N.data.incidence.PrimitivePair N.data.layers pr.1 pr.2)
    (apart : ∀ pr ∈ family, ∀ other ∈ family, pr ≠ other →
      Disjoint (pairAtoms pr) (pairAtoms other))
    (lowest : M.data.layers.bounds.ellLo = 1)
    (highest : M.data.layers.bounds.ellHi ≤ parameters.L) :
    q97ActualChosenOwnerFamilyChoice13Gain M N one trace D support family
      parameters.recollisionCap parameters.L := by
  have positive : 0 < parameters.L := by
    have nonempty := M.data.layers.bounds.nonempty
    omega
  obtain ⟨layer, inChosen, density⟩ := largest_chosen_layer M N one trace family owned
    parameters.L lowest highest
  let targetLayer := AtomLayer.cast trace.bounds_eq layer
  let fiber := family.filter (fun pr => N.data.layers.atomLayer pr.1 = targetLayer)
  have subset : fiber ⊆ family := Finset.filter_subset _ _
  have onLayer : ∀ pr ∈ fiber, N.data.layers.atomLayer pr.1 = targetLayer :=
    fun _ member => (Finset.mem_filter.mp member).2
  have regular := N.data.incidence.isRegular_of_isFull full
  have executed := q1217_source_abc_uniform_completed_original_family_choice13_run M N
    sourceForests completedLayers sourceCaps trace completed
    layer (ownerLayers inChosen) regular full noTwo D support constant fiber onLayer
    (fun pr member => evidence pr (subset member))
    (fun pr member other otherMember different =>
      apart pr (subset member) other (subset otherMember) different)
  rcases executed with empty | ⟨result⟩
  · exact Or.inl empty
  · obtain ⟨result⟩ := result
    let ctx : GoodnessContext d N.data.incidence := ⟨D.eps, support, N.data.links, N.data.layers⟩
    let gain := fun Q : N.data.incidence.proposition1217Run => proposition1217Gain d
      (ctx.goodCount (Q.steps.map (fun sa =>
        (CutComponent.remainderOf N.data.incidence sa.1).piece sa.2))) Q.fourCount
    have oneCredit := q97_actual_uniform_choice_one_goodCount N.data N.wellFormed regular
      (N.data.layers.atomsAt targetLayer) D support fiber parameters.recollisionCap result
    have first : upsilon d / 2 * (result.selected.card : ℝ) ≤ gain result.one := by
      dsimp only [gain, proposition1217Gain]
      rw [result.oneFour]
      simp only [Nat.cast_zero, mul_zero, sub_zero]
      exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr oneCredit)
        (div_nonneg (upsilon_pos d).le (by norm_num))
    have selected := actual_native_primitive_port_choice13_run_program result
    have raw := q1217_choice13_dense_layer_gain_numeric d parameters.recollisionCap parameters.L
      family.card fiber.card result.selected.card
      (ctx.goodCount (result.three.steps.map (fun sa =>
        (CutComponent.remainderOf N.data.incidence sa.1).piece sa.2))) result.three.fourCount
      positive density result.familyBound result.threeFour
    refine Or.inr ⟨layer, inChosen, result, density,
      q97_actual_primitive_port_run_program N.data d result.one result.oneStart,
      q97_actual_primitive_port_run_program N.data d result.three result.threeStart,
      result.oneEnd.trans result.threeEnd.symm, ?_⟩
    intro selectedRun
    refine ⟨selected.2.1, selected.2.2.1, selected.2.2.2.1, ?_⟩
    calc
      _ ≤ max (upsilon d / 2 * (result.selected.card : ℝ)) (gain result.three) := raw
      _ ≤ max (gain result.one) (gain result.three) := max_le_max first le_rfl
      _ = gain (actualNativePrimitivePortChoice13Run result) := selected.2.2.2.2.2.symm

private theorem chosen_owner_gain
    {parameters : MoleculeData.Definition320Parameters} (M N : LabeledMolecule)
    (one : AtomLayer M.data.layers.bounds) (trace : ODeletionPrefix M.data N.data)
    (sourceForests : ∀ layer, M.data.ExactLayerClusterGraphIsForest M.wellFormed layer)
    (sourceCaps : ∀ layer ∈ (Finset.univ.filter
        (fun layer : AtomLayer M.data.layers.bounds => layer.val ≤ one.val)),
      ∀ cluster : M.data.ExactLayerCluster layer,
        M.data.exactLayerClusterRecollisionNumber M.wellFormed layer cluster ≤
          (parameters.recollisionCap : ℤ))
    (completed : trace.IsCompletedOriginalLayerRefinement rfl
      (Finset.univ.filter
        (fun layer : AtomLayer M.data.layers.bounds => layer.val ≤ one.val)).toList)
    (full : N.data.IsFull) (noTwo : N.data.incidence.NoTwoOvSegments)
    {d : ℕ} (D : N.data.incidence.SplittingData d)
    (support : Set (Definition94Variables d N.data.incidence))
    (constant : N.data.incidence.SegmentConstant support)
    (family : Finset (N.data.incidence.Atom × N.data.incidence.Atom))
    (owned : ∀ pr ∈ family, ∃ layer ∈ (Finset.univ.filter
        (fun layer : AtomLayer M.data.layers.bounds => layer.val ≤ one.val)),
      N.data.layers.atomLayer pr.1 = AtomLayer.cast trace.bounds_eq layer)
    (evidence : ∀ pr ∈ family,
      N.data.incidence.ActualUniformStrongPairPorts D support pr.1 pr.2 ∧
        N.data.incidence.PrimitivePair N.data.layers pr.1 pr.2)
    (apart : ∀ pr ∈ family, ∀ other ∈ family, pr ≠ other →
      Disjoint (pairAtoms pr) (pairAtoms other))
    (lowest : M.data.layers.bounds.ellLo = 1)
    (highest : M.data.layers.bounds.ellHi ≤ parameters.L) :
    q97ActualChosenOwnerFamilyChoice13Gain M N one trace D support family
      parameters.recollisionCap parameters.L := by
  exact chosen_owner_gain_of_completed_layers M N one
    (Finset.univ.filter
        (fun layer : AtomLayer M.data.layers.bounds => layer.val ≤ one.val)) (Finset.Subset.refl _) trace sourceForests sourceCaps completed
    full noTwo D support constant family owned evidence apart lowest highest

namespace Proposition97Qualified

/-- Consume the actual full owner family on this SAME Word leaf. The
original source clauses, actual completed cutoff and literal halfband
produce the target geometry and selected-layer Gamma inputs internally.
The owner/image inputs are same-execution certificates, not count/gain
bounds. No canonical datum replaces the literal prefix datum. -/
theorem q97_actual_halfband_profile_word_chosen_owner_choice13_gain_of_completed_layers
    {source : InitialGainMolecule} {factorFamily : Family} {d : ℕ} {epsilon : ℝ}
    {parameters : MoleculeData.Definition320Parameters}
    (sourceForests : ∀ layer : AtomLayer source.molecule.data.layers.bounds,
      source.molecule.data.ExactLayerClusterGraphIsForest source.molecule.wellFormed layer)
    (sourceNoTwo : source.molecule.data.incidence.NoTwoOvSegments)
    (one : AtomLayer source.molecule.data.layers.bounds)
    (completedLayers : Finset (AtomLayer source.molecule.data.layers.bounds))
    (ownerLayers : (Finset.univ.filter
        (fun layer : AtomLayer source.molecule.data.layers.bounds => layer.val ≤ one.val)) ⊆ completedLayers)
    (sourceCaps : ∀ layer ∈ completedLayers,
      ∀ cluster : source.molecule.data.ExactLayerCluster layer,
        source.molecule.data.exactLayerClusterRecollisionNumber source.molecule.wellFormed layer cluster ≤
          (parameters.recollisionCap : ℤ))
    (input : QualifiedSourceInput source factorFamily d epsilon)
    (originalD : source.molecule.data.incidence.SplittingData d)
    (originalEpsilon : originalD.eps = epsilon)
    (word : Word source d) (leaf : Leaf word)
    (completed : (word.trace leaf.1).IsCompletedOriginalLayerRefinement rfl completedLayers.toList)
    (R : (word.target leaf.1).layers.Refinement)
    (lower upper : ThinLayer (word.target leaf.1).layers.bounds)
    (cutoff : upper.layer = AtomLayer.cast (word.trace leaf.1).bounds_eq one)
    (output : OperationTree.State
      (generalCutOutputData (word.target leaf.1) (word.trace leaf.1).target_wellFormed
        (R.atomsThinIcc lower upper) true).incidence
      (Definition94Variables d
        (generalCutOutputData (word.target leaf.1) (word.trace leaf.1).target_wellFormed
          (R.atomsThinIcc lower upper) true).incidence))
    (owners : q97ActualProfileOwnerFamily (word.target leaf.1) (word.trace leaf.1).target_wellFormed
      (R.atomsThinIcc lower upper) (q1218_actual_prefix_splittingData (word.trace leaf.1) originalD)
      epsilon
      (q1217ActualOutputGain (word.target leaf.1) (word.trace leaf.1).target_wellFormed
        (R.atomsThinIcc lower upper) (inheritedGain word leaf) true) output)
    (image : q1217ActualOutputState (word.target leaf.1) (word.trace leaf.1).target_wellFormed
        (R.atomsThinIcc lower upper) true d ''
      (goodnessContext input word leaf).restriction ⊆ output.restriction)
    (lowest : source.molecule.data.layers.bounds.ellLo = 1)
    (highest : source.molecule.data.layers.bounds.ellHi ≤ parameters.L) :
    let N := word.target leaf.1
    let wf := (word.trace leaf.1).target_wellFormed
    let trace := word.trace leaf.1
    let current : LabeledMolecule :=
      { data := N
        wellFormed := wf
        labels := ⟨trace.lineEquiv.symm.toEmbedding.trans source.molecule.labels.toEmbedding⟩ }
    let D := q1218_actual_prefix_splittingData trace originalD
    let A := R.atomsThinIcc lower upper
    let F := generalCutOutputData N wf A true
    let gain := q1217ActualOutputGain N wf A (inheritedGain word leaf) true
    let decode := fun a : F.incidence.Atom => (generalCutOutputAtomEquiv N wf A true a).val
    let bad := q1217FinalBadIndices F gain
      (⟨epsilon, output.restriction, F.links, F.layers⟩ : GoodnessContext d F.incidence) output.molecule
    D.eps = epsilon ∧
      ∃ family : Finset (N.incidence.Atom × N.incidence.Atom),
        family.card = bad.card ∧
        family.image pairAtoms = bad.image (fun i => (output.molecule[i.val]).atoms.image decode) ∧
        (∀ pr ∈ family, pr.1 ∈ A ∧ pr.2 ∈ A ∧
          N.layers.atomLayer pr.1 = N.layers.atomLayer pr.2 ∧
          N.incidence.PrimitivePair N.layers pr.1 pr.2 ∧
          N.incidence.ActualUniformStrongPairPorts D
            (goodnessContext input word leaf).restriction pr.1 pr.2) ∧
        (∀ pr ∈ family, ∀ other ∈ family, pr ≠ other →
          Disjoint (pairAtoms pr) (pairAtoms other)) ∧
        (∀ pr ∈ family, ∃ layer ∈ (Finset.univ.filter
            (fun layer : AtomLayer source.molecule.data.layers.bounds => layer.val ≤ one.val)),
          N.layers.atomLayer pr.1 = AtomLayer.cast trace.bounds_eq layer) ∧
        q97ActualChosenOwnerFamilyChoice13Gain source.molecule current one trace D
          (goodnessContext input word leaf).restriction family parameters.recollisionCap parameters.L := by
  intro N wf trace current D A F gain decode bad
  have full : N.IsFull := trace.target_isFull input.full
  have noTwo : N.incidence.NoTwoOvSegments := q1218_actual_prefix_noTwo trace sourceNoTwo
  have constant : N.incidence.SegmentConstant (goodnessContext input word leaf).restriction :=
    q97_actual_leaf_segment_constant input word leaf
  have epsilonRead : D.eps = epsilon := by
    change originalD.eps = epsilon
    exact originalEpsilon
  obtain ⟨family, cardinal, carrier, physical, apart⟩ := owners
  have subset : (goodnessContext input word leaf).restriction ⊆
      q1217ActualOutputState N wf A true d ⁻¹' output.restriction := by
    intro point member
    exact image ⟨point, member, rfl⟩
  have restricted : ∀ pr ∈ family, pr.1 ∈ A ∧ pr.2 ∈ A ∧
      N.layers.atomLayer pr.1 = N.layers.atomLayer pr.2 ∧
      N.incidence.PrimitivePair N.layers pr.1 pr.2 ∧
      N.incidence.ActualUniformStrongPairPorts D
        (goodnessContext input word leaf).restriction pr.1 pr.2 := by
    intro pr member
    obtain ⟨first, second, same, primitive, uniform⟩ := physical pr member
    exact ⟨first, second, same, primitive, uniform.restrict subset⟩
  have bandOwners : ∀ atom ∈ A, ∃ layer ∈ (Finset.univ.filter
        (fun layer : AtomLayer source.molecule.data.layers.bounds => layer.val ≤ one.val)),
      N.layers.atomLayer atom = AtomLayer.cast trace.bounds_eq layer :=
    q1217_actual_halfband_owned_layers source.molecule current one trace R lower upper cutoff
  have owned : ∀ pr ∈ family, ∃ layer ∈ (Finset.univ.filter
        (fun layer : AtomLayer source.molecule.data.layers.bounds => layer.val ≤ one.val)),
      N.layers.atomLayer pr.1 = AtomLayer.cast trace.bounds_eq layer :=
    fun pr member => bandOwners pr.1 (restricted pr member).1
  refine ⟨epsilonRead, family, cardinal, carrier, restricted, apart, owned, ?_⟩
  exact chosen_owner_gain_of_completed_layers source.molecule current one completedLayers ownerLayers
    trace sourceForests sourceCaps completed
    full noTwo D (goodnessContext input word leaf).restriction constant family owned
    (fun pr member => ⟨(restricted pr member).2.2.2.2, (restricted pr member).2.2.2.1⟩)
    apart lowest highest

/-- Exact historical cutoff-completion head: use the original executed
layer list in the same once-produced owner executor. -/
theorem q97_actual_halfband_profile_word_chosen_owner_choice13_gain
    {source : InitialGainMolecule} {factorFamily : Family} {d : ℕ} {epsilon : ℝ}
    {parameters : MoleculeData.Definition320Parameters}
    (sourceForests : ∀ layer : AtomLayer source.molecule.data.layers.bounds,
      source.molecule.data.ExactLayerClusterGraphIsForest source.molecule.wellFormed layer)
    (sourceNoTwo : source.molecule.data.incidence.NoTwoOvSegments)
    (one : AtomLayer source.molecule.data.layers.bounds)
    (sourceCaps : ∀ layer ∈ (Finset.univ.filter
        (fun layer : AtomLayer source.molecule.data.layers.bounds => layer.val ≤ one.val)),
      ∀ cluster : source.molecule.data.ExactLayerCluster layer,
        source.molecule.data.exactLayerClusterRecollisionNumber source.molecule.wellFormed layer cluster ≤
          (parameters.recollisionCap : ℤ))
    (input : QualifiedSourceInput source factorFamily d epsilon)
    (originalD : source.molecule.data.incidence.SplittingData d)
    (originalEpsilon : originalD.eps = epsilon)
    (word : Word source d) (leaf : Leaf word)
    (completed : (word.trace leaf.1).IsCompletedOriginalLayerRefinement rfl
      (Finset.univ.filter
        (fun layer : AtomLayer source.molecule.data.layers.bounds => layer.val ≤ one.val)).toList)
    (R : (word.target leaf.1).layers.Refinement)
    (lower upper : ThinLayer (word.target leaf.1).layers.bounds)
    (cutoff : upper.layer = AtomLayer.cast (word.trace leaf.1).bounds_eq one)
    (output : OperationTree.State
      (generalCutOutputData (word.target leaf.1) (word.trace leaf.1).target_wellFormed
        (R.atomsThinIcc lower upper) true).incidence
      (Definition94Variables d
        (generalCutOutputData (word.target leaf.1) (word.trace leaf.1).target_wellFormed
          (R.atomsThinIcc lower upper) true).incidence))
    (owners : q97ActualProfileOwnerFamily (word.target leaf.1) (word.trace leaf.1).target_wellFormed
      (R.atomsThinIcc lower upper) (q1218_actual_prefix_splittingData (word.trace leaf.1) originalD)
      epsilon
      (q1217ActualOutputGain (word.target leaf.1) (word.trace leaf.1).target_wellFormed
        (R.atomsThinIcc lower upper) (inheritedGain word leaf) true) output)
    (image : q1217ActualOutputState (word.target leaf.1) (word.trace leaf.1).target_wellFormed
        (R.atomsThinIcc lower upper) true d ''
      (goodnessContext input word leaf).restriction ⊆ output.restriction)
    (lowest : source.molecule.data.layers.bounds.ellLo = 1)
    (highest : source.molecule.data.layers.bounds.ellHi ≤ parameters.L) :
    let N := word.target leaf.1
    let wf := (word.trace leaf.1).target_wellFormed
    let trace := word.trace leaf.1
    let current : LabeledMolecule :=
      { data := N
        wellFormed := wf
        labels := ⟨trace.lineEquiv.symm.toEmbedding.trans source.molecule.labels.toEmbedding⟩ }
    let D := q1218_actual_prefix_splittingData trace originalD
    let A := R.atomsThinIcc lower upper
    let F := generalCutOutputData N wf A true
    let gain := q1217ActualOutputGain N wf A (inheritedGain word leaf) true
    let decode := fun a : F.incidence.Atom => (generalCutOutputAtomEquiv N wf A true a).val
    let bad := q1217FinalBadIndices F gain
      (⟨epsilon, output.restriction, F.links, F.layers⟩ : GoodnessContext d F.incidence) output.molecule
    D.eps = epsilon ∧
      ∃ family : Finset (N.incidence.Atom × N.incidence.Atom),
        family.card = bad.card ∧
        family.image pairAtoms = bad.image (fun i => (output.molecule[i.val]).atoms.image decode) ∧
        (∀ pr ∈ family, pr.1 ∈ A ∧ pr.2 ∈ A ∧
          N.layers.atomLayer pr.1 = N.layers.atomLayer pr.2 ∧
          N.incidence.PrimitivePair N.layers pr.1 pr.2 ∧
          N.incidence.ActualUniformStrongPairPorts D
            (goodnessContext input word leaf).restriction pr.1 pr.2) ∧
        (∀ pr ∈ family, ∀ other ∈ family, pr ≠ other →
          Disjoint (pairAtoms pr) (pairAtoms other)) ∧
        (∀ pr ∈ family, ∃ layer ∈ (Finset.univ.filter
            (fun layer : AtomLayer source.molecule.data.layers.bounds => layer.val ≤ one.val)),
          N.layers.atomLayer pr.1 = AtomLayer.cast trace.bounds_eq layer) ∧
        q97ActualChosenOwnerFamilyChoice13Gain source.molecule current one trace D
          (goodnessContext input word leaf).restriction family parameters.recollisionCap parameters.L := by
  exact q97_actual_halfband_profile_word_chosen_owner_choice13_gain_of_completed_layers sourceForests sourceNoTwo one
    (Finset.univ.filter
        (fun layer : AtomLayer source.molecule.data.layers.bounds => layer.val ≤ one.val)) (Finset.Subset.refl _) sourceCaps input originalD originalEpsilon
    word leaf completed R lower upper cutoff output owners image lowest highest

end Proposition97Qualified
end
end Boltzmann.HardSphere
