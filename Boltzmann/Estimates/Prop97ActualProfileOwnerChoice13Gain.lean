module

public import Boltzmann.Estimates.Prop97ActualProfileOwnerFamily
public import Boltzmann.Estimates.Prop97ActualNativePrimitivePortGain
public import Boltzmann.Estimates.Prop97ActualUniformChoiceOneGoodCount
public import Boltzmann.Estimates.Prop1217ActualTallyOperationSourceClauses
public import Boltzmann.Estimates.Prop1217CompletedOriginalChoiceOneRunSourceClauses
public import Boltzmann.Estimates.Prop1217CompletedOriginalFamilyChoiceOneRunSourceClauses
public import Boltzmann.Estimates.Prop1217OriginalComponentChoiceOneTallySourceClauses
public import Boltzmann.Estimates.Prop97ActualClassAtomLogBoundSourceClauses
public import Boltzmann.Estimates.Prop97ClassSizeBoundsSourceClauses
public import Boltzmann.Estimates.Prop97PrimitivePortWitnessCaseCostSourceClauses

/-!
# Actual gain of the entire same-profile owner family

All final bad indices retain their exact owner family. Its physical-layer
partition chooses one largest fiber; the existing completed Choice13
executor and the actual One count then produce a genuine higher-gain Run.
The original physical cell may be smaller than the native output preimage:
uniform certificates restrict to that same cell without dropping any pair.
No new profile, tally, refiner or reference state chooses the family.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open MoleculeData.GeneralCutComponents
open ActualProfileCutTree ActualProfileCutTree.P818
open Boltzmann.Molecule.RawIncidence.OperationTree.P818
open Proposition97Qualified
open scoped BigOperators

noncomputable section
attribute [local instance] Classical.propDecidable Classical.decEq

/-- A true partial-Run gain certificate on the given original physical
cell. The full family's cardinality is used before selecting its layer. -/
def q97ActualUniformOwnerFamilyChoice13Gain
    (data : MoleculeData) {d : ℕ} (D : data.incidence.SplittingData d)
    (support : Set (Definition94Variables d data.incidence))
    (family : Finset (data.incidence.Atom × data.incidence.Atom)) (gamma L : ℕ) : Prop :=
  let ctx : GoodnessContext d data.incidence := ⟨D.eps, support, data.links, data.layers⟩
  support = ∅ ∨ ∃ layer : AtomLayer data.layers.bounds,
    let fiber := family.filter (fun pr => data.layers.atomLayer pr.1 = layer)
    ∃ result : ActualUniformOriginalChoice13Runs data (data.layers.atomsAt layer)
        D support fiber gamma,
      family.card ≤ L * fiber.card ∧
      q97ActualPrimitivePortRunProgram data d result.one ∧
      q97ActualPrimitivePortRunProgram data d result.three ∧
      result.one.remaining = result.three.remaining ∧
      let chosen := actualNativePrimitivePortChoice13Run result
      chosen.start = Finset.univ ∧
      chosen.remaining = result.one.remaining ∧
      q97ActualPrimitivePortRunProgram data d chosen ∧
      upsilon d ^ 2 / (8 * (upsilon d * ((gamma : ℝ) + 1) + (d : ℝ)) * (L : ℝ)) *
        (family.card : ℝ) ≤ proposition1217Gain d
          (ctx.goodCount (chosen.steps.map (fun sa =>
            (CutComponent.remainderOf data.incidence sa.1).piece sa.2))) chosen.fourCount

private theorem entire_family_largest_layer
    (data : MoleculeData)
    (family : Finset (data.incidence.Atom × data.incidence.Atom))
    (L : ℕ) (layerCount : Fintype.card (AtomLayer data.layers.bounds) ≤ L) :
    ∃ layer : AtomLayer data.layers.bounds,
      family.card ≤ L * (family.filter (fun pr => data.layers.atomLayer pr.1 = layer)).card := by
  let fibers := fun layer : AtomLayer data.layers.bounds =>
    (family.filter (fun pr => data.layers.atomLayer pr.1 = layer)).card
  obtain ⟨layer, _present, largest⟩ := Finset.exists_max_image Finset.univ fibers
    ⟨data.layers.bounds.bottom, Finset.mem_univ _⟩
  have total : family.card = ∑ layer : AtomLayer data.layers.bounds, fibers layer :=
    Finset.card_eq_sum_card_fiberwise (fun _ _ => Finset.mem_univ _)
  refine ⟨layer, ?_⟩
  calc
    family.card = ∑ other : AtomLayer data.layers.bounds, fibers other := total
    _ ≤ ∑ _other : AtomLayer data.layers.bounds, fibers layer :=
      Finset.sum_le_sum (fun other member => largest other member)
    _ = Fintype.card (AtomLayer data.layers.bounds) * fibers layer := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.cast_id]
    _ ≤ L * fibers layer := Nat.mul_le_mul_right (fibers layer) layerCount

/-- Consume a complete certified family without a count or gain premise.
All component caps come from the SAME all-layer completed original prefix. -/
theorem q97_actual_uniform_owner_family_choice13_gain_of_completed
    {parameters : MoleculeData.Definition320Parameters} (M N : LabeledMolecule)
    (trace : ODeletionPrefix M.data N.data)
    (sourceForests : ∀ layer : AtomLayer M.data.layers.bounds,
      M.data.ExactLayerClusterGraphIsForest M.wellFormed layer)
    (sourceCaps : ∀ layer : AtomLayer M.data.layers.bounds, ∀ cluster : M.data.ExactLayerCluster layer,
      M.data.exactLayerClusterRecollisionNumber M.wellFormed layer cluster ≤
        (parameters.recollisionCap : ℤ))
    (completed : trace.IsCompletedOriginalLayerRefinement rfl
      (Finset.univ : Finset (AtomLayer M.data.layers.bounds)).toList)
    (full : N.data.IsFull) (noTwo : N.data.incidence.NoTwoOvSegments)
    {d : ℕ} (D : N.data.incidence.SplittingData d)
    (support : Set (Definition94Variables d N.data.incidence))
    (constant : N.data.incidence.SegmentConstant support)
    (family : Finset (N.data.incidence.Atom × N.data.incidence.Atom))
    (evidence : ∀ pr ∈ family,
      N.data.incidence.ActualUniformStrongPairPorts D support pr.1 pr.2 ∧
        N.data.incidence.PrimitivePair N.data.layers pr.1 pr.2)
    (apart : ∀ pr ∈ family, ∀ other ∈ family, pr ≠ other →
      Disjoint (pairAtoms pr) (pairAtoms other))
    (L : ℕ) (lowest : M.data.layers.bounds.ellLo = 1)
    (highest : M.data.layers.bounds.ellHi ≤ L) :
    q97ActualUniformOwnerFamilyChoice13Gain N.data D support family parameters.recollisionCap L := by
  have positive : 0 < L := by
    have nonempty := M.data.layers.bounds.nonempty
    omega
  have layerCount : Fintype.card (AtomLayer N.data.layers.bounds) ≤ L := by
    rw [LayerBounds.card_atomLayer, ← trace.bounds_eq, lowest]
    omega
  obtain ⟨layer, density⟩ := entire_family_largest_layer N.data family L layerCount
  let originalLayer := AtomLayer.cast trace.bounds_eq.symm layer
  have same : AtomLayer.cast trace.bounds_eq originalLayer = layer := by
    apply Subtype.ext
    simp only [originalLayer, AtomLayer.val_cast]
  let fiber := family.filter (fun pr => N.data.layers.atomLayer pr.1 = layer)
  have subset : fiber ⊆ family := Finset.filter_subset _ _
  have onLayer : ∀ pr ∈ fiber,
      N.data.layers.atomLayer pr.1 = AtomLayer.cast trace.bounds_eq originalLayer := by
    intro pr member
    exact (Finset.mem_filter.mp member).2.trans same.symm
  have regular := N.data.incidence.isRegular_of_isFull full
  have executed := q1217_source_abc_uniform_completed_original_family_choice13_run
    M N sourceForests Finset.univ (fun ell _ cluster => sourceCaps ell cluster) trace completed
    originalLayer (Finset.mem_univ _) regular full noTwo D support constant fiber onLayer
    (fun pr member => evidence pr (subset member))
    (fun pr member other otherMember different =>
      apart pr (subset member) other (subset otherMember) different)
  rw [same] at executed
  rcases executed with empty | ⟨result⟩
  · exact Or.inl empty
  · obtain ⟨result⟩ := result
    let ctx : GoodnessContext d N.data.incidence := ⟨D.eps, support, N.data.links, N.data.layers⟩
    let gain := fun R : N.data.incidence.proposition1217Run => proposition1217Gain d
      (ctx.goodCount (R.steps.map (fun sa =>
        (CutComponent.remainderOf N.data.incidence sa.1).piece sa.2))) R.fourCount
    have oneCredit := q97_actual_uniform_choice_one_goodCount N.data N.wellFormed regular
      (N.data.layers.atomsAt layer) D support fiber parameters.recollisionCap result
    have first : upsilon d / 2 * (result.selected.card : ℝ) ≤ gain result.one := by
      dsimp only [gain, proposition1217Gain]
      rw [result.oneFour]
      simp only [Nat.cast_zero, mul_zero, sub_zero]
      exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr oneCredit)
        (div_nonneg (upsilon_pos d).le (by norm_num))
    have selected := actual_native_primitive_port_choice13_run_program result
    have raw := q1217_choice13_dense_layer_gain_numeric d parameters.recollisionCap L
      family.card fiber.card result.selected.card
      (ctx.goodCount (result.three.steps.map (fun sa =>
        (CutComponent.remainderOf N.data.incidence sa.1).piece sa.2))) result.three.fourCount
      positive density result.familyBound result.threeFour
    refine Or.inr ⟨layer, result, density,
      q97_actual_primitive_port_run_program N.data d result.one result.oneStart,
      q97_actual_primitive_port_run_program N.data d result.three result.threeStart,
      result.oneEnd.trans result.threeEnd.symm, ?_⟩
    intro chosen
    refine ⟨selected.2.1, selected.2.2.1, selected.2.2.2.1, ?_⟩
    calc
      _ ≤ max (upsilon d / 2 * (result.selected.card : ℝ)) (gain result.three) := raw
      _ ≤ max (gain result.one) (gain result.three) := max_le_max first le_rfl
      _ = gain (actualNativePrimitivePortChoice13Run result) := selected.2.2.2.2.2.symm

/-- Read the entire final J family from the SAME execution certificate,
then execute its genuine largest-layer gain on the actual original cell.
The physical image containment only restricts uniform certificates; it
never removes family members or replaces the final bad count. -/
theorem q97_actual_same_profile_owner_family_choice13_gain_of_completed
    {parameters : MoleculeData.Definition320Parameters} (M N : LabeledMolecule)
    (trace : ODeletionPrefix M.data N.data)
    (sourceForests : ∀ layer : AtomLayer M.data.layers.bounds,
      M.data.ExactLayerClusterGraphIsForest M.wellFormed layer)
    (sourceCaps : ∀ layer : AtomLayer M.data.layers.bounds, ∀ cluster : M.data.ExactLayerCluster layer,
      M.data.exactLayerClusterRecollisionNumber M.wellFormed layer cluster ≤
        (parameters.recollisionCap : ℤ))
    (completed : trace.IsCompletedOriginalLayerRefinement rfl
      (Finset.univ : Finset (AtomLayer M.data.layers.bounds)).toList)
    (full : N.data.IsFull) (noTwo : N.data.incidence.NoTwoOvSegments)
    {d : ℕ} (A : Finset N.data.incidence.Atom) (D : N.data.incidence.SplittingData d)
    (epsilon : ℝ) (_epsilonRead : D.eps = epsilon)
    (gain : InitialGainSet (generalCutOutputData N.data N.wellFormed A true))
    (output : OperationTree.State (generalCutOutputData N.data N.wellFormed A true).incidence
      (Definition94Variables d (generalCutOutputData N.data N.wellFormed A true).incidence))
    (owners : q97ActualProfileOwnerFamily N.data N.wellFormed A D epsilon gain output)
    (support : Set (Definition94Variables d N.data.incidence))
    (inside : q1217ActualOutputState N.data N.wellFormed A true d '' support ⊆ output.restriction)
    (constant : N.data.incidence.SegmentConstant support)
    (L : ℕ) (lowest : M.data.layers.bounds.ellLo = 1)
    (highest : M.data.layers.bounds.ellHi ≤ L) :
    let F := generalCutOutputData N.data N.wellFormed A true
    let decode := fun a : F.incidence.Atom => (generalCutOutputAtomEquiv N.data N.wellFormed A true a).val
    let ctx : GoodnessContext d F.incidence := ⟨epsilon, output.restriction, F.links, F.layers⟩
    let bad := q1217FinalBadIndices F gain ctx output.molecule
    ∃ family : Finset (N.data.incidence.Atom × N.data.incidence.Atom),
      family.card = bad.card ∧
      family.image pairAtoms = bad.image (fun i => (output.molecule[i.val]).atoms.image decode) ∧
      (∀ pr ∈ family, pr.1 ∈ A ∧ pr.2 ∈ A ∧
        N.data.layers.atomLayer pr.1 = N.data.layers.atomLayer pr.2 ∧
        N.data.incidence.PrimitivePair N.data.layers pr.1 pr.2 ∧
        N.data.incidence.ActualUniformStrongPairPorts D support pr.1 pr.2) ∧
      (∀ pr ∈ family, ∀ other ∈ family, pr ≠ other →
        Disjoint (pairAtoms pr) (pairAtoms other)) ∧
      q97ActualUniformOwnerFamilyChoice13Gain N.data D support family parameters.recollisionCap L := by
  intro F decode ctx bad
  obtain ⟨family, cardinal, image, physical, apart⟩ := owners
  have subset : support ⊆ q1217ActualOutputState N.data N.wellFormed A true d ⁻¹' output.restriction := by
    intro point member
    exact inside ⟨point, member, rfl⟩
  have restricted : ∀ pr ∈ family, pr.1 ∈ A ∧ pr.2 ∈ A ∧
      N.data.layers.atomLayer pr.1 = N.data.layers.atomLayer pr.2 ∧
      N.data.incidence.PrimitivePair N.data.layers pr.1 pr.2 ∧
      N.data.incidence.ActualUniformStrongPairPorts D support pr.1 pr.2 := by
    intro pr member
    obtain ⟨first, second, same, primitive, uniform⟩ := physical pr member
    exact ⟨first, second, same, primitive, uniform.restrict subset⟩
  refine ⟨family, cardinal, image, restricted, apart, ?_⟩
  exact q97_actual_uniform_owner_family_choice13_gain_of_completed M N trace sourceForests sourceCaps
    completed full noTwo D support constant family
    (fun pr member => ⟨(restricted pr member).2.2.2.2, (restricted pr member).2.2.2.1⟩)
    apart L lowest highest

end
end Boltzmann.HardSphere
