module

public import Boltzmann.HardSphere.Section5RestrictedCComponentConditions
public import Boltzmann.HardSphere.Section5SelectedPossibleOverlapProduct

/-!
# Selected original conditions are the restricted C event

The exact existing restriction equivalence reindexes both component and
pair conditions. No extra selected component, pair, or multiplicity is
introduced when using the original canonical family.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.HardSphere.Section5ActualAE.Topological
open Classical MeasureTheory Boltzmann.Molecule
open scoped NNReal
noncomputable section

variable {d N ell : ℕ} (base : Definition55FullOneLayerCMolecule N ell)
  (selected : Finset base.1.data.incidence.MoleculeComponent)

/-- Local component names enumerate exactly the selected original names. -/
def restrictedCSelectedLabelEquiv : RestrictedCComponentLabel base selected ≃
    {index : Definition55ComponentLabel (definition55AmbientComponentCount base) //
      definition55AmbientComponentEnumeration base index ∈ selected} where
  toFun index := ⟨(definition55AmbientComponentEnumeration base).symm
    (restrictedCOriginalComponent base selected index), by
      simpa only [Equiv.apply_symm_apply] using (restrictedCComponentLabelEquiv base selected index).2⟩
  invFun index := (restrictedCComponentLabelEquiv base selected).symm
    ⟨definition55AmbientComponentEnumeration base index.1, index.2⟩
  left_inv index := by
    apply (restrictedCComponentLabelEquiv base selected).injective
    apply Subtype.ext
    simp only [Equiv.apply_symm_apply, restrictedCOriginalComponent]
  right_inv index := by
    apply Subtype.ext
    simp only [restrictedCOriginalComponent, Equiv.apply_symm_apply, Equiv.symm_apply_apply]

private theorem component_read (index : RestrictedCComponentLabel base selected) :
    (definition55CanonicalIndexedComponentFamily base).component
        (restrictedCSelectedLabelEquiv base selected index).1 =
      definition55CanonicalComponentMolecule base (restrictedCOriginalComponent base selected index) := by
  change definition55CanonicalComponentMolecule base
    ((definition55AmbientComponentEnumeration base)
      ((definition55AmbientComponentEnumeration base).symm _)) = _
  rw [Equiv.apply_symm_apply]

private theorem pair_ext {first second : Definition53DisjointMoleculePair N ell}
    (firstEq : first.first = second.first) (secondEq : first.second = second.second) : first = second := by
  cases first
  cases second
  cases firstEq
  cases secondEq
  rfl

private theorem pair_read (first second : RestrictedCComponentLabel base selected) (different : first ≠ second) :
    (definition55CanonicalIndexedComponentFamily base).pair
        (restrictedCSelectedLabelEquiv base selected first).1
        (restrictedCSelectedLabelEquiv base selected second).1
        (fun equal => different ((restrictedCSelectedLabelEquiv base selected).injective (Subtype.ext equal))) =
      restrictedCOriginalPair base selected first second different := by
  apply pair_ext
  · exact component_read base selected first
  · exact component_read base selected second

variable (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (Lambda Gamma : ℕ)
  (tau : PositiveLayerWidth)

/-- The selected original-family support is precisely the original support
indexed by the actual restricted C molecule, including empty selections. -/
theorem selectedOriginalConditions_iff_restricted (initial : Definition51FullConfiguration d N) :
    selectedOriginalComponentConditions base hd positive Lambda Gamma
        (fun index => definition55AmbientComponentEnumeration base index ∈ selected) tau initial ↔
      restrictedCOriginalConditions base selected hd positive Lambda Gamma tau.1 initial := by
  let names := restrictedCSelectedLabelEquiv base selected
  constructor
  · rintro ⟨events, pairs⟩
    constructor
    · intro index
      have event := events (names index).1 (names index).2
      rwa [component_read base selected index] at event
    · intro first second different
      have pair := pairs (names first).1 (names second).1 (names first).2 (names second).2
        (fun equal => different (names.injective (Subtype.ext equal)))
      rwa [pair_read base selected first second different] at pair
  · rintro ⟨events, pairs⟩
    constructor
    · intro index member
      let localIndex := names.symm ⟨index, member⟩
      have read : (names localIndex).1 = index := congrArg Subtype.val (names.apply_symm_apply ⟨index, member⟩)
      dsimp only [names] at read
      have event := events localIndex
      rw [← component_read base selected localIndex] at event
      simpa only [read] using event
    · intro first second firstMember secondMember different
      let localFirst := names.symm ⟨first, firstMember⟩
      let localSecond := names.symm ⟨second, secondMember⟩
      have firstRead : (names localFirst).1 = first := congrArg Subtype.val (names.apply_symm_apply ⟨first, firstMember⟩)
      have secondRead : (names localSecond).1 = second := congrArg Subtype.val (names.apply_symm_apply ⟨second, secondMember⟩)
      dsimp only [names] at firstRead secondRead
      have distinct : localFirst ≠ localSecond := by
        intro equal
        exact different (firstRead.symm.trans ((congrArg (fun index => (names index).1) equal).trans secondRead))
      have pair := pairs localFirst localSecond distinct
      rw [← pair_read base selected localFirst localSecond distinct] at pair
      simpa only [firstRead, secondRead] using pair

/-- One local input set identifies the selected original conditions with
the complete restricted C event before every frozen ambient complement. -/
theorem ae_restrictedC_event_iff_selectedOriginalConditions :
    ∀ᵐ localInput : Definition51FullConfiguration d
      (actualSubsetParticleCount (restrictedCBaseMolecule base selected).particleSet) ∂volume,
      ∀ originalInput : Definition51FullConfiguration d N,
      actualSubsetPhysicalChart (restrictedCBaseMolecule base selected).particleSet
        (definition51RestrictConfiguration (restrictedCBaseMolecule base selected).particleSet originalInput) = localInput →
      (actualTopologicalMoleculeEvent hd positive Lambda Gamma tau.1 (restrictedNormalizedCBase base selected).1 localInput ↔
        selectedOriginalComponentConditions base hd positive Lambda Gamma
          (fun index => definition55AmbientComponentEnumeration base index ∈ selected) tau originalInput) := by
  filter_upwards [ae_restrictedC_event_iff_originalConditions base selected hd positive Lambda Gamma tau]
    with localInput events
  intro originalInput inputs
  exact (events originalInput inputs).trans
    (selectedOriginalConditions_iff_restricted base selected hd positive Lambda Gamma tau originalInput).symm

/-- The selected original overlap product is the actual ambient restricted
C-molecule BODY indicator on one original input conull set. -/
theorem ae_selectedPossibleOverlapWeight_eq_restrictedBody :
    ∀ᵐ initial : Definition51FullConfiguration d N ∂volume,
      actualSelectedPossibleOverlapWeight base hd positive Lambda Gamma
          (fun index => definition55AmbientComponentEnumeration base index ∈ selected) tau initial =
        if actualTopologicalMoleculeEvent hd positive Lambda Gamma tau.1
          (restrictedCBaseMolecule base selected) initial then 1 else 0 := by
  filter_upwards [ae_selectedPossibleOverlapWeight_eq_conditionsIndicator base hd positive Lambda Gamma
      (fun index => definition55AmbientComponentEnumeration base index ∈ selected) tau,
    (actualSubsetPhysicalOutput_quasiMeasurePreserving (d := d) (restrictedCBaseMolecule base selected).particleSet).ae
      (ae_restrictedC_event_iff_selectedOriginalConditions base selected hd positive Lambda Gamma tau),
    ae_subsetNormalizedMolecule_event hd positive Lambda Gamma (restrictedCBaseMolecule base selected)]
    with initial weight localEvent normalized
  rw [weight]
  have equivalent := (localEvent initial rfl).symm.trans (normalized tau.1)
  rw [propext equivalent]

end
end Boltzmann.HardSphere.Section5ActualAE.Topological
