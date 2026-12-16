module

public import Boltzmann.Estimates.Prop1217OriginalPairFamilyComponents
public import Boltzmann.Molecule.Cutting.Prop125Choice3

@[expose] public section

set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.HardSphere
open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open MoleculeData.GeneralCutComponents

/-- Lift the exact original component pair fiber to its actual free
carrier, preserving its original cardinal, literal pair image and disjointness. -/
theorem q1217_original_pair_family_actual_free
    (data : MoleculeData) (wf : data.WellFormed) (A : Finset data.incidence.Atom)
    (family : Finset (data.incidence.Atom × data.incidence.Atom))
    (inside : ∀ pr ∈ family, pr.1 ∈ A ∧ pr.2 ∈ A)
    (apart : ∀ pr ∈ family, ∀ pr' ∈ family, pr ≠ pr' → Disjoint (pairAtoms pr) (pairAtoms pr')) :
    let F := generalCutOutputData data wf A true
    let atoms := generalCutOutputAtomEquiv data wf A true
    let decode := fun a : F.incidence.Atom => (atoms a).val
    let decodePair := fun pr : F.incidence.Atom × F.incidence.Atom => (decode pr.1, decode pr.2)
    ∃ nativeFamily : Finset (F.incidence.Atom × F.incidence.Atom),
      nativeFamily.card = family.card ∧ nativeFamily.image decodePair = family ∧
      ∀ pr ∈ nativeFamily, ∀ pr' ∈ nativeFamily, pr ≠ pr' → Disjoint (pairAtoms pr) (pairAtoms pr') := by
  intro F atoms decode decodePair
  let lift : {pr : data.incidence.Atom × data.incidence.Atom // pr ∈ family} →
      F.incidence.Atom × F.incidence.Atom := fun pr =>
    (atoms.symm ⟨pr.val.1, decide_eq_true (inside pr.val pr.property).1⟩,
      atoms.symm ⟨pr.val.2, decide_eq_true (inside pr.val pr.property).2⟩)
  let nativeFamily := family.attach.image lift
  have decodeLift (pr : {pr : data.incidence.Atom × data.incidence.Atom // pr ∈ family}) :
      decodePair (lift pr) = pr.val := by
    dsimp only [decodePair, lift, decode]
    exact Prod.ext (congrArg Subtype.val (atoms.apply_symm_apply _))
      (congrArg Subtype.val (atoms.apply_symm_apply _))
  have liftInjective : Function.Injective lift := by
    intro first second same
    apply Subtype.ext
    exact (decodeLift first).symm.trans ((congrArg decodePair same).trans (decodeLift second))
  have cardinal : nativeFamily.card = family.card := by
    dsimp only [nativeFamily]
    rw [Finset.card_image_of_injective _ liftInjective, Finset.card_attach]
  have decodedMember : ∀ pr ∈ nativeFamily, decodePair pr ∈ family := by
    intro pr member
    obtain ⟨original, _, rfl⟩ := Finset.mem_image.mp member
    rw [decodeLift]
    exact original.property
  have exactImage : nativeFamily.image decodePair = family := by
    ext pr
    constructor
    · intro member
      obtain ⟨native, inNative, same⟩ := Finset.mem_image.mp member
      rw [← same]
      exact decodedMember native inNative
    · intro member
      let original : {pr : data.incidence.Atom × data.incidence.Atom // pr ∈ family} := ⟨pr, member⟩
      exact Finset.mem_image.mpr ⟨lift original,
        Finset.mem_image_of_mem lift (Finset.mem_attach family original), decodeLift original⟩
  refine ⟨nativeFamily, cardinal, exactImage, ?_⟩
  have carrier (pr : F.incidence.Atom × F.incidence.Atom) :
      (pairAtoms pr).image decode = pairAtoms (decodePair pr) := by
    simp only [pairAtoms, Finset.image_insert, Finset.image_singleton, decodePair]
  intro first firstMem second secondMem different
  obtain ⟨originalFirst, _, rfl⟩ := Finset.mem_image.mp firstMem
  obtain ⟨originalSecond, _, rfl⟩ := Finset.mem_image.mp secondMem
  have sourceDifferent : originalFirst.val ≠ originalSecond.val := by
    intro same
    exact different (congrArg lift (Subtype.ext same))
  have sourceApart := apart originalFirst.val originalFirst.property originalSecond.val
    originalSecond.property sourceDifferent
  apply Finset.disjoint_left.mpr
  intro a firstAtom secondAtom
  have firstDecoded := Finset.mem_image_of_mem decode firstAtom
  have secondDecoded := Finset.mem_image_of_mem decode secondAtom
  rw [carrier, decodeLift] at firstDecoded secondDecoded
  exact (Finset.disjoint_left.mp sourceApart firstDecoded) secondDecoded

end Boltzmann.HardSphere
