module

public import Boltzmann.HardSphere.Section5OriginalCreatedClassPartition
public import Boltzmann.HardSphere.Section5PhysicalCreatedRerooting

/-!
# Fixed paper roots on the exact original normalized trace image

The original normalized sources mark every line as a root. Rerooting their
targets by [N] therefore recovers the original class. This is a proved inverse
for rerooting by [s], so the latter preserves coefficient one. Both carriers
below are subtypes of the existing quotient, with no additional equivalence.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.HardSphere.Section5ActualAE.Topological
open Classical Boltzmann.Molecule
noncomputable section

variable {N ell s : ℕ} {parameters : Definition57Parameters} {s_le_N : s ≤ N}

/-- Every class in the original normalized trace image already has exactly
the complete root set [N], hence is recovered by the existing reroot map. -/
theorem originalCreatedClass_reroot_full_fixed
    (cls : Definition510Equation525PhysicalCreatedClass N ell s parameters s_le_N)
    (member : ∃ baseClass, originalBaseCreatedClassHasTrace baseClass cls) :
    physicalCreatedClassReroot cls (Finset.Icc 1 N) = cls := by
  obtain ⟨baseClass, forest, target, targetClass⟩ := member
  obtain ⟨schedule, ⟨trace⟩⟩ := target.2
  rw [← targetClass]
  apply physicalCreatedClassReroot_fixed
  have baseRoots := (definition57AllLinesRoot_iff
    (definition510BaseLabeledMolecule (definition510Equation525PhysicalUnderlyingBase baseClass.out.1))).mpr baseClass.out.2.2
  exact (trace.target_rootLabelSet_eq_base.trans (baseRoots.trans
    (definition510BaseLineLabeling_labelSet _))).symm

/-- Fixed rerooting is injective on the exact original normalized trace
image: rerooting back to [N] is a left inverse on that entire image. -/
theorem originalCreatedClass_reroot_injOn (roots : Finset ℕ) :
    Set.InjOn (fun cls : Definition510Equation525PhysicalCreatedClass N ell s parameters s_le_N =>
      physicalCreatedClassReroot cls roots)
      {cls | ∃ baseClass, originalBaseCreatedClassHasTrace baseClass cls} := by
  intro first firstMember second secondMember same
  have recovered := congrArg (fun cls => physicalCreatedClassReroot cls (Finset.Icc 1 N)) same
  rwa [physicalCreatedClassReroot_twice, physicalCreatedClassReroot_twice,
    originalCreatedClass_reroot_full_fixed first firstMember,
    originalCreatedClass_reroot_full_fixed second secondMember] at recovered

/-- The exact image of the original normalized trace carrier at the one
fixed paper root set [s]. Other root markings or end decorations are not added. -/
def paperRootCreatedClassHasOriginalTrace
    (cls : Definition510Equation525PhysicalCreatedClass N ell s parameters s_le_N) : Prop :=
  ∃ original : Definition510Equation525PhysicalCreatedClass N ell s parameters s_le_N,
    (∃ baseClass, originalBaseCreatedClassHasTrace baseClass original) ∧
      physicalCreatedClassReroot original (Finset.Icc 1 s) = cls

/-- Every class in this exact source image belongs to the EXISTING paper-root carrier. -/
theorem paperRootCreatedClassHasOriginalTrace_hasPaperRoots
    {cls : Definition510Equation525PhysicalCreatedClass N ell s parameters s_le_N}
    (member : paperRootCreatedClassHasOriginalTrace cls) :
    Definition510Equation525PhysicalCreatedClassHasPaperRoots cls := by
  obtain ⟨original, _, rfl⟩ := member
  exact physicalCreatedClassReroot_hasPaperRoots original

/-- The original normalized trace image and its fixed-[s] image are in
actual bijection by the existing reroot operation; no multiplicity is assumed. -/
def originalCreatedPaperRootEquiv :
    {cls : Definition510Equation525PhysicalCreatedClass N ell s parameters s_le_N //
      ∃ baseClass, originalBaseCreatedClassHasTrace baseClass cls} ≃
    {cls : Definition510Equation525PhysicalCreatedClass N ell s parameters s_le_N //
      paperRootCreatedClassHasOriginalTrace cls} :=
  Equiv.ofBijective
    (fun cls => ⟨physicalCreatedClassReroot cls.1 (Finset.Icc 1 s), cls.1, cls.2, rfl⟩)
    ⟨fun first second same => Subtype.ext
      (originalCreatedClass_reroot_injOn (Finset.Icc 1 s) first.2 second.2 (congrArg Subtype.val same)),
      fun cls => by
        obtain ⟨original, member, same⟩ := cls.2
        exact ⟨⟨original, member⟩, Subtype.ext same⟩⟩

end
end Boltzmann.HardSphere.Section5ActualAE.Topological
