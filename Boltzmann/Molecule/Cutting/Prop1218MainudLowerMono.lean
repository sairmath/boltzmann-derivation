module

public import Boltzmann.Molecule.Cutting.Prop1218UpperLowerCycle
public import Boltzmann.Molecule.Cutting.Prop1218MainudSets

/-!
# Why interleaved lower cuts preserve MAINUD's upper MONO regions

The original fixed X0/X1 sets contain every upper C-atom with an original
intact lower ov-child. Any new bottom fixed end created by a lower cut
must therefore occur at one of those fixed labels. An upper region avoiding
these labels keeps its no-bottom condition. The original no-reverse UD
condition likewise protects the no-top condition on any upper region.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}
attribute [local instance] Classical.propDecidable

/-- An upper C-atom with an intact lower ov-child belongs to the original
fixed X0 union X1. This follows from their literal generation rules. -/
theorem p1218_mainud_lower_child_mem_fixed_sets
    {U : M.proposition1217UD} {a b : M.Atom}
    (ha : a ∈ U.upper) (kind : M.atomKind a = .C) (hb : b ∈ U.lower)
    (child : M.OvParentIn U.state a b) :
    a ∈ M.proposition1218MainudX0 U ∪ M.proposition1218MainudX1 U := by
  classical
  by_cases first : a ∈ M.proposition1218MainudX0 U
  · exact Finset.mem_union_left _ first
  · apply Finset.mem_union_right
    exact Finset.mem_filter.mpr ⟨ha, kind, first, Or.inr
      ⟨b, Finset.mem_union_right _ hb, child⟩⟩

/-- Any actual lower deletion preserves the two upper MONO regions, if
the no-bottom region avoids the fixed original X0/X1 labels. New fixed
ends and their original ov-parent/child witnesses are derived internally. -/
theorem p1218_mainud_lower_cut_mono
    (path : M.LinePathWellFormed) {U : M.proposition1217UD}
    (noReverse : ∀ a ∈ U.lower, ∀ b ∈ U.upper, ¬ M.Parent a b)
    {S T A B : Finset M.Atom} (source : S ⊆ U.state) (subset : T ⊆ S)
    (removed : S \ T ⊆ U.lower) (aUpper : A ⊆ U.upper) (bUpper : B ⊆ U.upper)
    (avoid : ∀ a ∈ A, a ∉ M.proposition1218MainudX0 U ∪ M.proposition1218MainudX1 U)
    (noBottom : M.NoCBottomFixedEndIn S A) (noTop : M.NoCTopFixedEndIn S B) :
    M.NoCBottomFixedEndIn T (A ∩ T) ∧ M.NoCTopFixedEndIn T (B ∩ T) := by
  constructor
  · intro p member kind side fixed
    obtain ⟨inA, alive⟩ := Finset.mem_inter.mp member
    obtain ⟨b, original, gone, child, _, _, _⟩ :=
      M.exists_cut_ovChild_of_newlyFixed_bottom path subset kind side alive
        (noBottom p inA kind side) fixed
    exact avoid _ inA (p1218_mainud_lower_child_mem_fixed_sets (aUpper inA) kind
      (removed (Finset.mem_sdiff.mpr ⟨original, gone⟩)) (p1218_ovParentIn_mono source child))
  · intro p member kind side fixed
    obtain ⟨inB, alive⟩ := Finset.mem_inter.mp member
    obtain ⟨b, original, gone, parent, _, _, _⟩ :=
      M.exists_cut_ovParent_of_newlyFixed_top path subset kind side alive
        (noTop p inB kind side) fixed
    exact p1218_not_ovParentIn_lower_upper path noReverse
      (removed (Finset.mem_sdiff.mpr ⟨original, gone⟩)) (bUpper inB)
        (p1218_ovParentIn_mono source parent)

end Boltzmann.Molecule.RawIncidence
