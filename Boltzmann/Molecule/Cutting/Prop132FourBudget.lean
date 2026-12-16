module

public import Boltzmann.Molecule.Cutting.Prop132UpperAnchor

/-!
# The exact full-component charge of a 2CONNUP Four anchor

Full surviving layer components are unchanged original components. When
an atom of an original full component is removed, that component is not
in this injection's image. The original 2CONNUP preferred-lowest rule
implies that a degree-four anchor lies in such a full component.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}
attribute [local instance] Classical.propDecidable

/-- Removing an atom of a full layer component spends at least one of the
original full-component credits. All component identities are derived
from actual carrier restriction and fullness in the whole states. -/
theorem p132_full_layer_component_count_drop
    (path : M.LinePathWellFormed) (regular : M.IsRegular)
    (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    {S T U V : Finset M.Atom} (subset : T ⊆ S) (keep : V = U ∩ T)
    {n : M.Atom} (member : n ∈ U) (removed : n ∉ T)
    (fullComponent : M.r106IsFullIn S (M.componentOfAtomIn U ⟨n, member⟩)) :
    Nat.card {c : M.BondComponent V // M.r106IsFullIn T (M.componentOfClass V c)} + 1 ≤
      Nat.card {c : M.BondComponent U // M.r106IsFullIn S (M.componentOfClass U c)} := by
  classical
  have vU : V ⊆ U := by rw [keep]; exact Finset.inter_subset_left
  have vT : V ⊆ T := by rw [keep]; exact Finset.inter_subset_right
  let source := {c : M.BondComponent V // M.r106IsFullIn T (M.componentOfClass V c)}
  let target := {c : M.BondComponent U // M.r106IsFullIn S (M.componentOfClass U c)}
  let representative (c : source) : M.AtomIn V := Quotient.out c.1
  let original (c : source) : M.BondComponent U :=
    M.atomBondComponent U ⟨(representative c).1, vU (representative c).2⟩
  have repEq (c : source) : M.atomBondComponent V (representative c) = c.1 := Quotient.out_eq c.1
  have atomsEq (c : source) : M.componentOfClass U (original c) = M.componentOfClass V c.1 := by
    have full : M.r106IsFullIn T (M.componentOfAtomIn V (representative c)) := by
      simpa only [componentOfAtomIn, repEq] using c.2
    have same := p1218_full_layer_component_eq path top bottom keep full
    simpa only [componentOfAtomIn, repEq] using same
  have originalFull (c : source) : M.r106IsFullIn S (M.componentOfClass U (original c)) := by
    rw [atomsEq c]
    exact M.r106_isFullIn_of_isFullIn_of_subset path regular top bottom subset
      (fun _ h => vT (M.componentOfClass_subset V c.1 h)) c.2
  let f : source → target := fun c => ⟨original c, originalFull c⟩
  have injective : Function.Injective f := by
    intro c d equal
    have originals : original c = original d := congrArg Subtype.val equal
    have atoms : M.componentOfClass V c.1 = M.componentOfClass V d.1 := by
      rw [← atomsEq c, ← atomsEq d, originals]
    have repMember : (representative c).1 ∈ M.componentOfClass V c.1 :=
      (M.mem_componentOfClass V c.1 _).mpr ⟨(representative c).2, repEq c⟩
    rw [atoms] at repMember
    obtain ⟨_, same⟩ := (M.mem_componentOfClass V d.1 _).mp repMember
    exact Subtype.ext ((repEq c).symm.trans same)
  let lost : target := ⟨M.atomBondComponent U ⟨n, member⟩, fullComponent⟩
  have missing (c : source) : f c ≠ lost := by
    intro equal
    have same : original c = M.atomBondComponent U ⟨n, member⟩ := congrArg Subtype.val equal
    have alive : n ∈ M.componentOfClass U (original c) := by
      rw [same]
      exact M.mem_componentOfAtomIn_self U ⟨n, member⟩
    rw [atomsEq c] at alive
    exact removed (vT (M.componentOfClass_subset V c.1 alive))
  let g : Option source → target := fun c => c.elim lost f
  have injectiveG : Function.Injective g := by
    intro c d equal
    cases c with
    | none =>
        cases d with
        | none => rfl
        | some d => exact False.elim (missing d equal.symm)
    | some c =>
        cases d with
        | none => exact False.elim (missing c equal)
        | some d => exact congrArg some (injective equal)
  have bound := Nat.card_le_card_of_injective g injectiveG
  simpa only [Nat.card_eq_fintype_card, Fintype.card_option] using bound

/-- A Four anchor can be selected only when no upper degree-three atom
remains. Its removed full component therefore pays exactly one credit
in the same current-to-final literal upper restriction. -/
theorem p132_four_anchor_full_component_drop
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (regular : M.IsRegular) (top : M.AtomsHaveTwoTopPorts)
    (bottom : M.AtomsHaveTwoBottomPorts)
    {hbond : M.BondOrientationWellFormed} {current after : M.proposition1217UD}
    (canonical : M.proposition1217IsCanonicalUD hbond current)
    {n : M.Atom} (upper : n ∈ current.upper)
    (choice : if (M.proposition132UpperCandidates current).Nonempty
      then M.IsLowestIn (M.proposition132UpperCandidates current) n else M.IsLowestIn current.upper n)
    (degree : M.degreeIn current.state n = 4)
    (subset : after.state ⊆ current.state) (keep : after.upper = current.upper ∩ after.state)
    (removed : n ∉ after.state) :
    M.proposition1217FullComponentNumber after + 1 ≤ M.proposition1217FullComponentNumber current := by
  have empty : ¬ (M.proposition132UpperCandidates current).Nonempty := by
    intro nonempty
    rw [ite_eq_left nonempty] at choice
    have three := (Finset.mem_filter.mp choice.1).2
    omega
  have full : M.r106IsFullIn current.state (M.componentOfAtomIn current.upper ⟨n, upper⟩) := by
    intro a member
    have inUpper := M.componentOfAtomIn_subset current.upper ⟨n, upper⟩ member
    apply (p132_canonical_upper_degrees path acyclic regular top bottom canonical a inUpper).resolve_left
    intro three
    exact empty ⟨a, Finset.mem_filter.mpr ⟨inUpper, three⟩⟩
  exact p132_full_layer_component_count_drop path regular top bottom subset keep upper removed full

end Boltzmann.Molecule.RawIncidence
