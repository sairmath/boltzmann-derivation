module

public import Boltzmann.Molecule.Cutting.Prop1218MainudX1Child

/-!
# Original X1 childless atoms inject into original ov-components

The finite directed-path argument is applied to the actual restricted
ov-component relation, with every path vertex in the selected carrier.
Its one-child hypothesis is proved for fixed original X1 by actual port
geometry. Thus the possible X1 charges inject into the original components
appearing in Proposition 13.13, without an assumed counting certificate.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}
attribute [local instance] Classical.propDecidable

/-- In a carrier with at most one actual ov-child per atom, any two
childless atoms in the same restricted actual ov-component coincide. -/
theorem p1218_ov_childless_eq_of_same_component
    {S X : Finset M.Atom}
    (child : ∀ n ∈ X, ∀ a ∈ X, ∀ b ∈ X,
      M.OvParentIn S n a → M.OvParentIn S n b → a = b)
    (a b : M.AtomIn X) (same : M.proposition1218SameOvComponentWithin S X a b)
    (ha : ∀ c ∈ X, ¬ M.OvParentIn S a.val c)
    (hb : ∀ c ∈ X, ¬ M.OvParentIn S b.val c) : a = b := by
  let R : M.AtomIn X → M.AtomIn X → Prop := fun n c => M.OvParentIn S n.val c.val
  have step (n m : M.AtomIn X) (near : M.proposition1218OvAdjacentIn S n.val m.val)
      (reached : Relation.ReflTransGen R n a) : Relation.ReflTransGen R m a := by
    rcases near with down | up
    · rcases reached.cases_head with equal | ⟨c, first, rest⟩
      · subst n
        exact False.elim (ha m.val m.property down)
      · have equal : m = c := Subtype.ext (child n.val n.property m.val m.property c.val c.property down first)
        exact equal ▸ rest
    · exact reached.head up
  have invariant : ∀ n m : M.AtomIn X, M.proposition1218SameOvComponentWithin S X n m →
      (Relation.ReflTransGen R n a ↔ Relation.ReflTransGen R m a) := by
    intro n m same
    induction same with
    | rel n m near => exact ⟨step n m near, step m n near.symm⟩
    | refl => exact Iff.rfl
    | symm n m _ ih => exact ih.symm
    | trans n m q _ _ first second => exact first.trans second
  have reaches := (invariant a b same).mp Relation.ReflTransGen.refl
  exact (Relation.reflTransGen_iff_eq (fun c => hb c.val c.property)).mp reaches

/-- Original childless atoms inject into the actual restricted ov-component
quotient, using the proved component identity rather than cardinality alone. -/
theorem p1218_ov_childless_card_le_components
    (S X : Finset M.Atom)
    (child : ∀ n ∈ X, ∀ a ∈ X, ∀ b ∈ X,
      M.OvParentIn S n a → M.OvParentIn S n b → a = b) :
    (X.filter fun n => ∀ c ∈ X, ¬ M.OvParentIn S n c).card ≤
      M.proposition1218OvComponentNumber S X := by
  classical
  let K := X.filter fun n => ∀ c ∈ X, ¬ M.OvParentIn S n c
  letI := Fintype.ofFinite (M.proposition1218OvComponent S X)
  let f (n : ↥K) : M.proposition1218OvComponent S X :=
    M.proposition1218AtomOvComponent S X ⟨n.val, (Finset.mem_filter.mp n.property).1⟩
  have injective : Function.Injective f := by
    intro a b equal
    have same := (M.proposition1218_atomOvComponent_eq_iff S X _ _).mp equal
    have identity := p1218_ov_childless_eq_of_same_component child _ _ same
      (Finset.mem_filter.mp a.property).2 (Finset.mem_filter.mp b.property).2
    exact Subtype.ext (congrArg (fun n : M.AtomIn X => n.val) identity)
  simpa only [K, Fintype.card_coe, proposition1218OvComponentNumber, Nat.card_eq_fintype_card]
    using Fintype.card_le_of_injective f injective

/-- The original fixed X1 source geometry bounds its possible childless
anchor charges by exactly the original ov-component count in (13.13). -/
theorem p1218_mainud_x1_childless_card_le_components
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic) (regular : M.IsRegular)
    (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    {U : M.proposition1217UD}
    (noReverse : ∀ a ∈ U.lower, ∀ b ∈ U.upper, ¬ M.Parent a b)
    (noTop : M.NoCTopFixedEndIn U.state U.upper) :
    ((M.proposition1218MainudX1 U).filter fun n =>
      ∀ c ∈ M.proposition1218MainudX1 U, ¬ M.OvParentIn U.state n c).card ≤
        M.proposition1218OvComponentNumber U.state (M.proposition1218MainudX1 U) := by
  apply p1218_ov_childless_card_le_components
  intro n hn a ha b hb first second
  exact p1218_mainud_x1_ovChild_unique path acyclic regular top bottom noReverse noTop hn ha hb first second

end Boltzmann.Molecule.RawIncidence
