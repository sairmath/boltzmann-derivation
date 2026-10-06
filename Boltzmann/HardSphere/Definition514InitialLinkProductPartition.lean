module

public import Boltzmann.HardSphere.Definition514ComponentInternalLinkFamily

/-!
# Exact internal and cross-part initial-link products

Locked source: arXiv:2408.07818v3, Definition 3.22(2), equation (3.9),
printed p. 33, and the complete-component decomposition of Definition 5.14
and Proposition 5.16, printed pp. 49--53.

The actual local link family covers precisely those original initial
links whose two endpoints belong to a common canonical part. Every other
original link remains in an explicit complementary subtype. The exact
finite product therefore splits into local INTERNAL contributions and a
CROSS-PART remainder. No coverage hypothesis, link deletion or endpoint
assignment is inserted. Diagonal links, empty ends and empty parts remain.

The weights are arbitrary in a commutative monoid. In particular this
reindexing does not assume independently supplied local boundary conventions
agree, does not turn the far value epsilon^upsilon into a Boolean, and does
not assert that the cross-part factor is one or that a physical observable
has already been factored.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule Classical
open scoped BigOperators

noncomputable section

variable {parameters : Definition57Parameters} {ell : ℕ} {Q : Finset ℕ}
    (M : Definition57ExactFAtRoot parameters ell Q) (Hprev : Finset ℕ)

attribute [local instance 100] Fintype.ofFinite

/-- Every original link weight occurs once: either in its actual local
internal-link carrier, or in the explicit cross-part complement. -/
theorem definition514InitialLink_prod_eq_internal_mul_cross
    {R : Type*} [CommMonoid R] (weight : M.1.data.incidence.Link → R) :
    (∏ link : M.1.data.incidence.Link, weight link) =
      (∏ part : Option (Definition514SingleRoot M Hprev),
        ∏ link : (definition514ComponentPart M Hprev part).data.incidence.Link,
          weight (((definition514ActualComponentRestriction M Hprev part
            ).linkEquiv.symm link).1)) *
      ∏ link : {link : M.1.data.incidence.Link //
        ¬ ∃ part : Option (Definition514SingleRoot M Hprev),
          M.1.data.InitialLinkInternalToMoleculeComponents
            (definition514ActualComponentSet M Hprev part) link},
        weight link.1 := by
  let internal := fun link : M.1.data.incidence.Link =>
    ∃ part : Option (Definition514SingleRoot M Hprev),
      M.1.data.InitialLinkInternalToMoleculeComponents
        (definition514ActualComponentSet M Hprev part) link
  have partition := Fintype.prod_subtype_mul_prod_subtype internal weight
  have family := (definition514ComponentInternalLinkFamilyEquiv M Hprev).prod_comp
    (fun link => weight link.1)
  rw [Fintype.prod_sigma] at family
  calc
    _ = (∏ link : {link // internal link}, weight link.1) *
        ∏ link : {link // ¬ internal link}, weight link.1 := partition.symm
    _ = _ := by
      rw [← family]
      rfl

end

end Boltzmann.HardSphere
