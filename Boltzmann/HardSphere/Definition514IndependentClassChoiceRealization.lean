module

public import Boltzmann.HardSphere.Definition514MarkedComponentInverseAssembly
public import Boltzmann.HardSphere.Proposition516Equation567LabelAllocationCount

/-!
# Actual label allocation for every independent component-class choice

Proposition 5.16, printed pp. 52--54, (5.61)--(5.67), permits independent
choices of the retained marked class and the single-root classes. Here any
such existing choice is extended to an actual independent RHS: every
component is listed once, the nonroot labels form the canonical interval
above the literal root set, and a genuine recursive ordered allocation is
chosen from its proved positive multinomial cardinality.

The retained `none` slot is present even when its molecule or label block
is empty. No ambient coherence, allocation, reconstruction, or carrier
isomorphism is assumed. Cardinality positivity is used only to obtain an
inhabitant of the actual allocation type, not to replace that allocation
or to construct a molecule isomorphism. The existing
`definition514Equation561IndependentRHSRealizationOf` then applies directly
to this RHS. No outer quotient inverse or Penrose factorization is claimed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical
open scoped BigOperators

noncomputable section

variable {parameters : Definition57Parameters} {ell : ℕ} {Q : Finset ℕ}

private theorem independentClassChoice_allocation_nonempty
    (choice : Definition514Equation561IndependentClassChoice parameters ell Q) :
    Nonempty (Proposition516OrderedLabelAllocation
      (definition514CanonicalNonrootLabelSet Q
        (((Finset.univ : Finset (Definition514Equation561Component choice)).toList.map
          (definition514Equation561ComponentNonrootCount choice)).sum))
      ((Finset.univ : Finset (Definition514Equation561Component choice)).toList.map
        (definition514Equation561ComponentNonrootCount choice))) := by
  apply Fintype.card_pos_iff.mp
  rw [proposition516Equation567_labelAllocation_card_eq_multinomial
    (definition514CanonicalNonrootLabelSet Q
      (((Finset.univ : Finset (Definition514Equation561Component choice)).toList.map
        (definition514Equation561ComponentNonrootCount choice)).sum))
    (definition514Equation561ComponentNonrootCount choice) (by
      rw [definition514CanonicalNonrootLabelSet_card]
      exact Finset.sum_map_toList _ _)]
  exact Nat.multinomial_pos _ _

/-- Extend an arbitrary independent class choice to a genuine RHS with
canonical nonroot labels and an actual disjoint, exhaustive ordered
allocation. The original class choice is retained literally. -/
def definition514Equation561IndependentRHSOfClassChoice
    (choice : Definition514Equation561IndependentClassChoice parameters ell Q) :
    Definition514Equation561IndependentRHS parameters ell Q where
  classChoice := choice
  ambientNonrootLabels := definition514CanonicalNonrootLabelSet Q
    (((Finset.univ : Finset (Definition514Equation561Component choice)).toList.map
      (definition514Equation561ComponentNonrootCount choice)).sum)
  ambientRootLabels_disjoint := by
    apply Finset.disjoint_left.mpr
    intro label hroot hnonroot
    have upper : label ≤ Q.sup id := Finset.le_sup (f := id) hroot
    have lower : Q.sup id + 1 ≤ label :=
      (Finset.mem_Icc.mp hnonroot).1
    omega
  componentOrder :=
    (Finset.univ : Finset (Definition514Equation561Component choice)).toList
  componentOrder_nodup := Finset.nodup_toList _
  componentOrder_toFinset := Finset.toList_toFinset _
  allocationSizes :=
    (Finset.univ : Finset (Definition514Equation561Component choice)).toList.map
      (definition514Equation561ComponentNonrootCount choice)
  allocationSizes_eq := rfl
  allocation := Classical.choice (independentClassChoice_allocation_nonempty choice)

/-- The RHS construction does not replace or relabel any of its independently
specified quotient classes or its literal retained root set. -/
@[simp]
theorem definition514Equation561IndependentRHSOfClassChoice_classChoice
    (choice : Definition514Equation561IndependentClassChoice parameters ell Q) :
    (definition514Equation561IndependentRHSOfClassChoice choice).classChoice =
      choice :=
  rfl

/-- The constructed RHS lies in the existing normalized independent
carrier: its literal interval uses exactly its own displayed total size. -/
theorem definition514Equation561IndependentRHSOfClassChoice_canonicalNonrootCarrier
    (choice : Definition514Equation561IndependentClassChoice parameters ell Q) :
    Definition514Equation561CanonicalNonrootCarrier
      (definition514Equation561IndependentRHSOfClassChoice choice) :=
  rfl

end

end Boltzmann.HardSphere
