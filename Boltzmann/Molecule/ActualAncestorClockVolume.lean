module

public import Boltzmann.Molecule.ActualRootClockVolume
public import Boltzmann.Molecule.ActualClockOrientationReversal

/-!
# Exact clock volume for original ancestor domains

Locked arXiv:2408.07818v3, printed92, the time-reversal statement for
upside-down trees following(9.95). The domain uses the ORIGINAL ancestor
atom subtype and the ORIGINAL inequalities t_child < t_parent, on the
unchanged real interval(a,b). No inequality is reversed in its definition.

The existing literal incidence reversal keeps every identity, atom kind,
edge form, fixed/free status and ownership map. Its descendant carrier is
the original ancestor carrier. A membership-proof-only reindexing followed
by the actual clock reflection t ↦ a+b-t transports the two domains.
Coordinatewise Lebesgue reflection and finite Pi reindexing prove scalar-one
volume preservation; no measure transport law is assumed.

The exact descendant quotient is then applied to the reversed incidence.
The original at-most-one-child condition becomes at-most-one-parent, and
every denominator factor is the original reflexive ancestor count. This
does not assert a forest decomposition, projected-volume estimate, source
identity, physical Delta limit or complete Proposition9.8.

-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualAncestorClockVolume

open Classical MeasureTheory Set
open ActualClockOrientationReversal
open scoped BigOperators ENNReal

noncomputable section

/-- Literal clocks on the original ancestors, with the original parent
inequalities and endpoints, not a reversed-order domain. -/
def ancestorClockDomain (M : RawIncidence) (root : M.Atom) (a b : ℝ) :
    Set ((atom : M.ancestorsOf root) → ℝ) :=
  {times |
    (∀ atom, a < times atom ∧ times atom < b) ∧
      ∀ parent child, M.Parent parent.1 child.1 → times child < times parent}

/-- The upside-down-tree version of(9.86), with native original ancestor
coordinates and original ancestor counts. Equal endpoints are included. -/
theorem volume_ancestorClockDomain_eq_ancestor_count_quotient
    (M : RawIncidence) (acyclic : M.ParentAcyclic)
    (oneChild : ∀ {parent first second : M.Atom},
      M.Parent parent first → M.Parent parent second → first = second)
    (root : M.Atom) (a b : ℝ) (hab : a ≤ b) :
    volume (ancestorClockDomain M root a b) =
      ENNReal.ofReal
        ((b - a) ^ (M.ancestorsOf root).card /
          ∏ atom ∈ M.ancestorsOf root, ((M.ancestorsOf atom).card : ℝ)) := by
  have sameMembership (atom : M.Atom) :
      atom ∈ M.toyReverse.descendantsOf root ↔ atom ∈ M.ancestorsOf root := by
    rw [descendantsOf_toyReverse_eq_ancestorsOf]
  let atomEquiv : ↥(M.toyReverse.descendantsOf root) ≃ ↥(M.ancestorsOf root) :=
    Equiv.subtypeEquivRight sameMembership
  let reindex : (↥(M.ancestorsOf root) → ℝ) ≃ᵐ
      (↥(M.toyReverse.descendantsOf root) → ℝ) :=
    (MeasurableEquiv.piCongrLeft
      (fun _ : ↥(M.ancestorsOf root) => ℝ) atomEquiv).symm
  let reflection : (↥(M.ancestorsOf root) → ℝ) → (↥(M.ancestorsOf root) → ℝ) :=
    fun times atom => a + b - times atom
  let chart : (↥(M.ancestorsOf root) → ℝ) →
      (↥(M.toyReverse.descendantsOf root) → ℝ) :=
    fun times => reindex (reflection times)
  have chartApply (times : ↥(M.ancestorsOf root) → ℝ)
      (atom : ↥(M.toyReverse.descendantsOf root)) :
      chart times atom = a + b - times (atomEquiv atom) := rfl
  have reindexPreserving : MeasurePreserving reindex volume volume :=
    (volume_measurePreserving_piCongrLeft
      (fun _ : ↥(M.ancestorsOf root) => ℝ) atomEquiv).symm
  have reflectionPreserving : MeasurePreserving reflection volume volume := by
    exact volume_preserving_pi fun _ : ↥(M.ancestorsOf root) =>
      Measure.measurePreserving_sub_left (volume : Measure ℝ) (a + b)
  have chartPreserving : MeasurePreserving chart volume volume :=
    reindexPreserving.comp reflectionPreserving
  have preimage :
      chart ⁻¹' ActualRootClockFubini.descendantClockDomain M.toyReverse root a b =
        ancestorClockDomain M root a b := by
    ext times
    constructor
    · rintro ⟨bounds, ordered⟩
      refine ⟨?_, ?_⟩
      · intro atom
        have bound := bounds (atomEquiv.symm atom)
        simp only [chartApply, Equiv.apply_symm_apply] at bound
        constructor <;> linarith [bound.1, bound.2]
      · intro parent child related
        have reversed :
            M.toyReverse.Parent (atomEquiv.symm child).1 (atomEquiv.symm parent).1 :=
          (M.toyReverse_parent _ _).mpr related
        have order := ordered (atomEquiv.symm child) (atomEquiv.symm parent) reversed
        simp only [chartApply, Equiv.apply_symm_apply] at order
        linarith
    · rintro ⟨bounds, ordered⟩
      refine ⟨?_, ?_⟩
      · intro atom
        have bound := bounds (atomEquiv atom)
        change a < chart times atom ∧ chart times atom < b
        simp only [chartApply]
        constructor <;> linarith [bound.1, bound.2]
      · intro parent child related
        have original : M.Parent (atomEquiv child).1 (atomEquiv parent).1 :=
          (M.toyReverse_parent parent.1 child.1).mp related
        have order := ordered (atomEquiv child) (atomEquiv parent) original
        change chart times child < chart times parent
        simp only [chartApply]
        linarith
  calc
    volume (ancestorClockDomain M root a b) =
        volume (ActualRootClockFubini.descendantClockDomain M.toyReverse root a b) := by
      rw [← preimage]
      exact chartPreserving.measure_preimage
        (ActualRootClockFubini.measurableSet_descendantClockDomain
          M.toyReverse root a b).nullMeasurableSet
    _ = ENNReal.ofReal
        ((b - a) ^ (M.toyReverse.descendantsOf root).card /
          ∏ atom ∈ M.toyReverse.descendantsOf root,
            ((M.toyReverse.descendantsOf atom).card : ℝ)) :=
      ActualRootClockVolume.volume_descendantClockDomain_eq_descendant_count_quotient
        M.toyReverse (M.toyReverse_parentAcyclic acyclic)
        (oneParent_toyReverse_of_oneChild M oneChild) root a b hab
    _ = _ := by simp only [descendantsOf_toyReverse_eq_ancestorsOf]

end

end Boltzmann.Molecule.ActualAncestorClockVolume
