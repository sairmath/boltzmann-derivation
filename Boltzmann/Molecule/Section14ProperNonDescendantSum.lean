module

public import Boltzmann.Molecule.Section14RegularNonDescendantSum

/-!
# The actual fixed-root non-descendant family in (14.4)

Restrict the original Definition 3.3 quotient to the paper's boundary
convention: only the root top end is fixed. The actual C/O involution
preserves this condition. Thus the actual regular integral sum cancels
over this precise family, with one summand per original class. This is
the non-descendant part needed when reindexing the leading T sum in (14.6).
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule
open Classical MeasureTheory
noncomputable section

/-- The printed non-descendant family with its original fixed-root end
condition. No end decorations are removed from the equivalence relation. -/
structure Section14ProperNonDescendantTree (ell cap n : ℕ) (M : LabeledMolecule) : Prop
    extends Section14NonDescendantTree ell cap n M where
  fixedRootEnd : ∀ edge : M.data.incidence.Edge,
    M.data.incidence.edgeForm edge = .nonemptyEnd .fixed ↔
      edge = (M.wellFormed.lineEndWellFormed.topEndOf (M.section14RootLine uniqueRoot)).val

/-- The same original representative relation restricted to the actual
fixed-root family used in the leading sum. -/
abbrev Section14ProperNonDescendantTreeClass (ell cap n : ℕ) :=
  Quotient (representativeSetoid (Section14ProperNonDescendantTree ell cap n))

/-- Retain the original class when forgetting only the fixed-root proof. -/
def section14ProperNonDescendantClassForget {ell cap n : ℕ} :
    Section14ProperNonDescendantTreeClass ell cap n → Section14NonDescendantTreeClass ell cap n :=
  Quotient.map (fun M => ⟨M.1, M.2.toSection14NonDescendantTree⟩)
    (fun _ _ equivalent => equivalent)

/-- Forgetting the boundary proof cannot identify distinct original classes. -/
theorem section14ProperNonDescendantClassForget_injective {ell cap n : ℕ} :
    Function.Injective (section14ProperNonDescendantClassForget (ell := ell) (cap := cap) (n := n)) := by
  intro first second
  refine Quotient.inductionOn₂ first second ?_
  intro source target equal
  have related : LabeledMoleculeEquivalent source.1 target.1 :=
    @Quotient.exact {M : LabeledMolecule // Section14NonDescendantTree ell cap n M}
      (representativeSetoid (Section14NonDescendantTree ell cap n)) _ _ equal
  exact Quotient.sound related

private theorem twistTree {ell cap n : ℕ} {M : LabeledMolecule}
    (tree : Section14ProperNonDescendantTree ell cap n M) (current : M.data.incidence.Atom) :
    Section14ProperNonDescendantTree ell cap n (M.section14TwistAt current) where
  toSection14NonDescendantTree := tree.toSection14NonDescendantTree.twistAt current
  fixedRootEnd := tree.fixedRootEnd

private def twist {ell cap n : ℕ} :
    Section14ProperNonDescendantTreeClass ell cap n → Section14ProperNonDescendantTreeClass ell cap n :=
  Quotient.map
    (fun M => ⟨M.1.section14IntrinsicTwist M.2.uniqueRoot M.2.connected M.2.hasAtom M.2.outside,
      twistTree M.2 _⟩)
    (by
      intro source target equivalent
      obtain ⟨iso⟩ := equivalent
      exact ⟨iso.section14IntrinsicTwist source.2.uniqueRoot target.2.uniqueRoot
        source.2.connected target.2.connected source.2.hasAtom target.2.hasAtom
        source.2.outside target.2.outside⟩)

private theorem forget_twist {ell cap n : ℕ} (C : Section14ProperNonDescendantTreeClass ell cap n) :
    section14ProperNonDescendantClassForget (twist C) =
      section14TreeClassTwist (section14ProperNonDescendantClassForget C) := by
  refine Quotient.inductionOn C ?_
  intro representative
  rfl

/-- The precise boundary-restricted family is finite inside the original T quotient. -/
theorem section14ProperNonDescendantTreeClass_finite
    (parameters : MoleculeData.Definition320TParameters) (n : ℕ) :
    Finite (Section14ProperNonDescendantTreeClass parameters.ell parameters.clusterCap n) := by
  letI := section14NonDescendantTreeClass_finite parameters n
  exact Finite.of_injective _ section14ProperNonDescendantClassForget_injective

/-- The actual retained integral sum over precisely the original fixed-root
non-descendant classes, with literal multiplicity one. -/
def section14ProperNonDescendantSum (parameters : MoleculeData.Definition320TParameters)
    (n : ℕ) {d : ℕ} (epsilon : ℝ) (tau : PositiveLayerWidth)
    (g : PhasePoint d → ℝ) (z : PhasePoint d) : ℝ :=
  letI := section14ProperNonDescendantTreeClass_finite parameters n
  letI := Fintype.ofFinite (Section14ProperNonDescendantTreeClass parameters.ell parameters.clusterCap n)
  ∑ C : Section14ProperNonDescendantTreeClass parameters.ell parameters.clusterCap n,
    section14RegularTreeClassIntegral (section14ProperNonDescendantClassForget C) epsilon tau g z

/-- The non-descendant contribution vanishes on the paper's actual boundary
family. Preservation of that family and the actual pair identity are proved,
with no chosen finite-subset closure premise. -/
theorem section14ProperNonDescendantSum_eq_zero
    (parameters : MoleculeData.Definition320TParameters) (n : ℕ) {d : ℕ}
    (hd : 0 < d) {epsilon : ℝ} (positiveEpsilon : 0 < epsilon)
    (tau : PositiveLayerWidth) (g : PhasePoint d → ℝ) (hg : Measurable g) (z : PhasePoint d) :
    section14ProperNonDescendantSum parameters n epsilon tau g z = 0 := by
  letI := section14ProperNonDescendantTreeClass_finite parameters n
  letI := Fintype.ofFinite (Section14ProperNonDescendantTreeClass parameters.ell parameters.clusterCap n)
  apply Finset.sum_involution (fun C _ => twist C)
  · intro C _
    rw [forget_twist]
    exact section14RegularTreeClassIntegral_pair _ hd positiveEpsilon tau g hg z
  · intro C _ _ same
    have equal := congrArg section14ProperNonDescendantClassForget same
    rw [forget_twist] at equal
    exact section14TreeClassTwist_ne _ equal
  · intro _ _
    exact Finset.mem_univ _
  · intro C _
    apply section14ProperNonDescendantClassForget_injective
    rw [forget_twist, forget_twist, section14TreeClassTwist_involution]

end
end Boltzmann.Molecule
