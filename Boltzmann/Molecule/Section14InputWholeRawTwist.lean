module

public import Boltzmann.Molecule.Section14TwistWholeRawComposition
public import Boltzmann.Molecule.Section14InputTwist

/-!
# The actual (14.1) input cancels on the whole finite raw composition

Use the retained-measure identity for a parentless atom with the literal
signed input from (14.1). Every bottom end lies outside that atom's output
support; hence this input factors through the retained edges and all times.
The signed integrals, with the complete strict time domain, are equal for
the two actual compositions. Their original overlap signs then cancel.

This theorem is about the existing regular raw construction. It does not
supply its identification with the physical fixed-root integral, the
pointwise conditional root law, or the original quotient-class summation.
No convergence of an outer initial-volume integral is asserted here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Classical MeasureTheory

noncomputable section

private def restoreOtherEdges {d : ℕ} {M : RawIncidence} {atom : M.Atom}
    (p : M.Definition73AtomBranchPresentation atom)
    (retained : ({edge : M.Edge // edge ∉ p.outgoingEdgeSupport} → PhasePoint d) ×
      (M.Atom → ℝ)) : Definition73AllEdgeRealAssociatedVariables d M :=
  (fun edge => if outside : edge ∉ p.outgoingEdgeSupport then retained.1 ⟨edge, outside⟩ else 0,
    retained.2)

private theorem restoreOtherEdges_measurable {d : ℕ} {M : RawIncidence} {atom : M.Atom}
    (p : M.Definition73AtomBranchPresentation atom) :
    Measurable (restoreOtherEdges (d := d) p) := by
  unfold restoreOtherEdges
  apply Measurable.prodMk _ measurable_snd
  apply Measurable.of_eval
  intro edge
  by_cases outside : edge ∉ p.outgoingEdgeSupport
  · simp only [dite_eq_left outside]
    exact (measurable_pi_apply _).comp measurable_fst
  · simp only [dite_eq_right outside]
    exact measurable_const

namespace MoleculeData

variable {d : ℕ}

private theorem input_restore_retained (data : MoleculeData)
    (path : data.incidence.LinePathWellFormed) (atom : data.incidence.Atom)
    (p : data.incidence.Definition73AtomBranchPresentation atom)
    (tau : PositiveLayerWidth) (g : PhasePoint d → ℝ)
    (state : Definition73AllEdgeRealAssociatedVariables d data.incidence) :
    data.section14InputQ tau g (restoreOtherEdges p (p.section14RetainOtherEdges state)) =
      data.section14InputQ tau g state := by
  refine data.section14InputQ_eq_of_bottom_and_times tau g _ _ ?_ ?_
  · intro edge
    have outside : edge.1 ∉ p.outgoingEdgeSupport := by
      intro member
      simp only [RawIncidence.Definition73AtomBranchPresentation.outgoingEdgeSupport,
        Finset.mem_insert, Finset.mem_singleton] at member
      rcases member with first | second
      · apply p.not_isBottomEnd_topEdgeAtSlot path 0
        simpa only [p.topEdgeAtSlot_zero, ← first] using edge.2
      · apply p.not_isBottomEnd_topEdgeAtSlot path 1
        simpa only [p.topEdgeAtSlot_one, ← second] using edge.2
    exact dite_eq_left outside
  · rfl

/-- The actual signed input (14.1), including the whole strict time domain,
has the same integral on both complete finite raw compositions. -/
theorem section14InputQ_wholeRaw_integral_twist_eq (data : MoleculeData)
    (path : data.incidence.LinePathWellFormed)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (current : data.incidence.Atom)
    (noParent : ∀ parent : data.incidence.Atom, ¬ data.incidence.Parent parent current)
    (atoms : List data.incidence.Atom) (epsilon : ℝ)
    (tau : PositiveLayerWidth) (g : PhasePoint d → ℝ) (hg : Measurable g)
    (state : Definition73AllEdgeRealAssociatedVariables d data.incidence) :
    ∫ final, data.section14InputQ tau g final
        ∂definition73ForwardKernelComposition
          (atoms.map fun atom => (presentations atom).definition73RawAtomStateKernel epsilon) state =
      ∫ final, (data.section14TwistAt current).section14InputQ tau g final
        ∂definition73ForwardKernelComposition
          (atoms.map fun atom =>
            ((presentations atom).section14Twist current).definition73RawAtomStateKernel epsilon) state := by
  rw [data.section14InputQ_twist_eq current tau g]
  let p := presentations current
  let test := fun retained => data.section14InputQ tau g (restoreOtherEdges p retained)
  have htest : StronglyMeasurable test :=
    ((data.section14InputQ_measurable tau g hg).comp
      (restoreOtherEdges_measurable p)).stronglyMeasurable
  have factor : (fun final => test (p.section14RetainOtherEdges final)) =
      data.section14InputQ tau g := by
    funext final
    exact input_restore_retained data path current p tau g final
  rw [← factor]
  rw [← integral_map_of_stronglyMeasurable p.section14RetainOtherEdges_measurable htest,
    ← integral_map_of_stronglyMeasurable p.section14RetainOtherEdges_measurable htest]
  rw [data.incidence.section14Twist_wholeRaw_retainedMeasure_eq
    path presentations current noParent atoms epsilon state state rfl]

/-- For the actual highest outsider, the two signed whole raw terms
cancel. Its parentlessness is proved from the original root descendants,
rather than added as an independent input to this paper-facing entry. -/
theorem section14InputQ_highest_outside_wholeRaw_pair_cancels (data : MoleculeData)
    (path : data.incidence.LinePathWellFormed)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (root current : data.incidence.Atom)
    (highest : data.incidence.IsHighestIn
      (data.incidence.atomFinset \ data.incidence.descendantsOf root) current)
    (atoms : List data.incidence.Atom) (epsilon : ℝ)
    (tau : PositiveLayerWidth) (g : PhasePoint d → ℝ) (hg : Measurable g)
    (state : Definition73AllEdgeRealAssociatedVariables d data.incidence) :
    (-1 : ℝ) ^ data.incidence.overlapAtoms.card *
        (∫ final, data.section14InputQ tau g final
          ∂definition73ForwardKernelComposition
            (atoms.map fun atom => (presentations atom).definition73RawAtomStateKernel epsilon) state) +
      (-1 : ℝ) ^ (data.incidence.section14TwistAt current).overlapAtoms.card *
        (∫ final, (data.section14TwistAt current).section14InputQ tau g final
          ∂definition73ForwardKernelComposition
            (atoms.map fun atom =>
              ((presentations atom).section14Twist current).definition73RawAtomStateKernel epsilon) state) = 0 := by
  rw [data.incidence.section14TwistAt_sign current,
    ← data.section14InputQ_wholeRaw_integral_twist_eq path presentations current
      (data.incidence.section14_highest_outside_has_no_parent root current highest).2
      atoms epsilon tau g hg state]
  ring

end MoleculeData

end

end Boltzmann.Molecule
