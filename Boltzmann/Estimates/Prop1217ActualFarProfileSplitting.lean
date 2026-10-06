module

public import Boltzmann.Estimates.Prop1217ActualFreeEffectiveFarPayment
public import Boltzmann.Molecule.OriginalSplittingIntegralSemantics

/-!
# A finite measurable splitting by the actual reached far identities

Read the SAME reached OWN pairs on the original all-edge real-time
physical carrier. Their strict-far profile is a finite subset of those
identities. Exact distance transport identifies it with the existing
native far set. Every profile cell is measurable, and its finite code
therefore supplies an actual Definition 8.9 classifier.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical MeasureTheory Boltzmann.Molecule Boltzmann.Molecule.RawIncidence Boltzmann.Molecule.Section10

/-- Literal strict-far reached OWN identities, read on original physical
phases and clocks. Equality belongs to the complementary near profile. -/
noncomputable def q1217ActualFarProfile (M : LabeledMolecule)
    (lowest : M.data.layers.bounds.ellLo = 1) (A : AtomSubmolecule M.data)
    (candidate : InitialLinkReplacement (Equation571InitialVertex (initialLinkLabelSet M)))
    {d : ℕ} (epsilon : ℝ) (state : Definition73AllEdgeRealAssociatedVariables d M.data.incidence) :
    Finset (q1217ActualFreeEffectiveEdge M lowest A candidate) :=
  Finset.univ.filter fun edge => initialLinkRelaxedThreshold d epsilon <
    initialLinkPairDistance (fun ending => (state.1 ending.val).1)
      (initialLinkReplacementBottomEndpoints M lowest candidate edge.val)

/-- The finite profile is exactly the existing actual native far set;
no new far predicate or physical splitting data replaces the original. -/
theorem q1217_actual_far_profile_eq (M : LabeledMolecule)
    (lowest : M.data.layers.bounds.ellLo = 1) (A : AtomSubmolecule M.data)
    (closed : ∀ {ancestor descendant : M.data.incidence.Atom}, ancestor ∈ A →
      M.data.incidence.IsDescendant descendant ancestor → descendant ∈ A)
    (candidate : InitialLinkReplacement (Equation571InitialVertex (initialLinkLabelSet M)))
    {d : ℕ} (D : M.data.incidence.SplittingData d) :
    q1217ActualFarProfile M lowest A candidate D.eps ((fun e => (D.x e, D.v e)), D.t) =
      q1217ActualFreeFarEffectiveEdges M lowest A closed candidate D := by
  ext edge
  simp only [q1217ActualFarProfile, q1217ActualFreeFarEffectiveEdges,
    Finset.mem_filter, Finset.mem_univ, true_and]
  rw [q1217_actual_free_effective_distance, ← q1217_actual_relaxed_threshold]

private theorem measurable_distance (M : LabeledMolecule) (d : ℕ)
    (pair : Sym2 M.data.incidence.BottomEnd) :
    Measurable (fun state : Definition73AllEdgeRealAssociatedVariables d M.data.incidence =>
      initialLinkPairDistance (fun ending => (state.1 ending.val).1) pair) := by
  induction pair using Sym2.inductionOn with
  | _ first second =>
      change Measurable (fun state : Definition73AllEdgeRealAssociatedVariables d M.data.incidence =>
        dist (state.1 first.val).1 (state.1 second.val).1)
      exact ((measurable_pi_apply first.val).comp measurable_fst).fst.dist
        ((measurable_pi_apply second.val).comp measurable_fst).fst

/-- Every exact profile cell is measurable on the unchanged original
all-edge phase and real-clock carrier. -/
theorem q1217_actual_far_profile_cell_measurable (M : LabeledMolecule)
    (lowest : M.data.layers.bounds.ellLo = 1) (A : AtomSubmolecule M.data)
    (candidate : InitialLinkReplacement (Equation571InitialVertex (initialLinkLabelSet M)))
    (d : ℕ) (epsilon : ℝ) (selected : Finset (q1217ActualFreeEffectiveEdge M lowest A candidate)) :
    MeasurableSet {state : Definition73AllEdgeRealAssociatedVariables d M.data.incidence |
      q1217ActualFarProfile M lowest A candidate epsilon state = selected} := by
  have description : {state : Definition73AllEdgeRealAssociatedVariables d M.data.incidence |
      q1217ActualFarProfile M lowest A candidate epsilon state = selected} =
      ⋂ edge : q1217ActualFreeEffectiveEdge M lowest A candidate,
        {state | edge ∈ selected ↔ initialLinkRelaxedThreshold d epsilon <
          initialLinkPairDistance (fun ending => (state.1 ending.val).1)
            (initialLinkReplacementBottomEndpoints M lowest candidate edge.val)} := by
    ext state
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Finset.ext_iff, q1217ActualFarProfile,
      Finset.mem_filter, Finset.mem_univ, true_and]
    exact forall_congr' (fun _ => iff_comm)
  rw [description]
  apply MeasurableSet.iInter
  intro edge
  have farMeasurable : MeasurableSet {state : Definition73AllEdgeRealAssociatedVariables d M.data.incidence |
      initialLinkRelaxedThreshold d epsilon < initialLinkPairDistance (fun ending => (state.1 ending.val).1)
        (initialLinkReplacementBottomEndpoints M lowest candidate edge.val)} := measurableSet_lt measurable_const
    (measurable_distance M d (initialLinkReplacementBottomEndpoints M lowest candidate edge.val))
  by_cases member : edge ∈ selected
  · simpa only [member, true_iff] using farMeasurable
  · simp only [member, false_iff]
    exact farMeasurable.compl

/-- Encode the actual finite OWN profile as an existing Definition 8.9
splitting, whose disjointness and coverage follow from its classifier. -/
noncomputable def q1217ActualFarSplitting (M : LabeledMolecule)
    (lowest : M.data.layers.bounds.ellLo = 1) (A : AtomSubmolecule M.data)
    (candidate : InitialLinkReplacement (Equation571InitialVertex (initialLinkLabelSet M)))
    (d : ℕ) (epsilon : ℝ) : Splitting (Definition73AllEdgeRealAssociatedVariables d M.data.incidence) where
  numCases := Fintype.card (Finset (q1217ActualFreeEffectiveEdge M lowest A candidate))
  subCase state := Fintype.equivFin _ (q1217ActualFarProfile M lowest A candidate epsilon state)

/-- The literal finite profile code is measurable, so the existing
original integral partition theorem applies to its actual cells. -/
theorem q1217_actual_far_splitting_measurable (M : LabeledMolecule)
    (lowest : M.data.layers.bounds.ellLo = 1) (A : AtomSubmolecule M.data)
    (candidate : InitialLinkReplacement (Equation571InitialVertex (initialLinkLabelSet M)))
    (d : ℕ) (epsilon : ℝ) :
    Measurable (q1217ActualFarSplitting M lowest A candidate d epsilon).subCase := by
  apply measurable_to_countable'
  intro code
  have cell := q1217_actual_far_profile_cell_measurable M lowest A candidate d epsilon
    ((Fintype.equivFin _).symm code)
  convert cell using 1
  ext state
  exact (Fintype.equivFin _).apply_eq_iff_eq_symm_apply

end Boltzmann.HardSphere
