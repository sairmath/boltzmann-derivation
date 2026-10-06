module

public import Boltzmann.Estimates.Prop1217ExactForestCycleEnds
public import Boltzmann.Molecule.Cutting.Prop1215ActualFreeConvexRegions
public import Boltzmann.Molecule.Cutting.Prop1215ActualThinBandGeometry

/-!
# Cycle endpoints on the actual free thin band

The original layer forests and actual thin parent order produce the
Lemma 12.6 input on the literal standalone free output. Parent convexity
reflects its bonds and strict detour to the source, where exact forest
seriality already proves the endpoints are C-atoms. No free-output forest
or target CycleEnds certificate is assumed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere
open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open MoleculeData.GeneralCutComponents

/-- The actual free output of the original closed thin band satisfies
the cycle endpoint property used in its nonprimitive refinement. -/
theorem q1217_actual_thin_band_cycle_ends
    (data : MoleculeData) (wf : data.WellFormed)
    (forest : ∀ layer, data.ExactLayerClusterGraphIsForest wf layer)
    (R : data.layers.Refinement) (empty : R.deleted = ∅)
    (ordered : ∀ a b, data.incidence.Parent a b → (R.thinLayer b).Le (R.thinLayer a))
    (lower upper : ThinLayer data.layers.bounds) :
    let free := generalCutOutputData data wf (R.atomsThinIcc lower upper) true
    free.incidence.CycleEndsAreCAtoms free.layers := by
  intro free
  let A := R.atomsThinIcc lower upper
  let atoms := generalCutOutputAtomEquiv data wf A true
  have convex := q1215_actual_thin_band_parent_convex data.incidence R empty ordered lower upper
  have parent (a b : free.incidence.Atom) (edge : free.incidence.Parent a b) :
      data.incidence.Parent (atoms a).val (atoms b).val :=
    (q1215_actual_free_convex_parent_iff data wf A convex a b).mp edge
  have precedes {a b : free.incidence.Atom} (walk : free.incidence.Precedes b a) :
      data.incidence.Precedes (atoms b).val (atoms a).val := by
    induction walk with
    | single edge => exact .single (parent _ _ edge)
    | tail _ edge ih => exact ih.tail (parent _ _ edge)
  have kinds := (p1218_actual_output_literal_decoders data wf A true).1
  have freePath := (generalCutOutputData_wellFormed data wf A true).linePathWellFormed
  intro n n' same direct chain
  obtain ⟨chain, nonempty, _kind, connected⟩ := chain
  cases chain with
  | nil => exact (nonempty rfl).elim
  | cons q rest =>
      have first := free.incidence.precedes_of_ovParent freePath
        ((List.isChain_cons.mp connected).1 q rfl)
      have last := free.incidence.precedes_of_isChain_ovParent freePath q
        (rest ++ [n']) (List.isChain_cons.mp connected).2 n' (by simp)
      have sameSource : data.layers.atomLayer (atoms n).val =
          data.layers.atomLayer (atoms n').val := by
        exact same
      have result := q1217_exact_forest_parent_detour_endpoints data wf forest sameSource
        (parent _ _ direct) (precedes first) (precedes last)
      exact ⟨(kinds n).trans result.1, (kinds n').trans result.2⟩

end Boltzmann.HardSphere
