module

public import Boltzmann.Molecule.Cutting.Proposition1210MarkedUnionRealization
public import Boltzmann.Molecule.Cutting.Prop1215ActualThinBandGeometry
public import Boltzmann.Molecule.Cutting.Prop1218StageFourConvexPhase

/-!
# Actual marked-union geometry before the recLarge physical replay

The marked union is closed in its actual thin interval. Parent convexity of
that interval therefore propagates to the marked union, including O atoms.
On the SAME free general-cut carrier its physical port reader consequently
reads the original edge, with no serial diagonal premise. The toy marked
UP tally is not identified with that carrier by these statements.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

private theorem marked_closed_parent_convex (M : RawIncidence)
    (A Y : Finset M.Atom) (inside : Y ⊆ A)
    (closed : M.p1211ClosedIn Y A)
    (convex : ∀ a ∈ A, ∀ b ∈ A, ∀ c,
      Relation.TransGen M.Parent a c → Relation.TransGen M.Parent c b → c ∈ A) :
    ∀ a ∈ Y, ∀ b ∈ Y, ∀ c,
      Relation.TransGen M.Parent a c → Relation.TransGen M.Parent c b → c ∈ Y := by
  intro a firstInside b lastInside c first second
  have retain : ∀ z, Relation.TransGen M.Parent a z →
      Relation.TransGen M.Parent z b → z ∈ Y := by
    intro z reach
    induction reach with
    | @single last step =>
        intro suffix
        exact closed a firstInside last
          (convex a (inside firstInside) b (inside lastInside) last
            (Relation.TransGen.single step) suffix) (Or.inl step)
    | @tail middle last earlier step ih =>
        intro suffix
        have middleInside := ih (Relation.TransGen.head step suffix)
        exact closed middle middleInside last
          (convex a (inside firstInside) b (inside lastInside) last
            (earlier.tail step) suffix) (Or.inl step)
  exact retain c first second

/-- Whole marked components of the actual thin band form a parent-convex
selection on the SAME incidence carrier. No distinctness of mark owners
or selected-component count is assumed. -/
theorem q97_actual_marked_thin_union_parent_convex
    (M : RawIncidence) (layers : LayerData M) (R : layers.Refinement)
    (empty : R.deleted = ∅)
    (ordered : ∀ a b : M.Atom, M.Parent a b → (R.thinLayer b).Le (R.thinLayer a))
    (lower upper : ThinLayer layers.bounds) {J : Type*} (X : J → Finset M.Atom) :
    let Y := M.p1211MarkedUnion (R.atomsThinIcc lower upper) X
    ∀ a ∈ Y, ∀ b ∈ Y, ∀ c,
      Relation.TransGen M.Parent a c → Relation.TransGen M.Parent c b → c ∈ Y := by
  intro Y
  exact marked_closed_parent_convex M (R.atomsThinIcc lower upper) Y
    (M.p1211_markedUnion_subset _ X) (M.p1211_markedUnion_closed _ X)
    (q1215_actual_thin_band_parent_convex M R empty ordered lower upper)

/-- The actual free general-cut phase reader on that marked union preserves
every original selected port phase. This is genuine port geometry, not a
replacement of the toy marked tally by a general-cut tally. -/
theorem q97_actual_marked_thin_free_phase_reader_port
    (data : MoleculeData) (wf : data.WellFormed) (R : data.layers.Refinement)
    (empty : R.deleted = ∅)
    (ordered : ∀ a b : data.incidence.Atom, data.incidence.Parent a b →
      (R.thinLayer b).Le (R.thinLayer a))
    (lower upper : ThinLayer data.layers.bounds) {J : Type*}
    (X : J → Finset data.incidence.Atom)
    (d : ℕ) (source : Definition73AllEdgePhaseConfiguration d data.incidence) :
    let Y := data.incidence.p1211MarkedUnion (R.atomsThinIcc lower upper) X
    ∀ port : (MoleculeData.GeneralCutComponents.generalCutOutputData data wf Y true).incidence.Port,
      p1218_actual_output_phase_reader data wf Y true d source
        ((MoleculeData.GeneralCutComponents.generalCutOutputData data wf Y true).incidence.portEdge port) =
        source (data.incidence.portEdge
          (MoleculeData.GeneralCutComponents.generalCutOutputPortEquiv data wf Y true port).val) := by
  intro Y port
  exact p1218_actual_free_convex_phase_reader_port data wf Y
    (q97_actual_marked_thin_union_parent_convex data.incidence data.layers R empty ordered
      lower upper X) d source port

end Boltzmann.Molecule.RawIncidence
