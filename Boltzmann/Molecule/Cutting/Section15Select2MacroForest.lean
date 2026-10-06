module

public import Boltzmann.Molecule.Cutting.Section15Select2MacroRank

/-!
# Section 15: exact macro forest and complement transport

Locked source: arXiv:2408.07818v3, Proposition 15.8 and Definition 15.9,
Option 2(2), pages 183--184. The actual free macro has exactly the original
induced bond graph on `A`; its selected subgraphs and their complements
retain the same literal bonds. In particular, the original feedback set
really makes the actual macro a forest, and the rank in the SELECT2 bound
is exactly the original rank. No simple-graph replacement or supplied
rank/forest identification is used.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

noncomputable section
attribute [local instance] Classical.propDecidable

variable (M : RawIncidence) (S : Finset M.Atom) {data : MoleculeData}
  (stateMap : (M.toyRefinementPiece S S).ToyCutIncidenceMap data.incidence)
  (path : M.LinePathWellFormed) (allC : M.IsCMolecule) (wf : data.WellFormed)
  (A : Finset M.Atom) (hAS : A ⊆ S) (orientation : M.BondOrientationWellFormed)

/-- Selecting the complete original support selects every actual macro atom. -/
theorem section15Select2MacroSelection_self :
    M.section15Select2MacroSelection S stateMap path allC wf A hAS A = Finset.univ := by
  ext n
  simp only [M.mem_section15Select2MacroSelection, Finset.mem_univ, iff_true]
  exact (M.section15Select2MacroAtomEquiv S stateMap path allC wf A hAS n).property

/-- Selection commutes with an original set difference on the exact atom carrier. -/
theorem section15Select2MacroSelection_sdiff (B C : Finset M.Atom) :
    M.section15Select2MacroSelection S stateMap path allC wf A hAS (B \ C) =
      M.section15Select2MacroSelection S stateMap path allC wf A hAS B \
        M.section15Select2MacroSelection S stateMap path allC wf A hAS C := by
  ext n
  simp only [M.mem_section15Select2MacroSelection, Finset.mem_sdiff]

/-- In particular, the original remaining set is the actual macro complement. -/
theorem section15Select2MacroSelection_complement (Y : Finset M.Atom) :
    M.section15Select2MacroSelection S stateMap path allC wf A hAS (A \ Y) =
      Finset.univ \ M.section15Select2MacroSelection S stateMap path allC wf A hAS Y := by
  rw [M.section15Select2MacroSelection_sdiff, M.section15Select2MacroSelection_self]

/-- Literal multigraph forest transport for every specified original subset. -/
theorem section15Select2MacroSelection_isForest_iff (B : Finset M.Atom) (hBA : B ⊆ A) :
    ((M.section15Select2Macro S stateMap wf A).incidence.inducedBondMultigraph
      (M.section15Select2MacroOrientation S stateMap wf A)
      (M.section15Select2MacroSelection S stateMap path allC wf A hAS B)).IsForest ↔
        (M.inducedBondMultigraph orientation B).IsForest :=
  (M.section15Select2MacroSelectedGraphIso S stateMap path allC wf A hAS
    orientation B hBA).isForest_iff

include path allC hAS in
/-- The rank of the actual full macro is exactly the source rank on `A`. -/
theorem section15Select2Macro_recollisionNumber :
    (M.section15Select2Macro S stateMap wf A).incidence.recollisionNumber
      (M.section15Select2MacroOrientation S stateMap wf A) Finset.univ =
        M.recollisionNumber orientation A := by
  rw [← M.section15Select2MacroSelection_self S stateMap path allC wf A hAS]
  exact M.section15Select2MacroSelection_recollisionNumber S stateMap path allC wf A hAS
    orientation A (fun _ h => h)

/-- A source feedback set makes the actual macro complement a literal forest.
This is an equivalence, so no forest conclusion is inserted as a new assumption. -/
theorem section15Select2Macro_complement_isForest_iff (Y : Finset M.Atom) :
    ((M.section15Select2Macro S stateMap wf A).incidence.inducedBondMultigraph
      (M.section15Select2MacroOrientation S stateMap wf A)
      (Finset.univ \ M.section15Select2MacroSelection S stateMap path allC wf A hAS Y)).IsForest ↔
        (M.inducedBondMultigraph orientation (A \ Y)).IsForest := by
  rw [← M.section15Select2MacroSelection_complement S stateMap path allC wf A hAS Y]
  exact M.section15Select2MacroSelection_isForest_iff S stateMap path allC wf A hAS
    orientation (A \ Y) Finset.sdiff_subset

end

end Boltzmann.Molecule.RawIncidence
