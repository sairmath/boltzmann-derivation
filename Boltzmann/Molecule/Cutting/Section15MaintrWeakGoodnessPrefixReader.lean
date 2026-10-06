module

public import Boltzmann.Molecule.Cutting.Section15MaintrComponentActual
public import Boltzmann.Molecule.Cutting.ToyCutStateLayers
public import Boltzmann.Molecule.Cutting.ToyCutStateReaders

/-!
# Original-coordinate readers through the literal MAINTRUP prefix

Source: arXiv:2408.07818v3, Definition 15.9 Option 2(1)--(2), page 184.
The reader starts as the identity on original all-edge variables. Each
actual fixed cut composes its existing complete-molecule reader, and an
empty SELECT2 choice preserves the reader unchanged. The saved outer
state, not the atomless inner DOWN remainder, is used at every step.
Original port coordinates and atom layers are proved by the existing
cut-identity maps. The resulting certificates do not assert goodness,
factorization, or measure transport and introduce no external input.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence
noncomputable section
attribute [local instance] Classical.propDecidable

/-- A reader of one actual current source with its original local identities.
The prefix below constructs all three fields from actual cut readers. -/
structure Section15MaintrWeakReader (M : RawIncidence) (layers : LayerData M)
    (d : ℕ) (S : Finset M.Atom) (data : MoleculeData)
    (stateMap : (M.toyRefinementPiece S S).ToyCutIncidenceMap data.incidence) where
  read : Definition73AllEdgeRealAssociatedVariables d M →
    Definition73AllEdgeRealAssociatedVariables d data.incidence
  port : ∀ (p : (M.toyRefinementPiece S S).Port)
    (z : Definition73AllEdgeRealAssociatedVariables d M),
    (read z).1 (data.incidence.portEdge (stateMap.ports p)) =
      z.1 (M.portEdge (M.toyFreePortEquiv S p).val) ∧
    (read z).2 (data.incidence.portAtom (stateMap.ports p)) =
      z.2 (M.portAtom (M.toyFreePortEquiv S p).val)
  layer : ∀ a : (M.toyRefinementPiece S S).Atom,
    (data.layers.atomLayer (stateMap.atoms a)).val =
      (layers.atomLayer (M.toyFreeAtomEquiv S a).val).val

namespace Section15MaintrWeakReader
variable {M : RawIncidence} {layers : LayerData M} {d : ℕ}
  {S : Finset M.Atom} {data : MoleculeData}
  {stateMap : (M.toyRefinementPiece S S).ToyCutIncidenceMap data.incidence}

/-- The next reader is exactly the actual fixed-output reader composed
with the previous one, preserving original phases, times and layers. -/
def fixed (reader : M.Section15MaintrWeakReader layers d S data stateMap)
    (allC : M.IsCMolecule) (wf : data.WellFormed) (B : Finset M.Atom) :
    M.Section15MaintrWeakReader layers d (S \ B)
      (data.toyCutOutput wf (M.toyCutStateSelection S stateMap B) false)
      (M.toyCutStateTransition S stateMap allC wf B) where
  read := data.toyCutOutputReader wf (M.toyCutStateSelection S stateMap B) false d ∘ reader.read
  port := M.toyCutStateTransition_reader_port S stateMap d reader.read reader.port allC wf B
  layer := M.toyCutStateTransition_atomLayer S layers stateMap allC wf reader.layer B

/-- Transport only the surviving-set equality of an existing result.
The actual molecule and its coordinate function are not replaced. -/
def transport {T : Finset M.Atom} (equal : S = T) (result : M.ToyCutMainResult S)
    (reader : M.Section15MaintrWeakReader layers d S result.remainder result.stateMap) :
    M.Section15MaintrWeakReader layers d T (equal ▸ result).remainder (equal ▸ result).stateMap := by
  subst T
  exact reader

private def resultCast {T : Finset M.Atom} (equal : S = T)
    (typeEqual : M.ToyCutMainResult T = M.ToyCutMainResult S) (result : M.ToyCutMainResult S)
    (reader : M.Section15MaintrWeakReader layers d S result.remainder result.stateMap) :
    M.Section15MaintrWeakReader layers d T (typeEqual.mpr result).remainder
      (typeEqual.mpr result).stateMap := by
  subst T
  exact reader

private def stateCast {T : Finset M.Atom} (equal : S = T)
    (typeEqual : (M.toyRefinementPiece T T).ToyCutIncidenceMap data.incidence =
      (M.toyRefinementPiece S S).ToyCutIncidenceMap data.incidence)
    (reader : M.Section15MaintrWeakReader layers d S data stateMap) :
    M.Section15MaintrWeakReader layers d T data (typeEqual.mpr stateMap) := by
  subst T
  exact reader

/-- Literal original main-action fixed-remainder reader; internal free
refinements never become the input of the next outer cut. -/
def mainActions (reader : M.Section15MaintrWeakReader layers d S data stateMap)
    (allC : M.IsCMolecule) (wf : data.WellFormed) (ops : List (ToyMainAction M)) :
    let result := M.toyCutMainActions allC S data wf stateMap ops
    M.Section15MaintrWeakReader layers d (ops.foldl (fun T op => T \ op.atoms) S)
      result.remainder result.stateMap := by
  induction ops generalizing S data with
  | nil =>
      dsimp only
      rw [toyCutMainActions]
      exact reader
  | cons op rest ih =>
      dsimp only
      by_cases empty : op.atoms = ∅
      · rw [toyCutMainActions, dite_eq_left empty]
        apply resultCast (T := (op :: rest).foldl (fun T op => T \ op.atoms) S) ?_ _ _ (ih reader wf)
        simp only [List.foldl_cons, empty, Finset.sdiff_empty]
      · let next := reader.fixed allC wf op.atoms
        have later := ih next
          (data.toyCutOutput_wellFormed wf (M.toyCutStateSelection S stateMap op.atoms) false)
        rw [toyCutMainActions, dite_eq_right empty]
        exact later

/-- A component's literal empty/nonempty SELECT2 branch updates the
reader of its saved actual outer carrier. -/
def componentAdvance {state : M.Section15MaintrComponentState}
    (reader : M.Section15MaintrWeakReader layers d state.remaining state.data state.stateMap)
    (path : M.LinePathWellFormed) (allC : M.IsCMolecule) (C marks : Finset M.Atom) :
    let next := state.advance path allC C marks
    M.Section15MaintrWeakReader layers d next.remaining next.data next.stateMap := by
  let entry := state.selection C marks
  change M.Section15MaintrWeakReader layers d (entry.before \ entry.selected path allC)
    (entry.cutDown path allC).remainder (entry.cutDown path allC).stateMap
  unfold Section15MaintrComponentSelection.cutDown
  by_cases empty : entry.selected path allC = ∅
  · rw [dite_eq_left empty]
    have unchanged : state.remaining = entry.before \ entry.selected path allC := by
      rw [empty, Finset.sdiff_empty]
      rfl
    exact stateCast unchanged
      (congrArg (fun R => (M.toyRefinementPiece R R).ToyCutIncidenceMap state.data.incidence)
        unchanged.symm) reader
  · rw [dite_eq_right empty]
    exact reader.fixed allC state.wellFormed (entry.selected path allC)

/-- Compose the genuine saved-outer readers in the existing ordered
componentwise executor. No equality of independent SELECT2 choices is used. -/
def components {state : M.Section15MaintrComponentState}
    (reader : M.Section15MaintrWeakReader layers d state.remaining state.data state.stateMap)
    (path : M.LinePathWellFormed) (allC : M.IsCMolecule) (marks : Finset M.Atom)
    (parts : List (Finset M.Atom)) :
    let fin := (M.section15MaintrComponentExecute path allC marks state parts).finalState
    M.Section15MaintrWeakReader layers d fin.remaining fin.data fin.stateMap := by
  induction parts generalizing state with
  | nil =>
      dsimp only
      rw [section15MaintrComponentExecute]
      exact reader
  | cons C rest ih =>
      dsimp only
      rw [section15MaintrComponentExecute]
      exact ih (reader.componentAdvance path allC C marks)

end Section15MaintrWeakReader
end
end Boltzmann.Molecule.RawIncidence

namespace Boltzmann.Molecule.MoleculeData
open RawIncidence
noncomputable section
attribute [local instance] Classical.propDecidable

/-- Start at the original all-edge coordinates themselves, without a
supplied state-reader compatibility assumption. -/
def section15MaintrWeakInitialReader (data : MoleculeData) (d : ℕ) :
    data.incidence.Section15MaintrWeakReader data.layers d Finset.univ data
      data.incidence.toyCutInitialStateMap where
  read := id
  port := fun _ _ => ⟨rfl, rfl⟩
  layer := fun _ => rfl

/-- The preprocessing reader is constructed on its actual saved state
from the original identity and exact recorded singleton-cut list. -/
def section15MaintrWeakPreprocessReader
    (data : MoleculeData) (wf : data.WellFormed) (allC : data.IsCMolecule)
    (orientation : data.incidence.BondOrientationWellFormed)
    (A : Finset data.incidence.Atom) (d : ℕ) :
    let result := data.section15MaintrPreprocessExecution wf allC orientation A
    data.incidence.Section15MaintrWeakReader data.layers d
      (data.incidence.section15MaintrPreprocess orientation A).2 result.remainder result.stateMap :=
  Section15MaintrWeakReader.transport
    (data.incidence.section15MaintrPreprocessCuts_remaining orientation A) _
    ((data.section15MaintrWeakInitialReader d).mainActions allC wf
      ((data.incidence.section15MaintrPreprocessCuts orientation A).map ToyMainAction.upperSingle))

/-- The literal complete preprocessing/componentwise prefix supplies
the core's reader, original-port identities and original layer identities. -/
def section15MaintrWeakComponentReader
    (data : MoleculeData) (wf : data.WellFormed) (allC : data.IsCMolecule)
    (orientation : data.incidence.BondOrientationWellFormed)
    (A : Finset data.incidence.Atom) (noTwo : data.incidence.NoTwoOvSegments)
    (extraMarks : Finset data.incidence.Atom) (d : ℕ) :
    let state := (data.section15MaintrComponentStage wf allC orientation A noTwo extraMarks).finalState
    data.incidence.Section15MaintrWeakReader data.layers d state.remaining state.data state.stateMap :=
  Section15MaintrWeakReader.components
    (state := data.section15MaintrComponentInitialState wf allC orientation A noTwo)
    (data.section15MaintrWeakPreprocessReader wf allC orientation A d)
    wf.linePathWellFormed allC (data.incidence.section15FeedbackVertexSet orientation A ∪ extraMarks)
    (data.incidence.section15MaintrComponents
      (A ∩ (data.incidence.section15MaintrPreprocess orientation A).2))

end
end Boltzmann.Molecule.MoleculeData
