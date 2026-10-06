module

public import Boltzmann.Molecule.Cutting.Section15CombinedPairCases
public import Boltzmann.Molecule.Cutting.Section15CurrentAGoodness
public import Boltzmann.Molecule.Cutting.Section15CoveredPairRepair
public import Boltzmann.Molecule.Cutting.Section15NonprimitiveTimeCoverage

/-!
# One actual nonprimitive A-block on a physical profile-cell support

Source: Lemma 12.6 and Proposition 15.1. On a subset of the ONE original
combined cell, an actual current A-piece emits either a good A, or a
weak-good three followed by the actual fixed two. At most one inner cut
is used. Both alternatives preserve the structural original-time coverage
of earlier outputs. Parent-time order is required only on the chosen
support, not on an unconstrained finite test cell.

This is a constructed local execution block, not the complete recursive
cutting/counting theorem. Current-state reader/layer laws and native
prior-time coverage must still be threaded by that execution.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence
noncomputable section
open Classical

/-- Exact two possible emitted lists, retaining actual data and readers.
The second alternative's second leaf is the real inner fixed remainder. -/
def Section15ARepairBlockGood (M : RawIncidence) (d : ℕ) (epsilon : ℝ)
    (support : Set (Definition73AllEdgeRealAssociatedVariables d M))
    (prior outputs : List (ToyCutReadOutput M d)) : Prop :=
  (∃ first, outputs = [first] ∧ first.1.incidence.ToyGoodThirtyThreeA first.1.layers
    d epsilon (first.2 '' support) Finset.univ Finset.univ) ∨
  (∃ first second, outputs = [first, second] ∧
    M.Section15NativeWeakGoodThree d epsilon support prior first ∧
    second.1.incidence.PieceIsTwo Finset.univ Finset.univ)

/-- A selected original positive-degree piece provides new original-time
coverage through its constructed free-output incidence and reader map. -/
theorem section15_current_free_time_coverage (M : RawIncidence)
    (S : Finset M.Atom) {data : MoleculeData}
    (stateMap : (M.toyRefinementPiece S S).ToyCutIncidenceMap data.incidence)
    (path : M.LinePathWellFormed) (allC : M.IsCMolecule) (wf : data.WellFormed)
    (d : ℕ)
    (reader : Definition73AllEdgeRealAssociatedVariables d M →
      Definition73AllEdgeRealAssociatedVariables d data.incidence)
    (hReader : ∀ (p : (M.toyRefinementPiece S S).Port)
      (z : Definition73AllEdgeRealAssociatedVariables d M),
      (reader z).1 (data.incidence.portEdge (stateMap.ports p)) =
        z.1 (M.portEdge (M.toyFreePortEquiv S p).val) ∧
      (reader z).2 (data.incidence.portAtom (stateMap.ports p)) =
        z.2 (M.portAtom (M.toyFreePortEquiv S p).val))
    {A : Finset M.Atom} (inside : A ⊆ S)
    (positive : ∀ q ∈ A, 0 < M.pieceDegree S A q) :
    ∀ q ∈ A, ∃ p : (data.toyCutOutput wf (M.toyCutStateSelection S stateMap A) true).incidence.Port,
      ((data.toyCutOutput wf (M.toyCutStateSelection S stateMap A) true).incidence.edgeForm
          ((data.toyCutOutput wf (M.toyCutStateSelection S stateMap A) true).incidence.portEdge p) =
            .nonemptyEnd .free ∨
        (data.toyCutOutput wf (M.toyCutStateSelection S stateMap A) true).incidence.edgeForm
          ((data.toyCutOutput wf (M.toyCutStateSelection S stateMap A) true).incidence.portEdge p) = .bond) ∧
      ∀ z, (data.toyCutOutputReader wf (M.toyCutStateSelection S stateMap A) true d (reader z)).2
        ((data.toyCutOutput wf (M.toyCutStateSelection S stateMap A) true).incidence.portAtom p) = z.2 q := by
  let output : ToyCutReadOutput M d :=
    ⟨data.toyCutOutput wf (M.toyCutStateSelection S stateMap A) true,
      data.toyCutOutputReader wf (M.toyCutStateSelection S stateMap A) true d ∘ reader⟩
  let certificate : M.Section15WeakReadPiece d (S, A) output :=
    ⟨inside, M.toyCutStateFreeMap S stateMap path allC wf A inside,
      M.toyCutStateFreeMap_reader_port S stateMap d reader hReader path allC wf A inside⟩
  intro q member
  exact certificate.nonfixed_time path allC member (positive q member)

end
end Boltzmann.Molecule.RawIncidence

namespace Boltzmann.Molecule.MoleculeData
noncomputable section
open Classical RawIncidence

/-- Construct the real optional inner cut and prove both its actual
good/normal shape list and the structural invariant for all future cuts. -/
theorem section15CombinedCell_exists_actual_A_block (source : MoleculeData)
    (sourceWF : source.WellFormed) (allC : source.IsCMolecule)
    (full : source.incidence.IsFull)
    (orientation : source.incidence.BondOrientationWellFormed)
    (profile : source.incidence.Section15CombinedProfile orientation)
    (notPrimitive : ¬ source.Section15StrongProfileHasPrimitive sourceWF orientation profile.1)
    (d : ℕ) (epsilon : ℝ)
    (support : Set (Definition73AllEdgeRealAssociatedVariables d source.incidence))
    (contained : support ⊆ source.incidence.section15CombinedCell orientation d epsilon profile)
    (ordered : ∀ z ∈ support, ∀ a b, source.incidence.Parent a b → z.2 b ≤ z.2 a)
    {prior : List (ToyCutReadOutput source.incidence d)} {S A : Finset source.incidence.Atom}
    (cover : source.incidence.Section15NativePriorTimeCover d prior S)
    {current : MoleculeData} (wf : current.WellFormed)
    (stateMap : (source.incidence.toyRefinementPiece S S).ToyCutIncidenceMap current.incidence)
    (reader : Definition73AllEdgeRealAssociatedVariables d source.incidence →
      Definition73AllEdgeRealAssociatedVariables d current.incidence)
    (hReader : ∀ (p : (source.incidence.toyRefinementPiece S S).Port)
      (z : Definition73AllEdgeRealAssociatedVariables d source.incidence),
      (reader z).1 (current.incidence.portEdge (stateMap.ports p)) =
        z.1 (source.incidence.portEdge (source.incidence.toyFreePortEquiv S p).val) ∧
      (reader z).2 (current.incidence.portAtom (stateMap.ports p)) =
        z.2 (source.incidence.portAtom (source.incidence.toyFreePortEquiv S p).val))
    (hLayer : ∀ a : (source.incidence.toyRefinementPiece S S).Atom,
      (current.layers.atomLayer (stateMap.atoms a)).val =
        (source.layers.atomLayer (source.incidence.toyFreeAtomEquiv S a).val).val)
    (inside : A ⊆ S) (shape : source.incidence.PieceIsThirtyThreeA S A) :
    ∃ internalCuts : List (Finset source.incidence.Atom), internalCuts.length ≤ 1 ∧
      (∀ cut ∈ internalCuts, cut ⊆ A) ∧
      source.incidence.Section15ARepairBlockGood d epsilon support prior
        (current.toyCutMacroExecutionReaders wf
          (source.incidence.toyCutStateSelection S stateMap A)
          (internalCuts.map (source.incidence.toyCutStateSelection S stateMap))
          source.incidence d reader).1 ∧
      source.incidence.Section15NativePriorTimeCover d
        (prior ++ (current.toyCutMacroExecutionReaders wf
          (source.incidence.toyCutStateSelection S stateMap A)
          (internalCuts.map (source.incidence.toyCutStateSelection S stateMap))
          source.incidence d reader).1) (S \ A) := by
  let M := source.incidence
  rcases source.section15CombinedCell_every_current_A sourceWF allC full orientation profile
      notPrimitive d epsilon inside shape with good | ⟨edge, carrier, alternative, close⟩
  · have goodActual := M.section15_current_free_good_A S stateMap sourceWF.linePathWellFormed
      allC wf source.layers d reader hReader hLayer epsilon support A inside (good.restrict contained)
    let first : ToyCutReadOutput M d :=
      ⟨current.toyCutOutput wf (M.toyCutStateSelection S stateMap A) true,
        current.toyCutOutputReader wf (M.toyCutStateSelection S stateMap A) true d ∘ reader⟩
    have newCover := M.section15_current_free_time_coverage S stateMap sourceWF.linePathWellFormed
      allC wf d reader hReader inside (fun q member => by
        rw [M.pieceDegree_eq_three_of_pieceIsThirtyThree shape.1 q member]; decide)
    refine ⟨[], by simp, by simp, ?_, ?_⟩
    · left
      refine ⟨first, ?_, goodActual⟩
      simp only [List.map_nil, toyCutMacroExecutionReaders, toyCutExecutionReaders, List.nil_append]
      rfl
    · apply cover.append
      intro q member
      obtain ⟨port, form, reads⟩ := newCover q member
      refine ⟨first, ?_, port, form, reads⟩
      simp only [List.map_nil, toyCutMacroExecutionReaders, toyCutExecutionReaders,
        List.nil_append, List.mem_singleton]
      rfl
  · subst A
    have parent : M.Parent (orientation.parentAtom edge) (orientation.childAtom edge) :=
      (orientation.parent_iff_exists_bondEdge _ _).mpr ⟨edge, rfl, rfl⟩
    obtain ⟨m, n, different, pair, good, second, outputEq, two⟩ :=
      M.section15_nonprimitive_actual_near_good_of_cover sourceWF.linePathWellFormed
        sourceWF.parentAcyclic allC sourceWF.atomsHaveTwoTopPorts sourceWF.atomsHaveTwoBottomPorts
        support ordered cover wf stateMap reader hReader (inside (by simp)) (inside (by simp))
        parent alternative shape (fun z member => close z (contained member))
    have forget := congrArg Prod.fst (current.toyCutMacroExecutionReaders_forget wf
      (M.toyCutStateSelection S stateMap {m, n}) [M.toyCutStateSelection S stateMap {m}]
      M d reader)
    rw [M.section15_nonprimitive_binary_readers S stateMap wf d reader m n] at forget
    simp only [List.map_cons, List.map_nil] at forget
    have fixedEq := (List.cons.inj (List.cons.inj (forget.trans outputEq)).2).1
    have fixedTwo : (M.section15NonprimitiveInnerFixedReadOutput S stateMap wf {m, n} m d reader).1.incidence.PieceIsTwo
        Finset.univ Finset.univ := fixedEq.symm ▸ two
    refine ⟨[{m}], by simp, ?_, ?_, ?_⟩
    · intro cut member
      have equal := List.mem_singleton.mp member
      rw [equal, pair]
      simp
    · right
      refine ⟨_, _, ?_, good, fixedTwo⟩
      simpa only [List.map_singleton, pair] using
        M.section15_nonprimitive_binary_readers S stateMap wf d reader m n
    · apply cover.append
      simpa only [List.map_singleton, pair] using
        M.section15_nonprimitive_binary_time_coverage S stateMap wf d reader hReader allC m n good.1 fixedTwo

end
end Boltzmann.Molecule.MoleculeData
