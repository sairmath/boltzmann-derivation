module

public import Boltzmann.Molecule.Cutting.Section15CombinedPairCases

/-!
# Actual nonprimitive pair repair chosen from the original finite cell

Source: Proposition 15.1 and Lemma 12.6. Every actual current A-pair on a
cell with no selected primitive strong test is either originally good or
admits the genuine nested free singleton and saved fixed singleton. The
first is weak-good against the same genuine earlier output readers, and
the second is two-shaped. No extra phase split or pair eligibility input
is supplied. Exact chronology, prior certificates, current-state reader
laws and physical support time order are displayed internal integration
requirements; this is not the final all-output counting theorem.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MoleculeData
noncomputable section
open Classical RawIncidence

theorem section15CombinedCell_actual_A_repair (source : MoleculeData)
    (sourceWF : source.WellFormed) (allC : source.IsCMolecule)
    (full : source.incidence.IsFull)
    (orientation : source.incidence.BondOrientationWellFormed)
    (profile : source.incidence.Section15CombinedProfile orientation)
    (notPrimitive : ¬ source.Section15StrongProfileHasPrimitive sourceWF orientation profile.1)
    (d : ℕ) (epsilon : ℝ)
    (ordered : ∀ z ∈ source.incidence.section15CombinedCell orientation d epsilon profile,
      ∀ a b, source.incidence.Parent a b → z.2 b ≤ z.2 a)
    {priorRecords : List (Finset source.incidence.Atom × Finset source.incidence.Atom)}
    {S A : Finset source.incidence.Atom}
    (trace : source.incidence.Section15OptionOneOriginalTrace Finset.univ priorRecords S)
    (positive : ∀ entry ∈ priorRecords, ∀ q ∈ entry.2,
      0 < source.incidence.pieceDegree entry.1 entry.2 q)
    {priorOutputs : List (ToyCutReadOutput source.incidence d)}
    (prior : List.Forall₂ (fun out record =>
      Nonempty (source.incidence.Section15WeakReadPiece d record out)) priorOutputs priorRecords)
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
    (inside : A ⊆ S) (shape : source.incidence.PieceIsThirtyThreeA S A) :
    source.incidence.ToyGoodThirtyThreeA source.layers d epsilon
      (source.incidence.section15CombinedCell orientation d epsilon profile) S A ∨
    ∃ m n, m ≠ n ∧ A = {m, n} ∧
      source.incidence.Section15NativeWeakGoodThree d epsilon
        (source.incidence.section15CombinedCell orientation d epsilon profile) priorOutputs
        (source.incidence.section15NonprimitiveInnerReadOutput S stateMap wf {m, n} m d reader) ∧
      ∃ second : MoleculeData,
        (current.toyCutMacroExecution wf
          (source.incidence.toyCutStateSelection S stateMap {m, n})
          [source.incidence.toyCutStateSelection S stateMap {m}]).1 =
          [(source.incidence.section15NonprimitiveInnerReadOutput S stateMap wf
            {m, n} m d reader).1, second] ∧
        second.incidence.PieceIsTwo Finset.univ Finset.univ := by
  rcases source.section15CombinedCell_every_current_A sourceWF allC full orientation profile
    notPrimitive d epsilon inside shape with good | ⟨edge, carrier, alternative, close⟩
  · exact Or.inl good
  · subst A
    have parent : source.incidence.Parent (orientation.parentAtom edge)
        (orientation.childAtom edge) :=
      (orientation.parent_iff_exists_bondEdge _ _).mpr ⟨edge, rfl, rfl⟩
    exact Or.inr (source.incidence.section15_nonprimitive_actual_near_good
      sourceWF.linePathWellFormed sourceWF.parentAcyclic allC
      sourceWF.atomsHaveTwoTopPorts sourceWF.atomsHaveTwoBottomPorts _ ordered trace positive
      prior wf stateMap reader hReader (inside (by simp)) (inside (by simp)) parent
      alternative shape close)

end
end Boltzmann.Molecule.MoleculeData
