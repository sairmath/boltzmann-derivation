module

public import Boltzmann.Molecule.ActualNoBondCycleExtraction
public import Boltzmann.Molecule.AllLineAtomPrefixTraversal
public import Boltzmann.Molecule.Cutting.ToyCutOutputGraph
public import Boltzmann.Molecule.Cutting.ToyCutEmptyOutputs

/-!
# The actual split-line deletion output is a forest

Paper page 93, Proposition 9.8, Part 3. The retained atoms are `selected`;
the deleted C atoms may be specified by taking its complement. The existing
free cut output rebuilds particle lines as actual serial components and
already derives complete molecule well-formedness for arbitrary selections.
It also retains every original empty end exactly once. No line-path
certificate for the unsplit all-line prefix is used here.

The existing genuine-layer-cycle extraction gives a forest on the raw
retained incidence. We transport all THREE forest clauses to the split
output. In particular, original edge identities inject on one cut side,
so two different parallel bonds cannot disappear in a simple-graph map.
The raw prefix is used only for its atom/bond carriers, never for a target
well-formedness or source-measure assertion.

-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualSplitDeletionForest

open MoleculeData

noncomputable section

attribute [local instance] Classical.propDecidable

/-- On a fixed actual output side, decoding preserves every edge identity,
including original empty edges. Only the other side can contain a second
copy of an original crossing bond. -/
theorem edgeOriginal_injective
    (data : MoleculeData) (hdata : data.WellFormed)
    (selected : Finset data.incidence.Atom) (side : Bool) :
    Function.Injective (data.toyCutOutputEdgeOriginal hdata selected side) := by
  let copies := data.incidence.toyCutOutputEdgeEquiv selected
    (data.toyCutLayers hdata selected) (data.toyCutLinks hdata selected)
    (data.toyCutData_wellFormed hdata selected) side
  intro first second equal
  apply copies.injective
  apply Subtype.ext
  apply (data.incidence.toyCutEdgeEquiv selected).injective
  apply Subtype.ext
  apply Prod.ext
  · exact equal
  · exact (copies first).2.trans (copies second).2.symm

private theorem edgeAt_original
    (data : MoleculeData) (hdata : data.WellFormed)
    (selected : Finset data.incidence.Atom) (side : Bool)
    (atom : (data.toyCutOutput hdata selected side).incidence.Atom)
    (localSide : Side)
    (edge : (data.toyCutOutput hdata selected side).incidence.Edge)
    (incident : (data.toyCutOutput hdata selected side).incidence.EdgeAtAtomOnSide
      atom localSide edge) :
    data.incidence.EdgeAtAtomOnSide
      (data.toyCutOutputAtoms hdata selected side atom).1 localSide
      (data.toyCutOutputEdgeOriginal hdata selected side edge) := by
  obtain ⟨port, atAtom, atSide, atEdge⟩ :=
    ((data.toyCutOutput hdata selected side).incidence.edgeAtAtomOnSide_iff
      atom localSide edge).mp incident
  have read := data.toyCutOutput_port_incidence hdata selected side port
  refine (data.incidence.edgeAtAtomOnSide_iff _ _ _).mpr
    ⟨(data.toyCutOutputPorts hdata selected side port).1, ?_, ?_, ?_⟩
  · exact read.1.symm.trans
      (congrArg (fun a => (data.toyCutOutputAtoms hdata selected side a).1) atAtom)
  · exact read.2.1.symm.trans atSide
  · exact read.2.2.symm.trans
      (congrArg (data.toyCutOutputEdgeOriginal hdata selected side) atEdge)

private theorem bondBetween_original
    (data : MoleculeData) (hdata : data.WellFormed)
    (selected : Finset data.incidence.Atom) (side : Bool)
    (edge : (data.toyCutOutput hdata selected side).incidence.Edge)
    (first second : (data.toyCutOutput hdata selected side).incidence.Atom)
    (between : (data.toyCutOutput hdata selected side).incidence.BondBetween
      edge first second) :
    data.incidence.BondBetween
      (data.toyCutOutputEdgeOriginal hdata selected side edge)
      (data.toyCutOutputAtoms hdata selected side first).1
      (data.toyCutOutputAtoms hdata selected side second).1 := by
  rcases between with forward | backward
  · exact Or.inl (data.incidence.parentVia_of_edgeAtAtomOnSide
      hdata.linePathWellFormed
      (edgeAt_original data hdata selected side _ _ _ forward.2.1)
      (edgeAt_original data hdata selected side _ _ _ forward.2.2))
  · exact Or.inr (data.incidence.parentVia_of_edgeAtAtomOnSide
      hdata.linePathWellFormed
      (edgeAt_original data hdata selected side _ _ _ backward.2.1)
      (edgeAt_original data hdata selected side _ _ _ backward.2.2))

/-- Absence of a genuine original cycle on the selected layer gives the
actual standalone split-line output BOTH its derived well-formedness and
its complete multigraph forest property. No target regularity, no-parallel,
connectivity, or nonempty-edge assumption is supplied. -/
theorem wellFormed_and_noBondCycle
    (data : MoleculeData) (hdata : data.WellFormed)
    (layer : AtomLayer data.layers.bounds) (selected : AtomSubmolecule data)
    (singleLayer : ∀ atom ∈ selected, data.layers.atomLayer atom = layer)
    (noCycle : ∀ cycle : data.ExactLayerBondCycle layer,
      ¬ cycle.atomSet data ⊆ selected) :
    (data.toyCutOutput hdata selected true).WellFormed ∧
      (data.toyCutOutput hdata selected true).incidence.NoBondCycle := by
  classical
  let N := (data.toyCutOutput hdata selected true).incidence
  let R := data.allLineAtomPrefixRawIncidence selected
  let atoms : N.Atom → RetainedSubmoleculeAtom data selected := fun atom =>
    ⟨(data.toyCutOutputAtoms hdata selected true atom).1,
      of_decide_eq_true (data.toyCutOutputAtoms hdata selected true atom).2⟩
  let names := data.allLineAtomPrefixAtomEquivIdentity selected
  let atomMap : N.Atom → R.Atom := fun atom => names (atoms atom)
  have atomMapInjective : Function.Injective atomMap := by
    intro first second equal
    have same := congrArg Subtype.val (names.injective equal)
    exact (data.toyCutOutputAtoms hdata selected true).injective (Subtype.ext same)
  have rawForest : R.NoBondCycle :=
    ActualNoBondCycleExtraction.noBondCycle_of_no_exactLayerBondCycle
      data hdata layer selected singleLayer noCycle
  have liftBond (edge : N.Edge) (first second : N.Atom)
      (between : N.BondBetween edge first second) :
      ∃ retained : RetainedSubmoleculeEdge data selected,
        retained.1 = data.toyCutOutputEdgeOriginal hdata selected true edge ∧
          R.BondBetween
            (data.allLineAtomPrefixEdgeEquivIdentity selected (.inl retained))
            (atomMap first) (atomMap second) := by
    have original := bondBetween_original data hdata selected true edge first second between
    have meets : EdgeMeetsAtomSubmolecule data selected
        (data.toyCutOutputEdgeOriginal hdata selected true edge) := by
      rcases original with forward | backward
      · obtain ⟨port, atAtom, _atSide, atEdge⟩ :=
          (data.incidence.edgeAtAtomOnSide_iff _ _ _).mp forward.2.1
        exact ⟨port, atEdge, by rw [atAtom]; exact (atoms first).2⟩
      · obtain ⟨port, atAtom, _atSide, atEdge⟩ :=
          (data.incidence.edgeAtAtomOnSide_iff _ _ _).mp backward.2.1
        exact ⟨port, atEdge, by rw [atAtom]; exact (atoms second).2⟩
    let retained : RetainedSubmoleculeEdge data selected :=
      ⟨data.toyCutOutputEdgeOriginal hdata selected true edge, meets⟩
    refine ⟨retained, rfl, ?_⟩
    rcases original with forward | backward
    · exact Or.inl (data.allLineAtomPrefixRawIncidence_parentVia_of_original
        hdata selected retained (atoms first) (atoms second) forward)
    · exact Or.inr (data.allLineAtomPrefixRawIncidence_parentVia_of_original
        hdata selected retained (atoms second) (atoms first) backward)
  let graphMap : N.bondGraph →g R.bondGraph := {
    toFun := atomMap
    map_rel' := by
      intro first second adjacent
      obtain ⟨different, edge, between⟩ := (N.bondGraph_adj_iff _ _).mp adjacent
      obtain ⟨retained, _decode, lifted⟩ := liftBond edge first second between
      exact (R.bondGraph_adj_iff _ _).mpr
        ⟨fun equal => different (atomMapInjective equal),
          data.allLineAtomPrefixEdgeEquivIdentity selected (.inl retained), lifted⟩ }
  refine ⟨data.toyCutOutput_wellFormed hdata selected true, ?_, ?_, ?_⟩
  · intro start walk isCycle
    exact rawForest.1 (v := atomMap start) (walk.map graphMap)
      (isCycle.map atomMapInjective)
  · intro edge atom loop
    obtain ⟨retained, _decode, lifted⟩ := liftBond edge atom atom loop
    exact rawForest.2.1
      (data.allLineAtomPrefixEdgeEquivIdentity selected (.inl retained)) (atomMap atom) lifted
  · intro edge other first second firstBond secondBond
    obtain ⟨retained, firstDecode, firstLift⟩ := liftBond edge first second firstBond
    obtain ⟨retained', secondDecode, secondLift⟩ := liftBond other first second secondBond
    have sameNames := rawForest.2.2
      (data.allLineAtomPrefixEdgeEquivIdentity selected (.inl retained))
      (data.allLineAtomPrefixEdgeEquivIdentity selected (.inl retained'))
      (atomMap first) (atomMap second) firstLift secondLift
    have sameEdges := congrArg Subtype.val
      (Sum.inl.inj ((data.allLineAtomPrefixEdgeEquivIdentity selected).injective sameNames))
    exact edgeOriginal_injective data hdata selected true
      (firstDecode.symm.trans (sameEdges.trans secondDecode))

end

end Boltzmann.Molecule.ActualSplitDeletionForest
