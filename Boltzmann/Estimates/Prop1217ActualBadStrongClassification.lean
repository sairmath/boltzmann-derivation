module

public import Boltzmann.Estimates.Prop1217ActualPairAfterFixing
public import Boltzmann.Molecule.Cutting.GainBranches

/-!
# Actual bad33A produces the original strong-degeneracy predicate

This consumes the same singleton physical input and the actual branch
restriction. The free ports and erased-atom after-fixing shape are proved,
not supplied as strong-degeneracy premises. The result is the original
GainBranches.definition124 predicate, used by Proposition12.5.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere
open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence

/-- A final bad33A at the same physical point is a strongly degenerate
pair in its ambient physical molecule, with the original Definition12.4
free-port and after-fixing clauses. This does not assert primitivity or
transport the pair across a deletion prefix. -/
theorem q1217_actual_bad33A_strongly_degenerate
    {data : MoleculeData} (wf : data.WellFormed)
    (regular : data.incidence.IsRegular) (full : data.incidence.IsFull)
    (noTwo : data.incidence.NoTwoOvSegments) {d : ℕ}
    (D : data.incidence.SplittingData d) (gain : InitialGainSet data)
    (T : data.incidence.proposition1217Tally)
    (history : OperationTree data.incidence (Definition94Variables d data.incidence))
    (branch : history.Branch) (i : ℕ) (X : data.incidence.CutComponent)
    (shape : X.IsThirtyThreeA) :
    let point : Definition94Variables d data.incidence := ((fun e => (D.x e, D.v e)), D.t)
    let output := branch.run ⟨q1217TallyComponents T, {point}⟩
    let ctx : GoodnessContext d data.incidence :=
      ⟨D.eps, output.restriction, data.links, data.layers⟩
    ¬ InitialGainGoodness.Component.IsGood gain ctx (output.molecule.take i) X →
    ∃ n n', n ≠ n' ∧ X.atoms = {n, n'} ∧
      data.incidence.definition124IsStronglyDegenerate data.layers D n n' := by
  intro point output ctx bad
  obtain ⟨present, n, n', different, atoms, e, e', fixed, owner, fixed', owner',
    layers, nearX, nearV, _nearT⟩ :=
      q1217_actual_singleton_bad33A_geometry wf D gain T history branch i X shape bad
  let M := data.incidence
  have pairShape : X.BondBetween n n' ∧ X.degree n = 3 ∧ X.degree n' = 3 := by
    obtain ⟨a, b, distinct, carrier, bond, first, second⟩ := shape.1
    rcases pair_eq_cases distinct (carrier.symm.trans atoms) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨bond, first, second⟩
    · obtain ⟨p, q, hp, hq, bp, bq, seesP, seesQ⟩ := bond
      exact ⟨⟨q, p, hq, hp, bq, bp, seesQ, seesP⟩, second, first⟩
  have bondReverse : X.BondBetween n' n := by
    obtain ⟨p, q, hp, hq, bp, bq, seesP, seesQ⟩ := pairShape.1
    exact ⟨q, p, hq, hp, bq, bp, seesQ, seesP⟩
  have adjacent : M.OvAdjacent n n' := by
    obtain ⟨p, _q, atN, _atN', _bp, _bq, sees, _⟩ := pairShape.1
    cases side : M.portSide p with
    | bottom => exact Or.inl (atN ▸ M.ovParent_of_seesAtom_bottom side sees)
    | top => exact Or.inr (atN ▸ M.ovParent_of_seesAtom_top side sees)
  have restored := q1217_actual_pair_restores_fixed_ports wf.linePathWellFormed full noTwo
    wf.atomsHaveTwoTopPorts wf.atomsHaveTwoBottomPorts different atoms pairShape.1
  have rawFree (p : M.Port) (oldFixed : X.IsFixedPort p) :
      M.piecePortForm M.atomFinset {n, n'} p = .nonemptyEnd .free := by
    have newFree := (restored.2.1 p oldFixed).2
    have form := CutComponent.piece_remainderOf_portForm M wf.linePathWellFormed
      wf.parentAcyclic regular Finset.univ {n, n'} (p := p) (atoms ▸ oldFixed.1)
    exact form.symm.trans newFree
  have after : M.IsThirtyThreeAAfterFixing M.atomFinset n n' e' ∨
      M.IsThirtyThreeAAfterFixing M.atomFinset n' n e := by
    obtain ⟨a, b, distinct, carrier, two⟩ := shape.2
    rcases pair_eq_cases distinct (carrier.symm.trans atoms) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl (q1217_actual_pair_after_fixing wf.linePathWellFormed wf.parentAcyclic
        regular full noTwo wf.atomsHaveTwoTopPorts wf.atomsHaveTwoBottomPorts
        different pairShape.1 pairShape.2.2 two owner' fixed')
    · exact Or.inr (q1217_actual_pair_after_fixing wf.linePathWellFormed wf.parentAcyclic
        regular full noTwo wf.atomsHaveTwoTopPorts wf.atomsHaveTwoBottomPorts
        different.symm bondReverse pairShape.2.1 two owner fixed)
  refine ⟨n, n', different, atoms, ⟨adjacent, layers⟩, e, e',
    ⟨owner, rawFree e fixed⟩, ⟨owner', rawFree e' fixed'⟩, after, ?_, ?_⟩
  · exact nearX point present
  · exact nearV point present

end Boltzmann.HardSphere
