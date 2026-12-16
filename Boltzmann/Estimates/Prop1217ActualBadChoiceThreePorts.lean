module

public import Boltzmann.Estimates.Prop1217ActualPairRestoration
public import Boltzmann.Molecule.Cutting.Prop125Choice3

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere
open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence

/-- A real final bad33A supplies exactly the restored port evidence
consumed by Choice3, on the same original physical singleton. -/
theorem q1217_actual_bad33A_choice_three_ports
    {data : MoleculeData} (wf : data.WellFormed) (full : data.incidence.IsFull)
    (noTwo : data.incidence.NoTwoOvSegments) {d : ℕ}
    (D : data.incidence.SplittingData d) (gain : InitialGainSet data)
    (T : data.incidence.proposition1217Tally)
    (history : OperationTree data.incidence (Definition94Variables d data.incidence))
    (branch : history.Branch) (i : ℕ) (X : data.incidence.CutComponent)
    (shape : X.IsThirtyThreeA) :
    let point : Definition94Variables d data.incidence := ((fun e => (D.x e, D.v e)), D.t)
    let output := branch.run ⟨q1217TallyComponents T, {point}⟩
    let ctx : GoodnessContext d data.incidence := ⟨D.eps, output.restriction, data.links, data.layers⟩
    ¬ InitialGainGoodness.Component.IsGood gain ctx (output.molecule.take i) X →
    ∃ n n', n ≠ n' ∧ X.atoms = {n, n'} ∧
      (GoodnessContext.mk D.eps {point} data.links data.layers : GoodnessContext d data.incidence).ChoiceThreePortPair n n' := by
  intro point output ctx bad
  obtain ⟨present, n, n', different, atoms, e, e', fixed, owner, fixed', owner',
    _layers, nearX, _nearV, _nearT⟩ :=
      q1217_actual_singleton_bad33A_geometry wf D gain T history branch i X shape bad
  have bond : X.BondBetween n n' := by
    obtain ⟨a, b, distinct, carrier, bond, _first, _second⟩ := shape.1
    rcases pair_eq_cases distinct (carrier.symm.trans atoms) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact bond
    · obtain ⟨p, q, hp, hq, bp, bq, seesP, seesQ⟩ := bond
      exact ⟨q, p, hq, hp, bq, bp, seesQ, seesP⟩
  obtain ⟨four, free, regular⟩ := q1217_actual_pair_restores_fixed_ports wf.linePathWellFormed
    full noTwo wf.atomsHaveTwoTopPorts wf.atomsHaveTwoBottomPorts different atoms bond
  refine ⟨n, n', different, atoms, different, e, e', owner, owner', four,
    free e fixed, free e' fixed', regular e fixed, regular e' fixed', ?_⟩
  intro z member
  have same : z = point := Set.mem_singleton_iff.mp member
  subst z
  exact nearX point present

end Boltzmann.HardSphere
