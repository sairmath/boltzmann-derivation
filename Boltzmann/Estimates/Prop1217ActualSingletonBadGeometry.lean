module

public import Boltzmann.Estimates.Prop1217ActualRefinedBadPairFamily

/-!
# Actual singleton bad33A geometry

The original pointwise consumer uses the same physical D and its singleton
support. Each branch restricts that singleton. For a genuinely bad33A the
branch contains this same point, and the unique fixed port at each atom
produces near position, near velocity and equal-layer witnesses. This is
not the invalid inference from not-uniform-far to uniform-near on an
arbitrary support; the singleton identity is proved from the actual run.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere
open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence

private theorem restriction_subset {M : RawIncidence} {V : Type} :
    ∀ {tree : OperationTree M V} (branch : tree.Branch) (s : OperationTree.State M V),
      (branch.run s).restriction ⊆ s.restriction
  | _, .leaf, _ => Set.Subset.refl _
  | _, .cut branch, s => restriction_subset branch ⟨_, s.restriction⟩
  | .split _ cells _, .split j branch, s =>
      (restriction_subset branch ⟨s.molecule, s.restriction ∩ cells j⟩).trans Set.inter_subset_left

/-- Produce the actual fixed-port geometric witnesses for a bad33A in the
same pointwise physical history. No source pair budget, target near bound,
fixed-port witness or target layer equality is assumed. -/
theorem q1217_actual_singleton_bad33A_geometry
    {data : MoleculeData} (wf : data.WellFormed) {d : ℕ}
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
    point ∈ output.restriction ∧
    ∃ n n', n ≠ n' ∧ X.atoms = {n, n'} ∧
      ∃ e e' : data.incidence.Port,
        X.IsFixedPort e ∧ data.incidence.portAtom e = n ∧
        X.IsFixedPort e' ∧ data.incidence.portAtom e' = n' ∧
        ctx.layers.atomLayer n = ctx.layers.atomLayer n' ∧
        ctx.PositionsNear (data.incidence.portEdge e) (data.incidence.portEdge e') ∧
        ctx.VelocitiesNearWeak (data.incidence.portEdge e) (data.incidence.portEdge e') ∧
        ctx.TimesNear n n' := by
  intro point output ctx bad
  have singleton : ∀ z ∈ output.restriction, z = point := by
    intro z member
    exact Set.mem_singleton_iff.mp (restriction_subset branch _ member)
  obtain ⟨n, n', different, atoms, _bond, degree, degree'⟩ := shape.1
  have fixed (a : data.incidence.Atom) (three : X.degree a = 3) :
      ∃ e : data.incidence.Port, data.incidence.portAtom e = a ∧
        X.portForm e = .nonemptyEnd .fixed := by
    have four := CutComponent.card_fixedPortsAt_add_degree data.incidence
      wf.atomsHaveTwoTopPorts wf.atomsHaveTwoBottomPorts X a
    have positive : 0 < (X.fixedPortsAt a).card := by omega
    obtain ⟨e, member⟩ := Finset.card_pos.mp positive
    obtain ⟨atAtom, port⟩ := Finset.mem_filter.mp member
    exact ⟨e, (data.incidence.mem_portsAtAtom _ _).mp atAtom, port⟩
  obtain ⟨e, owner, fixedE⟩ := fixed n degree
  obtain ⟨e', owner', fixedE'⟩ := fixed n' degree'
  have fixedPort : X.IsFixedPort e := ⟨by rw [owner, atoms]; simp, fixedE⟩
  have fixedPort' : X.IsFixedPort e' := ⟨by rw [owner', atoms]; simp, fixedE'⟩
  have goodOf : (ctx.PositionsFar (data.incidence.portEdge e) (data.incidence.portEdge e') ∨
      ctx.VelocitiesFarStrong (data.incidence.portEdge e) (data.incidence.portEdge e') ∨
      ctx.TimesFar n n' ∨ ctx.layers.atomLayer n ≠ ctx.layers.atomLayer n') → False := by
    intro far
    apply bad
    exact Or.inl (Or.inr (Or.inl ⟨shape, n, n', different, atoms,
      e, e', fixedPort, owner, fixedPort', owner', far⟩))
  have present : point ∈ output.restriction := by
    by_contra absent
    exact goodOf (Or.inl (fun z member => (absent ((singleton z member) ▸ member)).elim))
  have layers : ctx.layers.atomLayer n = ctx.layers.atomLayer n' := by
    by_contra unequal
    exact goodOf (Or.inr (Or.inr (Or.inr unequal)))
  have position : ctx.PositionsNear (data.incidence.portEdge e) (data.incidence.portEdge e') := by
    intro z member
    by_contra far
    apply goodOf
    left
    intro z' member'
    have same : z' = z := (singleton z' member').trans (singleton z member).symm
    rw [same]
    exact (lt_of_not_ge far).le
  have velocity : ctx.VelocitiesNearWeak (data.incidence.portEdge e) (data.incidence.portEdge e') := by
    intro z member
    by_contra far
    apply goodOf
    right; left
    intro z' member'
    have same : z' = z := (singleton z' member').trans (singleton z member).symm
    rw [same]
    exact (lt_of_not_ge far).le
  have time : ctx.TimesNear n n' := by
    intro z member
    by_contra far
    apply goodOf
    right; right; left
    intro z' member'
    have same : z' = z := (singleton z' member').trans (singleton z member).symm
    rw [same]
    exact (lt_of_not_ge far).le
  exact ⟨present, n, n', different, atoms, e, e', fixedPort, owner, fixedPort', owner',
    layers, position, velocity, time⟩

end Boltzmann.HardSphere
