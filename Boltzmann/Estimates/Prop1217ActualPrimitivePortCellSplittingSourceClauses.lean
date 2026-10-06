module

public import Boltzmann.Estimates.Prop1217ActualRefinementChargeSurvival
public import Boltzmann.Estimates.Prop1217ActualFarProfileSplitting
public import Boltzmann.Molecule.ActualSplittingOperationTree
public import Boltzmann.Estimates.Prop1217ActualPrimitivePortCellSplitting

/-!
# Measurable fixed-port cells for the actual final ThirtyThreeA components

Each actual ThirtyThreeA shape supplies its two unique fixed ports before
the physical state is read. At each component position the profile records
only whether their position distance and velocity distance are at least the
original near threshold. Non-ThirtyThreeA positions contribute no flags.

On a whole profile cell any remaining bad ThirtyThreeA has the same two
ports uniformly near in position and velocity, and its two atoms lie in
the same layer. This inference uses the actual profile, not the negation
of a uniform far condition on an arbitrary support. The profile has at most
4^atoms cases, proved from Sound and the actual component list.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical MeasureTheory Boltzmann.Molecule Boltzmann.Molecule.RawIncidence

noncomputable section
attribute [local instance] Classical.propDecidable Classical.decEq

private structure FixedPairPorts {M : RawIncidence} (X : M.CutComponent) where
  first : M.Atom
  second : M.Atom
  different : first ≠ second
  atoms : X.atoms = {first, second}
  firstPort : M.Port
  secondPort : M.Port
  firstFixed : X.IsFixedPort firstPort
  firstOwner : M.portAtom firstPort = first
  secondFixed : X.IsFixedPort secondPort
  secondOwner : M.portAtom secondPort = second
  firstUnique : ∀ p : M.Port, X.IsFixedPort p → M.portAtom p = first → p = firstPort
  secondUnique : ∀ p : M.Port, X.IsFixedPort p → M.portAtom p = second → p = secondPort

private theorem fixed_pair_exists {data : MoleculeData} (wf : data.WellFormed)
    (X : data.incidence.CutComponent) (shape : X.IsThirtyThreeA) :
    Nonempty (FixedPairPorts X) := by
  obtain ⟨n, n', different, atoms, _bond, firstDegree, secondDegree⟩ := shape.1
  have fixed (a : data.incidence.Atom) (degree : X.degree a = 3)
      (inside : a ∈ X.atoms) :
      ∃ e : data.incidence.Port, X.IsFixedPort e ∧ data.incidence.portAtom e = a ∧
        ∀ p : data.incidence.Port, X.IsFixedPort p → data.incidence.portAtom p = a → p = e := by
    have sum := CutComponent.card_fixedPortsAt_add_degree data.incidence
      wf.atomsHaveTwoTopPorts wf.atomsHaveTwoBottomPorts X a
    have one : (X.fixedPortsAt a).card = 1 := by omega
    obtain ⟨e, ports⟩ := Finset.card_eq_one.mp one
    have member : e ∈ X.fixedPortsAt a := by rw [ports]; simp
    obtain ⟨atAtom, portForm⟩ := Finset.mem_filter.mp member
    have owner := (data.incidence.mem_portsAtAtom _ _).mp atAtom
    refine ⟨e, ⟨owner ▸ inside, portForm⟩, owner, ?_⟩
    intro p pFixed pOwner
    apply Finset.mem_singleton.mp
    rw [← ports]
    exact Finset.mem_filter.mpr
      ⟨(data.incidence.mem_portsAtAtom _ _).mpr pOwner, pFixed.2⟩
  obtain ⟨e, firstFixed, firstOwner, firstUnique⟩ :=
    fixed n firstDegree (by rw [atoms]; simp)
  obtain ⟨e', secondFixed, secondOwner, secondUnique⟩ :=
    fixed n' secondDegree (by rw [atoms]; simp)
  exact ⟨⟨n, n', different, atoms, e, e', firstFixed, firstOwner,
    secondFixed, secondOwner, firstUnique, secondUnique⟩⟩

private def fixedPair {data : MoleculeData} (wf : data.WellFormed)
    (X : data.incidence.CutComponent) (shape : X.IsThirtyThreeA) : FixedPairPorts X :=
  Classical.choice (fixed_pair_exists wf X shape)

private def farTest (data : MoleculeData) (wf : data.WellFormed)
    (mol : data.incidence.CutMolecule) (d : ℕ) (epsilon : ℝ)
    (flag : Fin mol.length × Fin 2) (z : Definition94Variables d data.incidence) : Prop :=
  if shape : (mol[flag.1.val]).IsThirtyThreeA then
    let ports := fixedPair wf (mol[flag.1.val]) shape
    if flag.2.val = 0 then
      nearThreshold d epsilon ≤
        dist (z.1 (data.incidence.portEdge ports.firstPort)).1
          (z.1 (data.incidence.portEdge ports.secondPort)).1
    else
      nearThreshold d epsilon ≤
        dist (z.1 (data.incidence.portEdge ports.firstPort)).2
          (z.1 (data.incidence.portEdge ports.secondPort)).2
  else False

private def portProfile (data : MoleculeData) (wf : data.WellFormed)
    (mol : data.incidence.CutMolecule) (d : ℕ) (epsilon : ℝ)
    (z : Definition94Variables d data.incidence) : Finset (Fin mol.length × Fin 2) :=
  Finset.univ.filter fun flag => farTest data wf mol d epsilon flag z

private theorem far_test_measurable (data : MoleculeData) (wf : data.WellFormed)
    (mol : data.incidence.CutMolecule) (d : ℕ) (epsilon : ℝ)
    (flag : Fin mol.length × Fin 2) :
    MeasurableSet {z : Definition94Variables d data.incidence |
      farTest data wf mol d epsilon flag z} := by
  have phase (e : data.incidence.Edge) :
      Measurable (fun z : Definition94Variables d data.incidence => z.1 e) :=
    (measurable_pi_apply e).comp measurable_fst
  by_cases shape : (mol[flag.1.val]).IsThirtyThreeA
  · let ports := fixedPair wf (mol[flag.1.val]) shape
    by_cases position : flag.2.val = 0
    · have measurable : MeasurableSet {z : Definition94Variables d data.incidence |
          nearThreshold d epsilon ≤
            dist (z.1 (data.incidence.portEdge ports.firstPort)).1
              (z.1 (data.incidence.portEdge ports.secondPort)).1} :=
        measurableSet_le measurable_const
        ((phase (data.incidence.portEdge ports.firstPort)).fst.dist
          (phase (data.incidence.portEdge ports.secondPort)).fst)
      simpa only [farTest, dite_eq_left shape, ite_eq_left position, ports] using measurable
    · have measurable : MeasurableSet {z : Definition94Variables d data.incidence |
          nearThreshold d epsilon ≤
            dist (z.1 (data.incidence.portEdge ports.firstPort)).2
              (z.1 (data.incidence.portEdge ports.secondPort)).2} :=
        measurableSet_le measurable_const
        ((phase (data.incidence.portEdge ports.firstPort)).snd.dist
          (phase (data.incidence.portEdge ports.secondPort)).snd)
      simpa only [farTest, dite_eq_left shape, ite_eq_right position, ports] using measurable
  · simpa only [farTest, dite_eq_right shape, Set.ofPred_false] using
      (MeasurableSet.empty : MeasurableSet (∅ : Set (Definition94Variables d data.incidence)))

private theorem profile_cell_measurable (data : MoleculeData) (wf : data.WellFormed)
    (mol : data.incidence.CutMolecule) (d : ℕ) (epsilon : ℝ)
    (selected : Finset (Fin mol.length × Fin 2)) :
    MeasurableSet {z : Definition94Variables d data.incidence |
      portProfile data wf mol d epsilon z = selected} := by
  have description : {z : Definition94Variables d data.incidence |
      portProfile data wf mol d epsilon z = selected} =
      ⋂ flag : Fin mol.length × Fin 2,
        {z | flag ∈ selected ↔ farTest data wf mol d epsilon flag z} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Finset.ext_iff, portProfile,
      Finset.mem_filter, Finset.mem_univ, true_and]
    exact forall_congr' (fun _ => iff_comm)
  rw [description]
  apply MeasurableSet.iInter
  intro flag
  have measurable := far_test_measurable data wf mol d epsilon flag
  by_cases member : flag ∈ selected
  · simpa only [member, true_iff] using measurable
  · simp only [member, false_iff]
    exact measurable.compl





private theorem sound_length_bound {M : RawIncidence} (mol : M.CutMolecule) (sound : mol.Sound) :
    mol.length ≤ Fintype.card M.Atom := by
  have inhabited : ∀ i : Fin mol.length, (mol[i.val]).atoms.Nonempty :=
    fun i => sound.nonempty _ (List.getElem_mem i.isLt)
  let pick : Fin mol.length → M.Atom := fun i => (inhabited i).choose
  have chosen (i : Fin mol.length) : pick i ∈ (mol[i.val]).atoms := (inhabited i).choose_spec
  have injective : Function.Injective pick := by
    intro i j same
    by_contra different
    have apart := sound.disjoint i.val j.val (fun h => different (Fin.ext h))
      (mol[i.val]) (mol[j.val]) (List.getElem?_eq_getElem i.isLt)
        (List.getElem?_eq_getElem j.isLt)
    exact Finset.disjoint_left.mp apart (chosen i) (same ▸ chosen j)
  simpa only [Fintype.card_fin] using Fintype.card_le_of_injective pick injective



private theorem old_good_restrict {M : RawIncidence} {d : ℕ} {ctx : GoodnessContext d M}
    {R : Set (Definition94Variables d M)} (subset : R ⊆ ctx.restriction)
    {earlier : M.CutMolecule} {Y : M.CutComponent} (good : ctx.IsGood earlier Y) :
    ({ ctx with restriction := R } : GoodnessContext d M).IsGood earlier Y := by
  rcases good with h | h | h | h | h
  · apply Or.inl
    obtain ⟨shape, n, atoms, e1, fixed, owner, cases⟩ := h
    refine ⟨shape, n, atoms, e1, fixed, owner, ?_⟩
    rcases cases with ⟨n', p, prior, time | rest⟩ | ⟨ei, ej, ends, velocity | position | linked⟩
    · exact Or.inl ⟨n', p, prior, Or.inl (fun z hz => time z (subset hz))⟩
    · obtain ⟨e, free, atN, serial, position | linked⟩ := rest
      · exact Or.inl ⟨n', p, prior, Or.inr ⟨e, free, atN, serial,
          Or.inl (fun z hz => position z (subset hz))⟩⟩
      · exact Or.inl ⟨n', p, prior, Or.inr ⟨e, free, atN, serial, Or.inr linked⟩⟩
    · exact Or.inr ⟨ei, ej, ends, Or.inl (fun z hz => velocity z (subset hz))⟩
    · exact Or.inr ⟨ei, ej, ends, Or.inr (Or.inl (fun z hz => position z (subset hz)))⟩
    · exact Or.inr ⟨ei, ej, ends, Or.inr (Or.inr linked)⟩
  · apply Or.inr ∘ Or.inl
    obtain ⟨shape, n, n', diff, atoms, e, e', fixed, owner, fixed', owner', cases⟩ := h
    refine ⟨shape, n, n', diff, atoms, e, e', fixed, owner, fixed', owner', ?_⟩
    rcases cases with position | velocity | time | layers
    · exact Or.inl (fun z hz => position z (subset hz))
    · exact Or.inr (Or.inl (fun z hz => velocity z (subset hz)))
    · exact Or.inr (Or.inr (Or.inl (fun z hz => time z (subset hz))))
    · exact Or.inr (Or.inr (Or.inr layers))
  · apply Or.inr ∘ Or.inr ∘ Or.inl
    obtain ⟨shape, n, n', diff, atoms, kind, kind', ⟨a, member, ei, ej, ends, velocity⟩, time⟩ := h
    exact ⟨shape, n, n', diff, atoms, kind, kind',
      ⟨a, member, ei, ej, ends, fun z hz => velocity z (subset hz)⟩,
      fun z hz => time z (subset hz)⟩
  · apply Or.inr ∘ Or.inr ∘ Or.inr ∘ Or.inl
    obtain ⟨shape, n, n', diff, atoms, e, e', free, owner, free', owner', becomes, position, velocity⟩ := h
    exact ⟨shape, n, n', diff, atoms, e, e', free, owner, free', owner', becomes,
      (fun z hz => position z (subset hz)), fun z hz => velocity z (subset hz)⟩
  · apply Or.inr ∘ Or.inr ∘ Or.inr ∘ Or.inr
    obtain ⟨shape, n, atoms, cases⟩ := h
    refine ⟨shape, n, atoms, ?_⟩
    rcases cases with ⟨n', p, prior, e, free, owner, position | linked⟩ |
      ⟨ei, ej, ends, velocity | position | linked⟩
    · exact Or.inl ⟨n', p, prior, e, free, owner, Or.inl (fun z hz => position z (subset hz))⟩
    · exact Or.inl ⟨n', p, prior, e, free, owner, Or.inr linked⟩
    · exact Or.inr ⟨ei, ej, ends, Or.inl (fun z hz => velocity z (subset hz))⟩
    · exact Or.inr ⟨ei, ej, ends, Or.inr (Or.inl (fun z hz => position z (subset hz)))⟩
    · exact Or.inr ⟨ei, ej, ends, Or.inr (Or.inr linked)⟩




private theorem actual_time_cell_measurable (d : ℕ) (M : RawIncidence)
    (epsilon : ℝ) (n n' : M.Atom) (j : Fin 2) :
    MeasurableSet (timeCases d M epsilon n n' j) := by
  have clocks : Measurable (fun z : Definition94Variables d M => |z.2 n - z.2 n'|) :=
    (((measurable_pi_apply n).comp measurable_snd).sub
      ((measurable_pi_apply n').comp measurable_snd)).abs
  obtain ⟨j, bound⟩ := j
  rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
  · exact measurableSet_le measurable_const clocks
  · exact measurableSet_lt clocks measurable_const


/-- The two actual fixed ports of a ThirtyThreeA component are supplied
before any support point. This reads the same fixed-pair witness used by the
primitive port classifier; it does not select a profile or execute a cut. -/
theorem q1217_actual_thirtyThreeA_fixed_pair_ports {data : MoleculeData}
    (wf : data.WellFormed) (X : data.incidence.CutComponent)
    (shape : X.IsThirtyThreeA) :
    ∃ first second : data.incidence.Atom, first ≠ second ∧ X.atoms = {first, second} ∧
      ∃ firstPort secondPort : data.incidence.Port,
        X.IsFixedPort firstPort ∧ data.incidence.portAtom firstPort = first ∧
        X.IsFixedPort secondPort ∧ data.incidence.portAtom secondPort = second ∧
        (∀ p : data.incidence.Port, X.IsFixedPort p →
          data.incidence.portAtom p = first → p = firstPort) ∧
        (∀ p : data.incidence.Port, X.IsFixedPort p →
          data.incidence.portAtom p = second → p = secondPort) := by
  obtain ⟨ports⟩ := fixed_pair_exists wf X shape
  exact ⟨ports.first, ports.second, ports.different, ports.atoms,
    ports.firstPort, ports.secondPort, ports.firstFixed, ports.firstOwner,
    ports.secondFixed, ports.secondOwner, ports.firstUnique, ports.secondUnique⟩

end
end Boltzmann.HardSphere
