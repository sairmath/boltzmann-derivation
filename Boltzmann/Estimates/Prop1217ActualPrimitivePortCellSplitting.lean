module

public import Boltzmann.Estimates.Prop1217ActualRefinementChargeSurvival
public import Boltzmann.Estimates.Prop1217ActualFarProfileSplitting
public import Boltzmann.Molecule.ActualSplittingOperationTree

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

/-- The actual fixed-port position/velocity profile is a finite
Definition 8.9 splitting on the unchanged physical-state carrier. -/
def q1217ActualPrimitivePortCellSplitting (data : MoleculeData) (wf : data.WellFormed)
    (mol : data.incidence.CutMolecule) (d : ℕ) (epsilon : ℝ) :
    Splitting (Definition94Variables d data.incidence) where
  numCases := Fintype.card (Finset (Fin mol.length × Fin 2))
  subCase z := Fintype.equivFin _ (portProfile data wf mol d epsilon z)

/-- A branch keeps exactly the original support intersected with its
actual position/velocity profile cell. -/
def q1217ActualPrimitivePortCell (data : MoleculeData) (wf : data.WellFormed)
    (mol : data.incidence.CutMolecule) (d : ℕ) (epsilon : ℝ)
    (R : Set (Definition94Variables d data.incidence))
    (code : Fin (q1217ActualPrimitivePortCellSplitting data wf mol d epsilon).numCases) :
    Set (Definition94Variables d data.incidence) :=
  R ∩ {z | (q1217ActualPrimitivePortCellSplitting data wf mol d epsilon).Part code z}

theorem q1217_actual_primitive_port_cell_splitting_measurable
    (data : MoleculeData) (wf : data.WellFormed)
    (mol : data.incidence.CutMolecule) (d : ℕ) (epsilon : ℝ) :
    Measurable (q1217ActualPrimitivePortCellSplitting data wf mol d epsilon).subCase := by
  apply measurable_to_countable'
  intro code
  have cell := profile_cell_measurable data wf mol d epsilon
    ((Fintype.equivFin _).symm code)
  convert cell using 1
  ext z
  exact (Fintype.equivFin _).apply_eq_iff_eq_symm_apply

theorem q1217_actual_primitive_port_cell_subset
    (data : MoleculeData) (wf : data.WellFormed)
    (mol : data.incidence.CutMolecule) (d : ℕ) (epsilon : ℝ)
    (R : Set (Definition94Variables d data.incidence))
    (code : Fin (q1217ActualPrimitivePortCellSplitting data wf mol d epsilon).numCases) :
    q1217ActualPrimitivePortCell data wf mol d epsilon R code ⊆ R := Set.inter_subset_left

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

/-- Two flags per actual component cost at most 4^atoms. The bound is
derived from Sound's disjoint nonempty atom carriers. -/
theorem q1217_actual_primitive_port_cell_splitting_cost
    (data : MoleculeData) (wf : data.WellFormed)
    (mol : data.incidence.CutMolecule) (sound : mol.Sound) (d : ℕ) (epsilon : ℝ) :
    (q1217ActualPrimitivePortCellSplitting data wf mol d epsilon).numCases ≤
      4 ^ Fintype.card data.incidence.Atom := by
  have exactCost : (q1217ActualPrimitivePortCellSplitting data wf mol d epsilon).numCases =
      4 ^ mol.length := by
    change Fintype.card (Finset (Fin mol.length × Fin 2)) = _
    rw [Fintype.card_finset, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
      Nat.mul_comm mol.length 2, pow_mul]
    norm_num
  rw [exactCost]
  exact Nat.pow_le_pow_right (by norm_num) (sound_length_bound mol sound)

/-- A genuine bad ThirtyThreeA on a whole actual profile cell has
one fixed port at each atom, chosen before the state. Those SAME ports
are uniformly near in both physical coordinates on that cell. -/
theorem q1217_actual_primitive_port_cell_geometry
    (data : MoleculeData) (wf : data.WellFormed)
    (mol : data.incidence.CutMolecule) {d : ℕ} (epsilon : ℝ)
    (gain : InitialGainSet data) (R : Set (Definition94Variables d data.incidence))
    (code : Fin (q1217ActualPrimitivePortCellSplitting data wf mol d epsilon).numCases)
    (i : Fin mol.length) (shape : (mol[i.val]).IsThirtyThreeA) :
    let cell := q1217ActualPrimitivePortCell data wf mol d epsilon R code
    let ctx : GoodnessContext d data.incidence := ⟨epsilon, cell, data.links, data.layers⟩
    ¬ InitialGainGoodness.Component.IsGood gain ctx (mol.take i.val) (mol[i.val]) →
      cell.Nonempty ∧ ∃ n n', n ≠ n' ∧ (mol[i.val]).atoms = {n, n'} ∧
        ∃ e e' : data.incidence.Port,
          (mol[i.val]).IsFixedPort e ∧ data.incidence.portAtom e = n ∧
          (mol[i.val]).IsFixedPort e' ∧ data.incidence.portAtom e' = n' ∧
          (∀ p : data.incidence.Port, (mol[i.val]).IsFixedPort p →
            data.incidence.portAtom p = n → p = e) ∧
          (∀ p : data.incidence.Port, (mol[i.val]).IsFixedPort p →
            data.incidence.portAtom p = n' → p = e') ∧
          ctx.layers.atomLayer n = ctx.layers.atomLayer n' ∧
          ctx.PositionsNear (data.incidence.portEdge e) (data.incidence.portEdge e') ∧
          ctx.VelocitiesNearWeak (data.incidence.portEdge e) (data.incidence.portEdge e') := by
  intro cell ctx bad
  let ports := fixedPair wf (mol[i.val]) shape
  let selected := (Fintype.equivFin (Finset (Fin mol.length × Fin 2))).symm code
  let positionFlag : Fin mol.length × Fin 2 := (i, ⟨0, by norm_num⟩)
  let velocityFlag : Fin mol.length × Fin 2 := (i, ⟨1, by norm_num⟩)
  have profileSpec (flag : Fin mol.length × Fin 2)
      (z : Definition94Variables d data.incidence) (member : z ∈ cell) :
      flag ∈ selected ↔ farTest data wf mol d epsilon flag z := by
    have part := member.2
    change Fintype.equivFin _ (portProfile data wf mol d epsilon z) = code at part
    have same := (Fintype.equivFin _).apply_eq_iff_eq_symm_apply.mp part
    change portProfile data wf mol d epsilon z = selected at same
    rw [← same]
    simp only [portProfile, Finset.mem_filter, Finset.mem_univ, true_and]
  have positionRead (z : Definition94Variables d data.incidence) :
      farTest data wf mol d epsilon positionFlag z ↔
        nearThreshold d epsilon ≤ dist (z.1 (data.incidence.portEdge ports.firstPort)).1
          (z.1 (data.incidence.portEdge ports.secondPort)).1 := by
    simp only [farTest, positionFlag, dite_eq_left shape, ports, ↓reduceIte]
  have velocityRead (z : Definition94Variables d data.incidence) :
      farTest data wf mol d epsilon velocityFlag z ↔
        nearThreshold d epsilon ≤ dist (z.1 (data.incidence.portEdge ports.firstPort)).2
          (z.1 (data.incidence.portEdge ports.secondPort)).2 := by
    simp only [farTest, velocityFlag, dite_eq_left shape, ports,
      show ¬ (1 : ℕ) = 0 by omega, ↓reduceIte]
  have goodOf : (ctx.PositionsFar (data.incidence.portEdge ports.firstPort)
        (data.incidence.portEdge ports.secondPort) ∨
      ctx.VelocitiesFarStrong (data.incidence.portEdge ports.firstPort)
        (data.incidence.portEdge ports.secondPort) ∨
      ctx.TimesFar ports.first ports.second ∨
      ctx.layers.atomLayer ports.first ≠ ctx.layers.atomLayer ports.second) → False := by
    intro far
    apply bad
    exact Or.inl (Or.inr (Or.inl ⟨shape, ports.first, ports.second, ports.different,
      ports.atoms, ports.firstPort, ports.secondPort, ports.firstFixed, ports.firstOwner,
      ports.secondFixed, ports.secondOwner, far⟩))
  have present : cell.Nonempty := by
    by_contra absent
    exact goodOf (Or.inl (fun z member => (absent ⟨z, member⟩).elim))
  have sameLayer : ctx.layers.atomLayer ports.first = ctx.layers.atomLayer ports.second := by
    by_contra different
    exact goodOf (Or.inr (Or.inr (Or.inr different)))
  have positionAbsent : positionFlag ∉ selected := by
    intro included
    exact goodOf (Or.inl (fun z member =>
      (positionRead z).mp ((profileSpec positionFlag z member).mp included)))
  have velocityAbsent : velocityFlag ∉ selected := by
    intro included
    exact goodOf (Or.inr (Or.inl (fun z member =>
      (velocityRead z).mp ((profileSpec velocityFlag z member).mp included))))
  have positionNear : ctx.PositionsNear (data.incidence.portEdge ports.firstPort)
      (data.incidence.portEdge ports.secondPort) := by
    intro z member
    apply (lt_of_not_ge ?_).le
    intro far
    exact positionAbsent ((profileSpec positionFlag z member).mpr ((positionRead z).mpr far))
  have velocityNear : ctx.VelocitiesNearWeak (data.incidence.portEdge ports.firstPort)
      (data.incidence.portEdge ports.secondPort) := by
    intro z member
    apply (lt_of_not_ge ?_).le
    intro far
    exact velocityAbsent ((profileSpec velocityFlag z member).mpr ((velocityRead z).mpr far))
  exact ⟨present, ports.first, ports.second, ports.different, ports.atoms,
    ports.firstPort, ports.secondPort, ports.firstFixed, ports.firstOwner,
    ports.secondFixed, ports.secondOwner, ports.firstUnique, ports.secondUnique,
    sameLayer, positionNear, velocityNear⟩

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


/-- Corrected good witnesses at the same list index and earlier prefix
survive the actual additional cell restriction. Gain marks are unchanged. -/
theorem q1217_actual_corrected_good_restrict
    {data : MoleculeData} {d : ℕ} {ctx : GoodnessContext d data.incidence}
    {R : Set (Definition94Variables d data.incidence)} (subset : R ⊆ ctx.restriction)
    (gain : InitialGainSet data) {earlier : data.incidence.CutMolecule}
    {X : data.incidence.CutComponent}
    (good : InitialGainGoodness.Component.IsGood gain ctx earlier X) :
    InitialGainGoodness.Component.IsGood gain
      ({ ctx with restriction := R } : GoodnessContext d data.incidence) earlier X := by
  rcases good with old | marked
  · exact Or.inl (old_good_restrict subset old)
  · exact Or.inr marked

/-- A further support restriction preserves every charge at its literal
component-list index. The new final bad count can therefore be read after
this restriction, without identifying it with the old bad count. -/
theorem q1217_actual_refinement_charged_positions_restrict
    {data : MoleculeData} {d : ℕ} (gain : InitialGainSet data)
    (ctx : GoodnessContext d data.incidence) (mol : data.incidence.CutMolecule)
    (R S : Set (Definition94Variables d data.incidence)) (subset : S ⊆ R) :
    q1217ActualRefinementChargedPositions gain ctx ⟨mol, R⟩ ⊆
      q1217ActualRefinementChargedPositions gain ctx ⟨mol, S⟩ := by
  intro i member
  unfold q1217ActualRefinementChargedPositions at member ⊢
  obtain ⟨inRange, X, atX, good | shape⟩ := Finset.mem_filter.mp member
  · exact Finset.mem_filter.mpr ⟨inRange, X, atX, Or.inl
      (q1217_actual_corrected_good_restrict
        (ctx := { ctx with restriction := R }) subset gain good)⟩
  · exact Finset.mem_filter.mpr ⟨inRange, X, atX, Or.inr shape⟩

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

/-- The actual local Lemma 12.6 tree has measurable time cells. This
certifies that specific tree; it asserts no certification for the separate
existential finite-refinement producer. -/
theorem q1217_actual_lemma126_tree_splitCertified
    (d : ℕ) (M : RawIncidence) (epsilon : ℝ)
    (R : Set (Definition94Variables d M)) (links : InitialLinkData M) (layers : LayerData M)
    (X : M.CutComponent) (n n' : M.Atom) (i : ℕ) (m : M.Atom) :
    OperationTree.P818.SplitCertified (M.lemma126Tree d epsilon R links layers X n n' i m) := by
  unfold lemma126Tree
  split_ifs
  · exact ⟨timeCases_wellFormed d M epsilon n n',
      actual_time_cell_measurable d M epsilon n n', fun _ => True.intro⟩
  · refine ⟨timeCases_wellFormed d M epsilon n n',
      actual_time_cell_measurable d M epsilon n n', ?_⟩
    intro j
    obtain ⟨j, bound⟩ := j
    rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl <;> exact True.intro

end
end Boltzmann.HardSphere
