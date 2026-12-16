module

public import Boltzmann.Molecule.Cutting.Prop1218ActualOutputSplittingData
public import Boltzmann.Molecule.Cutting.Prop1218StageFourFreeProper
public import Boltzmann.Molecule.Cutting.Prop1218ActualFreeSelectedBonds

/-!
# Weak-degeneracy budgets under actual Stage 4 physical output data

The same physical reader preserves velocities at retained ports for convex
selections. Two native incident edges cannot collapse to one original edge:
selected ports on an original edge still share their actual cut edge. Thus
weak atoms and pairs inject into the original weak-degeneracy sets.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

open MoleculeData.GeneralCutComponents OvSegment.GeneralCutLinePath

private theorem native_edge_eq_of_original
    (data : MoleculeData) (wf : data.WellFormed) (selection : Finset data.incidence.Atom)
    (p q : (generalCutOutputData data wf selection true).incidence.Port)
    (same : data.incidence.portEdge (generalCutOutputPortEquiv data wf selection true p).val =
      data.incidence.portEdge (generalCutOutputPortEquiv data wf selection true q).val) :
    (generalCutOutputData data wf selection true).incidence.portEdge p =
      (generalCutOutputData data wf selection true).incidence.portEdge q := by
  let M := data.incidence
  let N := generalCutIncidence wf.linePathWellFormed wf.parentAcyclic selection
  let ports := generalCutOutputPortEquiv data wf selection true
  let R := generalCutOutputRealization data wf selection true
  have selected (r : (generalCutOutputData data wf selection true).incidence.Port) :
      M.portAtom (ports r).val ∈ selection := of_decide_eq_true (ports r).property
  have raw : N.portEdge (ports p).val = N.portEdge (ports q).val := by
    have sameSide (sides : M.portSide (ports p).val = M.portSide (ports q).val) :
        N.portEdge (ports p).val = N.portEdge (ports q).val :=
      congrArg N.portEdge (M.eq_of_portEdge_eq_of_portSide_eq wf.linePathWellFormed same sides)
    cases hp : M.portSide (ports p).val with
    | top =>
        cases hq : M.portSide (ports q).val with
        | top => exact sameSide (hp.trans hq.symm)
        | bottom => exact (p1218_generalCut_selected_original_edge wf.linePathWellFormed wf.parentAcyclic
            selection (ports q).val (ports p).val hq hp (selected q) (selected p) same.symm).symm
    | bottom =>
        cases hq : M.portSide (ports q).val with
        | top =>
            exact p1218_generalCut_selected_original_edge wf.linePathWellFormed wf.parentAcyclic
              selection (ports p).val (ports q).val hp hq (selected p) (selected q) same
        | bottom => exact sameSide (hp.trans hq.symm)
  have incident (r : (generalCutOutputData data wf selection true).incidence.Port) :
      (generalCutOutputData data wf selection true).incidence.portEdge r =
        R.edgeEquiv (R.portEquiv.symm r).edge := by
    simpa only [Equiv.apply_symm_apply] using R.portEdge_map (R.portEquiv.symm r)
  rw [incident p, incident q]
  exact congrArg R.edgeEquiv (Subtype.ext raw)

private theorem weak_atom
    (data : MoleculeData) (wf : data.WellFormed) (selection : Finset data.incidence.Atom)
    (convex : ∀ a ∈ selection, ∀ b ∈ selection, ∀ c,
      Relation.TransGen data.incidence.Parent a c → Relation.TransGen data.incidence.Parent c b → c ∈ selection)
    {d : ℕ} (D : data.incidence.SplittingData d)
    (atom : (generalCutOutputData data wf selection true).incidence.Atom) :
    (generalCutOutputData data wf selection true).incidence.definition1216WeaklyDegenerateAtom
      (p1218_actual_output_splittingData data wf selection true D) atom →
    data.incidence.definition1216WeaklyDegenerateAtom D
      (generalCutOutputAtomEquiv data wf selection true atom).val := by
  classical
  let N := (generalCutOutputData data wf selection true).incidence
  let atoms := generalCutOutputAtomEquiv data wf selection true
  let ports := generalCutOutputPortEquiv data wf selection true
  let nativeD := p1218_actual_output_splittingData data wf selection true D
  obtain ⟨kind, owner, _, _, _⟩ := p1218_actual_output_literal_decoders data wf selection true
  have phase (port : N.Port) : nativeD.v (N.portEdge port) = D.v (data.incidence.portEdge (ports port).val) :=
    congrArg Prod.snd (p1218_actual_free_convex_phase_reader_port
      data wf selection convex d (fun e => (D.x e, D.v e)) port)
  rintro ⟨e, f, isC, first, second, different, near⟩
  obtain ⟨p, pAtom, pEdge⟩ := (N.mem_edgesAtAtom atom e).mp first
  obtain ⟨q, qAtom, qEdge⟩ := (N.mem_edgesAtAtom atom f).mp second
  refine ⟨data.incidence.portEdge (ports p).val, data.incidence.portEdge (ports q).val,
    (kind atom).symm.trans isC, ?_, ?_, ?_, ?_⟩
  · exact (data.incidence.mem_edgesAtAtom _ _).mpr
      ⟨(ports p).val, (owner p).trans (congrArg (fun a => (atoms a).val) pAtom), rfl⟩
  · exact (data.incidence.mem_edgesAtAtom _ _).mpr
      ⟨(ports q).val, (owner q).trans (congrArg (fun a => (atoms a).val) qAtom), rfl⟩
  · intro same
    exact different (pEdge.symm.trans ((native_edge_eq_of_original data wf selection p q same).trans qEdge))
  · change dist (nativeD.v e) (nativeD.v f) ≤ nativeD.epsUpsilon at near
    rw [← pEdge, ← qEdge, phase, phase] at near
    exact near

private theorem ovParentIn_univ_of_ovParent
    (M : RawIncidence) {a b : M.Atom} (different : a ≠ b) (parent : M.OvParent a b) :
    M.OvParentIn Finset.univ a b := by
  obtain ⟨upper, lower, up, low, chain⟩ := parent
  obtain ⟨port, owner, side, edge⟩ := (M.edgeAtAtomOnSide_iff _ _ _).mp up
  refine ⟨port, owner, side, fun _ _ => Finset.mem_univ _, different.symm, Or.inl ⟨side, lower, low, ?_⟩⟩
  rwa [edge]

/-- Every native weakly degenerate pair in the actual free remainder is
the same distinct original ov-adjacent pair with unchanged clocks and scale. -/
private theorem weak_pair
    (data : MoleculeData) (wf : data.WellFormed)
    (selection : Finset data.incidence.Atom)
    {d : ℕ} (D : data.incidence.SplittingData d)
    (a b : (generalCutOutputData data wf selection true).incidence.Atom) :
    (generalCutOutputData data wf selection true).incidence.definition1216WeaklyDegeneratePair
      (p1218_actual_output_splittingData data wf selection true D) a b →
    data.incidence.definition1216WeaklyDegeneratePair D
      (generalCutOutputAtomEquiv data wf selection true a).val
      (generalCutOutputAtomEquiv data wf selection true b).val := by
  let N := (generalCutOutputData data wf selection true).incidence
  let atoms := generalCutOutputAtomEquiv data wf selection true
  obtain ⟨kind, _, _, _, _⟩ := p1218_actual_output_literal_decoders data wf selection true
  rintro ⟨different, adjacent, first, second, near⟩
  refine ⟨fun equal => different (atoms.injective (Subtype.ext equal)), ?_,
    (kind a).symm.trans first, (kind b).symm.trans second, near⟩
  rcases adjacent with forward | backward
  · exact Or.inl (data.incidence.ovParent_of_ovParentIn
      ((p1218_actual_free_ovParent_iff data wf selection a b).mp
        (ovParentIn_univ_of_ovParent N different forward)))
  · exact Or.inr (data.incidence.ovParent_of_ovParentIn
      ((p1218_actual_free_ovParent_iff data wf selection b a).mp
        (ovParentIn_univ_of_ovParent N different.symm backward)))

/-- The same physical output assignment creates no additional weak
degeneracies in any retained original atom set, including the lower layer. -/
theorem p1218_actual_free_convex_weak_count_le
    (data : MoleculeData) (wf : data.WellFormed)
    (selection : Finset data.incidence.Atom)
    (convex : ∀ a ∈ selection, ∀ b ∈ selection, ∀ c,
      Relation.TransGen data.incidence.Parent a c → Relation.TransGen data.incidence.Parent c b → c ∈ selection)
    {d : ℕ} (D : data.incidence.SplittingData d) (S : Finset data.incidence.Atom) :
    let N := (generalCutOutputData data wf selection true).incidence
    let atoms := generalCutOutputAtomEquiv data wf selection true
    let nativeD := p1218_actual_output_splittingData data wf selection true D
    N.definition1216WeakDegeneracyCount nativeD (Finset.univ.filter fun a => (atoms a).val ∈ S) ≤
      data.incidence.definition1216WeakDegeneracyCount D S := by
  classical
  intro N atoms nativeD
  let decode : N.Atom → data.incidence.Atom := fun a => (atoms a).val
  have injective : Function.Injective decode := fun _ _ equal => atoms.injective (Subtype.ext equal)
  let retained := Finset.univ.filter fun a : N.Atom => decode a ∈ S
  have atomCount : (N.definition1216WeaklyDegenerateAtoms nativeD retained).card ≤
      (data.incidence.definition1216WeaklyDegenerateAtoms D S).card := by
    apply Finset.card_le_card_of_injOn decode
    · intro a member
      obtain ⟨inside, weak⟩ := definition1216_mem_weaklyDegenerateAtoms.mp member
      exact definition1216_mem_weaklyDegenerateAtoms.mpr
        ⟨(Finset.mem_filter.mp inside).2,
          weak_atom data wf selection convex D a weak⟩
    · exact injective.injOn
  have pairCount : (N.definition1216WeaklyDegeneratePairs nativeD retained).card ≤
      (data.incidence.definition1216WeaklyDegeneratePairs D S).card := by
    apply Finset.card_le_card_of_injOn (Finset.image decode)
    · intro pair member
      obtain ⟨⟨subset, size⟩, a, ha, b, hb, weak⟩ :=
        definition1216_mem_weaklyDegeneratePairs.mp member
      apply definition1216_mem_weaklyDegeneratePairs.mpr
      refine ⟨⟨?_, (Finset.card_image_of_injective pair injective).trans size⟩,
        decode a, Finset.mem_image.mpr ⟨a, ha, rfl⟩,
        decode b, Finset.mem_image.mpr ⟨b, hb, rfl⟩,
        weak_pair data wf selection D a b weak⟩
      intro c member
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp member
      exact (Finset.mem_filter.mp (subset ha)).2
    · exact (Finset.image_injective injective).injOn
  exact Nat.add_le_add atomCount pairCount

private theorem isolated_complement_convex
    (M : RawIncidence) (hbond : M.BondOrientationWellFormed) (A : Finset M.Atom)
    (boundary : M.udIntactBondsBetween hbond Finset.univ A (Finset.univ \ A) = ∅) :
    ∀ a ∈ Aᶜ, ∀ b ∈ Aᶜ, ∀ c,
      Relation.TransGen M.Parent a c → Relation.TransGen M.Parent c b → c ∈ Aᶜ := by
  classical
  have closed : ∀ x ∈ Aᶜ, ∀ y, M.Parent x y → y ∈ Aᶜ := by
    intro x member y parent
    apply Finset.mem_compl.mpr
    intro removed
    apply p1218_stageFour_empty_boundary_isolated M hbond A boundary y removed x
      (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, Finset.mem_compl.mp member⟩)
    obtain ⟨edge, via⟩ := parent
    exact ⟨edge, fun _ _ => Finset.mem_univ _, Or.inr via⟩
  have reach {x y : M.Atom} (path : Relation.TransGen M.Parent x y) : x ∈ Aᶜ → y ∈ Aᶜ := by
    induction path with
    | single parent => exact fun member => closed _ member _ parent
    | tail _ parent ih => exact fun member => closed _ (ih member) _ parent
  intro a ha _ _ _ first _
  exact reach first ha

/-- Both Stage 4 subset rules preserve the weak-degeneracy budget under
one common actual physical output-data constructor. Boundary size at most
one generates the source convexity; no native phase or count is assumed. -/
theorem p1218_stageFour_physical_weak_count_le
    (data : MoleculeData) (wf : data.WellFormed)
    (hbond : data.incidence.BondOrientationWellFormed) (A : Finset data.incidence.Atom)
    (boundary : (data.incidence.udIntactBondsBetween hbond Finset.univ A (Finset.univ \ A)).card ≤ 1)
    {d : ℕ} (D : data.incidence.SplittingData d) (S : Finset data.incidence.Atom) :
    let N := (generalCutOutputData data wf Aᶜ true).incidence
    let atoms := generalCutOutputAtomEquiv data wf Aᶜ true
    let nativeD := p1218_actual_output_splittingData data wf Aᶜ true D
    N.definition1216WeakDegeneracyCount nativeD (Finset.univ.filter fun a => (atoms a).val ∈ S) ≤
      data.incidence.definition1216WeakDegeneracyCount D S := by
  classical
  apply p1218_actual_free_convex_weak_count_le data wf Aᶜ _ D S
  by_cases empty : data.incidence.udIntactBondsBetween hbond Finset.univ A (Finset.univ \ A) = ∅
  · exact isolated_complement_convex data.incidence hbond A empty
  · have positive := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr empty)
    have one : (data.incidence.udIntactBondsBetween hbond Finset.univ A (Finset.univ \ A)).card = 1 := by omega
    obtain ⟨e, single⟩ := Finset.card_eq_one.mp one
    exact p1218_stageFour_complement_parent_convex data.incidence hbond A single

end Boltzmann.Molecule.RawIncidence
