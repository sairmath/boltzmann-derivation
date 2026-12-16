module

public import Boltzmann.Molecule.Cutting.Prop1218StageFourIsolatedOutputEdges
public import Boltzmann.Molecule.Cutting.Prop1218StageFourFreeProper

/-!
# Weak degeneracy under the actual isolated-output physical reader

Associated positions and velocities use the existing physical output reader;
atom clocks retain the literal original atom. All auxiliary splitting history
is restricted through the same original edge, atom and port identities.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

open MoleculeData.GeneralCutComponents

/-- Restrict the original splitting data to an actual isolated output.
The physical coordinates are read by the existing general-cut phase reader,
while times and auxiliary history retain their literal original identities. -/
noncomputable def p1218_stageFour_isolated_output_splittingData
    (data : MoleculeData) (wf : data.WellFormed)
    (hbond : data.incidence.BondOrientationWellFormed) (A : Finset data.incidence.Atom)
    (boundary : data.incidence.udIntactBondsBetween hbond Finset.univ A (Finset.univ \ A) = ∅)
    (side : Bool) {d : ℕ} (D : data.incidence.SplittingData d) :
    (generalCutOutputData data wf Aᶜ side).incidence.SplittingData d := by
  classical
  let atoms := generalCutOutputAtomEquiv data wf Aᶜ side
  let ports := generalCutOutputPortEquiv data wf Aᶜ side
  let edges := p1218_stageFour_isolated_output_edges data wf hbond A boundary side
  let phase := p1218_actual_output_phase_reader data wf Aᶜ side d (fun edge => (D.x edge, D.v edge))
  exact {
    eps := D.eps
    eps_pos := D.eps_pos
    x := fun edge => (phase edge).1
    v := fun edge => (phase edge).2
    t := fun atom => D.t (atoms atom).val
    initialLink := fun e f => D.initialLink (edges e) (edges f)
    initialLink_symm := fun e f => D.initialLink_symm (edges e) (edges f)
    precedesCut := fun S T => D.precedesCut (S.image fun a => (atoms a).val) (T.image fun a => (atoms a).val)
    freeEndOrBondIn := fun S p => D.freeEndOrBondIn (S.image fun a => (atoms a).val) (ports p).val
    layer := fun atom => D.layer (atoms atom).val }

private theorem output_velocity
    (data : MoleculeData) (wf : data.WellFormed)
    (hbond : data.incidence.BondOrientationWellFormed) (A : Finset data.incidence.Atom)
    (boundary : data.incidence.udIntactBondsBetween hbond Finset.univ A (Finset.univ \ A) = ∅)
    (side : Bool) {d : ℕ} (D : data.incidence.SplittingData d)
    (edge : (generalCutOutputData data wf Aᶜ side).incidence.Edge) :
    (p1218_stageFour_isolated_output_splittingData data wf hbond A boundary side D).v edge =
      D.v (p1218_stageFour_isolated_output_edges data wf hbond A boundary side edge) := by
  exact congrArg Prod.snd (p1218_stageFour_isolated_output_phase_reader
    data wf hbond A boundary side d (fun edge => (D.x edge, D.v edge)) edge)

/-- Every native weakly degenerate atom supplies the same two distinct
original incident edges and their same physical velocities. -/
theorem p1218_stageFour_isolated_weak_atom
    (data : MoleculeData) (wf : data.WellFormed)
    (hbond : data.incidence.BondOrientationWellFormed) (A : Finset data.incidence.Atom)
    (boundary : data.incidence.udIntactBondsBetween hbond Finset.univ A (Finset.univ \ A) = ∅)
    (side : Bool) {d : ℕ} (D : data.incidence.SplittingData d)
    (atom : (generalCutOutputData data wf Aᶜ side).incidence.Atom) :
    (generalCutOutputData data wf Aᶜ side).incidence.definition1216WeaklyDegenerateAtom
      (p1218_stageFour_isolated_output_splittingData data wf hbond A boundary side D) atom →
    data.incidence.definition1216WeaklyDegenerateAtom D
      (generalCutOutputAtomEquiv data wf Aᶜ side atom).val := by
  classical
  let N := (generalCutOutputData data wf Aᶜ side).incidence
  let atoms := generalCutOutputAtomEquiv data wf Aᶜ side
  let ports := generalCutOutputPortEquiv data wf Aᶜ side
  let edges := p1218_stageFour_isolated_output_edges data wf hbond A boundary side
  obtain ⟨kind, owner, _, _, _⟩ := p1218_actual_output_literal_decoders data wf Aᶜ side
  have incident (edge : N.Edge) (member : edge ∈ N.edgesAtAtom atom) :
      edges edge ∈ data.incidence.edgesAtAtom (atoms atom).val := by
    obtain ⟨port, atAtom, atEdge⟩ := (N.mem_edgesAtAtom atom edge).mp member
    apply (data.incidence.mem_edgesAtAtom _ _).mpr
    refine ⟨(ports port).val, (owner port).trans (congrArg (fun a => (atoms a).val) atAtom), ?_⟩
    exact (p1218_stageFour_isolated_output_edges_port data wf hbond A boundary side port).symm.trans
      (congrArg edges atEdge)
  rintro ⟨e, f, isC, first, second, different, near⟩
  refine ⟨edges e, edges f, (kind atom).symm.trans isC, incident e first, incident f second,
    fun equal => different (edges.injective equal), ?_⟩
  rw [output_velocity, output_velocity] at near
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
theorem p1218_stageFour_isolated_weak_pair
    (data : MoleculeData) (wf : data.WellFormed)
    (hbond : data.incidence.BondOrientationWellFormed) (A : Finset data.incidence.Atom)
    (boundary : data.incidence.udIntactBondsBetween hbond Finset.univ A (Finset.univ \ A) = ∅)
    {d : ℕ} (D : data.incidence.SplittingData d)
    (a b : (generalCutOutputData data wf Aᶜ true).incidence.Atom) :
    (generalCutOutputData data wf Aᶜ true).incidence.definition1216WeaklyDegeneratePair
      (p1218_stageFour_isolated_output_splittingData data wf hbond A boundary true D) a b →
    data.incidence.definition1216WeaklyDegeneratePair D
      (generalCutOutputAtomEquiv data wf Aᶜ true a).val
      (generalCutOutputAtomEquiv data wf Aᶜ true b).val := by
  let N := (generalCutOutputData data wf Aᶜ true).incidence
  let atoms := generalCutOutputAtomEquiv data wf Aᶜ true
  obtain ⟨kind, _, _, _, _⟩ := p1218_actual_output_literal_decoders data wf Aᶜ true
  rintro ⟨different, adjacent, first, second, near⟩
  refine ⟨fun equal => different (atoms.injective (Subtype.ext equal)), ?_,
    (kind a).symm.trans first, (kind b).symm.trans second, near⟩
  rcases adjacent with forward | backward
  · exact Or.inl (data.incidence.ovParent_of_ovParentIn
      ((p1218_actual_free_ovParent_iff data wf Aᶜ a b).mp
        (ovParentIn_univ_of_ovParent N different forward)))
  · exact Or.inr (data.incidence.ovParent_of_ovParentIn
      ((p1218_actual_free_ovParent_iff data wf Aᶜ b a).mp
        (ovParentIn_univ_of_ovParent N different.symm backward)))

/-- The same physical output assignment creates no additional weak
degeneracies in any retained original atom set, including the lower layer. -/
theorem p1218_stageFour_isolated_weak_count_le
    (data : MoleculeData) (wf : data.WellFormed)
    (hbond : data.incidence.BondOrientationWellFormed) (A : Finset data.incidence.Atom)
    (boundary : data.incidence.udIntactBondsBetween hbond Finset.univ A (Finset.univ \ A) = ∅)
    {d : ℕ} (D : data.incidence.SplittingData d) (S : Finset data.incidence.Atom) :
    let N := (generalCutOutputData data wf Aᶜ true).incidence
    let atoms := generalCutOutputAtomEquiv data wf Aᶜ true
    let nativeD := p1218_stageFour_isolated_output_splittingData data wf hbond A boundary true D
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
          p1218_stageFour_isolated_weak_atom data wf hbond A boundary true D a weak⟩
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
        p1218_stageFour_isolated_weak_pair data wf hbond A boundary D a b weak⟩
      intro c member
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp member
      exact (Finset.mem_filter.mp (subset ha)).2
    · exact (Finset.image_injective injective).injOn
  exact Nat.add_le_add atomCount pairCount

end Boltzmann.Molecule.RawIncidence
