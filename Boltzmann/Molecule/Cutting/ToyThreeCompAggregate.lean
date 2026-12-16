module

public import Boltzmann.Molecule.Cutting.ToyUpAtomAccounting
public import Boltzmann.Molecule.Cutting.ToyRegionTree
public import Boltzmann.Molecule.Cutting.ToyThreeCompRemote

/-!
# Section 11: the aggregate component-charge estimate

Locked source: arXiv:2408.07818v3, printed pages 117–118, equation (11.12).
The proof counts original marked atoms over the actual disjoint cuts and
uses sigma only for an aggregate identity. It does not deduce pointwise
uniqueness of charge targets from that identity.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}
attribute [local instance] Classical.propDecidable

/-- An induced subset of an actual forest is acyclic by its injective graph
inclusion into the original carrier. -/
theorem toy_bondSimpleGraph_acyclic_of_subset (M : RawIncidence)
    {S B : Finset M.Atom} (hBS : B ⊆ S) (hforest : (M.bondSimpleGraph S).IsAcyclic) :
    (M.bondSimpleGraph B).IsAcyclic := by
  let f : M.bondSimpleGraph B →g M.bondSimpleGraph S :=
    { toFun := fun a => ⟨a.1, hBS a.2⟩
      map_rel' := by
        intro a b hab
        have h := (M.bondSimpleGraph_adj B a b).mp hab
        apply (M.bondSimpleGraph_adj S _ _).mpr
        exact ⟨fun heq => h.1 (Subtype.ext (congrArg (fun x : M.AtomIn S => x.1) heq)), h.2⟩ }
  exact hforest.comap f (fun _ _ heq => Subtype.ext (congrArg (fun x : M.AtomIn S => x.1) heq))

/-- The actual marked closure of a nonempty connected region in a forest
is itself a tree. -/
theorem toyThreeClosure_isTree (M : RawIncidence) {S A : Finset M.Atom}
    (hAS : A ⊆ S) (hA : A.Nonempty)
    (hforest : (M.bondSimpleGraph S).IsAcyclic)
    (hAconn : (M.bondSimpleGraph A).Preconnected) :
    (M.bondSimpleGraph (M.toyThreeClosure S A)).IsTree := by
  obtain ⟨a, ha⟩ := hA
  letI : Nonempty (M.AtomIn (M.toyThreeClosure S A)) :=
    ⟨⟨a, M.toyThreeClosure_contains S A ha⟩⟩
  exact ⟨⟨M.toyThreeClosure_preconnected ⟨a, ha⟩ hAconn⟩,
    M.toy_bondSimpleGraph_acyclic_of_subset (M.toyThreeClosure_subset hAS) hforest⟩

/-- A trace ending at the actual difference `S \ B` counts precisely the
original selected atoms in `B`. -/
theorem ToyUpRun.atom_count_eq_removed_inter (M : RawIncidence) (T : Finset M.Atom)
    {S B : Finset M.Atom} (hBS : B ⊆ S)
    {st fin : UpState M} {steps : List (UpState M × Finset M.Atom)}
    (hrun : M.ToyUpRun st steps fin) (hinv : M.UpInvariant st)
    (hstart : st.remaining = S) (hfin : fin.remaining = S \ B) :
    M.toyUpCutAtomCount T (fun _ _ => True) steps = (B ∩ T).card := by
  have hc := hrun.atom_count_conservation M T hinv
  have hsub : B ∩ T ⊆ S ∩ T := Finset.inter_subset_inter_right hBS
  have hdiff : (S \ B) ∩ T = (S ∩ T) \ (B ∩ T) := by
    ext a
    simp only [Finset.mem_inter, Finset.mem_sdiff]
    tauto
  have hpart := Finset.card_sdiff_add_card_eq_card hsub
  rw [← hdiff] at hpart
  rw [hstart, hfin] at hc
  omega

/-- The count of original unmarked atoms in degree-two or `{33}` cuts is
bounded by the `{33}` count plus one. This is the aggregate cancellation
that compensates for a pair containing two possible attachment targets. -/
theorem ToyUpRun.threeComp_unmarked_two_or_pair_bound (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hC : M.IsCMolecule) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) (h104 : M.NoTwoOvSegments)
    (hconn : M.IsOvConnected Finset.univ)
    {S A : Finset M.Atom} (hAS : A ⊆ S)
    (hforest : (M.bondSimpleGraph S).IsAcyclic)
    (hAconn : (M.bondSimpleGraph A).Preconnected)
    (hdegree : ∀ n ∈ S, M.degreeIn S n = 3 ∨ M.degreeIn S n = 4)
    (htwo : (A ∩ M.toyDegreeThreeAtoms S).card = 2)
    {st fin : UpState M} {steps : List (UpState M × Finset M.Atom)}
    (hrun : M.ToyUpRun st steps fin) (hinv : M.UpInvariant st) (hmono : M.MonoProperty st)
    (hstart : st.remaining = S) (hfin : fin.remaining = S \ M.toyThreeClosure S A)
    (hfocus : ∀ entry ∈ steps, entry.1.focus ⊆ A) :
    M.toyUpCutAtomCount (Finset.univ \ M.toyDegreeThreeAtoms S)
      (fun R cut => M.PieceIsTwo R cut ∨ M.PieceIsThirtyThree R cut) steps ≤
      M.toyUpCount M.PieceIsThirtyThree steps + 1 := by
  classical
  have hmarked : ∃ n ∈ A, M.degreeIn S n = 3 := by
    obtain ⟨n, hn⟩ := Finset.card_pos.mp (show 0 < (A ∩ M.toyDegreeThreeAtoms S).card by omega)
    exact ⟨n, (Finset.mem_inter.mp hn).1,
      ((M.mem_toyDegreeThreeAtoms S n).mp (Finset.mem_inter.mp hn).2).2⟩
  have hA : A.Nonempty := ⟨hmarked.choose, hmarked.choose_spec.1⟩
  have hmarkedS : ∃ n ∈ S, M.degreeIn S n = 3 := by
    obtain ⟨n, hn, hn3⟩ := hmarked
    exact ⟨n, hAS hn, hn3⟩
  have hno4 := hrun.four_count_zero_below_marked_source M hpath hacyclic hC htop hbottom
    hconn hmarkedS hinv hmono (hstart ▸ Finset.Subset.refl S)
  have hshapes := hrun.shapes_of_no_four M hpath hacyclic hC htop hbottom h104 hinv hmono hno4
  have haccount := M.toyUpCutAtomCount_mark_accounting (M.toyDegreeThreeAtoms S) steps hshapes
  have htotal := hrun.atom_count_eq_removed_inter M (M.toyDegreeThreeAtoms S)
    (M.toyThreeClosure_subset hAS) hinv hstart hfin
  have hthree := hrun.three_atom_count_le_region_marks M hpath hC
    (M.toyDegreeThreeAtoms S) A hinv hfocus
  have hsigma := hrun.sigma_conservation M hpath hacyclic hC htop hbottom h104 hinv hmono
  have htree := M.toyThreeClosure_isTree hAS hA hforest hAconn
  have hsigmavalue := M.toySigma_sdiff_tree_eq_three_count_sub_one hpath hacyclic hC h104
    (M.toyThreeClosure_subset hAS) htree (fun n hn => hdegree n (M.toyThreeClosure_subset hAS hn))
  rw [hstart, hfin, hno4] at hsigma
  rw [htotal] at haccount
  rw [htwo] at hthree
  omega

/-- Each recorded entry carries an actual transition witness. -/
theorem ToyUpRun.entry_step_exists {st fin : UpState M}
    {steps : List (UpState M × Finset M.Atom)} (hrun : M.ToyUpRun st steps fin) :
    ∀ entry ∈ steps, ∃ next, M.UpStep entry.1 entry.2 next := by
  induction hrun with
  | nil => simp
  | @cons st st' fin cut steps hstep _ ih =>
      intro entry he
      rcases List.mem_cons.mp he with rfl | he
      · exact ⟨st', hstep⟩
      · exact ih entry he

/-- Every recorded remaining atom already belonged to the initial carrier. -/
theorem ToyUpRun.entry_remaining_subset {st fin : UpState M}
    {steps : List (UpState M × Finset M.Atom)} (hrun : M.ToyUpRun st steps fin) :
    ∀ entry ∈ steps, entry.1.remaining ⊆ st.remaining := by
  induction hrun with
  | nil => simp
  | @cons st st' fin cut steps hstep _ ih =>
      intro entry he
      rcases List.mem_cons.mp he with rfl | he
      · exact Finset.Subset.refl _
      · exact (ih entry he).trans hstep.remaining_subset

/-- Every remote attachment target belongs to the degree-two or `{33}`
portion of the actual trace. Its boundary parent's survival rules out a
single degree-three cut, and the marked source rules out degree four. -/
theorem ToyUpRun.threeComp_remote_atoms_accepted (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hC : M.IsCMolecule) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) (h104 : M.NoTwoOvSegments)
    (hconn : M.IsOvConnected Finset.univ)
    {S A : Finset M.Atom} (hAS : A ⊆ S)
    (hforest : (M.bondSimpleGraph S).IsAcyclic)
    (hAconn : (M.bondSimpleGraph A).Preconnected)
    (hdegree : ∀ n ∈ S, M.degreeIn S n = 3 ∨ M.degreeIn S n = 4)
    (htwo : (A ∩ M.toyDegreeThreeAtoms S).card = 2)
    {st fin : UpState M} {steps : List (UpState M × Finset M.Atom)}
    (hrun : M.ToyUpRun st steps fin) (hinv : M.UpInvariant st) (hmono : M.MonoProperty st)
    (hstart : st.remaining = S) (hfocus : ∀ entry ∈ steps, entry.1.focus ⊆ A) :
    ∀ entry ∈ steps, (entry.2 ∩ M.toyThreeRemoteAttachmentAtoms S A).Nonempty →
      M.PieceIsTwo entry.1.remaining entry.2 ∨ M.PieceIsThirtyThree entry.1.remaining entry.2 := by
  classical
  obtain ⟨w, hw⟩ := Finset.card_pos.mp (show 0 < (A ∩ M.toyDegreeThreeAtoms S).card by omega)
  have hwA := (Finset.mem_inter.mp hw).1
  have hw3 := ((M.mem_toyDegreeThreeAtoms S w).mp (Finset.mem_inter.mp hw).2).2
  have hno4 := hrun.four_count_zero_below_marked_source M hpath hacyclic hC htop hbottom
    hconn ⟨w, hAS hwA, hw3⟩ hinv hmono (hstart ▸ Finset.Subset.refl S)
  have hshapes := hrun.shapes_of_no_four M hpath hacyclic hC htop hbottom h104 hinv hmono hno4
  intro entry he hnonempty
  obtain ⟨a, haBoth⟩ := hnonempty
  obtain ⟨haCut, haTarget⟩ := Finset.mem_inter.mp haBoth
  obtain ⟨haA, q, hq, hparent⟩ := Finset.mem_filter.mp haTarget
  have hqT := (Finset.mem_inter.mp (Finset.mem_filter.mp hq).1).2
  obtain ⟨next, hstep⟩ := hrun.entry_step_exists entry he
  have hentry := hrun.entry_spec M hpath hacyclic (M.isRegular_of_isCMolecule hC)
    htop hbottom h104 hinv hmono entry he
  have haR := toyUpStep_cut_subset hstep hentry.1 haCut
  have hqLive := hrun.remote_boundary_degree_at_entries M hpath hacyclic hC h104
    hAS ⟨w, hwA⟩ hforest hAconn hdegree hq hqT haA (Or.inr hparent) hinv hfocus
    (hstart ▸ Finset.Subset.refl S) (by rw [hstart]; exact Finset.sdiff_subset)
    (fun _ n hn => hstart.symm ▸ ((M.mem_toyDegreeThreeAtoms S n).mp
      (M.toySelectedComponentAtoms_subset _ _ hn)).1) entry he haR
  rcases hshapes entry he ⟨a, haCut⟩ with h2 | h3 | h33
  · exact Or.inl h2
  · have ha3 : M.degreeIn entry.1.remaining a = 3 := by
      obtain ⟨n, hcut, hn3⟩ := h3
      have han : a = n := Finset.mem_singleton.mp (hcut ▸ haCut)
      subst n
      rwa [M.pieceDegree_eq_degreeIn hpath (M.isRegular_of_isCMolecule hC) haCut] at hn3
    exact Or.inr (M.toyThreeRemote_degree_three_cut_is_thirtyThree hpath hacyclic hC h104
      hstep hentry.1 hentry.2.1 haCut ha3 hqLive.1 hqLive.2 hparent)
  · exact Or.inr h33

/-- Actual remote attachment targets inject into the counted original
unmarked atoms of accepted cuts, by exact atom-count conservation. -/
theorem ToyUpRun.threeComp_remote_attachment_bound (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hC : M.IsCMolecule) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) (h104 : M.NoTwoOvSegments)
    (hconn : M.IsOvConnected Finset.univ)
    {S A : Finset M.Atom} (hAS : A ⊆ S)
    (hforest : (M.bondSimpleGraph S).IsAcyclic)
    (hAconn : (M.bondSimpleGraph A).Preconnected)
    (hdegree : ∀ n ∈ S, M.degreeIn S n = 3 ∨ M.degreeIn S n = 4)
    (htwo : (A ∩ M.toyDegreeThreeAtoms S).card = 2)
    {st fin : UpState M} {steps : List (UpState M × Finset M.Atom)}
    (hrun : M.ToyUpRun st steps fin) (hinv : M.UpInvariant st) (hmono : M.MonoProperty st)
    (hstart : st.remaining = S) (hfin : fin.remaining = S \ M.toyThreeClosure S A)
    (hfocus : ∀ entry ∈ steps, entry.1.focus ⊆ A) :
    (M.toyThreeRemoteAttachmentAtoms S A).card ≤ M.toyUpCount M.PieceIsThirtyThree steps + 1 := by
  let T := M.toyThreeRemoteAttachmentAtoms S A
  let P := fun R cut => M.PieceIsTwo R cut ∨ M.PieceIsThirtyThree R cut
  have haccepts := hrun.threeComp_remote_atoms_accepted M hpath hacyclic hC htop hbottom h104
    hconn hAS hforest hAconn hdegree htwo hinv hmono hstart hfocus
  have hTA : T ⊆ A := Finset.filter_subset _ _
  have hTB : T ⊆ M.toyThreeClosure S A := hTA.trans (M.toyThreeClosure_contains S A)
  have hTnonmarked : T ⊆ Finset.univ \ M.toyDegreeThreeAtoms S := by
    intro a ha
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩
    intro haThree
    have ha4 := M.toyThreeRemoteAttachment_degree_four hAS (fun n hn => hdegree n (hAS hn)) ha
    have ha3 := ((M.mem_toyDegreeThreeAtoms S a).mp haThree).2
    omega
  have htotal := hrun.atom_count_eq_removed_inter M T (M.toyThreeClosure_subset hAS) hinv hstart hfin
  have hinter : M.toyThreeClosure S A ∩ T = T := Finset.inter_eq_right.mpr hTB
  rw [hinter] at htotal
  have hsame := M.toyUpCutAtomCount_eq_all_of_accepts T P steps haccepts
  have hle := M.toyUpCutAtomCount_mono_carrier hTnonmarked P steps
  have hbound := hrun.threeComp_unmarked_two_or_pair_bound M hpath hacyclic hC htop hbottom h104
    hconn hAS hforest hAconn hdegree htwo hinv hmono hstart hfin hfocus
  change _ ≤ M.toyUpCount M.PieceIsThirtyThree steps + 1 at hbound
  rw [hsame, htotal] at hle
  exact hle.trans hbound

end Boltzmann.Molecule.RawIncidence
