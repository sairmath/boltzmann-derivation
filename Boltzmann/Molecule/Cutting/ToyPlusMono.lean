module

public import Boltzmann.Molecule.Cutting.ToyPlusInvariant

/-!
# MONO preservation through every actual model-I-plus transition

Locked source: arXiv:2408.07818v3, Definition 11.13 and Proposition 11.14.
The selection tests establish the invariant; interleaved lower cuts preserve
it by the original-X exclusion. No final MONO conclusion is a premise.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

attribute [local instance] Classical.propDecidable

/-- Clearing an already empty focus also clears its obsolete anchor. -/
theorem ToyPlusStateInvariant.reset {M : RawIncidence} {U X : Finset M.Atom}
    {st : UpState M} (h : M.ToyPlusStateInvariant U X st) (hf : st.focus = ∅) :
    M.ToyPlusStateInvariant U X ⟨st.remaining, ∅, ∅⟩ := by
  refine ⟨Finset.empty_subset _, Or.inl ⟨rfl, rfl⟩, ?_, ?_, ?_⟩
  · simp
  · intro p hp
    simp at hp
  · simpa using h.noTop_of_focus_empty hf

/-- Removing only lower atoms leaves the actual upper focus unchanged. -/
theorem toy_upper_focus_sdiff_lower {M : RawIncidence}
    {U D S F A : Finset M.Atom} (hdis : Disjoint U D)
    (hf : F ⊆ S ∩ U) (hAD : A ⊆ D) : F \ A = F := by
  apply Finset.sdiff_eq_self_iff_disjoint.mpr
  exact Finset.disjoint_left.mpr fun a ha hA =>
    Finset.disjoint_left.mp hdis (Finset.mem_inter.mp (hf ha)).2 (hAD hA)

/-- Every actual model-I-plus transition preserves the upper MONO regions,
anchor/descendant carrier, and exclusion of the original `X` from strict focus. -/
theorem ToyMainStep.plusStateInvariant {M : RawIncidence}
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic) (hC : M.IsCMolecule)
    (htop : M.AtomsHaveTwoTopPorts) (hbottom : M.AtomsHaveTwoBottomPorts)
    (orientation : M.BondOrientationWellFormed) {U D X : Finset M.Atom}
    (hdis : Disjoint U D) (hX : X = M.toyX orientation U D)
    (hreverse : ∀ d ∈ D, ∀ u ∈ U, ¬ M.Parent d u)
    {st st' : ToyMainState M} {op : ToyMainAction M}
    (step : M.ToyMainStep .modelIPlus U D X st op st')
    (h : M.ToyPlusStateInvariant U X st.up) : M.ToyPlusStateInvariant U X st'.up := by
  have cut {A : Finset M.Atom}
      (hcut : ∀ a ∈ A, a ∈ D ∨ M.IsHighestIn st.up.focus a) :=
    h.cut hpath hacyclic hC orientation hX hreverse hcut
  cases step with
  | chooseI hk => cases hk
  | choosePlus _ _ hf h2 hlow =>
      exact h.choose htop hbottom hf (M.toyPlus_candidate_strict hC htop hbottom h hf h2 hlow)
  | choosePlusAny _ _ hf h2 hempty _ =>
      exact h.choose htop hbottom hf
        (M.toyPlus_emptyCandidates_strict hC htop hbottom h hf h2 hempty _)
  | @cutTwoPlus n _ _ hf hn h2 =>
      have hnoTop := h.noTop_of_focus_empty hf
      have hchild := M.toy_degreeTwo_no_live_child hpath hacyclic hC htop
        hnoTop hn (Finset.mem_inter.mp hn).1 h2
      refine ⟨Finset.empty_subset _, Or.inl ⟨rfl, rfl⟩, ?_, ?_, ?_⟩
      · simp
      · intro p hp
        simp at hp
      · have hcutTop := M.toy_noTop_cut hpath hacyclic hC (A := {n}) hnoTop (by
          intro a ha q hq haq
          have heq := Finset.mem_singleton.mp ha
          subst a
          exact hchild q (Finset.mem_sdiff.mp (Finset.mem_inter.mp hq).1).1 haq)
        simpa only [Finset.sdiff_singleton_eq_erase, Finset.sdiff_self, Finset.sdiff_empty] using hcutTop
  | @upperSingle n _ hn _ =>
      have h' := cut (A := {n}) (by
        intro a ha
        have heq := Finset.mem_singleton.mp ha
        subst a
        exact Or.inr hn)
      simpa only [Finset.sdiff_singleton_eq_erase] using h'
  | @upperPair n m _ hn hm _ _ _ =>
      exact cut (A := {n, m}) (by
        intro a ha
        rcases Finset.mem_insert.mp ha with heq | heq
        · subst a
          exact Or.inr hn
        · have heq := Finset.mem_singleton.mp heq
          subst a
          exact Or.inl (Finset.mem_inter.mp hm).2)
  | @upperSplitPair n m _ hn hm _ _ _ =>
      exact cut (A := {n, m}) (by
        intro a ha
        rcases Finset.mem_insert.mp ha with heq | heq
        · subst a
          exact Or.inr hn
        · have heq := Finset.mem_singleton.mp heq
          subst a
          exact Or.inl (Finset.mem_inter.mp hm).2)
  | @greedy action _ hop =>
      have hAD : action.atoms ⊆ D := fun _ ha => (Finset.mem_inter.mp (hop.atoms_subset ha)).2
      have h' := cut (A := action.atoms) (fun _ ha => Or.inl (hAD ha))
      rw [toy_upper_focus_sdiff_lower hdis h.focus_subset hAD] at h'
      exact h'
  | resumeUpper => exact h
  | nextAnchor _ hf _ _ => exact h.reset hf
  | beginFinalLower => exact h
  | @finalLowerSingle n _ hf _ _ hn _ =>
      have h' := cut (A := {n}) (by
        intro a ha
        have heq := Finset.mem_singleton.mp ha
        subst a
        exact Or.inl (Finset.mem_inter.mp hn).2)
      have h'' := h'.reset (by simp [hf])
      simpa only [Finset.sdiff_singleton_eq_erase] using h''

/-- Both the exact upper MONO invariant and the existing lower properness
invariant propagate together through every finite model-I-plus execution. -/
theorem ToyMainRun.modelIPlus_state_entries {M : RawIncidence}
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic) (hC : M.IsCMolecule)
    (h104 : M.NoTwoOvSegments) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts)
    {orientation : M.BondOrientationWellFormed} {U D X : Finset M.Atom}
    (hcross : M.ToyAtMostOneCross orientation U D) (hdis : Disjoint U D)
    (hX : X = M.toyX orientation U D)
    (hreverse : ∀ d ∈ D, ∀ u ∈ U, ¬ M.Parent d u)
    (hforest : (M.bondSimpleGraph D).IsAcyclic)
    {st fin : ToyMainState M} {steps : List (ToyMainState M × ToyMainAction M)}
    (run : M.ToyMainRun .modelIPlus U D X st steps fin)
    (hmono : M.ToyPlusStateInvariant U X st.up) (hlower : M.ToyMainLowerInvariant D st) :
    ∀ entry ∈ steps, M.ToyPlusStateInvariant U X entry.1.up ∧
      M.ToyMainLowerInvariant D entry.1 := by
  induction run with
  | nil => simp
  | cons hstep _ ih =>
      intro entry hentry
      rcases List.mem_cons.mp hentry with heq | htail
      · subst entry
        exact ⟨hmono, hlower⟩
      · exact ih (hstep.plusStateInvariant hpath hacyclic hC htop hbottom orientation hdis hX hreverse hmono)
          (hstep.lower_modelIPlus hpath hacyclic hC h104 htop hcross hdis hreverse hforest
            hmono.focus_subset hlower hmono.noTop_of_focus_empty) entry htail

/-- The same simultaneous invariants hold at the final state of every prefix. -/
theorem ToyMainRun.modelIPlus_state_final {M : RawIncidence}
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic) (hC : M.IsCMolecule)
    (h104 : M.NoTwoOvSegments) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts)
    {orientation : M.BondOrientationWellFormed} {U D X : Finset M.Atom}
    (hcross : M.ToyAtMostOneCross orientation U D) (hdis : Disjoint U D)
    (hX : X = M.toyX orientation U D)
    (hreverse : ∀ d ∈ D, ∀ u ∈ U, ¬ M.Parent d u)
    (hforest : (M.bondSimpleGraph D).IsAcyclic)
    {st fin : ToyMainState M} {steps : List (ToyMainState M × ToyMainAction M)}
    (run : M.ToyMainRun .modelIPlus U D X st steps fin)
    (hmono : M.ToyPlusStateInvariant U X st.up) (hlower : M.ToyMainLowerInvariant D st) :
    M.ToyPlusStateInvariant U X fin.up ∧ M.ToyMainLowerInvariant D fin := by
  induction run with
  | nil => exact ⟨hmono, hlower⟩
  | cons hstep _ ih =>
      exact ih (hstep.plusStateInvariant hpath hacyclic hC htop hbottom orientation hdis hX hreverse hmono)
        (hstep.lower_modelIPlus hpath hacyclic hC h104 htop hcross hdis hreverse hforest
          hmono.focus_subset hlower hmono.noTop_of_focus_empty)

end Boltzmann.Molecule.RawIncidence
