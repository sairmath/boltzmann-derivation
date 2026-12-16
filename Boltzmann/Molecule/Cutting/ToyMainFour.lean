module

public import Boltzmann.Molecule.Cutting.ToyMainCount

/-!
# Degree-four upper events in model I

Locked source: arXiv:2408.07818v3, printed pages 104--107. Markers retain
the actual removed upper atoms. Their uniqueness uses the original upper
tree, the lowest-choice invariant, and the impossibility of removing an atom twice.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

attribute [local instance] Classical.propDecidable

/-- Every recorded pre-state is a subset of the starting surviving carrier. -/
theorem ToyMainRun.entry_remaining_subset {M : RawIncidence} {kind : ToyMainKind}
    {U D X : Finset M.Atom} {st fin : ToyMainState M}
    {steps : List (ToyMainState M × ToyMainAction M)}
    (run : M.ToyMainRun kind U D X st steps fin) :
    ∀ entry ∈ steps, entry.1.up.remaining ⊆ st.up.remaining := by
  induction run with
  | nil => simp
  | cons hstep _ ih =>
      intro entry hentry
      rcases List.mem_cons.mp hentry with heq | htail
      · subst entry
        exact Finset.Subset.refl _
      · exact (ih entry htail).trans hstep.remaining_subset

/-- The focus invariant holds in every recorded pre-state, for either main model. -/
theorem ToyMainRun.entry_focus_subset {M : RawIncidence} {kind : ToyMainKind}
    {U D X : Finset M.Atom} {st fin : ToyMainState M}
    {steps : List (ToyMainState M × ToyMainAction M)}
    (run : M.ToyMainRun kind U D X st steps fin) (hdis : Disjoint U D)
    (hf : st.up.focus ⊆ st.up.remaining ∩ U) :
    ∀ entry ∈ steps, entry.1.up.focus ⊆ entry.1.up.remaining ∩ U := by
  induction run with
  | nil => simp
  | cons hstep _ ih =>
      intro entry hentry
      rcases List.mem_cons.mp hentry with heq | htail
      · subst entry
        exact hf
      · exact ih (hstep.focus_subset hdis hf) entry htail

/-- Markers attached to actually removed atoms cannot repeat along a legal run. -/
theorem ToyMainRun.removed_marker_nodup {M : RawIncidence} {kind : ToyMainKind}
    {U D X : Finset M.Atom} {st fin : ToyMainState M}
    {steps : List (ToyMainState M × ToyMainAction M)}
    (run : M.ToyMainRun kind U D X st steps fin) (hdis : Disjoint U D)
    (hf : st.up.focus ⊆ st.up.remaining ∩ U)
    (marker : ToyMainState M × ToyMainAction M → Option M.Atom)
    (hmarker : ∀ entry ∈ steps, ∀ n, marker entry = some n → n ∈ entry.2.atoms) :
    (steps.filterMap marker).Nodup := by
  induction run with
  | nil => simp
  | @cons st st' fin op steps hstep tail ih =>
      have htail := ih (hstep.focus_subset hdis hf)
        (fun entry hmem => hmarker entry (List.mem_cons_of_mem _ hmem))
      cases hm : marker (st, op) with
      | none => simpa [hm] using htail
      | some n =>
          have hncut := hmarker (st, op) (by simp) n hm
          have hnnot : n ∉ steps.filterMap marker := by
            intro hn
            obtain ⟨entry, hentry, hent⟩ := List.mem_filterMap.mp hn
            have hncut' := hmarker entry (List.mem_cons_of_mem _ hentry) n hent
            obtain ⟨next, hnext⟩ := tail.entry_step entry hentry
            have hfentry := tail.entry_focus_subset hdis (hstep.focus_subset hdis hf) entry hentry
            have hnS := hnext.atoms_subset hfentry hncut'
            have hnnext := tail.entry_remaining_subset entry hentry hnS
            rw [hstep.remaining_eq] at hnnext
            exact (Finset.mem_sdiff.mp hnnext).2 hncut
          simpa [hm] using List.nodup_cons.mpr ⟨hnnot, htail⟩

/-- The upper atom of a degree-four event, including the split-pair exception. -/
noncomputable def ToyMainAction.fourMarker {M : RawIncidence}
    (op : ToyMainAction M) (st : UpState M) : Option M.Atom :=
  match op with
  | .upperSingle n => if M.degreeIn st.remaining n = 4 then some n else none
  | .upperSplitPair n _ => some n
  | _ => none

/-- The exact list of actual degree-four upper markers in operation order. -/
noncomputable def toyMainFourMarkers {M : RawIncidence}
    (steps : List (ToyMainState M × ToyMainAction M)) : List M.Atom :=
  steps.filterMap fun entry => entry.2.fourMarker entry.1.up

/-- Every marker refers to an atom of its actual macro cut. -/
theorem ToyMainAction.fourMarker_mem_atoms {M : RawIncidence}
    {op : ToyMainAction M} {st : UpState M} {n : M.Atom}
    (h : op.fourMarker st = some n) : n ∈ op.atoms := by
  cases op <;> simp only [fourMarker] at h
  all_goals try { cases h }
  · split at h
    · cases h
      simp [atoms]
    · cases h
  · cases h
    simp [atoms]

/-- A degree-four marker in model I is a focused degree-four upper atom. -/
theorem ToyMainStep.fourMarker_spec_modelI {M : RawIncidence}
    {U D X : Finset M.Atom} {st st' : ToyMainState M} {op : ToyMainAction M}
    (step : M.ToyMainStep .modelI U D X st op st')
    {n : M.Atom} (hn : op.fourMarker st.up = some n) :
    n ∈ st.up.focus ∧ M.degreeIn st.up.remaining n = 4 := by
  cases step with
  | cutTwoPlus hk => cases hk
  | upperSingle _ hhigh _ =>
      simp only [ToyMainAction.fourMarker] at hn
      split at hn
      · cases hn
        exact ⟨hhigh.1, by assumption⟩
      · cases hn
  | upperSplitPair _ hhigh _ _ _ h4 =>
      simp only [ToyMainAction.fourMarker, Option.some.injEq] at hn
      subst n
      exact ⟨hhigh.1, h4⟩
  | choosePlus hk => cases hk
  | choosePlusAny hk => cases hk
  | _ => simp [ToyMainAction.fourMarker] at hn

/-- The model-I upper graph has at most one childless atom: its actual
component paths join any two candidates, and each atom has at most one upper child. -/
theorem ToyModelI.childless_unique {M : RawIncidence}
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hbottom : M.AtomsHaveTwoBottomPorts)
    {orientation : M.BondOrientationWellFormed} {U D : Finset M.Atom} {rho : ℕ}
    (model : M.ToyModelI orientation U D rho)
    {a b : M.Atom} (ha : a ∈ U) (hb : b ∈ U)
    (haChild : ∀ c ∈ U, ¬ M.Parent a c) (hbChild : ∀ c ∈ U, ¬ M.Parent b c) : a = b := by
  have hchild : ∀ n ∈ U, ∀ c ∈ U, ∀ d ∈ U, M.Parent n c → M.Parent n d → c = d := by
    intro n hn c hc d hd hnc hnd
    apply M.toyX_child_unique hpath hacyclic model.1.cMolecule hbottom orientation model.1.disjoint (n := n) (a := c) (b := d)
    · rwa [model.toyX_eq]
    · rwa [model.toyX_eq]
    · rwa [model.toyX_eq]
    · exact hnc
    · exact hnd
  have hab := (M.bondSimpleGraph_reachable_iff U (⟨a, ha⟩ : M.AtomIn U) ⟨b, hb⟩).mp
    (model.1.upperTree.1.preconnected ⟨a, ha⟩ ⟨b, hb⟩)
  exact congrArg Subtype.val (M.toy_childless_eq_of_same_component hchild
    ⟨a, ha⟩ ⟨b, hb⟩ hab haChild hbChild)

/-- Every actual degree-four event in model I comes from the same original
childless upper atom. -/
theorem ToyMainRun.fourMarkers_same_modelI {M : RawIncidence}
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (htop : M.AtomsHaveTwoTopPorts) (hbottom : M.AtomsHaveTwoBottomPorts)
    {orientation : M.BondOrientationWellFormed} {U D X : Finset M.Atom} {rho : ℕ}
    (model : M.ToyModelI orientation U D rho)
    {st fin : ToyMainState M} {steps : List (ToyMainState M × ToyMainAction M)}
    (run : M.ToyMainRun .modelI U D X st steps fin)
    (hf : st.up.focus ⊆ st.up.remaining ∩ U)
    (hlow : ∀ n ∈ st.up.focus, M.IsLowestIn (st.up.remaining ∩ U) n)
    {a b : M.Atom} (ha : a ∈ toyMainFourMarkers steps)
    (hb : b ∈ toyMainFourMarkers steps) : a = b := by
  have spec (n : M.Atom) (hn : n ∈ toyMainFourMarkers steps) :
      n ∈ U ∧ ∀ c ∈ U, ¬ M.Parent n c := by
    obtain ⟨entry, hentry, hmark⟩ := List.mem_filterMap.mp hn
    obtain ⟨next, hstep⟩ := run.entry_step entry hentry
    have hnSpec := hstep.fourMarker_spec_modelI hmark
    have hinv := run.modelI_entry_invariant model.1.disjoint hf hlow entry hentry
    exact ⟨(Finset.mem_inter.mp (hinv.1 hnSpec.1)).2,
      M.toy_lowest_four_childless hpath hacyclic model.1.cMolecule htop hbottom
        (hinv.2 n hnSpec.1) hnSpec.2⟩
  exact model.childless_unique hpath hacyclic hbottom
    (spec a ha).1 (spec b hb).1 (spec a ha).2 (spec b hb).2

/-- At most one actual degree-four event occurs in model I, counting both
actual `{4}` outputs and degree-four split-pair exceptions. -/
theorem ToyMainRun.fourMarkers_length_le_one_modelI {M : RawIncidence}
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (htop : M.AtomsHaveTwoTopPorts) (hbottom : M.AtomsHaveTwoBottomPorts)
    {orientation : M.BondOrientationWellFormed} {U D X : Finset M.Atom} {rho : ℕ}
    (model : M.ToyModelI orientation U D rho)
    {st fin : ToyMainState M} {steps : List (ToyMainState M × ToyMainAction M)}
    (run : M.ToyMainRun .modelI U D X st steps fin)
    (hf : st.up.focus ⊆ st.up.remaining ∩ U)
    (hlow : ∀ n ∈ st.up.focus, M.IsLowestIn (st.up.remaining ∩ U) n) :
    (toyMainFourMarkers steps).length ≤ 1 := by
  have hn := run.removed_marker_nodup model.1.disjoint hf
    (fun entry => entry.2.fourMarker entry.1.up)
    (fun _ _ _ hm => ToyMainAction.fourMarker_mem_atoms hm)
  change (toyMainFourMarkers steps).Nodup at hn
  cases heq : toyMainFourMarkers steps with
  | nil => simp
  | cons a rest =>
      cases rest with
      | nil => simp
      | cons b rest =>
          have hab := run.fourMarkers_same_modelI hpath hacyclic htop hbottom model hf hlow
            (show a ∈ toyMainFourMarkers steps by simp [heq])
            (show b ∈ toyMainFourMarkers steps by simp [heq])
          rw [heq] at hn
          exact False.elim ((List.nodup_cons.mp hn).1 (by simp [hab]))

/-- The split cross-pair operation label used for the paper's exceptions. -/
def ToyMainAction.isSplitPair {M : RawIncidence} : ToyMainAction M → Bool
  | .upperSplitPair _ _ => true
  | _ => false

/-- Degree-four markers count actual four outputs and split-pair events,
with their original operation identities and order retained. -/
theorem toyMainFourMarkers_length (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hC : M.IsCMolecule)
    (steps : List (ToyMainState M × ToyMainAction M)) :
    (toyMainFourMarkers steps).length =
      (steps.filter fun entry => entry.2.isFourEvent entry.1.up).length +
      (steps.filter fun entry => entry.2.isSplitPair).length := by
  induction steps with
  | nil => simp [toyMainFourMarkers]
  | cons entry rest ih =>
      obtain ⟨st, op⟩ := entry
      simp only [toyMainFourMarkers] at ih ⊢
      cases op with
      | upperSingle n =>
          by_cases h4 : M.degreeIn st.up.remaining n = 4
          all_goals
            simp [ToyMainAction.fourMarker, ToyMainAction.isFourEvent,
              ToyMainAction.isSplitPair, M.toy_singleton_four_iff_degree hpath hC, h4] at ih ⊢
            omega
      | _ =>
          simp [ToyMainAction.fourMarker, ToyMainAction.isFourEvent,
            ToyMainAction.isSplitPair] at ih ⊢
          omega

/-- If every initial atom has degree four, the first actual cut in any
completed main execution produces a four singleton. All other nonempty
operation labels require a degree-three atom (or a degree-two priority cut). -/
theorem ToyMainRun.exists_fourEvent_of_initial_four {M : RawIncidence}
    (hpath : M.LinePathWellFormed) (hC : M.IsCMolecule)
    (h4 : ∀ n : M.Atom, M.degreeIn Finset.univ n = 4)
    (hne : (Finset.univ : Finset M.Atom).Nonempty)
    {kind : ToyMainKind} {U D X : Finset M.Atom}
    {st fin : ToyMainState M} {steps : List (ToyMainState M × ToyMainAction M)}
    (run : M.ToyMainRun kind U D X st steps fin)
    (hst : st.up.remaining = Finset.univ) (hfin : fin.up.remaining = ∅) :
    ∃ entry ∈ steps, entry.2.isFourEvent entry.1.up = true := by
  induction run with
  | nil =>
      have : (Finset.univ : Finset M.Atom) = ∅ := hst.symm.trans hfin
      exact False.elim (hne.ne_empty this)
  | @cons st st' fin op steps hstep tail ih =>
      cases op with
      | bookkeeping =>
          have hst' : st'.up.remaining = Finset.univ := by
            rw [hstep.remaining_eq]
            simp [ToyMainAction.atoms, hst]
          obtain ⟨entry, hentry, hfour⟩ := ih hst' hfin
          exact ⟨entry, List.mem_cons_of_mem _ hentry, hfour⟩
      | upperSingle n =>
          refine ⟨(st, .upperSingle n), by simp, ?_⟩
          simp [ToyMainAction.isFourEvent, M.toy_singleton_four_iff_degree hpath hC, hst, h4]
      | upperPair n m =>
          cases hstep with
          | upperPair _ _ _ _ hm3 _ =>
              rw [hst, h4] at hm3
              contradiction
      | upperSplitPair n m =>
          cases hstep with
          | upperSplitPair _ _ _ _ hm3 _ =>
              rw [hst, h4] at hm3
              contradiction
      | lowerSingle n =>
          cases hstep with
          | finalLowerSingle _ _ _ _ _ hn3 =>
              rw [hst, h4] at hn3
              contradiction
      | lowerGreedy op =>
          cases hstep with
          | greedy _ hop =>
              cases op with
              | pair r s =>
                  have hr3 := hop.2.2.2.2.1
                  rw [hst, h4] at hr3
                  contradiction
              | triple r s t =>
                  have hr3 := hop.2.2.2.2.2.2.2.2.2.1
                  rw [hst, h4] at hr3
                  contradiction

/-- Equation (11.3): a completed model-I execution has exactly one actual
`{4}` output and no degree-four split-pair exceptions. -/
theorem ToyMainRun.four_and_no_split_modelI {M : RawIncidence}
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (htop : M.AtomsHaveTwoTopPorts) (hbottom : M.AtomsHaveTwoBottomPorts)
    {orientation : M.BondOrientationWellFormed} {U D X : Finset M.Atom} {rho : ℕ}
    (model : M.ToyModelI orientation U D rho)
    {fin : ToyMainState M} {steps : List (ToyMainState M × ToyMainAction M)}
    (run : M.ToyMainRun .modelI U D X (M.toyMainInitial) steps fin)
    (hfin : fin.up.remaining = ∅) :
    M.toyUpCount M.PieceIsFour (toyMainEntries steps) = 1 ∧
      (steps.filter fun entry => entry.2.isSplitPair).length = 0 := by
  have hf : M.toyMainInitial.up.focus ⊆ M.toyMainInitial.up.remaining ∩ U := by
    simp [toyMainInitial, initialUpState]
  have hlow : ∀ n ∈ M.toyMainInitial.up.focus,
      M.IsLowestIn (M.toyMainInitial.up.remaining ∩ U) n := by
    simp [toyMainInitial, initialUpState]
  have hbound := run.fourMarkers_length_le_one_modelI hpath hacyclic htop hbottom model hf hlow
  rw [M.toyMainFourMarkers_length hpath model.1.cMolecule] at hbound
  have h4 (n : M.Atom) : M.degreeIn Finset.univ n = 4 :=
    (M.degreeIn_univ_eq_degree hpath hacyclic n).trans
      ((M.forall_degree_eq_four_iff_isFull hpath hacyclic htop hbottom).mpr model.1.full n)
  obtain ⟨a⟩ := model.1.upperTree.1.nonempty
  have hne : (Finset.univ : Finset M.Atom).Nonempty := ⟨a.1, Finset.mem_univ _⟩
  obtain ⟨entry, hentry, hfour⟩ := run.exists_fourEvent_of_initial_four hpath model.1.cMolecule
    h4 hne rfl hfin
  have hmem : entry ∈ steps.filter (fun entry => entry.2.isFourEvent entry.1.up) :=
    List.mem_filter.mpr ⟨hentry, hfour⟩
  have hpos : 0 < (steps.filter fun entry => entry.2.isFourEvent entry.1.up).length :=
    List.length_pos_iff.mpr (List.ne_nil_of_mem hmem)
  have hcount := run.refinement_four_count hpath hacyclic model.1.cMolecule
    model.1.noTwoOvSegments model.1.disjoint hf
  omega

/-- Every recorded model-I operation is free of the split-pair exception. -/
theorem ToyMainRun.no_split_modelI {M : RawIncidence}
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (htop : M.AtomsHaveTwoTopPorts) (hbottom : M.AtomsHaveTwoBottomPorts)
    {orientation : M.BondOrientationWellFormed} {U D X : Finset M.Atom} {rho : ℕ}
    (model : M.ToyModelI orientation U D rho)
    {fin : ToyMainState M} {steps : List (ToyMainState M × ToyMainAction M)}
    (run : M.ToyMainRun .modelI U D X (M.toyMainInitial) steps fin)
    (hfin : fin.up.remaining = ∅) :
    ∀ entry ∈ steps, ∀ n m, entry.2 ≠ .upperSplitPair n m := by
  have hzero := (run.four_and_no_split_modelI hpath hacyclic htop hbottom model hfin).2
  intro entry hentry n m heq
  have hmem : entry ∈ steps.filter (fun entry => entry.2.isSplitPair) := by
    apply List.mem_filter.mpr
    exact ⟨hentry, by simp [heq, ToyMainAction.isSplitPair]⟩
  have hempty := List.length_eq_zero_iff.mp hzero
  rw [hempty] at hmem
  exact List.not_mem_nil hmem

end Boltzmann.Molecule.RawIncidence
