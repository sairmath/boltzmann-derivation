module

public import Boltzmann.Molecule.Cutting.Prop132UpperBrokenLabels

/-!
# Exact original crossing-label accounting along a recorded Run

Intact labels decrease under actual whole-state restriction. Their
successive losses telescope along the same chronological run, also after
restriction to any fixed original label family. An exhausted upper layer
has no surviving original crossing labels.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}
attribute [local instance] Classical.propDecidable

/-- Surviving original crossing labels decrease with the whole state. -/
theorem p132_intact_labels_mono (source : M.proposition1217UD)
    {S T : Finset M.Atom} (subset : T ⊆ S) :
    M.proposition132IntactLabels source T ⊆ M.proposition132IntactLabels source S := by
  intro label member
  obtain ⟨original, e, equal, intact⟩ := Finset.mem_filter.mp member
  exact Finset.mem_filter.mpr ⟨original, e, equal, intact.mono subset⟩

/-- All original crossing labels are intact at the original source. -/
theorem p132_intact_labels_at_source (source : M.proposition1217UD) :
    M.proposition132IntactLabels source source.state = M.proposition132CrossingLabels source := by
  classical
  apply Finset.filter_eq_self.mpr
  intro label member
  obtain ⟨e, he, equal⟩ := Finset.mem_image.mp member
  exact ⟨e, equal, (Finset.mem_filter.mp he).2.1⟩

/-- Once the literally restricted original upper carrier is empty, no
original upper-crossing label can remain intact. -/
theorem p132_intact_labels_empty_of_upper_empty
    {source current : M.proposition1217UD}
    (upper : current.upper = source.upper ∩ current.state) (empty : current.upper = ∅) :
    M.proposition132IntactLabels source current.state = ∅ := by
  classical
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro label member
  obtain ⟨original, e, eLabel, intact⟩ := Finset.mem_filter.mp member
  obtain ⟨f, hf, fLabel⟩ := Finset.mem_image.mp original
  obtain ⟨_, _, _, _, _, x, xUpper, onF⟩ := Finset.mem_filter.mp hf
  have same := (p1218_boundary_segmentOf_eq f e).mp (fLabel.trans eLabel.symm)
  have onE : x ∈ M.segmentAtoms e := M.segmentAtoms_congr same ▸ onF
  have currentUpper : x ∈ current.upper := by rw [upper]; exact Finset.mem_inter.mpr ⟨xUpper, intact onE⟩
  rw [empty] at currentUpper
  exact Finset.notMem_empty x currentUpper

private theorem one_step_accounting (source : M.proposition1217UD)
    (S B : Finset M.Atom) (labels : Finset M.MaximalOvSegment) :
    (M.proposition132BrokenAtCut source S B ∩ labels).card +
      (M.proposition132IntactLabels source (S \ B) ∩ labels).card =
        (M.proposition132IntactLabels source S ∩ labels).card := by
  classical
  have subset : M.proposition132IntactLabels source (S \ B) ∩ labels ⊆
      M.proposition132IntactLabels source S ∩ labels :=
    Finset.inter_subset_inter (p132_intact_labels_mono source Finset.sdiff_subset) (Finset.Subset.refl _)
  have equal : M.proposition132BrokenAtCut source S B ∩ labels =
      (M.proposition132IntactLabels source S ∩ labels) \
        (M.proposition132IntactLabels source (S \ B) ∩ labels) := by
    ext label
    simp only [proposition132BrokenAtCut, Finset.mem_inter, Finset.mem_sdiff]
    tauto
  rw [equal]
  exact Finset.card_sdiff_add_card_eq_card subset

private theorem chain_accounting (source : M.proposition1217UD)
    (labels : Finset M.MaximalOvSegment)
    {steps : List (Finset M.Atom × Finset M.Atom)} {S : Finset M.Atom}
    (chain : steps.IsChain fun s t => t.1 = s.1 \ s.2)
    (head : ∀ sa ∈ steps.head?, sa.1 = S) :
    (steps.map (fun sa => (M.proposition132BrokenAtCut source sa.1 sa.2 ∩ labels).card)).sum +
      (M.proposition132IntactLabels source (M.proposition1217Remaining S steps) ∩ labels).card =
        (M.proposition132IntactLabels source S ∩ labels).card := by
  induction steps generalizing S with
  | nil => simp [proposition1217Remaining]
  | cons sa rest ih =>
      have state : sa.1 = S := head sa (by simp)
      obtain ⟨link, tail⟩ := List.isChain_cons.mp chain
      have restCount := ih tail link
      have firstCount := one_step_accounting source sa.1 sa.2 labels
      rw [← state]
      change (M.proposition132BrokenAtCut source sa.1 sa.2 ∩ labels).card +
        (rest.map (fun sa => (M.proposition132BrokenAtCut source sa.1 sa.2 ∩ labels).card)).sum +
        (M.proposition132IntactLabels source (M.proposition1217Remaining (sa.1 \ sa.2) rest) ∩ labels).card = _
      omega

/-- Sum the actual newly broken labels along this same recorded Run.
Every label is counted once, and any fixed source subfamily may be used. -/
theorem p132_run_label_loss_accounting (source : M.proposition1217UD)
    (R : M.proposition1217Run) (labels : Finset M.MaximalOvSegment) :
    (R.steps.map (fun sa => (M.proposition132BrokenAtCut source sa.1 sa.2 ∩ labels).card)).sum +
      (M.proposition132IntactLabels source R.remaining ∩ labels).card =
        (M.proposition132IntactLabels source R.start ∩ labels).card :=
  chain_accounting source labels R.chain R.head

end Boltzmann.Molecule.RawIncidence
