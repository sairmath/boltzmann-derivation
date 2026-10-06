module

public import Boltzmann.Molecule.Cutting.Prop1218ActualFixedFullComponents
public import Boltzmann.Molecule.Cutting.Prop1218ActualFreeOutputDeletion
public import Boltzmann.Molecule.Cutting.Prop1218StageFourSecondFreePorts
public import Boltzmann.Molecule.Cutting.Prop1218StageOneCleanup

/-!
# The two layers on the actual Stage 4 free complement

Cutting upper atoms as fixed retains a genuine standalone free output.
Its whole atom carrier is partitioned by the literal original upper/lower
labels. Its degrees and C-fixed ends are inherited from the source whole
state, and its parent paths cannot reverse the original layer direction.
Every lower atom is retained under the same literal decoder.

Forest and good-connection conclusions require further graph arguments;
the direction and degree conclusions here do not assume those outputs.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

open MoleculeData.GeneralCutComponents

/-- The original layer labels partition the whole actual free complement.
This is the existing UD partition structure on the new native carrier. -/
noncomputable def p1218_stageFour_free_partition
    (data : MoleculeData) (wf : data.WellFormed)
    (U : data.incidence.proposition1217UD) (whole : U.state = Finset.univ)
    (A : Finset data.incidence.Atom) :
    (generalCutOutputData data wf Aᶜ true).incidence.proposition1217UD := by
  classical
  let free := generalCutOutputData data wf Aᶜ true
  let atoms := generalCutOutputAtomEquiv data wf Aᶜ true
  exact {
    state := Finset.univ
    upper := Finset.univ.filter (fun a => (atoms a).val ∈ U.upper)
    lower := Finset.univ.filter (fun a => (atoms a).val ∈ U.lower)
    union_eq := by
      ext a
      have member : (atoms a).val ∈ U.upper ∪ U.lower := by
        rw [U.union_eq, whole]
        exact Finset.mem_univ _
      simpa only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        iff_true] using Finset.mem_union.mp member
    disjoint_parts := Finset.disjoint_left.mpr (fun a upper lower =>
      Finset.disjoint_left.mp U.disjoint_parts
        (Finset.mem_filter.mp upper).2 (Finset.mem_filter.mp lower).2) }

/-- Local UD direction, degrees, and upper fixed-end invariants on any
actual free selection, including lower-component cleanup. -/
theorem p1218_actual_free_partition_local_invariants
    (data : MoleculeData) (wf : data.WellFormed)
    {hbond : data.incidence.BondOrientationWellFormed}
    (U : data.incidence.proposition1217UD) (whole : U.state = Finset.univ)
    (ud : data.incidence.proposition1217IsUDMolecule hbond U)
    (noTop : data.incidence.NoCTopFixedEndIn U.state U.upper)
    (A : Finset data.incidence.Atom) :
    let free := generalCutOutputData data wf Aᶜ true
    let atoms := generalCutOutputAtomEquiv data wf Aᶜ true
    let W := p1218_stageFour_free_partition data wf U whole A
    (∀ a : free.incidence.Atom,
      free.incidence.degreeIn W.state a = data.incidence.degreeIn U.state (atoms a).val) ∧
    (∀ a ∈ W.lower, ∀ b ∈ W.upper, ¬ free.incidence.Parent a b) ∧
    free.incidence.NoCTopFixedEndIn W.state W.upper ∧
    (∀ a ∈ W.upper, free.incidence.degreeIn W.state a ≠ 2) ∧
    (∀ a ∈ W.lower, free.incidence.degreeIn W.state a ≠ 2) := by
  classical
  let M := data.incidence
  let free := generalCutOutputData data wf Aᶜ true
  let atoms := generalCutOutputAtomEquiv data wf Aᶜ true
  let ports := generalCutOutputPortEquiv data wf Aᶜ true
  let W := p1218_stageFour_free_partition data wf U whole A
  have upper (a : free.incidence.Atom) : a ∈ W.upper ↔ (atoms a).val ∈ U.upper := by
    change a ∈ Finset.univ.filter (fun b => (atoms b).val ∈ U.upper) ↔ _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have lower (a : free.incidence.Atom) : a ∈ W.lower ↔ (atoms a).val ∈ U.lower := by
    change a ∈ Finset.univ.filter (fun b => (atoms b).val ∈ U.lower) ↔ _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have degree (a : free.incidence.Atom) :
      free.incidence.degreeIn W.state a = M.degreeIn U.state (atoms a).val := by
    have same := p1218_actual_free_output_degree_sdiff data wf Aᶜ ∅ (Finset.empty_subset _) a
    rw [whole]
    change free.incidence.degreeIn Finset.univ a = M.degreeIn Finset.univ (atoms a).val
    simpa only [Finset.notMem_empty, not_false_eq_true, Finset.filter_true,
      Finset.sdiff_empty] using same
  have lowerPath {a b : M.Atom} (path : Relation.TransGen M.Parent a b) :
      a ∈ U.lower → b ∈ U.lower := by
    induction path with
    | single parent =>
        intro member
        exact p1218_lower_of_parent_in_state ud.2.2.2.2 member
          (by rw [whole]; exact Finset.mem_univ _) parent
    | tail _ parent ih =>
        intro member
        exact p1218_lower_of_parent_in_state ud.2.2.2.2 (ih member)
          (by rw [whole]; exact Finset.mem_univ _) parent
  have noReverse : ∀ a ∈ W.lower, ∀ b ∈ W.upper, ¬ free.incidence.Parent a b := by
    intro a ha b hb parent
    have path := p1218_actual_output_parent_original_path data wf Aᶜ true a b parent
    exact Finset.disjoint_left.mp U.disjoint_parts ((upper b).mp hb)
      (lowerPath path ((lower a).mp ha))
  obtain ⟨kind, owner, _, side, _⟩ := p1218_actual_output_literal_decoders data wf Aᶜ true
  have nativeNoTop : free.incidence.NoCTopFixedEndIn W.state W.upper := by
    intro p member pKind pSide isFixed
    have originalMember : M.portAtom (ports p).val ∈ U.upper := by
      rw [owner]
      exact (upper _).mp member
    have originalKind : M.atomKind (M.portAtom (ports p).val) = .C := by
      rw [owner, ← kind]
      exact pKind
    have originalSide : M.portSide (ports p).val = .top := (side p).symm.trans pSide
    have law := p1218_actual_free_output_fixed_sdiff_iff data wf Aᶜ ∅ (Finset.empty_subset _) p
    have originalFixed : M.portForm U.state (ports p).val = .nonemptyEnd .fixed := by
      rw [whole]
      apply (show free.incidence.portForm W.state p = .nonemptyEnd .fixed ↔
          M.portForm Finset.univ (ports p).val = .nonemptyEnd .fixed from ?_).mp isFixed
      change free.incidence.portForm Finset.univ p = .nonemptyEnd .fixed ↔
        M.portForm Finset.univ (ports p).val = .nonemptyEnd .fixed
      simpa only [Finset.notMem_empty, not_false_eq_true, Finset.filter_true,
        Finset.sdiff_empty] using law
    exact noTop (ports p).val originalMember originalKind originalSide originalFixed
  refine ⟨degree, noReverse, nativeNoTop, ?_, ?_⟩
  · intro a member
    rw [degree]
    exact ud.2.2.1 _ ((upper a).mp member)
  · intro a member
    rw [degree]
    exact ud.2.2.2.1 _ ((lower a).mp member)

/-- The actual free complement preserves the original degree at every
retained atom, the upper no-top condition, absence of degree two in both
layers, and the lower-to-upper direction prohibition. The lower atom
equivalence is the literal actual-output decoder. -/
theorem p1218_stageFour_free_partition_direction_degrees
    (data : MoleculeData) (wf : data.WellFormed)
    {hbond : data.incidence.BondOrientationWellFormed}
    (U : data.incidence.proposition1217UD) (whole : U.state = Finset.univ)
    (ud : data.incidence.proposition1217IsUDMolecule hbond U)
    (noTop : data.incidence.NoCTopFixedEndIn U.state U.upper)
    (A : Finset data.incidence.Atom) (inside : A ⊆ U.upper) :
    let free := generalCutOutputData data wf Aᶜ true
    let atoms := generalCutOutputAtomEquiv data wf Aᶜ true
    let W := p1218_stageFour_free_partition data wf U whole A
    (∀ a : free.incidence.Atom,
      free.incidence.degreeIn W.state a = data.incidence.degreeIn U.state (atoms a).val) ∧
    (∀ a ∈ W.lower, ∀ b ∈ W.upper, ¬ free.incidence.Parent a b) ∧
    free.incidence.NoCTopFixedEndIn W.state W.upper ∧
    (∀ a ∈ W.upper, free.incidence.degreeIn W.state a ≠ 2) ∧
    (∀ a ∈ W.lower, free.incidence.degreeIn W.state a ≠ 2) ∧
    ∃ lowerEquiv : {a : free.incidence.Atom // a ∈ W.lower} ≃
        {a : data.incidence.Atom // a ∈ U.lower},
      ∀ a, (lowerEquiv a).val = (atoms a.val).val := by
  classical
  intro free atoms W
  let M := data.incidence
  have lower (a : free.incidence.Atom) : a ∈ W.lower ↔ (atoms a).val ∈ U.lower := by
    change a ∈ Finset.univ.filter (fun b => (atoms b).val ∈ U.lower) ↔ _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  obtain ⟨degree, noReverse, nativeNoTop, upperDegrees, lowerDegrees⟩ :=
    p1218_actual_free_partition_local_invariants data wf U whole ud noTop A
  refine ⟨degree, noReverse, nativeNoTop, upperDegrees, lowerDegrees, ?_⟩
  let decode : {a : free.incidence.Atom // a ∈ W.lower} →
      {a : M.Atom // a ∈ U.lower} :=
    fun a => ⟨(atoms a.val).val, (lower a.val).mp a.property⟩
  have injective : Function.Injective decode := by
    intro a b equal
    apply Subtype.ext
    apply atoms.injective
    apply Subtype.ext
    have same := congrArg (fun c : {a : M.Atom // a ∈ U.lower} => c.val) equal
    exact same
  have surjective : Function.Surjective decode := by
    intro b
    have retained : decide (b.val ∈ Aᶜ) = true := by
      apply decide_eq_true
      exact Finset.mem_compl.mpr (fun removed =>
        Finset.disjoint_left.mp U.disjoint_parts (inside removed) b.property)
    let a := atoms.symm ⟨b.val, retained⟩
    have same : (atoms a).val = b.val := congrArg Subtype.val (atoms.apply_symm_apply _)
    have member : a ∈ W.lower := (lower a).mpr (same.symm ▸ b.property)
    exact ⟨⟨a, member⟩, Subtype.ext same⟩
  exact ⟨Equiv.ofBijective decode ⟨injective, surjective⟩, fun _ => rfl⟩

end Boltzmann.Molecule.RawIncidence
