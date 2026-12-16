module

public import Boltzmann.Molecule.ActualNormalThreeFixedFamily
public import Boltzmann.Molecule.Cutting.Lemma126

/-!
# An original live top port at the second actual O site

This is the port part of the first physical time branch in Definition 9.4.
The original record is the second literal remainder of a free piece, not
the remainder of the whole molecule on the second singleton. No earlier
record list, fixed-three correspondence or counted gain is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualEarlierOTopPort

open Classical
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutOutputFactors

noncomputable section

/-- An original O top port in a component of a full original molecule is
genuinely a bond or free end. Its live status is derived from the port form. -/
theorem o_top_port_live {M : RawIncidence}
    (path : M.LinePathWellFormed) (full : M.IsFull)
    (component : M.CutComponent) (port : M.Port)
    (member : M.portAtom port ∈ component.atoms)
    (kind : M.atomKind (M.portAtom port) = .O) (side : M.portSide port = .top) :
    component.IsLivePort port ∧
      (component.portForm port = .bond ∨
        component.portForm port = .nonemptyEnd .free) := by
  classical
  have form : component.portForm port = .bond ∨
      component.portForm port = .nonemptyEnd .free := by
    by_cases dead : component.dead (M.portEdge port)
    · right
      rw [component.portForm_of_dead dead]
      simp [RawIncidence.CutComponent.brokenForm, kind, side]
    · by_cases continues : component.Continues port
      · exact Or.inl (component.portForm_of_continues dead continues)
      · have notFixed :=
          RawIncidence.CutComponent.portForm_ne_fixed_of_not_dead M full component dead
        rw [component.portForm_of_outer dead continues] at notFixed ⊢
        cases old : M.edgeForm (M.portEdge port) with
        | bond =>
            exact Or.inr (by simp [RawIncidence.CutComponent.outerForm, old])
        | nonemptyEnd status =>
            cases status with
            | free =>
                exact Or.inr (by simp [RawIncidence.CutComponent.outerForm, old])
            | fixed =>
                exact False.elim (notFixed (by
                  simp [RawIncidence.CutComponent.outerForm, old]))
        | emptyEnd =>
            exact False.elim (M.edgeForm_portEdge_ne_emptyEnd path port old)
  refine ⟨⟨member, ?_⟩, form⟩
  rcases form with bond | free
  · simp [bond]
  · simp [free]

private abbrev freeOutput {source target : MoleculeData}
    (deletion : ODeletion source target) : MoleculeData :=
  generalCutOutputData source deletion.sourceWellFormed
    (Finset.univ.erase deletion.site.atom) true

/-- The second certified O site of the SAME actual free spine gives a
literal original top port, live in its original second-remainder record.
No native three-shape is needed for this strictly geometric conclusion. -/
theorem exists_decoded_second_top_live_port
    {source target secondTarget : MoleculeData} (first : ODeletion source target) :
    let A := freeOutput first
    ∀ (second : ODeletion A secondTarget) (_full : source.IsFull),
    let S₁ := Finset.univ.erase first.site.atom
    let n₂ := (generalCutOutputAtomEquiv source first.sourceWellFormed S₁ true
      second.site.atom).val
    let S₂ := S₁.erase n₂
    let Y := ((RawIncidence.CutComponent.whole source.incidence).piece S₁).remainder S₂
    Y.atoms = {n₂} ∧ source.incidence.atomKind n₂ = .O ∧
      ∃ port : A.incidence.Port,
        A.incidence.portAtom port = second.site.atom ∧
        A.incidence.portSide port = .top ∧
        let original := (generalCutOutputPortEquiv source first.sourceWellFormed
          S₁ true port).val
        source.incidence.portAtom original = n₂ ∧
        source.incidence.portSide original = .top ∧
        Y.IsLivePort original ∧
        (Y.portForm original = .bond ∨ Y.portForm original = .nonemptyEnd .free) := by
  classical
  intro A second full S₁ n₂ S₂ Y
  obtain ⟨port, atAtom, top, _⟩ := A.incidence.exists_port_of_edgeAtAtomOnSide
    second.site.first.serial.2.1
  let original := (generalCutOutputPortEquiv source first.sourceWellFormed S₁ true port).val
  let restriction := generalCutOutputRealization source first.sourceWellFormed S₁ true
  have atomRead : source.incidence.portAtom original = n₂ := by
    have same : (restriction.portEquiv.symm port).atom =
        restriction.atomEquiv.symm (A.incidence.portAtom port) := by
      apply restriction.atomEquiv.injective
      rw [← restriction.portAtom_map, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    have read := congrArg Subtype.val same
    change source.incidence.portAtom original =
      (generalCutOutputAtomEquiv source first.sourceWellFormed S₁ true
        (A.incidence.portAtom port)).val at read
    simpa only [atAtom] using read
  have sideRead : source.incidence.portSide original = .top := by
    have read := restriction.portSide_map (restriction.portEquiv.symm port)
    rw [Equiv.apply_symm_apply] at read
    exact read.symm.trans top
  have kind : source.incidence.atomKind n₂ = .O := by
    have read := generalCutOutput_atomKind source first.sourceWellFormed S₁ true
      second.site.atom
    change A.incidence.atomKind second.site.atom = source.incidence.atomKind n₂ at read
    exact read.symm.trans second.site.isO
  have member : n₂ ∈ S₁ := of_decide_eq_true
    (generalCutOutputAtomEquiv source first.sourceWellFormed S₁ true second.site.atom).property
  have atoms : Y.atoms = {n₂} := by
    change S₁ \ S₁.erase n₂ = {n₂}
    ext atom
    simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_singleton]
    constructor
    · rintro ⟨inside, outside⟩
      by_contra different
      exact outside ⟨different, inside⟩
    · intro equal
      subst atom
      exact ⟨member, fun removed => removed.1 rfl⟩
  have inY : source.incidence.portAtom original ∈ Y.atoms := by
    rw [atomRead, atoms]
    exact Finset.mem_singleton_self n₂
  have live := o_top_port_live first.sourceWellFormed.linePathWellFormed full
    Y original inY (by rw [atomRead]; exact kind) sideRead
  exact ⟨atoms, kind, port, atAtom, top, atomRead, sideRead, live⟩

end

end Boltzmann.Molecule.ActualEarlierOTopPort
