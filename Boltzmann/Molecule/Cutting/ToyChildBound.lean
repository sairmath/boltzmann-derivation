module

public import Boltzmann.Molecule.Cutting.ToyUp
public import Boltzmann.Molecule.Cutting.ToyComponents

/-!
# The local branching bound used in Lemma 11.16

Locked source: arXiv:2408.07818v3, printed page 114.
Children are mapped to their actual bottom ports, with injectivity proved
from the line-path endpoint laws. The two top ports are disjoint from this
image and are non-fixed under the source's no-top-fixed-end hypothesis.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

attribute [local instance] Classical.propDecidable

/-- Every surviving child has a live bottom port at its parent, with the
original child endpoint on the same bond. -/
theorem toy_child_live_bottom_port (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hC : M.IsCMolecule) {S : Finset M.Atom} {n c : M.Atom}
    (hn : n ∈ S) (hc : c ∈ S) (hparent : M.Parent n c) :
    ∃ p : M.Port, M.portAtom p = n ∧ M.portSide p = .bottom ∧
      M.portForm S p = .bond ∧ M.EdgeAtAtomOnSide c .top (M.portEdge p) := by
  have hov := (M.toy_ovParentIn_iff hpath hacyclic hC).mpr ⟨hn, hc, hparent⟩
  obtain ⟨p, hpn, hside, hintact, _, hsees⟩ := hov
  obtain ⟨q, hqc, hqside, hseg, _⟩ := M.exists_top_port_of_seesAtom_bottom hside hsees
  have heq := (M.toy_sameMaximalOvSegment_iff hC).mp hseg
  have hbottom : M.EdgeAtAtomOnSide n .bottom (M.portEdge p) :=
    (M.edgeAtAtomOnSide_iff _ _ _).mpr ⟨p, hpn, hside, rfl⟩
  have htop : M.EdgeAtAtomOnSide c .top (M.portEdge p) :=
    (M.edgeAtAtomOnSide_iff _ _ _).mpr ⟨q, hqc, hqside, heq.symm⟩
  exact ⟨p, hpn, hside,
    (M.portForm_of_intact hintact).trans
      (M.parentVia_of_edgeAtAtomOnSide hpath hbottom htop).1, htop⟩

/-- The number of surviving children plus the two non-fixed top ports is
bounded by the actual degree in the cut state. -/
theorem toy_child_card_add_two_le_degree_at (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hC : M.IsCMolecule) (htop : M.AtomsHaveTwoTopPorts)
    {S : Finset M.Atom} {n : M.Atom} (hn : n ∈ S)
    (hNoTop : ∀ p : M.Port, M.portAtom p = n → M.portSide p = .top →
      M.portForm S p ≠ .nonemptyEnd .fixed) :
    (S.filter fun c => M.Parent n c).card + 2 ≤ M.degreeIn S n := by
  classical
  let children := S.filter fun c => M.Parent n c
  have hports (c : ↥children) : ∃ p : M.Port,
      M.portAtom p = n ∧ M.portSide p = .bottom ∧
        M.portForm S p = .bond ∧ M.EdgeAtAtomOnSide c.1 .top (M.portEdge p) :=
    M.toy_child_live_bottom_port hpath hacyclic hC hn
      (Finset.mem_filter.mp c.2).1 (Finset.mem_filter.mp c.2).2
  let f (c : ↥children) : M.Port := Classical.choose (hports c)
  have hf (c : ↥children) := Classical.choose_spec (hports c)
  have hinj : Function.Injective f := by
    intro c d h
    apply Subtype.ext
    have hfc : M.EdgeAtAtomOnSide c.1 .top (M.portEdge (f c)) := (hf c).2.2.2
    have hfd : M.EdgeAtAtomOnSide d.1 .top (M.portEdge (f d)) := (hf d).2.2.2
    rw [← h] at hfd
    exact hpath.eq_atom_of_edgeAtAtomOnSide hfc hfd
  have hmem (c : ↥children) :
      f c ∈ M.nonFixedPortsIn S n \ M.topPortsAt n := by
    apply Finset.mem_sdiff.mpr
    constructor
    · exact (M.mem_nonFixedPortsIn S n (f c)).mpr
        ⟨(hf c).1, by rw [(hf c).2.2.1]; exact EdgeForm.noConfusion⟩
    · intro h
      have hside : M.portSide (f c) = .top := ((M.mem_topPortsAt n (f c)).mp h).2
      have hbottom : M.portSide (f c) = .bottom := (hf c).2.1
      rw [hbottom] at hside
      exact Side.noConfusion hside
  have hcard : children.card ≤ (M.nonFixedPortsIn S n \ M.topPortsAt n).card := by
    have := Fintype.card_le_of_injective
      (fun c : ↥children => (⟨f c, hmem c⟩ : ↥(M.nonFixedPortsIn S n \ M.topPortsAt n)))
      (fun _ _ h => hinj (congrArg Subtype.val h))
    simpa only [Fintype.card_coe] using this
  have htopSubset : M.topPortsAt n ⊆ M.nonFixedPortsIn S n := by
    intro p hp
    have hp' := (M.mem_topPortsAt n p).mp hp
    exact (M.mem_nonFixedPortsIn S n p).mpr
      ⟨hp'.1, hNoTop p hp'.1 hp'.2⟩
  have hcount := Finset.card_sdiff_add_card_eq_card htopSubset
  rw [M.card_topPortsAt htop n] at hcount
  change children.card + 2 ≤ (M.nonFixedPortsIn S n).card
  omega

/-- The existing global no-top-fixed-end interface follows from the local
port statement at the selected atom. -/
theorem toy_child_card_add_two_le_degree (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hC : M.IsCMolecule) (htop : M.AtomsHaveTwoTopPorts)
    {S : Finset M.Atom} (hNoTop : M.NoCTopFixedEndIn S S)
    {n : M.Atom} (hn : n ∈ S) :
    (S.filter fun c => M.Parent n c).card + 2 ≤ M.degreeIn S n := by
  exact M.toy_child_card_add_two_le_degree_at hpath hacyclic hC htop hn
    (fun p hpatom hside => hNoTop p (hpatom ▸ hn) (hC _) hside)

/-- The exact local bound in the first case of Lemma 11.16: a marked
degree-three atom has at most one child, and a degree-four atom at most two. -/
theorem toy_child_mark_card_le_two (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hC : M.IsCMolecule) (htop : M.AtomsHaveTwoTopPorts)
    {S : Finset M.Atom} (hNoTop : M.NoCTopFixedEndIn S S)
    {n : M.Atom} (hn : n ∈ S)
    (hdeg : M.degreeIn S n = 3 ∨ M.degreeIn S n = 4) :
    (S.filter fun c => M.Parent n c).card +
      (if M.degreeIn S n = 3 then 1 else 0) ≤ 2 := by
  classical
  have := M.toy_child_card_add_two_le_degree hpath hacyclic hC htop hNoTop hn
  split_ifs <;> omega

/-- Lemma 11.16 on the original incidence carrier. The hypotheses are the
paper's degree and direction conditions plus the existing well-formedness
inputs. The proof constructs `A`; no selected-set existence is assumed.
Only connectedness, rather than the stronger tree hypothesis, is needed. -/
theorem toy_lemma1116 (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hC : M.IsCMolecule) (htop : M.AtomsHaveTwoTopPorts)
    (hNoTop : M.NoCTopFixedEndIn Finset.univ Finset.univ)
    (hconn : (M.bondSimpleGraph Finset.univ).Preconnected)
    (hdeg : ∀ n : M.Atom, M.degreeIn Finset.univ n = 3 ∨
      M.degreeIn Finset.univ n = 4)
    (hthree : 2 ≤ (M.toyDegreeThreeAtoms Finset.univ).card) :
    ∃ A : Finset M.Atom, M.ToyNoBottom A ∧
      (M.bondSimpleGraph A).Preconnected ∧
        (A ∩ M.toyDegreeThreeAtoms Finset.univ).card = 2 := by
  apply M.toy_exists_two_marked_noBottom hacyclic
    (M.toyDegreeThreeAtoms Finset.univ) hconn hthree
  intro n
  have h := M.toy_child_mark_card_le_two hpath hacyclic hC htop hNoTop
    (Finset.mem_univ n) (hdeg n)
  simpa only [toyChildren, mem_toyDegreeThreeAtoms, Finset.mem_univ,
    true_and] using h

end Boltzmann.Molecule.RawIncidence
