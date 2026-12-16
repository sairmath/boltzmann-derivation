module

public import Boltzmann.Molecule.Cutting.ToyRefinementNested

/-!
# Degrees and elementary shapes of actual nested toy pieces

All transports use the existing free-piece maps to the original atom and
port identities. Pointwise equality of the cut port forms gives equality
of the actual port fibers, and hence the existing degrees and shapes.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

attribute [local instance] Classical.propDecidable

/-- Pullback followed by the actual atom map recovers a retained atom set. -/
theorem toyRefinementAtoms_image (M : RawIncidence) {A C : Finset M.Atom}
    (hCA : C ⊆ A) :
    (M.toyRefinementAtoms A C).image (fun n => (M.toyFreeAtomEquiv A n).1) = C := by
  ext n
  constructor
  · rintro hn
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hn
    exact (M.mem_toyRefinementAtoms A C a).mp ha
  · intro hn
    let a := (M.toyFreeAtomEquiv A).symm ⟨n, hCA hn⟩
    have ha : (M.toyFreeAtomEquiv A a).1 = n :=
      congrArg Subtype.val ((M.toyFreeAtomEquiv A).apply_symm_apply _)
    exact Finset.mem_image.mpr ⟨a, (M.mem_toyRefinementAtoms A C a).mpr (ha.symm ▸ hn), ha⟩

/-- Equality of selected sets is transported by the actual injective atom map. -/
theorem toyRefinementAtoms_eq_iff (M : RawIncidence) {A C : Finset M.Atom}
    (hCA : C ⊆ A) (D : Finset (M.toyFreePiece A).Atom) :
    M.toyRefinementAtoms A C = D ↔
      C = D.image (fun n => (M.toyFreeAtomEquiv A n).1) := by
  constructor
  · intro h
    rw [← M.toyRefinementAtoms_image hCA, h]
  · intro h
    apply Finset.image_injective (M.toyFreeAtom_injective A)
    rw [M.toyRefinementAtoms_image hCA, h]

private theorem toyRefinement_singleton_property (M : RawIncidence)
    {A C : Finset M.Atom} (hCA : C ⊆ A)
    (P : (M.toyFreePiece A).Atom → Prop) (Q : M.Atom → Prop)
    (hP : ∀ n, (M.toyFreeAtomEquiv A n).1 ∈ C →
      (P n ↔ Q (M.toyFreeAtomEquiv A n).1)) :
    (∃ n, M.toyRefinementAtoms A C = {n} ∧ P n) ↔
      ∃ n, C = {n} ∧ Q n := by
  constructor
  · rintro ⟨n, hn, hp⟩
    have hc : C = {(M.toyFreeAtomEquiv A n).1} := by
      simpa only [Finset.image_singleton] using (M.toyRefinementAtoms_eq_iff hCA {n}).mp hn
    exact ⟨_, hc, (hP n (hc ▸ Finset.mem_singleton_self _)).mp hp⟩
  · rintro ⟨n, hn, hp⟩
    have hnC : n ∈ C := hn ▸ Finset.mem_singleton_self _
    let a := (M.toyFreeAtomEquiv A).symm ⟨n, hCA hnC⟩
    have ha : (M.toyFreeAtomEquiv A a).1 = n :=
      congrArg Subtype.val ((M.toyFreeAtomEquiv A).apply_symm_apply _)
    refine ⟨a, (M.toyRefinementAtoms_eq_iff hCA {a}).mpr ?_,
      (hP a (ha.symm ▸ hnC)).mpr (ha.symm ▸ hp)⟩
    simpa only [Finset.image_singleton, ha] using hn

private theorem toyRefinement_pair_property (M : RawIncidence)
    {A C : Finset M.Atom} (hCA : C ⊆ A)
    (P : (M.toyFreePiece A).Atom → (M.toyFreePiece A).Atom → Prop)
    (Q : M.Atom → M.Atom → Prop)
    (hP : ∀ m n, (M.toyFreeAtomEquiv A m).1 ∈ C →
      (M.toyFreeAtomEquiv A n).1 ∈ C →
      (P m n ↔ Q (M.toyFreeAtomEquiv A m).1 (M.toyFreeAtomEquiv A n).1)) :
    (∃ m n, m ≠ n ∧ M.toyRefinementAtoms A C = {m, n} ∧ P m n) ↔
      ∃ m n, m ≠ n ∧ C = {m, n} ∧ Q m n := by
  constructor
  · rintro ⟨m, n, hmn, hc, hp⟩
    have hc' : C = {(M.toyFreeAtomEquiv A m).1, (M.toyFreeAtomEquiv A n).1} := by
      simpa only [Finset.image_insert, Finset.image_singleton] using (M.toyRefinementAtoms_eq_iff hCA {m, n}).mp hc
    refine ⟨_, _, fun h => hmn (M.toyFreeAtom_injective A h), hc',
      (hP m n ?_ ?_).mp hp⟩ <;> simp [hc']
  · rintro ⟨m, n, hmn, hc, hp⟩
    have hmC : m ∈ C := by simp [hc]
    have hnC : n ∈ C := by simp [hc]
    let a := (M.toyFreeAtomEquiv A).symm ⟨m, hCA hmC⟩
    let b := (M.toyFreeAtomEquiv A).symm ⟨n, hCA hnC⟩
    have ha : (M.toyFreeAtomEquiv A a).1 = m :=
      congrArg Subtype.val ((M.toyFreeAtomEquiv A).apply_symm_apply _)
    have hb : (M.toyFreeAtomEquiv A b).1 = n :=
      congrArg Subtype.val ((M.toyFreeAtomEquiv A).apply_symm_apply _)
    refine ⟨a, b, ?_, (M.toyRefinementAtoms_eq_iff hCA {a, b}).mpr ?_,
      (hP a b (ha.symm ▸ hmC) (hb.symm ▸ hnC)).mpr ?_⟩
    · intro hab
      exact hmn (ha.symm.trans ((congrArg (fun x => (M.toyFreeAtomEquiv A x).1) hab).trans hb))
    · simpa only [Finset.image_insert, Finset.image_singleton, ha, hb] using hc
    · simpa only [ha, hb] using hp

section Forms

variable (M : RawIncidence) {S A T C Q : Finset M.Atom}
variable (hf : ∀ p : (M.toyRefinementPiece S A).Port,
  M.portAtom (M.toyFreePortEquiv A p).1 ∈ C →
    (M.toyRefinementPiece S A).piecePortForm
      (M.toyRefinementAtoms A T) (M.toyRefinementAtoms A C) p =
        M.piecePortForm Q C (M.toyFreePortEquiv A p).1)

include hf

/-- An arbitrary property of a piece form has exactly the corresponding
original port fiber, not just the same cardinality. -/
theorem toyRefinementPiece_piecePorts_image
    (P : EdgeForm → Prop) (n : (M.toyRefinementPiece S A).Atom)
    (hn : (M.toyFreeAtomEquiv A n).1 ∈ C) :
    (((M.toyRefinementPiece S A).portsAtAtom n).filter fun p =>
      P ((M.toyRefinementPiece S A).piecePortForm
        (M.toyRefinementAtoms A T) (M.toyRefinementAtoms A C) p)).image
          (fun p => (M.toyFreePortEquiv A p).1) =
      (M.portsAtAtom (M.toyFreeAtomEquiv A n).1).filter fun p =>
        P (M.piecePortForm Q C p) := by
  ext p
  constructor
  · intro hp
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨hqn, hP⟩ := Finset.mem_filter.mp hq
    have hqorig : M.portAtom (M.toyFreePortEquiv A q).1 =
        (M.toyFreeAtomEquiv A n).1 := by
      simpa only [toyRefinementPiece, M.toyFreePiece_portAtom] using
        congrArg (fun a => (M.toyFreeAtomEquiv A a).1)
          (((M.toyRefinementPiece S A).mem_portsAtAtom n q).mp hqn)
    exact Finset.mem_filter.mpr ⟨(M.mem_portsAtAtom _ _).mpr hqorig,
      (hf q (hqorig.symm ▸ hn)) ▸ hP⟩
  · intro hp
    obtain ⟨hpn, hP⟩ := Finset.mem_filter.mp hp
    have hp' := (M.mem_portsAtAtom _ _).mp hpn
    have hpA : p ∈ M.toyFreePiecePorts A :=
      (M.mem_toyFreePiecePorts A p).mpr (hp'.symm ▸ (M.toyFreeAtomEquiv A n).2)
    let q := (M.toyFreePortEquiv A).symm ⟨p, hpA⟩
    have hq : (M.toyFreePortEquiv A q).1 = p :=
      congrArg Subtype.val ((M.toyFreePortEquiv A).apply_symm_apply _)
    refine Finset.mem_image.mpr ⟨q, Finset.mem_filter.mpr ⟨?_, ?_⟩, hq⟩
    · apply ((M.toyRefinementPiece S A).mem_portsAtAtom _ _).mpr
      apply M.toyFreeAtom_injective A
      simpa only [toyRefinementPiece, M.toyFreePiece_portAtom, hq] using hp'
    · simpa only [hf q (hq.symm ▸ hp'.symm ▸ hn), hq] using hP

/-- Piece degree is preserved at each actual retained atom. -/
theorem toyRefinementPiece_degree_of_forms
    (n : (M.toyRefinementPiece S A).Atom) (hn : (M.toyFreeAtomEquiv A n).1 ∈ C) :
    (M.toyRefinementPiece S A).pieceDegree
      (M.toyRefinementAtoms A T) (M.toyRefinementAtoms A C) n =
        M.pieceDegree Q C (M.toyFreeAtomEquiv A n).1 := by
  have hi := M.toyRefinementPiece_piecePorts_image hf
    (fun f => f ≠ .nonemptyEnd .fixed) n hn
  have hi' : ((M.toyRefinementPiece S A).nonFixedPiecePortsIn
      (M.toyRefinementAtoms A T) (M.toyRefinementAtoms A C) n).image
    (fun p => (M.toyFreePortEquiv A p).1) =
      M.nonFixedPiecePortsIn Q C (M.toyFreeAtomEquiv A n).1 := by
    ext p
    simpa only [Finset.mem_image, mem_nonFixedPiecePortsIn, Finset.mem_filter, mem_portsAtAtom]
      using Finset.ext_iff.mp hi p
  unfold pieceDegree
  rw [← hi', Finset.card_image_of_injective _ (M.toyFreePort_injective A)]

/-- Fixed ends are identified port by port, including their original side. -/
theorem toyRefinementPiece_fixedPorts_image_of_forms
    (n : (M.toyRefinementPiece S A).Atom) (hn : (M.toyFreeAtomEquiv A n).1 ∈ C) :
    ((M.toyRefinementPiece S A).fixedPiecePortsAt
      (M.toyRefinementAtoms A T) (M.toyRefinementAtoms A C) n).image
        (fun p => (M.toyFreePortEquiv A p).1) =
      M.fixedPiecePortsAt Q C (M.toyFreeAtomEquiv A n).1 := by
  have hi := M.toyRefinementPiece_piecePorts_image hf (fun f => f = .nonemptyEnd .fixed) n hn
  ext p
  simpa only [Finset.mem_image, mem_fixedPiecePortsAt, Finset.mem_filter, mem_portsAtAtom]
    using Finset.ext_iff.mp hi p

theorem toyRefinementPiece_fixedSide_of_forms
    (n : (M.toyRefinementPiece S A).Atom) (hn : (M.toyFreeAtomEquiv A n).1 ∈ C)
    (side : Side) :
    (∀ p ∈ (M.toyRefinementPiece S A).fixedPiecePortsAt
      (M.toyRefinementAtoms A T) (M.toyRefinementAtoms A C) n,
        (M.toyRefinementPiece S A).portSide p = side) ↔
      ∀ p ∈ M.fixedPiecePortsAt Q C (M.toyFreeAtomEquiv A n).1,
        M.portSide p = side := by
  rw [← M.toyRefinementPiece_fixedPorts_image_of_forms hf n hn]
  simp only [Finset.forall_mem_image]
  rfl

theorem toyRefinementPiece_twoAt_of_forms (hC : M.IsCMolecule)
    (n : (M.toyRefinementPiece S A).Atom) (hn : (M.toyFreeAtomEquiv A n).1 ∈ C) :
    (M.toyRefinementPiece S A).PieceIsTwoAt
      (M.toyRefinementAtoms A T) (M.toyRefinementAtoms A C) n ↔
        M.PieceIsTwoAt Q C (M.toyFreeAtomEquiv A n).1 := by
  simp only [PieceIsTwoAt, M.toyRefinementPiece_degree_of_forms hf n hn,
    toyFreePiece_atomKind, hC _, true_implies, reduceCtorEq, false_implies, and_true,
    M.toyRefinementPiece_fixedSide_of_forms hf n hn]

theorem toyRefinementPiece_three_of_forms (hCA : C ⊆ A) :
    (M.toyRefinementPiece S A).PieceIsThree
      (M.toyRefinementAtoms A T) (M.toyRefinementAtoms A C) ↔
        M.PieceIsThree Q C := by
  apply M.toyRefinement_singleton_property hCA
  intro n hn
  rw [M.toyRefinementPiece_degree_of_forms hf n hn]

theorem toyRefinementPiece_four_of_forms (hCA : C ⊆ A) :
    (M.toyRefinementPiece S A).PieceIsFour
      (M.toyRefinementAtoms A T) (M.toyRefinementAtoms A C) ↔
        M.PieceIsFour Q C := by
  apply M.toyRefinement_singleton_property hCA
  intro n hn
  rw [M.toyRefinementPiece_degree_of_forms hf n hn]

theorem toyRefinementPiece_two_of_forms (hC : M.IsCMolecule) (hCA : C ⊆ A) :
    (M.toyRefinementPiece S A).PieceIsTwo
      (M.toyRefinementAtoms A T) (M.toyRefinementAtoms A C) ↔
        M.PieceIsTwo Q C := by
  apply M.toyRefinement_singleton_property hCA
  exact M.toyRefinementPiece_twoAt_of_forms hf hC

theorem toyRefinementPiece_bond_of_forms (hC : M.IsCMolecule)
    (m n : (M.toyRefinementPiece S A).Atom)
    (hm : (M.toyFreeAtomEquiv A m).1 ∈ C) (hn : (M.toyFreeAtomEquiv A n).1 ∈ C) :
    (M.toyRefinementPiece S A).PieceBondBetween
      (M.toyRefinementAtoms A T) (M.toyRefinementAtoms A C) m n ↔
        M.PieceBondBetween Q C (M.toyFreeAtomEquiv A m).1 (M.toyFreeAtomEquiv A n).1 := by
  constructor
  · rintro ⟨p, q, hpm, hqn, hpf, hqf, hps, hqs⟩
    have hp : M.portAtom (M.toyFreePortEquiv A p).1 = (M.toyFreeAtomEquiv A m).1 := by
      simpa only [toyRefinementPiece, M.toyFreePiece_portAtom] using
        congrArg (fun a => (M.toyFreeAtomEquiv A a).1) hpm
    have hq : M.portAtom (M.toyFreePortEquiv A q).1 = (M.toyFreeAtomEquiv A n).1 := by
      simpa only [toyRefinementPiece, M.toyFreePiece_portAtom] using
        congrArg (fun a => (M.toyFreeAtomEquiv A a).1) hqn
    exact ⟨_, _, hp, hq, (hf p (hp.symm ▸ hm)).symm.trans hpf,
      (hf q (hq.symm ▸ hn)).symm.trans hqf,
      (M.toyRefinementPiece_seesAtom hC S A p n).mp hps,
      (M.toyRefinementPiece_seesAtom hC S A q m).mp hqs⟩
  · rintro ⟨p, q, hpm, hqn, hpf, hqf, hps, hqs⟩
    have hpA : p ∈ M.toyFreePiecePorts A :=
      (M.mem_toyFreePiecePorts A p).mpr (hpm.symm ▸ (M.toyFreeAtomEquiv A m).2)
    have hqA : q ∈ M.toyFreePiecePorts A :=
      (M.mem_toyFreePiecePorts A q).mpr (hqn.symm ▸ (M.toyFreeAtomEquiv A n).2)
    let p' := (M.toyFreePortEquiv A).symm ⟨p, hpA⟩
    let q' := (M.toyFreePortEquiv A).symm ⟨q, hqA⟩
    have hp : (M.toyFreePortEquiv A p').1 = p :=
      congrArg Subtype.val ((M.toyFreePortEquiv A).apply_symm_apply _)
    have hq : (M.toyFreePortEquiv A q').1 = q :=
      congrArg Subtype.val ((M.toyFreePortEquiv A).apply_symm_apply _)
    refine ⟨p', q', M.toyFreeAtom_injective A ?_, M.toyFreeAtom_injective A ?_, ?_, ?_, ?_, ?_⟩
    · simpa only [toyRefinementPiece, M.toyFreePiece_portAtom, hp] using hpm
    · simpa only [toyRefinementPiece, M.toyFreePiece_portAtom, hq] using hqn
    · simpa only [hf p' (hp.symm ▸ hpm.symm ▸ hm), hp] using hpf
    · simpa only [hf q' (hq.symm ▸ hqn.symm ▸ hn), hq] using hqf
    · exact (M.toyRefinementPiece_seesAtom hC S A p' n).mpr (hp.symm ▸ hps)
    · exact (M.toyRefinementPiece_seesAtom hC S A q' m).mpr (hq.symm ▸ hqs)

theorem toyRefinementPiece_thirtyThree_of_forms (hC : M.IsCMolecule) (hCA : C ⊆ A) :
    (M.toyRefinementPiece S A).PieceIsThirtyThree
      (M.toyRefinementAtoms A T) (M.toyRefinementAtoms A C) ↔
        M.PieceIsThirtyThree Q C := by
  apply M.toyRefinement_pair_property hCA
  intro m n hm hn
  rw [M.toyRefinementPiece_bond_of_forms hf hC m n hm hn,
    M.toyRefinementPiece_degree_of_forms hf m hm,
    M.toyRefinementPiece_degree_of_forms hf n hn]

theorem toyRefinementPiece_fortyFour_of_forms (hC : M.IsCMolecule) (hCA : C ⊆ A) :
    (M.toyRefinementPiece S A).PieceIsFortyFour
      (M.toyRefinementAtoms A T) (M.toyRefinementAtoms A C) ↔
        M.PieceIsFortyFour Q C := by
  apply M.toyRefinement_pair_property hCA
  intro m n hm hn
  rw [M.toyRefinementPiece_bond_of_forms hf hC m n hm hn,
    M.toyRefinementPiece_degree_of_forms hf m hm,
    M.toyRefinementPiece_degree_of_forms hf n hn]

theorem toyRefinementPiece_elementary_of_forms (hC : M.IsCMolecule) (hCA : C ⊆ A) :
    (M.toyRefinementPiece S A).PieceIsElementary
      (M.toyRefinementAtoms A T) (M.toyRefinementAtoms A C) ↔
        M.PieceIsElementary Q C := by
  simp only [PieceIsElementary, M.toyRefinementPiece_two_of_forms hf hC hCA,
    M.toyRefinementPiece_three_of_forms hf hCA, M.toyRefinementPiece_four_of_forms hf hCA,
    M.toyRefinementPiece_thirtyThree_of_forms hf hC hCA,
    M.toyRefinementPiece_fortyFour_of_forms hf hC hCA]

end Forms

section Nested

variable (M : RawIncidence) (hpath : M.LinePathWellFormed) (hC : M.IsCMolecule)
variable {S A B C : Finset M.Atom} (hAS : A ⊆ S) (hBA : B ⊆ A) (hCsub : C ⊆ A \ B)

include hpath hC hAS hBA hCsub

/-- The degree of every actual nested output atom is exactly the degree used
by the existing ordered ambient refinement. -/
theorem toyRefinementPiece_nested_degree
    (n : (M.toyRefinementPiece S A).Atom) (hn : (M.toyFreeAtomEquiv A n).1 ∈ C) :
    (M.toyRefinementPiece S A).pieceDegree
      (M.toyRefinementAtoms A (A \ B)) (M.toyRefinementAtoms A C) n =
        M.pieceDegree (S \ B) C (M.toyFreeAtomEquiv A n).1 :=
  M.toyRefinementPiece_degree_of_forms
    (M.toyRefinementPiece_nested_form hpath hC hAS hBA hCsub) n hn

/-- Actual fixed-end identity fibers agree, including every inherited side. -/
theorem toyRefinementPiece_nested_fixedPorts_image
    (n : (M.toyRefinementPiece S A).Atom) (hn : (M.toyFreeAtomEquiv A n).1 ∈ C) :
    ((M.toyRefinementPiece S A).fixedPiecePortsAt
      (M.toyRefinementAtoms A (A \ B)) (M.toyRefinementAtoms A C) n).image
        (fun p => (M.toyFreePortEquiv A p).1) =
      M.fixedPiecePortsAt (S \ B) C (M.toyFreeAtomEquiv A n).1 :=
  M.toyRefinementPiece_fixedPorts_image_of_forms
    (M.toyRefinementPiece_nested_form hpath hC hAS hBA hCsub) n hn

theorem toyRefinementPiece_nested_twoAt
    (n : (M.toyRefinementPiece S A).Atom) (hn : (M.toyFreeAtomEquiv A n).1 ∈ C) :
    (M.toyRefinementPiece S A).PieceIsTwoAt
      (M.toyRefinementAtoms A (A \ B)) (M.toyRefinementAtoms A C) n ↔
        M.PieceIsTwoAt (S \ B) C (M.toyFreeAtomEquiv A n).1 :=
  M.toyRefinementPiece_twoAt_of_forms
    (M.toyRefinementPiece_nested_form hpath hC hAS hBA hCsub) hC n hn

theorem toyRefinementPiece_nested_two :
    (M.toyRefinementPiece S A).PieceIsTwo
      (M.toyRefinementAtoms A (A \ B)) (M.toyRefinementAtoms A C) ↔
        M.PieceIsTwo (S \ B) C :=
  M.toyRefinementPiece_two_of_forms
    (M.toyRefinementPiece_nested_form hpath hC hAS hBA hCsub) hC
    (hCsub.trans Finset.sdiff_subset)

theorem toyRefinementPiece_nested_three :
    (M.toyRefinementPiece S A).PieceIsThree
      (M.toyRefinementAtoms A (A \ B)) (M.toyRefinementAtoms A C) ↔
        M.PieceIsThree (S \ B) C :=
  M.toyRefinementPiece_three_of_forms
    (M.toyRefinementPiece_nested_form hpath hC hAS hBA hCsub)
    (hCsub.trans Finset.sdiff_subset)

theorem toyRefinementPiece_nested_four :
    (M.toyRefinementPiece S A).PieceIsFour
      (M.toyRefinementAtoms A (A \ B)) (M.toyRefinementAtoms A C) ↔
        M.PieceIsFour (S \ B) C :=
  M.toyRefinementPiece_four_of_forms
    (M.toyRefinementPiece_nested_form hpath hC hAS hBA hCsub)
    (hCsub.trans Finset.sdiff_subset)

theorem toyRefinementPiece_nested_bond
    (m n : (M.toyRefinementPiece S A).Atom)
    (hm : (M.toyFreeAtomEquiv A m).1 ∈ C) (hn : (M.toyFreeAtomEquiv A n).1 ∈ C) :
    (M.toyRefinementPiece S A).PieceBondBetween
      (M.toyRefinementAtoms A (A \ B)) (M.toyRefinementAtoms A C) m n ↔
        M.PieceBondBetween (S \ B) C (M.toyFreeAtomEquiv A m).1 (M.toyFreeAtomEquiv A n).1 :=
  M.toyRefinementPiece_bond_of_forms
    (M.toyRefinementPiece_nested_form hpath hC hAS hBA hCsub) hC m n hm hn

theorem toyRefinementPiece_nested_thirtyThree :
    (M.toyRefinementPiece S A).PieceIsThirtyThree
      (M.toyRefinementAtoms A (A \ B)) (M.toyRefinementAtoms A C) ↔
        M.PieceIsThirtyThree (S \ B) C :=
  M.toyRefinementPiece_thirtyThree_of_forms
    (M.toyRefinementPiece_nested_form hpath hC hAS hBA hCsub) hC
    (hCsub.trans Finset.sdiff_subset)

theorem toyRefinementPiece_nested_fortyFour :
    (M.toyRefinementPiece S A).PieceIsFortyFour
      (M.toyRefinementAtoms A (A \ B)) (M.toyRefinementAtoms A C) ↔
        M.PieceIsFortyFour (S \ B) C :=
  M.toyRefinementPiece_fortyFour_of_forms
    (M.toyRefinementPiece_nested_form hpath hC hAS hBA hCsub) hC
    (hCsub.trans Finset.sdiff_subset)

/-- Every one of the five existing elementary predicates has the same truth
value for the actual nested cut and for the ordered ambient refinement. -/
theorem toyRefinementPiece_nested_elementary :
    (M.toyRefinementPiece S A).PieceIsElementary
      (M.toyRefinementAtoms A (A \ B)) (M.toyRefinementAtoms A C) ↔
        M.PieceIsElementary (S \ B) C :=
  M.toyRefinementPiece_elementary_of_forms
    (M.toyRefinementPiece_nested_form hpath hC hAS hBA hCsub) hC
    (hCsub.trans Finset.sdiff_subset)

end Nested

end Boltzmann.Molecule.RawIncidence
