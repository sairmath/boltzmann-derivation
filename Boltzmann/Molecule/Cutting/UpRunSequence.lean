module

public import Boltzmann.Molecule.Cutting.OperationSequence

/-!
# Executions of UP as operation sequences

Locked source: arXiv:2408.07818v3, Definition 8.10 and Remark 8.17, printed
pages 69 and 73, and Definition 12.1, printed page 127.

An execution of UP on the whole molecule cuts one elementary piece after
another off the surviving remainder (Remark 10.7).  Remark 8.17 notes that
for such a sequence "`≺cut` is just the order of being cut".  This module
realises a recorded execution `ToyUpRun` as a cutting sequence in the sense of
Definition 8.10 acting on components, and identifies its output: the pieces,
in the order they were cut, followed by the final remainder.

The identification is up to `CutComponent.Equiv`: two components with the
same atoms and the same broken segments at their ports carry the same edge
forms, hence the same degrees and the same Definition 8.11 shapes.  The
pieces of the realised sequence carry exactly the forms `piecePortForm` that
the existing shape predicates `PieceIs*` read, so the counts of `{2}`, `{3}`,
`{4}` and `{33}` pieces of an execution are the counts of the corresponding
elementary components of the operation sequence.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}

attribute [local instance] Classical.propDecidable

namespace CutComponent

/-! ## Equivalence of components -/

/-- Two components are equivalent when they have the same atoms and the same
broken segments at the ports of those atoms. -/
structure Equiv (C D : M.CutComponent) : Prop where
  atoms_eq : C.atoms = D.atoms
  dead_iff : ∀ p : M.Port, M.portAtom p ∈ C.atoms →
    (C.dead (M.portEdge p) ↔ D.dead (M.portEdge p))

theorem Equiv.refl (C : M.CutComponent) : C.Equiv C := ⟨rfl, fun _ _ => Iff.rfl⟩

theorem Equiv.symm {C D : M.CutComponent} (h : C.Equiv D) : D.Equiv C :=
  ⟨h.atoms_eq.symm, fun p hp => (h.dead_iff p (h.atoms_eq ▸ hp)).symm⟩

theorem Equiv.trans {C D E : M.CutComponent} (h₁ : C.Equiv D) (h₂ : D.Equiv E) :
    C.Equiv E :=
  ⟨h₁.atoms_eq.trans h₂.atoms_eq, fun p hp =>
    (h₁.dead_iff p hp).trans (h₂.dead_iff p (h₁.atoms_eq ▸ hp))⟩

/-- Equivalent components carry the same edge form at every port of their
atoms. -/
theorem Equiv.portForm_eq {C D : M.CutComponent} (h : C.Equiv D) {p : M.Port}
    (hp : M.portAtom p ∈ C.atoms) : C.portForm p = D.portForm p := by
  classical
  have hcont : C.Continues p ↔ D.Continues p := by
    unfold Continues
    rw [h.atoms_eq]
  unfold portForm
  by_cases hdead : C.dead (M.portEdge p)
  · have hdead' := (h.dead_iff p hp).mp hdead
    simp only [hdead, hdead', ite_true]
  · have hdead' : ¬ D.dead (M.portEdge p) := fun h' => hdead ((h.dead_iff p hp).mpr h')
    simp only [hdead, hdead', ite_false]
    exact if_congr hcont rfl rfl

theorem Equiv.nonFixedPortsAt_eq {C D : M.CutComponent} (h : C.Equiv D) {a : M.Atom}
    (ha : a ∈ C.atoms) : C.nonFixedPortsAt a = D.nonFixedPortsAt a := by
  classical
  unfold nonFixedPortsAt
  refine Finset.filter_congr fun p hp => ?_
  rw [M.mem_portsAtAtom] at hp
  rw [h.portForm_eq (hp ▸ ha)]

theorem Equiv.degree_eq {C D : M.CutComponent} (h : C.Equiv D) {a : M.Atom}
    (ha : a ∈ C.atoms) : C.degree a = D.degree a := by
  unfold degree
  rw [h.nonFixedPortsAt_eq ha]

theorem Equiv.fixedPortsAt_eq {C D : M.CutComponent} (h : C.Equiv D) {a : M.Atom}
    (ha : a ∈ C.atoms) : C.fixedPortsAt a = D.fixedPortsAt a := by
  classical
  unfold fixedPortsAt
  refine Finset.filter_congr fun p hp => ?_
  rw [M.mem_portsAtAtom] at hp
  rw [h.portForm_eq (hp ▸ ha)]

/-- Pieces of equivalent components are equivalent. -/
theorem Equiv.piece {C D : M.CutComponent} (h : C.Equiv D) {A : Finset M.Atom}
    (hA : A ⊆ C.atoms) : (C.piece A).Equiv (D.piece A) :=
  ⟨rfl, fun p hp => h.dead_iff p (hA hp)⟩

/-- Remainders of equivalent components are equivalent. -/
theorem Equiv.remainder {C D : M.CutComponent} (h : C.Equiv D) (A : Finset M.Atom) :
    (C.remainder A).Equiv (D.remainder A) := by
  refine ⟨by simp [h.atoms_eq], fun p hp => ?_⟩
  have hp' : M.portAtom p ∈ C.atoms := (Finset.mem_sdiff.mp hp).1
  show (C.dead _ ∨ _) ↔ (D.dead _ ∨ _)
  rw [h.dead_iff p hp']

theorem Equiv.isTwoAt_iff {C D : M.CutComponent} (h : C.Equiv D) {n : M.Atom}
    (hn : n ∈ C.atoms) : C.IsTwoAt n ↔ D.IsTwoAt n := by
  unfold IsTwoAt
  rw [h.degree_eq hn, h.fixedPortsAt_eq hn]

theorem Equiv.isTwo_iff {C D : M.CutComponent} (h : C.Equiv D) : C.IsTwo ↔ D.IsTwo := by
  unfold IsTwo
  constructor
  · rintro ⟨n, hn, htwo⟩
    exact ⟨n, h.atoms_eq ▸ hn, (h.isTwoAt_iff (by rw [hn]; simp)).mp htwo⟩
  · rintro ⟨n, hn, htwo⟩
    refine ⟨n, h.atoms_eq.trans hn, (h.isTwoAt_iff ?_).mpr htwo⟩
    rw [h.atoms_eq, hn]; simp

theorem Equiv.isThree_iff {C D : M.CutComponent} (h : C.Equiv D) :
    C.IsThree ↔ D.IsThree := by
  unfold IsThree
  constructor
  · rintro ⟨n, hn, hdeg⟩
    refine ⟨n, h.atoms_eq ▸ hn, ?_⟩
    rw [← h.degree_eq (by rw [hn]; simp)]
    exact hdeg
  · rintro ⟨n, hn, hdeg⟩
    refine ⟨n, h.atoms_eq.trans hn, ?_⟩
    rw [h.degree_eq (by rw [h.atoms_eq, hn]; simp)]
    exact hdeg

theorem Equiv.isFour_iff {C D : M.CutComponent} (h : C.Equiv D) :
    C.IsFour ↔ D.IsFour := by
  unfold IsFour
  constructor
  · rintro ⟨n, hn, hdeg⟩
    refine ⟨n, h.atoms_eq ▸ hn, ?_⟩
    rw [← h.degree_eq (by rw [hn]; simp)]
    exact hdeg
  · rintro ⟨n, hn, hdeg⟩
    refine ⟨n, h.atoms_eq.trans hn, ?_⟩
    rw [h.degree_eq (by rw [h.atoms_eq, hn]; simp)]
    exact hdeg

theorem Equiv.bondBetween_iff {C D : M.CutComponent} (h : C.Equiv D) {m n : M.Atom}
    (hm : m ∈ C.atoms) (hn : n ∈ C.atoms) : C.BondBetween m n ↔ D.BondBetween m n := by
  unfold BondBetween
  constructor
  · rintro ⟨p, q, hp, hq, hpf, hqf, hpn, hqm⟩
    exact ⟨p, q, hp, hq, (h.portForm_eq (hp ▸ hm)) ▸ hpf, (h.portForm_eq (hq ▸ hn)) ▸ hqf,
      hpn, hqm⟩
  · rintro ⟨p, q, hp, hq, hpf, hqf, hpn, hqm⟩
    refine ⟨p, q, hp, hq, ?_, ?_, hpn, hqm⟩
    · rw [h.portForm_eq (hp ▸ hm)]; exact hpf
    · rw [h.portForm_eq (hq ▸ hn)]; exact hqf

theorem Equiv.isThirtyThree_iff {C D : M.CutComponent} (h : C.Equiv D) :
    C.IsThirtyThree ↔ D.IsThirtyThree := by
  unfold IsThirtyThree
  constructor
  · rintro ⟨m, n, hmn, hset, hbond, hm, hn⟩
    have hmC : m ∈ C.atoms := by rw [hset]; simp
    have hnC : n ∈ C.atoms := by rw [hset]; simp
    exact ⟨m, n, hmn, h.atoms_eq ▸ hset, (h.bondBetween_iff hmC hnC).mp hbond,
      (h.degree_eq hmC) ▸ hm, (h.degree_eq hnC) ▸ hn⟩
  · rintro ⟨m, n, hmn, hset, hbond, hm, hn⟩
    have hmC : m ∈ C.atoms := by rw [h.atoms_eq, hset]; simp
    have hnC : n ∈ C.atoms := by rw [h.atoms_eq, hset]; simp
    refine ⟨m, n, hmn, h.atoms_eq.trans hset, (h.bondBetween_iff hmC hnC).mpr hbond, ?_, ?_⟩
    · rw [h.degree_eq hmC]; exact hm
    · rw [h.degree_eq hnC]; exact hn

theorem Equiv.isFortyFour_iff {C D : M.CutComponent} (h : C.Equiv D) :
    C.IsFortyFour ↔ D.IsFortyFour := by
  unfold IsFortyFour
  constructor
  · rintro ⟨m, n, hmn, hset, hbond, hm, hn⟩
    have hmC : m ∈ C.atoms := by rw [hset]; simp
    have hnC : n ∈ C.atoms := by rw [hset]; simp
    exact ⟨m, n, hmn, h.atoms_eq ▸ hset, (h.bondBetween_iff hmC hnC).mp hbond,
      (h.degree_eq hmC) ▸ hm, (h.degree_eq hnC) ▸ hn⟩
  · rintro ⟨m, n, hmn, hset, hbond, hm, hn⟩
    have hmC : m ∈ C.atoms := by rw [h.atoms_eq, hset]; simp
    have hnC : n ∈ C.atoms := by rw [h.atoms_eq, hset]; simp
    refine ⟨m, n, hmn, h.atoms_eq.trans hset, (h.bondBetween_iff hmC hnC).mpr hbond, ?_, ?_⟩
    · rw [h.degree_eq hmC]; exact hm
    · rw [h.degree_eq hnC]; exact hn

theorem Equiv.isThirtyThreeA_iff {C D : M.CutComponent} (h : C.Equiv D) :
    C.IsThirtyThreeA ↔ D.IsThirtyThreeA := by
  unfold IsThirtyThreeA
  rw [h.isThirtyThree_iff]
  refine and_congr_right fun _ => ?_
  constructor
  · rintro ⟨m, n, hmn, hset, htwo⟩
    refine ⟨m, n, hmn, h.atoms_eq ▸ hset, ?_⟩
    have hnR : n ∈ (C.remainder {m}).atoms := by
      rw [remainder_atoms, hset]
      simp [Ne.symm hmn]
    exact ((h.remainder {m}).isTwoAt_iff hnR).mp htwo
  · rintro ⟨m, n, hmn, hset, htwo⟩
    refine ⟨m, n, hmn, h.atoms_eq.trans hset, ?_⟩
    have hnR : n ∈ (C.remainder {m}).atoms := by
      rw [remainder_atoms, h.atoms_eq, hset]
      simp [Ne.symm hmn]
    exact ((h.remainder {m}).isTwoAt_iff hnR).mpr htwo

theorem Equiv.isElementary_iff {C D : M.CutComponent} (h : C.Equiv D) :
    C.IsElementary ↔ D.IsElementary := by
  unfold IsElementary
  rw [h.isTwo_iff, h.isThree_iff, h.isFour_iff, h.isThirtyThree_iff, h.isFortyFour_iff]

/-! ## Remainders of the whole molecule -/

/-- Cutting `A` off the remainder of the whole molecule at `S` leaves the
remainder at `S \ A`, hence a component equivalent to it. -/
theorem remainder_remainderOf_equiv (M : RawIncidence) (S A : Finset M.Atom) :
    ((remainderOf M S).remainder A).Equiv (remainderOf M (S \ A)) := by
  rw [remainder_remainderOf]
  exact Equiv.refl _

/-- The whole molecule is the remainder at the full atom set. -/
theorem whole_equiv_remainderOf_univ (M : RawIncidence) :
    (whole M).Equiv (remainderOf M Finset.univ) :=
  Equiv.refl _

/-! ## The shapes of a piece of the remainder are the piece shapes -/

/-- The degree of an atom of a piece cut off the remainder of the whole
molecule is its piece degree. -/
theorem piece_remainderOf_degree (M : RawIncidence) (hpath : M.LinePathWellFormed)
    (hacyclic : M.ParentAcyclic) (hreg : M.IsRegular) (S A : Finset M.Atom)
    {n : M.Atom} (hn : n ∈ A) :
    ((remainderOf M S).piece A).degree n = M.pieceDegree S A n := by
  classical
  unfold degree nonFixedPortsAt pieceDegree nonFixedPiecePortsIn
  refine congrArg Finset.card (Finset.filter_congr fun p hp => ?_)
  rw [M.mem_portsAtAtom] at hp
  rw [piece_remainderOf_portForm M hpath hacyclic hreg S A (hp ▸ hn)]

theorem piece_remainderOf_fixedPortsAt (M : RawIncidence) (hpath : M.LinePathWellFormed)
    (hacyclic : M.ParentAcyclic) (hreg : M.IsRegular) (S A : Finset M.Atom)
    {n : M.Atom} (hn : n ∈ A) :
    ((remainderOf M S).piece A).fixedPortsAt n = M.fixedPiecePortsAt S A n := by
  classical
  unfold fixedPortsAt fixedPiecePortsAt
  refine Finset.filter_congr fun p hp => ?_
  rw [M.mem_portsAtAtom] at hp
  rw [piece_remainderOf_portForm M hpath hacyclic hreg S A (hp ▸ hn)]

theorem piece_remainderOf_isTwoAt_iff (M : RawIncidence) (hpath : M.LinePathWellFormed)
    (hacyclic : M.ParentAcyclic) (hreg : M.IsRegular) (S A : Finset M.Atom)
    {n : M.Atom} (hn : n ∈ A) :
    ((remainderOf M S).piece A).IsTwoAt n ↔ M.PieceIsTwoAt S A n := by
  unfold IsTwoAt PieceIsTwoAt
  rw [piece_remainderOf_degree M hpath hacyclic hreg S A hn,
    piece_remainderOf_fixedPortsAt M hpath hacyclic hreg S A hn]

theorem piece_remainderOf_isTwo_iff (M : RawIncidence) (hpath : M.LinePathWellFormed)
    (hacyclic : M.ParentAcyclic) (hreg : M.IsRegular) (S A : Finset M.Atom) :
    ((remainderOf M S).piece A).IsTwo ↔ M.PieceIsTwo S A := by
  unfold IsTwo PieceIsTwo
  constructor
  · rintro ⟨n, hA, htwo⟩
    exact ⟨n, hA, (piece_remainderOf_isTwoAt_iff M hpath hacyclic hreg S A
      (by rw [piece_atoms] at hA; rw [hA]; simp)).mp htwo⟩
  · rintro ⟨n, hA, htwo⟩
    exact ⟨n, hA, (piece_remainderOf_isTwoAt_iff M hpath hacyclic hreg S A
      (by rw [hA]; simp)).mpr htwo⟩

theorem piece_remainderOf_isThree_iff (M : RawIncidence) (hpath : M.LinePathWellFormed)
    (hacyclic : M.ParentAcyclic) (hreg : M.IsRegular) (S A : Finset M.Atom) :
    ((remainderOf M S).piece A).IsThree ↔ M.PieceIsThree S A := by
  unfold IsThree PieceIsThree
  constructor
  · rintro ⟨n, hA, hdeg⟩
    refine ⟨n, hA, ?_⟩
    rw [← piece_remainderOf_degree M hpath hacyclic hreg S A (by rw [piece_atoms] at hA; rw [hA]; simp)]
    exact hdeg
  · rintro ⟨n, hA, hdeg⟩
    refine ⟨n, hA, ?_⟩
    rw [piece_remainderOf_degree M hpath hacyclic hreg S A (by rw [hA]; simp)]
    exact hdeg

theorem piece_remainderOf_isFour_iff (M : RawIncidence) (hpath : M.LinePathWellFormed)
    (hacyclic : M.ParentAcyclic) (hreg : M.IsRegular) (S A : Finset M.Atom) :
    ((remainderOf M S).piece A).IsFour ↔ M.PieceIsFour S A := by
  unfold IsFour PieceIsFour
  constructor
  · rintro ⟨n, hA, hdeg⟩
    refine ⟨n, hA, ?_⟩
    rw [← piece_remainderOf_degree M hpath hacyclic hreg S A (by rw [piece_atoms] at hA; rw [hA]; simp)]
    exact hdeg
  · rintro ⟨n, hA, hdeg⟩
    refine ⟨n, hA, ?_⟩
    rw [piece_remainderOf_degree M hpath hacyclic hreg S A (by rw [hA]; simp)]
    exact hdeg

theorem piece_remainderOf_bondBetween_iff (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic) (hreg : M.IsRegular)
    (S A : Finset M.Atom) {m n : M.Atom} (hm : m ∈ A) (hn : n ∈ A) :
    ((remainderOf M S).piece A).BondBetween m n ↔ M.PieceBondBetween S A m n := by
  unfold BondBetween PieceBondBetween
  constructor
  · rintro ⟨p, q, hp, hq, hpf, hqf, hpn, hqm⟩
    refine ⟨p, q, hp, hq, ?_, ?_, hpn, hqm⟩
    · rw [← piece_remainderOf_portForm M hpath hacyclic hreg S A (hp ▸ hm)]; exact hpf
    · rw [← piece_remainderOf_portForm M hpath hacyclic hreg S A (hq ▸ hn)]; exact hqf
  · rintro ⟨p, q, hp, hq, hpf, hqf, hpn, hqm⟩
    refine ⟨p, q, hp, hq, ?_, ?_, hpn, hqm⟩
    · rw [piece_remainderOf_portForm M hpath hacyclic hreg S A (hp ▸ hm)]; exact hpf
    · rw [piece_remainderOf_portForm M hpath hacyclic hreg S A (hq ▸ hn)]; exact hqf

theorem piece_remainderOf_isThirtyThree_iff (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic) (hreg : M.IsRegular)
    (S A : Finset M.Atom) :
    ((remainderOf M S).piece A).IsThirtyThree ↔ M.PieceIsThirtyThree S A := by
  unfold IsThirtyThree PieceIsThirtyThree
  constructor
  · rintro ⟨m, n, hmn, hA, hbond, hm, hn⟩
    rw [piece_atoms] at hA
    have hmA : m ∈ A := by rw [hA]; simp
    have hnA : n ∈ A := by rw [hA]; simp
    refine ⟨m, n, hmn, hA, (piece_remainderOf_bondBetween_iff M hpath hacyclic hreg S A hmA
      hnA).mp hbond, ?_, ?_⟩
    · rw [← piece_remainderOf_degree M hpath hacyclic hreg S A hmA]; exact hm
    · rw [← piece_remainderOf_degree M hpath hacyclic hreg S A hnA]; exact hn
  · rintro ⟨m, n, hmn, hA, hbond, hm, hn⟩
    have hmA : m ∈ A := by rw [hA]; simp
    have hnA : n ∈ A := by rw [hA]; simp
    refine ⟨m, n, hmn, hA, (piece_remainderOf_bondBetween_iff M hpath hacyclic hreg S A hmA
      hnA).mpr hbond, ?_, ?_⟩
    · rw [piece_remainderOf_degree M hpath hacyclic hreg S A hmA]; exact hm
    · rw [piece_remainderOf_degree M hpath hacyclic hreg S A hnA]; exact hn

theorem piece_remainderOf_isFortyFour_iff (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic) (hreg : M.IsRegular)
    (S A : Finset M.Atom) :
    ((remainderOf M S).piece A).IsFortyFour ↔ M.PieceIsFortyFour S A := by
  unfold IsFortyFour PieceIsFortyFour
  constructor
  · rintro ⟨m, n, hmn, hA, hbond, hm, hn⟩
    rw [piece_atoms] at hA
    have hmA : m ∈ A := by rw [hA]; simp
    have hnA : n ∈ A := by rw [hA]; simp
    refine ⟨m, n, hmn, hA, (piece_remainderOf_bondBetween_iff M hpath hacyclic hreg S A hmA
      hnA).mp hbond, ?_, ?_⟩
    · rw [← piece_remainderOf_degree M hpath hacyclic hreg S A hmA]; exact hm
    · rw [← piece_remainderOf_degree M hpath hacyclic hreg S A hnA]; exact hn
  · rintro ⟨m, n, hmn, hA, hbond, hm, hn⟩
    have hmA : m ∈ A := by rw [hA]; simp
    have hnA : n ∈ A := by rw [hA]; simp
    refine ⟨m, n, hmn, hA, (piece_remainderOf_bondBetween_iff M hpath hacyclic hreg S A hmA
      hnA).mpr hbond, ?_, ?_⟩
    · rw [piece_remainderOf_degree M hpath hacyclic hreg S A hmA]; exact hm
    · rw [piece_remainderOf_degree M hpath hacyclic hreg S A hnA]; exact hn

theorem piece_remainderOf_isElementary_iff (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic) (hreg : M.IsRegular)
    (S A : Finset M.Atom) :
    ((remainderOf M S).piece A).IsElementary ↔ M.PieceIsElementary S A := by
  unfold IsElementary PieceIsElementary
  rw [piece_remainderOf_isTwo_iff M hpath hacyclic hreg,
    piece_remainderOf_isThree_iff M hpath hacyclic hreg,
    piece_remainderOf_isFour_iff M hpath hacyclic hreg,
    piece_remainderOf_isThirtyThree_iff M hpath hacyclic hreg,
    piece_remainderOf_isFortyFour_iff M hpath hacyclic hreg]

end CutComponent

/-! ## The cutting sequence of an execution of UP -/

namespace OperationTree

variable {V : Type}

/-- **Remark 10.7 and Remark 8.17.**  The cutting sequence that cuts the
listed nonempty pieces off the remainder one after another: after `k` pieces
have been cut, the remainder is the last of `k + 1` components. -/
def ofCuts (M : RawIncidence) (V : Type) : List (Finset M.Atom) → ℕ → OperationTree M V
  | [], _ => leaf
  | A :: rest, k => cut k A (ofCuts M V rest (k + 1))

/-- The branch of a cutting sequence is forced. -/
def branchOfCuts (M : RawIncidence) (V : Type) :
    (cuts : List (Finset M.Atom)) → (k : ℕ) → Branch (ofCuts M V cuts k)
  | [], _ => Branch.leaf
  | _ :: rest, k => Branch.cut (branchOfCuts M V rest (k + 1))

theorem ofCuts_isCuttingSequence (M : RawIncidence) (V : Type) :
    ∀ (cuts : List (Finset M.Atom)) (k : ℕ), (ofCuts M V cuts k).IsCuttingSequence
  | [], _ => trivial
  | _ :: rest, k => ofCuts_isCuttingSequence M V rest (k + 1)

end OperationTree

/-- The pieces recorded by an execution of UP, in the order they were cut, as
components: each is the piece cut off the remainder at its pre-cut state. -/
def upRunPieces (M : RawIncidence) : List (UpState M × Finset M.Atom) → M.CutMolecule
  | [] => []
  | (st, A) :: rest =>
      if A = ∅ then upRunPieces M rest
      else (CutComponent.remainderOf M st.remaining).piece A :: upRunPieces M rest

/-- The nonempty cut sets of an execution. -/
def upRunCuts (M : RawIncidence) (steps : List (UpState M × Finset M.Atom)) :
    List (Finset M.Atom) :=
  (steps.map Prod.snd).filter fun A => A ≠ ∅

theorem upRunCuts_nil (M : RawIncidence) : M.upRunCuts [] = [] := rfl

theorem upRunCuts_cons_of_empty (M : RawIncidence) (st : UpState M)
    (steps : List (UpState M × Finset M.Atom)) :
    M.upRunCuts ((st, ∅) :: steps) = M.upRunCuts steps := by
  simp [upRunCuts]

theorem upRunCuts_cons_of_ne (M : RawIncidence) (st : UpState M) {A : Finset M.Atom}
    (hA : A ≠ ∅) (steps : List (UpState M × Finset M.Atom)) :
    M.upRunCuts ((st, A) :: steps) = A :: M.upRunCuts steps := by
  simp [upRunCuts, hA]

/-- Componentwise equivalence of two current molecules. -/
def CutMolecule.Equiv (mol mol' : M.CutMolecule) : Prop :=
  List.Forall₂ CutComponent.Equiv mol mol'

theorem CutMolecule.Equiv.refl (mol : M.CutMolecule) : CutMolecule.Equiv mol mol := by
  induction mol with
  | nil => exact List.Forall₂.nil
  | cons C rest ih => exact List.Forall₂.cons (CutComponent.Equiv.refl C) ih

theorem CutMolecule.Equiv.trans {l₁ l₂ l₃ : M.CutMolecule} (h₁ : CutMolecule.Equiv l₁ l₂)
    (h₂ : CutMolecule.Equiv l₂ l₃) : CutMolecule.Equiv l₁ l₃ := by
  induction h₁ generalizing l₃ with
  | nil => cases h₂; exact List.Forall₂.nil
  | cons hab _ ih =>
      cases h₂ with
      | cons hbc h' => exact List.Forall₂.cons (hab.trans hbc) (ih h')

theorem CutMolecule.Equiv.append {l₁ l₂ l₃ l₄ : M.CutMolecule} (h₁ : CutMolecule.Equiv l₁ l₂)
    (h₂ : CutMolecule.Equiv l₃ l₄) : CutMolecule.Equiv (l₁ ++ l₃) (l₂ ++ l₄) := by
  induction h₁ with
  | nil => exact h₂
  | cons hab _ ih => exact List.Forall₂.cons hab ih

/-- **An execution of UP is a cutting sequence.**  Running the forced branch of
the cutting sequence of an execution, from a prefix of earlier pieces and the
remainder at the execution's starting state, yields the earlier pieces, the
recorded pieces in the order they were cut, and the final remainder if any
atom is left, without touching the support restriction. -/
theorem ToyUpRun.run_ofCuts (M : RawIncidence) (V : Type) {st fin : UpState M}
    {steps : List (UpState M × Finset M.Atom)} (hrun : M.ToyUpRun st steps fin)
    (hinv : M.UpInvariant st) :
    ∀ (prefix_ : M.CutMolecule) (restriction : Set V),
      (OperationTree.branchOfCuts M V (M.upRunCuts steps) prefix_.length).run
          ⟨prefix_ ++ CutMolecule.optional (CutComponent.remainderOf M st.remaining),
            restriction⟩ =
        ⟨prefix_ ++ upRunPieces M steps ++
          CutMolecule.optional (CutComponent.remainderOf M fin.remaining), restriction⟩ := by
  classical
  induction hrun with
  | nil st =>
      intro prefix_ restriction
      show (⟨prefix_ ++ CutMolecule.optional (CutComponent.remainderOf M st.remaining),
        restriction⟩ : OperationTree.State M V) = _
      simp [upRunPieces]
  | @cons st st' fin A steps hstep _ ih =>
      intro prefix_ restriction
      have hsub := hstep.cut_subset hinv
      have hinv' := hstep.upInvariant hinv
      by_cases hA : A = ∅
      · subst hA
        have hst' : st'.remaining = st.remaining := by
          rw [hstep.remaining_eq_sdiff]; simp
        rw [M.upRunCuts_cons_of_empty]
        have h := ih hinv' prefix_ restriction
        rw [hst'] at h
        simpa [upRunPieces] using h
      · rw [M.upRunCuts_cons_of_ne st hA]
        have hne : st.remaining ≠ ∅ := by
          intro h
          obtain ⟨a, ha⟩ := Finset.nonempty_iff_ne_empty.mpr hA
          have := hsub ha
          rw [h] at this
          exact Finset.notMem_empty a this
        set R := CutComponent.remainderOf M st.remaining with hRdef
        have hopt : CutMolecule.optional R = [R] := CutMolecule.optional_of_ne R hne
        rw [hopt]
        have hget : (prefix_ ++ [R])[prefix_.length]? = some R := by
          rw [List.getElem?_append_right le_rfl, Nat.sub_self]; rfl
        have hpiece : CutMolecule.optional (R.piece A) = [R.piece A] :=
          CutMolecule.optional_of_ne _ (by rw [CutComponent.piece_atoms]; exact hA)
        have hrem : R.remainder A = CutComponent.remainderOf M st'.remaining := by
          rw [hstep.remaining_eq_sdiff, hRdef, CutComponent.remainder_remainderOf]
        have hcut : (prefix_ ++ [R]).cutAt prefix_.length A =
            (prefix_ ++ [R.piece A]) ++
              CutMolecule.optional (CutComponent.remainderOf M st'.remaining) := by
          rw [CutMolecule.cutAt_eq_append _ hget, List.take_left,
            List.drop_eq_nil_of_le (by simp), hpiece, hrem]
          simp
        have hlen : (prefix_ ++ [R.piece A]).length = prefix_.length + 1 := by simp
        have htail := ih hinv' (prefix_ ++ [R.piece A]) restriction
        rw [hlen] at htail
        show (OperationTree.branchOfCuts M V (M.upRunCuts steps) (prefix_.length + 1)).run
            ⟨(prefix_ ++ [R]).cutAt prefix_.length A, restriction⟩ = _
        rw [hcut, htail]
        simp [upRunPieces, hA, hRdef]

end Boltzmann.Molecule.RawIncidence
