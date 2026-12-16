module

public import Boltzmann.Molecule.Isomorphism
public import Boltzmann.Molecule.Recollision
public import Boltzmann.Molecule.Classification

/-!
# Section 15 trees: incidence matches

Source: arXiv:2408.07818v3, printed page 178 ("first cut `Mℓ` as free, then
cut it using Proposition 15.1"), Proposition 15.1 (printed page 177) and
Definition 3.13 (printed page 29).

Proposition 15.1 runs on the actual E-word core, and the Chapter 15 word
cuts the top layer `Mℓ` of the class.  The two are related by an
**incidence match**: bijections of atoms, ports and edges with the same
atom kinds, edge forms, port incidences and sides.  Particle lines and
initial links are not compared: no consumer of the core reads them (the
cuts, shapes, goodness and the recollision number read atoms, ports, edges,
forms and sides only).

This module records the structure, its construction from an isomorphism and
its composition, and the facts read by the Chapter 15 consumers: C-molecules,
the parent relation, and Definition 3.13's recollision number of the whole
atom set.

Nonclaims: no particular match is constructed here, and nothing about
Proposition 15.1 or 6.3 is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.Section15QuantitativeTree

open Classical Boltzmann.Molecule

noncomputable section

/-- **An incidence match**: atoms, ports and edges correspond bijectively with
the same kinds, forms, incidences and sides.  Lines and initial links are not
compared. -/
structure IncidenceMatch (A B : RawIncidence) where
  atomEquiv : A.Atom ≃ B.Atom
  portEquiv : A.Port ≃ B.Port
  edgeEquiv : A.Edge ≃ B.Edge
  atomKind_map : ∀ a, B.atomKind (atomEquiv a) = A.atomKind a
  edgeForm_map : ∀ e, B.edgeForm (edgeEquiv e) = A.edgeForm e
  portEdge_map : ∀ p, B.portEdge (portEquiv p) = edgeEquiv (A.portEdge p)
  portAtom_map : ∀ p, B.portAtom (portEquiv p) = atomEquiv (A.portAtom p)
  portSide_map : ∀ p, B.portSide (portEquiv p) = A.portSide p

namespace IncidenceMatch

variable {A B : RawIncidence}

/-- An isomorphism is a match. -/
def ofIso (ι : RawIncidenceIso A B) : IncidenceMatch A B :=
  ⟨ι.atomEquiv, ι.portEquiv, ι.edgeEquiv, ι.atomKind_map, ι.edgeForm_map, ι.portEdge_map,
    ι.portAtom_map, ι.portSide_map⟩

/-- Matches compose. -/
def trans {C : RawIncidence} (μ : IncidenceMatch A B) (ν : IncidenceMatch B C) :
    IncidenceMatch A C where
  atomEquiv := μ.atomEquiv.trans ν.atomEquiv
  portEquiv := μ.portEquiv.trans ν.portEquiv
  edgeEquiv := μ.edgeEquiv.trans ν.edgeEquiv
  atomKind_map a := (ν.atomKind_map _).trans (μ.atomKind_map a)
  edgeForm_map e := (ν.edgeForm_map _).trans (μ.edgeForm_map e)
  portEdge_map p := by
    change C.portEdge (ν.portEquiv (μ.portEquiv p)) = ν.edgeEquiv (μ.edgeEquiv (A.portEdge p))
    rw [ν.portEdge_map, μ.portEdge_map]
  portAtom_map p := by
    change C.portAtom (ν.portEquiv (μ.portEquiv p)) = ν.atomEquiv (μ.atomEquiv (A.portAtom p))
    rw [ν.portAtom_map, μ.portAtom_map]
  portSide_map p := (ν.portSide_map _).trans (μ.portSide_map p)

theorem isCMolecule (μ : IncidenceMatch A B) (hB : B.IsCMolecule) : A.IsCMolecule := fun a => by
  rw [← μ.atomKind_map]
  exact hB _

/-- A match reads edge incidence at an atom on a side. -/
theorem edgeAtAtomOnSide_iff (μ : IncidenceMatch A B) (a : A.Atom) (side : Side) (e : A.Edge) :
    B.EdgeAtAtomOnSide (μ.atomEquiv a) side (μ.edgeEquiv e) ↔ A.EdgeAtAtomOnSide a side e := by
  rw [B.edgeAtAtomOnSide_iff, A.edgeAtAtomOnSide_iff]
  constructor
  · rintro ⟨q, hqa, hqs, hqe⟩
    refine ⟨μ.portEquiv.symm q, ?_, ?_, ?_⟩
    · apply μ.atomEquiv.injective
      rw [← μ.portAtom_map, Equiv.apply_symm_apply]
      exact hqa
    · rw [← μ.portSide_map, Equiv.apply_symm_apply]
      exact hqs
    · apply μ.edgeEquiv.injective
      rw [← μ.portEdge_map, Equiv.apply_symm_apply]
      exact hqe
  · rintro ⟨p, hpa, hps, hpe⟩
    exact ⟨μ.portEquiv p, by rw [μ.portAtom_map, hpa], by rw [μ.portSide_map, hps],
      by rw [μ.portEdge_map, hpe]⟩

/-- A match reads oriented bonds. -/
theorem parentVia_iff (μ : IncidenceMatch A B) (e : A.Edge) (a b : A.Atom) :
    B.ParentVia (μ.edgeEquiv e) (μ.atomEquiv a) (μ.atomEquiv b) ↔ A.ParentVia e a b := by
  unfold RawIncidence.ParentVia
  rw [μ.edgeForm_map, μ.edgeAtAtomOnSide_iff, μ.edgeAtAtomOnSide_iff]

/-- A match reads the parent relation. -/
theorem parent_iff (μ : IncidenceMatch A B) (a b : A.Atom) :
    B.Parent (μ.atomEquiv a) (μ.atomEquiv b) ↔ A.Parent a b := by
  constructor
  · rintro ⟨f, hf⟩
    refine ⟨μ.edgeEquiv.symm f, (μ.parentVia_iff _ a b).mp ?_⟩
    rw [Equiv.apply_symm_apply]
    exact hf
  · rintro ⟨e, he⟩
    exact ⟨μ.edgeEquiv e, (μ.parentVia_iff e a b).mpr he⟩

theorem bondAdjacent_iff (μ : IncidenceMatch A B) (a b : A.Atom) :
    B.BondAdjacent (μ.atomEquiv a) (μ.atomEquiv b) ↔ A.BondAdjacent a b := by
  unfold RawIncidence.BondAdjacent
  rw [μ.parent_iff, μ.parent_iff]

/-- Bond identities correspond. -/
def bondEdgeEquiv (μ : IncidenceMatch A B) : A.BondEdge ≃ B.BondEdge where
  toFun bond := ⟨μ.edgeEquiv bond.1, (μ.edgeForm_map bond.1).trans bond.2⟩
  invFun bond := ⟨μ.edgeEquiv.symm bond.1, by
    rw [← μ.edgeForm_map, Equiv.apply_symm_apply]
    exact bond.2⟩
  left_inv bond := Subtype.ext (μ.edgeEquiv.symm_apply_apply bond.1)
  right_inv bond := Subtype.ext (μ.edgeEquiv.apply_symm_apply bond.1)

/-- Every bond lies inside the whole atom set. -/
theorem bondsWithin_univ (M : RawIncidence) (h : M.BondOrientationWellFormed) :
    M.bondsWithin h Finset.univ = Finset.univ := by
  ext bond
  simp [RawIncidence.mem_bondsWithin]

/-- Definition 3.13's `#bond` of the whole atom set is read by a match. -/
theorem bondNumberWithin_univ (μ : IncidenceMatch A B) (hA : A.BondOrientationWellFormed)
    (hB : B.BondOrientationWellFormed) :
    B.bondNumberWithin hB Finset.univ = A.bondNumberWithin hA Finset.univ := by
  unfold RawIncidence.bondNumberWithin
  rw [bondsWithin_univ, bondsWithin_univ, Finset.card_univ, Finset.card_univ]
  exact (Fintype.card_congr μ.bondEdgeEquiv).symm

/-- The atoms of the whole atom set correspond. -/
def atomInUnivEquiv (μ : IncidenceMatch A B) :
    A.AtomIn Finset.univ ≃ B.AtomIn Finset.univ where
  toFun a := ⟨μ.atomEquiv a.1, Finset.mem_univ _⟩
  invFun b := ⟨μ.atomEquiv.symm b.1, Finset.mem_univ _⟩
  left_inv a := Subtype.ext (μ.atomEquiv.symm_apply_apply a.1)
  right_inv b := Subtype.ext (μ.atomEquiv.apply_symm_apply b.1)

/-- Bond connectivity of the whole atom set is read by a match. -/
theorem sameBondComponentWithin_univ_iff (μ : IncidenceMatch A B)
    (a b : A.AtomIn Finset.univ) :
    B.SameBondComponentWithin Finset.univ (μ.atomInUnivEquiv a) (μ.atomInUnivEquiv b) ↔
      A.SameBondComponentWithin Finset.univ a b := by
  constructor
  · intro hsame
    have hmap : ∀ x y : B.AtomIn Finset.univ,
        B.SameBondComponentWithin Finset.univ x y →
        A.SameBondComponentWithin Finset.univ (μ.atomInUnivEquiv.symm x)
          (μ.atomInUnivEquiv.symm y) := by
      intro x y hxy
      induction hxy with
      | rel x y hadj =>
          apply Relation.EqvGen.rel
          rw [← μ.bondAdjacent_iff]
          change B.BondAdjacent (μ.atomEquiv (μ.atomEquiv.symm x.1))
            (μ.atomEquiv (μ.atomEquiv.symm y.1))
          rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
          exact hadj
      | refl x => exact Relation.EqvGen.refl _
      | symm x y _ ih => exact Relation.EqvGen.symm _ _ ih
      | trans x y z _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂
    have h := hmap _ _ hsame
    rwa [μ.atomInUnivEquiv.symm_apply_apply, μ.atomInUnivEquiv.symm_apply_apply] at h
  · intro hsame
    induction hsame with
    | rel x y hadj => exact Relation.EqvGen.rel _ _ ((μ.bondAdjacent_iff x.1 y.1).mpr hadj)
    | refl x => exact Relation.EqvGen.refl _
    | symm x y _ ih => exact Relation.EqvGen.symm _ _ ih
    | trans x y z _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂

/-- Definition 3.13's `#comp` of the whole atom set is read by a match. -/
theorem bondComponentNumber_univ (μ : IncidenceMatch A B) :
    B.bondComponentNumber Finset.univ = A.bondComponentNumber Finset.univ := by
  unfold RawIncidence.bondComponentNumber
  exact (Fintype.card_congr (Quotient.congr μ.atomInUnivEquiv fun a b =>
    (μ.sameBondComponentWithin_univ_iff a b).symm)).symm

/-- **Definition 3.13's recollision number of the whole atom set is read by
a match.** -/
theorem recollisionNumber_univ (μ : IncidenceMatch A B) (hA : A.BondOrientationWellFormed)
    (hB : B.BondOrientationWellFormed) :
    B.recollisionNumber hB Finset.univ = A.recollisionNumber hA Finset.univ := by
  unfold RawIncidence.recollisionNumber
  rw [μ.bondNumberWithin_univ hA hB, μ.bondComponentNumber_univ, Finset.card_univ,
    Finset.card_univ, Fintype.card_congr μ.atomEquiv]

end IncidenceMatch

end
end Boltzmann.Estimates.Section15QuantitativeTree
