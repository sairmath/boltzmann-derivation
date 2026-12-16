module

public import Boltzmann.Molecule.Cutting.Prop1218StageTwoSeedCounts

/-!
# Ambient lower ov-components that contain the actual seeds

Definition 8.4(2), printed page 69, permits its path vertices to range over
the ambient molecule. The later restricted marked quotient instead keeps
all turning vertices among the marks. This module records the former
reading on the current lower carrier L, with all adjacency still evaluated
in the same surviving whole state S. Only ambient classes containing a
seed are counted; ambient classes without seeds are excluded.

Every restricted seed path is an ambient lower path. The identity on
seed representatives therefore gives a surjection from the restricted
quotient onto the ambient classes containing seeds. This proves only the
count direction needed to consume an ambient large-branch threshold. It
does not assert equivalence of the two path conventions, settle the
different quantifier in Definition 8.4(3), or transport a detached raw
incidence. In particular the old uncut ambient relation is not substituted
for the current-state adjacency.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}

/-- Current ambient lower quotient classes containing at least one seed.
Only A intersect L is represented, and the comparison theorem below uses
the source inclusion A subset L so that no seed is omitted. -/
noncomputable def proposition1218StageTwoAmbientSeedComponents (M : RawIncidence)
    (S L A : Finset M.Atom) : Finset (M.proposition1218OvComponent S L) := by
  classical
  exact Finset.univ.image fun a : M.AtomIn (A ∩ L) =>
    M.proposition1218AtomOvComponent S L ⟨a.1, (Finset.mem_inter.mp a.2).2⟩

/-- The number of current ambient lower classes meeting the seeds, rather
than the number of all ambient lower classes. -/
noncomputable def proposition1218StageTwoAmbientSeedCount (M : RawIncidence)
    (S L A : Finset M.Atom) : ℕ :=
  (M.proposition1218StageTwoAmbientSeedComponents S L A).card

/-- Every counted ambient class has an actual lower seed representative. -/
theorem p1218_mem_ambientSeedComponents (S L A : Finset M.Atom)
    (K : M.proposition1218OvComponent S L) :
    K ∈ M.proposition1218StageTwoAmbientSeedComponents S L A ↔
      ∃ a : M.AtomIn L, a.1 ∈ A ∧ M.proposition1218AtomOvComponent S L a = K := by
  classical
  unfold proposition1218StageTwoAmbientSeedComponents
  constructor
  · intro member
    obtain ⟨a, _, equal⟩ := Finset.mem_image.mp member
    exact ⟨⟨a.1, (Finset.mem_inter.mp a.2).2⟩,
      (Finset.mem_inter.mp a.2).1, equal⟩
  · rintro ⟨a, seed, equal⟩
    exact Finset.mem_image.mpr
      ⟨⟨a.1, Finset.mem_inter.mpr ⟨seed, a.2⟩⟩, Finset.mem_univ _, equal⟩

/-- Restricted seed classes surject onto current ambient lower classes
meeting those seeds. The path map is the existing carrier inclusion and
the representatives are unchanged; no matching or count bound is assumed. -/
theorem p1218_ambientSeedCount_le_restricted
    {S L A : Finset M.Atom} (hAL : A ⊆ L) :
    M.proposition1218StageTwoAmbientSeedCount S L A ≤
      M.proposition1218OvComponentNumber S A := by
  classical
  let lift := M.proposition1218OvComponentIncl S hAL
  have member (q : M.proposition1218OvComponent S A) :
      lift q ∈ M.proposition1218StageTwoAmbientSeedComponents S L A := by
    obtain ⟨a, rfl⟩ := Quotient.exists_rep q
    exact (p1218_mem_ambientSeedComponents S L A _).mpr
      ⟨⟨a.1, hAL a.2⟩, a.2, rfl⟩
  let cover : M.proposition1218OvComponent S A →
      ↥(M.proposition1218StageTwoAmbientSeedComponents S L A) :=
    fun q => ⟨lift q, member q⟩
  have surjective : Function.Surjective cover := by
    intro q
    obtain ⟨a, seed, equal⟩ := (p1218_mem_ambientSeedComponents S L A q.1).mp q.2
    refine ⟨M.proposition1218AtomOvComponent S A ⟨a.1, seed⟩, Subtype.ext ?_⟩
    change M.proposition1218AtomOvComponent S L ⟨a.1, hAL seed⟩ = q.1
    exact equal
  have bound := Nat.card_le_card_of_surjective cover surjective
  have targetCard : Nat.card ↥(M.proposition1218StageTwoAmbientSeedComponents S L A) =
      (M.proposition1218StageTwoAmbientSeedComponents S L A).card := by
    rw [Nat.card_eq_fintype_card]
    exact Fintype.card_coe _
  simpa only [targetCard, proposition1218StageTwoAmbientSeedCount,
    proposition1218OvComponentNumber] using bound

/-- The actual source Z0 lies in lower, so its ambient count is bounded
by the established restricted count in the same state and on the same seeds. -/
theorem p1218_ambientZ0Count_le_restricted (S L : Finset M.Atom) :
    M.proposition1218StageTwoAmbientSeedCount S L
        (M.proposition1218StageTwoZ0 S L) ≤
      M.proposition1218OvComponentNumber S (M.proposition1218StageTwoZ0 S L) :=
  p1218_ambientSeedCount_le_restricted
    ((p1218_stageTwoZ0_subset_degreeThree S L).trans (p1218_stageTwoDegreeThree_subset S L))

end Boltzmann.Molecule.RawIncidence
