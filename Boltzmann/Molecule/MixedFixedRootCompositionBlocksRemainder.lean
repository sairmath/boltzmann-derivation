module

public import Boltzmann.Molecule.MixedFixedRootCompositionBlocksRun
public import Boltzmann.Molecule.Cutting.Prop1218ActualFreeOutputDeletion
public import Boltzmann.Molecule.Cutting.Prop1218StageFourSecondFreePorts
public import Boltzmann.Molecule.ActualOperationGraft
public import Boltzmann.Molecule.ActualGeneralFreeFullness
public import Boltzmann.Molecule.Definition83AffectedSegmentPorts

/-!
# Refined co-spine blocks, II: iterated free outputs read in the target

Locked arXiv:2408.07818v3, Definition 8.3(2a) and Remark 8.6(1), printed
pp. 68–69: on the free side every maximal ov-segment is preserved, with the
atoms on the fixed side neglected.

A `FreeRemainder T` is a full molecule obtained from the full molecule `T`
by a finite sequence of actual free outputs (`generalCutOutputData … true`),
together with the literal atom and port readers into `T`. The fields record
what the existing free-output deletion theorems give: deleting a set `D` of
its atoms leaves exactly the fixed ports, intact segments and degrees that
`T` has after deleting the image of `D`. Hence the atoms on the fixed side of
the earlier free outputs are NOT deleted in `T`: they are chronologically
later blocks.

* `FreeRemainder.root`: `T` itself; `FreeRemainder.peel`: one more actual
  free output. Both are constructed from the existing actual outputs; no
  field is assumed.
* `segmentIntact_of_degreeIn_eq_four`: an atom of chronological degree 4
  has every segment through it intact (an O atom's top port is serial to a
  bottom port of the same segment).
* `isEmpty_affected_of_four`: hence a block whose atoms have chronological
  degree 4 is cut off without any affected maximal ov-segment.

Nonclaims: no measure, kernel or co-spine is constructed here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MixedFixedRootComposition.Blocks

open MoleculeData.GeneralCutComponents ActualGeneralFreeFullness ActualProfileCutTree.P818
open RawIncidence RawIncidence.OvSegment.AffectedSegmentPorts

attribute [local instance] Classical.propDecidable

/-- A full iterated free output of `T`, with its literal readers into `T`. -/
structure FreeRemainder (T : MoleculeData) where
  data : MoleculeData
  wf : data.WellFormed
  full : data.IsFull
  atom : data.incidence.Atom ↪ T.incidence.Atom
  port : data.incidence.Port → T.incidence.Port
  portAtom : ∀ p, atom (data.incidence.portAtom p) = T.incidence.portAtom (port p)
  portSide : ∀ p, data.incidence.portSide p = T.incidence.portSide (port p)
  atomKind : ∀ a, data.incidence.atomKind a = T.incidence.atomKind (atom a)
  fixed_iff : ∀ (D : Finset data.incidence.Atom) (p : data.incidence.Port),
    data.incidence.portForm (Finset.univ \ D) p = .nonemptyEnd .fixed ↔
      T.incidence.portForm (Finset.univ \ D.map atom) (port p) = .nonemptyEnd .fixed
  intact_iff : ∀ (D : Finset data.incidence.Atom) (p : data.incidence.Port),
    data.incidence.SegmentIntact (Finset.univ \ D) (data.incidence.portEdge p) ↔
      T.incidence.SegmentIntact (Finset.univ \ D.map atom) (T.incidence.portEdge (port p))
  degree : ∀ (D : Finset data.incidence.Atom) (a : data.incidence.Atom),
    data.incidence.degreeIn (Finset.univ \ D) a =
      T.incidence.degreeIn (Finset.univ \ D.map atom) (atom a)

namespace FreeRemainder

variable {T : MoleculeData}

/-- The target itself. -/
def root (T : MoleculeData) (wf : T.WellFormed) (full : T.IsFull) : FreeRemainder T where
  data := T
  wf := wf
  full := full
  atom := Function.Embedding.refl _
  port := id
  portAtom := fun _ => rfl
  portSide := fun _ => rfl
  atomKind := fun _ => rfl
  fixed_iff := fun D p => by rw [Finset.map_refl]; rfl
  intact_iff := fun D p => by rw [Finset.map_refl]; rfl
  degree := fun D a => by rw [Finset.map_refl]; rfl

theorem outputAtom_mem (R : FreeRemainder T) (A : Finset R.data.incidence.Atom)
    (a : (generalCutOutputData R.data R.wf A true).incidence.Atom) :
    outputAtomEmbedding R.data R.wf A true a ∈ A :=
  of_decide_eq_true (generalCutOutputAtomEquiv R.data R.wf A true a).property

/-- The free-output state after deleting `D` is the complement of `D`. -/
theorem output_state (R : FreeRemainder T) (A : Finset R.data.incidence.Atom)
    (D : Finset (generalCutOutputData R.data R.wf A true).incidence.Atom) :
    Finset.univ.filter (fun a => (generalCutOutputAtomEquiv R.data R.wf A true a).val ∉
        D.map (outputAtomEmbedding R.data R.wf A true)) = Finset.univ \ D := by
  ext a
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff]
  rw [← outputAtomEmbedding_apply, Finset.mem_map' (outputAtomEmbedding R.data R.wf A true)]

theorem map_subset (R : FreeRemainder T) (A : Finset R.data.incidence.Atom)
    (D : Finset (generalCutOutputData R.data R.wf A true).incidence.Atom) :
    D.map (outputAtomEmbedding R.data R.wf A true) ⊆ A := by
  intro x hx
  obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp hx
  exact outputAtom_mem R A a

/-- **One more actual free output.** All fields come from the existing
free-output deletion theorems. -/
noncomputable def peel (R : FreeRemainder T) (A : Finset R.data.incidence.Atom) : FreeRemainder T where
  data := generalCutOutputData R.data R.wf A true
  wf := generalCutOutputData_wellFormed R.data R.wf A true
  full := generalCutOutput_free_isFull R.data R.wf A R.full
  atom := (outputAtomEmbedding R.data R.wf A true).trans R.atom
  port := fun p => R.port (generalCutOutputPortEquiv R.data R.wf A true p).val
  portAtom := by
    intro p
    obtain ⟨_, owners, _, _, _⟩ := p1218_actual_output_literal_decoders R.data R.wf A true
    rw [Function.Embedding.trans_apply, outputAtomEmbedding_apply, ← owners p]
    exact R.portAtom _
  portSide := by
    intro p
    obtain ⟨_, _, _, sides, _⟩ := p1218_actual_output_literal_decoders R.data R.wf A true
    exact (sides p).trans (R.portSide _)
  atomKind := by
    intro a
    obtain ⟨kinds, _, _, _, _⟩ := p1218_actual_output_literal_decoders R.data R.wf A true
    rw [Function.Embedding.trans_apply, outputAtomEmbedding_apply]
    exact (kinds a).trans (R.atomKind _)
  fixed_iff := by
    intro D p
    have key := p1218_actual_free_output_fixed_sdiff_iff R.data R.wf A
      (D.map (outputAtomEmbedding R.data R.wf A true)) (map_subset R A D) p
    rw [output_state R A D] at key
    rw [key, R.fixed_iff, Finset.map_map]
  intact_iff := by
    intro D p
    have key := p1218_actual_free_output_segmentIntact_sdiff_iff R.data R.wf A
      (D.map (outputAtomEmbedding R.data R.wf A true)) (map_subset R A D) p
    rw [output_state R A D] at key
    rw [key, R.intact_iff, Finset.map_map]
  degree := by
    intro D a
    have key := p1218_actual_free_output_degree_sdiff R.data R.wf A
      (D.map (outputAtomEmbedding R.data R.wf A true)) (map_subset R A D) a
    rw [output_state R A D] at key
    rw [key, R.degree, Finset.map_map]
    rfl

@[simp] theorem peel_data (R : FreeRemainder T) (A : Finset R.data.incidence.Atom) :
    (R.peel A).data = generalCutOutputData R.data R.wf A true := rfl

theorem peel_atom_apply (R : FreeRemainder T) (A : Finset R.data.incidence.Atom)
    (a : (generalCutOutputData R.data R.wf A true).incidence.Atom) :
    (R.peel A).atom a = R.atom (outputAtomEmbedding R.data R.wf A true a) := rfl

/-- The atoms of the next free output are the images of the selection. -/
theorem mem_range_peel_atom (R : FreeRemainder T) (A : Finset R.data.incidence.Atom)
    (x : T.incidence.Atom) :
    x ∈ Set.range (R.peel A).atom ↔ ∃ a ∈ A, R.atom a = x := by
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨_, outputAtom_mem R A a, rfl⟩
  · rintro ⟨a, ha, rfl⟩
    obtain ⟨b, hb⟩ := (outputAtomEmbedding_mem_iff R.data R.wf A true a).mpr
      (decide_eq_true ha)
    exact ⟨b, by rw [peel_atom_apply, hb]⟩

end FreeRemainder

/-! ## Degree four means no broken segment -/

/-- **A chronological degree-4 atom has only intact segments.** A broken
segment would give a fixed end at a C atom or at an O bottom port; at an O
top port the serial bottom port lies on the same maximal segment. -/
theorem segmentIntact_of_degreeIn_eq_four (M : RawIncidence) (hpath : M.LinePathWellFormed)
    (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    {S : Finset M.Atom} {x : M.Atom} (h : M.degreeIn S x = 4)
    (p : M.Port) (hp : M.portAtom p = x) : M.SegmentIntact S (M.portEdge p) := by
  have balance := M.degreeIn_add_card_fixedPortsIn top bottom S x
  have empty : M.fixedPortsIn S x = ∅ := by
    apply Finset.card_eq_zero.mp
    omega
  have nonFixed : ∀ q : M.Port, M.portAtom q = x → M.portForm S q ≠ .nonemptyEnd .fixed := by
    intro q hq hfix
    have : q ∈ M.fixedPortsIn S x := (M.mem_fixedPortsIn S x q).mpr ⟨hq, hfix⟩
    rw [empty] at this
    exact Finset.notMem_empty q this
  by_contra broken
  cases hkind : M.atomKind x with
  | C =>
      exact nonFixed p hp (M.portForm_of_broken_cAtom broken (hp ▸ hkind))
  | O =>
      cases hside : M.portSide p with
      | bottom =>
          exact nonFixed p hp (M.portForm_of_broken_oAtom_bottom broken (hp ▸ hkind) hside)
      | top =>
          have htop : M.EdgeAtAtomOnSide x .top (M.portEdge p) :=
            (M.edgeAtAtomOnSide_iff _ _ _).mpr ⟨p, hp, hside, rfl⟩
          obtain ⟨lower, serial⟩ := hpath.exists_serialAt_of_top_incidence htop
          have same := M.sameMaximalOvSegment_of_serialAt_oAtom hkind serial
          obtain ⟨q, hq, hqside, hqedge⟩ := (M.edgeAtAtomOnSide_iff _ _ _).mp serial.1
          have brokenq : ¬ M.SegmentIntact S (M.portEdge q) := by
            rw [hqedge, M.segmentIntact_congr S same]
            exact broken
          exact nonFixed q hq (M.portForm_of_broken_oAtom_bottom brokenq (hq ▸ hkind) hqside)

/-- A selection whose complement keeps all its segments is unaffected. -/
theorem isEmpty_affected_of_intact (M : RawIncidence) (hpath : M.LinePathWellFormed)
    (selection : Finset M.Atom)
    (intact : ∀ p : M.Port, M.portAtom p ∉ selection →
      M.SegmentIntact (Finset.univ \ selection) (M.portEdge p)) :
    IsEmpty (AffectedOriginalClass hpath selection) := by
  refine ⟨fun cls => ?_⟩
  obtain ⟨⟨a, ha, hsel⟩, ⟨b, hb, hnsel⟩⟩ := cls.property
  obtain ⟨p, hp, hseg⟩ := (M.mem_segmentAtoms _ b).mp hb
  have hsub : M.segmentAtoms (canonicalOriginalSegment hpath cls.val).firstEdge ⊆
      Finset.univ \ selection := by
    rw [M.segmentAtoms_congr hseg]
    exact intact p (hp ▸ hnsel)
  exact (Finset.mem_sdiff.mp (hsub ha)).2 hsel

namespace FreeRemainder

variable {T : MoleculeData}

/-- The images of a selection's complement, read through the remainder. -/
theorem map_filter_not_mem (R : FreeRemainder T) (B rest : Finset T.incidence.Atom)
    (disjoint : Disjoint B rest)
    (image : ∀ x, x ∈ B ∪ rest ↔ x ∈ Set.range R.atom) :
    (Finset.univ.filter (fun a => R.atom a ∉ B)).map R.atom = rest := by
  ext x
  simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨a, ha, rfl⟩
    rcases Finset.mem_union.mp ((image _).mpr ⟨a, rfl⟩) with h | h
    · exact absurd h ha
    · exact h
  · intro hx
    obtain ⟨a, rfl⟩ := (image x).mp (Finset.mem_union_right _ hx)
    exact ⟨a, fun hB => Finset.disjoint_left.mp disjoint hB hx, rfl⟩

/-- **A degree-4 block is cut off without an affected segment.** -/
theorem isEmpty_affected_of_four (R : FreeRemainder T) (B rest : Finset T.incidence.Atom)
    (twf : T.WellFormed) (four : ∀ x ∈ B, T.incidence.degreeIn (Finset.univ \ rest) x = 4)
    (disjoint : Disjoint B rest)
    (image : ∀ x, x ∈ B ∪ rest ↔ x ∈ Set.range R.atom) :
    IsEmpty (AffectedOriginalClass R.wf.linePathWellFormed
      (Finset.univ.filter (fun a => R.atom a ∉ B))) := by
  apply isEmpty_affected_of_intact _ R.wf.linePathWellFormed
  intro p hp
  have hp' : R.atom (R.data.incidence.portAtom p) ∈ B := by
    simpa only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] using hp
  rw [R.intact_iff, map_filter_not_mem R B rest disjoint image]
  exact segmentIntact_of_degreeIn_eq_four T.incidence twf.linePathWellFormed
    twf.atomsHaveTwoTopPorts twf.atomsHaveTwoBottomPorts
    (four _ (by rw [← R.portAtom]; exact hp')) _ rfl

/-- The singleton deletion state of a remainder atom. -/
theorem sdiff_erase (R : FreeRemainder T) (s : R.data.incidence.Atom) :
    Finset.univ \ Finset.univ.erase s = ({s} : Finset R.data.incidence.Atom) := by
  ext a
  simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_erase, true_and,
    Finset.mem_singleton]
  constructor
  · intro h; by_contra hne; exact h ⟨hne, trivial⟩
  · rintro rfl ⟨hne, _⟩; exact hne rfl

/-- The other atoms of a remainder are exactly the earlier blocks. -/
theorem erase_map (R : FreeRemainder T) (s : R.data.incidence.Atom)
    (rest : Finset T.incidence.Atom) (hs : R.atom s ∉ rest)
    (image : ∀ x, x ∈ {R.atom s} ∪ rest ↔ x ∈ Set.range R.atom) :
    (Finset.univ.erase s).map R.atom = rest := by
  ext x
  simp only [Finset.mem_map, Finset.mem_erase, Finset.mem_univ, and_true]
  constructor
  · rintro ⟨a, ha, rfl⟩
    rcases Finset.mem_union.mp ((image _).mpr ⟨a, rfl⟩) with h | h
    · exact absurd (R.atom.injective (Finset.mem_singleton.mp h)) ha
    · exact h
  · intro hx
    obtain ⟨a, rfl⟩ := (image x).mp (Finset.mem_union_right _ hx)
    exact ⟨a, fun h => hs (h ▸ hx), rfl⟩

/-- **Singleton chronological degree.** -/
theorem degree_singleton (R : FreeRemainder T) (s : R.data.incidence.Atom)
    (rest : Finset T.incidence.Atom) (hs : R.atom s ∉ rest)
    (image : ∀ x, x ∈ {R.atom s} ∪ rest ↔ x ∈ Set.range R.atom) :
    R.data.incidence.degreeIn {s} s =
      T.incidence.degreeIn (Finset.univ \ rest) (R.atom s) := by
  rw [← sdiff_erase R s, R.degree, erase_map R s rest hs image]

/-- **Singleton chronological fixed ports.** -/
theorem fixed_singleton (R : FreeRemainder T) (s : R.data.incidence.Atom)
    (rest : Finset T.incidence.Atom) (hs : R.atom s ∉ rest)
    (image : ∀ x, x ∈ {R.atom s} ∪ rest ↔ x ∈ Set.range R.atom)
    (p : R.data.incidence.Port) :
    R.data.incidence.portForm {s} p = .nonemptyEnd .fixed ↔
      T.incidence.portForm (Finset.univ \ rest) (R.port p) = .nonemptyEnd .fixed := by
  rw [← sdiff_erase R s, R.fixed_iff, erase_map R s rest hs image]

end FreeRemainder

end Boltzmann.Molecule.MixedFixedRootComposition.Blocks
