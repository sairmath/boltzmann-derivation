module

public import Boltzmann.Molecule.Cutting.Section12SegmentCount

/-!
# The counting functional of identity (12.1)

Locked source: arXiv:2408.07818v3, proof of Proposition 12.2(3), printed page
128:

> "Next, define `σ := #bo/fr − 3|M|` and consider its increment under cutting
> operations, where `#bo/fr` is the number of bonds plus the number of free ends
> (not counting fixed ends), and `|M|` is the number of (remaining) atoms in
> `M`.  It is straightforward to check that cutting a `{2}`, `{33}`, `{3}` and
> `{4}` molecule increases the value of `σ` by 1, 1, 0 and −1."

and

> "`#bo/fr = (total deg of all atoms) − #bond`"

The second display is the definition used here: `boFrCount` is the total degree
of the state minus the number of its bonds, so `σ` is expressible entirely in
the port representation.  The increment of the total degree is the degree law of
Definition 8.3, and the increment of the bond count is controlled by the path
identity `card_bondsInSegment_add_one`.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

namespace RawIncidence

variable {M : RawIncidence}

/-! ## The three counts -/

/-- The bonds of a cut state: the original bonds whose maximal ov-segment is
still intact. -/
noncomputable def stateBondCount (M : RawIncidence) (S : Finset M.Atom) : ℕ := by
  classical
  exact (M.edgeFinset.filter fun e =>
    M.edgeForm e = .bond ∧ M.SegmentIntact S e).card

/-- The total degree of a cut state. -/
noncomputable def degreeSum (M : RawIncidence) (S : Finset M.Atom) : ℕ :=
  ∑ a ∈ S, M.degreeIn S a

/-- `#bo/fr` of Proposition 12.2(3): bonds plus free ends, which is the total
degree minus the number of bonds because a bond is counted at both of its
atoms. -/
noncomputable def boFrCount (M : RawIncidence) (S : Finset M.Atom) : ℤ :=
  (M.degreeSum S : ℤ) - (M.stateBondCount S : ℤ)

/-- The counting functional `σ = #bo/fr − 3|M|` of identity (12.1). -/
noncomputable def sigmaCount (M : RawIncidence) (S : Finset M.Atom) : ℤ :=
  M.boFrCount S - 3 * (S.card : ℤ)

/-! ## The bonds destroyed and the fixed ends created by a cut -/

/-- The bonds a cut destroys. -/
noncomputable def destroyedBonds (M : RawIncidence) (S T : Finset M.Atom) :
    Finset M.Edge := by
  classical
  exact M.edgeFinset.filter fun e =>
    M.edgeForm e = .bond ∧ M.SegmentIntact S e ∧ ¬ M.SegmentIntact T e

theorem mem_destroyedBonds (M : RawIncidence) (S T : Finset M.Atom)
    (e : M.Edge) :
    e ∈ M.destroyedBonds S T ↔
      M.edgeForm e = .bond ∧ M.SegmentIntact S e ∧ ¬ M.SegmentIntact T e := by
  classical
  simp [destroyedBonds]

/-- The total number of fixed ends a cut creates. -/
noncomputable def newlyFixedCount (M : RawIncidence) (S T : Finset M.Atom) :
    ℕ :=
  ∑ a ∈ T, (M.newlyFixedPortsAt S T a).card

/-- Cutting splits the surviving bonds into those that stay and those that
go. -/
theorem bondCount_eq (M : RawIncidence) {S T : Finset M.Atom} (hsub : T ⊆ S) :
    M.stateBondCount S = M.stateBondCount T + (M.destroyedBonds S T).card := by
  classical
  set s : Finset M.Edge :=
    M.edgeFinset.filter fun e => M.edgeForm e = .bond ∧ M.SegmentIntact S e
      with hs
  have hkeep : s.filter (fun e => M.SegmentIntact T e) =
      M.edgeFinset.filter fun e => M.edgeForm e = .bond ∧ M.SegmentIntact T e := by
    ext e
    simp only [hs, Finset.mem_filter, edgeFinset, Finset.mem_univ, true_and]
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2.mono hsub⟩, h.2⟩⟩
  have hgo : s.filter (fun e => ¬ M.SegmentIntact T e) =
      M.destroyedBonds S T := by
    ext e
    simp only [hs, Finset.mem_filter, edgeFinset, Finset.mem_univ, true_and,
      mem_destroyedBonds]
    tauto
  have hsplit := Finset.card_filter_add_card_filter_not (s := s)
    (fun e => M.SegmentIntact T e)
  rw [hkeep, hgo] at hsplit
  have hSc : M.stateBondCount S = s.card := rfl
  have hTc : M.stateBondCount T =
      (M.edgeFinset.filter fun e =>
        M.edgeForm e = .bond ∧ M.SegmentIntact T e).card := rfl
  omega

/-! ## The degree law in aggregate -/

/-- The degree law of Definition 8.3, summed over the surviving atoms. -/
theorem degreeSum_erase (M : RawIncidence) (hpath : M.LinePathWellFormed)
    (hreg : M.IsRegular) {S : Finset M.Atom} {n : M.Atom} (hn : n ∈ S) :
    M.degreeSum (S.erase n) + M.newlyFixedCount S (S.erase n) +
      M.degreeIn S n = M.degreeSum S := by
  classical
  have hpointwise : ∀ a ∈ S.erase n,
      M.degreeIn (S.erase n) a + (M.newlyFixedPortsAt S (S.erase n) a).card =
        M.degreeIn S a := by
    intro a ha
    exact M.degreeIn_add_card_newlyFixedPortsAt hpath hreg
      (Finset.erase_subset n S) ha
  have hsum : ∑ a ∈ S.erase n,
      (M.degreeIn (S.erase n) a + (M.newlyFixedPortsAt S (S.erase n) a).card)
        = ∑ a ∈ S.erase n, M.degreeIn S a :=
    Finset.sum_congr rfl hpointwise
  rw [Finset.sum_add_distrib] at hsum
  have herase : ∑ a ∈ S.erase n, M.degreeIn S a + M.degreeIn S n =
      ∑ a ∈ S, M.degreeIn S a := Finset.sum_erase_add S _ hn
  unfold degreeSum newlyFixedCount
  omega


/-! ## Fibering a single cut over the maximal ov-segments it destroys -/

/-- A maximal ov-segment intact in a state is destroyed by erasing one atom
exactly when that atom lies on it. -/
theorem not_segmentIntact_erase_iff (M : RawIncidence) {S : Finset M.Atom}
    {n : M.Atom} {e : M.Edge} (hS : M.SegmentIntact S e) :
    ¬ M.SegmentIntact (S.erase n) e ↔ n ∈ M.segmentAtoms e := by
  classical
  constructor
  · intro hbroken
    obtain ⟨x, hx, hxT⟩ := M.exists_removed_atom_of_not_segmentIntact hbroken
    have hxS : x ∈ S := hS hx
    have : x = n := by
      by_contra hne
      exact hxT (Finset.mem_erase.mpr ⟨hne, hxS⟩)
    exact this ▸ hx
  · intro hn hint
    exact (Finset.mem_erase.mp (hint hn)).1 rfl

/-- The maximal ov-segments that a single cut destroys. -/
noncomputable def affectedClasses (M : RawIncidence) (S : Finset M.Atom)
    (n : M.Atom) : Finset (Finset M.Edge) := by
  classical
  exact (M.edgeFinset.filter fun e =>
    M.SegmentIntact S e ∧ n ∈ M.segmentAtoms e).image M.maximalOvSegmentEdges

theorem mem_affectedClasses_of (M : RawIncidence) {S : Finset M.Atom}
    {n : M.Atom} {e : M.Edge} (hS : M.SegmentIntact S e)
    (hn : n ∈ M.segmentAtoms e) :
    M.maximalOvSegmentEdges e ∈ M.affectedClasses S n := by
  classical
  refine Finset.mem_image.mpr ⟨e, ?_, rfl⟩
  simp only [Finset.mem_filter, edgeFinset, Finset.mem_univ, true_and]
  exact ⟨hS, hn⟩

/-- Membership in the class of an edge transfers intactness and the cut atom. -/
theorem segmentIntact_of_mem_maximalOvSegmentEdges (M : RawIncidence)
    {S : Finset M.Atom} {e f : M.Edge}
    (hf : f ∈ M.maximalOvSegmentEdges e) (hS : M.SegmentIntact S e) :
    M.SegmentIntact S f :=
  (M.segmentIntact_congr S ((M.mem_maximalOvSegmentEdges e f).mp hf)).mp hS

/-- The destroyed bonds of one class are exactly the bonds of that class. -/
theorem filter_destroyedBonds_class (M : RawIncidence) {S : Finset M.Atom}
    {n : M.Atom} {e : M.Edge} (hS : M.SegmentIntact S e)
    (hn : n ∈ M.segmentAtoms e) :
    (M.destroyedBonds S (S.erase n)).filter
        (fun f => M.maximalOvSegmentEdges f = M.maximalOvSegmentEdges e) =
      M.bondsInSegment e := by
  classical
  ext f
  simp only [Finset.mem_filter, mem_destroyedBonds, mem_bondsInSegment]
  constructor
  · rintro ⟨⟨hbond, _, _⟩, hclass⟩
    refine ⟨?_, hbond⟩
    exact (M.maximalOvSegmentEdges_eq_iff e f).mp hclass.symm
  · rintro ⟨hsame, hbond⟩
    have hfS : M.SegmentIntact S f := (M.segmentIntact_congr S hsame).mp hS
    have hfn : n ∈ M.segmentAtoms f := by
      rw [← M.segmentAtoms_congr hsame]; exact hn
    refine ⟨⟨hbond, hfS, (M.not_segmentIntact_erase_iff hfS).mpr hfn⟩, ?_⟩
    exact ((M.maximalOvSegmentEdges_eq_iff e f).mpr hsame).symm



/-! ## The ports at which a single cut creates a fixed end -/

/-- All ports at which a cut creates a new fixed end. -/
noncomputable def newlyFixedPorts (M : RawIncidence) (S T : Finset M.Atom) :
    Finset M.Port := by
  classical
  exact M.portFinset.filter fun p => M.portAtom p ∈ T ∧
    M.portForm S p ≠ .nonemptyEnd .fixed ∧
    M.portForm T p = .nonemptyEnd .fixed

theorem mem_newlyFixedPorts (M : RawIncidence) (S T : Finset M.Atom)
    (p : M.Port) :
    p ∈ M.newlyFixedPorts S T ↔ M.portAtom p ∈ T ∧
      M.portForm S p ≠ .nonemptyEnd .fixed ∧
      M.portForm T p = .nonemptyEnd .fixed := by
  classical
  simp [newlyFixedPorts]

theorem card_newlyFixedPorts (M : RawIncidence) (S T : Finset M.Atom) :
    (M.newlyFixedPorts S T).card = M.newlyFixedCount S T := by
  classical
  rw [Finset.card_eq_sum_card_fiberwise
    (f := M.portAtom) (t := T) (fun p hp => ((M.mem_newlyFixedPorts S T p).mp hp).1)]
  refine Finset.sum_congr rfl fun a ha => ?_
  congr 1
  ext p
  simp only [Finset.mem_filter, mem_newlyFixedPorts, mem_newlyFixedPortsAt]
  constructor
  · rintro ⟨⟨_, hS, hT⟩, hatom⟩
    exact ⟨hatom, hS, hT⟩
  · rintro ⟨hatom, hS, hT⟩
    exact ⟨⟨hatom ▸ ha, hS, hT⟩, hatom⟩

/-- Every new fixed end sits on a maximal ov-segment the cut destroys. -/
theorem maximalOvSegmentEdges_mem_affectedClasses (M : RawIncidence)
    {S : Finset M.Atom} {n : M.Atom} {p : M.Port}
    (hp : p ∈ M.newlyFixedPorts S (S.erase n)) :
    M.maximalOvSegmentEdges (M.portEdge p) ∈ M.affectedClasses S n := by
  classical
  rw [mem_newlyFixedPorts] at hp
  obtain ⟨hintact, hbroken, _, _, _⟩ :=
    M.exists_cut_atom_of_mem_newlyFixedPortsAt (Finset.erase_subset n S)
      ((M.mem_newlyFixedPortsAt S (S.erase n) (M.portAtom p) p).mpr
        ⟨rfl, hp.2.1, hp.2.2⟩)
  exact M.mem_affectedClasses_of hintact
    ((M.not_segmentIntact_erase_iff hintact).mp hbroken)

/-- On each destroyed maximal ov-segment the cut creates exactly one fixed end
at each surviving atom. -/
theorem card_filter_newlyFixedPorts_class (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hreg : M.IsRegular) (h104 : M.NoTwoOvSegments) {S : Finset M.Atom}
    {n : M.Atom} {e : M.Edge} (hS : M.SegmentIntact S e)
    (hn : n ∈ M.segmentAtoms e) :
    ((M.newlyFixedPorts S (S.erase n)).filter
        (fun p => M.maximalOvSegmentEdges (M.portEdge p) =
          M.maximalOvSegmentEdges e)).card =
      ((M.segmentAtoms e).erase n).card := by
  classical
  have hmaps : ∀ p ∈ (M.newlyFixedPorts S (S.erase n)).filter
      (fun p => M.maximalOvSegmentEdges (M.portEdge p) =
        M.maximalOvSegmentEdges e),
      M.portAtom p ∈ (M.segmentAtoms e).erase n := by
    intro p hp
    rw [Finset.mem_filter, mem_newlyFixedPorts] at hp
    refine Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hp.1.1).1, ?_⟩
    have hsame : M.SameMaximalOvSegment e (M.portEdge p) :=
      (M.maximalOvSegmentEdges_eq_iff e (M.portEdge p)).mp hp.2.symm
    rw [M.segmentAtoms_congr hsame]
    exact M.portAtom_mem_segmentAtoms p
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  have hterm : ∀ a ∈ (M.segmentAtoms e).erase n,
      (((M.newlyFixedPorts S (S.erase n)).filter
        (fun p => M.maximalOvSegmentEdges (M.portEdge p) =
          M.maximalOvSegmentEdges e)).filter
        (fun p => M.portAtom p = a)).card = 1 := by
    intro a ha
    obtain ⟨hane, hamem⟩ := Finset.mem_erase.mp ha
    obtain ⟨r, hratom, hrsame⟩ := (M.mem_segmentAtoms e a).mp hamem
    have hrintact : M.SegmentIntact S (M.portEdge r) :=
      (M.segmentIntact_congr S hrsame).mp hS
    have hrn : n ∈ M.segmentAtoms (M.portEdge r) := by
      rw [← M.segmentAtoms_congr hrsame]; exact hn
    obtain ⟨r', hr'atom, hr'mem, hr'same, _⟩ :=
      M.exists_mem_newlyFixedPortsAt_of_live hpath hreg (T := S.erase n) hratom
        hrintact hrn (Ne.symm hane) (by simp)
    have hsub : (((M.newlyFixedPorts S (S.erase n)).filter
        (fun p => M.maximalOvSegmentEdges (M.portEdge p) =
          M.maximalOvSegmentEdges e)).filter (fun p => M.portAtom p = a)) ⊆
        M.newlyFixedPortsAt S (S.erase n) a := by
      intro p hp
      rw [Finset.mem_filter, Finset.mem_filter, mem_newlyFixedPorts] at hp
      exact (M.mem_newlyFixedPortsAt S (S.erase n) a p).mpr
        ⟨hp.2, hp.1.1.2.1, hp.1.1.2.2⟩
    have hone : r' ∈ (((M.newlyFixedPorts S (S.erase n)).filter
        (fun p => M.maximalOvSegmentEdges (M.portEdge p) =
          M.maximalOvSegmentEdges e)).filter (fun p => M.portAtom p = a)) := by
      rw [mem_newlyFixedPortsAt] at hr'mem
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨(M.mem_newlyFixedPorts S (S.erase n) r').mpr
          ⟨by rw [hr'atom]; exact Finset.mem_erase.mpr ⟨hane, hS hamem⟩,
            hr'mem.2.1, hr'mem.2.2⟩, ?_⟩, hr'atom⟩
      refine (M.maximalOvSegmentEdges_eq_iff _ _).mpr ?_
      exact M.sameMaximalOvSegment_symm (hrsame.trans hr'same)
    have hle := le_trans (Finset.card_le_card hsub)
      (M.card_newlyFixedPortsAt_erase_le_one hpath hacyclic h104 hane)
    have hpos := Finset.card_pos.mpr ⟨r', hone⟩
    omega
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, mul_one]

/-! ## A single cut destroys as many bonds as it creates fixed ends -/

/-- **The key count of identity (12.1).**  Because a maximal ov-segment carries
one bond fewer than it carries atoms, and the cut atom lies on every destroyed
segment, the bonds a single cut destroys are exactly as many as the fixed ends
it creates. -/
theorem card_destroyedBonds_eq_newlyFixedCount (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hreg : M.IsRegular) (h104 : M.NoTwoOvSegments) {S : Finset M.Atom}
    {n : M.Atom} :
    (M.destroyedBonds S (S.erase n)).card =
      M.newlyFixedCount S (S.erase n) := by
  classical
  rw [← M.card_newlyFixedPorts]
  have hbondMaps : ∀ e ∈ M.destroyedBonds S (S.erase n),
      M.maximalOvSegmentEdges e ∈ M.affectedClasses S n := by
    intro e he
    obtain ⟨_, hS, hbroken⟩ := (M.mem_destroyedBonds S (S.erase n) e).mp he
    exact M.mem_affectedClasses_of hS
      ((M.not_segmentIntact_erase_iff hS).mp hbroken)
  rw [Finset.card_eq_sum_card_fiberwise hbondMaps,
    Finset.card_eq_sum_card_fiberwise
      (f := fun p => M.maximalOvSegmentEdges (M.portEdge p))
      (t := M.affectedClasses S n)
      (fun p hp => M.maximalOvSegmentEdges_mem_affectedClasses hp)]
  refine Finset.sum_congr rfl ?_
  intro C hC
  obtain ⟨e, he, hCe⟩ := Finset.mem_image.mp hC
  simp only [Finset.mem_filter, edgeFinset, Finset.mem_univ, true_and] at he
  obtain ⟨hS, hn⟩ := he
  subst hCe
  rw [M.filter_destroyedBonds_class hS hn,
    M.card_filter_newlyFixedPorts_class hpath hacyclic hreg h104 hS hn]
  have hpathId := M.card_bondsInSegment_add_one hpath hacyclic ⟨n, hn⟩
  have herase := Finset.card_erase_add_one hn
  omega

/-! ## The increment of the counting functional -/

/-- **Proposition 12.2(3), the increment of `σ`.**  Cutting one atom of degree
`d` as free changes `σ` by `3 − d`: it is `+1` for a `{2}` molecule, `0` for a
`{3}` molecule and `−1` for a `{4}` molecule, exactly as the paper states. -/
theorem sigmaCount_erase (M : RawIncidence) (hpath : M.LinePathWellFormed)
    (hacyclic : M.ParentAcyclic) (hreg : M.IsRegular)
    (h104 : M.NoTwoOvSegments) {S : Finset M.Atom} {n : M.Atom} (hn : n ∈ S) :
    M.sigmaCount (S.erase n) =
      M.sigmaCount S + 3 - (M.degreeIn S n : ℤ) := by
  classical
  have hdeg := M.degreeSum_erase hpath hreg hn
  have hbond := M.bondCount_eq (S := S) (T := S.erase n)
    (Finset.erase_subset n S)
  have hcount := M.card_destroyedBonds_eq_newlyFixedCount hpath hacyclic hreg
    h104 (S := S) (n := n)
  have hcard := Finset.card_erase_add_one hn
  unfold sigmaCount boFrCount
  have hdeg' : (M.degreeSum (S.erase n) : ℤ) +
      (M.newlyFixedCount S (S.erase n) : ℤ) + (M.degreeIn S n : ℤ) =
        (M.degreeSum S : ℤ) := by exact_mod_cast congrArg (Nat.cast : ℕ → ℤ) hdeg
  have hbond' : (M.stateBondCount S : ℤ) = (M.stateBondCount (S.erase n) : ℤ) +
      ((M.destroyedBonds S (S.erase n)).card : ℤ) := by
    exact_mod_cast congrArg (Nat.cast : ℕ → ℤ) hbond
  have hcount' : ((M.destroyedBonds S (S.erase n)).card : ℤ) =
      (M.newlyFixedCount S (S.erase n) : ℤ) := by
    exact_mod_cast congrArg (Nat.cast : ℕ → ℤ) hcount
  have hcard' : ((S.erase n).card : ℤ) + 1 = (S.card : ℤ) := by
    exact_mod_cast congrArg (Nat.cast : ℕ → ℤ) hcard
  omega


/-! ## The two ends of the count -/

/-- The empty molecule has `σ = 0`, the final value in the proof of
Proposition 12.2(3). -/
theorem sigmaCount_empty (M : RawIncidence) (hpath : M.LinePathWellFormed) :
    M.sigmaCount (∅ : Finset M.Atom) = 0 := by
  classical
  have hbond : M.stateBondCount (∅ : Finset M.Atom) = 0 := by
    unfold stateBondCount
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro e _
    rintro ⟨hbond, hintact⟩
    have hport := M.bondPortOnSide_spec hpath hbond .bottom
    have hmem : M.portAtom (M.bondPortOnSide hpath hbond .bottom) ∈
        M.segmentAtoms e := by
      have hbase := M.portAtom_mem_segmentAtoms
        (M.bondPortOnSide hpath hbond .bottom)
      rw [hport.1] at hbase
      exact hbase
    exact Finset.notMem_empty _ (hintact hmem)
  have hdeg : M.degreeSum (∅ : Finset M.Atom) = 0 := by
    unfold degreeSum
    simp
  unfold sigmaCount boFrCount
  rw [hbond, hdeg]
  simp

/-- **Proposition 12.2(3), the increment for a `{33}` molecule.**  Cutting a
degree-3 atom and then its degree-3 ov-neighbour, which has degree 2 after the
first cut, raises `σ` by one. -/
theorem sigmaCount_erase_erase (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hreg : M.IsRegular) (h104 : M.NoTwoOvSegments) {S : Finset M.Atom}
    {m k : M.Atom} (hm : m ∈ S) (hk : k ∈ S.erase m)
    (hdegm : M.degreeIn S m = 3)
    (hdegk : M.degreeIn (S.erase m) k = 2) :
    M.sigmaCount ((S.erase m).erase k) = M.sigmaCount S + 1 := by
  have h₁ := M.sigmaCount_erase hpath hacyclic hreg h104 hm
  have h₂ := M.sigmaCount_erase hpath hacyclic hreg h104 hk
  rw [h₂, h₁, hdegm, hdegk]
  omega


end RawIncidence

end Boltzmann.Molecule
