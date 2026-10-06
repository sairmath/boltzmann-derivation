module

public import Boltzmann.Molecule.Cutting.ToyLayerComponentDegrees

/-!
# Exact small-shape transport for a native layer component

The existing atom equivalence transports the actual singleton and pair
witnesses. Current-state degree and fixed-side identities then preserve
the original elementary predicates, with the same removed and cut sets.
No cardinality equality constructs an atom map.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MoleculeData

attribute [local instance] Classical.propDecidable

/-- The pullback equals an actual atom set exactly when the original set
is its image through the original atom equivalence. This also identifies
literal singleton and pair sets without passing through their cardinality. -/
theorem toy_layerComponent_pull_eq_iff (data : MoleculeData)
    (hdata : data.WellFormed) (layer : AtomLayer data.layers.bounds)
    (component : data.LayerComponent layer) :
    let M := data.incidence
    let C := M.toyBondComponentAtoms (data.layers.atomsAt layer) component
    let F := (data.layerCutMoleculeData hdata layer).incidence
    let A := Finset.univ.filter fun atom : F.Atom =>
      ((data.layerCutAtomEquivIdentity layer).symm atom).1 ∈ C
    let G := F.toyFreePiece A
    let Eatom := data.toy_layerComponent_freeAtomEquiv hdata layer component
    let pull := fun R : Finset M.Atom =>
      Finset.univ.filter fun atom : G.Atom => (Eatom atom).1 ∈ R
    ∀ (T : Finset M.Atom), T ⊆ C → ∀ U : Finset G.Atom,
      pull T = U ↔ T = U.image (fun atom => (Eatom atom).1) := by
  classical
  intro M C F A G Eatom pull T hTC U
  have hf : Function.Injective (fun atom : G.Atom => (Eatom atom).1) :=
    fun _ _ h => Eatom.injective (Subtype.ext h)
  have himage : (pull T).image (fun atom => (Eatom atom).1) = T := by
    ext atom
    constructor
    · intro ha
      obtain ⟨a, haPull, rfl⟩ := Finset.mem_image.mp ha
      exact (Finset.mem_filter.mp haPull).2
    · intro ha
      let a := Eatom.symm ⟨atom, hTC ha⟩
      have heq : (Eatom a).1 = atom :=
        congrArg Subtype.val (Eatom.apply_symm_apply _)
      exact Finset.mem_image.mpr ⟨a,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq.symm ▸ ha⟩, heq⟩
  constructor
  · intro h
    rw [← himage, h]
  · intro h
    apply Finset.image_injective hf
    rw [himage, h]

private theorem singleton_property (data : MoleculeData)
    (hdata : data.WellFormed) (layer : AtomLayer data.layers.bounds)
    (component : data.LayerComponent layer) :
    let M := data.incidence
    let C := M.toyBondComponentAtoms (data.layers.atomsAt layer) component
    let F := (data.layerCutMoleculeData hdata layer).incidence
    let A := Finset.univ.filter fun atom : F.Atom =>
      ((data.layerCutAtomEquivIdentity layer).symm atom).1 ∈ C
    let G := F.toyFreePiece A
    let Eatom := data.toy_layerComponent_freeAtomEquiv hdata layer component
    let pull := fun R : Finset M.Atom =>
      Finset.univ.filter fun atom : G.Atom => (Eatom atom).1 ∈ R
    ∀ (T : Finset M.Atom), T ⊆ C →
      ∀ (P : G.Atom → Prop) (Q : M.Atom → Prop),
        (∀ n, (Eatom n).1 ∈ T → (P n ↔ Q (Eatom n).1)) →
        ((∃ n, pull T = {n} ∧ P n) ↔ ∃ n, T = {n} ∧ Q n) := by
  classical
  intro M C F A G Eatom pull T hTC P Q hP
  constructor
  · rintro ⟨n, hn, hp⟩
    have ht : T = {(Eatom n).1} := by
      simpa only [Finset.image_singleton] using
        (data.toy_layerComponent_pull_eq_iff hdata layer component T hTC {n}).mp hn
    exact ⟨_, ht, (hP n (ht ▸ Finset.mem_singleton_self _)).mp hp⟩
  · rintro ⟨n, ht, hp⟩
    have hnT : n ∈ T := ht ▸ Finset.mem_singleton_self _
    let a := Eatom.symm ⟨n, hTC hnT⟩
    have ha : (Eatom a).1 = n := congrArg Subtype.val (Eatom.apply_symm_apply _)
    refine ⟨a, (data.toy_layerComponent_pull_eq_iff hdata layer component T hTC {a}).mpr ?_,
      (hP a (ha.symm ▸ hnT)).mpr (ha.symm ▸ hp)⟩
    change T = ({a} : Finset G.Atom).image (fun x => (Eatom x).1)
    simpa only [Finset.image_singleton, ha] using ht

/-- Distinct pair witnesses are transported by the original atom equivalence,
including their exact two-atom set equality and the stated pointwise property.
Only values on the actual selected distinct pair need to be compared. -/
theorem toy_layerComponent_pair_witness_iff (data : MoleculeData)
    (hdata : data.WellFormed) (layer : AtomLayer data.layers.bounds)
    (component : data.LayerComponent layer) :
    let M := data.incidence
    let C := M.toyBondComponentAtoms (data.layers.atomsAt layer) component
    let F := (data.layerCutMoleculeData hdata layer).incidence
    let A := Finset.univ.filter fun atom : F.Atom =>
      ((data.layerCutAtomEquivIdentity layer).symm atom).1 ∈ C
    let G := F.toyFreePiece A
    let Eatom := data.toy_layerComponent_freeAtomEquiv hdata layer component
    let pull := fun R : Finset M.Atom =>
      Finset.univ.filter fun atom : G.Atom => (Eatom atom).1 ∈ R
    ∀ (T : Finset M.Atom), T ⊆ C →
      ∀ (P : G.Atom → G.Atom → Prop) (Q : M.Atom → M.Atom → Prop),
        (∀ m n, m ≠ n → (Eatom m).1 ∈ T → (Eatom n).1 ∈ T →
          (P m n ↔ Q (Eatom m).1 (Eatom n).1)) →
        ((∃ m n, m ≠ n ∧ pull T = {m, n} ∧ P m n) ↔
          ∃ m n, m ≠ n ∧ T = {m, n} ∧ Q m n) := by
  classical
  intro M C F A G Eatom pull T hTC P Q hP
  have hf : Function.Injective (fun atom : G.Atom => (Eatom atom).1) :=
    fun _ _ h => Eatom.injective (Subtype.ext h)
  constructor
  · rintro ⟨m, n, hmn, ht, hp⟩
    have ht' : T = {(Eatom m).1, (Eatom n).1} := by
      simpa only [Finset.image_insert, Finset.image_singleton] using
        (data.toy_layerComponent_pull_eq_iff hdata layer component T hTC {m, n}).mp ht
    refine ⟨_, _, fun h => hmn (hf h), ht', (hP m n hmn ?_ ?_).mp hp⟩ <;> simp [ht']
  · rintro ⟨m, n, hmn, ht, hp⟩
    have hmT : m ∈ T := by simp [ht]
    have hnT : n ∈ T := by simp [ht]
    let a := Eatom.symm ⟨m, hTC hmT⟩
    let b := Eatom.symm ⟨n, hTC hnT⟩
    have ha : (Eatom a).1 = m := congrArg Subtype.val (Eatom.apply_symm_apply _)
    have hb : (Eatom b).1 = n := congrArg Subtype.val (Eatom.apply_symm_apply _)
    have hab : a ≠ b := by
      intro h
      exact hmn (ha.symm.trans ((congrArg (fun x => (Eatom x).1) h).trans hb))
    refine ⟨a, b, hab,
      (data.toy_layerComponent_pull_eq_iff hdata layer component T hTC {a, b}).mpr ?_,
      (hP a b hab (ha.symm ▸ hmT) (hb.symm ▸ hnT)).mpr ?_⟩
    · change T = ({a, b} : Finset G.Atom).image (fun x => (Eatom x).1)
      simpa only [Finset.image_insert, Finset.image_singleton, ha, hb] using ht
    · simpa only [ha, hb] using hp

/-- The two-degree test preserves the degree and the actual common side
of its fixed ports at the same original C atom. -/
theorem toy_layerComponent_current_twoAt (data : MoleculeData)
    (hdata : data.WellFormed) (hC : data.incidence.IsCMolecule)
    (layer : AtomLayer data.layers.bounds) (component : data.LayerComponent layer) :
    let M := data.incidence
    let C := M.toyBondComponentAtoms (data.layers.atomsAt layer) component
    let F := (data.layerCutMoleculeData hdata layer).incidence
    let A := Finset.univ.filter fun atom : F.Atom =>
      ((data.layerCutAtomEquivIdentity layer).symm atom).1 ∈ C
    let G := F.toyFreePiece A
    let Eatom := data.toy_layerComponent_freeAtomEquiv hdata layer component
    let pull := fun R : Finset M.Atom =>
      Finset.univ.filter fun atom : G.Atom => (Eatom atom).1 ∈ R
    ∀ (B T : Finset M.Atom) (_ : B ⊆ C) (_ : T ⊆ C \ B)
      (n : G.Atom) (_ : (Eatom n).1 ∈ T),
        G.PieceIsTwoAt (pull (C \ B)) (pull T) n ↔
          M.PieceIsTwoAt (Finset.univ \ B) T (Eatom n).1 := by
  classical
  intro M C F A G Eatom pull B T hBC hTC n hn
  have hFC : F.IsCMolecule := data.toy_layerCut_isCMolecule hdata hC layer
  have hGC : G.IsCMolecule := F.toyFreePiece_isCMolecule hFC A
  have hk : M.atomKind (Eatom n).1 = .C := hC _
  have hd : G.pieceDegree (pull (C \ B)) (pull T) n =
      M.pieceDegree (Finset.univ \ B) T (Eatom n).1 :=
    data.toy_layerComponent_current_pieceDegree hdata hC layer component B T hBC hTC n hn
  have hs (side : Side) :
      (∀ p ∈ G.fixedPiecePortsAt (pull (C \ B)) (pull T) n, G.portSide p = side) ↔
      ∀ p ∈ M.fixedPiecePortsAt (Finset.univ \ B) T (Eatom n).1,
        M.portSide p = side :=
    data.toy_layerComponent_current_fixedSide hdata hC layer component B T hBC hTC n hn side
  simp only [RawIncidence.PieceIsTwoAt, hd, hGC n, hk, true_implies,
    reduceCtorEq, false_implies, and_true, hs]

/-- The literal `{3}` predicate is invariant under the same current-state
component restriction and the original singleton atom naming. -/
theorem toy_layerComponent_current_three (data : MoleculeData)
    (hdata : data.WellFormed) (hC : data.incidence.IsCMolecule)
    (layer : AtomLayer data.layers.bounds) (component : data.LayerComponent layer) :
    let M := data.incidence
    let C := M.toyBondComponentAtoms (data.layers.atomsAt layer) component
    let F := (data.layerCutMoleculeData hdata layer).incidence
    let A := Finset.univ.filter fun atom : F.Atom =>
      ((data.layerCutAtomEquivIdentity layer).symm atom).1 ∈ C
    let G := F.toyFreePiece A
    let Eatom := data.toy_layerComponent_freeAtomEquiv hdata layer component
    let pull := fun R : Finset M.Atom =>
      Finset.univ.filter fun atom : G.Atom => (Eatom atom).1 ∈ R
    ∀ (B T : Finset M.Atom) (_ : B ⊆ C) (_ : T ⊆ C \ B),
      G.PieceIsThree (pull (C \ B)) (pull T) ↔
        M.PieceIsThree (Finset.univ \ B) T := by
  classical
  intro M C F A G Eatom pull B T hBC hTC
  apply singleton_property data hdata layer component T (hTC.trans Finset.sdiff_subset)
  intro n hn
  change (G.pieceDegree (pull (C \ B)) (pull T) n = 3) ↔
    M.pieceDegree (Finset.univ \ B) T (Eatom n).1 = 3
  rw [data.toy_layerComponent_current_pieceDegree hdata hC layer component B T hBC hTC n hn]

/-- The literal `{4}` predicate is invariant under the same current-state
component restriction and the original singleton atom naming. -/
theorem toy_layerComponent_current_four (data : MoleculeData)
    (hdata : data.WellFormed) (hC : data.incidence.IsCMolecule)
    (layer : AtomLayer data.layers.bounds) (component : data.LayerComponent layer) :
    let M := data.incidence
    let C := M.toyBondComponentAtoms (data.layers.atomsAt layer) component
    let F := (data.layerCutMoleculeData hdata layer).incidence
    let A := Finset.univ.filter fun atom : F.Atom =>
      ((data.layerCutAtomEquivIdentity layer).symm atom).1 ∈ C
    let G := F.toyFreePiece A
    let Eatom := data.toy_layerComponent_freeAtomEquiv hdata layer component
    let pull := fun R : Finset M.Atom =>
      Finset.univ.filter fun atom : G.Atom => (Eatom atom).1 ∈ R
    ∀ (B T : Finset M.Atom) (_ : B ⊆ C) (_ : T ⊆ C \ B),
      G.PieceIsFour (pull (C \ B)) (pull T) ↔
        M.PieceIsFour (Finset.univ \ B) T := by
  classical
  intro M C F A G Eatom pull B T hBC hTC
  apply singleton_property data hdata layer component T (hTC.trans Finset.sdiff_subset)
  intro n hn
  change (G.pieceDegree (pull (C \ B)) (pull T) n = 4) ↔
    M.pieceDegree (Finset.univ \ B) T (Eatom n).1 = 4
  rw [data.toy_layerComponent_current_pieceDegree hdata hC layer component B T hBC hTC n hn]

/-- The literal `{2}` predicate is invariant under the same current-state
component restriction and the original singleton atom naming. -/
theorem toy_layerComponent_current_two (data : MoleculeData)
    (hdata : data.WellFormed) (hC : data.incidence.IsCMolecule)
    (layer : AtomLayer data.layers.bounds) (component : data.LayerComponent layer) :
    let M := data.incidence
    let C := M.toyBondComponentAtoms (data.layers.atomsAt layer) component
    let F := (data.layerCutMoleculeData hdata layer).incidence
    let A := Finset.univ.filter fun atom : F.Atom =>
      ((data.layerCutAtomEquivIdentity layer).symm atom).1 ∈ C
    let G := F.toyFreePiece A
    let Eatom := data.toy_layerComponent_freeAtomEquiv hdata layer component
    let pull := fun R : Finset M.Atom =>
      Finset.univ.filter fun atom : G.Atom => (Eatom atom).1 ∈ R
    ∀ (B T : Finset M.Atom) (_ : B ⊆ C) (_ : T ⊆ C \ B),
      G.PieceIsTwo (pull (C \ B)) (pull T) ↔
        M.PieceIsTwo (Finset.univ \ B) T := by
  classical
  intro M C F A G Eatom pull B T hBC hTC
  apply singleton_property data hdata layer component T (hTC.trans Finset.sdiff_subset)
  intro n hn
  exact data.toy_layerComponent_current_twoAt hdata hC layer component B T hBC hTC n hn

end Boltzmann.Molecule.MoleculeData
