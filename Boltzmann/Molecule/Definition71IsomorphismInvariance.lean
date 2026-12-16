module

public import Boltzmann.HardSphere.Proposition72NaturalCapCountingScope
public import Boltzmann.Molecule.InitialLinkEndpointIsomorphism

/-!
# Track B, gate B2.4c: isomorphism invariance of the Definition 7.1 quantities

Locked source: Definition 3.3 (printed page 26) makes `[M]` an equivalence
class of labeled molecules under complete structure isomorphism together with
equal root labels; Proposition 7.2 (page 63) fixes `|M|` and the Definition
7.1 value `rho` while summing over classes, so both must be invariants of the
class, not artefacts of a chosen representative.

This module proves that invariance on the corrected carrier.  Definition
3.13's `rho(A)` is `#bond(A) - |A| + #comp(A)`; each of the three terms is
transported literally, with bond identities (hence loops and parallel bonds)
preserved: the endpoint atoms of a bond are forced by the orientation
certificate, so an incidence renaming carries the selected bonds of an atom
set onto the selected bonds of its image, and induced bond connectivity is
preserved in both directions, giving equal component counts.  Crossing-line
counts use the committed equation-(3.6) transport, and the initial-link
particle set `H_0` uses the committed link-endpoint transport.

Consequently the fixed-size, fixed-`rho` sub-fibers of gate B2.4b are a
genuine partition of the fixed-root fiber, and `|M|` and `rho` are functions
on classes.  No counting bound is proved here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open scoped BigOperators

noncomputable section

/-! ## Transport of Definition 3.13 along a raw incidence renaming -/

namespace RawIncidenceIso

variable {source target : RawIncidence}

/-- Bond identities are carried to bond identities. -/
def bondEdgeEquiv (iso : RawIncidenceIso source target) :
    source.BondEdge ≃ target.BondEdge where
  toFun bond := ⟨iso.edgeEquiv bond.1, (iso.edgeForm_map bond.1).trans bond.2⟩
  invFun bond := ⟨iso.edgeEquiv.symm bond.1, by
    have hform := iso.symm.edgeForm_map bond.1
    exact hform.trans bond.2⟩
  left_inv bond := Subtype.ext (iso.edgeEquiv.symm_apply_apply bond.1)
  right_inv bond := Subtype.ext (iso.edgeEquiv.apply_symm_apply bond.1)

@[simp] theorem bondEdgeEquiv_val (iso : RawIncidenceIso source target)
    (bond : source.BondEdge) :
    (iso.bondEdgeEquiv bond).1 = iso.edgeEquiv bond.1 := rfl

/-- The selected parent endpoint of a bond is transported. -/
theorem parentAtom_map (iso : RawIncidenceIso source target)
    (h : source.BondOrientationWellFormed) (bond : source.BondEdge) :
    (iso.bondOrientationWellFormed h).parentAtom (iso.bondEdgeEquiv bond) =
      iso.atomEquiv (h.parentAtom bond) := by
  have hvia : target.ParentVia (iso.edgeEquiv bond.1)
      (iso.atomEquiv (h.parentAtom bond)) (iso.atomEquiv (h.childAtom bond)) :=
    iso.parentVia (h.parentVia_endpoints bond)
  exact ((iso.bondOrientationWellFormed h).eq_parentAtom_of_parentVia hvia).symm

/-- The selected child endpoint of a bond is transported. -/
theorem childAtom_map (iso : RawIncidenceIso source target)
    (h : source.BondOrientationWellFormed) (bond : source.BondEdge) :
    (iso.bondOrientationWellFormed h).childAtom (iso.bondEdgeEquiv bond) =
      iso.atomEquiv (h.childAtom bond) := by
  have hvia : target.ParentVia (iso.edgeEquiv bond.1)
      (iso.atomEquiv (h.parentAtom bond)) (iso.atomEquiv (h.childAtom bond)) :=
    iso.parentVia (h.parentVia_endpoints bond)
  exact ((iso.bondOrientationWellFormed h).eq_childAtom_of_parentVia hvia).symm

/-- The image of a selected atom set. -/
def atomSetImage (iso : RawIncidenceIso source target)
    (A : Finset source.Atom) : Finset target.Atom := by
  classical
  exact A.image iso.atomEquiv

@[simp] theorem mem_atomSetImage (iso : RawIncidenceIso source target)
    (A : Finset source.Atom) (atom : source.Atom) :
    iso.atomEquiv atom ∈ iso.atomSetImage A ↔ atom ∈ A := by
  classical
  unfold atomSetImage
  rw [Finset.mem_image]
  exact ⟨fun ⟨other, hother, hEq⟩ => by
      rwa [iso.atomEquiv.injective hEq] at hother,
    fun hmem => ⟨atom, hmem, rfl⟩⟩

@[simp] theorem card_atomSetImage (iso : RawIncidenceIso source target)
    (A : Finset source.Atom) : (iso.atomSetImage A).card = A.card := by
  classical
  exact Finset.card_image_of_injective A iso.atomEquiv.injective

/-- Bonds selected by an atom set are carried onto the bonds selected by the
image, retaining every bond identity. -/
theorem bondsWithin_image (iso : RawIncidenceIso source target)
    (h : source.BondOrientationWellFormed) (A : Finset source.Atom) :
    target.bondsWithin (iso.bondOrientationWellFormed h) (iso.atomSetImage A) =
      (source.bondsWithin h A).image iso.bondEdgeEquiv := by
  classical
  ext bond
  rw [target.mem_bondsWithin, Finset.mem_image]
  constructor
  · intro hmem
    refine ⟨iso.bondEdgeEquiv.symm bond, ?_, iso.bondEdgeEquiv.apply_symm_apply bond⟩
    rw [source.mem_bondsWithin]
    have hback := iso.bondEdgeEquiv.apply_symm_apply bond
    constructor
    · rw [← iso.mem_atomSetImage A, ← iso.parentAtom_map h, hback]
      exact hmem.1
    · rw [← iso.mem_atomSetImage A, ← iso.childAtom_map h, hback]
      exact hmem.2
  · rintro ⟨sourceBond, hsource, rfl⟩
    rw [source.mem_bondsWithin] at hsource
    rw [iso.parentAtom_map h, iso.childAtom_map h]
    exact ⟨(iso.mem_atomSetImage A _).mpr hsource.1,
      (iso.mem_atomSetImage A _).mpr hsource.2⟩

/-- Definition 3.13's `#bond(A)` is invariant, with parallel bonds and loops
counted by identity on both sides. -/
theorem bondNumberWithin_map (iso : RawIncidenceIso source target)
    (h : source.BondOrientationWellFormed) (A : Finset source.Atom) :
    target.bondNumberWithin (iso.bondOrientationWellFormed h)
        (iso.atomSetImage A) = source.bondNumberWithin h A := by
  classical
  unfold RawIncidence.bondNumberWithin
  rw [iso.bondsWithin_image h A,
    Finset.card_image_of_injective _ iso.bondEdgeEquiv.injective]

/-- The atom carrier of a selected set is transported. -/
def atomInEquiv (iso : RawIncidenceIso source target) (A : Finset source.Atom) :
    source.AtomIn A ≃ target.AtomIn (iso.atomSetImage A) where
  toFun atom := ⟨iso.atomEquiv atom.1, (iso.mem_atomSetImage A atom.1).mpr atom.2⟩
  invFun atom := ⟨iso.atomEquiv.symm atom.1, by
    have hmem := atom.2
    rw [← iso.atomEquiv.apply_symm_apply atom.1, iso.mem_atomSetImage] at hmem
    exact hmem⟩
  left_inv atom := Subtype.ext (iso.atomEquiv.symm_apply_apply atom.1)
  right_inv atom := Subtype.ext (iso.atomEquiv.apply_symm_apply atom.1)

@[simp] theorem atomInEquiv_val (iso : RawIncidenceIso source target)
    (A : Finset source.Atom) (atom : source.AtomIn A) :
    (iso.atomInEquiv A atom).1 = iso.atomEquiv atom.1 := rfl

/-- Undirected bond adjacency is preserved and reflected. -/
theorem bondAdjacent_iff (iso : RawIncidenceIso source target)
    (first second : source.Atom) :
    target.BondAdjacent (iso.atomEquiv first) (iso.atomEquiv second) ↔
      source.BondAdjacent first second := by
  unfold RawIncidence.BondAdjacent
  rw [iso.parent_iff, iso.parent_iff]

/-- Induced bond connectivity inside a selected set is preserved and
reflected; every intermediate atom stays inside the set. -/
theorem sameBondComponentWithin_iff (iso : RawIncidenceIso source target)
    (A : Finset source.Atom) (first second : source.AtomIn A) :
    target.SameBondComponentWithin (iso.atomSetImage A)
        (iso.atomInEquiv A first) (iso.atomInEquiv A second) ↔
      source.SameBondComponentWithin A first second := by
  constructor
  · intro hsame
    have hmap : ∀ first second : target.AtomIn (iso.atomSetImage A),
        target.SameBondComponentWithin (iso.atomSetImage A) first second →
        source.SameBondComponentWithin A ((iso.atomInEquiv A).symm first)
          ((iso.atomInEquiv A).symm second) := by
      intro first second hrel
      induction hrel with
      | rel first second hadj =>
          apply Relation.EqvGen.rel
          have hfirst := (iso.atomInEquiv A).apply_symm_apply first
          have hsecond := (iso.atomInEquiv A).apply_symm_apply second
          rw [← iso.bondAdjacent_iff]
          change target.BondAdjacent (iso.atomInEquiv A ((iso.atomInEquiv A).symm first)).1
            (iso.atomInEquiv A ((iso.atomInEquiv A).symm second)).1
          rw [hfirst, hsecond]
          exact hadj
      | refl atom => exact Relation.EqvGen.refl _
      | symm first second _ ih => exact Relation.EqvGen.symm _ _ ih
      | trans first second third _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂
    have := hmap _ _ hsame
    rwa [(iso.atomInEquiv A).symm_apply_apply, (iso.atomInEquiv A).symm_apply_apply] at this
  · intro hsame
    induction hsame with
    | rel first second hadj =>
        exact Relation.EqvGen.rel _ _ ((iso.bondAdjacent_iff first.1 second.1).mpr hadj)
    | refl atom => exact Relation.EqvGen.refl _
    | symm first second _ ih => exact Relation.EqvGen.symm _ _ ih
    | trans first second third _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂

/-- The induced bond-component quotients are equivalent. -/
def bondComponentEquiv (iso : RawIncidenceIso source target)
    (A : Finset source.Atom) :
    source.BondComponent A ≃ target.BondComponent (iso.atomSetImage A) :=
  Quotient.congr (iso.atomInEquiv A) fun first second =>
    (iso.sameBondComponentWithin_iff A first second).symm

/-- Definition 3.13's `#comp(A)` is invariant. -/
theorem bondComponentNumber_map (iso : RawIncidenceIso source target)
    (A : Finset source.Atom) :
    target.bondComponentNumber (iso.atomSetImage A) =
      source.bondComponentNumber A := by
  classical
  unfold RawIncidence.bondComponentNumber
  exact (Fintype.card_congr (iso.bondComponentEquiv A)).symm

/-- **Definition 3.13 is an isomorphism invariant.**  All three terms of
`rho(A) = #bond(A) - |A| + #comp(A)` transport literally. -/
theorem recollisionNumber_map (iso : RawIncidenceIso source target)
    (h : source.BondOrientationWellFormed) (A : Finset source.Atom) :
    target.recollisionNumber (iso.bondOrientationWellFormed h)
        (iso.atomSetImage A) = source.recollisionNumber h A := by
  unfold RawIncidence.recollisionNumber
  rw [iso.bondNumberWithin_map h A, iso.card_atomSetImage A,
    iso.bondComponentNumber_map A]

/-- The complete atom carrier is transported, so `|M|` is invariant. -/
theorem atomCount_eq (iso : RawIncidenceIso source target) :
    target.atomCount = source.atomCount := by
  have hcard := Fintype.card_congr iso.atomEquiv
  rw [Identity.card, Identity.card] at hcard
  exact hcard.symm

/-- The complete particle-line carrier is transported, so `|M|_p` is
invariant. -/
theorem lineCount_eq (iso : RawIncidenceIso source target) :
    target.lineCount = source.lineCount := by
  have hcard := Fintype.card_congr iso.lineEquiv
  rw [Identity.card, Identity.card] at hcard
  exact hcard.symm

end RawIncidenceIso

/-! ## Transport of the Definition 7.1 quantities along a molecule renaming -/

namespace MoleculeDataIso

variable {source target : MoleculeData}

/-- Transport of a physical layer index is injective. -/
theorem _root_.Boltzmann.Molecule.AtomLayer.cast_injective
    {first second : LayerBounds} (h : first = second) :
    Function.Injective (AtomLayer.cast h) := by
  subst h
  intro a b hEq
  exact hEq

/-- The atoms of a physical layer are carried onto the atoms of the
transported layer. -/
theorem atomsAt_image (iso : MoleculeDataIso source target)
    (layer : AtomLayer source.layers.bounds) :
    target.layers.atomsAt (AtomLayer.cast iso.bounds_eq layer) =
      iso.incidenceIso.atomSetImage (source.layers.atomsAt layer) := by
  classical
  ext atom
  obtain ⟨sourceAtom, rfl⟩ := iso.incidenceIso.atomEquiv.surjective atom
  rw [LayerData.mem_atomsAt, iso.incidenceIso.mem_atomSetImage,
    LayerData.mem_atomsAt, iso.atomLayer_exact]
  exact ⟨fun hEq => AtomLayer.cast_injective iso.bounds_eq hEq,
    fun hEq => congrArg (AtomLayer.cast iso.bounds_eq) hEq⟩

/-- Definition 3.13 applied to a physical layer is an isomorphism
invariant. -/
theorem recollisionNumber_atomsAt_map (iso : MoleculeDataIso source target)
    (h : source.incidence.BondOrientationWellFormed)
    (layer : AtomLayer source.layers.bounds) :
    target.incidence.recollisionNumber
        (iso.incidenceIso.bondOrientationWellFormed h)
        (target.layers.atomsAt (AtomLayer.cast iso.bounds_eq layer)) =
      source.incidence.recollisionNumber h (source.layers.atomsAt layer) := by
  rw [iso.atomsAt_image layer, iso.incidenceIso.recollisionNumber_map h]

/-- The lines crossing into a physical layer are carried onto the lines
crossing into the transported layer. -/
theorem linesCrossingAt_image (iso : MoleculeDataIso source target)
    (layer : AtomLayer source.layers.bounds) :
    target.layers.linesCrossingAt (AtomLayer.cast iso.bounds_eq layer) =
      (source.layers.linesCrossingAt layer).image iso.incidenceIso.lineEquiv := by
  classical
  ext line
  obtain ⟨sourceLine, rfl⟩ := iso.incidenceIso.lineEquiv.surjective line
  rw [LayerData.mem_linesCrossingAt, Finset.mem_image, iso.lineCrossesAt_iff]
  exact ⟨fun hcross => ⟨sourceLine,
      (source.layers.mem_linesCrossingAt layer sourceLine).mpr hcross, rfl⟩,
    fun ⟨other, hother, hEq⟩ => by
      have : other = sourceLine := iso.incidenceIso.lineEquiv.injective hEq
      subst this
      exact (source.layers.mem_linesCrossingAt layer other).mp hother⟩

/-- Definition 7.1's `s_ell'` is an isomorphism invariant. -/
theorem card_linesCrossingAt_map (iso : MoleculeDataIso source target)
    (layer : AtomLayer source.layers.bounds) :
    (target.layers.linesCrossingAt (AtomLayer.cast iso.bounds_eq layer)).card =
      (source.layers.linesCrossingAt layer).card := by
  classical
  rw [iso.linesCrossingAt_image layer,
    Finset.card_image_of_injective _ iso.incidenceIso.lineEquiv.injective]

/-- Initial-link incidence of a particle line is preserved and reflected. -/
theorem lineIncident_iff (iso : MoleculeDataIso source target)
    (hends : source.incidence.LineEndWellFormed)
    (link : source.incidence.Link) (line : source.incidence.Line) :
    target.links.LineIncident (iso.incidenceIso.lineEndWellFormed hends)
        (iso.incidenceIso.linkEquiv link) (iso.incidenceIso.lineEquiv line) ↔
      source.links.LineIncident hends link line := by
  have hlines :=
    (iso.incidenceIso.linkEnds_map_iff_linkLines_map source.links target.links hends
      (iso.incidenceIso.lineEndWellFormed hends) link).mp (iso.linkEnds_map link)
  unfold InitialLinkData.LineIncident
  rw [hlines, Sym2.mem_map]
  exact ⟨fun ⟨other, hmem, hEq⟩ => by
      rwa [iso.incidenceIso.lineEquiv.injective hEq] at hmem,
    fun hmem => ⟨line, hmem, rfl⟩⟩

/-- Definition 7.1's initial-link particle set `H_0` is transported: a line
has an initial link exactly when its image does.  The two line-end
certificates are propositions, so no compatibility premise is needed. -/
theorem lineHasInitialLink_iff (iso : MoleculeDataIso source target)
    (h : source.WellFormed) (htarget : target.WellFormed)
    (line : source.incidence.Line) :
    target.LineHasInitialLink htarget (iso.incidenceIso.lineEquiv line) ↔
      source.LineHasInitialLink h line := by
  unfold MoleculeData.LineHasInitialLink
  constructor
  · rintro ⟨link, hincident⟩
    refine ⟨iso.incidenceIso.linkEquiv.symm link, ?_⟩
    rw [← iso.lineIncident_iff h.lineEndWellFormed
      (iso.incidenceIso.linkEquiv.symm link) line,
      iso.incidenceIso.linkEquiv.apply_symm_apply link]
    exact hincident
  · rintro ⟨link, hincident⟩
    exact ⟨iso.incidenceIso.linkEquiv link,
      (iso.lineIncident_iff h.lineEndWellFormed link line).mpr hincident⟩

/-- Transport of the physical layer carrier as an equivalence. -/
def _root_.Boltzmann.Molecule.AtomLayer.castEquiv
    {first second : LayerBounds} (h : first = second) :
    AtomLayer first ≃ AtomLayer second where
  toFun := AtomLayer.cast h
  invFun := AtomLayer.cast h.symm
  left_inv := by subst h; intro _; rfl
  right_inv := by subst h; intro _; rfl

@[simp] theorem _root_.Boltzmann.Molecule.AtomLayer.castEquiv_apply
    {first second : LayerBounds} (h : first = second) (layer : AtomLayer first) :
    AtomLayer.castEquiv h layer = AtomLayer.cast h layer := rfl

/-- Definition 7.1's layer sum of `s_ell'` is an isomorphism invariant. -/
theorem sum_card_linesCrossingAt_map (iso : MoleculeDataIso source target) :
    ∑ layer : AtomLayer target.layers.bounds,
        (target.layers.linesCrossingAt layer).card =
      ∑ layer : AtomLayer source.layers.bounds,
        (source.layers.linesCrossingAt layer).card := by
  refine (Fintype.sum_equiv (AtomLayer.castEquiv iso.bounds_eq) _ _ ?_).symm
  intro layer
  exact (iso.card_linesCrossingAt_map layer).symm

/-- Definition 7.1's layer sum of `R_ell'` is an isomorphism invariant. -/
theorem sum_recollisionNumber_atomsAt_map (iso : MoleculeDataIso source target)
    (h : source.incidence.BondOrientationWellFormed)
    (htarget : target.incidence.BondOrientationWellFormed) :
    ∑ layer : AtomLayer target.layers.bounds,
        (target.incidence.recollisionNumber htarget
          (target.layers.atomsAt layer)).toNat =
      ∑ layer : AtomLayer source.layers.bounds,
        (source.incidence.recollisionNumber h
          (source.layers.atomsAt layer)).toNat := by
  refine (Fintype.sum_equiv (AtomLayer.castEquiv iso.bounds_eq) _ _ ?_).symm
  intro layer
  exact congrArg Int.toNat (iso.recollisionNumber_atomsAt_map h layer).symm

end MoleculeDataIso

/-! ## Definition 7.1 is a class invariant -/

namespace LabeledMoleculeIso

variable {source target : LabeledMolecule}

/-- `|M|` is an isomorphism invariant. -/
theorem atomCount_eq (iso : LabeledMoleculeIso source target) :
    target.data.incidence.atomCount = source.data.incidence.atomCount :=
  iso.dataIso.incidenceIso.atomCount_eq

/-- `|M|_p` is an isomorphism invariant. -/
theorem lineCount_eq (iso : LabeledMoleculeIso source target) :
    target.data.incidence.lineCount = source.data.incidence.lineCount :=
  iso.dataIso.incidenceIso.lineCount_eq

/-- Definition 7.1's `s_0 = |H_0|` is an isomorphism invariant. -/
theorem initialLinkParticleNumber_eq (iso : LabeledMoleculeIso source target) :
    target.initialLinkParticleNumber = source.initialLinkParticleNumber := by
  classical
  unfold LabeledMolecule.initialLinkParticleNumber
  have himage : target.data.incidence.lineFinset.filter
      (fun line => target.data.LineHasInitialLink target.wellFormed line) =
      (source.data.incidence.lineFinset.filter
        (fun line => source.data.LineHasInitialLink source.wellFormed line)).image
          iso.dataIso.incidenceIso.lineEquiv := by
    ext line
    obtain ⟨sourceLine, rfl⟩ := iso.dataIso.incidenceIso.lineEquiv.surjective line
    rw [Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨_, hlink⟩
      exact ⟨sourceLine, Finset.mem_filter.mpr ⟨source.data.incidence.mem_lineFinset _,
        (iso.dataIso.lineHasInitialLink_iff source.wellFormed target.wellFormed
          sourceLine).mp hlink⟩, rfl⟩
    · rintro ⟨other, hother, hEq⟩
      have hsame : other = sourceLine := iso.dataIso.incidenceIso.lineEquiv.injective hEq
      subst hsame
      exact ⟨target.data.incidence.mem_lineFinset _,
        (iso.dataIso.lineHasInitialLink_iff source.wellFormed target.wellFormed
          other).mpr (Finset.mem_filter.mp hother).2⟩
  rw [himage, Finset.card_image_of_injective _ iso.dataIso.incidenceIso.lineEquiv.injective]

/-- **Definition 7.1's `rho` is an isomorphism invariant**, so it is a
function on Definition-3.3 equivalence classes. -/
theorem definition71Rho_eq (iso : LabeledMoleculeIso source target) :
    target.definition71Rho = source.definition71Rho := by
  unfold LabeledMolecule.definition71Rho LabeledMolecule.layerCrossingNumber
    LabeledMolecule.layerRecollisionNumber
  rw [iso.initialLinkParticleNumber_eq, iso.dataIso.sum_card_linesCrossingAt_map,
    iso.dataIso.sum_recollisionNumber_atomsAt_map source.wellFormed.bondOrientation
      target.wellFormed.bondOrientation]

end LabeledMoleculeIso

/-! ## The fixed-size, fixed-`rho` sub-fibers partition the fixed-root fiber -/

/-- With invariance, membership in a sub-fiber is a property of the class:
EVERY representative has the displayed size and `rho`. -/
theorem forall_representative_of_mem_proposition72FixedSizeRhoFiber
    {predicate : LabeledMolecule → Prop} {H : Finset ℕ} {m r : ℕ}
    (fiber : Proposition72FixedSizeRhoFiber predicate H m r)
    (N : {M : LabeledMolecule // predicate M})
    (hclass : Quotient.mk (representativeSetoid predicate) N = fiber.1.1) :
    N.1.data.incidence.atomCount = m ∧ N.1.definition71Rho = r := by
  obtain ⟨M, hM, hatom, hrho⟩ := fiber.2
  have hequiv : LabeledMoleculeEquivalent M.1 N.1 :=
    Quotient.exact (hM.trans hclass.symm)
  obtain ⟨iso⟩ := hequiv
  exact ⟨(iso.atomCount_eq).trans hatom, (iso.definition71Rho_eq).trans hrho⟩

/-- Distinct sizes or distinct `rho` values give disjoint sub-fibers, so the
cover of gate B2.4b is a partition. -/
theorem proposition72FixedSizeRhoFiber_disjoint
    {predicate : LabeledMolecule → Prop} {H : Finset ℕ} {m r m' r' : ℕ}
    (fiber : Proposition72FixedSizeRhoFiber predicate H m r)
    (fiber' : Proposition72FixedSizeRhoFiber predicate H m' r')
    (hclass : fiber.1 = fiber'.1) : m = m' ∧ r = r' := by
  obtain ⟨M, hM, hatom, hrho⟩ := fiber.2
  have hclass' : Quotient.mk (representativeSetoid predicate) M = fiber'.1.1 := by
    rw [hM, hclass]
  obtain ⟨hatom', hrho'⟩ :=
    forall_representative_of_mem_proposition72FixedSizeRhoFiber fiber' M hclass'
  exact ⟨hatom.symm.trans hatom', hrho.symm.trans hrho'⟩

end

end Boltzmann.Molecule
