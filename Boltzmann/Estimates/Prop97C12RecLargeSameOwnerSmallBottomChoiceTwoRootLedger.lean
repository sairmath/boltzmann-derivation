module

public import Boltzmann.Estimates.Prop97C12RecLargeChoiceTwoRegion
public import Boltzmann.Estimates.Prop97ActualRecLargeThinMarkedSource
public import Boltzmann.Estimates.Prop97ClassSizeBoundsSourceClauses
public import Boltzmann.Estimates.Prop1213ActualPrefixRank
public import Boltzmann.Molecule.LayerCutAtomComponents
public import Boltzmann.Molecule.ActualThinComponentOwner

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Proposition97Qualified
open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open scoped BigOperators
noncomputable section
open C12ChoiceTwo

private theorem atom_owner_on_line (N : LabeledMolecule)
    (layer : AtomLayer N.data.layers.bounds) (a : N.data.incidence.Atom)
    (atLayer : N.data.layers.atomLayer a = layer) (line : N.data.ExactLayerLine layer)
    (on : N.data.incidence.AtomOnLine a line.1) :
    atomComponent N.data N.wellFormed layer a atLayer =
      N.data.exactLayerComponentOfLine layer line := by
  by_cases kind : N.data.incidence.atomKind a = .C
  · have read := N.data.exactLayerClusterOfLine_eq_clusterOfCAtom
      N.wellFormed layer ⟨⟨a, kind⟩, atLayer⟩ line.1 on
    have same : N.data.exactLayerLineOfAtomOnLine N.wellFormed layer a atLayer line.1 on =
        line := Subtype.ext rfl
    rw [same] at read
    simp only [atomComponent, dite_eq_left kind]
    rw [← read, N.data.exactLayerClusterToComponent_clusterOfLine]
  · have isO := Setup.kind_O_of_not_C kind
    let o : N.data.LayerOAtom layer := ⟨⟨a, isO⟩, atLayer⟩
    simp only [atomComponent, dite_eq_right kind]
    rw [← N.data.exactLayerClusterToComponent_clusterOfLine]
    rcases cluster_of_line_at_O N.data N.wellFormed layer o line on with first | second
    · rw [first]
      rfl
    · rw [second, component_sideTwo]

private theorem cut_atom_owner (N : LabeledMolecule) (layer : AtomLayer N.data.layers.bounds)
    (a : N.data.incidence.AtomIn (N.data.layers.atomsAt layer)) :
    (N.layerCut layer).data.incidence.moleculeComponentOfAtom
        (N.layerCut layer).wellFormed.atomsHaveTwoBottomPorts
        (N.data.layerCutAtomEquivIdentity layer a) =
      layerCutDefinition57ComponentEquiv N layer
        (atomComponent N.data N.wellFormed layer a.1
          ((N.data.layers.mem_atomsAt layer a.1).mp a.2)) := by
  let pair := N.data.incidence.bottomPortPair N.wellFormed.atomsHaveTwoBottomPorts a.1
  have on := N.data.atomOnLine_lineOfEdge_portEdge pair.first_mem
  let line := N.data.exactLayerLineOfAtomOnLine N.wellFormed layer a.1
    ((N.data.layers.mem_atomsAt layer a.1).mp a.2)
    (N.data.incidence.lineOfEdge (N.data.incidence.portEdge pair.first)) on
  have named : (N.layerCut layer).data.incidence.AtomOnLine
      (N.data.layerCutAtomEquivIdentity layer a)
      (N.data.layerCutLineEquivIdentity layer line) :=
    (N.data.layerCutRawIncidence_atomOnLine_naming_iff N.wellFormed layer
      (N.data.layerCutInitialLinkCount layer) a line).mpr on
  have original := atom_owner_on_line N layer a.1
    ((N.data.layers.mem_atomsAt layer a.1).mp a.2) line on
  calc
    _ = definition57320ComponentOfAtom (N.layerCut layer)
        (N.data.layerCutAtomEquivIdentity layer a) := rfl
    _ = definition57ExactComponentOfLine (N.layerCut layer)
        (N.data.layerCutLineEquivIdentity layer line) :=
      (definition57320_componentOfLine_eq_componentOfAtom_of_atomOnLine
        (N.layerCut layer) _ _ named).symm
    _ = layerCutDefinition57ComponentEquiv N layer
        (N.data.exactLayerComponentOfLine layer line) :=
      (layerCutDefinition57ComponentEquiv_componentOfLine N layer line).symm
    _ = _ := congrArg (layerCutDefinition57ComponentEquiv N layer) original.symm

private theorem component_atoms_mem {data : MoleculeData} (wf : data.WellFormed)
    (component : data.incidence.MoleculeComponent) (a : data.incidence.Atom) :
    a ∈ data.incidence.moleculeComponentAtoms component ↔
      data.incidence.moleculeComponentOfAtom wf.atomsHaveTwoBottomPorts a = component := by
  rw [data.incidence.mem_moleculeComponentAtoms]
  constructor
  · rintro ⟨edge, side, owner, incident⟩
    exact (data.incidence.moleculeComponentOfEdge_eq_componentOfAtom_of_incidence
      wf.atomsHaveTwoBottomPorts a side edge incident).symm.trans owner
  · intro owner
    exact ⟨_, .bottom, owner, RawIncidence.edgeAtAtomOnBottom_portEdge
      (data.incidence.bottomPortPair wf.atomsHaveTwoBottomPorts a).first_mem⟩

private theorem cut_layer_all (N : LabeledMolecule) (layer : AtomLayer N.data.layers.bounds) :
    (N.layerCut layer).data.layers.atomsAt (N.data.layerCutSoleLayer layer) = Finset.univ := by
  apply Finset.eq_univ_of_forall
  intro a
  let original := (N.data.layerCutAtomEquivIdentity layer).symm a
  have named := N.data.layerCutLayerData_atomLayer_naming N.wellFormed layer
    (N.data.layerCutInitialLinkCount layer) original
  have read : N.data.layerCutAtomEquivIdentity layer original = a :=
    (N.data.layerCutAtomEquivIdentity layer).apply_symm_apply a
  rw [read] at named
  exact ((N.layerCut layer).data.layers.mem_atomsAt _ _).mpr named

private theorem atom_owner_eq_iff (N : LabeledMolecule) (layer : AtomLayer N.data.layers.bounds)
    (a b : N.data.incidence.AtomIn (N.data.layers.atomsAt layer)) :
    atomComponent N.data N.wellFormed layer a.1 ((N.data.layers.mem_atomsAt layer a.1).mp a.2) =
      atomComponent N.data N.wellFormed layer b.1 ((N.data.layers.mem_atomsAt layer b.1).mp b.2) ↔
      N.data.incidence.SameBondComponentWithin (N.data.layers.atomsAt layer) a b := by
  let cut := N.layerCut layer
  let qa := N.data.layerCutAtomEquivIdentity layer a
  let qb := N.data.layerCutAtomEquivIdentity layer b
  have whole : cut.data.incidence.SameBondComponentWithin Finset.univ
      ⟨qa, Finset.mem_univ _⟩ ⟨qb, Finset.mem_univ _⟩ ↔
      cut.data.incidence.moleculeComponentOfAtom cut.wellFormed.atomsHaveTwoBottomPorts qa =
        cut.data.incidence.moleculeComponentOfAtom cut.wellFormed.atomsHaveTwoBottomPorts qb := by
    constructor
    · intro connected
      have mem : qa ∈ cut.data.incidence.def128CompOf Finset.univ qb :=
        (cut.data.incidence.def128_mem_compOf _ _ _).mpr
          ⟨Finset.mem_univ _, Finset.mem_univ _, connected⟩
      rw [cut.wellFormed.def128CompOf_univ_eq_moleculeComponentAtoms qb] at mem
      exact (component_atoms_mem cut.wellFormed _ _).mp mem
    · intro same
      have mem := (component_atoms_mem cut.wellFormed _ qa).mpr same
      rw [← cut.wellFormed.def128CompOf_univ_eq_moleculeComponentAtoms qb] at mem
      exact ((cut.data.incidence.def128_mem_compOf _ _ _).mp mem).2.2
  let e := N.data.layerCutAtomEquivIdentity layer
  let named : N.data.incidence.AtomIn (N.data.layers.atomsAt layer) ≃
      cut.data.incidence.AtomIn Finset.univ :=
    { toFun := fun x => ⟨e x, Finset.mem_univ _⟩
      invFun := fun x => e.symm x.val
      left_inv := fun x => e.symm_apply_apply x
      right_inv := fun x => Subtype.ext (e.apply_symm_apply x.val) }
  have forward (x y : N.data.incidence.AtomIn (N.data.layers.atomsAt layer))
      (connected : N.data.incidence.SameBondComponentWithin (N.data.layers.atomsAt layer) x y) :
      cut.data.incidence.SameBondComponentWithin Finset.univ (named x) (named y) := by
    induction connected with
    | rel first second adjacent =>
        exact Relation.EqvGen.rel _ _
          ((N.data.layerCutRaw_bondAdjacent_naming_iff N.wellFormed layer first second).mpr adjacent)
    | refl x => exact Relation.EqvGen.refl _
    | symm first second _ ih => exact Relation.EqvGen.symm _ _ ih
    | trans first second third _ _ firstIH secondIH =>
        exact Relation.EqvGen.trans _ _ _ firstIH secondIH
  have backward (x y : cut.data.incidence.AtomIn Finset.univ)
      (connected : cut.data.incidence.SameBondComponentWithin Finset.univ x y) :
      N.data.incidence.SameBondComponentWithin (N.data.layers.atomsAt layer)
        (named.symm x) (named.symm y) := by
    induction connected with
    | rel first second adjacent =>
        apply Relation.EqvGen.rel
        apply (N.data.layerCutRaw_bondAdjacent_naming_iff N.wellFormed layer
          (e.symm first.val) (e.symm second.val)).mp
        change cut.data.incidence.BondAdjacent (e (e.symm first.val)) (e (e.symm second.val))
        simpa only [Equiv.apply_symm_apply] using adjacent
    | refl x => exact Relation.EqvGen.refl _
    | symm first second _ ih => exact Relation.EqvGen.symm _ _ ih
    | trans first second third _ _ firstIH secondIH =>
        exact Relation.EqvGen.trans _ _ _ firstIH secondIH
  have names : cut.data.incidence.SameBondComponentWithin Finset.univ
      ⟨qa, Finset.mem_univ _⟩ ⟨qb, Finset.mem_univ _⟩ ↔
      N.data.incidence.SameBondComponentWithin (N.data.layers.atomsAt layer) a b := by
    constructor
    · intro connected
      have read := backward (named a) (named b) connected
      simpa only [Equiv.symm_apply_apply] using read
    · exact forward a b
  rw [← names, whole, cut_atom_owner N layer a, cut_atom_owner N layer b]
  exact (layerCutDefinition57ComponentEquiv N layer).injective.eq_iff.symm

private def raw_owner (N : LabeledMolecule) (layer : AtomLayer N.data.layers.bounds) :
    N.data.incidence.BondComponent (N.data.layers.atomsAt layer) → N.data.ExactLayerComponent layer :=
  Quotient.lift
    (fun a => atomComponent N.data N.wellFormed layer a.1
      ((N.data.layers.mem_atomsAt layer a.1).mp a.2))
    (fun a b same => (atom_owner_eq_iff N layer a b).mpr same)

private theorem raw_owner_injective (N : LabeledMolecule)
    (layer : AtomLayer N.data.layers.bounds) : Function.Injective (raw_owner N layer) := by
  intro first second
  refine Quotient.inductionOn₂ first second ?_
  intro a b same
  exact Quotient.sound ((atom_owner_eq_iff N layer a b).mp same)

private theorem class_mem_owner (N : LabeledMolecule) (layer : AtomLayer N.data.layers.bounds)
    (component : N.data.incidence.BondComponent (N.data.layers.atomsAt layer))
    (a : N.data.incidence.Atom) :
    a ∈ N.data.incidence.componentOfClass (N.data.layers.atomsAt layer) component ↔
      ∃ h : N.data.layers.atomLayer a = layer,
        atomComponent N.data N.wellFormed layer a h = raw_owner N layer component := by
  rw [N.data.incidence.mem_componentOfClass]
  constructor
  · rintro ⟨mem, same⟩
    refine ⟨(N.data.layers.mem_atomsAt layer a).mp mem, ?_⟩
    exact congrArg (raw_owner N layer) same
  · rintro ⟨h, owner⟩
    let mem := (N.data.layers.mem_atomsAt layer a).mpr h
    refine ⟨mem, raw_owner_injective N layer ?_⟩
    exact owner

abbrev c12_recLarge_same_owner_raw_component_owner
    (N : LabeledMolecule) (layer : AtomLayer N.data.layers.bounds) :
    N.data.incidence.BondComponent (N.data.layers.atomsAt layer) →
      N.data.ExactLayerComponent layer :=
  raw_owner N layer

theorem c12_recLarge_same_owner_raw_component_owner_readback
    (N : LabeledMolecule) (layer : AtomLayer N.data.layers.bounds) :
    Function.Injective (c12_recLarge_same_owner_raw_component_owner N layer) ∧
      (∀ (component : N.data.incidence.BondComponent (N.data.layers.atomsAt layer))
          (a : N.data.incidence.Atom),
        a ∈ N.data.incidence.componentOfClass (N.data.layers.atomsAt layer) component ↔
          ∃ h : N.data.layers.atomLayer a = layer,
            atomComponent N.data N.wellFormed layer a h =
              c12_recLarge_same_owner_raw_component_owner N layer component) ∧
      (∀ (component : N.data.incidence.BondComponent (N.data.layers.atomsAt layer))
          (a : N.data.incidence.AtomIn
            (N.data.incidence.componentOfClass (N.data.layers.atomsAt layer) component))
          (line : N.data.ExactLayerLine layer),
        N.data.incidence.AtomOnLine a.val line.val →
          N.data.exactLayerComponentOfLine layer line =
            c12_recLarge_same_owner_raw_component_owner N layer component) ∧
      (∀ (component : N.data.incidence.BondComponent (N.data.layers.atomsAt layer))
          (a : N.data.incidence.AtomIn (N.data.layers.atomsAt layer)),
        N.data.layerCutAtomEquivIdentity layer a ∈
          (N.layerCut layer).data.incidence.moleculeComponentAtoms
            (layerCutDefinition57ComponentEquiv N layer
              (c12_recLarge_same_owner_raw_component_owner N layer component)) ↔
          a.val ∈ N.data.incidence.componentOfClass (N.data.layers.atomsAt layer) component) := by
  refine ⟨raw_owner_injective N layer, ?_, ?_, ?_⟩
  · intro component a
    exact class_mem_owner N layer component a
  · intro component a line on
    obtain ⟨h, owner⟩ :=
      (class_mem_owner N layer component a.val).mp a.property
    exact (atom_owner_on_line N layer a.val h line on).symm.trans owner
  · intro component a
    constructor
    · intro member
      have read :=
        (component_atoms_mem (N.layerCut layer).wellFormed
          (layerCutDefinition57ComponentEquiv N layer
            (c12_recLarge_same_owner_raw_component_owner N layer component))
          (N.data.layerCutAtomEquivIdentity layer a)).mp member
      have ownerEq := (layerCutDefinition57ComponentEquiv N layer).injective
        ((cut_atom_owner N layer a).symm.trans read)
      exact (class_mem_owner N layer component a.val).mpr
        ⟨(N.data.layers.mem_atomsAt layer a.val).mp a.property, ownerEq⟩
    · intro member
      obtain ⟨h, owner⟩ := (class_mem_owner N layer component a.val).mp member
      exact (component_atoms_mem (N.layerCut layer).wellFormed
        (layerCutDefinition57ComponentEquiv N layer
          (c12_recLarge_same_owner_raw_component_owner N layer component))
        (N.data.layerCutAtomEquivIdentity layer a)).mpr
          ((cut_atom_owner N layer a).trans
            (congrArg (layerCutDefinition57ComponentEquiv N layer) owner))

private theorem seed_mem_owner (M N : LabeledMolecule) (trace : ODeletionPrefix M.data N.data)
    (one : AtomLayer M.data.layers.bounds) (cluster : M.data.ExactLayerCluster one)
    (a : N.data.incidence.Atom) :
    a ∈ q97ActualRecLargeCyclicSeed M N trace one cluster ↔
      ∃ h : N.data.layers.atomLayer a = targetLayer M N trace one,
        atomComponent N.data N.wellFormed (targetLayer M N trace one) a h =
          clusterOwner M N trace one cluster := by
  let layer := targetLayer M N trace one
  let e := N.data.layerCutAtomEquivIdentity layer
  let owner := clusterOwner M N trace one cluster
  change a ∈ ((N.layerCut layer).data.incidence.moleculeComponentAtoms
      (layerCutDefinition57ComponentEquiv N layer owner)).image (fun q => (e.symm q).val) ↔ _
  constructor
  · intro member
    obtain ⟨q, mem, same⟩ := Finset.mem_image.mp member
    let original := e.symm q
    have h := (N.data.layers.mem_atomsAt layer original.1).mp original.2
    have read := (component_atoms_mem (N.layerCut layer).wellFormed _ q).mp mem
    have named : e original = q := e.apply_symm_apply q
    rw [← named, cut_atom_owner N layer original] at read
    have sourceOwner := (layerCutDefinition57ComponentEquiv N layer).injective read
    exact ⟨same ▸ h, by simpa only [original, same, layer, owner] using sourceOwner⟩
  · rintro ⟨h, same⟩
    let original : N.data.incidence.AtomIn (N.data.layers.atomsAt layer) :=
      ⟨a, (N.data.layers.mem_atomsAt layer a).mpr h⟩
    refine Finset.mem_image.mpr ⟨e original, ?_, ?_⟩
    · apply (component_atoms_mem (N.layerCut layer).wellFormed _ _).mpr
      rw [cut_atom_owner N layer original]
      exact congrArg (layerCutDefinition57ComponentEquiv N layer) same
    · exact congrArg Subtype.val (e.symm_apply_apply original)

private theorem seed_eq_setup_atoms (M N : LabeledMolecule)
    (trace : ODeletionPrefix M.data N.data) (one : AtomLayer M.data.layers.bounds)
    (forest : M.data.ExactLayerClusterGraphIsForest M.wellFormed one)
    (cluster : M.data.ExactLayerCluster one)
    (positive : 0 < M.data.exactLayerClusterRecollisionNumber M.wellFormed one cluster) :
    q97ActualRecLargeCyclicSeed M N trace one cluster =
      (rootSetup M N trace one forest cluster positive).atoms := by
  ext a
  rw [seed_mem_owner, Setup.mem_atoms_iff]
  rfl

private theorem seed_nonempty (M N : LabeledMolecule) (trace : ODeletionPrefix M.data N.data)
    (one : AtomLayer M.data.layers.bounds) (cluster : M.data.ExactLayerCluster one)
    (positive : 0 < M.data.exactLayerClusterRecollisionNumber M.wellFormed one cluster) :
    (q97ActualRecLargeCyclicSeed M N trace one cluster).Nonempty := by
  obtain ⟨a, read⟩ := positive_has_cAtom M N trace one cluster positive
  refine ⟨a.1.1, (seed_mem_owner M N trace one cluster a.1.1).mpr ⟨a.2, ?_⟩⟩
  simp only [atomComponent, dite_eq_left a.1.2]
  change N.data.exactLayerClusterToComponent _
    (N.data.exactLayerClusterOfCAtom N.wellFormed _ a) = _
  rw [read]
  rfl

private theorem bottom_owner_readback (M N : LabeledMolecule)
    (trace : ODeletionPrefix M.data N.data) (one : AtomLayer M.data.layers.bounds) :
    let layer := targetLayer M N trace one
    let A := N.data.layers.atomsAt layer
    let X := q97ActualRecLargeCyclicSeedFamily M N trace one
    let P := positiveClusters M one
    let owner := clusterOwner M N trace one
    (P.image owner).card = N.data.incidence.p1211ComponentNumber A X ∧
      caseARegion M N trace one = N.data.incidence.p1211MarkedUnion A X := by
  intro layer A X P owner
  have counted (c : N.data.incidence.BondComponent A) :
      (∃ j, X j ⊆ N.data.incidence.componentOfClass A c) ↔
        raw_owner N layer c ∈ P.image owner := by
    constructor
    · rintro ⟨j, included⟩
      obtain ⟨a, mem⟩ := seed_nonempty M N trace one j.val j.property
      obtain ⟨h, read⟩ := (seed_mem_owner M N trace one j.val a).mp mem
      obtain ⟨_, classRead⟩ := (class_mem_owner N layer c a).mp (included mem)
      exact Finset.mem_image.mpr ⟨j.val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.property⟩,
        read.symm.trans classRead⟩
    · intro mem
      obtain ⟨j, positive, read⟩ := Finset.mem_image.mp mem
      refine ⟨⟨j, (Finset.mem_filter.mp positive).2⟩, ?_⟩
      intro a mem
      obtain ⟨h, sourceOwner⟩ := (seed_mem_owner M N trace one j a).mp mem
      exact (class_mem_owner N layer c a).mpr ⟨h, sourceOwner.trans read⟩
  let Counted := {c : N.data.incidence.BondComponent A //
    ∃ j, X j ⊆ N.data.incidence.componentOfClass A c}
  let Owned := {c : N.data.ExactLayerComponent layer // c ∈ P.image owner}
  let forward : Counted → Owned := fun c => ⟨raw_owner N layer c.val, (counted c.val).mp c.property⟩
  have injective : Function.Injective forward := by
    intro c c' same
    exact Subtype.ext (raw_owner_injective N layer (congrArg Subtype.val same))
  have surjective : Function.Surjective forward := by
    intro c
    obtain ⟨j, positive, read⟩ := Finset.mem_image.mp c.property
    obtain ⟨a, mem⟩ := seed_nonempty M N trace one j (Finset.mem_filter.mp positive).2
    obtain ⟨h, sourceOwner⟩ := (seed_mem_owner M N trace one j a).mp mem
    let ca := N.data.incidence.atomBondComponent A ⟨a, (N.data.layers.mem_atomsAt layer a).mpr h⟩
    have own : raw_owner N layer ca = c.val := sourceOwner.trans read
    refine ⟨⟨ca, (counted ca).mpr (own ▸ c.property)⟩, Subtype.ext own⟩
  have cardinal := Nat.card_congr (Equiv.ofBijective forward ⟨injective, surjective⟩)
  have ownersCard : Nat.card Owned = (P.image owner).card := by
    rw [Nat.card_eq_fintype_card]
    exact Fintype.card_coe _
  have countCard : Nat.card Counted = N.data.incidence.p1211ComponentNumber A X := rfl
  refine ⟨ownersCard.symm.trans (cardinal.symm.trans countCard), ?_⟩
  ext a
  rw [N.data.incidence.p1211_mem_markedUnion]
  change (a ∈ Finset.univ.filter fun a => ∃ h : N.data.layers.atomLayer a = layer,
      atomComponent N.data N.wellFormed layer a h ∈ P.image owner) ↔ _
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨h, mem⟩
    let ha := (N.data.layers.mem_atomsAt layer a).mpr h
    exact ⟨ha, (counted (N.data.incidence.atomBondComponent A ⟨a, ha⟩)).mpr mem⟩
  · rintro ⟨ha, mem⟩
    exact ⟨(N.data.layers.mem_atomsAt layer a).mp ha,
      (counted (N.data.incidence.atomBondComponent A ⟨a, ha⟩)).mp mem⟩

private theorem roots_exist (M N : LabeledMolecule) (trace : ODeletionPrefix M.data N.data)
    (one : AtomLayer M.data.layers.bounds) :
    let P := positiveClusters M one
    let owner := clusterOwner M N trace one
    ∃ roots : Finset (M.data.ExactLayerCluster one), roots ⊆ P ∧
      Set.InjOn owner roots ∧ roots.image owner = P.image owner ∧
      roots.card = (P.image owner).card := by
  intro P owner
  let image := P.image owner
  have existsRoot (c : {c // c ∈ image}) : ∃ root, root ∈ P ∧ owner root = c.val :=
    Finset.mem_image.mp c.property
  choose root member rootOwner using existsRoot
  let roots := image.attach.image root
  have subset : roots ⊆ P := by
    intro r mem
    obtain ⟨c, _, same⟩ := Finset.mem_image.mp mem
    exact same ▸ member c
  have rootInjective : Function.Injective root := by
    intro c c' same
    apply Subtype.ext
    exact (rootOwner c).symm.trans ((congrArg owner same).trans (rootOwner c'))
  have ownerInjective : Set.InjOn owner roots := by
    intro r first r' second same
    obtain ⟨c, _, hr⟩ := Finset.mem_image.mp first
    obtain ⟨c', _, hr'⟩ := Finset.mem_image.mp second
    have equal : c = c' := Subtype.ext
      ((rootOwner c).symm.trans ((congrArg owner hr).trans
        (same.trans ((congrArg owner hr').symm.trans (rootOwner c')))))
    rw [← hr, ← hr']
    exact congrArg root equal
  have imageEq : roots.image owner = image := by
    ext c
    constructor
    · rintro mem
      obtain ⟨r, mem, same⟩ := Finset.mem_image.mp mem
      exact Finset.mem_image.mpr ⟨r, subset mem, same⟩
    · intro mem
      let tagged : {c // c ∈ image} := ⟨c, mem⟩
      exact Finset.mem_image.mpr ⟨root tagged,
        Finset.mem_image.mpr ⟨tagged, Finset.mem_attach _ _, rfl⟩, rootOwner tagged⟩
  refine ⟨roots, subset, ownerInjective, imageEq, ?_⟩
  change (image.attach.image root).card = image.card
  rw [Finset.card_image_of_injective _ rootInjective, Finset.card_attach]

private theorem original_rank_credit
    {parameters : MoleculeData.Definition320Parameters}
    (source : InitialGainMolecule)
    (one : AtomLayer source.molecule.data.layers.bounds)
    (caps : ∀ cluster : source.molecule.data.ExactLayerCluster one,
      source.molecule.data.exactLayerClusterRecollisionNumber source.molecule.wellFormed one cluster ≤
        (parameters.recollisionCap : ℤ))
    (forest : source.molecule.data.ExactLayerClusterGraphIsForest source.molecule.wellFormed one) :
    layerSelectionLayerRecollisions source.molecule.data.layers
        source.molecule.wellFormed.bondOrientation one ≤
      parameters.recollisionCap * (positiveClusters source.molecule one).card := by
  let M := source.molecule
  have castRank :
      (layerSelectionLayerRecollisions M.data.layers M.wellFormed.bondOrientation one : ℤ) =
        ∑ cluster : M.data.ExactLayerCluster one,
          M.data.exactLayerClusterRecollisionNumber M.wellFormed one cluster := by
    rw [layerSelectionLayerRecollisions,
      Int.toNat_of_nonneg (M.data.incidence.recollisionNumber_nonneg M.wellFormed.bondOrientation _)]
    exact q1213_physical_recollision_eq_cluster_sum M one forest
  have indicator : ((positiveClusters M one).card : ℤ) =
      ∑ cluster : M.data.ExactLayerCluster one,
        if 0 < M.data.exactLayerClusterRecollisionNumber M.wellFormed one cluster
        then (1 : ℤ) else 0 := Finset.natCast_card_filter _ _
  have bound :
      (layerSelectionLayerRecollisions M.data.layers M.wellFormed.bondOrientation one : ℤ) ≤
        (parameters.recollisionCap : ℤ) * ((positiveClusters M one).card : ℤ) := by
    rw [castRank, indicator, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro cluster _
    by_cases live : 0 < M.data.exactLayerClusterRecollisionNumber M.wellFormed one cluster
    · simpa only [ite_eq_left live, mul_one] using caps cluster
    · rw [ite_eq_right live, mul_zero]
      have nonnegative := M.data.exactLayerClusterRecollisionNumber_nonneg M.wellFormed one cluster
      omega
  exact_mod_cast bound

/-- The same ledger from the source facts it reads: NoTwo and the recollision
caps of the clusters of `one`. -/
theorem c12_recLarge_same_owner_small_bottom_choice_two_root_ledger_of_facts
    {parameters : MoleculeData.Definition320Parameters} {family : Family}
    {d : ℕ} {epsilon : ℝ}
    (source : InitialGainMolecule) (N : LabeledMolecule)
    (trace : ODeletionPrefix source.molecule.data N.data)
    (sourceNoTwo : source.molecule.data.incidence.NoTwoOvSegments)
    (input : QualifiedSourceInput source family d epsilon)
    (one : AtomLayer source.molecule.data.layers.bounds)
    (caps : ∀ cluster : source.molecule.data.ExactLayerCluster one,
      source.molecule.data.exactLayerClusterRecollisionNumber source.molecule.wellFormed one cluster ≤
        (parameters.recollisionCap : ℤ))
    (forest : source.molecule.data.ExactLayerClusterGraphIsForest
      source.molecule.wellFormed one)
    (L : ℕ) (K : LayerSelectionConstants)
    (indices : ∀ layer : AtomLayer N.data.layers.bounds,
      (N.data.layerCutMoleculeData N.wellFormed layer).incidence.Atom → ℕ)
    (actual : q97ActualRecLargeUpperThinSource source.molecule N trace one
      L parameters.recollisionCap K indices)
    (smallBottom :
      let R := actualGlobalThinRefinement N.data N.wellFormed indices
      let bot : ThinLayer N.data.layers.bounds := ⟨AtomLayer.cast trace.bounds_eq one, 0⟩
      let X := q97ActualRecLargeCyclicSeedFamily source.molecule N trace one
      (N.data.incidence.p1211ComponentNumber (R.atomsThinIcc bot bot) X : ℝ) <
        K.cFive⁻¹ * (layerSelectionLayerRecollisions source.molecule.data.layers
          source.molecule.wellFormed.bondOrientation one : ℝ)) :
    let M := N.data.incidence
    let R := actualGlobalThinRefinement N.data N.wellFormed indices
    let bot : ThinLayer N.data.layers.bounds := ⟨AtomLayer.cast trace.bounds_eq one, 0⟩
    let X := q97ActualRecLargeCyclicSeedFamily source.molecule N trace one
    let A := R.atomsThinIcc bot bot
    let Y := M.p1211MarkedUnion A X
    let Nzbot := M.p1211ComponentNumber A X
    let positive := C12ChoiceTwo.positiveClusters source.molecule one
    let owner := C12ChoiceTwo.clusterOwner source.molecule N trace one
    let r : ℝ := layerSelectionLayerRecollisions source.molecule.data.layers
      source.molecule.wellFormed.bondOrientation one
    (positive.image owner).card = Nzbot ∧
      C12ChoiceTwo.caseARegion source.molecule N trace one = Y ∧
      ∃ roots : Finset (source.molecule.data.ExactLayerCluster one),
        ∃ subset : roots ⊆ positive,
          Set.InjOn owner roots ∧ roots.image owner = positive.image owner ∧
          roots.card = Nzbot ∧
          C12ChoiceTwo.unionAtoms
            (C12ChoiceTwo.rootSetups source.molecule N trace one forest roots subset) = Y ∧
          ∃ C : C12ChoiceTwo.Chain N.data epsilon
              (C12ChoiceTwo.physicalSupport input trace) Finset.univ (Finset.univ \ Y),
            C.fourTotal ≤ roots.card ∧
            Fintype.card C.Q = (positive \ roots).card ∧
            r ≤ (parameters.recollisionCap : ℝ) *
              ((Fintype.card C.Q : ℝ) + (roots.card : ℝ)) ∧
            (roots.card : ℝ) < K.cFive⁻¹ * r := by
  intro M R bot X A Y Nzbot positive owner r
  have bottom : A = N.data.layers.atomsAt (targetLayer source.molecule N trace one) := by
    have self : R.atomsThinIcc bot bot = R.atomsAtThin bot := by
      ext a
      rw [R.mem_atomsThinIcc, R.mem_atomsAtThin]
      constructor
      · rintro ⟨survives, lower, upper⟩
        exact ⟨survives, ThinLayer.le_antisymm upper lower⟩
      · rintro ⟨survives, same⟩
        rw [same]
        exact ⟨survives, ThinLayer.le_refl _, ThinLayer.le_refl _⟩
    exact self.trans (actual.unrefined one (Nat.le_refl _)).2.1
  have read := bottom_owner_readback source.molecule N trace one
  have count : (positive.image owner).card = Nzbot := by
    change (positive.image owner).card = N.data.incidence.p1211ComponentNumber A X
    rw [bottom]
    exact read.1
  have region : caseARegion source.molecule N trace one = Y := by
    change caseARegion source.molecule N trace one = N.data.incidence.p1211MarkedUnion A X
    rw [bottom]
    exact read.2
  obtain ⟨roots, subset, injective, image, rootCard⟩ := roots_exist source.molecule N trace one
  have rootsCount : roots.card = Nzbot := rootCard.trans count
  have union := unionAtoms_rootSetups source.molecule N trace one forest roots subset image
  have unionY : unionAtoms (rootSetups source.molecule N trace one forest roots subset) = Y :=
    union.trans region
  obtain ⟨C, four, Qcard⟩ := caseA_chain input N trace one sourceNoTwo forest
    roots subset injective image
  let C' := C.castTarget (congrArg (fun Z : Finset M.Atom => Finset.univ \ Z) region)
  have four' : C'.fourTotal ≤ roots.card := four
  have Qcard' : Fintype.card C'.Q = (positive \ roots).card := Qcard
  have rank := original_rank_credit source one caps forest
  have split : (positive \ roots).card + roots.card = positive.card :=
    Finset.card_sdiff_add_card_eq_card subset
  have credit : r ≤ (parameters.recollisionCap : ℝ) *
      ((Fintype.card C'.Q : ℝ) + (roots.card : ℝ)) := by
    rw [Qcard', ← Nat.cast_add, split]
    change (layerSelectionLayerRecollisions source.molecule.data.layers
        source.molecule.wellFormed.bondOrientation one : ℝ) ≤
      (parameters.recollisionCap : ℝ) * ((positiveClusters source.molecule one).card : ℝ)
    exact_mod_cast rank
  have small : (roots.card : ℝ) < K.cFive⁻¹ * r := by
    rw [rootsCount]
    exact smallBottom
  exact ⟨count, region, roots, subset, injective, image, rootsCount, unionY,
    C', four', Qcard', credit, small⟩

theorem c12_recLarge_same_owner_small_bottom_choice_two_root_ledger
    {parameters : MoleculeData.Definition320Parameters} {family : Family}
    {d : ℕ} {epsilon : ℝ}
    (source : InitialGainMolecule) (N : LabeledMolecule)
    (trace : ODeletionPrefix source.molecule.data N.data)
    (member : QualifiedMember parameters family source)
    (input : QualifiedSourceInput source family d epsilon)
    (one : AtomLayer source.molecule.data.layers.bounds)
    (forest : source.molecule.data.ExactLayerClusterGraphIsForest
      source.molecule.wellFormed one)
    (L : ℕ) (K : LayerSelectionConstants)
    (indices : ∀ layer : AtomLayer N.data.layers.bounds,
      (N.data.layerCutMoleculeData N.wellFormed layer).incidence.Atom → ℕ)
    (actual : q97ActualRecLargeUpperThinSource source.molecule N trace one
      L parameters.recollisionCap K indices)
    (smallBottom :
      let R := actualGlobalThinRefinement N.data N.wellFormed indices
      let bot : ThinLayer N.data.layers.bounds := ⟨AtomLayer.cast trace.bounds_eq one, 0⟩
      let X := q97ActualRecLargeCyclicSeedFamily source.molecule N trace one
      (N.data.incidence.p1211ComponentNumber (R.atomsThinIcc bot bot) X : ℝ) <
        K.cFive⁻¹ * (layerSelectionLayerRecollisions source.molecule.data.layers
          source.molecule.wellFormed.bondOrientation one : ℝ)) :
    let M := N.data.incidence
    let R := actualGlobalThinRefinement N.data N.wellFormed indices
    let bot : ThinLayer N.data.layers.bounds := ⟨AtomLayer.cast trace.bounds_eq one, 0⟩
    let X := q97ActualRecLargeCyclicSeedFamily source.molecule N trace one
    let A := R.atomsThinIcc bot bot
    let Y := M.p1211MarkedUnion A X
    let Nzbot := M.p1211ComponentNumber A X
    let positive := C12ChoiceTwo.positiveClusters source.molecule one
    let owner := C12ChoiceTwo.clusterOwner source.molecule N trace one
    let r : ℝ := layerSelectionLayerRecollisions source.molecule.data.layers
      source.molecule.wellFormed.bondOrientation one
    (positive.image owner).card = Nzbot ∧
      C12ChoiceTwo.caseARegion source.molecule N trace one = Y ∧
      ∃ roots : Finset (source.molecule.data.ExactLayerCluster one),
        ∃ subset : roots ⊆ positive,
          Set.InjOn owner roots ∧ roots.image owner = positive.image owner ∧
          roots.card = Nzbot ∧
          C12ChoiceTwo.unionAtoms
            (C12ChoiceTwo.rootSetups source.molecule N trace one forest roots subset) = Y ∧
          ∃ C : C12ChoiceTwo.Chain N.data epsilon
              (C12ChoiceTwo.physicalSupport input trace) Finset.univ (Finset.univ \ Y),
            C.fourTotal ≤ roots.card ∧
            Fintype.card C.Q = (positive \ roots).card ∧
            r ≤ (parameters.recollisionCap : ℝ) *
              ((Fintype.card C.Q : ℝ) + (roots.card : ℝ)) ∧
            (roots.card : ℝ) < K.cFive⁻¹ * r := by
  exact c12_recLarge_same_owner_small_bottom_choice_two_root_ledger_of_facts source N trace
    member.2.noTwoOvSegments input one
    (fun cluster => ((Boltzmann.HardSphere.Proposition97Blueprint.q97_bounded_member_layer_carrier
      parameters family source member.1 one).2.2 cluster).2)
    forest L K indices actual smallBottom

end
end Boltzmann.HardSphere.Proposition97Qualified
