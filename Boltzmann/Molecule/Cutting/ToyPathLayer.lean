module

public import Boltzmann.Molecule.Cutting.ToyPathCore
public import Boltzmann.HardSphere.Definition514FiniteComponentAssembly
public import Boltzmann.HardSphere.SingleLayerRerooting
public import Boltzmann.Molecule.Equation588AdjacentInterface

/-!
# A labeled single physical layer on the alternating path

The ordinary molecule uses the existing singleton layer bounds and labels
each original rank `p` by `p+1`. The base declares every line a root.
Prescribed root sets use the native `definition57RerootLabeledMolecule`;
all incidence, layers of atoms, initial links and physical labels are
retained. These constructors assert no ExactF membership or physical
realization, and positivity of the physical layer remains a separate input.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ToyPathCore

open Boltzmann.HardSphere

noncomputable section

def layers (m k : ℕ) : LayerData (raw m) where
  bounds := definition514Equation561SingleLayerBounds k
  atomLayer := fun _ => (definition514Equation561SingleLayerBounds k).top
  startLayer := fun _ => (definition514Equation561SingleLayerBounds k).bottom
  finishLayer := fun _ => .rootSentinel

@[simp] theorem layers_bounds (m k : ℕ) :
    (layers m k).bounds = definition514Equation561SingleLayerBounds k := rfl

@[simp] theorem atom_layer (m k : ℕ) (a : (raw m).Atom) :
    ((layers m k).atomLayer a).val = k := rfl

@[simp] theorem start_layer (m k : ℕ) (p : (raw m).Line) :
    ((layers m k).startLayer p).val = k := rfl

theorem allroot (m k : ℕ) (p : (raw m).Line) : (layers m k).IsRootLine p := rfl

theorem layerWellFormed (m k : ℕ) : (layers m k).WellFormed := by
  constructor
  · intro parent child hparent
    exact le_rfl
  · intro a p hatom
    exact ⟨le_rfl, trivial⟩

def data (m k : ℕ) : MoleculeData where
  incidence := raw m
  layers := layers m k
  links := ⟨fun link => Fin.elim0 link.val⟩

@[simp] theorem data_incidence (m k : ℕ) : (data m k).incidence = raw m := rfl

theorem wellFormed (m k : ℕ) : (data m k).WellFormed :=
  ⟨linePathWellFormed m, twoTop m, twoBottom m, parentAcyclic m,
    layerWellFormed m k, ⟨fun link => Fin.elim0 link.val,
      fun link => Fin.elim0 link.val, fun link => Fin.elim0 link.val⟩⟩

def labeled (m k : ℕ) : LabeledMolecule where
  data := data m k
  wellFormed := wellFormed m k
  labels := ⟨⟨fun p => p.val.val + 1, fun _ _ h =>
    Identity.equivFin.injective (Fin.ext (Nat.add_right_cancel h))⟩⟩

@[simp] theorem label_apply (m k : ℕ) (p : (raw m).Line) :
    (labeled m k).labels p = p.val.val + 1 := rfl

theorem singleLayer (m k : ℕ) : Definition57IsSingleLayerAt k (labeled m k) := ⟨rfl, rfl⟩

theorem labelSet (m k : ℕ) : (labeled m k).labels.labelSet = Finset.Icc 1 (2 * m + 2) := by
  ext label
  rw [LineLabeling.mem_labelSet, Finset.mem_Icc]
  constructor
  · rintro ⟨p, hp⟩
    have hbound := p.val.isLt
    change p.val.val < 2 * m + 2 at hbound
    rw [label_apply] at hp
    omega
  · rintro ⟨hlo, hhi⟩
    refine ⟨line m ⟨label - 1, by omega⟩, ?_⟩
    rw [label_apply]
    dsimp [line]
    omega

theorem rootLabelSet (m k : ℕ) :
    (labeled m k).labels.rootLabelSet (labeled m k).data.layers = Finset.Icc 1 (2 * m + 2) := by
  rw [← labelSet m k]
  ext label
  rw [LineLabeling.mem_rootLabelSet, LineLabeling.mem_labelSet]
  constructor
  · rintro ⟨p, _, hp⟩
    exact ⟨p, hp⟩
  · rintro ⟨p, hp⟩
    exact ⟨p, allroot m k p, hp⟩

theorem no_initial_link (m k : ℕ) (p : (raw m).Line) :
    ¬ (data m k).LineHasInitialLink (wellFormed m k) p := by
  rintro ⟨link, _⟩
  exact Fin.elim0 link.val

theorem initialLinkLabelSet_empty (m k : ℕ) : initialLinkLabelSet (labeled m k) = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro label hlabel
  obtain ⟨p, hp, _⟩ := (mem_initialLinkLabelSet (labeled m k) label).mp hlabel
  exact no_initial_link m k p hp

/-- Prescribed root labels use the existing operation, on the same raw. -/
def reroot (m k : ℕ) (R : Finset ℕ) : LabeledMolecule :=
  definition57RerootLabeledMolecule (labeled m k) R

@[simp] theorem reroot_incidence (m k : ℕ) (R : Finset ℕ) :
    (reroot m k R).data.incidence = raw m := rfl

@[simp] theorem reroot_bounds (m k : ℕ) (R : Finset ℕ) :
    (reroot m k R).data.layers.bounds = definition514Equation561SingleLayerBounds k := rfl

@[simp] theorem reroot_label_apply (m k : ℕ) (R : Finset ℕ) (p : (raw m).Line) :
    (reroot m k R).labels p = p.val.val + 1 := rfl

theorem reroot_singleLayer (m k : ℕ) (R : Finset ℕ) :
    Definition57IsSingleLayerAt k (reroot m k R) :=
  (definition57RerootLabeledMolecule_isSingleLayerAt_iff (labeled m k) R k).mpr (singleLayer m k)

@[simp] theorem reroot_labelSet (m k : ℕ) (R : Finset ℕ) :
    (reroot m k R).labels.labelSet = Finset.Icc 1 (2 * m + 2) := labelSet m k

theorem reroot_rootLabelSet_inter (m k : ℕ) (R : Finset ℕ) :
    (reroot m k R).labels.rootLabelSet (reroot m k R).data.layers = R ∩ Finset.Icc 1 (2 * m + 2) := by
  exact (definition57RerootLabeledMolecule_rootLabelSet (labeled m k) R).trans
    (congrArg (fun S => R ∩ S) (labelSet m k))

theorem reroot_rootLabelSet (m k : ℕ) (R : Finset ℕ)
    (hR : R ⊆ Finset.Icc 1 (2 * m + 2)) :
    (reroot m k R).labels.rootLabelSet (reroot m k R).data.layers = R :=
  definition57RerootLabeledMolecule_rootLabelSet_eq (labeled m k) R (by rwa [labelSet])

theorem reroot_isRootLine_iff (m k : ℕ) (R : Finset ℕ) (p : (raw m).Line) :
    (reroot m k R).data.layers.IsRootLine p ↔ p.val.val + 1 ∈ R :=
  definition57RerootLabeledMolecule_isRootLine_iff (labeled m k) R p

theorem reroot_allroot_labels (m k : ℕ) :
    (reroot m k (Finset.Icc 1 (2 * m + 2))).labels.rootLabelSet
      (reroot m k (Finset.Icc 1 (2 * m + 2))).data.layers = Finset.Icc 1 (2 * m + 2) :=
  reroot_rootLabelSet m k _ Finset.Subset.rfl

theorem reroot_singleton_labels (m k : ℕ) :
    (reroot m k {1}).labels.rootLabelSet (reroot m k {1}).data.layers = {1} := by
  apply reroot_rootLabelSet
  simp

theorem reroot_singleton_isRootLine_iff (m k : ℕ) (p : (raw m).Line) :
    (reroot m k {1}).data.layers.IsRootLine p ↔ p.val.val = 0 := by
  rw [reroot_isRootLine_iff, Finset.mem_singleton]
  omega

@[simp] theorem reroot_atom_layer (m k : ℕ) (R : Finset ℕ) (a : (raw m).Atom) :
    ((reroot m k R).data.layers.atomLayer a).val = k := rfl

@[simp] theorem reroot_start_layer (m k : ℕ) (R : Finset ℕ) (p : (raw m).Line) :
    ((reroot m k R).data.layers.startLayer p).val = k := rfl

@[simp] theorem reroot_zero_links (m k : ℕ) (R : Finset ℕ) :
    (reroot m k R).data.incidence.linkCount = 0 := rfl

theorem reroot_no_initial_link (m k : ℕ) (R : Finset ℕ) (p : (raw m).Line) :
    ¬ (reroot m k R).data.LineHasInitialLink (reroot m k R).wellFormed p := by
  rintro ⟨link, _⟩
  exact Fin.elim0 link.val

theorem reroot_initialLinkLabelSet_empty (m k : ℕ) (R : Finset ℕ) :
    initialLinkLabelSet (reroot m k R) = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro label hlabel
  obtain ⟨p, hp, _⟩ := (mem_initialLinkLabelSet (reroot m k R) label).mp hlabel
  exact reroot_no_initial_link m k R p hp

theorem reroot_atom_on_left (m k : ℕ) (R : Finset ℕ) (a : Fin (2 * m + 1)) :
    (reroot m k R).data.incidence.AtomOnLine (atom m a) (line m ⟨a.val, by omega⟩) :=
  atom_on_left m a

theorem reroot_atom_on_right (m k : ℕ) (R : Finset ℕ) (a : Fin (2 * m + 1)) :
    (reroot m k R).data.incidence.AtomOnLine (atom m a) (line m ⟨a.val + 1, by omega⟩) :=
  atom_on_right m a

end
end Boltzmann.Molecule.ToyPathCore
