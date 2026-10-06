module

public import Boltzmann.Molecule.LayerTraversalIntervals
public import Boltzmann.Molecule.Cutting.ToyLayerConnections

/-!
# Definition 10.3: literal interval carriers

Locked source: arXiv:2408.07818v3, printed pages 96 and 98,
Definition 10.3 and Remark 10.5. An interval selects the original atoms by
physical layer; the bond graph remains the existing induced graph on those
atoms. Open and closed endpoints agree with the existing Section 11 carriers.
Order-connected layer sets include absent layers and empty intervals.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.LayerData

noncomputable section

variable {M : RawIncidence}

/-- The original atoms in the union of the physical layers indexed by `I`.
No new atom, bond, or particle-line carrier is introduced. -/
def section10IntervalAtoms (data : LayerData M) (I : Set ℕ) : Finset M.Atom := by
  classical
  exact M.atomFinset.filter fun atom => (data.atomLayer atom).1 ∈ I

@[simp] theorem mem_section10IntervalAtoms (data : LayerData M)
    (I : Set ℕ) (atom : M.Atom) :
    atom ∈ data.section10IntervalAtoms I ↔ (data.atomLayer atom).1 ∈ I := by
  classical
  simp [section10IntervalAtoms]

/-- Definition 10.3's union is literal membership in an original physical
layer, including the case where no layer is selected. -/
theorem section10IntervalAtoms_eq_layer_union (data : LayerData M) (I : Set ℕ) :
    (↑(data.section10IntervalAtoms I) : Set M.Atom) =
      ⋃ layer : AtomLayer data.bounds, ⋃ (_ : layer.1 ∈ I), ↑(data.atomsAt layer) := by
  ext atom
  simp only [Finset.mem_coe, mem_section10IntervalAtoms, Set.mem_iUnion, mem_atomsAt]
  exact ⟨fun h => ⟨data.atomLayer atom, h, rfl⟩,
    fun ⟨layer, h, heq⟩ => heq.symm ▸ h⟩

@[simp] theorem section10IntervalAtoms_empty (data : LayerData M) :
    data.section10IntervalAtoms ∅ = ∅ := by
  ext atom
  simp

/-- The closed interval agrees with the pre-existing selected carrier. -/
theorem section10IntervalAtoms_Icc (data : LayerData M)
    (lower upper : AtomLayer data.bounds) :
    data.section10IntervalAtoms (Set.Icc lower.1 upper.1) =
      data.toySelectedAtoms lower upper := by
  ext atom
  simp

/-- The open interval agrees with the pre-existing middle carrier. -/
theorem section10IntervalAtoms_Ioo (data : LayerData M)
    (lower upper : AtomLayer data.bounds) :
    data.section10IntervalAtoms (Set.Ioo lower.1 upper.1) =
      data.toyMiddleAtoms lower upper := by
  ext atom
  simp

/-- The open-closed interval agrees with the pre-existing upper carrier. -/
theorem section10IntervalAtoms_Ioc (data : LayerData M)
    (lower upper : AtomLayer data.bounds) :
    data.section10IntervalAtoms (Set.Ioc lower.1 upper.1) =
      data.toyUpperAtoms lower upper := by
  ext atom
  simp

/-- The closed-open interval agrees with the pre-existing connection carrier. -/
theorem section10IntervalAtoms_Ico (data : LayerData M)
    (lower upper : AtomLayer data.bounds) :
    data.section10IntervalAtoms (Set.Ico lower.1 upper.1) =
      data.toyConnectionAtoms lower upper := by
  ext atom
  simp

/-- `M_<upper` retains the source's strict upper endpoint. -/
theorem section10IntervalAtoms_Iio (data : LayerData M)
    (upper : AtomLayer data.bounds) :
    data.section10IntervalAtoms (Set.Iio upper.1) =
      data.toyConnectionAtoms data.bounds.bottom upper := by
  ext atom
  simp only [mem_section10IntervalAtoms, Set.mem_Iio, mem_toyConnectionAtoms]
  exact ⟨fun h => ⟨(data.atomLayer atom).lower_le, h⟩, And.right⟩

/-- `M_≤upper` includes its top layer and agrees with the closed prefix. -/
theorem section10IntervalAtoms_Iic (data : LayerData M)
    (upper : AtomLayer data.bounds) :
    data.section10IntervalAtoms (Set.Iic upper.1) =
      data.toySelectedAtoms data.bounds.bottom upper := by
  ext atom
  simp only [mem_section10IntervalAtoms, Set.mem_Iic, mem_toySelectedAtoms]
  exact ⟨fun h => ⟨(data.atomLayer atom).lower_le, h⟩, And.right⟩

/-- Layer convexity is proved from the indexing interval, not supplied as
an additional structural assumption about the molecule. -/
theorem section10IntervalAtoms_layer_convex (data : LayerData M)
    {I : Set ℕ} (hI : I.OrdConnected) (first last middle : M.Atom)
    (hfirst : first ∈ data.section10IntervalAtoms I)
    (hlast : last ∈ data.section10IntervalAtoms I)
    (lower : (data.atomLayer first).1 ≤ (data.atomLayer middle).1)
    (upper : (data.atomLayer middle).1 ≤ (data.atomLayer last).1) :
    middle ∈ data.section10IntervalAtoms I := by
  exact (data.mem_section10IntervalAtoms I middle).mpr
    (hI.out ((data.mem_section10IntervalAtoms I first).mp hfirst)
      ((data.mem_section10IntervalAtoms I last).mp hlast) ⟨lower, upper⟩)

/-- All atoms between selected positions of an original line traversal are
selected. The original atom identities and order are retained. -/
theorem section10IntervalAtoms_traversalIndex_ordConnected (data : LayerData M)
    (hdata : data.WellFormed) {I : Set ℕ} (hI : I.OrdConnected)
    {incoming top : M.Edge} {start : M.Atom}
    (walk : M.LineTraversal incoming start top) :
    Set.OrdConnected {index : Fin walk.atoms.length |
      walk.atoms.get index ∈ data.section10IntervalAtoms I} := by
  refine ⟨?_⟩
  intro first hfirst last hlast middle between
  exact data.section10IntervalAtoms_layer_convex hI _ _ _ hfirst hlast
    (walk.atoms_layerMonotone data hdata.parentLayersMonotone between.1)
    (walk.atoms_layerMonotone data hdata.parentLayersMonotone between.2)


end
end Boltzmann.Molecule.LayerData
