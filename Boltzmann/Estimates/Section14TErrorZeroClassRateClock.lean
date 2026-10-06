module

public import Boltzmann.Estimates.Section14ChoiceTwoClassBolRateCore
public import Boltzmann.Molecule.Definition75UpperRepresentativePhaseTransport
public import Boltzmann.Molecule.Definition73ODeletionParentOrder
public import Boltzmann.HardSphere.Section14TErrorCounting

/-!
# The Proposition 9.8 clock prefactor of a `T^err` representative (node B6b)

Locked arXiv:2408.07818v3, Proposition 9.8 ((9.84)--(9.85), printed
pp. 90--94) and Section 14.3 Point 3 (printed p. 176): the choice
`gamma = beta/(10^5 L)` and the absorption of `gamma^{-n/2}` by `L tau ≤ T`.

The generic (14.28) core `Section14GainCoreStatement` (node B5) consumes the
prefactor `Section14ClockPrefactor M presentations L Gamma beta T width`. For an
exact `T` representative it is `section14_exactT_subleading_velocity_clock`,
whose proof uses Definition 3.20 clause C (the auxiliary cluster multigraph is a
forest). A `T^err` representative never satisfies clause C: its extra O-atom is
a loop or closes a cycle of the cluster graph. Here the prefactor of a `T^err`
representative `M` is TRANSPORTED from its exact `T` source `S` along the actual
O-deletion `M → S` of its generation:

* velocities: the target velocity reads the upper representative of every
  target edge (`velocityTransport`); the O pass-through at the deleted atom makes
  it agree with the source velocity on every edge image, so energy conservation,
  O pass-through, the speed cap and the bottom-end energy all transport; the
  product of relative-speed factors over the source atoms is the target product
  times the deleted atom's factor `≤ 1 + 2 speed`;
* clocks: the source time domain projects into the target time domain (the
  parent order through the deleted atom is transitive), times the deleted atom's
  own window of length `width` when its clock is retained
  (`volume_projectedDomain_le`);
* counts: one more atom and one more Definition 7.1 `rho`, which pay the two
  extra factors.

`section14_error_clock_prefactor` is the result for every `T^err` generation.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.Section14TErrorZeroClassRateClock

open Classical MeasureTheory
open Boltzmann.Molecule RawIncidence
open Boltzmann.Estimates.Section14ChoiceTwoClassBolRate
open scoped ENNReal NNReal BigOperators

noncomputable section

/-! ## O pass-through along any serial edge pair -/

/-- At an atom whose presentation carries the slotwise pass-through, every
serial bottom/top edge pair carries the same velocity. -/
theorem velocity_eq_of_serialAt {M : RawIncidence} (path : M.LinePathWellFormed) {a : M.Atom}
    (P : M.Definition73AtomBranchPresentation a) {d : ℕ} (v : M.Edge → Velocity d)
    (pass : ∀ slot : Fin 2, v (P.bottomEdgeAtSlot slot) = v (P.topEdgeAtSlot slot))
    {lower upper : M.Edge} (serial : M.SerialAt a lower upper) : v lower = v upper := by
  obtain ⟨bottomPort, bottomMem, bottomEdge⟩ := serial.1
  obtain ⟨topPort, topMem, topEdge⟩ := serial.2.1
  have bottomMem' : bottomPort ∈ M.bottomPortsAt a := bottomMem
  have topMem' : topPort ∈ M.topPortsAt a := topMem
  have pair : M.Definition73SerialPairAt a bottomPort topPort :=
    ⟨bottomMem', topMem', by rw [bottomEdge, topEdge]; exact serial.2.2⟩
  have unique := M.existsUnique_definition73TopPort_of_bottomPort path bottomMem'
  rcases P.bottom_exhaustive bottomPort bottomMem' with first | second
  · have serialFirst : M.Definition73SerialPairAt a bottomPort P.topFirst := by
      rw [first]; exact P.first_serial
    have same : topPort = P.topFirst := unique.unique pair serialFirst
    have slot := pass 0
    change v (M.portEdge P.bottomFirst) = v (M.portEdge P.topFirst) at slot
    rw [← bottomEdge, ← topEdge, first, same]
    exact slot
  · have serialSecond : M.Definition73SerialPairAt a bottomPort P.topSecond := by
      rw [second]; exact P.second_serial
    have same : topPort = P.topSecond := unique.unique pair serialSecond
    have slot := pass 1
    change v (M.portEdge P.bottomSecond) = v (M.portEdge P.topSecond) at slot
    rw [← bottomEdge, ← topEdge, second, same]
    exact slot

/-! ## Ports, edges and velocities along an actual O-deletion -/

section Transport

variable {source target : MoleculeData} (deletion : ODeletion source target)

theorem portEquiv_symm_atom (q : target.incidence.Port) :
    deletion.atomEquiv ⟨source.incidence.portAtom (deletion.portEquiv.symm q).1,
        (deletion.portEquiv.symm q).2⟩ = target.incidence.portAtom q := by
  rw [← deletion.portAtom_map, Equiv.apply_symm_apply]

theorem portEquiv_symm_edge (q : target.incidence.Port) :
    deletion.edgeMap (source.incidence.portEdge (deletion.portEquiv.symm q).1) =
      target.incidence.portEdge q := by
  rw [← deletion.portEdge_map, Equiv.apply_symm_apply]

theorem portEquiv_symm_side (q : target.incidence.Port) :
    source.incidence.portSide (deletion.portEquiv.symm q).1 = target.incidence.portSide q := by
  rw [← deletion.portSide_map, Equiv.apply_symm_apply]

theorem portEquiv_symm_atom_val {k : RetainedODeletionAtom deletion.site} {q : target.incidence.Port}
    (atom : target.incidence.portAtom q = deletion.atomEquiv k) :
    source.incidence.portAtom (deletion.portEquiv.symm q).1 = k.1 := by
  have read := portEquiv_symm_atom deletion q
  rw [atom] at read
  exact congrArg Subtype.val (deletion.atomEquiv.injective read)

theorem portEquiv_symm_bottom {k : RetainedODeletionAtom deletion.site} {q : target.incidence.Port}
    (member : q ∈ target.incidence.bottomPortsAt (deletion.atomEquiv k)) :
    (deletion.portEquiv.symm q).1 ∈ source.incidence.bottomPortsAt k.1 := by
  rw [mem_bottomPortsAt] at member ⊢
  exact ⟨portEquiv_symm_atom_val deletion member.1, (portEquiv_symm_side deletion q).trans member.2⟩

theorem portEquiv_symm_top {k : RetainedODeletionAtom deletion.site} {q : target.incidence.Port}
    (member : q ∈ target.incidence.topPortsAt (deletion.atomEquiv k)) :
    (deletion.portEquiv.symm q).1 ∈ source.incidence.topPortsAt k.1 := by
  rw [mem_topPortsAt] at member ⊢
  exact ⟨portEquiv_symm_atom_val deletion member.1, (portEquiv_symm_side deletion q).trans member.2⟩

/-- The two bottom ports of a target presentation are the images of the two
bottom ports of the source presentation, in one of the two orders. -/
theorem bottom_pair (k : RetainedODeletionAtom deletion.site)
    (P : source.incidence.Definition73AtomBranchPresentation k.1)
    (Q : target.incidence.Definition73AtomBranchPresentation (deletion.atomEquiv k)) :
    ((deletion.portEquiv.symm Q.bottomFirst).1 = P.bottomFirst ∧
        (deletion.portEquiv.symm Q.bottomSecond).1 = P.bottomSecond) ∨
      ((deletion.portEquiv.symm Q.bottomFirst).1 = P.bottomSecond ∧
        (deletion.portEquiv.symm Q.bottomSecond).1 = P.bottomFirst) := by
  have different : (deletion.portEquiv.symm Q.bottomFirst).1 ≠ (deletion.portEquiv.symm Q.bottomSecond).1 :=
    fun same => Q.bottomFirst_ne_second (deletion.portEquiv.symm.injective (Subtype.ext same))
  rcases P.bottom_exhaustive _ (portEquiv_symm_bottom deletion Q.bottomFirst_mem) with one | one <;>
    rcases P.bottom_exhaustive _ (portEquiv_symm_bottom deletion Q.bottomSecond_mem) with two | two
  · exact absurd (one.trans two.symm) different
  · exact Or.inl ⟨one, two⟩
  · exact Or.inr ⟨one, two⟩
  · exact absurd (one.trans two.symm) different

/-- The two top ports, likewise. -/
theorem top_pair (k : RetainedODeletionAtom deletion.site)
    (P : source.incidence.Definition73AtomBranchPresentation k.1)
    (Q : target.incidence.Definition73AtomBranchPresentation (deletion.atomEquiv k)) :
    ((deletion.portEquiv.symm Q.topFirst).1 = P.topFirst ∧
        (deletion.portEquiv.symm Q.topSecond).1 = P.topSecond) ∨
      ((deletion.portEquiv.symm Q.topFirst).1 = P.topSecond ∧
        (deletion.portEquiv.symm Q.topSecond).1 = P.topFirst) := by
  have different : (deletion.portEquiv.symm Q.topFirst).1 ≠ (deletion.portEquiv.symm Q.topSecond).1 :=
    fun same => Q.topFirst_ne_second (deletion.portEquiv.symm.injective (Subtype.ext same))
  rcases P.top_exhaustive _ (portEquiv_symm_top deletion Q.topFirst_mem) with one | one <;>
    rcases P.top_exhaustive _ (portEquiv_symm_top deletion Q.topSecond_mem) with two | two
  · exact absurd (one.trans two.symm) different
  · exact Or.inl ⟨one, two⟩
  · exact Or.inr ⟨one, two⟩
  · exact absurd (one.trans two.symm) different

/-- The target velocity reading the upper representative of every target edge. -/
def velocityTransport {d : ℕ} (v : source.incidence.Edge → Velocity d) :
    target.incidence.Edge → Velocity d :=
  fun edge => v (deletion.upperRepresentativeEdgeEquiv.symm edge).1

/-- With the pass-through at the deleted atom, the transported velocity agrees
with the source velocity on every edge image. -/
theorem velocityTransport_edgeMap {d : ℕ} (v : source.incidence.Edge → Velocity d)
    (firstPass : v deletion.site.first.lower = v deletion.site.first.upper)
    (secondPass : v deletion.site.second.lower = v deletion.site.second.upper)
    (edge : source.incidence.Edge) :
    velocityTransport deletion v (deletion.edgeMap edge) = v edge := by
  by_cases isFirst : edge = deletion.site.first.lower
  · rw [isFirst, deletion.edgeMap_first_lower]
    unfold velocityTransport
    rw [deletion.upperRepresentativeEdgeEquiv_symm_first_val]
    exact firstPass.symm
  by_cases isSecond : edge = deletion.site.second.lower
  · rw [isSecond, deletion.edgeMap_second_lower]
    unfold velocityTransport
    rw [deletion.upperRepresentativeEdgeEquiv_symm_second_val]
    exact secondPass.symm
  unfold velocityTransport
  have read : deletion.upperRepresentativeEdgeEquiv.symm (deletion.edgeMap edge) =
      ⟨edge, isFirst, isSecond⟩ := by
    rw [Equiv.symm_apply_eq]
    rfl
  rw [read]

end Transport

/-! ## The velocity part -/

section Velocity

variable {source target : MoleculeData}

/-- **The relative-speed product along an O-deletion.** If the target
presentations satisfy the Gaussian product bound with constant `B`, then the
source presentations satisfy it with constant `B (1 + 2 speed)`. -/
theorem velocity_product_transport (deletion : ODeletion source target)
    (sourcePath : source.incidence.LinePathWellFormed)
    (P : source.incidence.Definition73AtomBranchPresentationFamily)
    (Q : target.incidence.Definition73AtomBranchPresentationFamily)
    {B gamma speed : ℝ}
    (targetBound : ∀ (d : ℕ) (velocity : target.incidence.Edge → Velocity d),
      (∀ edge, ‖velocity edge‖ ≤ speed) →
      (∀ atom : target.incidence.Atom,
        ‖velocity ((Q atom).bottomEdgeAtSlot 0)‖ ^ 2 + ‖velocity ((Q atom).bottomEdgeAtSlot 1)‖ ^ 2 =
          ‖velocity ((Q atom).topEdgeAtSlot 0)‖ ^ 2 + ‖velocity ((Q atom).topEdgeAtSlot 1)‖ ^ 2) →
      (∀ atom : target.incidence.Atom, target.incidence.atomKind atom = .O → ∀ slot : Fin 2,
        velocity ((Q atom).bottomEdgeAtSlot slot) = velocity ((Q atom).topEdgeAtSlot slot)) →
      (∏ atom : target.incidence.Atom,
        (1 + ‖velocity ((Q atom).bottomEdgeAtSlot 0) - velocity ((Q atom).bottomEdgeAtSlot 1)‖)) ≤
        B * Real.exp (gamma * ∑ edge ∈ target.incidence.bottomEndEdges, ‖velocity edge‖ ^ 2))
    (d : ℕ) (velocity : source.incidence.Edge → Velocity d)
    (speedBound : ∀ edge, ‖velocity edge‖ ≤ speed)
    (energy : ∀ atom : source.incidence.Atom,
      ‖velocity ((P atom).bottomEdgeAtSlot 0)‖ ^ 2 + ‖velocity ((P atom).bottomEdgeAtSlot 1)‖ ^ 2 =
        ‖velocity ((P atom).topEdgeAtSlot 0)‖ ^ 2 + ‖velocity ((P atom).topEdgeAtSlot 1)‖ ^ 2)
    (pass : ∀ atom : source.incidence.Atom, source.incidence.atomKind atom = .O → ∀ slot : Fin 2,
      velocity ((P atom).bottomEdgeAtSlot slot) = velocity ((P atom).topEdgeAtSlot slot)) :
    (∏ atom : source.incidence.Atom,
      (1 + ‖velocity ((P atom).bottomEdgeAtSlot 0) - velocity ((P atom).bottomEdgeAtSlot 1)‖)) ≤
      (B * (1 + 2 * speed)) *
        Real.exp (gamma * ∑ edge ∈ source.incidence.bottomEndEdges, ‖velocity edge‖ ^ 2) := by
  let o := deletion.site.atom
  have sitePass := pass o deletion.site.isO
  have firstPass := velocity_eq_of_serialAt sourcePath (P o) velocity sitePass deletion.site.first.serial
  have secondPass := velocity_eq_of_serialAt sourcePath (P o) velocity sitePass deletion.site.second.serial
  let w := velocityTransport deletion velocity
  have read (edge : source.incidence.Edge) : w (deletion.edgeMap edge) = velocity edge :=
    velocityTransport_edgeMap deletion velocity firstPass secondPass edge
  have readPort (q : target.incidence.Port) :
      w (target.incidence.portEdge q) = velocity (source.incidence.portEdge (deletion.portEquiv.symm q).1) := by
    rw [← portEquiv_symm_edge deletion q, read]
  -- the target hypotheses
  have wSpeed : ∀ edge, ‖w edge‖ ≤ speed := fun edge => speedBound _
  have wEnergy : ∀ atom : target.incidence.Atom,
      ‖w ((Q atom).bottomEdgeAtSlot 0)‖ ^ 2 + ‖w ((Q atom).bottomEdgeAtSlot 1)‖ ^ 2 =
        ‖w ((Q atom).topEdgeAtSlot 0)‖ ^ 2 + ‖w ((Q atom).topEdgeAtSlot 1)‖ ^ 2 := by
    intro atom
    obtain ⟨k, rfl⟩ := deletion.atomEquiv.surjective atom
    have sourceEnergy := energy k.1
    change ‖w (target.incidence.portEdge (Q (deletion.atomEquiv k)).bottomFirst)‖ ^ 2 +
        ‖w (target.incidence.portEdge (Q (deletion.atomEquiv k)).bottomSecond)‖ ^ 2 =
      ‖w (target.incidence.portEdge (Q (deletion.atomEquiv k)).topFirst)‖ ^ 2 +
        ‖w (target.incidence.portEdge (Q (deletion.atomEquiv k)).topSecond)‖ ^ 2
    change ‖velocity (source.incidence.portEdge (P k.1).bottomFirst)‖ ^ 2 +
        ‖velocity (source.incidence.portEdge (P k.1).bottomSecond)‖ ^ 2 =
      ‖velocity (source.incidence.portEdge (P k.1).topFirst)‖ ^ 2 +
        ‖velocity (source.incidence.portEdge (P k.1).topSecond)‖ ^ 2 at sourceEnergy
    rw [readPort, readPort, readPort, readPort]
    rcases bottom_pair deletion k (P k.1) (Q (deletion.atomEquiv k)) with ⟨b1, b2⟩ | ⟨b1, b2⟩ <;>
      rcases top_pair deletion k (P k.1) (Q (deletion.atomEquiv k)) with ⟨t1, t2⟩ | ⟨t1, t2⟩ <;>
      rw [b1, b2, t1, t2] <;> linarith
  have wPass : ∀ atom : target.incidence.Atom, target.incidence.atomKind atom = .O → ∀ slot : Fin 2,
      w ((Q atom).bottomEdgeAtSlot slot) = w ((Q atom).topEdgeAtSlot slot) := by
    intro atom kind slot
    obtain ⟨k, rfl⟩ := deletion.atomEquiv.surjective atom
    have sourceKind : source.incidence.atomKind k.1 = .O := by
      rw [← deletion.atomKind_map]; exact kind
    have serialPorts (bottom top : target.incidence.Port)
        (serial : target.incidence.Definition73SerialPairAt (deletion.atomEquiv k) bottom top) :
        source.incidence.SerialAt k.1 (source.incidence.portEdge (deletion.portEquiv.symm bottom).1)
          (source.incidence.portEdge (deletion.portEquiv.symm top).1) := by
      refine ⟨⟨_, portEquiv_symm_bottom deletion serial.1, rfl⟩,
        ⟨_, portEquiv_symm_top deletion serial.2.1, rfl⟩, ?_⟩
      have lines := serial.2.2
      rw [← portEquiv_symm_edge deletion bottom, ← portEquiv_symm_edge deletion top,
        deletion.lineOfEdge_map, deletion.lineOfEdge_map] at lines
      exact deletion.lineEquiv.injective lines
    fin_cases slot
    · change w (target.incidence.portEdge (Q (deletion.atomEquiv k)).bottomFirst) =
        w (target.incidence.portEdge (Q (deletion.atomEquiv k)).topFirst)
      rw [readPort, readPort]
      exact velocity_eq_of_serialAt sourcePath (P k.1) velocity (pass k.1 sourceKind)
        (serialPorts _ _ (Q (deletion.atomEquiv k)).first_serial)
    · change w (target.incidence.portEdge (Q (deletion.atomEquiv k)).bottomSecond) =
        w (target.incidence.portEdge (Q (deletion.atomEquiv k)).topSecond)
      rw [readPort, readPort]
      exact velocity_eq_of_serialAt sourcePath (P k.1) velocity (pass k.1 sourceKind)
        (serialPorts _ _ (Q (deletion.atomEquiv k)).second_serial)
  have bound := targetBound d w wSpeed wEnergy wPass
  -- the bottom-end energies agree
  have energySum : ∑ edge ∈ target.incidence.bottomEndEdges, ‖w edge‖ ^ 2 =
      ∑ edge ∈ source.incidence.bottomEndEdges, ‖velocity edge‖ ^ 2 := by
    rw [Finset.sum_subtype target.incidence.bottomEndEdges (p := target.incidence.IsBottomEnd)
        (fun _ => Iff.rfl),
      Finset.sum_subtype source.incidence.bottomEndEdges (p := source.incidence.IsBottomEnd)
        (fun _ => Iff.rfl)]
    symm
    apply Fintype.sum_equiv deletion.bottomEndEquiv
    intro bottomEnd
    rw [deletion.bottomEndEquiv_edge, read]
  -- the target product is the product over the retained source atoms
  have factor (k : RetainedODeletionAtom deletion.site) :
      1 + ‖w ((Q (deletion.atomEquiv k)).bottomEdgeAtSlot 0) -
          w ((Q (deletion.atomEquiv k)).bottomEdgeAtSlot 1)‖ =
        1 + ‖velocity ((P k.1).bottomEdgeAtSlot 0) - velocity ((P k.1).bottomEdgeAtSlot 1)‖ := by
    change 1 + ‖w (target.incidence.portEdge (Q (deletion.atomEquiv k)).bottomFirst) -
        w (target.incidence.portEdge (Q (deletion.atomEquiv k)).bottomSecond)‖ =
      1 + ‖velocity (source.incidence.portEdge (P k.1).bottomFirst) -
        velocity (source.incidence.portEdge (P k.1).bottomSecond)‖
    rw [readPort, readPort]
    rcases bottom_pair deletion k (P k.1) (Q (deletion.atomEquiv k)) with ⟨b1, b2⟩ | ⟨b1, b2⟩
    · rw [b1, b2]
    · rw [b1, b2, norm_sub_rev]
  have retained : (∏ k : RetainedODeletionAtom deletion.site,
      (1 + ‖velocity ((P k.1).bottomEdgeAtSlot 0) - velocity ((P k.1).bottomEdgeAtSlot 1)‖)) =
      ∏ atom : target.incidence.Atom,
        (1 + ‖w ((Q atom).bottomEdgeAtSlot 0) - w ((Q atom).bottomEdgeAtSlot 1)‖) :=
    Fintype.prod_equiv deletion.atomEquiv _ _ (fun k => (factor k).symm)
  have split := Fintype.prod_eq_mul_prod_subtype_ne
    (fun atom : source.incidence.Atom =>
      1 + ‖velocity ((P atom).bottomEdgeAtSlot 0) - velocity ((P atom).bottomEdgeAtSlot 1)‖) o
  have siteFactor : 1 + ‖velocity ((P o).bottomEdgeAtSlot 0) - velocity ((P o).bottomEdgeAtSlot 1)‖ ≤
      1 + 2 * speed := by
    have triangle := norm_sub_le (velocity ((P o).bottomEdgeAtSlot 0)) (velocity ((P o).bottomEdgeAtSlot 1))
    linarith [speedBound ((P o).bottomEdgeAtSlot 0), speedBound ((P o).bottomEdgeAtSlot 1)]
  have retainedNonneg : 0 ≤ ∏ k : RetainedODeletionAtom deletion.site,
      (1 + ‖velocity ((P k.1).bottomEdgeAtSlot 0) - velocity ((P k.1).bottomEdgeAtSlot 1)‖) :=
    Finset.prod_nonneg fun _ _ => by positivity
  have speedNonneg : 0 ≤ 1 + 2 * speed := by
    have := speedBound ((P o).bottomEdgeAtSlot 0)
    linarith [norm_nonneg (velocity ((P o).bottomEdgeAtSlot 0))]
  rw [split]
  change _ * (∏ k : RetainedODeletionAtom deletion.site,
      (1 + ‖velocity ((P k.1).bottomEdgeAtSlot 0) - velocity ((P k.1).bottomEdgeAtSlot 1)‖)) ≤ _
  rw [retained]
  calc
    _ ≤ (1 + 2 * speed) * (B * Real.exp (gamma *
          ∑ edge ∈ target.incidence.bottomEndEdges, ‖w edge‖ ^ 2)) :=
      mul_le_mul siteFactor bound (retained ▸ retainedNonneg) speedNonneg
    _ = _ := by rw [energySum]; ring

end Velocity

/-! ## The clock domain -/

section Clock

variable {source target : MoleculeData} (deletion : ODeletion source target)

/-- The omitted target clocks: the images of the omitted retained source clocks. -/
def omittedTransport (omitted : Finset source.incidence.Atom) : Finset target.incidence.Atom :=
  Finset.univ.filter fun atom => (deletion.atomEquiv.symm atom).1 ∈ omitted

theorem mem_omittedTransport (omitted : Finset source.incidence.Atom) (atom : target.incidence.Atom) :
    atom ∈ omittedTransport deletion omitted ↔ (deletion.atomEquiv.symm atom).1 ∈ omitted := by
  simp [omittedTransport]

/-- The retained source clock coordinates. -/
abbrev SourceCoordinate (omitted : Finset source.incidence.Atom) :=
  ↥((Finset.univ : Finset source.incidence.Atom) \ omitted)

/-- The retained target clock coordinates. -/
abbrev TargetCoordinate (omitted : Finset source.incidence.Atom) :=
  ↥((Finset.univ : Finset target.incidence.Atom) \ omittedTransport deletion omitted)

/-- The deleted atom's clock, when it is retained. -/
abbrev SiteCoordinate (omitted : Finset source.incidence.Atom) :=
  {coordinate : SourceCoordinate omitted // coordinate.1 = deletion.site.atom}

private theorem source_not_omitted {omitted : Finset source.incidence.Atom}
    (coordinate : SourceCoordinate omitted) : coordinate.1 ∉ omitted := by
  have member := coordinate.2
  simp only [Finset.mem_sdiff, Finset.mem_univ, true_and] at member
  exact member

private theorem target_not_omitted {omitted : Finset source.incidence.Atom}
    (coordinate : TargetCoordinate deletion omitted) :
    (deletion.atomEquiv.symm coordinate.1).1 ∉ omitted := by
  have member := coordinate.2
  simp only [Finset.mem_sdiff, Finset.mem_univ, true_and] at member
  rwa [mem_omittedTransport] at member

/-- The retained source clocks are the retained target clocks and the deleted
atom's clock (if retained). -/
def coordinateEquiv (omitted : Finset source.incidence.Atom) :
    SourceCoordinate omitted ≃ TargetCoordinate deletion omitted ⊕ SiteCoordinate deletion omitted where
  toFun coordinate :=
    if site : coordinate.1 = deletion.site.atom then Sum.inr ⟨coordinate, site⟩
    else Sum.inl ⟨deletion.atomEquiv ⟨coordinate.1, site⟩, by
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, mem_omittedTransport,
        Equiv.symm_apply_apply]
      exact source_not_omitted coordinate⟩
  invFun
    | Sum.inl coordinate => ⟨(deletion.atomEquiv.symm coordinate.1).1, by
        simp only [Finset.mem_sdiff, Finset.mem_univ, true_and]
        exact target_not_omitted deletion coordinate⟩
    | Sum.inr site => site.1
  left_inv coordinate := by
    by_cases site : coordinate.1 = deletion.site.atom
    · simp only [site, dite_true]
    · simp only [site, dite_false, Equiv.symm_apply_apply]
  right_inv value := by
    rcases value with coordinate | site
    · have retained : (deletion.atomEquiv.symm coordinate.1).1 ≠ deletion.site.atom :=
        (deletion.atomEquiv.symm coordinate.1).2
      simp only [retained, dite_false, Subtype.coe_eta, Equiv.apply_symm_apply]
    · simp only [site.2, dite_true, Subtype.coe_eta]

/-- The measurable split of the retained source clocks. -/
def coordinateMeasurableEquiv (omitted : Finset source.incidence.Atom) :
    (SourceCoordinate omitted → ℝ) ≃ᵐ
      (TargetCoordinate deletion omitted → ℝ) × (SiteCoordinate deletion omitted → ℝ) :=
  (MeasurableEquiv.piCongrLeft (fun _ : TargetCoordinate deletion omitted ⊕ SiteCoordinate deletion omitted => ℝ)
    (coordinateEquiv deletion omitted)).trans
    (MeasurableEquiv.sumPiEquivProdPi (fun _ : TargetCoordinate deletion omitted ⊕ SiteCoordinate deletion omitted => ℝ))

theorem measurePreserving_coordinateMeasurableEquiv (omitted : Finset source.incidence.Atom) :
    MeasurePreserving (coordinateMeasurableEquiv deletion omitted) volume volume :=
  (volume_measurePreserving_piCongrLeft
      (fun _ : TargetCoordinate deletion omitted ⊕ SiteCoordinate deletion omitted => ℝ)
      (coordinateEquiv deletion omitted)).trans
    (volume_measurePreserving_sumPiEquivProdPi
      (fun _ : TargetCoordinate deletion omitted ⊕ SiteCoordinate deletion omitted => ℝ))

private theorem piCongrLeft_const_apply {α β : Type*} (e : α ≃ β) (f : α → ℝ) (b : β) :
    Equiv.piCongrLeft (fun _ : β => ℝ) e f b = f (e.symm b) := by
  rw [Equiv.piCongrLeft_apply, eq_rec_constant]

theorem coordinateMeasurableEquiv_apply (omitted : Finset source.incidence.Atom)
    (values : SourceCoordinate omitted → ℝ) :
    coordinateMeasurableEquiv deletion omitted values =
      (fun coordinate => values ((coordinateEquiv deletion omitted).symm (Sum.inl coordinate)),
        fun site => values ((coordinateEquiv deletion omitted).symm (Sum.inr site))) := by
  simp only [coordinateMeasurableEquiv, MeasurableEquiv.trans_apply, MeasurableEquiv.coe_piCongrLeft]
  ext coordinate
  · exact piCongrLeft_const_apply _ values (Sum.inl coordinate)
  · exact piCongrLeft_const_apply _ values (Sum.inr coordinate)

/-- **The clock domain along an O-deletion.** The projected source domain has
at most the volume of the projected target domain, times the deleted atom's
window when its clock is retained. -/
theorem volume_projectedDomain_le (width : PositiveLayerWidth) (omitted : Finset source.incidence.Atom) :
    volume (ActualProjectedClockDomain.projectedDomain source.layers width omitted) ≤
      volume (ActualProjectedClockDomain.projectedDomain target.layers width
          (omittedTransport deletion omitted)) *
        ENNReal.ofReal (width.1 : ℝ) ^ Fintype.card (SiteCoordinate deletion omitted) := by
  let level : ℝ := ((source.layers.atomLayer deletion.site.atom).1 : ℝ)
  let window : Set ℝ := Set.Ioo ((level - 1) * (width.1 : ℝ)) (level * (width.1 : ℝ))
  let box : Set (SiteCoordinate deletion omitted → ℝ) := Set.univ.pi fun _ => window
  have inside : ActualProjectedClockDomain.projectedDomain source.layers width omitted ⊆
      coordinateMeasurableEquiv deletion omitted ⁻¹'
        (ActualProjectedClockDomain.projectedDomain target.layers width (omittedTransport deletion omitted) ×ˢ
          box) := by
    intro values member
    obtain ⟨times, windows, parents, restriction⟩ :=
      ActualProjectedClockDomain.mem_projectedDomain_iff.mp member
    simp only [Set.mem_preimage, coordinateMeasurableEquiv_apply, Set.mem_prod]
    constructor
    · apply ActualProjectedClockDomain.mem_projectedDomain_iff.mpr
      refine ⟨deletion.definition73RealAtomTimesTransport times, ?_, ?_, ?_⟩
      · intro atom
        have level : (target.layers.atomLayer atom).1 =
            (source.layers.atomLayer (deletion.atomEquiv.symm atom).1).1 := by
          have map := deletion.atomLayer_map (deletion.atomEquiv.symm atom)
          rw [Equiv.apply_symm_apply] at map
          rw [map, AtomLayer.val_cast]
        rw [level]
        exact windows (deletion.atomEquiv.symm atom).1
      · exact deletion.strictParentOrder_atomEquiv_symm times parents
      · intro coordinate
        change times (deletion.atomEquiv.symm coordinate.1).1 =
          values ((coordinateEquiv deletion omitted).symm (Sum.inl coordinate))
        exact restriction ((coordinateEquiv deletion omitted).symm (Sum.inl coordinate))
    · intro site _
      change values ((coordinateEquiv deletion omitted).symm (Sum.inr site)) ∈ window
      change values site.1 ∈ window
      rw [← restriction site.1, site.2]
      exact windows deletion.site.atom
  have preserving := measurePreserving_coordinateMeasurableEquiv deletion omitted
  calc
    _ ≤ volume (coordinateMeasurableEquiv deletion omitted ⁻¹'
          (ActualProjectedClockDomain.projectedDomain target.layers width (omittedTransport deletion omitted) ×ˢ
            box)) := measure_mono inside
    _ = volume (ActualProjectedClockDomain.projectedDomain target.layers width (omittedTransport deletion omitted) ×ˢ
          box) := preserving.measure_preimage_equiv _
    _ = volume (ActualProjectedClockDomain.projectedDomain target.layers width (omittedTransport deletion omitted)) *
          volume box := by
      rw [Measure.volume_eq_prod, Measure.prod_prod]
    _ = _ := by
      congr 1
      rw [volume_pi, Measure.pi_pi, Finset.prod_const, Finset.card_univ, Real.volume_Ioo]
      congr 2
      ring

/-- The omitted target clocks are the omitted source clocks other than the
deleted atom's. -/
theorem card_omittedTransport_add (omitted : Finset source.incidence.Atom) :
    (omittedTransport deletion omitted).card + (if deletion.site.atom ∈ omitted then 1 else 0) =
      omitted.card := by
  have erased : (omittedTransport deletion omitted).card = (omitted.erase deletion.site.atom).card := by
    apply Finset.card_bij (fun atom _ => (deletion.atomEquiv.symm atom).1)
    · intro atom member
      rw [mem_omittedTransport] at member
      exact Finset.mem_erase.mpr ⟨(deletion.atomEquiv.symm atom).2, member⟩
    · intro first _ second _ same
      exact deletion.atomEquiv.symm.injective (Subtype.ext same)
    · intro atom member
      obtain ⟨notSite, inOmitted⟩ := Finset.mem_erase.mp member
      refine ⟨deletion.atomEquiv ⟨atom, notSite⟩, ?_, ?_⟩
      · rw [mem_omittedTransport, Equiv.symm_apply_apply]
        exact inOmitted
      · rw [Equiv.symm_apply_apply]
  rw [erased]
  by_cases site : deletion.site.atom ∈ omitted
  · rw [ite_eq_left site]
    exact Finset.card_erase_add_one site
  · rw [ite_eq_right site, Finset.erase_eq_of_notMem site, Nat.add_zero]

/-- The deleted atom contributes a coordinate exactly when its clock is retained. -/
theorem card_siteCoordinate (omitted : Finset source.incidence.Atom) :
    Fintype.card (SiteCoordinate deletion omitted) = if deletion.site.atom ∈ omitted then 0 else 1 := by
  by_cases site : deletion.site.atom ∈ omitted
  · rw [ite_eq_left site, Fintype.card_eq_zero_iff]
    refine ⟨fun coordinate => ?_⟩
    have retained := source_not_omitted coordinate.1
    rw [coordinate.2] at retained
    exact retained site
  · rw [ite_eq_right site, Fintype.card_eq_one_iff]
    have member : deletion.site.atom ∈ (Finset.univ : Finset source.incidence.Atom) \ omitted := by
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and]
      exact site
    refine ⟨⟨⟨deletion.site.atom, member⟩, rfl⟩, fun coordinate => ?_⟩
    apply Subtype.ext
    apply Subtype.ext
    exact coordinate.2

end Clock

/-! ## The prefactor of a `T^err` representative -/

/-- **The Proposition 9.8 prefactor of a `T^err` representative**, transported
from its exact `T` source along the O-deletion of its generation, at every width
`w` with `L w ≤ T` (in use, `w = T / L`). -/
theorem section14_error_clock_prefactor {p : MoleculeData.Definition320TParameters} {M : LabeledMolecule}
    (generation : ExactDefinition320TErrorGeneration p M)
    (presentations : M.data.incidence.Definition73AtomBranchPresentationFamily)
    {beta T : ℝ} (betaPositive : 0 < beta) (betaUpper : beta ≤ 100000 * (p.L : ℝ))
    (width : PositiveLayerWidth) (timeBudget : (p.L : ℝ) * (width.1 : ℝ) ≤ T) :
    Section14ClockPrefactor M presentations p.L p.recollisionCap beta T width := by
  intro speed speedNonneg
  let S := generation.source
  let deletion : ODeletion M.data S.data := generation.created.creation
  let sourcePresentations : S.data.incidence.Definition73AtomBranchPresentationFamily := fun atom =>
    RawIncidence.Definition73AtomBranchPresentation.ofBottomPortPair S.wellFormed.linePathWellFormed
      (S.data.incidence.bottomPortPair S.wellFormed.atomsHaveTwoBottomPorts atom)
  obtain ⟨B, oneB, velocityS, clockS⟩ := section14_exactT_subleading_velocity_clock p S
    generation.source_isExactT sourcePresentations width betaPositive betaUpper timeBudget speed speedNonneg
  have speedOne : 1 ≤ 1 + 2 * speed := by linarith
  refine ⟨B * (1 + 2 * speed), one_le_mul_of_one_le_of_one_le oneB speedOne, ?_, ?_⟩
  · intro d velocity speedBound energy pass
    exact velocity_product_transport deletion M.wellFormed.linePathWellFormed presentations
      sourcePresentations (fun d' velocity' => velocityS d' velocity') d velocity speedBound energy pass
  · intro scale K scaleOne kNonneg atomBound inverseWidth omitted
    -- the counts
    have atoms : M.data.incidence.atomCount = S.data.incidence.atomCount + 1 :=
      HardSphere.Section14TErrorCounting.generation_atomCount generation
    have rhoCount : M.definition71Rho = S.definition71Rho + 1 :=
      HardSphere.Section14TErrorCounting.generation_definition71Rho generation
    have sourceAtomBound : (S.data.incidence.atomCount : ℝ) ≤ scale ^ K := by
      refine le_trans ?_ atomBound
      rw [atoms]; push_cast; linarith
    let omittedS := omittedTransport deletion omitted
    have sourceClock := clockS scale K scaleOne kNonneg sourceAtomBound inverseWidth omittedS
    have volume := volume_projectedDomain_le deletion width omitted
    have cardAdd := card_omittedTransport_add deletion omitted
    have cardSite := card_siteCoordinate deletion omitted
    -- the numbers
    let c := 4 + ActualAncestorWeightSummability.ancestorWeightConstant
    let A := c * (1 + 8 * (p.recollisionCap : ℝ))
    let E := Real.exp (32 * A ^ 3)
    let Z := Real.exp (64 * A ^ 3) * c * Real.sqrt (100000 * T / beta) * Real.sqrt (width.1 : ℝ)
    have cOne : 1 ≤ c := by
      dsimp only [c]
      linarith [ActualAncestorWeightSummability.ancestorWeightConstant_nonneg]
    have AOne : 0 ≤ A := by
      dsimp only [A]
      have : (0 : ℝ) ≤ p.recollisionCap := Nat.cast_nonneg _
      nlinarith
    have EOne : 1 ≤ E := Real.one_le_exp (by positivity)
    have widthPositive : (0 : ℝ) < width.1 := width.2
    have layersPositive : (0 : ℝ) < p.L := by exact_mod_cast lt_of_lt_of_le p.ell_positive p.ell_le_L
    have rootBound : Real.sqrt (width.1 : ℝ) ≤ Real.sqrt (100000 * T / beta) := by
      apply Real.sqrt_le_sqrt
      rw [le_div_iff₀ betaPositive]
      have widthT : (width.1 : ℝ) ≤ T / p.L := by
        rw [le_div_iff₀ layersPositive]; linarith
      calc (width.1 : ℝ) * beta ≤ (width.1 : ℝ) * (100000 * p.L) :=
            mul_le_mul_of_nonneg_left betaUpper widthPositive.le
        _ = 100000 * ((p.L : ℝ) * (width.1 : ℝ)) := by ring
        _ ≤ 100000 * T := by linarith
    have prefactorOne : 1 ≤ Real.exp (64 * A ^ 3) * c :=
      one_le_mul_of_one_le_of_one_le (Real.one_le_exp (by positivity)) cOne
    have widthZ : (width.1 : ℝ) ≤ Z := by
      have product : (width.1 : ℝ) = Real.sqrt (width.1 : ℝ) * Real.sqrt (width.1 : ℝ) :=
        (Real.mul_self_sqrt widthPositive.le).symm
      dsimp only [Z]
      calc (width.1 : ℝ) = 1 * Real.sqrt (width.1 : ℝ) * Real.sqrt (width.1 : ℝ) := by rw [one_mul, ← product]
        _ ≤ _ := by
          gcongr
    have zScale : 1 ≤ Z * scale := by
      have inverse : (width.1 : ℝ)⁻¹ * (width.1 : ℝ) = 1 := inv_mul_cancel₀ widthPositive.ne'
      calc (1 : ℝ) = (width.1 : ℝ) * (width.1 : ℝ)⁻¹ := (mul_inv_cancel₀ widthPositive.ne').symm
        _ ≤ Z * scale := mul_le_mul widthZ inverseWidth (inv_nonneg.mpr widthPositive.le)
          (widthPositive.le.trans widthZ)
    have scalePositive : 0 < scale := lt_of_lt_of_le one_pos scaleOne
    have ZNonneg : 0 ≤ Z := widthPositive.le.trans widthZ
    -- the source right side
    let sourceSide := (1 + 2 * speed) ^ S.definition71Rho * E ^ S.definition71Rho *
      Z ^ S.data.incidence.atomCount * scale ^ ((K + 1) * (omittedS.card : ℝ))
    let targetSide := (1 + 2 * speed) ^ M.definition71Rho * E ^ M.definition71Rho *
      Z ^ M.data.incidence.atomCount * scale ^ ((K + 1) * (omitted.card : ℝ))
    have sourceNonneg : 0 ≤ sourceSide := by positivity
    have sideRatio : (1 + 2 * speed) * (width.1 : ℝ) ^ Fintype.card (SiteCoordinate deletion omitted) *
        sourceSide ≤ targetSide := by
      have powers : targetSide = sourceSide * ((1 + 2 * speed) * E * Z) *
          scale ^ ((K + 1) * ((omitted.card : ℝ) - (omittedS.card : ℝ))) := by
        dsimp only [targetSide, sourceSide]
        rw [rhoCount, atoms, pow_succ, pow_succ, pow_succ]
        have split : scale ^ ((K + 1) * (omitted.card : ℝ)) =
            scale ^ ((K + 1) * (omittedS.card : ℝ)) *
              scale ^ ((K + 1) * ((omitted.card : ℝ) - (omittedS.card : ℝ))) := by
          rw [← Real.rpow_add scalePositive]
          ring_nf
        rw [split]
        ring
      rw [powers]
      by_cases site : deletion.site.atom ∈ omitted
      · rw [ite_eq_left site] at cardAdd cardSite
        rw [cardSite, pow_zero, mul_one]
        have difference : (omitted.card : ℝ) - (omittedS.card : ℝ) = 1 := by
          rw [← cardAdd]; push_cast; ring
        rw [difference, mul_one]
        have scalePower : scale ≤ scale ^ (K + 1) := by
          calc scale = scale ^ (1 : ℝ) := (Real.rpow_one scale).symm
            _ ≤ scale ^ (K + 1) := Real.rpow_le_rpow_of_exponent_le scaleOne (by linarith)
        have ZOne : 1 ≤ E * Z * scale ^ (K + 1) := by
          calc (1 : ℝ) ≤ Z * scale := zScale
            _ ≤ E * Z * scale ^ (K + 1) := by
              have : Z * scale ≤ Z * scale ^ (K + 1) := mul_le_mul_of_nonneg_left scalePower ZNonneg
              nlinarith
        have speedNonneg' : 0 ≤ 1 + 2 * speed := by linarith
        calc (1 + 2 * speed) * sourceSide = (1 + 2 * speed) * sourceSide * 1 := by ring
          _ ≤ (1 + 2 * speed) * sourceSide * (E * Z * scale ^ (K + 1)) :=
            mul_le_mul_of_nonneg_left ZOne (mul_nonneg speedNonneg' sourceNonneg)
          _ = _ := by ring
      · rw [ite_eq_right site] at cardAdd cardSite
        rw [cardSite, pow_one]
        have difference : (omitted.card : ℝ) - (omittedS.card : ℝ) = 0 := by
          rw [← cardAdd]; push_cast; ring
        rw [difference, mul_zero, Real.rpow_zero, mul_one]
        have speedNonneg' : 0 ≤ 1 + 2 * speed := by linarith
        have widthEZ : (width.1 : ℝ) ≤ E * Z := by nlinarith
        calc (1 + 2 * speed) * (width.1 : ℝ) * sourceSide ≤ (1 + 2 * speed) * (E * Z) * sourceSide := by
              apply mul_le_mul_of_nonneg_right _ sourceNonneg
              exact mul_le_mul_of_nonneg_left widthEZ speedNonneg'
          _ = _ := by ring
    -- the ENNReal assembly
    have sourceClock' : ENNReal.ofReal B * MeasureTheory.volume
        (ActualProjectedClockDomain.projectedDomain S.data.layers width omittedS) ≤ ENNReal.ofReal sourceSide := by
      simpa only [sourceSide, E, Z, A, c] using sourceClock
    calc ENNReal.ofReal (B * (1 + 2 * speed)) *
          MeasureTheory.volume (ActualProjectedClockDomain.projectedDomain M.data.layers width omitted)
        ≤ ENNReal.ofReal (B * (1 + 2 * speed)) *
          (MeasureTheory.volume (ActualProjectedClockDomain.projectedDomain S.data.layers width omittedS) *
            ENNReal.ofReal (width.1 : ℝ) ^ Fintype.card (SiteCoordinate deletion omitted)) :=
          mul_le_mul_right volume _
      _ = ENNReal.ofReal ((1 + 2 * speed) * (width.1 : ℝ) ^ Fintype.card (SiteCoordinate deletion omitted)) *
          (ENNReal.ofReal B *
            MeasureTheory.volume (ActualProjectedClockDomain.projectedDomain S.data.layers width omittedS)) := by
        rw [ENNReal.ofReal_mul (by linarith), ENNReal.ofReal_mul (by linarith),
          ENNReal.ofReal_pow widthPositive.le]
        ring
      _ ≤ ENNReal.ofReal ((1 + 2 * speed) * (width.1 : ℝ) ^ Fintype.card (SiteCoordinate deletion omitted)) *
          ENNReal.ofReal sourceSide := mul_le_mul_right sourceClock' _
      _ = ENNReal.ofReal ((1 + 2 * speed) * (width.1 : ℝ) ^ Fintype.card (SiteCoordinate deletion omitted) *
          sourceSide) :=
        (ENNReal.ofReal_mul (by positivity)).symm
      _ ≤ ENNReal.ofReal targetSide := ENNReal.ofReal_le_ofReal sideRatio
      _ = _ := by
        dsimp only [targetSide, E, Z, A, c]

end

end Boltzmann.Estimates.Section14TErrorZeroClassRateClock
