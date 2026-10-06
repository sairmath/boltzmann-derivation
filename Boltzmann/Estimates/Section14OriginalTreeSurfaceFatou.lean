module

public import Boltzmann.Molecule.Section14OriginalTreeSurfaceLimit
public import Boltzmann.Estimates.Section14OriginalTreeSurfaceIntegral

/-!
# Proposition 14.4: the original zero-radius source from positive radii

Spatial continuity and the exact finite-tree displacement estimate give
pointwise convergence of the original input factors. Velocities, clocks,
and the finite flux stay fixed. Fatou's lemma is applied to the existing
finite product of native angular measures and the proven positive-radius
retained-source identity; no replacement kernel is introduced.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.LabeledMolecule
open Classical MeasureTheory RetainedFixedTopDisintegration RegularJointBackwardAssembly
open scoped ENNReal BigOperators Topology
noncomputable section

private theorem terminal_bottom {N : RawIncidence} {d : ℕ}
    (schedule : N.Definition73AtomLinearization) (path : N.LinePathWellFormed)
    (presentations : N.Definition73AtomBranchPresentationFamily)
    (history : Definition73GrowingHistoryPrefix d N N.atomCount) (edge : N.BottomEnd) :
    (terminalStateMeasurableEquiv schedule path presentations history).1 edge.1 = history.1 edge := by
  have read := congrArg Prod.fst
    (definition73AtomOutputHistoryMeasurableEquiv_symm_coordinates path presentations
      (schedule.definition73GrowingHistoryTerminalMeasurableEquiv.symm history))
  exact congrFun read edge

variable (M : LabeledMolecule)
  (uniqueRoot : MoleculeData.HasUniqueRootLabeledOne M)
  (connected : ∀ line : M.data.incidence.Line,
    HardSphere.definition57ExactComponentOfLine M (M.section14RootLine uniqueRoot) =
      HardSphere.definition57ExactComponentOfLine M line)
  (hasAtom : Nonempty M.data.incidence.Atom)
  (allDescendants : M.data.incidence.descendantsOf
    (M.section14RootAtom uniqueRoot connected hasAtom) = Finset.univ)
  (rhoZero : M.data.incidence.recollisionNumber M.wellFormed.bondOrientation Finset.univ = 0)
  (schedule : (M.section14RootBoundary uniqueRoot connected hasAtom).data.incidence.Definition73AtomLinearization)
  (presentations : (M.section14RootBoundary uniqueRoot connected hasAtom).data.incidence.Definition73AtomBranchPresentationFamily)

variable {d : ℕ}

local notation "B" => (M.section14RootBoundary uniqueRoot connected hasAtom)
local notation "State" => Definition73AllEdgeRealAssociatedVariables d M.data.incidence
local notation "Parameters" => ℝ × (HardSphere.CollisionNormal d × Velocity d)
local notation "angularVolume" => Measure.prod (volume : Measure ℝ)
  (Measure.prod (HardSphere.collisionSphereMeasure d) (volume : Measure (Velocity d)))

private theorem surface_flux_finite (epsilon : ℝ) (count : ℕ)
    (bound : count ≤ M.data.incidence.atomCount)
    (base : Definition73LinePhaseConfiguration d M.data.incidence) (parameters : Fin count → Parameters) :
    (M.section14OriginalTreeSurfaceRealization uniqueRoot connected hasAtom allDescendants rhoZero
      schedule presentations epsilon count bound base parameters).2 ≠ ⊤ := by
  induction count generalizing base with
  | zero => exact ENNReal.one_ne_top
  | succ count ih =>
      dsimp only [section14OriginalTreeSurfaceRealization]
      apply ENNReal.mul_ne_top
      · exact ENNReal.ofReal_ne_top
      · exact ih _ _ _

/-- Fatou on the ORIGINAL angular source compares the zero-radius input
product with the actual positive-radius retained integrals at every root.
The inputs need only be measurable with continuous spatial slices; neither
an integral limit nor a zero-radius estimate is supplied as a hypothesis. -/
theorem section14_originalTree_zero_input_le_retained_liminf
    (hd : 0 < d) (z : PhasePoint d)
    (D : Set (Definition73RealAtomTimes (B).data.incidence)) (hD : MeasurableSet D)
    (h : (B).data.incidence.BottomEnd → PhasePoint d → ℝ)
    (measurable : ∀ edge, Measurable (h edge))
    (spatial : ∀ edge velocity, Continuous (fun position : Position d => h edge (position, velocity)))
    (epsilon : ℕ → ℝ) (positive : ∀ index, 0 < epsilon index)
    (vanishes : Filter.Tendsto epsilon Filter.atTop (nhds 0)) :
    (∫⁻ parameters : Fin M.data.incidence.atomCount → Parameters,
      let realized := M.section14OriginalTreeSurfaceRealization uniqueRoot connected hasAtom allDescendants rhoZero
        schedule presentations 0 M.data.incidence.atomCount le_rfl (fun _ => z) parameters
      realized.2 * (if section14SignedAngularAtomTimes schedule (fun index => (parameters index).1) ∈ D then
        ∏ edge, ENNReal.ofReal |h edge (realized.1.2.1 edge)| else 0)
      ∂Measure.pi (fun _ : Fin M.data.incidence.atomCount => angularVolume)) ≤
      Filter.liminf (fun index : ℕ =>
        ENNReal.ofReal (definition73AssociatedEpsilonFactor d (B).data.incidence (epsilon index)) *
          ∫⁻ state : State, (if state.2 ∈ D then ∏ edge, ENNReal.ofReal |h edge (state.1 edge.1)| else 0)
            ∂retainedFixedTopKernel schedule (B).wellFormed.linePathWellFormed presentations (epsilon index) (fun _ => z))
        Filter.atTop := by
  let realized := fun diameter : ℝ => fun parameters : Fin M.data.incidence.atomCount → Parameters =>
    M.section14OriginalTreeSurfaceRealization uniqueRoot connected hasAtom allDescendants rhoZero
      schedule presentations diameter M.data.incidence.atomCount le_rfl (fun _ => z) parameters
  let F := fun diameter : ℝ => fun parameters : Fin M.data.incidence.atomCount → Parameters =>
    (realized diameter parameters).2 *
      (if section14SignedAngularAtomTimes schedule (fun index => (parameters index).1) ∈ D then
        ∏ edge, ENNReal.ofReal |h edge ((realized diameter parameters).1.2.1 edge)| else 0)
  have hrealized (diameter : ℝ) : Measurable (realized diameter) :=
    (M.measurable_section14OriginalTreeSurfaceRealization uniqueRoot connected hasAtom allDescendants rhoZero
      schedule presentations diameter M.data.incidence.atomCount le_rfl).comp
      (f := fun parameters : Fin M.data.incidence.atomCount → Parameters => ((fun _ => z), parameters))
      (measurable_const.prodMk measurable_id)
  have region : MeasurableSet {parameters : Fin M.data.incidence.atomCount → Parameters |
      section14SignedAngularAtomTimes schedule (fun index => (parameters index).1) ∈ D} :=
    hD.preimage ((measurePreserving_section14SignedAngularAtomTimes schedule).measurable.comp
      (show Measurable (fun parameters : Fin M.data.incidence.atomCount → Parameters => fun index => (parameters index).1) by fun_prop))
  have hF (diameter : ℝ) : Measurable (F diameter) := by
    apply (hrealized diameter).snd.mul
    apply Measurable.ite region
    · apply Finset.measurable_prod
      intro edge _
      exact (measurable edge).abs.ennreal_ofReal.comp
        (f := fun parameters : Fin M.data.incidence.atomCount → Parameters => (realized diameter parameters).1.2.1 edge)
        ((measurable_pi_apply edge).comp (hrealized diameter).fst.snd.fst)
    · exact measurable_const
  have pointwise (parameters : Fin M.data.incidence.atomCount → Parameters) :
      Filter.Tendsto (fun diameter : ℝ => F diameter parameters) (nhds 0) (nhds (F 0 parameters)) := by
    have product := M.section14OriginalTreeSurfaceRealization_inputProduct_limit uniqueRoot connected hasAtom allDescendants rhoZero
      schedule presentations M.data.incidence.atomCount le_rfl (fun _ => z) parameters h spatial
    have flux (diameter : ℝ) : (realized diameter parameters).2 = (realized 0 parameters).2 :=
      (M.section14OriginalTreeSurfaceRealization_velocity_clock_flux uniqueRoot connected hasAtom allDescendants rhoZero
        schedule presentations diameter 0 M.data.incidence.atomCount le_rfl (fun _ => z) (fun _ => z) (fun _ => rfl) parameters).2.2.2
    dsimp only [F]
    simp_rw [flux]
    by_cases member : section14SignedAngularAtomTimes schedule (fun index => (parameters index).1) ∈ D
    · simp only [ite_eq_left member]
      exact ENNReal.Tendsto.const_mul product (Or.inr (M.surface_flux_finite uniqueRoot connected hasAtom allDescendants rhoZero
        schedule presentations 0 M.data.incidence.atomCount le_rfl (fun _ => z) parameters))
    · simp only [ite_eq_right member, mul_zero]
      exact tendsto_const_nhds
  let Q := fun state : State => ∏ edge : (B).data.incidence.BottomEnd, ENNReal.ofReal |h edge (state.1 edge.1)|
  have hQ : Measurable Q := by
    apply Finset.measurable_prod
    intro edge _
    exact (measurable edge).abs.ennreal_ofReal.comp (by fun_prop)
  have source (index : ℕ) :
      ENNReal.ofReal (definition73AssociatedEpsilonFactor d (B).data.incidence (epsilon index)) *
        (∫⁻ state : State, (if state.2 ∈ D then Q state else 0)
          ∂retainedFixedTopKernel schedule (B).wellFormed.linePathWellFormed presentations (epsilon index) (fun _ => z)) =
      ∫⁻ parameters, F (epsilon index) parameters ∂Measure.pi (fun _ : Fin M.data.incidence.atomCount => angularVolume) := by
    refine (M.section14_lintegral_originalTree_normalized_surface uniqueRoot connected hasAtom allDescendants rhoZero
      schedule presentations hd (positive index) z D hD hQ).trans ?_
    apply lintegral_congr
    intro parameters
    dsimp only [F, realized, Q]
    simp only [terminal_bottom]
  calc
    _ = ∫⁻ parameters, Filter.liminf (fun index : ℕ => F (epsilon index) parameters) Filter.atTop
        ∂Measure.pi (fun _ : Fin M.data.incidence.atomCount => angularVolume) :=
      lintegral_congr (fun parameters => ((pointwise parameters).comp vanishes).liminf_eq.symm)
    _ ≤ Filter.liminf (fun index : ℕ => ∫⁻ parameters, F (epsilon index) parameters
        ∂Measure.pi (fun _ : Fin M.data.incidence.atomCount => angularVolume)) Filter.atTop :=
      lintegral_liminf_le (fun index => hF (epsilon index))
    _ = _ := congrArg (fun values : ℕ → ℝ≥0∞ => Filter.liminf values Filter.atTop)
      (funext (fun index => (source index).symm))

end
end Boltzmann.Molecule.LabeledMolecule
