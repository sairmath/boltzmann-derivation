# C806: actual P9.9 O-source velocity support and angular consumer

Status: production and receipt QA passed; unchanged final gate and push pending.

Production41560 REAPED actual0: build75.23s /
all6 actual-path strict111.828s,
4 sources plus umbrella and complete35837-declaration audit, threads2/sourcejobs2.
ROOT and independent production receipt QA PASS. Exact production tree
50c2810b4ea51acbe29073d2ca979a970de14272; strict-results SHA256
c44e50035304a6379bc1dedf9eb3a395464dd9bbe38187e2472d94ccbd0117f3.
Unchanged stable-index final verification and C806 commit/push remain pending.


## Paper step and actual downstream calls

Locked paper pp87-90 and94-95, equations(9.65)-(9.76), Proposition9.9.
The paper restricts the actual selected velocity integral to Y; it does
not condition the original source on a fixed-normal event. The latter
can be a null slice and is not used. The existing contraction and Y-volume
estimates are reused, not rebuilt.

ActualOverlapVelocitySupport.exists_scheduledSource_velocity_image consumes
ActualOverlapVelocityImage.exists_overlap_selected_velocity_image on the
OWN scheduled regular joint source. Its original overlap and selected
copy premises follow from actual source/terminal regular contact, with
the SAME chosen presentation supplied by presentation invariance. Selected
C branches are excluded only in the explicitly all-selected-O scope.
The original all-edge Q retains every fixed phase and signed clock;
its nonzero support has the paper's original-end and bad-edge cutoffs.
The measurable actual selected-F indicator preserves its source integral.

SingletonVelocityCoordinates uses the SAME finite output name to build
a genuine linear isometry equivalence with Velocity d, preserving volume
with scalar one, including d=0. It does not project a multi-component Y
onto individual velocities and retain a false joint-volume bound.

ActualAngularVelocityRestriction moves the source's selected-F support
through the genuine anchored O angular observation identity. The selected
free edge is slot1 on its actual fixed side; BOTH incoming/outgoing pairs
equal the angular pair, so the support becomes a literal restriction of
the partner velocity. The original epsilon^(d-1), sphere measure, signed
clock, backward-prefix kernel and entire future kernel remain unchanged.

ActualSingletonOAngularImage consumes ALL of those producers. Its unit
reference normal is constructed internally for positive dimension and
used only to choose Y: the selected O equations do not depend on the
subsequently integrated angular normal. Thus no measurable selection of
an omega-indexed Y, source identity, regularity, phase-copy, coordinate
volume or angular-support premise is left in this actual singleton call.
The output native velocity set is chosen before the source test Q.

## Node labels and honest residuals

- LOCAL PROVED: all-selected-O actual-source Y support and indicator integral.
- LOCAL PROVED: SINGLE selected O actual angular velocity-domain restriction
  with the original quantitative Y-volume bound and full coupled rest.
- ORIGINAL INPUTS: actual CutTree and whole-three selected shape, explicit
  O branch, elementary-or-empty other components, d>0/epsilon>0 for the
  angular law, existing large-L/radius hypotheses, measurable Q and its
  original velocity cutoffs. Empty unselected components remain included.
- INTERNAL OPEN: mixed-C selected equations at their actual angular fibers,
  simultaneous multi-piece angular assembly, projected-clock and supremum
  estimate of full(9.74), native mixed-fixed cut composition/P8.18/P6.2.
  Theorem1 is not closed. Only agreed Alexander/BFK certificates external.

C2107/C2109 coupled-cut attempts identified the missing full native
composition's ORIGINAL-bottom restricted-volume law. They produced no
new theorem and are not counted as progress. Existing clock exchange,
component-word exchange, common-profile limit/Riesz realization and
actual retained-O recovery are reused. C2111's only-last-O geometry is
a possible narrower route, not an assumed extension of allC results.

## Exact source and verification inventory

- `Boltzmann/Estimates/ActualOverlapVelocitySupport.lean`: 4 public, 1 private; scratch strict0/15.797s (`tmp/c806-overlap-velocity-support-r2/results.json`).
  - `Boltzmann.Molecule.ActualOverlapVelocitySupport.selectedFVelocity`
  - `Boltzmann.Molecule.ActualOverlapVelocitySupport.selectedFVelocity_eq_terminal`
  - `Boltzmann.Molecule.ActualOverlapVelocitySupport.measurable_selectedFVelocity`
  - `Boltzmann.Molecule.ActualOverlapVelocitySupport.exists_scheduledSource_velocity_image`
- `Boltzmann/Estimates/SingletonVelocityCoordinates.lean`: 5 public, 1 private; scratch strict0/15.816s (`tmp/c806-singleton-velocity-coordinates-r1/results.json`).
  - `Boltzmann.Molecule.SingletonVelocityCoordinates.singletonVelocityEquiv`
  - `Boltzmann.Molecule.SingletonVelocityCoordinates.singletonVelocityEquiv_apply`
  - `Boltzmann.Molecule.SingletonVelocityCoordinates.measurable_singletonVelocityCoordinates`
  - `Boltzmann.Molecule.SingletonVelocityCoordinates.measurePreserving_singletonVelocityCoordinates`
  - `Boltzmann.Molecule.SingletonVelocityCoordinates.measurableSet_and_volume_singletonVelocity_preimage`
- `Boltzmann/Molecule/ActualAngularVelocityRestriction.lean`: 1 public, 0 private; scratch strict0/17.92s (`tmp/c806-angular-restriction-r3/results.json`).
  - `Boltzmann.Molecule.ActualAngularVelocityRestriction.exists_angular_partner_restriction`
- `Boltzmann/Estimates/ActualSingletonOAngularImage.lean`: 1 public, 1 private; scratch strict0/15.081s (`tmp/c806-singleton-angular-image-r1/results.json`).
  - `Boltzmann.Molecule.ActualSingletonOAngularImage.exists_singleton_O_angular_image`

Public declarations are registered exactly once, private helpers excluded. Failed scratch receipts remain. Default budgets, original definitions and unchanged scripts/verify.sh are preserved. Actual production-path checks and the stable intended-index full gate precede any commit/push.
