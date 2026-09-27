# Explanation batch 515: an S3 line through Y has a counted lower neighbour

Given an original S3 line and an actual Y atom on it in the selected closed band, its Y component has a concrete original bond to a lower component satisfying the at-least-two boundary-bond test of G. The output includes the original component, original bond, Y parent, lower-component child and printed line attachment.

Assuming no such neighbour exists makes every attached original lower component have at most one boundary bond to upper-thin union strict-middle. Batches 513–514 then make the Y component plus those whole lower components a forest closed in the selected band. Actual line convexity puts the S3 component in this union. This contradicts the cycle alternative. In the other-line alternative, batch 510 locates the partner in the upper-or-middle target, and batch 514 returns it to the same Y component, contradicting its derived unique crossing line.

No good-component certificate, selected path, boundary-count estimate or final lower membership is assumed. This proves existence of a good choice; it does not identify that choice with earlier arbitrary 505/507/508 families. Whole (12.11) and general original (13.13) remain open.

Strict target and isolated public audit pass pinned Lean 4.32.1, trust=0, warnings as errors, autoImplicit=false and default budgets. Public axioms are only propext, Classical.choice and Quot.sound.
