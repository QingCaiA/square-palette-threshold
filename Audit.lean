import Sharp
import Lean

open Lean
set_option pp.funBinderTypes true

-- Base.lean
#print Sharp.Proper
#print Sharp.Safe
#print Sharp.Simple
#print Sharp.Free
#print Sharp.AtMost
#print Sharp.Degree
#print Sharp.Index
#print Sharp.Forces
#print Sharp.Edge
#check Sharp.rev
#print axioms Sharp.rev
#check Sharp.ir
#print axioms Sharp.ir

-- Cap.lean
#check Sharp.cap
#print axioms Sharp.cap

-- Comparison.lean
#print Sharp.Old.adj
#check Sharp.Old.five
#print axioms Sharp.Old.five

-- Force.lean
#check Sharp.cell_relations
#print axioms Sharp.cell_relations
#check Sharp.force
#print axioms Sharp.force
#check Sharp.sorted_edges
#print axioms Sharp.sorted_edges
#check Sharp.six
#print axioms Sharp.six

-- Frame.lean
#print Sharp.loc
#print Sharp.G
#check Sharp.cell
#print axioms Sharp.cell
#check Sharp.meet
#print axioms Sharp.meet
#check Sharp.loc_inj
#print axioms Sharp.loc_inj
#check Sharp.symmG
#print axioms Sharp.symmG
#check Sharp.graph
#print axioms Sharp.graph
#print Sharp.store
#check Sharp.finite_graph
#print axioms Sharp.finite_graph

-- Glue.lean
#print Sharp.ink
#print Sharp.Scheme
#print Sharp.Matches
#check Sharp.glue
#print axioms Sharp.glue
#check Sharp.avoid
#print axioms Sharp.avoid

-- Interpolate.lean
#print Sharp.Exact
#check Sharp.interpolate
#print axioms Sharp.interpolate

-- Lift.lean
#check Sharp.Lift.project
#print axioms Sharp.Lift.project
#check Sharp.Lift.forced
#print axioms Sharp.Lift.forced
#check Sharp.Lift.feasible
#print axioms Sharp.Lift.feasible
#check Sharp.Lift.transfer
#print axioms Sharp.Lift.transfer

-- LiftColour.lean
#print Sharp.Lift.ink
#check Sharp.Lift.on_root
#print axioms Sharp.Lift.on_root
#check Sharp.Lift.ink_proper
#print axioms Sharp.Lift.ink_proper
#check Sharp.Lift.unrestricted
#print axioms Sharp.Lift.unrestricted
#print Sharp.Lift.bound
#check Sharp.Lift.extend
#print axioms Sharp.Lift.extend
#check Sharp.Lift.palette_bound
#print axioms Sharp.Lift.palette_bound
#check Sharp.Lift.parameters
#print axioms Sharp.Lift.parameters

-- LiftExact.lean
#print Sharp.Lift.ExactOf
#check Sharp.Lift.exact_lift
#print axioms Sharp.Lift.exact_lift

-- LiftExactCount.lean
#print Sharp.Lift.words
#check Sharp.Lift.word_iff
#print axioms Sharp.Lift.word_iff
#check Sharp.Lift.words_card
#print axioms Sharp.Lift.words_card
#print Sharp.Lift.added
#print Sharp.Lift.newEdges
#check Sharp.Lift.added_card
#print axioms Sharp.Lift.added_card
#check Sharp.Lift.added_iff
#print axioms Sharp.Lift.added_iff

-- LiftExactInterval.lean
#check Sharp.Lift.lift_interval
#print axioms Sharp.Lift.lift_interval
#check Sharp.Lift.lift_no_gap
#print axioms Sharp.Lift.lift_no_gap

-- LiftTarget.lean
#print Sharp.Lift.ring
#print Sharp.Lift.attach
#print Sharp.Lift.Sprout
#print Sharp.Lift.colours
#print Sharp.Lift.CopyOn
#print Sharp.Lift.Rainbow
#print Sharp.Lift.FreeOf
#print Sharp.Lift.ForcesOf
#check Sharp.Lift.size
#print axioms Sharp.Lift.size
#check Sharp.Lift.incident
#print axioms Sharp.Lift.incident
#check Sharp.Lift.restrict_leaf
#print axioms Sharp.Lift.restrict_leaf
#check Sharp.Lift.safe_avoids
#print axioms Sharp.Lift.safe_avoids
#check Sharp.Lift.ring_copy
#print axioms Sharp.Lift.ring_copy
#check Sharp.Lift.retract
#print axioms Sharp.Lift.retract

-- LiftTree.lean
#print Sharp.Lift.root
#print Sharp.Lift.kid
#print Sharp.Lift.depth
#print Sharp.Lift.Tree
#check Sharp.Lift.root_inj
#print axioms Sharp.Lift.root_inj
#check Sharp.Lift.core
#print axioms Sharp.Lift.core
#check Sharp.Lift.child
#print axioms Sharp.Lift.child
#check Sharp.Lift.kid_inj
#print axioms Sharp.Lift.kid_inj
#check Sharp.Lift.deeper
#print axioms Sharp.Lift.deeper
#check Sharp.Lift.tree_simple
#print axioms Sharp.Lift.tree_simple
#check Sharp.Lift.at_root
#print axioms Sharp.Lift.at_root
#check Sharp.Lift.at_kid
#print axioms Sharp.Lift.at_kid
#check Sharp.Lift.base_edge
#print axioms Sharp.Lift.base_edge
#check Sharp.Lift.tree_safe
#print axioms Sharp.Lift.tree_safe
#check Sharp.Lift.tree_finite
#print axioms Sharp.Lift.tree_finite

-- Local.lean
#print Sharp.Block
#check Sharp.local_square
#print axioms Sharp.local_square

-- Loop.lean
#print Sharp.back
#check Sharp.reverse_back
#print axioms Sharp.reverse_back
#print Sharp.strip
#print Sharp.loopGraph
#check Sharp.closed
#print axioms Sharp.closed
#check Sharp.long
#print axioms Sharp.long

-- LowBase.lean
#print Low.Subcubic
#print Low.Quad
#check Low.Quad.rot
#print axioms Low.Quad.rot
#check Low.Quad.flip
#print axioms Low.Quad.flip
#check Low.Subcubic.sep
#print axioms Low.Subcubic.sep
#check Low.Subcubic.full
#print axioms Low.Subcubic.full
#check Low.Subcubic.extra
#print axioms Low.Subcubic.extra
#print Low.Nice
#print Low.Colors
#print Low.Smaller
#print Low.Covered
#check Low.three_repeat
#print axioms Low.three_repeat
#check Low.block
#print axioms Low.block

-- LowBelt.lean
#print Low.Belt
#print Low.Belt.left
#check Low.Belt.other
#print axioms Low.Belt.other
#check Low.Belt.second
#print axioms Low.Belt.second
#check Low.Belt.separate
#print axioms Low.Belt.separate
#check Low.Belt.closed
#print axioms Low.Belt.closed
#check Low.Belt.color
#print axioms Low.Belt.color

-- LowCube.lean
#print Low.Corner
#check Low.corner_color
#print axioms Low.corner_color

-- LowMain.lean
#check Low.colors
#print axioms Low.colors
#check Low.subcubic
#print axioms Low.subcubic

-- LowPeel.lean
#check Low.by_size
#print axioms Low.by_size
#print Low.Legal
#print Low.Bound
#check Low.greedy
#print axioms Low.greedy
#check Low.isolated
#print axioms Low.isolated

-- LowRungs.lean
#print Low.UniqueAt
#print Low.Rung
#print Low.Sparse
#check Low.Rung.rev
#print axioms Low.Rung.rev
#check Low.Rung.read
#print axioms Low.Rung.read
#check Low.Rung.across
#print axioms Low.Rung.across
#check Low.Rung.matching
#print axioms Low.Rung.matching
#check Low.Rung.rest
#print axioms Low.Rung.rest
#check Low.four_on_squares
#print axioms Low.four_on_squares

-- LowTripod.lean
#print Low.Bundle
#print Low.tri
#print Low.pos
#check Low.pos_inj
#print axioms Low.pos_inj
#check Low.bundle_color
#print axioms Low.bundle_color

-- Main.lean
#check Sharp.no_test
#print axioms Sharp.no_test
#check Sharp.minimal_squares
#print axioms Sharp.minimal_squares
#check Sharp.Lift.universal
#print axioms Sharp.Lift.universal
#check Sharp.Lift.all_thresholds
#print axioms Sharp.Lift.all_thresholds
#check Sharp.Lift.minimal_targets
#print axioms Sharp.Lift.minimal_targets

-- Pair.lean
#print Sharp.Pair.Patch
#check Sharp.Pair.transfer
#print axioms Sharp.Pair.transfer
#print Sharp.Pair.adj
#check Sharp.Pair.simple
#print axioms Sharp.Pair.simple
#check Sharp.Pair.degree
#print axioms Sharp.Pair.degree
#check Sharp.Pair.index
#print axioms Sharp.Pair.index
#check Sharp.Pair.six_needed
#print axioms Sharp.Pair.six_needed
#check Sharp.Pair.free_iff
#print axioms Sharp.Pair.free_iff
#check Sharp.Pair.triangle
#print axioms Sharp.Pair.triangle
#print Sharp.Pair.net
#check Sharp.Pair.net_simple
#print axioms Sharp.Pair.net_simple
#print Sharp.Pair.pairLists
#check Sharp.Pair.net_iff
#print axioms Sharp.Pair.net_iff

-- Pick.lean
#check Sharp.pick
#print axioms Sharp.pick

-- Plug.lean
#print Sharp.idx
#print Sharp.pin
#check Sharp.pin_eq
#print axioms Sharp.pin_eq
#check Sharp.ordinary
#print axioms Sharp.ordinary
#print Sharp.OptionOK
#check Sharp.prescribe
#print axioms Sharp.prescribe

-- Refine.lean
#print Sharp.tag
#print Sharp.stamp
#check Sharp.marked
#print axioms Sharp.marked
#print Sharp.splitColour
#check Sharp.split_proper
#print axioms Sharp.split_proper
#check Sharp.split_safe
#print axioms Sharp.split_safe

-- Signal.lean
#check Sharp.star_bound
#print axioms Sharp.star_bound
#check Sharp.parameters
#print axioms Sharp.parameters
#print Sharp.readOut
#check Sharp.signal
#print axioms Sharp.signal
#check Sharp.conflict
#print axioms Sharp.conflict

-- Spectrum.lean
#check Sharp.spectrum
#print axioms Sharp.spectrum
#check Sharp.full_spectrum
#print axioms Sharp.full_spectrum

-- SpectrumLift.lean
#check Sharp.Lift.lifted_interval
#print axioms Sharp.Lift.lifted_interval

-- Subcubic.lean
#check Sharp.low_degree
#print axioms Sharp.low_degree

-- Table.lean
#print Sharp.paint
#check Sharp.table_proper
#print axioms Sharp.table_proper
#print Sharp.kind
#check Sharp.marked_safe
#print axioms Sharp.marked_safe
#check Sharp.table_safe
#print axioms Sharp.table_safe
#check Sharp.table_seam
#print axioms Sharp.table_seam
#check Sharp.table_tip
#print axioms Sharp.table_tip
#check Sharp.table_fit
#print axioms Sharp.table_fit

-- Transfer.lean
#print Sharp.Input
#print Sharp.VProper
#print Sharp.turn
#print Sharp.box
#print Sharp.board
#check Sharp.invol
#print axioms Sharp.invol
#check Sharp.extract
#print axioms Sharp.extract
#check Sharp.extension
#print axioms Sharp.extension
#check Sharp.transfer
#print axioms Sharp.transfer
#print Sharp.complete
#check Sharp.full_input
#print axioms Sharp.full_input
#print Sharp.W
#check Sharp.fixed
#print axioms Sharp.fixed

-- Trim.lean
#print Sharp.MinimalForProperty
#print Sharp.Minimal
#check Sharp.trim
#print axioms Sharp.trim
#check Sharp.large_base
#print axioms Sharp.large_base
#print Sharp.Lift.MinimalFor
#check Sharp.Lift.large
#print axioms Sharp.Lift.large

run_cmd do
  let env ← getEnv
  let mut decls : Std.HashSet Name := {}
  for moduleName in env.header.moduleNames, info in env.header.moduleData do
    if (`Sharp).isPrefixOf moduleName then
      for id in info.constNames do decls := decls.insert id
  if decls.isEmpty then throwError "Empty library"
  let action : CollectAxioms.M Unit := decls.toArray.forM CollectAxioms.collect
  let (_, state) := (action.run env).run {}
  for ax in state.axioms do
    unless #[`propext, `Classical.choice, `Quot.sound].contains ax do
      throwError "Unapproved axiom {ax}"
  logInfo m!"PASS transitive axiom audit for {decls.size} declarations, union {state.axioms}"
