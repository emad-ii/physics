module

public import Lean
public import Lean.Replay

@[expose] public section

open Lean

namespace Verification

def roots : Array Name := #[
  `Physics.determination, `Limits.right_limit, `Limits.Spherical.mass,
  `Limits.Static.deSitter_lap, `Limits.Static.criteria, `Limits.Static.slow_limit,
  `Limits.Static.poisson_from_tree, `Limits.Static.vacuum_lap, `Limits.Particle.trajectory_iff,
  `Limits.Slow.solution_iff, `Limits.Slow.spin_to_slow]

def challengeStages : Array Name := #[
    `Physics.patternsComplete, `Physics.scorePair, `Physics.vacuumDimension,
    `Physics.vacuumGeometry, `Physics.scalarResolution, `Physics.curvatureCoefficient]

def comparisonRoots : Array Name := #[
    `Physics.Comparison.extension, `Physics.ScoreComparison.closed_iff, `Physics.ScoreComparison.exact_anti,
    `Physics.ScoreComparison.operator, `Physics.ScoreComparison.allReturns,
    `Physics.ScoreComparison.weightedExact, `Physics.ScoreComparison.firstWith, `Physics.ScoreComparison.first,
    `Physics.OccupationComparison.scoreCAR, `Physics.OccupationComparison.originalMirror,
    `Physics.OccupationComparison.sphere, `Physics.OccupationComparison.radius,
    `Physics.OccupationComparison.orbit, `Physics.OccupationPlanes.conjugation,
    `Physics.OccupationPlanes.displacement,
    `Physics.Uniform.anyTwo, `Physics.Uniform.twoProbes, `Physics.Uniform.exactVacuum,
    `Physics.RadialComparison.exact_spectrum, `Physics.RadialComparison.direction,
    `Physics.RadialComparison.shiftCriterion, `Physics.RadialComparison.twoModes, `Physics.ScalarRecovery.fromTwoModes,
    `Physics.ScalarRecovery.ground_iff,
    `Physics.PlaneComparison.sample_iff, `Physics.Comparison.step_iff,
    `Physics.Comparison.run_iff, `Physics.Comparison.complete, `Physics.Comparison.presents_at,
    `Physics.Comparison.models_iff, `Physics.Comparison.positive_iff]

def distinctionRoots : Array Name := #[
    `Physics.SoundDistinction.whole, `Physics.SoundDistinction.four, `Physics.SoundDistinction.time,
    `Physics.SoundDistinction.operator_iff, `Physics.Mutual.product, `Physics.MetricCore.upToSign,
    `Physics.SingleReading.offsets, `Physics.SingleReading.zero_iff, `Physics.SingleReading.rigid,
    `Physics.Mutual.unique_candidate, `Physics.Mutual.inference, `Physics.OwnPlanes.lock,
    `Physics.OwnPlanes.uniform_iff, `Physics.OwnPlanes.direction, `Physics.Temperature.factorized,
    `Physics.Temperature.calibrated]

def directRoots : Array Name := #[
    `Physics.Direct.complete, `Physics.Direct.inference, `Physics.Direct.temperature,
    `Physics.Direct.no_finite, `Physics.OwnPlanes.change_iff, `Physics.Direct.row_iff,
    `Physics.Direct.row_report, `Physics.Direct.models,
    `Physics.Direct.oneLaw, `Physics.Direct.challenge, `Physics.ThermalClosure.classification,
    `Physics.OwnPlanes.repeated, `Physics.Recovery.complete, `Physics.Recovery.original,
    `Physics.Recovery.returned, `Physics.Recovery.consequences]

def cascadeRoots : Array Name := #[
    `Physics.Cascade.models_iff, `Physics.Cascade.law_iff, `Physics.Cascade.oneLaw]

def gaugeRoots : Array Name := #[
    `Physics.ThermalGauge.fromSolution, `Physics.ThermalGauge.affine,
    `Physics.ThermalGauge.conjugate, `Physics.ThermalGauge.recovered, `Physics.ThermalGauge.projection,
    `Physics.ThermalGauge.chargeLine, `Physics.ThermalGauge.chargeLattice, `Physics.ThermalGauge.latticeFromSolution,
    `Physics.ThermalGauge.mem_special, `Physics.ThermalGauge.mem_S32, `Physics.ThermalGauge.determinant,
    `Physics.ThermalGauge.center_iff_preserves, `Physics.ThermalGauge.center_iff_turn,
    `Physics.ThermalGauge.preservesKernel_iff, `Physics.ThermalGauge.fixesKernel,
    `Physics.ThermalGauge.centerFromSolution,
    `Physics.DeterminantOne.linear_iff, `Physics.DeterminantOne.cubic_iff, `Physics.DeterminantOne.agree,
    `Physics.DeterminantOne.direction, `Physics.DeterminantOne.fromSolution,
    `Physics.KernelSymmetry.preserves_iff, `Physics.KernelSymmetry.diagonal, `Physics.KernelSymmetry.in_basis,
    `Physics.KernelSymmetry.direction, `Physics.KernelSymmetry.fromSolution,
    `Physics.OccupationKernel.complete, `Physics.OccupationKernel.matches_iff, `Physics.OccupationKernel.cancellation,
    `Physics.MatterAction.uniqueLayout, `Physics.MatterAction.charts, `Physics.MatterAction.Chart.graph,
    `Physics.MatterAction.minors, `Physics.MatterAction.Chart.diagonal, `Physics.MatterAction.Chart.original,
    `Physics.MatterAction.Chart.stabilizer, `Physics.MatterAction.Chart.isometry, `Physics.MatterAction.Chart.direction,
    `Physics.MatterAction.fromSolution, `Physics.MatterAction.Chart.faithful, `Physics.MatterAction.packets,
    `Physics.MatterAction.Chart.charges, `Physics.MatterAction.dimension, `Physics.MatterAction.Chart.families,
    `Physics.MatterAction.equivalent]

def currentRoots : Array Name := #[
    `Physics.Radiation.source_injective, `Physics.EightCurrent.silent_iff]

def equations : Array Name := #[
    `Physics.Cascade.fourDimensions, `Physics.derivedFromRun, `Physics.equationsFromModel, `Physics.equationsFromInference]

def dimensionRoots : Array Name := #[
    `Physics.Uniform.uniform_four, `Physics.Uniform.uniform_only_four, `Physics.Uniform.explicit_only_four,
    `Physics.Uniform.admissible_area, `Physics.Uniform.admissible_twist, `Physics.Uniform.none_low,
    `Physics.Uniform.three_disagree, `Physics.Uniform.onlyThree, `Physics.Uniform.uniform_counted,
    `Physics.Uniform.uniform_uniqueVacuum]

def derivedRoots : Array Name := #[
    `Physics.Comparison.factors_iff, `Physics.Comparison.exact_iff_recover, `Physics.Comparison.Exact.recover,
    `Physics.Comparison.Exact.universal, `Physics.Comparison.Exact.samePartition, `Physics.Comparison.Exact.enlarge,
    `Foundation.Root.Consequence.MU.fullSupport, `Physics.ScoreComparison.universal, `Physics.ScoreComparison.record_iff_score,
    `Physics.ScoreComparison.common_iff, `Physics.ScoreComparison.exactPartition, `Physics.ScoreComparison.exactRecord,
    `Physics.ScoreComparison.plain_not_exact, `Physics.Uniform.universalDimension, `Physics.Uniform.universalGravity,
    `Physics.Uniform.everyReader, `Physics.RadialComparison.threeClasses, `Physics.RadialComparison.common_iff,
    `Physics.RadialComparison.exactSpectrum_iff, `Physics.ScalarRecovery.universalOperators, `Physics.Meeting.universalSample,
    `Physics.Meeting.restrictedSamples, `Physics.Comparison.universalStep, `Physics.Comparison.universalPrefix,
    `Physics.Comparison.uniqueNext, `Physics.Corollaries.everyPattern, `Physics.Corollaries.onePairing,
    `Physics.Corollaries.scores, `Physics.Corollaries.index, `Physics.Corollaries.fourDimensions,
    `Physics.Corollaries.twoDimensions, `Physics.Corollaries.threeDimensions, `Physics.Corollaries.higherDimensions,
    `Physics.Corollaries.higherFlat, `Physics.Corollaries.geometries, `Physics.Corollaries.correlations,
    `Physics.Corollaries.planes, `Physics.Corollaries.first, `Physics.Corollaries.unique,
    `Physics.Corollaries.answer,
    `Physics.Corollaries.uniformIndex, `Physics.Corollaries.solution, `Physics.Corollaries.entry,
    `Physics.Corollaries.uniformStep_iff, `Physics.Corollaries.uniform_complete, `Physics.Uniform.uniform_stable,
    `Physics.Uniform.explicit_three, `Physics.Corollaries.stable_complete]

def reconstructionRoots : Array Name := #[
    `Physics.SoundDistinction.descent_iff_recovery, `Physics.SoundDistinction.exact_ties,
    `Physics.SoundDistinction.sameTies, `Physics.SoundDistinction.translate,
    `Physics.SoundDistinction.descends_iff, `Physics.SoundDistinction.exact_iff_support,
    `Physics.SoundDistinction.exact_iff_descent, `Physics.SoundDistinction.support_eq,
    `Physics.SoundDistinction.operator_descent, `Physics.SoundDistinction.spectrum_descent,
    `Physics.SoundDistinction.operator_recovery, `Physics.Uniform.two_events,
    `Physics.Uniform.joint_failure, `Physics.Uniform.signal_iff_common,
    `Physics.Uniform.extend_iff, `Physics.Uniform.observational_four,
    `Physics.Uniform.observational_iff, `Physics.Uniform.observational_gravity,
    `Physics.PlaneDuality.contraction_iff, `Physics.CommonSignal.local_iff,
    `Physics.CommonSignal.reads, `Physics.CommonSignal.least, `Physics.CommonSignal.row,
    `Physics.CommonSignal.four_samples, `Physics.CommonSignal.realize,
    `Physics.CommonSignal.probe_iff, `Physics.CommonSignal.scalar_iff,
    `Physics.CommonSignal.resolved, `Physics.CommonSignal.available,
    `Physics.CommonSignal.measured_eq, `Physics.CommonSignal.classified,
    `Physics.CommonSignal.agrees_iff, `Physics.CommonSignal.forced,
    `Physics.CommonSignal.unique_vacuum, `Physics.CommonSignal.every,
    `Physics.CommonSignal.region_iff, `Physics.CommonSignal.substitute,
    `Physics.CommonSignal.same_models, `Physics.CommonSignal.together,
    `Physics.ModeResponse.commutator_iff, `Physics.ModeResponse.returns_iff,
    `Physics.ModeSources.source_iff,
    `Physics.MotionModes.fromInference, `Physics.MotionModes.identified,
    `Physics.MotionModes.high_columns, `Physics.MotionModes.triplet_columns,
    `Physics.MotionModes.matrix_iff, `Physics.MotionModes.clock,
    `Physics.ModeRelabelling.matches_iff, `Physics.ModeRelabelling.agrees,
    `Physics.ModeRelabelling.decomposition, `Physics.ModeRelabelling.projector,
    `Physics.VacuumBell.quantum, `Physics.VacuumBell.fromVacuum, `Physics.VacuumBell.fromRun,
    `Physics.VacuumBell.commonSettings, `Physics.VacuumBell.fromInference,
    `Physics.VacuumBell.classical, `Physics.VacuumBell.mixture, `Physics.VacuumBell.Violation.noReproduction,
    `Physics.Uniform.ordinary, `Physics.Uniform.separates_iff, `Physics.Uniform.one_answer,
    `Physics.Uniform.full_iff, `Physics.Uniform.flat, `Physics.Uniform.zero,
    `Physics.Uniform.actual_answer, `Physics.Uniform.invariant, `Palomar.Cartan.correspondence,
    `Palomar.Cartan.contrast_iff, `Palomar.Cartan.dimension, `Palomar.Cartan.orientation,
    `Palomar.Cartan.substitute, `Palomar.ByContrast.start_eq, `Palomar.ByContrast.geometry_eq,
    `Palomar.ByContrast.exact_models, `Palomar.ByContrast.oneLaw, `Physics.InferenceLink.erase_insert,
    `Physics.InferenceLink.insert_erase, `Physics.InferenceLink.scores, `Physics.InferenceLink.lift_iff,
    `Physics.InferenceLink.determines, `Physics.InferenceLink.assembly, `Physics.InferenceLink.expand_iff,
    `Physics.InferenceLink.lossless, `Physics.InferenceLink.direct, `Physics.InferenceLink.complete,
    `Physics.InferenceLink.models, `Physics.InferenceLink.same_law, `Physics.InferenceLink.exactly_one,
    `Physics.ThermalEight.negative, `Physics.ThermalEight.exchange, `Physics.ThermalEight.moves,
    `Physics.ThermalEight.entry, `Physics.ThermalEight.decomposition, `Physics.ThermalEight.hidden,
    `Physics.ThermalEight.general, `Physics.ThermalEight.matrix_value, `Physics.ThermalEight.scalar_value,
    `Physics.ThermalEight.falling, `Physics.ThermalEight.hot, `Physics.ThermalEight.cold,
    `Physics.ThermalEight.image, `Physics.ThermalEight.exact_range, `Physics.ThermalEight.from_solution,
    `Physics.ThermalEight.restriction, `Physics.ThermalEight.center_scalar, `Physics.ThermalEight.five_charge,
    `Physics.ThermalEight.centered_frequency, `Physics.ThermalEight.difference, `Physics.ThermalEight.present,
    `Physics.ThermalEight.unseen, `Physics.ThermalEight.subfamily, `Physics.ThermalEight.eight,
    `Physics.ThermalEight.marked, `Physics.ThermalEight.ratio, `Physics.ThermalEight.unique_state,
    `Physics.ThermalEight.result, `Physics.Intrinsic.every_site, `Physics.Intrinsic.graph,
    `Physics.Intrinsic.unique, `Physics.Intrinsic.domain, `Physics.Intrinsic.decoder,
    `Physics.Intrinsic.consequence, `Physics.Intrinsic.together, `Physics.Intrinsic.output,
    `Physics.Intrinsic.round_trip, `Physics.Intrinsic.public_graph, `Physics.PlaneDuality.dual_iff,
    `Physics.PlaneDuality.patch_trace, `Physics.PlaneDuality.patch_iff, `Physics.CurvatureLaw.coefficient,
    `Physics.CurvatureLaw.read, `Physics.CurvatureLaw.scalar_iff, `Physics.CurvatureLaw.exists_scalar,
    `Physics.CurvatureLaw.contrast_iff, `Physics.CurvatureLaw.thermal_iff, `Physics.CurvatureLaw.substitute,
    `Physics.CurvatureLaw.every, `Physics.CurvatureLaw.same_models, `Physics.CurvatureLaw.recovery,
    `Physics.CurvatureLaw.together, `Physics.ScoreDistance.firstMatrix, `Physics.ScoreDistance.full,
    `Physics.ScoreDistance.zero, `Physics.ScoreDistance.value, `Physics.ScoreDistance.fixes,
    `Physics.ScoreDistance.relations_iff, `Palomar.ByDistance.geometry_eq, `Palomar.ByDistance.exact_models,
    `Physics.ScoreDistance.nonzero_iff, `Physics.Cascade.inferenceOfRelations,
    `Physics.Cascade.existence, `Physics.Cascade.uniqueCompletion, `Physics.Cascade.pattern_iff,
    `Physics.Cascade.patternDetermination, `Physics.Cascade.reconstruction]

def applicationRoots : Array Name := #[
    `Physics.SlotOrbit.scalar, `Physics.SlotOrbit.diagonal, `Physics.SlotOrbit.total,
    `Physics.BeforeProjection.stiffness, `Physics.BeforeProjection.spin_test, `Physics.BeforeProjection.event,
    `Physics.SignedMass.fromRun, `Physics.SignedMass.fibre, `Physics.SignedMass.spectrum,
    `Physics.ResolvedTransport.any_viscosity, `Physics.ResolvedTransport.binary, `Physics.ResolvedTransport.collision_test,
    `Physics.ResolvedTransport.limit_constant, `Physics.ResolvedTransport.monotone_constant, `Physics.ResolvedTransport.thermal_vortex,
    `Physics.Dirac.fromRun, `Physics.Gravity.sourced_iff, `Physics.Gravity.electrovac,
    `Physics.Gravity.source_iff, `Physics.Gravity.kottler, `Physics.Gravity.friedmann,
    `Physics.Gravity.linearized_wave_iff, `Physics.Gravity.area_law, `Physics.Transport.kinetic_limit,
    `Physics.EightMaxwell.radiation, `Physics.EightMaxwell.pure_iff, `Physics.EightMaxwell.feedback,
    `Physics.RoundGauge.distinguished, `Physics.RoundGauge.unit_probe, `Physics.Higgs.doublet,
    `Physics.Transport.viscosity_range, `Physics.ScalarMixture.two_levels, `Physics.ScalarMixture.single_iff,
    `Physics.ScalarMixture.stable, `Physics.ScalarMixture.at_zero, `Physics.ScalarMixture.tail_weight,
    `Physics.ScalarMixture.unit_weight, `Limits.Spherical.horizons, `Physics.ScalarMixture.any_two,
    `Physics.ScalarMixture.unique_in_solution, `Physics.ScalarMixture.chord_iff_operator, `Physics.ThermalGauge.coordinates,
    `Physics.clockFromCorrelation, `Physics.extendedFromInference, `Physics.extendedFromModel,
    `Physics.EventPairs.complete, `Physics.EventPairs.four, `Physics.EventPairs.least,
    `Physics.EventPairs.missing, `Physics.EventPairs.finite, `Physics.EventPairs.needed,
    `Physics.EventPairs.minimum, `Physics.CurrentPurity.unique, `Physics.CurrentPurity.alternative_iff,
    `Physics.CurrentPurity.exists_iff, `Physics.CurrentPurity.normalized, `Physics.CurrentPurity.sharp,
    `Physics.CurrentPurity.minimum, `Physics.CurrentPurity.pure, `Physics.CurrentPurity.mixed,
    `Physics.CurrentPurity.paired, `Physics.CurrentPurity.one, `Physics.CurrentPurity.same_segment,
    `Physics.CurrentPurity.change_scalar, `Physics.CurrentPurity.frequency_iff, `Physics.FourteenEvents.least,
    `Physics.FourteenEvents.fourteen, `Physics.Alike.metricMirror_iff, `Physics.EightCurrent.observe_K,
    `Physics.EightCurrent.low_zero_iff, `Physics.EightCurrent.silentPart_iff, `Physics.EightCurrent.ambient_zero_iff,
    `Physics.EightCurrent.ambient_kernel, `Physics.EightCurrent.ambient_rank, `Physics.ThermalEight.from_law,
    `Physics.ThermalEight.one_answer, `Physics.Recovered.physical, `Physics.Recovered.universal,
    `Physics.Recovered.all_scales, `Physics.ClockProjection.classify, `Physics.ClockProjection.identify,
    `Physics.ClockProjection.observed, `Physics.ClockProjection.yangMills, `Physics.ClockProjection.higgs,
    `Physics.ObserverMetric.fibre, `Physics.ObserverMetric.generator_eq, `Physics.ObserverData.light,
    `Physics.ObserverData.energy, `Physics.TidalObservers.complete, `Physics.TidalObservers.retained,
    `Physics.CurvatureDynamics.together, `Physics.HiddenConnection.derivative, `Physics.BianchiEvolution.determined,
    `Physics.WaveSymbol.range, `Physics.Polarization.dimension, `Physics.Polarization.characteristic,
    `Physics.VacuumWave.retained, `Physics.VacuumWave.propagation, `Physics.VacuumWave.slopes,
    `Physics.VacuumWave.branching, `Physics.FixedLambda.exchange, `Physics.FixedLambda.matter,
    `Physics.FixedLambda.vacuum, `Physics.FixedLambda.fromRun, `Physics.MatterDuality.inverse,
    `Physics.MatterDuality.equivalent, `Physics.freeFallMeasurement_iff, `Physics.freeFall_pair,
    `Physics.freeFall_matrix, `Physics.extendedFromRun, `Physics.applicationsOfSolution, `Physics.applications,
    `Physics.reconstructionWithApplications, `Physics.ScaleRigidity.fromRun, `Physics.PlaneConnection.coupling,
    `Physics.TidalOrbit.recover, `Physics.TidalOrbit.horizon, `Physics.TidalOrbit.spin,
    `Physics.FluidProjection.fromRun, `Physics.HorizonModes.fromRun, `Physics.ClockProjection.signed_clock,
    `Physics.ClockProjection.sine_negative, `Physics.CurrentPurity.recovered, `Physics.FrameSigns.table,
    `Physics.FrameSigns.metric_same, `Physics.MassReading.rate, `Physics.MassReading.returns,
    `Physics.MassReading.vacuum_gap, `Physics.MassReading.split, `Physics.MassReading.static,
    `Physics.MassReading.rest_energy, `Physics.MassReading.mode_energy, `Physics.Operators.schrodingerRobertson,
    `Physics.Operators.robertson, `Physics.Operators.ehrenfest, `Physics.Operators.ehrenfestMoving,
    `Physics.Operators.vonNeumann, `Physics.Operators.traceDual, `Physics.Operators.expectationRate,
    `Physics.Operators.rateBound, `Physics.ThermalReturn.free_energy, `Physics.ThermalReturn.returns,
    `Physics.ThermalReconstruction.pairReadings, `Physics.ThermalReconstruction.rigidity, `Physics.ThermalReconstruction.characterization,
    `Physics.ThermalReconstruction.uniqueFamily, `Physics.ThermalReconstruction.family_iff, `Physics.ThermalReconstruction.run_iff,
    `Physics.ThermalReconstruction.public_iff, `Physics.FlowSymmetry.clock_and_pairs, `Physics.FlowSymmetry.state_iff,
    `Physics.AnySpacetime.law, `Physics.AnySpacetime.conformal, `Physics.AnySpacetime.split,
    `Physics.CurvedField.labels, `Physics.CurvedField.conformal, `Physics.CurvedField.wave,
    `Physics.CurvedField.blackHole, `Physics.JoinedConnection.edge, `Physics.JoinedConnection.corner,
    `Physics.JoinedConnection.lastRow, `Physics.JoinedConnection.lastEntry, `Physics.JoinedConnection.frameRows,
    `Physics.JoinedConnection.flat, `Physics.JoinedConnection.labels, `Physics.FromRotations.operator,
    `Physics.FromRotations.no_first, `Physics.FromRotations.cold, `Physics.FromRotations.orbit,
    `Physics.WarmField.no_flow, `Physics.WarmField.weighted, `Physics.WarmField.uniform,
    `Physics.WarmField.everywhere, `Physics.RoundUniverse.regular, `Physics.RoundUniverse.friedmann,
    `Physics.RoundUniverse.exact, `Physics.RoundUniverse.every, `Physics.WarmUniverse.occupation,
    `Physics.WarmUniverse.temperature, `Physics.WarmUniverse.curved, `Physics.WarmUniverse.energy,
    `Physics.FieldMemory.records_iff, `Physics.FieldMemory.conserved, `Physics.FieldMemory.two_times,
    `Physics.FieldMemory.unique_input, `Physics.FieldMemory.weights, `Physics.FieldMemory.positive,
    `Physics.FieldMemory.sector, `Physics.FieldMemory.move_cell, `Physics.FieldMemory.profile,
    `Physics.FieldMemory.one_reading, `Physics.FieldMemory.future, `Physics.FieldMemory.reset,
    `Physics.FieldMemory.relative, `Physics.FieldMemory.clock_iff, `Physics.FieldMemory.dense,
    `Physics.FieldMemory.autonomous, `Physics.FreeMotion.trace_eq, `Physics.FreeMotion.connection_c1,
    `Physics.FreeMotion.tide_joint, `Physics.FreeMotion.symbol_jet, `Physics.FreeMotion.characteristic,
    `Physics.FreeMotion.dispersion, `Physics.FreeMotion.hamilton_eq, `Physics.FreeMotion.evolves_iff,
    `Physics.FreeMotion.deterministic, `Physics.FreeMotion.necessary, `Physics.FreeMotion.localize,
    `Physics.FreeMotion.from_solution,
    `Physics.EveryHorizon.focusing, `Physics.EveryHorizon.price, `Physics.EveryHorizon.einstein,
    `Physics.EveryHorizon.firstLaw_iff, `Physics.EveryHorizon.horizon_entropy,
    `Physics.EveryHorizon.nine_iff, `Physics.EveryHorizon.nine_balance, `Physics.EveryHorizon.finite,
    `Physics.ColdEnergy.split, `Physics.ColdEnergy.cold, `Physics.ColdEnergy.finitePart,
    `Physics.ColdEnergy.curved, `Physics.EverySpace.conserved, `Physics.EverySpace.quantum,
    `Physics.EverySpace.vanishes, `Physics.EverySpace.pairing, `Physics.EverySpace.identifies,
    `Physics.BlackHole.retained, `Physics.BlackHole.field, `Physics.BlackHole.around,
    `Physics.BlackHole.unit_top, `Physics.BlackHole.nonzero, `Physics.Units.one_number,
    `Physics.Units.field_finer, `Physics.Units.residual_iff, `Physics.Units.entropy, `Physics.Units.size,
    `Physics.WarmUniverse.total, `Physics.WarmUniverse.measuredTemperature, `Physics.WarmUniverse.pressure,
    `Physics.WarmUniverse.measuredSource]

def results : Array (Array Name) := #[
  #[`Physics.Result.informative],
  #[`Physics.GeometryFacts.ricci, `Physics.Intrinsic.lambda, `FieldTheory.Projections.lambda_from_displacement],
  #[`Physics.Continuation.tangent],
  #[`Physics.EightEvent.Facts.separation],
  #[`Physics.Result.domain],

  #[`Physics.Maxwell.Facts.real],
  #[`Physics.Maxwell.Facts.source],
  #[`Physics.Maxwell.Facts.poynting],
  #[`Physics.Radiation.Facts.unique],
  #[`Physics.Radiation.Sampling.complete],

  #[`Physics.Consequences.spin, `Physics.Consequences.solutions],
  #[`Physics.Consequences.car, `Equilibrium.Heat.mixed, `Equilibrium.Heat.square],
  #[`Physics.Consequences.generator],
  #[`Physics.SoundDistinction.exact_iff_descent, `Physics.Uniform.signal_iff_common,
    `Physics.CommonSignal.four_samples, `Physics.CommonSignal.unique_vacuum,
    `Physics.CommonSignal.forced, `Physics.CommonSignal.together],
  #[`Physics.MotionModes.fromInference, `Physics.MotionModes.identified, `Physics.MotionModes.clock,
    `Physics.ModeRelabelling.matches_iff, `Physics.ModeRelabelling.projector],
  #[`Physics.VacuumBell.fromInference, `Physics.VacuumBell.mixture],
  #[`Physics.Consequences.spectrum, `Physics.Consequences.realized],
  #[`Physics.Consequences.parity, `Physics.Consequences.period, `Physics.Consequences.least],

  #[`Physics.FreeFall.Facts.temperature],
  #[`Physics.Consequences.fields, `Equilibrium.Boson.ScalarFacts.common],
  #[`Physics.Consequences.zeroth, `Physics.Consequences.differential],
  #[`Physics.Consequences.finiteTables, `Equilibrium.Heat.TableFacts.criterion],
  #[`Physics.Consequences.finiteWarm],

  #[`Physics.Result.gaugeLift, `Physics.Gauge.Facts.split, `Physics.Gauge.Facts.energyCentralizer],
  #[`Physics.Gauge.Facts.charges],
  #[`Physics.Gauge.Facts.scale],
  #[`Physics.Gauge.Facts.traceRatio],
  #[`Physics.EightMaxwell.Facts.dimensions, `Physics.Result.reconstruct],

  #[`Physics.Result.kernel],
  #[`Physics.Result.cartan, `Physics.Consequences.anomaly],
  #[`Physics.Family.Facts.selection, `Physics.Family.Facts.existence, `Physics.Family.Facts.count],
  #[`Physics.TwoClocks.Statement.threeLevels, `Physics.TwoClocks.Statement.cells],
  #[`Physics.Cubic.Facts.counts],

  #[`Physics.Derived.flrw, `Physics.Gravity.friedmann],
  #[`Physics.Derived.radiation, `Physics.EightMaxwell.radiation],
  #[`Physics.Derived.dirac, `Physics.Dirac.fromRun],
  #[`Physics.Derived.balance, `Physics.ResolvedTransport.binary],
  #[`Physics.Derived.spin, `Physics.RoundGauge.distinguished],
  #[`Physics.Derived.orders, `Physics.SlotOrbit.scalar],

  #[`Limits.Static.slow_limit],
  #[`Limits.Static.poisson_from_tree],
  #[`Physics.Gravity.kottler],
  #[`Physics.CurvedField.conformal, `Physics.CurvedField.wave, `Physics.CurvedField.blackHole],
  #[`Physics.WarmField.everywhere, `Physics.WarmUniverse.measuredTemperature, `Physics.WarmUniverse.measuredSource],
  #[`Physics.FromRotations.operator, `Physics.JoinedConnection.flat],
  #[`Limits.Slow.spin_to_slow],
  #[`Limits.Particle.trajectory_iff]]

abbrev Owners := Std.HashMap Name Name
abbrev Entries := Std.HashMap Name ConstantInfo

def localEntries (env : Environment) : IO Owners := do
  let src : System.FilePath := "."
  let out : System.FilePath := ".lake/build/lib/lean"
  let mut modules : Std.HashSet Name := {}
  let mut owners : Owners := {}
  let mut generated := 0
  let mut shared : Array Name := #[]
  if (env.getModuleIdx? `Challenge).isSome then
    throw <| IO.userError "Challenge was imported in the proof environment"
  let files := (← (src / "Physics").walkDir) ++ (← (src / "Bridge").walkDir) ++
    (← (src / "Derivations").walkDir) ++ (← (src / "Limits").walkDir) ++
    #[src / "Determination.lean", src / "Limits.lean",
      src / "Formulation.lean", src / "Solution.lean", src / "Cascade.lean"]
  for f in files do
    if f.extension != some "lean" then continue
    let m ← moduleNameOfFileName f (some src)
    let some i := env.getModuleIdx? m | throw <| IO.userError s!"unimported source {f}"
    let expected := modToFilePath out m "olean"
    unless (← IO.FS.realPath (← findOLean m)) == (← IO.FS.realPath expected) do
      throw <| IO.userError s!"unexpected object for {m}"
    if modules.contains m then throw <| IO.userError s!"duplicate module {m}"
    modules := modules.insert m
    for ci in env.header.moduleData[i.toNat]!.constants do
      let n := ci.name
      if let .axiomInfo _ := ci then throw <| IO.userError s!"local axiom {n}"
      if let .opaqueInfo _ := ci then throw <| IO.userError s!"local opaque declaration {n}"
      if let .quotInfo _ := ci then throw <| IO.userError s!"local quotient primitive {n}"
      if ci.isUnsafe || ci.isPartial then
        let some orig := Compiler.isUnsafeRecName? n | throw <| IO.userError s!"unsafe or partial declaration {n}"
        let some (.defnInfo d) := env.find? orig | throw <| IO.userError s!"missing parent {orig}"
        unless d.safety == .safe && env.getModuleIdxFor? orig == some i do throw <| IO.userError s!"invalid generated companion {n}"
        generated := generated + 1
        continue
      unless env.getModuleIdxFor? n == some i do
        let .thmInfo a := ci | throw <| IO.userError s!"owner mismatch {m} {n}"
        let some (.thmInfo b) := env.find? n | throw <| IO.userError s!"missing theorem {n}"
        unless a.levelParams == b.levelParams && a.all == b.all &&
            a.type.equal b.type && a.value.equal b.value do
          throw <| IO.userError s!"different declarations for {n} in {m}"
        shared := shared.push n
        continue
      if owners.contains n then throw <| IO.userError s!"duplicate local name {n}"
      owners := owners.insert n m
  for n in shared do
    unless owners.contains n do throw <| IO.userError s!"nonlocal owner for {n}"
  for f in ← out.walkDir do
    if f.extension == some "olean" then
      let m ← moduleNameOfFileName f (some out)
      if m == `Challenge then
        unless (← (src / "Challenge.lean").pathExists) &&
            (← IO.FS.realPath f) == (← IO.FS.realPath (out / "Challenge.olean")) do
          throw <| IO.userError s!"unexpected challenge object {f}"
        continue
      unless modules.contains m do throw <| IO.userError s!"object without a source {f}"
  unless modules.size == 269 do
    throw <| IO.userError s!"expected 269 proof modules, found {modules.size}"
  let populated := owners.valuesArray
  for m in modules do
    unless populated.contains m do
      throw <| IO.userError s!"no declarations in {m}"
  IO.println s!"local modules {modules.size}, safe declarations {owners.size}, excluded compiled companions {generated}"
  return owners

def structural (ci : ConstantInfo) : NameSet :=
  match ci with
  | .inductInfo i => .ofList (i.ctors ++ i.all)
  | .ctorInfo c => .ofList [c.induct]
  | .recInfo r =>
    r.rules.foldl (fun acc rule =>
      (acc.insert rule.ctor) ++ rule.rhs.getUsedConstantsAsSet) (NameSet.ofList r.all)
  | _ => {}

def closure (env : Kernel.Environment) (roots : Array Name)
    (localOnly : Option Owners := none) : IO Entries := do
  let mut seen : Entries := {}
  let mut todo := roots.toList
  while !todo.isEmpty do
    let n := todo.head!
    todo := todo.tail!
    if seen.contains n then continue
    if let some owners := localOnly then
      if !owners.contains n then continue
    let some ci := env.find? n | throw <| IO.userError s!"missing constant {n}"
    if ci.isUnsafe || ci.isPartial then throw <| IO.userError s!"unsafe or partial dependency {n}"
    if let .axiomInfo _ := ci then
      unless #[`propext, `Classical.choice, `Quot.sound].contains n do
        throw <| IO.userError s!"unexpected axiom {n}"
    seen := seen.insert n ci
    for k in ci.getUsedConstantsAsSet do todo := k :: todo
    for k in structural ci do todo := k :: todo
  return seen

def stats (env : Kernel.Environment) (owners : Owners) (what : String) (roots : Array Name)
    (excluded : Array Name := #[]) : IO Entries := do
  for n in roots ++ excluded do
    unless owners.contains n do throw <| IO.userError s!"missing audit name {n}"
  let reached ← closure env roots (some owners)
  for n in excluded do
    if reached.contains n then throw <| IO.userError s!"{what} refers to {n}"
  let mut used : Std.HashSet Name := {}
  for (n,_) in reached do used := used.insert owners[n]!
  IO.println s!"{what}  roots {roots.size}  local declarations {reached.size}  files {used.size}"
  return reached

def fieldAudit (env : Kernel.Environment) (root expected : Name) (required : Array Name) : IO Unit := do
  let some (.thmInfo th) := env.find? root | throw <| IO.userError s!"missing theorem {root}"
  let .const ctor us := th.value.getAppFn | throw <| IO.userError s!"unexpected value for {root}"
  let some (.ctorInfo c) := env.find? ctor | throw <| IO.userError s!"unexpected head {ctor}"
  unless c.induct == expected do throw <| IO.userError s!"unexpected record {c.induct}"
  let args := th.value.getAppArgs
  unless args.size == c.numFields + c.numParams do throw <| IO.userError "partial record"
  let mut cursor := c.type.instantiateLevelParams c.levelParams us
  let mut found : Std.HashSet Name := {}
  for i in [:args.size] do
    let .forallE n ty body _ := cursor | throw <| IO.userError s!"malformed field {i}"
    let proof := args[i]!
    cursor := body.instantiate1 proof
    if i < c.numParams then continue
    unless !ty.hasLooseBVars && !proof.hasLooseBVars && !found.contains n do
      throw <| IO.userError s!"unexpected open or repeated field {n}"
    found := found.insert n
    let name := `Verification.Checked ++ expected ++ n
    let clone : TheoremVal := { th with name, type := ty, value := proof, all := [name] }
    unless (env.addDeclCore 0 0 (.thmDecl clone) (cancelTk? := none)).isOk do
      throw <| IO.userError s!"kernel rejected isolated {expected}.{n}"
  for n in required do
    unless found.contains n do throw <| IO.userError s!"missing field {expected}.{n}"
  IO.println s!"{expected}  {found.size} field proofs accepted independently"

def inspect (env : Kernel.Environment) (owners : Owners) : IO Unit := do
  for n in roots do
    let some (.thmInfo _) := env.find? n | throw <| IO.userError s!"expected theorem {n}"
    let expected := if n == `Physics.determination then `Determination else `Limits
    unless owners[n]? == some expected do throw <| IO.userError s!"unexpected owner of {n}"
  let some (.thmInfo th) := env.find? `Physics.determination | throw <| IO.userError "missing determination"
  unless th.value.isAppOf `Physics.Result.mk do throw <| IO.userError "expected Result.mk"
  let some direct := th.value.getAppArgs[0]!.constName? | throw <| IO.userError "expected named direct proof"
  fieldAudit env `Physics.determination `Physics.Result
    #[`direct, `entailment, `oneLaw, `continuedLaw, `occupationSigns, `signedAction, `inverse, `sampling,
      `eightCurrent, `events, `eightMaxwell, `transport, `tomography, `reconstruct, `circle, `mixed]
  fieldAudit env direct `Physics.Determination #[`full, `answer, `complete]
  fieldAudit env `Physics.physical `Physics.Consequences
    #[`geometry, `gauge, `families, `turns, `spin, `solutions, `car, `generator, `spectrum,
      `realized, `parity, `period, `least, `fields, `scalar, `zeroth, `differential, `finiteTables, `finiteWarm]
  let _ ← stats env owners "full cubes" #[direct]
    #[`Foundation.Root.Consequence.MU, `Physics.physicalModels]
  let evidence := owners.keysArray.filter fun n =>
    #[`Physics.Entailment.chain, `Physics.physical_iff].contains (privateToUserName n)
  unless evidence.size == 2 do throw <| IO.userError "missing uniqueness proofs"
  let _ ← stats env owners "uniqueness" evidence #[`Physics.Consequences, `Physics.Determination]
  let _ ← stats env owners "equations"
    #[`Physics.test, `Physics.source, `Physics.raw, `Physics.models, `Physics.rows, `Physics.joint,
      `Physics.geometric, `Physics.physicalModels, `Physics.readings, `Physics.separates]
    #[`Foundation.Root.Consequence.MU, `Physics.pair, `Physics.values, `Physics.atScale,
      `Physics.determinedLaw, `Equilibrium.Heat.fixedLaw, `Equilibrium.selectedLaw, `Equilibrium.answer,
      `Single.ground, `Equilibrium.Heat.resolved, `Dynamics.SolutionLaw.weyl, `Single.standard,
      `Observables.massiveCovariances, `Single.Dimension.fourPass]
  let _ ← stats env owners "contextual inputs"
    #[`Physics.source, `Physics.rows, `Physics.geometric, `Physics.physicalModels, `Physics.readings]
    #[`Physics.cube, `Physics.allWords, `Physics.raw]
  let _ ← stats env owners "entailment inputs"
    #[`Physics.Entailment.run, `Physics.Entailment.Fibre, `Physics.Axes.Matched, `Physics.Comparison.run]
    #[`Foundation.Root.Consequence.MU, `Physics.cube, `Physics.allWords, `Physics.raw,
      `Physics.models, `Physics.physicalModels, `Physics.rows, `Physics.pair, `Physics.values,
      `Physics.atScale, `Physics.determinedLaw, `Equilibrium.Heat.fixedLaw, `Equilibrium.selectedLaw,
      `Equilibrium.answer, `Single.ground, `Equilibrium.Heat.resolved, `Dynamics.SolutionLaw.weyl,
      `Observables.massiveCovariances, `Single.standard, `InferenceOpening.matchesScores,
      `InferenceOpening.score, `FieldTheory.Cartan.FourDimensions.Admissible]
  let opening := #[`Physics.SoundDistinction.whole, `Equilibrium.Context.attainable_iff, `Equilibrium.Context.all_of_mu,
    `Equilibrium.Context.mu_of_true, `Equilibrium.Context.everyPattern,
    `Equilibrium.Context.bridge_mu, `Equilibrium.Context.bridge_flags]
  for n in opening do
    for (k,ci) in ← closure env #[n] do
      if let .axiomInfo _ := ci then throw <| IO.userError s!"{n} uses axiom {k}"
  IO.println s!"inference opening  {opening.size} declarations checked without axioms"
  let some (.thmInfo directLaw) := env.find? `Physics.oneLaw | throw <| IO.userError "missing oneLaw"
  let some (.thmInfo cascadeLaw) := env.find? `Physics.Cascade.oneLaw
    | throw <| IO.userError "missing cascade proof of oneLaw"
  unless directLaw.levelParams == cascadeLaw.levelParams && directLaw.type.equal cascadeLaw.type do
    throw <| IO.userError "the two proofs of oneLaw have different statements"
  let some (.thmInfo c) := env.find? `Physics.Direct.challenge
    | throw <| IO.userError "missing proof by sound distinction"
  unless directLaw.levelParams == c.levelParams && directLaw.type.equal c.type do
    throw <| IO.userError "different statement for the proof by sound distinction"
  let avoid := #[`Physics.oneLaw, `Physics.Cascade.oneLaw, `Physics.exact_answer, `Physics.Comparison.complete,
    `Physics.Comparison.run, `Physics.Entailment.run, `Physics.Meeting.lift,
    `Physics.builds, `Physics.Trial, `Physics.values, `Physics.pair]
  let independent := avoid ++ #[`Foundation.Root.Consequence.MU, `Physics.scored, `InferenceOpening.matchesScores]
  let _ ← stats env owners "finite comparison" #[`Physics.Mutual.candidate]
    (independent ++ #[`Single.ground, `Single.standard, `Equilibrium.Heat.resolved,
      `FieldTheory.Foundation.thetaMatrix, `Palomar.Planar.mirror, `Physics.Mutual.uniform5,
      `Physics.ThermalClosure.probePower, `Physics.ThermalClosure.invisible])
  let _ ← stats env owners "law inputs" #[`Physics.Direct.fitsLaw]
    (independent ++ #[`Physics.determinedLaw, `Single.ground, `Single.standard, `Equilibrium.Heat.resolved,
      `FieldTheory.Foundation.thetaMatrix, `Palomar.Planar.mirror, `Single.ScalarTest, `Physics.Mutual.uniform5,
      `Physics.ThermalClosure.probePower, `Physics.ThermalClosure.invisible, `Physics.PlaneWeights.hotTable])
  let route ← stats env owners "determination by sound distinction" #[`Physics.Direct.complete] independent
  for n in #[`Physics.SoundDistinction.four, `Physics.SoundDistinction.operator_iff, `Physics.SoundDistinction.time,
      `Physics.OwnPlanes.lock, `Physics.Mutual.product, `Physics.SingleReading.rigid, `Physics.MetricCore.upToSign, `Equilibrium.Heat.extends_iff] do
    unless route.contains n do throw <| IO.userError s!"missing comparison {n}"
  let heat ← stats env owners "required temperature" #[`Physics.Direct.temperature] independent
  for n in #[`Physics.Temperature.factorized, `Physics.Temperature.forces,
      `Physics.OwnPlanes.direction, `Physics.Direct.atParameter_iff] do
    unless heat.contains n do throw <| IO.userError s!"missing temperature proof {n}"
  let recovery ← stats env owners "all widths" #[`Physics.Recovery.complete]
    #[`Physics.scored, `Physics.Comparison.complete, `Physics.Entailment.run]
  for n in #[`Physics.Direct.complete, `Physics.OwnPlanes.direction, `Physics.OwnPlanes.visible_iff,
      `Physics.ThermalClosure.classification, `Physics.ThermalClosure.everyReading] do
    unless recovery.contains n do throw <| IO.userError s!"missing common profile {n}"
  let result ← stats env owners "challenge by sound distinction" #[`Physics.Direct.challenge]
    (avoid ++ #[`Physics.cube, `Physics.scored, `Physics.projected, `Physics.each_pair, `Physics.has_row, `Physics.raw])
  for n in #[`Physics.Direct.complete, `Palomar.models_iff, `Physics.Direct.row_iff, `Physics.Direct.row_report,
      `Physics.Direct.internal, `Physics.Direct.models, `Physics.Direct.oneLaw, `Equilibrium.Context.scored,
      `Physics.eq_of_coverage] do
    unless result.contains n do throw <| IO.userError s!"missing link {n}"
  unless owners[`Physics.oneLaw]? == some `Solution do throw <| IO.userError "unexpected oneLaw owner"
  let inputs ← stats env owners "challenge inputs"
    #[`Palomar.Candidate, `Palomar.physicalModels] #[`Palomar.Consequence.MU, `Physics.commonLaw]
  for (n,_) in inputs do
    unless owners[n]! == `Formulation do throw <| IO.userError s!"equations use a proof module at {n}"
  let _ ← stats env owners "every dimension" #[`Palomar.Cartan.unique_stock]
    #[`Physics.RealContinuation.onlyFour, `Physics.Uniform.onlyThree, `Physics.Uniform.uniform_only_four]
  let reserved := #[`Palomar.Consequence.MU, `Foundation.Root.Consequence.MU, `Physics.physicalModels,
    `Single.ground, `Single.standard, `Observables.massiveCovariances, `Equilibrium.Heat.fixedLaw,
    `Physics.commonLaw, `Physics.determination]
  let _ ← stats env owners "reflected bracket" #[`Palomar.bracket_stock]
    (reserved.push `Physics.RealContinuation.onlyFour)
  let _ ← stats env owners "equation transport" #[`Palomar.relations_stock] reserved
  let _ ← stats env owners "equivalence before the answer" #[`Palomar.oneLaw_iff]
    #[`Physics.oneLaw, `Physics.commonLaw, `Physics.determination, `Equilibrium.Heat.fixedLaw]
  let conclusions := #[`Physics.determination, `Physics.commonLaw, `Physics.oneLaw]
  let _ ← stats env owners "challenge stages" challengeStages conclusions
  let _ ← stats env owners "comparison cascade" comparisonRoots conclusions
  let _ ← stats env owners "comparison steps" #[`Physics.Comparison.step_iff]
    #[`Physics.Entailment.chain, `Physics.exact_answer, `Physics.determinedLaw]
  let _ ← stats env owners "uniform probes" #[`Physics.Uniform.exactVacuum, `Physics.Uniform.twoProbes]
    #[`Physics.Uniform.uniform_only_four, `Physics.Uniform.uniform_stable, `Physics.Uniform.uniform_counted,
      `Physics.Uniform.onlyThree]
  let _ ← stats env owners "radial selection" #[`Physics.RadialComparison.exact_spectrum]
    #[`Single.ScalarTest, `Observables.massiveCovariances, `Observables.scalarCovarianceFibre]
  let cascade ← stats env owners "comparison proof of oneLaw" #[`Physics.Cascade.oneLaw]
    (conclusions ++ #[`Palomar.oneLaw_iff, `Physics.exact_answer, `Physics.raw_answer,
      `Equilibrium.Context.case_iff, `Physics.Direct.complete, `Physics.Direct.challenge, `Physics.Recovery.complete])
  for n in #[`Palomar.field_pair_eq, `Palomar.models_iff, `Physics.Comparison.step_iff,
             `Physics.Comparison.complete, `Physics.Comparison.models_iff, `Physics.eq_of_coverage,
             `Physics.Comparison.presents_at, `Physics.Comparison.positive_iff,
             `Physics.Uniform.anyTwo, `Physics.ScoreComparison.firstWith] ++ cascadeRoots do
    unless cascade.contains n do throw <| IO.userError s!"unused part of the cascade proof {n}"
  let relation ← closure env #[`Physics.CurvatureLaw.fitsLaw] (some owners)
  let denied := #[`Foundation.Root.Consequence.MU, `Physics.pair, `Physics.values, `Physics.atScale,
    `Physics.determinedLaw, `Equilibrium.Heat.fixedLaw, `Equilibrium.selectedLaw, `Equilibrium.answer,
    `Single.ground, `Equilibrium.Heat.resolved, `Dynamics.SolutionLaw.weyl, `Single.standard,
    `Observables.massiveCovariances, `Single.Dimension.fourPass,
    `Physics.SoundDistinction.Distinction, `Physics.SoundDistinction.patch,
    `Physics.SoundDistinction.signal, `Physics.OwnPlanes.meet, `Physics.OwnPlanes.responds,
    `Single.einstein, `Physics.Direct.atParameter, `Physics.Direct.fitsLaw, `Physics.Direct.complete,
    `Physics.Comparison.run, `Physics.Entailment.run, `Physics.Trial,
    `FieldTheory.Foundation.thetaMatrix, `Palomar.Planar.mirror, `Single.ScalarTest,
    `Physics.Mutual.uniform5, `Physics.ThermalClosure.probePower, `Physics.ThermalClosure.invisible,
    `Physics.PlaneWeights.hotTable, `Physics.CurvatureLaw.together, `Physics.Intrinsic.decodes]
  for n in denied do
    if (env.find? n).isNone then throw <| IO.userError s!"Unknown exclusion {n}"
    if relation.contains n then throw <| IO.userError s!"Relation reaches excluded name {n}"
  for n in #[`Physics.SoundDistinction.operator, `Physics.SoundDistinction.addressable,
      `Physics.CurvatureLaw.thermal, `Physics.Uniform.Distinguish, `Physics.measuredBracket,
      `Physics.PlaneDuality.internal, `Physics.PlaneDuality.dual, `Physics.PlaneDuality.patches] do
    unless relation.contains n do throw <| IO.userError s!"Missing defining dependency {n}"
  IO.println s!"Law relation {relation.size} entries, {denied.size} checked exclusions"
  let shared ← stats env owners "scalar and vacuum agreement" #[`Physics.CommonSignal.agrees]
    #[`Physics.Uniform.Admissible, `Physics.Uniform.Observational, `Physics.Uniform.uniform,
      `Physics.SoundDistinction.supports, `Physics.SoundDistinction.addressable,
      `Physics.SoundDistinction.operator, `Single.einstein]
  for n in #[`Physics.SoundDistinction.Descends, `Physics.SoundDistinction.signal,
      `Physics.measuredBracket, `Physics.PlaneDuality.internal, `Physics.PlaneDuality.dual,
      `Physics.PlaneDuality.patches] do
    unless shared.contains n do throw <| IO.userError s!"missing agreement dependency {n}"
  let raw ← stats env owners "vacuum recovery from unrestricted samples"
    #[`Physics.CommonSignal.unique_vacuum, `Physics.CommonSignal.forced]
    #[`Physics.Uniform.Admissible, `Physics.Uniform.Observational, `Physics.Uniform.uniform,
      `Physics.Uniform.Explicit, `Physics.Uniform.universalGravity, `Physics.SoundDistinction.linear_signal,
      `FieldTheory.Cartan.FourDimensions.Admissible, `Physics.SoundDistinction.supports,
      `Physics.SoundDistinction.addressable, `Physics.SoundDistinction.operator,
      `Physics.CurvatureLaw.scalar_iff, `Single.einstein, `Physics.PlaneDuality.patch_iff,
      `Physics.determinedLaw, `Physics.CurvatureLaw.fitsLaw, `Physics.Direct.complete]
  for n in #[`Physics.SoundDistinction.sameTies, `Physics.SoundDistinction.exact_iff_descent,
      `Physics.Uniform.joint_failure, `Physics.CommonSignal.row, `Physics.CommonSignal.four_samples,
      `Physics.CommonSignal.realize, `Physics.PlaneDuality.contraction_iff,
      `Physics.CommonSignal.probe_iff] do
    unless raw.contains n do throw <| IO.userError s!"missing vacuum recovery dependency {n}"
  let common ← stats env owners "common-signal law" #[`Physics.CommonSignal.fitsLaw]
    #[`Physics.SoundDistinction.operator, `Physics.SoundDistinction.supports,
      `Physics.SoundDistinction.addressable, `Physics.CurvatureLaw.fitsLaw]
  for n in denied do
    if n != `Physics.SoundDistinction.signal && common.contains n then
      throw <| IO.userError s!"common-signal law refers to {n}"
  for n in #[`Physics.CommonSignal.agrees, `Physics.CurvatureLaw.contrast, `Physics.Uniform.Distinguish,
      `Physics.CommonSignal.scalar, `Physics.CommonSignal.region] do
    unless common.contains n do throw <| IO.userError s!"missing law dependency {n}"
  let proof ← closure env #[`Physics.CurvatureLaw.substitute, `Physics.CurvatureLaw.every,
    `Physics.CurvatureLaw.recovery] (some owners)
  for n in #[`Physics.Direct.complete, `Physics.Direct.atParameter_iff,
      `Physics.Direct.exists_meeting, `Physics.determinedLaw, `Physics.geometryFacts,
      `Physics.atScale, `Physics.determination, `Physics.oneLaw,
      `Physics.Intrinsic.together, `Physics.CurvatureLaw.together] do
    if (env.find? n).isNone then throw <| IO.userError s!"Unknown exclusion {n}"
    if proof.contains n then throw <| IO.userError s!"Substitution proof reaches {n}"
  IO.println s!"Local substitution and recovery {proof.size} entries, independent of the global uniqueness proofs"
  let _ ← stats env owners "common-signal substitution" #[`Physics.CommonSignal.substitute]
    #[`Physics.Direct.complete, `Physics.Direct.atParameter_iff, `Physics.Direct.exists_meeting,
      `Physics.determinedLaw, `Physics.geometryFacts, `Physics.atScale, `Physics.determination,
      `Physics.oneLaw, `Physics.Intrinsic.together, `Physics.CurvatureLaw.together]
  let distance ← stats env owners "one measured distance" #[`Physics.ScoreDistance.relations]
    #[`Palomar.Consequence.MU, `Palomar.relations, `Palomar.matchesScores,
      `Single.ground, `FieldTheory.Foundation.thetaMatrix, `Physics.determinedLaw, `Physics.oneLaw]
  for n in #[`Palomar.score, `Palomar.patterns, `Palomar.Cartan.byContrast, `Palomar.Planar.planes] do
    unless distance.contains n do throw <| IO.userError s!"distance relation missing {n}"
  let _ ← stats env owners "score substitution" #[`Physics.ScoreDistance.relations_iff]
    #[`Physics.determination, `Physics.oneLaw, `Physics.Cascade.oneLaw, `Physics.Direct.complete]
  let inference ← stats env owners "inference from one configuration"
    #[`Physics.Cascade.inferenceOfRelations]
    #[`Physics.determination, `Physics.oneLaw, `Physics.Cascade.oneLaw, `Physics.determinedLaw]
  unless inference.contains `Physics.scorePair do
    throw <| IO.userError "configuration bypasses the scores of the inference system"
  let pattern ← stats env owners "support of the score distance" #[`Physics.ScoreDistance.nonzero_iff]
    #[`Physics.oneLaw, `Physics.determination, `Physics.determinedLaw]
  for n in #[`Palomar.patterns, `Palomar.score, `Palomar.Consequence.CI] do
    unless pattern.contains n do throw <| IO.userError s!"inference support missing {n}"
  let one ← stats env owners "oneLaw" #[`Physics.oneLaw] #[`Physics.determination]
  for n in #[`Palomar.oneLaw_iff, `Palomar.models_iff, `Palomar.geometric_iff,
             `Palomar.relations_stock, `Palomar.field_pair_eq, `Physics.commonLaw] do
    unless one.contains n do throw <| IO.userError s!"unused part of the oneLaw bridge {n}"
  let main ← stats env owners "determination" #[`Physics.determination]
  let all ← stats env owners "determination and limits" roots
  let _ ← stats env owners "native common law" #[`Physics.commonLaw] #[`Physics.determination]
  unless main.contains `Physics.commonLaw do throw <| IO.userError "determination bypasses commonLaw"
  for n in derivedRoots ++ gaugeRoots ++ distinctionRoots do
    let some (.thmInfo _) := env.find? n | throw <| IO.userError s!"expected derived theorem {n}"
    let some owner := owners[n]? | throw <| IO.userError s!"missing owner for {n}"
    unless (`Derivations).isPrefixOf owner do throw <| IO.userError s!"unexpected owner of {n}"
  for n in dimensionRoots do
    let some (.thmInfo _) := env.find? n | throw <| IO.userError s!"expected theorem {n}"
    let some owner := owners[n]? | throw <| IO.userError s!"missing owner for {n}"
    unless (`Bridge).isPrefixOf owner do throw <| IO.userError s!"unexpected owner of {n}"
  for n in cascadeRoots ++ directRoots ++ equations do
    let some (.thmInfo _) := env.find? n | throw <| IO.userError s!"expected theorem {n}"
    let owner := if directRoots.contains n && n != `Physics.Recovery.consequences then
      `Derivations.Direct
      else if cascadeRoots.contains n || n == `Physics.Cascade.fourDimensions then `Cascade
      else `Limits.Applications
    unless owners[n]? == some owner do throw <| IO.userError s!"unexpected owner of {n}"
  unless results.size == 47 && results.toList.eraseDups.length == 47 && results.all (fun row => !row.isEmpty) do
    throw <| IO.userError "expected 47 distinct nonempty results"
  for n in results.flatten do
    let some (.thmInfo _) := env.find? n | throw <| IO.userError s!"missing theorem {n}"
  let _ ← stats env owners s!"{results.size} results" results.flatten
  for n in reconstructionRoots ++ applicationRoots do
    let some (.thmInfo _) := env.find? n | throw <| IO.userError s!"expected theorem {n}"
    let some m := owners[n]? | throw <| IO.userError s!"missing owner for {n}"
    if applicationRoots.contains n then
      unless (`Limits).isPrefixOf m do throw <| IO.userError s!"unexpected application owner {n} in {m}"
    else unless m == `Cascade || (`Derivations).isPrefixOf m do
      throw <| IO.userError s!"unexpected reconstruction owner {n} in {m}"
  let core ← stats env owners "reconstruction" reconstructionRoots
  for (n,_) in core do
    if (`Limits).isPrefixOf owners[n]! then throw <| IO.userError s!"reconstruction depends on limits via {n}"
  let _ ← stats env owners "applications" applicationRoots
  let more ← stats env owners "derived equations" (equations ++ dimensionRoots ++ derivedRoots ++
    comparisonRoots ++ gaugeRoots ++ reconstructionRoots ++ applicationRoots)
  let eight ← stats env owners "returning spinors" #[`Physics.MotionModes.eight_iff]
  for (n,_) in eight do
    if (`Physics.Affine).isPrefixOf n || n == `Physics.ModeSources.SymmetricSite then
      throw <| IO.userError s!"returning spinors refer to {n}"
  let _ ← stats env owners "whole-field criterion"
    #[`Physics.ModeRelabelling.Agrees, `Physics.ModeRelabelling.Separates]
    #[`Physics.ModeSources.SymmetricSite, `Physics.ModeSources.EqualComponents,
      `Physics.MotionModes.Fixed, `Physics.MotionModes.Triplet, `Physics.ModeRelabelling.exchange,
      `Physics.Clock.triplet, `Physics.Affine.eight, `Physics.Affine.mode]
  let modes ← stats env owners "motion and coordinate permutations"
    #[`Physics.MotionModes.fromInference, `Physics.ModeRelabelling.matches_iff,
      `Physics.ModeRelabelling.decomposition]
    #[`Physics.Affine.eight, `Physics.Affine.mode, `Physics.Affine.chart, `Physics.Affine.partner,
      `Physics.Affine.mate, `Physics.Affine.spin, `Physics.Affine.triplet, `Physics.Affine.facts]
  for (n,_) in modes do
    if (`Physics.Clock).isPrefixOf n || (`Physics.Gauge).isPrefixOf n ||
        (`Physics.ThermalGauge).isPrefixOf n then
      throw <| IO.userError s!"mode recovery refers to {n}"
  for n in #[`Physics.oneLaw, `Physics.ModeResponse.commutator_iff, `Physics.ModeResponse.slope,
      `Physics.ModeSources.value_fixed,
      `Physics.MotionModes.ranks, `Physics.MotionModes.resolution] do
    unless modes.contains n do throw <| IO.userError s!"missing mode recovery dependency {n}"
  let _ ← stats env owners "triplet identification"
    #[`Physics.MotionModes.matrix_iff, `Physics.ModeRelabelling.projector]
    #[`Physics.Clock.recover, `Physics.Clock.highReturn, `Physics.Clock.average]
  let bell ← stats env owners "vacuum CHSH" #[`Physics.VacuumBell.fromInference]
  for n in #[`Physics.oneLaw, `Palomar.field_pair_eq, `Physics.VacuumBell.quantum,
      `Physics.VacuumBell.commonSettings, `Physics.VacuumBell.mixture] do
    unless bell.contains n do throw <| IO.userError s!"missing vacuum CHSH dependency {n}"
  let _ ← stats env owners "thermal measurements"
    #[`Physics.ThermalGauge.correlation, `Physics.ThermalGauge.chargeMatrix,
      `Physics.ThermalGauge.stabilizer, `Physics.ThermalGauge.special, `Physics.ThermalGauge.PreservesKernel]
    #[`Physics.Gauge.hypercharge, `Physics.Gauge.blocks, `Physics.Gauge.energy,
      `Physics.ThermalGauge.gap, `Physics.ThermalGauge.S32, `Physics.EightCircle.turn, `Physics.EightCurrent.K]
  let _ ← stats env owners "integral charge lattice"
    #[`Physics.ThermalGauge.chargeLine, `Physics.ThermalGauge.chargeLattice]
    #[`Physics.Gauge.hypercharge, `Physics.Gauge.charge, `Physics.Gauge.energy, `Physics.EightCircle.turn,
      `Physics.ThermalGauge.recovered]
  let _ ← stats env owners "eight-mode current kernel"
    #[`Physics.Radiation.source_injective, `Physics.EightCurrent.silent_iff,
      `Physics.ThermalGauge.preservesKernel_iff, `Physics.ThermalGauge.fixesKernel]
    #[`Physics.Gauge.hypercharge, `Physics.Gauge.charge, `Physics.Gauge.energy, `Physics.Gauge.facts,
      `Physics.EightCircle.turn, `Physics.EightCircle.facts, `Physics.determination]
  let _ ← stats env owners "thermal center" #[`Physics.ThermalGauge.center_iff_preserves]
    #[`Physics.Gauge.hypercharge, `Physics.Gauge.energy, `Physics.EightCircle.turn, `Physics.EightCircle.facts]
  let _ ← stats env owners "center and lattice before charge identification"
    #[`Physics.ThermalGauge.centerFromSolution, `Physics.ThermalGauge.latticeFromSolution]
    #[`Physics.Gauge.hypercharge, `Physics.Gauge.charge, `Physics.Gauge.energy, `Physics.Gauge.facts,
      `Physics.EightCircle.turn, `Physics.EightCircle.facts, `Physics.ThermalGauge.recovered]
  let kernel ← stats env owners "kernel compatibility" #[`Physics.KernelSymmetry.Compatible]
    #[`Physics.ThermalGauge.special, `Physics.ThermalGauge.S32, `Physics.ThermalGauge.det,
      `Physics.DeterminantOne.Pairs, `Physics.DeterminantOne.Cancels]
  for n in #[`Physics.Pairing.orderedForm, `Physics.Pairing.transported, `Physics.ThermalGauge.stabilizer] do
    unless kernel.contains n do throw <| IO.userError s!"missing kernel input {n}"
  let action ← stats env owners "matter action and signed pairing"
    #[`Physics.MatterAction.act, `Physics.MatterAction.actual, `Physics.MatterAction.Isometry,
      `Physics.MatterAction.Preserves]
    #[`Physics.ThermalGauge.special, `Physics.ThermalGauge.S32, `Physics.ThermalGauge.det,
      `Physics.DeterminantOne.Pairs, `Physics.DeterminantOne.Cancels,
      `Physics.Gauge.hypercharge, `Physics.Gauge.charge]
  for n in #[`Physics.Pairing.orderedForm, `Physics.Pairing.transported, `Physics.MatterAction.cofactors,
             `Physics.MatterAction.wedge, `Physics.MatterAction.contragredient] do
    unless action.contains n do throw <| IO.userError s!"missing matter action input {n}"
  let _ ← stats env owners "thermal symmetry from a solution"
    #[`Physics.DeterminantOne.fromSolution, `Physics.KernelSymmetry.fromSolution,
      `Physics.MatterAction.fromSolution, `Physics.MatterAction.Chart.families,
      `Physics.ThermalGauge.fromSolution, `Physics.ThermalGauge.latticeFromSolution,
      `Physics.ThermalGauge.centerFromSolution] conclusions
  let consequences ← stats env owners "consequences of a model" #[`Physics.equationsFromModel]
  for n in #[`Physics.ThermalGauge.fromSolution, `Physics.ThermalGauge.centerFromSolution,
             `Physics.ThermalGauge.latticeFromSolution, `Physics.ThermalGauge.correlation, `Physics.EightCurrent.silent, `Physics.Response.pair] do
    unless consequences.contains n do throw <| IO.userError s!"missing thermal recovery {n}"
  let mut derived : Std.HashSet Name := {}
  for (n,_) in more do derived := derived.insert owners[n]!
  let mut used : Std.HashSet Name := {}
  for (n,_) in main do used := used.insert owners[n]!
  let mut single : Std.HashSet Name := {}
  for (n,_) in one do single := single.insert owners[n]!
  let missing := owners.valuesArray.toList.eraseDups.filter fun m =>
    (`Limits).isPrefixOf m && m != `Limits && !derived.contains m
  unless missing.isEmpty do throw <| IO.userError s!"unreferenced application modules {missing}"
  for m in owners.valuesArray do
    if m == `Solution || m == `Formulation || (`Bridge).isPrefixOf m then
      unless single.contains m do throw <| IO.userError s!"no oneLaw proof path into {m}"
      if used.contains m then throw <| IO.userError s!"determination uses the restatement {m}"
    else if m == `Derivations.Direct then
      unless route.contains `Physics.Direct.complete && owners[`Physics.Direct.complete]? == some m do
        throw <| IO.userError "Direct argument missing from Derivations.Direct"
      if single.contains m || used.contains m then throw <| IO.userError s!"unexpected dependency on {m}"
    else if m == `Cascade then
      if single.contains m || used.contains m then
        throw <| IO.userError s!"unexpected dependency on {m}"
    else if (`Derivations).isPrefixOf m then
      unless derived.contains m do throw <| IO.userError s!"no derivation proof path into {m}"
      if single.contains m || used.contains m then throw <| IO.userError s!"unexpected dependency on {m}"
    else if (`Limits).isPrefixOf m then
      if m != `Limits && !derived.contains m then throw <| IO.userError s!"no proof path to {m}"
      if single.contains m || used.contains m then throw <| IO.userError s!"main proof depends on {m}"
    else if !used.contains m then
      throw <| IO.userError s!"no determination proof path into {m}"
  IO.println s!"additional declarations used by the limits {all.size-main.size}"

def controls (env : Kernel.Environment) (root : Name) : IO Unit := do
  let some (.thmInfo th) := env.find? root
    | throw <| IO.userError "missing headline"
  let n := `Verification.control
  let clone : TheoremVal := {th with name := n, all := [n]}
  let check := fun v => env.addDeclCore 0 0 (.thmDecl v) (cancelTk? := none)
  unless (check clone).isOk do throw <| IO.userError "positive control failed"
  match check {clone with type := mkConst `False} with
  | .error (.declTypeMismatch ..) => pure ()
  | _ => throw <| IO.userError "expected a type mismatch"
  let missing := `Verification.absent
  match check {clone with value := mkConst missing} with
  | .error (.unknownConstant _ k) =>
    unless k == missing do throw <| IO.userError s!"unexpected missing name {k}"
  | _ => throw <| IO.userError "expected a missing dependency"
  IO.println s!"{root} controls passed  original accepted, false conclusion and missing reference rejected"

def replayChecked (selected : Entries) (tests : Array Name) : IO Unit := do
  let mut axioms := #[]
  for (n,ci) in selected do
    if let .axiomInfo _ := ci then axioms := axioms.push n
  unless axioms.size == 3 do throw <| IO.userError s!"unexpected axiom count {axioms.size}"
  IO.println s!"axioms {axioms.qsort Name.lt}"
  IO.println s!"replaying {selected.size} declarations including library dependencies"
  (← IO.getStdout).flush
  let clean ← mkEmptyEnvironment
  let fresh ← clean.toKernelEnv.replay selected
  for (n,_) in selected do
    unless (fresh.find? n).isSome do throw <| IO.userError s!"missing after replay {n}"
  for n in tests do
    controls fresh n
  IO.println s!"kernel replay passed  {selected.size} declarations from an empty environment"

def verifyComparisons : IO Unit := do
  initSearchPath (← findSysroot)
  let e ← importModules #[{module := `Derivations.ComparisonCascade}] {} 0 (level := .private)
  replayChecked (← closure e.toKernelEnv comparisonRoots) comparisonRoots

def verify (inventory : Bool) : IO Unit := do
  initSearchPath (← findSysroot)
  let e ← importModules #[{module := `Solution}, {module := `Cascade}, {module := `Limits.All}] {} 0 (level := .private)
  let owners ← localEntries e
  let env := e.toKernelEnv
  inspect env owners
  if inventory then
    IO.println "inventory only, no kernel replay requested"
    return
  let selected ← closure env owners.keysArray
  let tests := #[`Physics.oneLaw, `Palomar.oneLaw_iff, `Physics.physical] ++ roots ++
    challengeStages ++ comparisonRoots ++ distinctionRoots ++ directRoots ++ cascadeRoots ++ gaugeRoots ++ currentRoots ++
    equations ++ dimensionRoots ++ derivedRoots ++ reconstructionRoots ++ applicationRoots ++ results.flatten
  replayChecked selected tests.toList.eraseDups.toArray

end Verification

def main (args : List String) : IO Unit := do
  match args with
  | [] => Verification.verify false
  | ["--inventory"] => Verification.verify true
  | ["--comparisons"] => Verification.verifyComparisons
  | _ => throw <| IO.userError "expected no arguments, --inventory or --comparisons"
