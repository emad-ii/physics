module

public import Lean
public import Lean.Replay

@[expose] public section

/-!
The proof modules compile independently of this executable.
`lake env lean --run Replay.lean` runs the full kernel replay.
Use `--inventory` to list local dependencies. The options `--quantum-source`,
`--step-six`, `--thermal` and `--comparisons` each replay a focused set of
theorems with their dependencies.
-/
open Lean

namespace Verification

def roots : Array Name := #[
  `Physics.determination, `Limits.right_limit, `Limits.Spherical.mass,
  `Limits.Static.deSitter_lap, `Limits.Static.criteria, `Limits.Static.slow_limit,
  `Limits.Static.poisson_from_tree, `Limits.Static.vacuum_lap, `Limits.Particle.trajectory_iff,
  `Limits.Slow.solution_iff, `Limits.Slow.spin_to_slow]

def reflectionRoots : Array Name := #[
  `Return.closed_iff, `Return.first_order, `Return.Operators.simultaneous,
  `Return.Operators.no_leakage, `Return.same_operation, `Return.sign_needed,
  `Return.Grading.generated, `Return.Grading.census, `Return.Grading.universal,
  `Return.Grading.insufficient, `SignedWords.Exchange.classification, `SignedWords.counterexample,
  `SignedWords.consequences, `SignedWords.Packets.two_witnesses, `SignedWords.Packets.incidence_fails,
  `SignedWords.Packets.determination_of_table, `Return.Quotient.maxwell, `Return.Quotient.count,
  `Return.Quotient.same_pairing, `Return.Quotient.fixed_clock, `Return.Signal.maxwell,
  `Return.Signal.recovery, `Return.Signal.resolve]

/-- The conditional and thermal sources can also be replayed on their own. -/
def quantumRoots : Array Name := #[
    `Physics.ThermalProbe.expectation, `Physics.ThermalProbe.nonzero,
    `Physics.ThermalSource.mean, `Physics.ThermalSource.centered_eq,
    `Physics.ThermalSource.silent_iff, `Physics.ThermalSource.normalized_eq,
    `Physics.ThermalSource.projected, `Physics.ThermalSource.raw,
    `Physics.ThermalSource.compatible, `Physics.ThermalSource.no_common_coupling,
    `Physics.ThermalSource.fromRun, `Physics.ThermalSource.retained,
    `Physics.ThermalGeometry.geometry, `Physics.ThermalGeometry.matchAt,
    `Physics.ThermalGeometry.fromRun,
    `Physics.QuantumSource.orders, `Physics.QuantumSource.measuredIntensity,
    `Physics.QuantumSource.variance, `Physics.QuantumSource.noOneTime,
    `Physics.QuantumSource.magnetic, `Physics.QuantumSource.conserved,
    `Physics.QuantumSource.continuity, `Physics.QuantumSource.twoEvents,
    `Physics.QuantumSource.moving, `Physics.QuantumSource.stopped,
    `Physics.SourceEvolution.constraint, `Physics.SourceEvolution.recover,
    `Physics.SourceEvolution.of_radius, `Physics.QuantumSource.cylinder,
    `Physics.QuantumSource.recoverScale, `Physics.QuantumSource.unitScale,
    `Physics.QuantumSource.fromRun]

/-- Entry subsets, equal weights, frame signs, mass, matter and finite events. -/
def furtherRoots : Array Name := #[
    `Physics.MassReading.rest_energy, `Physics.MassReading.mode_energy,
    `Physics.fromTrue, `Physics.Corollaries.entry, `Physics.Corollaries.uniformStep_iff,
    `Physics.Corollaries.uniform_complete, `Physics.Entries.six, `Physics.Entries.six_of_determination, `Physics.Entries.seventh,
    `Physics.Entries.withPredicate, `Physics.Entries.free, `Physics.Entries.differ,
    `Physics.Entries.needed, `Physics.Entries.solvable, `Physics.Entries.whole, `Physics.Entries.five,
    `Physics.Entries.lastThree, `Physics.Entries.lawFree, `Physics.Entries.law_iff,
    `Physics.Entries.LowWidths.assign, `Physics.Entries.LowWidths.count,
    `Physics.Entries.LowWidths.restored_iff, `Physics.Entries.LowWidths.triple_iff,
    `Physics.Entries.LowWidths.first_iff,
    `Physics.Weights.given_iff, `Physics.Weights.carried, `Physics.Weights.both,
    `Physics.Weights.constant, `Physics.Weights.alone, `Physics.Weights.twice_run,
    `Physics.Weights.unmarked, `Physics.Weights.two_iff, `Physics.Weights.twice_iff,
    `Physics.Weights.every_iff, `Physics.Weights.balanced_iff, `Physics.Weights.live,
    `Physics.Weights.complete, `Physics.Weights.twice_complete, `Physics.Weights.own_complete,
    `Physics.Weights.every_complete, `Physics.Alike.symmetric, `Physics.Alike.gram_iff,
    `Physics.Alike.cost_eq, `Physics.Alike.mirror_iff, `Physics.Alike.matches_iff,
    `Physics.Alike.reads_iff, `Physics.Alike.rest, `Physics.Alike.mixed_average, `Physics.Alike.half,
    `Physics.FrameSigns.metric_same, `Physics.FrameSigns.table, `Physics.FrameSigns.count,
    `Physics.MassReading.rate, `Physics.MassReading.returns, `Physics.MassReading.vacuum_gap,
    `Physics.MassReading.split, `Physics.MassReading.static, `Physics.Backreaction.vacuum,
    `Physics.Backreaction.tenth, `Physics.Backreaction.sourced, `Physics.Backreaction.onto,
    `Physics.Backreaction.coupled, `Physics.Backreaction.table, `Physics.Backreaction.reads_slow,
    `Physics.Backreaction.closed, `Physics.Backreaction.self, `Physics.FourteenEvents.fourteen,
    `Physics.FourteenEvents.complete, `Physics.FourteenEvents.least]

/-- The comparison at step 6 and its moving observer consequences. -/
def stepSixRoots : Array Name := #[
    `Physics.StepSix.collision, `Physics.StepSix.classify, `Physics.StepSix.measured,
    `Physics.StepSix.discontinuous_choice, `Physics.StepSix.vacuum, `Physics.StepSix.fixed_boost,
    `Physics.StepSix.small_iff, `Physics.StepSix.sample_iff, `Physics.StepSix.arbitrary,
    `Physics.StepSix.exact_cost, `Physics.StepSix.magnetic, `Physics.StepSix.reports_iff,
    `Physics.StepSix.unknown_fluid, `Physics.StepSix.observed_iff, `Physics.StepSix.affine,
    `Physics.StepSix.unique, `Physics.StepSix.stable_iff, `Physics.StepSix.stability_forces_energy,
    `Physics.StepSix.sourced_iff, `Physics.StepSix.consequence, `Physics.StepSix.unstable,
    `Physics.StepSix.fromRun, `Physics.StepSix.rest, `Physics.StepSix.spectrum,
    `Physics.StepSix.no_rest_rule, `Physics.StepSix.rest_rate]

/-- The nine observer proofs and the five results whose independence is checked. -/
def observerInputs : Array Name :=
  #[`Physics.StepSix.unique, `Physics.StepSix.unknown_fluid, `Physics.StepSix.fromRun,
      `Physics.StepSix.unstable, `Physics.StepSix.stability_forces_energy, `Physics.StepSix.spectrum,
      `Physics.StepSix.no_rest_rule, `Physics.StepSix.rest_rate, `Physics.StepSix.stable_iff]

def sourceResults : Array Name :=
  #[`Physics.GravityFlow.compatible, `Physics.ExpandingCylinder.rigidity,
      `Physics.MatterDuality.einstein, `Physics.GravityFlow.fromRun, `Physics.Gravity.einsteinTensor]

/-- Reconstruction from later entries, charge labels and thermal characterizations. -/
def returnRoots : Array Name := #[
    `Physics.Uniform.admissible_area, `Physics.Uniform.admissible_twist, `Physics.Uniform.none_low,
    `Physics.Uniform.three_disagree, `Physics.Uniform.uniform_counted,
    `Physics.Uniform.uniform_uniqueVacuum, `Physics.Uniform.uniform_stable,
    `Physics.Uniform.explicit_three, `Physics.Corollaries.stable_complete,
    `Physics.PairReturn.planes_iff, `Physics.PairReturn.boosts, `Physics.PairReturn.pairing,
    `Physics.PairReturn.signs, `Physics.PairReturn.hot_weights, `Physics.LawReturn.law,
    `Physics.ChargeLink.only, `Physics.ChargeLink.base, `Physics.ChargeLink.charge,
    `Physics.ChargeLink.before, `Physics.ThermalReturn.free_energy, `Physics.ThermalReturn.unit,
    `Physics.ThermalReturn.run_of, `Physics.ThermalReturn.returns]

/-- Uniqueness on arbitrary candidates precedes identification with the equilibrium family. -/
def thermalIndependent : Array Name :=
  #[`Physics.OccupationRecords.readout_unique, `Physics.OccupationRecords.readout_properties,
    `Physics.OccupationSymmetry.all_rules, `Physics.OccupationSymmetry.uniqueInvariant,
    `Physics.FlowSymmetry.allMoments, `Physics.FlowSymmetry.atMostOne,
    `Physics.ThermalReconstruction.pairReadings, `Physics.ThermalReconstruction.rigidity]

def equilibriumResults : Array Name :=
  #[`Equilibrium.Heat.Cyclic, `Equilibrium.Heat.Fits, `Equilibrium.Heat.spec, `Equilibrium.Heat.state,
    `Equilibrium.Heat.KMS, `Equilibrium.Heat.SpectralBalance, `Equilibrium.Heat.Balanced,
    `Equilibrium.ThermalTable.gibbs, `Equilibrium.ThermalTable.heat_capacity, `Physics.Entailment.run,
    `Physics.determination]

/-- Every public theorem in the six thermal reconstruction modules. -/
def thermalRoots : Array Name :=
  #[`Physics.OccupationRecords.corner_eq, `Physics.OccupationRecords.readout_unique,
    `Physics.OccupationRecords.annihilated, `Physics.OccupationRecords.definite,
    `Physics.OccupationRecords.readout_properties, `Physics.OccupationSymmetry.copied,
    `Physics.OccupationSymmetry.record_iff, `Physics.OccupationSymmetry.sameCorners,
    `Physics.OccupationSymmetry.finiteUnique, `Physics.OccupationSymmetry.completeUnique,
    `Physics.OccupationSymmetry.thermal, `Physics.OccupationSymmetry.flip_apply,
    `Physics.OccupationSymmetry.keeps, `Physics.OccupationSymmetry.all_rules,
    `Physics.OccupationSymmetry.thermal_rules, `Physics.OccupationSymmetry.dichotomy,
    `Physics.OccupationSymmetry.invariant_iff, `Physics.OccupationSymmetry.invariantKMS,
    `Physics.OccupationSymmetry.uniqueInvariant, `Physics.ResonantMoments.rigidity,
    `Physics.ResonantMoments.sameMoments, `Physics.ResonantMoments.scaledLower,
    `Physics.ResonantMoments.realized, `Physics.ResonantMoments.fermi_bound,
    `Physics.ResonantMoments.pair_to_all, `Physics.FlowSymmetry.fixed,
    `Physics.FlowSymmetry.ones_insert, `Physics.FlowSymmetry.resonance_swap,
    `Physics.FlowSymmetry.allMoments, `Physics.FlowSymmetry.central_of_symmetry,
    `Physics.FlowSymmetry.tables_of_moments, `Physics.FlowSymmetry.canonicalSymmetric,
    `Physics.FlowSymmetry.preservesGround, `Physics.FlowSymmetry.atMostOne,
    `Physics.FlowSymmetry.state_iff, `Physics.FlowSymmetry.clock_and_pairs,
    `Physics.FlowSymmetry.universalClock, `Physics.ThermalReconstruction.singletonMeans,
    `Physics.ThermalReconstruction.traceHot, `Physics.ThermalReconstruction.pairReadings,
    `Physics.ThermalReconstruction.rigidity, `Physics.ThermalReconstruction.characterization,
    `Physics.ThermalReconstruction.kms, `Physics.ThermalReconstruction.family_iff,
    `Physics.ThermalReconstruction.uniqueFamily, `Physics.ThermalReconstruction.run_pairs,
    `Physics.ThermalReconstruction.run_iff, `Physics.StationaryCoherence.endpoints,
    `Physics.StationaryCoherence.contrast, `Physics.StationaryCoherence.eight,
    `Physics.StationaryCoherence.stationaryFamily]

/-- Every public theorem in the mass, exchange and four-mode tests. -/
def matterRoots : Array Name := #[
    `Physics.MassWork.sphere, `Physics.MassWork.deficit,
    `Physics.MassWork.moments, `Physics.MassWork.momentum_rate,
    `Physics.MassWork.energy_rate, `Physics.MassWork.work,
    `Physics.MassWork.trace_iff, `Physics.MassWork.fixed,
    `Physics.MassWork.conformal, `Physics.MassWork.projected,
    `Physics.MassWork.dirac_radiation, `Physics.MassWork.norm_constant,
    `Physics.MassWork.radiation, `Physics.MassWork.pressure_law,
    `Physics.MassWork.cold, `Physics.MassWork.friedmann,
    `Physics.MassTrace.trace, `Physics.MassTrace.split,
    `Physics.MassTrace.test, `Physics.MassTrace.realizable,
    `Physics.MassTrace.tenth, `Physics.MassTrace.friedmann,
    `Physics.MassTrace.pair, `Physics.MassTrace.read_mass,
    `Physics.MassTrace.cylinder, `Physics.MassTrace.fromRun,
    `Physics.MassGeometry.Scale.inverses, `Physics.MassGeometry.Scale.regular,
    `Physics.MassGeometry.Scale.shape, `Physics.MassGeometry.pos,
    `Physics.MassGeometry.dr, `Physics.MassGeometry.ds,
    `Physics.MassGeometry.regular, `Physics.MassGeometry.shape,
    `Physics.MassCosmos.first, `Physics.MassCosmos.phase_rate,
    `Physics.MassCosmos.moments, `Physics.MassCosmos.evolves,
    `Physics.MassCosmos.equations, `Physics.MassCosmos.exchange,
    `Physics.MassCosmos.totals, `Physics.MassCosmos.criterion,
    `Physics.MassCosmos.unique, `Physics.MassCosmos.einstein,
    `Physics.MassCosmos.clock_rate, `Physics.MassCosmos.spin_solves,
    `Physics.MassCosmos.coordinates, `Physics.MassCosmos.joint,
    `Physics.MassExchange.block_rate, `Physics.MassExchange.scalar_rate,
    `Physics.MassExchange.source_iff, `Physics.MassExchange.conserved,
    `Physics.MassExchange.weighted_iff, `Physics.MassExchange.coupling,
    `Physics.MassExchange.friedmann, `Physics.MassExchange.gravitating,
    `Physics.MassExchange.Example.moments, `Physics.MassExchange.Example.evolves,
    `Physics.MassExchange.Example.equations, `Physics.MassExchange.Example.current,
    `Physics.MassExchange.Example.density_sum, `Physics.MassExchange.Example.test,
    `Physics.CommonCoupling.divergence_weighted, `Physics.CommonCoupling.conserved_iff,
    `Physics.CommonCoupling.constant_iff, `Physics.CommonCoupling.equal,
    `Physics.CommonCoupling.network, `Physics.CommonCoupling.divergence_portion,
    `Physics.CommonCoupling.current, `Physics.CommonCoupling.exchange,
    `Physics.CommonCoupling.calibration, `Physics.CommonCoupling.stationary_iff,
    `Physics.CommonCoupling.fromRun, `Physics.ElectroweakMass.action,
    `Physics.ElectroweakMass.quadratic, `Physics.ElectroweakMass.photon,
    `Physics.ElectroweakMass.kernel, `Physics.ElectroweakMass.scale_sq,
    `Physics.ElectroweakMass.circle, `Physics.ElectroweakMass.orthogonal,
    `Physics.ElectroweakMass.diagonalize, `Physics.ElectroweakMass.mass_relation,
    `Physics.ElectroweakMass.mixing_free, `Physics.ElectroweakMass.trace_iff,
    `Physics.ElectroweakMass.calibrated_iff, `Physics.ElectroweakMass.stabilizer_iff,
    `Physics.ElectroweakMass.lift_unique, `Physics.ElectroweakMass.coefficients,
    `Physics.ElectroweakMass.mass_free, `Physics.ElectroweakMass.static_iff,
    `Physics.ElectroweakMass.fromRun, `Physics.ElectroweakMass.freedom,
    `Physics.MassScale.original, `Physics.MassScale.stationary,
    `Physics.MassScale.minimum, `Physics.MassScale.threshold,
    `Physics.MassScale.fixed_iff, `Physics.MassScale.scaled_value,
    `Physics.MassScale.scaled_iff, `Physics.MassScale.exists_iff,
    `Physics.MassScale.masses, `Physics.MassScale.limits,
    `Physics.MassScale.growth, `Physics.MassScale.positive_limits,
    `Physics.VacuumBell.classical, `Physics.VacuumBell.quantum,
    `Physics.VacuumBell.fromVacuum, `Physics.VacuumBell.fromRun,
    `Physics.VacuumBell.mixture, `Physics.VacuumBell.Test.noReproduction,
    `Physics.VacuumBell.noReproductionFromRun]

/-- Equivalence, persistence, family spectra, scalar potentials and normalization. -/
def necessityRoots : Array Name := #[
    `Physics.FreeFallTest.profile_scale, `Physics.FreeFallTest.transport,
    `Physics.FreeFallTest.histories, `Physics.FreeFallTest.profile_release,
    `Physics.FreeFallTest.universal_iff, `Physics.FreeFallTest.same_fall,
    `Physics.BeatCalibration.r2, `Physics.BeatCalibration.rp,
    `Physics.BeatCalibration.mp, `Physics.BeatCalibration.m2,
    `Physics.BeatCalibration.up, `Physics.BeatCalibration.u2,
    `Physics.BeatCalibration.gp, `Physics.BeatCalibration.g2,
    `Physics.BeatCalibration.qp, `Physics.BeatCalibration.q2,
    `Physics.BeatCalibration.gap, `Physics.BeatCalibration.bp,
    `Physics.BeatCalibration.kp, `Physics.BeatCalibration.bounds,
    `Physics.BeatCalibration.coefficients, `Physics.BeatCalibration.balance,
    `Physics.BeatCalibration.fromRun, `Physics.BeatCalibration.polarization,
    `Physics.BeatCalibration.ap, `Physics.BeatCalibration.da,
    `Physics.BeatCalibration.dv, `Physics.BeatCalibration.first,
    `Physics.BeatCalibration.dφ, `Physics.BeatCalibration.scalarMotion,
    `Physics.BeatCalibration.totals, `Physics.BeatCalibration.einstein,
    `Physics.BeatCalibration.Bp, `Physics.BeatCalibration.amplitudes,
    `Physics.BeatCalibration.eigen, `Physics.BeatCalibration.clock_rate,
    `Physics.BeatCalibration.spin_solves, `Physics.BeatCalibration.moments,
    `Physics.BeatCalibration.evolves, `Physics.BeatCalibration.source,
    `Physics.BeatCalibration.joint, `Physics.DustMotion.split,
    `Physics.DustMotion.perpendicular, `Physics.DustMotion.conserved_iff,
    `Physics.DustMotion.geodesic, `Physics.DustMotion.euler,
    `Physics.FreeFallTest.momentum, `Physics.FreeFallTest.passive,
    `Physics.FreeFallTest.inertia, `Physics.FreeFallTest.release,
    `Physics.FreeFallTest.falls, `Physics.FreeFallTest.calibrated_iff,
    `Physics.FreeFallTest.arbitrary, `Physics.ActiveMass.time,
    `Physics.ActiveMass.rate, `Physics.ActiveMass.boundary,
    `Physics.ActiveMass.exterior, `Physics.ActiveMass.binding,
    `Physics.ActiveMass.round, `Physics.ActiveMass.surface,
    `Physics.StaticDust.unit, `Physics.StaticDust.smooth,
    `Physics.StaticDust.components, `Physics.StaticDust.fluid_iff,
    `Physics.StaticDust.sourced, `Physics.StaticDust.no_vacuum,
    `Physics.StaticDust.geodesic, `Physics.StaticDust.rigidity,
    `Physics.StaticDust.future_iff, `Physics.StaticDust.worldline,
    `Physics.StaticDust.unique_worldline, `Physics.StaticDust.joint,
    `Physics.PersistentMass.radial_energy, `Physics.PersistentMass.dissipation,
    `Physics.PersistentMass.energy_down, `Physics.PersistentMass.trapped,
    `Physics.PersistentMass.pos, `Physics.PersistentMass.square,
    `Physics.PersistentMass.rate, `Physics.PersistentMass.persistent,
    `Physics.PersistentMass.diluting, `Physics.PersistentMass.large,
    `Physics.PersistentMass.rise_limit, `Physics.PersistentMass.fall_limit,
    `Physics.PersistentMass.comparison, `Physics.PersistentMass.symmetric,
    `Physics.PersistentMass.gauge_limits, `Physics.PersistentMass.margin_rate,
    `Physics.PersistentMass.cold, `Physics.PersistentMass.rising_cold,
    `Physics.PersistentMass.radiation, `Physics.PersistentMass.phase_rate,
    `Physics.PersistentMass.moments, `Physics.PersistentMass.evolves,
    `Physics.PersistentMass.counterexample, `Physics.PersistentMass.selection,
    `Physics.PersistentMass.no_constant, `Physics.PersistentMass.selected_masses,
    `Physics.FamilyMass.gauge, `Physics.FamilyMass.sameGram,
    `Physics.FamilyMass.channel, `Physics.FamilyMass.fixedPole,
    `Physics.FamilyMass.staticGram, `Physics.FamilyMass.realize,
    `Physics.FamilyMass.spectrum, `Physics.FamilyMass.original,
    `Physics.FamilyMass.freedom, `Physics.FamilyMass.relative,
    `Physics.FamilyMass.unitaryTurn, `Physics.FamilyMass.phase,
    `Physics.FamilyMass.invariant_basis, `Physics.FamilyMass.sameSpectra,
    `Physics.FamilyMass.fullSpectrum, `Physics.FamilyMass.orderShape,
    `Physics.FamilyMass.orderDegeneracy, `Physics.FamilyMass.symmetry,
    `Physics.FamilyMass.noRealBasis, `Physics.FamilyMass.equal_iff,
    `Physics.FamilyMass.underMU, `Physics.FamilyTrace.trace,
    `Physics.FamilyTrace.kernel, `Physics.FamilyTrace.coefficients,
    `Physics.FamilyTrace.fraction_iff, `Physics.FamilyTrace.completeForm,
    `Physics.FamilyTrace.complete_iff, `Physics.FamilyTrace.unweighted,
    `Physics.FamilyTrace.calibrated, `Physics.FamilyTrace.attainable,
    `Physics.FamilyTrace.range_iff, `Physics.FamilyTrace.counterexample,
    `Physics.FamilyTrace.familyFormula, `Physics.FamilyTrace.family_iff,
    `Physics.StablePotential.smooth, `Physics.StablePotential.lower,
    `Physics.StablePotential.minimum, `Physics.StablePotential.coercive,
    `Physics.StablePotential.injective, `Physics.StablePotential.field_bound,
    `Physics.StablePotential.beat_bound, `Physics.StablePotential.inside,
    `Physics.StablePotential.agrees, `Physics.StablePotential.stationary_iff,
    `Physics.StablePotential.bounce_curvatures, `Physics.StablePotential.original_stress,
    `Physics.StablePotential.einstein_iff, `Physics.StablePotential.original_joint,
    `Physics.StablePotential.beat_stress, `Physics.StablePotential.beat_joint,
    `Physics.StablePotential.infinitely_many, `Physics.StablePotential.analytic_rigidity,
    `Physics.StablePotential.analytic_unbounded, `Physics.StablePotential.polynomial_unbounded,
    `Physics.KineticNormalization.scaled, `Physics.KineticNormalization.positive,
    `Physics.KineticNormalization.central, `Physics.KineticNormalization.invariant,
    `Physics.KineticNormalization.axes, `Physics.KineticNormalization.neutral,
    `Physics.KineticNormalization.exchange, `Physics.KineticNormalization.normalize,
    `Physics.KineticNormalization.ratio, `Physics.KineticNormalization.all_pairs,
    `Physics.KineticNormalization.freedom]

/-- Fixed spectral sectors, doublet response, scalar forces and coupled dynamics. -/
def sharedRoots : Array Name := #[
    `Physics.MassSections.unique, `Physics.MassSections.allScales,
    `Physics.MassSections.mode, `Physics.MassSections.sameProbe,
    `Physics.MassSections.recorded, `Physics.MassSections.tests,
    `Physics.MassSections.sections, `Physics.MassSections.fixed_iff,
    `Physics.MassSections.scale_choice, `Physics.MassSections.underMU,
    `Physics.SpectralRatios.recover, `Physics.SpectralRatios.identify,
    `Physics.SpectralRatios.occupied, `Physics.SpectralRatios.local_reading,
    `Physics.SpectralRatios.clock_iff, `Physics.SpectralRatios.realizes_iff,
    `Physics.SpectralRatios.shared, `Physics.SpectralRatios.beat_profile,
    `Physics.SpectralRatios.fromRun, `Physics.SpectralRatios.ratio,
    `Physics.SpectralRatios.underMU, `Physics.SharedDoublet.scale_sq,
    `Physics.SharedDoublet.scale_zero, `Physics.SharedDoublet.scale_pos,
    `Physics.SharedDoublet.scale_neutral, `Physics.SharedDoublet.pole,
    `Physics.SharedDoublet.common, `Physics.SharedDoublet.normalized,
    `Physics.SharedDoublet.family, `Physics.SharedDoublet.reference,
    `Physics.SharedDoublet.rescale, `Physics.SharedDoublet.spectrum,
    `Physics.SharedDoublet.varying_iff, `Physics.SharedDoublet.output,
    `Physics.SharedDoublet.different_grams, `Physics.SharedDoublet.recover_spectrum,
    `Physics.SharedDoublet.varying_spectrum_iff, `Physics.SharedDoublet.underMU,
    `Physics.RadialFreedom.response, `Physics.RadialFreedom.on_unit,
    `Physics.RadialFreedom.on_event, `Physics.RadialFreedom.pole,
    `Physics.RadialFreedom.spin, `Physics.RadialFreedom.phase,
    `Physics.RadialFreedom.degree, `Physics.RadialFreedom.channel,
    `Physics.RadialFreedom.diagonal, `Physics.RadialFreedom.different,
    `Physics.RadialFreedom.not_extends, `Physics.RadialFreedom.not_homogeneous,
    `Physics.RadialFreedom.all_scalings, `Physics.RadialFreedom.rigidity,
    `Physics.RadialFreedom.energy_iff, `Physics.RadialFreedom.fails_energy,
    `Physics.RadialFreedom.spin_zero, `Physics.RadialFreedom.underMU,
    `Physics.MassResponse.scalar, `Physics.MassResponse.zero_value,
    `Physics.MassResponse.at_event, `Physics.MassResponse.calibrated,
    `Physics.MassResponse.polarization, `Physics.MassResponse.recover,
    `Physics.MassResponse.all_probes, `Physics.MassResponse.finite_iff,
    `Physics.MassResponse.work_iff, `Physics.MassResponse.full_iff,
    `Physics.MassResponse.spin_iff, `Physics.MassResponse.cubic_sector,
    `Physics.MassResponse.witness, `Physics.MassResponse.distinguish,
    `Physics.MassResponse.underMU, `Physics.TraceFreedom.positive,
    `Physics.TraceFreedom.endpoints, `Physics.TraceFreedom.rotation,
    `Physics.TraceFreedom.average, `Physics.TraceFreedom.difference,
    `Physics.TraceFreedom.slopes, `Physics.TraceFreedom.exact_energy,
    `Physics.TraceFreedom.exact_response, `Physics.TraceFreedom.weight_pos,
    `Physics.TraceFreedom.on_unit, `Physics.TraceFreedom.at_zero,
    `Physics.TraceFreedom.rays, `Physics.TraceFreedom.spin,
    `Physics.TraceFreedom.phase, `Physics.TraceFreedom.diagonal,
    `Physics.TraceFreedom.matrix_average, `Physics.TraceFreedom.different,
    `Physics.TraceFreedom.trace_average, `Physics.TraceFreedom.fails_individual,
    `Physics.TraceFreedom.fromRun, `Physics.RadialFall.pos,
    `Physics.RadialFall.slope, `Physics.RadialFall.along,
    `Physics.RadialFall.energy, `Physics.RadialFall.flow,
    `Physics.RadialFall.release, `Physics.RadialFall.roots,
    `Physics.RadialFall.compare, `Physics.RadialFall.different,
    `Physics.SpinorLift.roundtrip, `Physics.SpinorLift.derivative,
    `Physics.SpinorLift.lift, `Physics.SpinorLift.lift_iff,
    `Physics.ScalarPulse.positive, `Physics.ScalarPulse.circle,
    `Physics.ScalarPulse.derivatives, `Physics.ScalarPulse.profile,
    `Physics.ScalarPulse.field, `Physics.ScalarPulse.gradient,
    `Physics.ScalarPulse.phase, `Physics.ScalarPulse.motion,
    `Physics.ScalarPulse.readings, `Physics.ScalarPulse.driven,
    `Physics.ScalarPulse.totals, `Physics.ScalarPulse.exchange,
    `Physics.ScalarPulse.gravity, `Physics.ScalarPulse.drift,
    `Physics.ScalarPulse.bounded, `Physics.ScalarPulse.agrees,
    `Physics.ScalarPulse.no_reclock, `Physics.ScalarPulse.fromRun,
    `Physics.ScalarPulse.underMU, `Physics.ScalarCharge.trace,
    `Physics.ScalarCharge.transfer, `Physics.ScalarCharge.local_release,
    `Physics.ScalarCharge.charge_iff, `Physics.ScalarCharge.family,
    `Physics.ScalarCharge.fall, `Physics.ScalarCharge.unequal,
    `Physics.ScalarFluctuation.at_equilibrium, `Physics.ScalarFluctuation.translation,
    `Physics.ScalarFluctuation.expression, `Physics.ScalarFluctuation.decreasing,
    `Physics.ScalarFluctuation.crossing_data, `Physics.ScalarFluctuation.positive,
    `Physics.ScalarFluctuation.no_factor, `Physics.ScalarFluctuation.fromRun,
    `Physics.ScalarFluctuation.underMU]

def derivedRoots : Array Name := #[`Physics.equationsFromInference,
    `Physics.ObserverMetric.fibre, `Physics.ObserverMetric.split,
    `Physics.ObserverMetric.preserves, `Physics.ObserverMetric.undo,
    `Physics.ObserverMetric.same_metric, `Physics.ObserverMetric.time_axis,
    `Physics.ObserverMetric.generator_eq, `Physics.ObserverMetric.generated,
    `Physics.ObserverMetric.axes, `Physics.ObserverMetric.fromRun,
    `Physics.ObserverData.observer_change, `Physics.ObserverData.shape,
    `Physics.ObserverData.rest, `Physics.ObserverData.first, `Physics.ObserverData.second,
    `Physics.ObserverData.equation, `Physics.ObserverData.derivatives,
    `Physics.ObserverData.light, `Physics.ObserverData.measured, `Physics.ObserverData.hessian,
    `Physics.ObserverData.energy, `Physics.ObserverInverse.odd_eq,
    `Physics.ObserverInverse.inverse, `Physics.ObserverInverse.recover_nine,
    `Physics.ObserverInverse.shift, `Physics.ObserverInverse.fibre,
    `Physics.ObserverInverse.anchor, `Physics.ObserverInverse.all_iff,
    `Physics.ObserverInverse.retained, `Physics.MetricTime.component,
    `Physics.MetricTime.metric_read, `Physics.MetricTime.metric_iff,
    `Physics.MetricTime.response_iff, `Physics.MetricTime.entry_eq, `Physics.MetricTime.speed,
    `Physics.MetricTime.signed_rate, `Physics.MetricTime.advance, `Physics.MetricTime.closed,
    `Physics.MetricTime.history_iff, `Physics.MetricTime.time_arrow,
    `Physics.MetricTime.measured_jet, `Physics.MetricTime.fromRun, `Physics.MetricTime.shift,
    `Physics.MetricTime.thermal, `Physics.MetricTime.balance, `Physics.MetricTime.defect,
    `Physics.MetricTime.residual_eq, `Physics.MetricTime.comparison_iff,
    `Physics.MetricTime.residual_gradient, `Physics.MetricTime.balance_iff,
    `Physics.ObserverResponse.field_inverse, `Physics.ObserverResponse.agreement,
    `Physics.ObserverResponse.completion, `Physics.ObserverResponse.fromRun,
    `Physics.ObserverResponse.moving, `Physics.ObserverResponse.calibrated_gap,
    `Physics.ObserverResponse.static_gap, `Physics.ObserverResponse.together,
    `Physics.TidalScan.trace, `Physics.TidalScan.radial, `Physics.TidalScan.polarized,
    `Physics.TidalScan.correction, `Physics.TidalScan.inverse, `Physics.TidalScan.patch,
    `Physics.TidalSample.complete, `Physics.TidalSample.realize, `Physics.TidalSample.recover,
    `Physics.TidalObservers.derivatives, `Physics.TidalObservers.central,
    `Physics.TidalObservers.single, `Physics.TidalObservers.complete,
    `Physics.TidalObservers.retained, `Physics.CurvatureTransport.spatial,
    `Physics.CurvatureTransport.electric, `Physics.CurvatureTransport.vacuum,
    `Physics.CurvatureTransport.unique, `Physics.CurvatureTransport.transverse,
    `Physics.CurvatureTransport.cone, `Physics.CurvatureTransport.recover,
    `Physics.CurvatureTransport.screen, `Physics.CurvatureTransport.polarRicci,
    `Physics.CurvatureTransport.realize, `Physics.CurvatureTransport.inverse,
    `Physics.CurvatureTransport.classify, `Physics.CurvatureTransport.two,
    `Physics.CurvatureTransport.free, `Physics.CurvatureJet.fromRun,
    `Physics.ConnectionIdentity.ofLimit, `Physics.ConnectionIdentity.exterior,
    `Physics.ConnectionIdentity.curvature_diff, `Physics.ConnectionIdentity.lowered,
    `Physics.BianchiEvolution.bianchi, `Physics.BianchiEvolution.fromRun,
    `Physics.BianchiEvolution.no_source, `Physics.BianchiEvolution.rates,
    `Physics.BianchiEvolution.determined, `Physics.HiddenTransport.encoded,
    `Physics.HiddenTransport.contractions, `Physics.HiddenTransport.components,
    `Physics.HiddenTransport.tides, `Physics.HiddenTransport.scalar, `Physics.HiddenTransport.six,
    `Physics.HiddenTransport.silent, `Physics.HiddenTransport.free,
    `Physics.HiddenConnection.rotation, `Physics.HiddenConnection.derivative,
    `Physics.Polarization.free, `Physics.Polarization.complete, `Physics.Polarization.dimension,
    `Physics.Polarization.characteristic, `Physics.VacuumWave.tidal, `Physics.VacuumWave.ricci,
    `Physics.VacuumWave.metric, `Physics.VacuumWave.propagation, `Physics.VacuumWave.retained,
    `Physics.VacuumWave.clock, `Physics.VacuumWave.read, `Physics.VacuumWave.slopes,
    `Physics.VacuumWave.branching, `Physics.WaveSymbol.value, `Physics.WaveSymbol.mode,
    `Physics.WaveSymbol.smooth, `Physics.WaveSymbol.derivative, `Physics.WaveSymbol.bianchi,
    `Physics.WaveSymbol.realize, `Physics.WaveSymbol.range, `Physics.ModeReading.event,
    `Physics.ModeReading.reads, `Physics.ModeReading.shear, `Physics.ModeReading.gain,
    `Physics.ModeReading.faithful, `Physics.ModeReading.weight, `Physics.CurvatureDynamics.before,
    `Physics.CurvatureDynamics.after, `Physics.CurvatureDynamics.spatial_scan,
    `Physics.CurvatureDynamics.together, `Physics.FixedLambda.conserved,
    `Physics.FixedLambda.exchange, `Physics.FixedLambda.matter, `Physics.FixedLambda.vacuum,
    `Physics.FixedLambda.fromRun,
    `Physics.Corollaries.everyPattern, `Physics.Corollaries.onePairing,
    `Physics.Corollaries.scores, `Physics.Corollaries.index,
    `Physics.Corollaries.fourDimensions, `Physics.Corollaries.twoDimensions,
    `Physics.Corollaries.threeDimensions, `Physics.Corollaries.higherDimensions,
    `Physics.Corollaries.higherFlat, `Physics.Corollaries.geometries,
    `Physics.Corollaries.correlations, `Physics.Corollaries.planes,
    `Physics.Corollaries.first, `Physics.Corollaries.unique, `Physics.Corollaries.answer,
    `Physics.Corollaries.rest, `Physics.Corollaries.completion, `Physics.Corollaries.uniformIndex,
    `Physics.Corollaries.unconditional,
    `Physics.Opposite.balanced_iff, `Physics.Opposite.matches_iff,
    `Physics.Uniform.uniform_four, `Physics.Uniform.uniform_only_four,
    `Physics.Uniform.explicit_only_four,
    `Physics.FrameMeeting.pointwise, `Physics.FrameMeeting.global,
    `Physics.FrameMeeting.nonvacuum, `Physics.FrameMeeting.coefficient,
    `Physics.FrameMeeting.amplitude, `Physics.FrameMeeting.fromRun,
    `Physics.HiddenAlgebra.column, `Physics.HiddenAlgebra.coefficient,
    `Physics.HiddenAlgebra.faithful, `Physics.HiddenAlgebra.letter,
    `Physics.HiddenAlgebra.evolution, `Physics.HiddenAlgebra.stationary,
    `Physics.HiddenAlgebra.full, `Physics.HiddenAlgebra.limit_constant,
    `Physics.HiddenAlgebra.scalar_square, `Physics.HiddenAlgebra.generator,
    `Physics.RelativeFlow.events, `Physics.RelativeFlow.transport_iff,
    `Physics.RelativeFlow.relative, `Physics.RelativeFlow.split, `Physics.RelativeFlow.decoded,
    `Physics.RelativeFlow.formula, `Physics.RelativeFlow.velocity_eq,
    `Physics.RelativeFlow.dynamics, `Physics.RelativeFlow.initial, `Physics.RelativeFlow.recovery,
    `Physics.RelativeFlow.gains, `Physics.RelativeFlow.trace_gain_ne,
    `Physics.RelativeFlow.blind_iff, `Physics.RelativeFlow.half_turn,
    `Physics.RelativeFlow.realization, `Physics.RelativeFlow.equal_time,
    `Physics.RelativeFlow.generators, `Physics.RelativeFlow.fromRun,
    `Physics.SecondTrace.eight_samples, `Physics.SecondTrace.determined,
    `Physics.SecondTrace.vanishes, `Physics.SecondTrace.spatial_formula,
    `Physics.SecondTrace.spatial_trace, `Physics.SecondTrace.recover, `Physics.SecondTrace.complete,
    `Physics.SecondTrace.total, `Physics.SecondTrace.antipodal, `Physics.SecondTrace.scalar_total,
    `Physics.SecondTrace.density_from_scalar, `Physics.SecondTrace.equivalent,
    `Physics.SecondTrace.identity, `Physics.SecondTrace.evolution, `Physics.SecondTrace.dynamics,
    `Physics.TraceReading.block, `Physics.TraceReading.scalar, `Physics.TraceReading.response_trace,
    `Physics.TraceReading.volume, `Physics.TraceReading.complete, `Physics.TraceReading.arbitrary,
    `Physics.TraceReading.sample, `Physics.TraceReading.fromRun, `Physics.TraceReading.retained,
    `Physics.TraceReading.original, `Physics.TraceReading.range,
    `Physics.ThermalTrace.positive, `Physics.ThermalTrace.pair, `Physics.ThermalTrace.diagonal,
    `Physics.ThermalTrace.expectation, `Physics.ThermalTrace.read,
    `Physics.ThermalTrace.reconstruction, `Physics.ThermalTrace.sample, `Physics.ThermalTrace.hot,
    `Physics.HiddenResponse.transport, `Physics.HiddenResponse.unique,
    `Physics.HiddenResponse.section_of, `Physics.HiddenResponse.classify,
    `Physics.HiddenResponse.fromRun, `Physics.HiddenResponse.calibrated,
    `Physics.HiddenResponse.observed,
    `Physics.FrameTrace.evolution, `Physics.FrameTrace.projected, `Physics.FrameTrace.conserved,
    `Physics.FibreDynamics.jet, `Physics.FibreDynamics.projected, `Physics.FibreDynamics.fromRun,
    `Physics.BeforeReading.fromRun, `Physics.BeforeReading.profiles,
    `Physics.BeforeReading.frame_speed, `Physics.Coherence.available,
    `Physics.Coherence.unique, `Physics.Coherence.balance,
    `Physics.Coherence.columns, `Physics.ClockProjection.classify,
    `Physics.ClockProjection.observed, `Physics.ClockProjection.yangMills,
    `Physics.ClockProjection.higgs, `Physics.SignedLimit.weight_limit,
    `Physics.SignedLimit.odd_map, `Physics.SignedLimit.signed,
    `Physics.SignedLimit.bands, `Physics.SignedLimit.packet_limit,
    `Physics.SignedLimit.fromRun, `Physics.SignedLimit.no_direct,
    `Physics.Precession.compress, `Physics.Precession.motion,
    `Physics.Precession.sphere, `Physics.Precession.locked,
    `Physics.Precession.fixed_iff, `Physics.ChargedFlow.coupled_iff,
    `Physics.ChargedFlow.decode, `Physics.GravityFlow.fromRun,
    `Physics.GravityFlow.classification, `Physics.GravityFlow.operators,
    `Physics.GravityFlow.lift_iff, `Physics.GravityFlow.lifts_iff,
    `Physics.GravityFlow.recover, `Physics.GravityFlow.generators,
    `Physics.GravityFlow.conditional, `Physics.GravityFlow.intrinsic,
    `Physics.GravityFlow.logistic, `Physics.GravityFlow.opposite,
    `Physics.GravityFlow.measured, `Physics.GravityFlow.invisible,
    `Physics.GravityFlow.response_iff, `Physics.GravityFlow.compatible,
    `Physics.GravityFlow.stationary, `Physics.KineticFlow.orbit,
    `Physics.KineticFlow.motion, `Physics.KineticFlow.selection,
    `Physics.KineticFlow.on_shell, `Physics.KineticFlow.invariants,
    `Physics.KineticFlow.equilibrium, `Physics.KineticFlow.entropy_sign,
    `Physics.AdvectedFlow.autocorrelation, `Physics.AdvectedFlow.band_corr,
    `Physics.AdvectedFlow.envelope_eq, `Physics.AdvectedFlow.multiplier_eq,
    `Physics.AdvectedFlow.diffusion, `Physics.AdvectedFlow.all_modes,
    `Physics.AdvectedFlow.drift_eq, `Physics.AdvectedFlow.speed_eq,
    `Physics.AdvectedFlow.moving_vortex, `Physics.AdvectedFlow.fromRun,
    `Physics.HorizonFlow.fromRun, `Physics.HorizonFlow.projection,
    `Physics.HorizonFlow.unit_kms, `Physics.HorizonFlow.clock_from_state,
    `Physics.HorizonFlow.local_generator, `Physics.HorizonFlow.slope,
    `Physics.HorizonFlow.integrated, `Physics.HorizonFlow.surprise_eq,
    `Physics.HorizonFlow.implementation, `Physics.HorizonFlow.unique_extension,
    `Physics.HorizonFlow.uniform_limit, `Physics.HorizonFlow.pair_period,
    `Physics.HorizonFlow.adjoint, `Physics.HorizonFlow.group,
    `Physics.HorizonFlow.is_unitary,
    `Physics.CrossChecks.fromRun, `Physics.CrossChecks.term, `Physics.CrossChecks.clock,
    `Physics.NullData.geometry, `Physics.NullData.bijective, `Physics.NullData.restore,
    `Physics.NullData.characterization, `Physics.NullData.einstein, `Physics.NullData.blind,
    `Physics.MatterDuality.retained, `Physics.MatterDuality.einstein,
    `Physics.MatterDuality.same_source, `Physics.MatterDuality.inverse,
    `Physics.Chiral.fromRun, `Physics.Chiral.read_mass, `Physics.Chiral.exact_iff,
    `Physics.DoubletMap.phase, `Physics.DoubletMap.unique, `Physics.DoubletMap.recover,
    `Physics.DoubletMap.forget, `Physics.DoubletMap.quartic, `Physics.DoubletFlow.diagonal,
    `Physics.DoubletFlow.stiffness, `Physics.DoubletFlow.solves, `Physics.DoubletFlow.channel,
    `Physics.DoubletFlow.rescale, `Physics.GaugePulse.solves, `Physics.GaugePulse.distinct,
    `Physics.GaugePulse.magnetic_energy, `Physics.GaugePulse.same_stress,
    `Physics.GaugePulse.properTime, `Physics.GaugePulse.measured, `Physics.GaugePulse.changing,
    `Physics.GaugePulse.coupled, `Physics.ExpandingCylinder.fromRun,
    `Physics.ExpandingCylinder.rigidity, `Physics.ExpandingCylinder.realized,
    `Physics.ExpandingCylinder.redshift, `Physics.ExpandingCylinder.conserved,
    `Physics.ExpandingCylinder.volumes, `Physics.ScaleRigidity.volumes,
    `Physics.ScaleRigidity.classify, `Physics.ScaleRigidity.fromRun,
    `Physics.CollisionOrbit.fromRun, `Physics.CollisionOrbit.drive_star,
    `Physics.CollisionOrbit.loss, `Physics.CollisionOrbit.entropy_rate,
    `Physics.FluidProjection.fromRun, `Physics.FluidProjection.no_closure,
    `Physics.HorizonModes.fromRun, `Physics.HorizonModes.bounded,
    `Physics.HorizonModes.fixed_clock, `Physics.HorizonModes.no_count, `Physics.HorizonModes.relative_limit,
    `Physics.HorizonModes.above_quarter, `Physics.HorizonModes.unbounded,
    `Physics.HorizonModes.deficit_iff, `Physics.HorizonModes.all_coefficients,
    `Physics.RotatedPair.fromRun, `Physics.RotatedPair.source,
    `Physics.RotationTests.fromRun, `Physics.RotationTests.total,
    `Physics.RotationTests.orthogonal, `Physics.RotationTests.opposite_sum,
    `Physics.SlotOrbit.scalar, `Physics.SlotOrbit.diagonal, `Physics.SlotOrbit.total,
    `Physics.AmbientOrbit.norm, `Physics.AmbientOrbit.rest,
    `Physics.EventMoments.constant, `Physics.EventMoments.global_iff,
    `Physics.EventMoments.time_derivative, `Physics.EventMoments.hopf,
    `Physics.SplitMoments.hopf, `Physics.SplitMoments.signed,
    `Physics.TidalOrbit.horizon, `Physics.TidalOrbit.spin,
    `Physics.SpinOrbit.fromRun, `Physics.SpinOrbit.rotation, `Physics.SpinOrbit.partner,
    `Physics.StaticCylinder.compatible, `Physics.StaticCylinder.realized, `Physics.StaticCylinder.volumes,
    `Physics.RotatedTransport.matched_limit, `Physics.RotatedTransport.frozen,
    `Physics.RotatedTransport.swap_iff, `Physics.RotatedTransport.rotated,
    `Physics.BeatSpectrum.heat_iff, `Physics.BeatSpectrum.all_modes, `Physics.BeatSpectrum.spectrum,
    `Physics.BeatMass.reference, `Physics.BeatMass.fromRun,
    `Physics.Joint.alignment, `Physics.BeforeProjection.stiffness,
    `Physics.BeforeProjection.spin_test, `Physics.BeforeProjection.event,
    `Physics.SignedMass.fromRun, `Physics.SignedMass.fibre, `Physics.SignedMass.spectrum,
    `Physics.SpinProjection.fromRun, `Physics.SpinProjection.energy_forgets,
    `Physics.SpinProjection.obstruction, `Physics.Stress.fromRun,
    `Physics.Stress.real_slice, `Physics.Stress.characterization,
    `Physics.Moments.jets, `Physics.Moments.complete, `Physics.Moments.balance,
    `Physics.Moments.distinct, `Physics.TraceResponse.onPatch,
    `Physics.TraceResponse.general, `Physics.TraceResponse.coframe, `Physics.TraceResponse.nonzero_kernel,
    `Physics.Horizons.fibre, `Physics.Horizons.contraction, `Physics.Horizons.horizon_reading,
    `Physics.Horizons.calibration, `Physics.Horizons.differential, `Physics.Horizons.smarr,
    `Physics.Horizons.comparison, `Physics.Horizons.onFlow, `Physics.Horizons.no_area,
    `Physics.Horizons.entropy_strict, `Physics.Joint.total, `Physics.AmbientOrbit.weight,
    `Physics.conditional, `Physics.ResolvedTransport.any_viscosity, `Physics.ResolvedTransport.binary,
    `Physics.ResolvedTransport.collision_test, `Physics.ResolvedTransport.limit_constant,
    `Physics.ResolvedTransport.monotone_constant, `Physics.ResolvedTransport.thermal_vortex,
    `Physics.Operators.ehrenfestMoving, `Physics.Operators.ehrenfest, `Physics.Operators.vonNeumann, `Physics.Operators.robertson,
    `Physics.Operators.traceDual, `Physics.Dirac.fromRun, `Physics.Gravity.sourced_iff,
    `Physics.Gravity.electrovac, `Physics.Gravity.source_iff,
    `Physics.Gravity.kottler, `Physics.Gravity.friedmann, `Physics.Gravity.linearized_wave_iff,
    `Physics.Gravity.area_law, `Physics.Cylinder.cylinder, `Physics.Transport.kinetic_limit,
    `Physics.EightMaxwell.radiation, `Physics.EightMaxwell.pure_iff, `Physics.EightMaxwell.feedback,
    `Physics.RoundGauge.distinguished, `Physics.RoundGauge.unit_probe,
    `Physics.PlaneConnection.derivative, `Physics.PlaneConnection.balanced,
    `Physics.PlaneConnection.lift, `Physics.PlaneConnection.eight, `Physics.PlaneConnection.split,
    `Physics.PlaneConnection.shadow, `Physics.PlaneConnection.coupling,
    `Physics.PatchConnection.dual_iff, `Physics.PatchConnection.fromRun,
    `Physics.PatchConnection.retained_iff, `Physics.PatchConnection.no_source,
    `Physics.Settling.settles, `Physics.Settling.scale, `Physics.Settling.proper,
    `Physics.Settling.interval,
    `Physics.Higgs.doublet, `Physics.Feedback.coupled, `Physics.Transport.viscosity_range,
    `Physics.Yukawa.channels, `Physics.Yukawa.unique_mask, `Physics.Yukawa.family_freedom] ++ quantumRoots ++ furtherRoots ++ stepSixRoots ++ returnRoots ++ thermalRoots ++ matterRoots ++ necessityRoots ++ sharedRoots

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

def cascadeRoots : Array Name := #[
    `Physics.Cascade.models_iff, `Physics.Cascade.law_iff, `Physics.Cascade.oneLaw]

def scopeRoots : Array Name := #[
    `Physics.Scope.fixedWidth_iff, `Physics.Scope.fixedPredicates_iff,
    `Physics.Scope.retained_iff, `Physics.Scope.twoOutputs, `Physics.Scope.outputs_full,
    `Physics.Scope.oneLaw_iff, `Physics.Scope.preservesModels_iff,
    `Physics.Scope.outputs_of_mu, `Physics.Scope.onMU, `Physics.Scope.retained_onMU]

def gaugeRoots : Array Name := #[
    `Physics.ThermalGauge.fromSolution, `Physics.ThermalGauge.affine,
    `Physics.ThermalGauge.conjugate, `Physics.ThermalGauge.recovered, `Physics.ThermalGauge.projection,
    `Physics.ThermalGauge.chargeLine, `Physics.ThermalGauge.chargeLattice, `Physics.ThermalGauge.latticeFromSolution,
    `Physics.ThermalGauge.mem_special, `Physics.ThermalGauge.mem_S32, `Physics.ThermalGauge.determinant,
    `Physics.ThermalGauge.center_iff_preserves, `Physics.ThermalGauge.center_iff_turn,
    `Physics.ThermalGauge.preservesKernel_iff, `Physics.ThermalGauge.fixesKernel,
    `Physics.ThermalGauge.centerFromSolution]

def currentRoots : Array Name := #[
    `Physics.Radiation.source_injective, `Physics.EightCurrent.silent_iff]

def equations : Array Name := #[
    `Physics.derivedFromRun, `Physics.equationsFromModel, `Physics.equationsFromInference, `Physics.fromTrue]

def cascadeDerivedRoots : Array Name := #[
    `Physics.Comparison.factors_iff, `Physics.Comparison.exact_iff_recover,
    `Physics.Comparison.Exact.recover, `Physics.Comparison.Exact.universal,
    `Physics.Comparison.Exact.samePartition, `Physics.Comparison.Exact.enlarge,
    `Foundation.Root.Consequence.MU.fullSupport, `Physics.ScoreComparison.universal,
    `Physics.ScoreComparison.record_iff_score, `Physics.ScoreComparison.common_iff,
    `Physics.ScoreComparison.exactPartition, `Physics.ScoreComparison.exactRecord,
    `Physics.ScoreComparison.plain_not_exact, `Physics.Uniform.universalDimension,
    `Physics.Uniform.universalGravity, `Physics.Uniform.everyReader,
    `Physics.RadialComparison.threeClasses, `Physics.RadialComparison.common_iff,
    `Physics.RadialComparison.exactSpectrum_iff, `Physics.ScalarRecovery.universalOperators,
    `Physics.Meeting.universalSample, `Physics.Meeting.restrictedSamples,
    `Physics.Comparison.universalStep, `Physics.Comparison.universalPrefix,
    `Physics.Comparison.uniqueNext,
    `Physics.Corollaries.everyPattern, `Physics.Corollaries.onePairing,
    `Physics.Corollaries.scores, `Physics.Corollaries.index, `Physics.Corollaries.fourDimensions,
    `Physics.Corollaries.twoDimensions, `Physics.Corollaries.threeDimensions,
    `Physics.Corollaries.higherDimensions, `Physics.Corollaries.higherFlat,
    `Physics.Corollaries.geometries, `Physics.Corollaries.correlations,
    `Physics.Corollaries.planes, `Physics.Corollaries.first, `Physics.Corollaries.unique,
    `Physics.Corollaries.answer, `Physics.Corollaries.rest, `Physics.Corollaries.completion,
    `Physics.Corollaries.uniformIndex, `Physics.Corollaries.unconditional,
    `Physics.Uniform.uniform_four, `Physics.Uniform.uniform_only_four,
    `Physics.Uniform.explicit_only_four, `Physics.SlotOrbit.scalar, `Physics.SlotOrbit.diagonal,
    `Physics.SlotOrbit.total, `Physics.BeforeProjection.stiffness,
    `Physics.BeforeProjection.spin_test, `Physics.BeforeProjection.event,
    `Physics.SignedMass.fromRun, `Physics.SignedMass.fibre, `Physics.SignedMass.spectrum,
    `Physics.ResolvedTransport.any_viscosity, `Physics.ResolvedTransport.binary,
    `Physics.ResolvedTransport.collision_test, `Physics.ResolvedTransport.limit_constant,
    `Physics.ResolvedTransport.monotone_constant, `Physics.ResolvedTransport.thermal_vortex,
    `Physics.Dirac.fromRun, `Physics.Gravity.sourced_iff, `Physics.Gravity.electrovac,
    `Physics.Gravity.source_iff, `Physics.Gravity.kottler, `Physics.Gravity.friedmann,
    `Physics.Gravity.linearized_wave_iff, `Physics.Gravity.area_law,
    `Physics.Transport.kinetic_limit, `Physics.EightMaxwell.radiation,
    `Physics.EightMaxwell.pure_iff, `Physics.EightMaxwell.feedback,
    `Physics.RoundGauge.distinguished, `Physics.RoundGauge.unit_probe, `Physics.Higgs.doublet,
    `Physics.Transport.viscosity_range, `Physics.Corollaries.entry,
    `Physics.Corollaries.uniformStep_iff, `Physics.Corollaries.uniform_complete,
    `Physics.Uniform.admissible_area, `Physics.Uniform.admissible_twist, `Physics.Uniform.none_low,
    `Physics.Uniform.three_disagree, `Physics.Uniform.uniform_counted,
    `Physics.Uniform.uniform_uniqueVacuum, `Physics.Uniform.uniform_stable,
    `Physics.Uniform.explicit_three, `Physics.Corollaries.stable_complete]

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
  #[`Limits.Slow.spin_to_slow],
  #[`Limits.Particle.trajectory_iff]]

/-- Track coverage from the two sets of roots separately. Each shared module
must be reached from both. All other derivation modules must be reached from
`derivedRoots`, including the top-level `Derivations` module. -/
def comparisonModules : Array Name := #[
    `Derivations.Comparison, `Derivations.ComparisonCascade, `Derivations.OccupationComparison,
    `Derivations.PlaneComparison, `Derivations.RadialComparison, `Derivations.ScalarRecovery,
    `Derivations.ScoreComparison, `Derivations.Universality, `Derivations.VacuumComparison]

def sharedModules : Array Name := #[
    `Derivations.BeforeProjection, `Derivations.Corollaries, `Derivations.Dirac,
    `Derivations.FourDimensions, `Derivations.Gravity, `Derivations.Higgs,
    `Derivations.OneVacuum, `Derivations.ResolvedTransport, `Derivations.SignedMass,
    `Derivations.SlotOrbit, `Derivations.Transport, `Derivations.Waves, `Derivations.YangMills]

abbrev Owners := Std.HashMap Name Name
abbrev Entries := Std.HashMap Name ConstantInfo

/-- Record owners using the files imported into this environment. The
kernel sees generated auxiliaries, so counting text declarations would
not give the same inventory. -/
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
    (← (src / "Reflection").walkDir) ++ (← (src / "Derivations").walkDir) ++
    #[src / "Determination.lean", src / "Limits.lean", src / "Derivations.lean",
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
      -- Recursive Lean functions can have a compiler-generated implementation.
      -- Only the safe parent participates in proof replay.
      if ci.isUnsafe || ci.isPartial then
        let some orig := Compiler.isUnsafeRecName? n | throw <| IO.userError s!"unsafe or partial declaration {n}"
        let some (.defnInfo d) := env.find? orig | throw <| IO.userError s!"missing parent {orig}"
        unless d.safety == .safe && env.getModuleIdxFor? orig == some i do throw <| IO.userError s!"invalid generated companion {n}"
        generated := generated + 1
        continue
      -- Sibling imports can generate the same equation lemma on demand.
      -- Count it at its canonical owner only after checking both proofs.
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
  unless modules.size == 268 do
    throw <| IO.userError s!"expected 268 proof modules, found {modules.size}"
  let populated := owners.valuesArray
  for m in modules do
    unless populated.contains m do
      throw <| IO.userError s!"no declarations in {m}"
  IO.println s!"local modules {modules.size}, safe declarations {owners.size}, excluded compiled companions {generated}"
  return owners

/-- Follow inductive families and the constructors and bodies of recursor rules. -/
def structural (ci : ConstantInfo) : NameSet :=
  match ci with
  | .inductInfo i => .ofList (i.ctors ++ i.all)
  | .ctorInfo c => .ofList [c.induct]
  | .recInfo r =>
    r.rules.foldl (fun acc rule =>
      (acc.insert rule.ctor) ++ rule.rhs.getUsedConstantsAsSet) (NameSet.ofList r.all)
  | _ => {}

/-- Follow types and bodies, including opaque bodies, constructors and
mutual inductive blocks. In local mode, stop at library boundaries. -/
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

/-- Check each field proof independently at the type supplied by the
constructor, substituting the parameters and preceding arguments. -/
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

/-- Check the public roots, separation of inputs from outputs and module coverage. -/
def inspect (env : Kernel.Environment) (owners : Owners) : IO Unit := do
  for n in roots do
    let some (.thmInfo _) := env.find? n | throw <| IO.userError s!"expected theorem {n}"
    let expected := if n == `Physics.determination then `Determination else `Limits
    unless owners[n]? == some expected do throw <| IO.userError s!"unexpected owner of {n}"
  let some (.thmInfo th) := env.find? `Physics.determination | throw <| IO.userError "missing determination"
  unless th.value.isAppOf `Physics.Result.mk do throw <| IO.userError "expected Result.mk"
  -- Inspect the first constructor argument itself. Projecting from the complete
  -- result would reach all of its proofs, including the contextual argument.
  let some direct := th.value.getAppArgs[0]!.constName? | throw <| IO.userError "expected named direct proof"
  fieldAudit env `Physics.determination `Physics.Result
    #[`direct, `entailment, `oneLaw, `continuedLaw, `occupationSigns, `signedAction, `inverse, `sampling,
      `eightCurrent, `events, `eightMaxwell, `transport, `tomography, `reconstruct, `circle, `mixed]
  fieldAudit env direct `Physics.Determination #[`full, `answer, `complete]
  fieldAudit env `Physics.physical `Physics.Consequences
    #[`geometry, `gauge, `families, `turns, `spin, `solutions, `car, `generator, `spectrum,
      `realized, `parity, `period, `least, `fields, `scalar, `zeroth, `differential, `finiteTables, `finiteWarm]
  let _ ← stats env owners "full cubes" #[direct]
    #[`Foundation.Root.Consequence.MU, `Physics.physicalModels, `Equilibrium.Heat.answers]
  -- `chain` gives uniqueness and `physical_iff` relates the two row relations. Neither proof may
  -- use `Physics.Consequences` or `Physics.Determination`.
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
  -- The inputs to `Entailment.run` and `Comparison.run` must not depend on
  -- MU, `Physics.rows`, `InferenceOpening.matchesScores` or the calibrated class `Admissible`.
  let _ ← stats env owners "entailment inputs"
    #[`Physics.Entailment.run, `Physics.Entailment.Fibre, `Physics.Axes.Matched, `Physics.Comparison.run]
    #[`Foundation.Root.Consequence.MU, `Physics.cube, `Physics.allWords, `Physics.raw,
      `Physics.models, `Physics.physicalModels, `Physics.rows, `Physics.pair, `Physics.values,
      `Physics.atScale, `Physics.determinedLaw, `Equilibrium.Heat.fixedLaw, `Equilibrium.selectedLaw,
      `Equilibrium.answer, `Single.ground, `Equilibrium.Heat.resolved, `Dynamics.SolutionLaw.weyl,
      `Observables.massiveCovariances, `Single.standard, `InferenceOpening.matchesScores,
      `InferenceOpening.score, `FieldTheory.Cartan.FourDimensions.Admissible]
  let opening := #[`Equilibrium.Context.attainable_iff, `Equilibrium.Context.all_of_mu,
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
  unless owners[`Physics.oneLaw]? == some `Solution do throw <| IO.userError "unexpected oneLaw owner"
  let inputs ← stats env owners "challenge inputs"
    #[`Palomar.Candidate, `Palomar.physicalModels] #[`Palomar.Consequence.MU, `Physics.commonLaw]
  for (n,_) in inputs do
    unless owners[n]! == `Formulation do throw <| IO.userError s!"equations use a proof module at {n}"
  -- The proof of `Palomar.Native.unique_stock`, which compares the two statements of a unique
  -- vacuum set, must not use `Physics.RealContinuation.onlyFour`, the theorem that such a set
  -- forces d = 2.
  let _ ← stats env owners "native dimensions" #[`Palomar.Native.unique_stock]
    #[`Physics.RealContinuation.onlyFour]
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
  -- Both proofs of the six-step criterion are retained. Only the projection uses determination.
  let six ← stats env owners "six steps directly" #[`Physics.Entries.six] #[`Physics.determination]
  unless six.contains `Physics.Entailment.chain do
    throw <| IO.userError "direct six-step proof bypasses the chain"
  let projected ← stats env owners "six steps by projection" #[`Physics.Entries.six_of_determination]
  unless projected.contains `Physics.determination do
    throw <| IO.userError "projected six-step proof bypasses determination"
  let _ ← stats env owners "uniform probes" #[`Physics.Uniform.exactVacuum, `Physics.Uniform.twoProbes]
    #[`Physics.Uniform.uniform_only_four, `Physics.Uniform.uniform_stable, `Physics.Uniform.uniform_counted]
  let _ ← stats env owners "radial selection" #[`Physics.RadialComparison.exact_spectrum]
    #[`Single.ScalarTest, `Observables.massiveCovariances, `Observables.scalarCovarianceFibre]
  let cascade ← stats env owners "comparison proof of oneLaw" #[`Physics.Cascade.oneLaw]
    (conclusions ++ #[`Palomar.oneLaw_iff, `Physics.exact_answer, `Physics.raw_answer,
      `Equilibrium.Heat.exact_class])
  for n in #[`Palomar.field_pair_eq, `Palomar.models_iff, `Physics.Comparison.step_iff,
             `Physics.Comparison.complete, `Physics.Comparison.models_iff, `Physics.eq_of_coverage,
             `Physics.Comparison.presents_at, `Physics.Comparison.positive_iff,
             `Physics.Uniform.anyTwo, `Physics.ScoreComparison.firstWith] ++ cascadeRoots do
    unless cascade.contains n do throw <| IO.userError s!"unused part of the cascade proof {n}"
  let one ← stats env owners "oneLaw" #[`Physics.oneLaw] #[`Physics.determination]
  for n in #[`Palomar.oneLaw_iff, `Palomar.models_iff, `Palomar.geometric_iff,
             `Palomar.relations_stock, `Palomar.field_pair_eq, `Physics.commonLaw] do
    unless one.contains n do throw <| IO.userError s!"unused part of the oneLaw bridge {n}"
  let reflected ← stats env owners "reflection results" reflectionRoots
  let mut readings : Std.HashSet Name := {}
  for (n,_) in reflected do readings := readings.insert owners[n]!
  let main ← stats env owners "determination" #[`Physics.determination]
  let all ← stats env owners "determination and limits" roots
  let _ ← stats env owners "native common law" #[`Physics.commonLaw] #[`Physics.determination]
  unless main.contains `Physics.commonLaw do throw <| IO.userError "determination bypasses commonLaw"
  for n in derivedRoots ++ cascadeDerivedRoots ++ gaugeRoots ++ comparisonRoots do
    let some (.thmInfo _) := env.find? n | throw <| IO.userError s!"expected derived theorem {n}"
    let some owner := owners[n]? | throw <| IO.userError s!"missing owner for {n}"
    unless (`Derivations).isPrefixOf owner do throw <| IO.userError s!"unexpected owner of {n}"
  for n in cascadeRoots ++ scopeRoots ++ equations do
    let some (.thmInfo _) := env.find? n | throw <| IO.userError s!"expected theorem {n}"
    let expected := if equations.contains n && n != `Physics.equationsFromModel then
      `Derivations else `Cascade
    unless owners[n]? == some expected do throw <| IO.userError s!"unexpected owner of {n}"
  unless results.size == 41 && results.toList.eraseDups.length == 41 && results.all (fun row => !row.isEmpty) do
    throw <| IO.userError "expected 41 distinct nonempty results"
  for n in results.flatten do
    let some (.thmInfo _) := env.find? n | throw <| IO.userError s!"missing theorem {n}"
  let _ ← stats env owners s!"{results.size} results" results.flatten
  -- The classification and examples precede the use of the sourced equation in sourced_iff.
  let _ ← stats env owners "observer comparison"
    observerInputs sourceResults
  let _ ← stats env owners "thermal uniqueness" thermalIndependent
    (equilibriumResults.push `Physics.Derived)
  let more ← stats env owners "derived equations" derivedRoots
  let compared ← stats env owners "comparison derivations"
    (equations ++ cascadeDerivedRoots ++ comparisonRoots ++ gaugeRoots)
  let _ ← stats env owners "scope" scopeRoots
  let fixed ← stats env owners "fixed predicates"
    #[`Physics.Scope.fixedWidth_iff, `Physics.Scope.fixedPredicates_iff]
  for (n,_) in fixed do
    unless owners[n]! == `Cascade || owners[n]! == `Formulation do
      throw <| IO.userError s!"unexpected dependency of the fixed predicate comparison {n}"
  let _ ← stats env owners "deleting comparisons"
    #[`Physics.Scope.oneLaw_iff, `Physics.Scope.preservesModels_iff]
    (conclusions ++ #[`Palomar.oneLaw_iff, `Physics.exact_answer, `Physics.raw_answer])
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
  let _ ← stats env owners "thermal symmetry from a solution"
    #[`Physics.ThermalGauge.fromSolution, `Physics.ThermalGauge.latticeFromSolution,
      `Physics.ThermalGauge.centerFromSolution] conclusions
  let consequences ← stats env owners "consequences of a model" #[`Physics.equationsFromModel]
  for n in #[`Physics.ThermalGauge.fromSolution, `Physics.ThermalGauge.centerFromSolution,
             `Physics.ThermalGauge.latticeFromSolution, `Physics.ThermalGauge.correlation, `Physics.EightCurrent.silent, `Physics.Response.pair] do
    unless consequences.contains n do throw <| IO.userError s!"missing thermal recovery {n}"
  let mut comparison : Std.HashSet Name := {}
  for (n,_) in compared do comparison := comparison.insert owners[n]!
  let mut derived : Std.HashSet Name := {}
  for (n,_) in more do derived := derived.insert owners[n]!
  let mut used : Std.HashSet Name := {}
  for (n,_) in main do used := used.insert owners[n]!
  let mut single : Std.HashSet Name := {}
  for (n,_) in one do single := single.insert owners[n]!
  for m in owners.valuesArray do
    if m == `Solution || m == `Formulation || (`Bridge).isPrefixOf m then
      unless single.contains m do throw <| IO.userError s!"no oneLaw proof path into {m}"
      if used.contains m then throw <| IO.userError s!"determination uses the restatement {m}"
    else if m == `Cascade then
      if single.contains m || used.contains m then
        throw <| IO.userError s!"unexpected dependency on {m}"
    else if (`Derivations).isPrefixOf m then
      if !comparisonModules.contains m && !derived.contains m then
        throw <| IO.userError s!"no derivation proof path into {m}"
      if (comparisonModules.contains m || sharedModules.contains m) && !comparison.contains m then
        throw <| IO.userError s!"no comparison derivation proof path into {m}"
      if single.contains m || used.contains m then throw <| IO.userError s!"unexpected dependency on {m}"
    else if (`Reflection).isPrefixOf m then
      unless readings.contains m do throw <| IO.userError s!"no reflection proof path into {m}"
      if single.contains m || used.contains m then throw <| IO.userError s!"unexpected dependency on {m}"
    else if m != `Limits && !used.contains m then
      throw <| IO.userError s!"no determination proof path into {m}"
  IO.println s!"additional declarations used by the limits {all.size-main.size}"

/-- Three checks in the rebuilt kernel. The theorem itself is accepted, its proof is rejected for
the statement `False`, and its statement is rejected when the proof is an undefined constant. None
of these declarations is added to the imported library. -/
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

/-- Focused check of every public theorem in the six source modules.
This uses the full recursive dependency closure and the same kernel controls. -/
def verifyQuantum : IO Unit := do
  initSearchPath (← findSysroot)
  let e ← importModules #[{module := `Derivations.ThermalGeometry},
    {module := `Derivations.InverseSource}] {} 0 (level := .private)
  replayChecked (← closure e.toKernelEnv quantumRoots) quantumRoots

/-- The observer calculation can be checked from the two step 6 modules alone.
The classification precedes the sourced equation in both the focused and full checks. -/
def verifyStepSix : IO Unit := do
  initSearchPath (← findSysroot)
  let e ← importModules #[{module := `Derivations.StepSixMatter}] {} 0 (level := .private)
  let env := e.toKernelEnv
  let independent ← closure env observerInputs
  for n in sourceResults do
    unless (env.find? n).isSome do throw <| IO.userError s!"missing audit name {n}"
    if independent.contains n then throw <| IO.userError s!"observer comparison refers to {n}"
  IO.println s!"observer comparison  roots {observerInputs.size}  exclusions {sourceResults.size}"
  replayChecked (← closure env stepSixRoots) stepSixRoots

/-- Check the independent arguments first. Replay includes the identification with KMS
and both equivalences with the original assembly equations. -/
def verifyThermal : IO Unit := do
  initSearchPath (← findSysroot)
  let e ← importModules #[{module := `Derivations.StationaryCoherence}] {} 0 (level := .private)
  let env := e.toKernelEnv
  let independent ← closure env thermalIndependent
  for n in equilibriumResults do
    unless (env.find? n).isSome do throw <| IO.userError s!"missing audit name {n}"
    if independent.contains n then throw <| IO.userError s!"thermal uniqueness refers to {n}"
  IO.println s!"thermal uniqueness  roots {thermalIndependent.size}  exclusions {equilibriumResults.size}"
  replayChecked (← closure env thermalRoots) thermalRoots

def verifyComparisons : IO Unit := do
  initSearchPath (← findSysroot)
  let e ← importModules #[{module := `Derivations.ComparisonCascade}] {} 0 (level := .private)
  replayChecked (← closure e.toKernelEnv comparisonRoots) comparisonRoots

def verify (inventory : Bool) : IO Unit := do
  initSearchPath (← findSysroot)
  let e ← importModules #[{module := `Limits}, {module := `Solution}, {module := `Derivations},
    {module := `Cascade}, {module := `Reflection.Consolidation}] {} 0 (level := .private)
  let owners ← localEntries e
  let env := e.toKernelEnv
  inspect env owners
  if inventory then
    IO.println "inventory only, no kernel replay requested"
    return
  let selected ← closure env owners.keysArray
  let alternatives := #[`Equilibrium.Context.all_of_mu_direct, `Compatibility.same_start_of_gram,
    `Physics.each_pair_of_readings, `Physics.raw_answer_direct, `Physics.scored_of_necessary,
    `Physics.Entailment.compare_of_weights, `Physics.Pairing.spectrum_direct,
    `Physics.SignedMass.spectrum_direct, `Physics.Corollaries.everyPattern_direct,
    `Physics.Corollaries.onePairing_of_determination, `Physics.Corollaries.fourDimensions_of_determination,
    `Physics.Corollaries.uniform_complete_of_determination,
    `Physics.Corollaries.stable_complete_of_determination, `Physics.EightCurrent.FromInverse.facts]
  let tests := #[`Physics.determination, `Physics.oneLaw, `Palomar.oneLaw_iff,
      `Physics.equationsFromInference, `Physics.Moments.complete,
      `SignedWords.Packets.determination_of_table, `Return.Operators.simultaneous,
      `Return.Signal.recovery, `Return.Quotient.maxwell,
      `Physics.HiddenAlgebra.stationary, `Physics.RelativeFlow.recovery,
      `Physics.SecondTrace.recover, `Physics.TraceReading.complete,
      `Physics.ThermalTrace.reconstruction, `Physics.HiddenResponse.classify,
      `Physics.FrameTrace.conserved, `Physics.FrameMeeting.nonvacuum,
      `Physics.FibreDynamics.fromRun,
      `Physics.ObserverInverse.recover_nine, `Physics.TidalObservers.complete,
      `Physics.BianchiEvolution.determined, `Physics.Polarization.characteristic,
      `Physics.ModeReading.weight, `Physics.VacuumWave.branching,
      `Physics.Corollaries.completion, `Physics.Corollaries.uniformIndex,
      `Physics.Opposite.balanced_iff, `Physics.Uniform.uniform_only_four,
      `Physics.FixedLambda.vacuum, `Physics.FixedLambda.matter] ++
    quantumRoots ++ furtherRoots ++ stepSixRoots ++ returnRoots ++ thermalRoots ++
    #[`Physics.physical] ++ roots ++
    challengeStages ++ comparisonRoots ++ cascadeRoots ++ scopeRoots ++ gaugeRoots ++ currentRoots ++
    equations ++ cascadeDerivedRoots ++ results.flatten ++ alternatives ++ matterRoots ++ necessityRoots ++ sharedRoots
  replayChecked selected tests.toList.eraseDups.toArray

end Verification

def main (args : List String) : IO Unit := do
  match args with
  | [] => Verification.verify false
  | ["--inventory"] => Verification.verify true
  | ["--quantum-source"] => Verification.verifyQuantum
  | ["--thermal"] => Verification.verifyThermal
  | ["--step-six"] => Verification.verifyStepSix
  | ["--comparisons"] => Verification.verifyComparisons
  | _ => throw <| IO.userError "expected no arguments, --inventory, --quantum-source, --step-six, --thermal or --comparisons"
