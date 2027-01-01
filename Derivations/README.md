# Derivations

[The cascade](../CASCADE.md) · [Collected statements](../Derivations.lean) · [What mass measures](../docs/MassAndGravity.md)

[Law](#the-law-and-its-entries) · [Measurements](#modes-and-measurements) · [Geometry](#geometry-motion-and-sources) · [Fields](#fields-and-interactions)

## The law and its entries

| Topic | Proof modules |
| --- | --- |
| Determination of the table and law | [Corollaries](Corollaries.lean) · [Entries](Entries.lean) · [128 first entries per scale](Entries.lean#L327-L343) · [PairReturn](PairReturn.lean) · [LawReturn](LawReturn.lean) |
| Equivalence and universality | [Comparison](Comparison.lean) · [ComparisonCascade](ComparisonCascade.lean) · [Universality](Universality.lean) · [Scope](../Cascade.lean) |
| Comparisons at each entry | [ScoreComparison](ScoreComparison.lean) · [VacuumComparison](VacuumComparison.lean) · [RadialComparison](RadialComparison.lean) · [ScalarRecovery](ScalarRecovery.lean) · [PlaneComparison](PlaneComparison.lean) |
| Occupation comparison | [OccupationComparison](OccupationComparison.lean) |
| Weights and the pairing | [Opposite](Opposite.lean) · [Weights](Weights.lean) · [Alike](Alike.lean) |
| Four dimensions | [FourDimensions](FourDimensions.lean) · [OneVacuum](OneVacuum.lean) |
| Thermal states and their defining equations | [ThermalReturn](ThermalReturn.lean) · [ThermalTrace](ThermalTrace.lean) · [HorizonFlow](HorizonFlow.lean) · [HorizonModes](HorizonModes.lean) |
| Reconstruction from thermal measurements | [Proof guide](../docs/ThermalReconstruction.md) · [OccupationRecords](OccupationRecords.lean) · [OccupationSymmetry](OccupationSymmetry.lean) · [ResonantMoments](ResonantMoments.lean) · [FlowSymmetry](FlowSymmetry.lean) · [ThermalReconstruction](ThermalReconstruction.lean) · [StationaryCoherence](StationaryCoherence.lean) |
| Frequency and mass measurements | [BeatSpectrum](BeatSpectrum.lean) · [BeatMass](BeatMass.lean) · [SignedMass](SignedMass.lean) · [MassReading](MassReading.lean) · [Dirac](Dirac.lean) |

## Modes and measurements

| Topic | Proof modules |
| --- | --- |
| Reconstruction of the eight modes | [FourteenEvents](FourteenEvents.lean) · [Moments](Moments.lean) · [EventMoments](EventMoments.lean) · [SecondTrace](SecondTrace.lean) · [SplitMoments](SplitMoments.lean) |
| Information hidden from the currents | [HiddenAlgebra](HiddenAlgebra.lean) · [Stress](Stress.lean) · [HiddenResponse](HiddenResponse.lean) · [BeforeReading](BeforeReading.lean) · [CrossChecks](CrossChecks.lean) |
| Measurements along null directions | [NullData](NullData.lean) · [NullInverse](NullInverse.lean) · [NullEinstein](NullEinstein.lean) · [TraceReading](TraceReading.lean) · [TraceResponse](TraceResponse.lean) · [MatterDuality](MatterDuality.lean) |
| Changes of observer | [ObserverMetric](ObserverMetric.lean) · [FrameSigns](FrameSigns.lean) · [ObserverData](ObserverData.lean) · [ObserverInverse](ObserverInverse.lean) · [ObserverResponse](ObserverResponse.lean) |
| Reconstruction of the tidal field | [TidalSample](TidalSample.lean) · [TidalScan](TidalScan.lean) · [TidalOrbit](TidalOrbit.lean) · [TidalObservers](TidalObservers.lean) · [ModeReading](ModeReading.lean) |

## Geometry, motion and sources

| Topic | Proof modules |
| --- | --- |
| Geometries and horizons | [Gravity](Gravity.lean) · [Horizons](Horizons.lean) · [Cylinder](Cylinder.lean) · [StaticCylinder](StaticCylinder.lean) · [ExpandingCylinder](ExpandingCylinder.lean) |
| Planes, frames and connections | [PlaneConnection](PlaneConnection.lean) · [PatchConnection](PatchConnection.lean) · [ConnectionIdentity](ConnectionIdentity.lean) · [FrameMeeting](FrameMeeting.lean) |
| Curvature evolution | [CurvatureJet](CurvatureJet.lean) · [CurvatureTransport](CurvatureTransport.lean) · [CurvatureDynamics](CurvatureDynamics.lean) · [BianchiEvolution](BianchiEvolution.lean) · [HiddenConnection](HiddenConnection.lean) · [HiddenTransport](HiddenTransport.lean) |
| Propagation of gravitational waves | [WaveSymbol](WaveSymbol.lean) · [Polarization](Polarization.lean) · [VacuumWave](VacuumWave.lean) |
| Curvature and sources | [FixedLambda](FixedLambda.lean) · [Backreaction](Backreaction.lean) · [GravityFlow](GravityFlow.lean) · [MetricTime](MetricTime.lean) · [FrameTrace](FrameTrace.lean) · [ScaleRigidity](ScaleRigidity.lean) |
| The matter correction in step 6 | [StepSixAlgebra](StepSixAlgebra.lean) · [StepSixMatter](StepSixMatter.lean) |
| The source of the radius | [QuantumSource](QuantumSource.lean) · [SourceEvolution](SourceEvolution.lean) · [InverseSource](InverseSource.lean) |
| Temperature dependence of the source | [ThermalProbe](ThermalProbe.lean) · [ThermalSource](ThermalSource.lean) · [ThermalGeometry](ThermalGeometry.lean) |

## Fields and interactions

| Topic | Proof modules |
| --- | --- |
| Charges and representations | [Pairing](Pairing.lean) · [ChargeLink](ChargeLink.lean) · [Chiral](Chiral.lean) · [Higgs](Higgs.lean) · [DoubletMap](DoubletMap.lean) |
| Mutual sources | [Waves](Waves.lean) · [Feedback](Feedback.lean) · [GaugeFeedback](GaugeFeedback.lean) · [Joint](Joint.lean) · [MassivePair](MassivePair.lean) |
| Evolution of the gauge field and doublet | [YangMills](YangMills.lean) · [GaugePulse](GaugePulse.lean) · [ChargedFlow](ChargedFlow.lean) · [DoubletFlow](DoubletFlow.lean) |
| Clocks and projections | [ClockProjection](ClockProjection.lean) · [Settling](Settling.lean) · [Rotation](Rotation.lean) · [RotatedPair](RotatedPair.lean) · [RotatedTransport](RotatedTransport.lean) |
| Information preserved by projection | [AmbientOrbit](AmbientOrbit.lean) · [BeforeProjection](BeforeProjection.lean) · [FluidProjection](FluidProjection.lean) · [SlotOrbit](SlotOrbit.lean) · [SpinOrbit](SpinOrbit.lean) · [Precession](Precession.lean) |
| Operator evolution | [Operators](Operators.lean) · [FibreDynamics](FibreDynamics.lean) · [Coherence](Coherence.lean) · [RelativeFlow](RelativeFlow.lean) · [SignedEvolution](SignedEvolution.lean) |
| Mass, clocks and dilution | [MassWork](MassWork.lean) · [MassClock](MassClock.lean) · [MassExpansion](MassExpansion.lean) |
| Matter stress and gravity | [MassTrace](MassTrace.lean) · [CommonCoupling](CommonCoupling.lean) · [MassExchange](MassExchange.lean) |
| A coupled solution on the round chart | [MassGeometry](MassGeometry.lean) · [MassCosmos](MassCosmos.lean) |
| Gauge mass and scalar equilibria | [ElectroweakMass](ElectroweakMass.lean) · [MassScale](MassScale.lean) |
| Equivalence and active mass | [DustMotion](DustMotion.lean) · [StaticDust](StaticDust.lean) · [FreeFallTest](FreeFallTest.lean) · [ActiveMass](ActiveMass.lean) |
| Persistent mass and potential bounds | [PersistentMass](PersistentMass.lean) · [BeatCalibration](BeatCalibration.lean) · [StablePotential](StablePotential.lean) |
| Family spectra and the weak angle | [FamilyMass](FamilyMass.lean) · [FamilyTrace](FamilyTrace.lean) · [KineticNormalization](KineticNormalization.lean) |
| [Shared mass profiles](../docs/SharedMass.md) | [MassSections](MassSections.lean) · [SpectralRatios](SpectralRatios.lean) · [SharedDoublet](SharedDoublet.lean) |
| Individual and averaged response | [RadialFreedom](RadialFreedom.lean) · [MassResponse](MassResponse.lean) · [TraceFreedom](TraceFreedom.lean) · [ScalarFluctuation](ScalarFluctuation.lean) |
| Scalar forces and coupled matter | [RadialFall](RadialFall.lean) · [SpinorLift](SpinorLift.lean) · [ScalarPulse](ScalarPulse.lean) · [ScalarCharge](ScalarCharge.lean) |
| Four-mode Bell correlations | [VacuumBell](VacuumBell.lean) |
| Transport equations and limits | [Transport](Transport.lean) · [ResolvedTransport](ResolvedTransport.lean) · [AdvectedFlow](AdvectedFlow.lean) · [CollisionOrbit](CollisionOrbit.lean) · [KineticFlow](KineticFlow.lean) · [SignedLimit](SignedLimit.lean) |

The Lake target for [Entries](Entries.lean) and its dependencies is `lake build +Derivations.Entries:olean`.
