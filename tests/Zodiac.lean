import Zodiac
import Lean

open Lean Elab Command

example : Zodiac.DirectCriterion := Zodiac.direct
example : Zodiac.EndingCriterion := Zodiac.ending
example : Zodiac.NeumanMinimum := Zodiac.neuman

example : Zodiac.Rotation.TwoExclusions := Zodiac.Rotation.twoExclusions
example : Zodiac.Rotation.IsolatedCircle := Zodiac.Rotation.isolatedCircle
example : Zodiac.Rotation.SmallNClass := Zodiac.Rotation.smallNClass
example : Zodiac.Rotation.ExtensionCriterion := Zodiac.Rotation.extension

example : Zodiac.Alphabet.ExactCost := Zodiac.Alphabet.exactCost
example : Zodiac.Alphabet.SixNeeded := Zodiac.Alphabet.sixNeeded
example : Zodiac.Alphabet.SixEnough := Zodiac.Alphabet.sixEnough
example : Zodiac.Alphabet.ThreeNeeded := Zodiac.Alphabet.threeNeeded

example : Zodiac.Inventory.Census := Zodiac.Inventory.census
example : Zodiac.Inventory.TightBound := Zodiac.Inventory.tightBound

example : Zodiac.Clues.UnitExclusions := Zodiac.Clues.unitExclusions

example : Zodiac.Clues.NeumanRotation := Zodiac.Clues.neumanRotation

example : Zodiac.Linkage.Factorization := Zodiac.Linkage.factorization
example : Zodiac.Linkage.Baseline := Zodiac.Linkage.baseline
example : Zodiac.Linkage.WeightedProjection := Zodiac.Linkage.weightedProjection
example : Zodiac.Linkage.RankCutoff := Zodiac.Linkage.rankCutoff
example : Zodiac.Linkage.SharedBias := Zodiac.Linkage.sharedBias
example : Zodiac.Linkage.RepeatedContext := Zodiac.Linkage.repeatedContext

example : Zodiac.Alignment.Observation := Zodiac.Alignment.observation
example : Zodiac.Alignment.UniqueShift := Zodiac.Alignment.uniqueShift
example : Zodiac.Alignment.Population := Zodiac.Alignment.population
example : Zodiac.Alignment.Census := Zodiac.Alignment.census
example : Zodiac.Alignment.Restricted := Zodiac.Alignment.restricted

example : Zodiac.Lapses.Evidence := Zodiac.Lapses.evidence
example : Zodiac.Lapses.Recognition := Zodiac.Lapses.recognition
example : Zodiac.Lapses.FullMinimum := Zodiac.Lapses.fullMinimum
example : Zodiac.Lapses.Tradeoff := Zodiac.Lapses.tradeoff
example : Zodiac.Lapses.UnitPenalty := Zodiac.Lapses.unitPenalty
example : Zodiac.Lapses.Order := Zodiac.Lapses.order
example : Zodiac.Lapses.Prediction := Zodiac.Lapses.prediction
example : Zodiac.Misprint.Classification := Zodiac.Misprint.classification
example : Zodiac.Misprint.CompletePatterns := Zodiac.Misprint.completePatterns
example : Zodiac.Misprint.Consistency := Zodiac.Misprint.consistency
example : Zodiac.Misprint.ExactLetters := Zodiac.Misprint.exactLetters
example : Zodiac.Misprint.CommonLetters := Zodiac.Misprint.commonLetters
example : Zodiac.Misprint.Table := Zodiac.Misprint.table

example : Zodiac.Slots.Bounded := Zodiac.Slots.bounded
example : Zodiac.Slots.PeriodLimit := Zodiac.Slots.periodLimit
example : Zodiac.Slots.TwoFragments := Zodiac.Slots.twoFragments
example : Zodiac.Slots.MatchingCriterion := Zodiac.Slots.matchingCriterion
example : Zodiac.Slots.CrossLetter := Zodiac.Slots.crossLetter
example : Zodiac.Slots.SignBudget := Zodiac.Slots.signBudget
example : Zodiac.Slots.SingleNewSign := Zodiac.Slots.singleNewSign
example : Zodiac.Slots.PatternCost := Zodiac.Slots.patternCost
example : Zodiac.Slots.Incomplete := Zodiac.Slots.incomplete
example : Zodiac.Misprint.OnlyE := Zodiac.Misprint.onlyE
example : Zodiac.Misprint.MissingSigns := Zodiac.Misprint.missingSigns
example : Zodiac.Misprint.Continuation := Zodiac.Misprint.continuation
example : Zodiac.Freedom.Many := Zodiac.Freedom.many
example : Zodiac.Freedom.ManyPhrases := Zodiac.Freedom.manyPhrases
example : Zodiac.Freedom.Lower := Zodiac.Freedom.lower
example : Zodiac.Freedom.Phrases := Zodiac.Freedom.phrases
example : Zodiac.Search.Global := Zodiac.Search.global
example : Zodiac.Search.MissingMass := Zodiac.Search.missingMass
example : Zodiac.Completion.Canonical := Zodiac.Completion.canonical
example : Zodiac.Completion.Characterization := Zodiac.Completion.characterization
example : Zodiac.Completion.Restricted := Zodiac.Completion.restricted
example : Zodiac.Alternation.PairCriterion := Zodiac.Alternation.pairCriterion
example : Zodiac.Alternation.SpanCriterion := Zodiac.Alternation.spanCriterion
example : Zodiac.Alternation.KeyCriterion := Zodiac.Alternation.keyCriterion
example : Zodiac.Counting.Total := Zodiac.Counting.total
example : Zodiac.Counting.AddedPhrase := Zodiac.Counting.addedPhrase

example : Zodiac.Columns.Observation := Zodiac.Columns.observation
example : Zodiac.Columns.Shared := Zodiac.Columns.shared
example : Zodiac.Columns.Cost := Zodiac.Columns.cost
example : Zodiac.Columns.Partial := Zodiac.Columns.partialResult

example : Zodiac.Agreement.Optimal := Zodiac.Agreement.optimal
example : Zodiac.Agreement.Characterization := Zodiac.Agreement.characterization

example : Zodiac.Tail.Weak := Zodiac.Tail.weak
example : Zodiac.Tail.Counts := Zodiac.Tail.counts

example : Zodiac.Capacities.Intersection := Zodiac.Capacities.intersection
example : Zodiac.Capacities.Census := Zodiac.Capacities.census
example : Zodiac.Capacities.Support := Zodiac.Capacities.support

example : Zodiac.Placement.Census := Zodiac.Placement.census
example : Zodiac.Placement.Both := Zodiac.Placement.both
example : Zodiac.Placement.Leaders := Zodiac.Placement.checked

example : Zodiac.Separators.Private := Zodiac.Separators.privateCycle
example : Zodiac.Separators.Characterization := Zodiac.Separators.characterization
example : Zodiac.Separators.Pattern := Zodiac.Separators.pattern
example : Zodiac.Separators.MissingI := Zodiac.Separators.missingI
example : Zodiac.Separators.EveryStart := Zodiac.Separators.everyStart
example : Zodiac.Separators.FramedCost 1 := Zodiac.Separators.framedCost

example : Zodiac.Partial.Criterion := Zodiac.Partial.criterion
example : Zodiac.Partial.Deletions := Zodiac.Partial.deletions

example : Zodiac.Framed.Classification := Zodiac.Framed.classification
example : Zodiac.Framed.ExceptionalStart := Zodiac.Framed.exceptionalStart
example : Zodiac.Framed.Census := Zodiac.Framed.census

example : Zodiac.Framed.InitialLetters := Zodiac.Framed.initialLetters
example : Zodiac.Framed.InitialCount := Zodiac.Framed.initialCount

example : Zodiac.Components.Compose := Zodiac.Components.compose
example : Zodiac.Components.Union := Zodiac.Components.union
example : Zodiac.Components.Combine := Zodiac.Components.combine
example : Zodiac.Components.ExactBelow := Zodiac.Components.exactBelow
example : Zodiac.Components.Threshold := Zodiac.Components.threshold
example : Zodiac.Components.CombineFlags := Zodiac.Components.combineFlags
example : Zodiac.Components.Additive := Zodiac.Components.additive
example : Zodiac.Components.Prune := Zodiac.Components.prune

example : Zodiac.Reversal.File := Zodiac.Reversal.file
example : Zodiac.Reversal.SelfInverse := Zodiac.Reversal.selfInverse
example : Zodiac.Reversal.General := Zodiac.Reversal.general
example : Zodiac.Reversal.First := Zodiac.Reversal.first
example : Zodiac.Reversal.Alternative := Zodiac.Reversal.alternative
example : Zodiac.Reversal.PublicCosts := Zodiac.Reversal.publicCosts
example : Zodiac.Reversal.ShortCosts := Zodiac.Reversal.shortCosts

example : Zodiac.Interior.Compatibility := Zodiac.Interior.compatibility
example : Zodiac.Interior.Four := Zodiac.Interior.four
example : Zodiac.Interior.Characterization := Zodiac.Interior.characterization
example : Zodiac.Interior.Adjacent := Zodiac.Interior.adjacent

example : Zodiac.Interior.Predecessor := Zodiac.Interior.predecessor
example : Zodiac.Interior.Restrictions := Zodiac.Interior.restrictions
example : Zodiac.Interior.Minimal := Zodiac.Interior.minimal

example : Zodiac.Interior.Census := Zodiac.Interior.census

example : Zodiac.Profiles.General := Zodiac.Profiles.general
example : Zodiac.Profiles.Thirteen := Zodiac.Profiles.thirteen

example : Zodiac.Interior.Complete := Zodiac.Interior.complete

example : Zodiac.Interior.Classification := Zodiac.Interior.classification
example : Zodiac.Interior.Forced := Zodiac.Interior.forced

example : Zodiac.Spelling.Basis := Zodiac.Spelling.basis
example : Zodiac.Spelling.Filter := Zodiac.Spelling.filter
example : Zodiac.Spelling.Restoration := Zodiac.Spelling.restoration
example : Zodiac.Spelling.Reference := Zodiac.Spelling.reference
example : Zodiac.Spelling.Deletion := Zodiac.Spelling.deletion

example : Zodiac.Spelling.Example.Unique := Zodiac.Spelling.Example.unique

example : Zodiac.Multiplicity.Variable := Zodiac.Multiplicity.variableBound
example : Zodiac.Multiplicity.Regular := Zodiac.Multiplicity.regular
example : Zodiac.Multiplicity.Control := Zodiac.Multiplicity.control

example : Zodiac.Catalog.Classification := Zodiac.Catalog.classification
example : Zodiac.Catalog.Facets := Zodiac.Catalog.facets
example : Zodiac.Catalog.Minimal := Zodiac.Catalog.minimal
example : Zodiac.Catalog.Least := Zodiac.Catalog.least

example : Zodiac.Grid.Product := Zodiac.Grid.product
example : Zodiac.Grid.Coffee := Zodiac.Grid.coffee

example : Zodiac.Appearances.Frequency := Zodiac.Appearances.frequency
example : Zodiac.Appearances.Inversion := Zodiac.Appearances.inversion
example : Zodiac.Appearances.Both := Zodiac.Appearances.both

example : Zodiac.Narrow.Exact := Zodiac.Narrow.exactRows
example : Zodiac.Narrow.Count := Zodiac.Narrow.count

example : Zodiac.Mixture.Bayes := Zodiac.Mixture.bayes
example : Zodiac.Mixture.Retention := Zodiac.Mixture.retention
example : Zodiac.Mixture.Failure := Zodiac.Mixture.failure

example : Zodiac.Spacing.Emission := Zodiac.Spacing.emission
example : Zodiac.Spacing.Join := Zodiac.Spacing.join
example : Zodiac.Spacing.Hidden := Zodiac.Spacing.hidden
example : Zodiac.Spacing.Marginal := Zodiac.Spacing.marginal

example : Zodiac.Spacing.Suffix := Zodiac.Spacing.suffix
example : Zodiac.Spacing.SumBound := Zodiac.Spacing.sumBound
example : Zodiac.Spacing.Certified := Zodiac.Spacing.certified

example : Zodiac.Spacing.Normalization := Zodiac.Spacing.normalization

example : Zodiac.Blind.Optimal := Zodiac.Blind.optimal
example : Zodiac.Blind.Selection := Zodiac.Blind.selection

example : Zodiac.Boxes.Emission := Zodiac.Boxes.emission
example : Zodiac.Boxes.Disjoint := Zodiac.Boxes.disjoint
example : Zodiac.Boxes.Gain := Zodiac.Boxes.gain

example : Zodiac.Covering.Shape := Zodiac.Covering.shape
example : Zodiac.Covering.Avoidance := Zodiac.Covering.avoidance
example : Zodiac.Covering.Complete := Zodiac.Covering.complete
example : Zodiac.Covering.Minimal := Zodiac.Covering.minimal

example : Zodiac.Choices.Family := Zodiac.Choices.family
example : Zodiac.Choices.Census := Zodiac.Choices.census
example : Zodiac.Choices.Essential := Zodiac.Choices.essential

example : Zodiac.Bounds.Arc := Zodiac.Bounds.arc
example : Zodiac.Bounds.Compose := Zodiac.Bounds.compose
example : Zodiac.Bounds.Paths := Zodiac.Bounds.paths
example : Zodiac.Bounds.Wide := Zodiac.Bounds.wide
example : Zodiac.Bounds.Floor := Zodiac.Bounds.floor

example : Zodiac.Panel.Filtering := Zodiac.Panel.filtering
example : Zodiac.Panel.Separated := Zodiac.Panel.separated
example : Zodiac.Panel.Count := Zodiac.Panel.count
example : Zodiac.Panel.CoreCount := Zodiac.Panel.coreCount

example : Zodiac.Repairs.Interval := Zodiac.Repairs.interval
example : Zodiac.Repairs.Saturated := Zodiac.Repairs.saturated
example : Zodiac.Repairs.Sharp := Zodiac.Repairs.sharp
example : Zodiac.Repairs.Circle := Zodiac.Repairs.circle
example : Zodiac.Repairs.Example := Zodiac.Repairs.examplePhrase

example : Zodiac.Sites.Necessary := Zodiac.Sites.necessary
example : Zodiac.Sites.Full := Zodiac.Sites.full

example : Zodiac.Sites.Classification := Zodiac.Sites.classification
example : Zodiac.Sites.Defeat := Zodiac.Sites.defeat

example : Zodiac.Regions.Outside := Zodiac.Regions.outside
example : Zodiac.Regions.Difference := Zodiac.Regions.stripCount
example : Zodiac.Regions.Partition := Zodiac.Regions.partition
example : Zodiac.Regions.First := Zodiac.Regions.first
example : Zodiac.Regions.Sum := Zodiac.Regions.sum
example : Zodiac.Regions.Correct := Zodiac.Regions.correct
example : Zodiac.Regions.Conflict := Zodiac.Regions.conflict
example : Zodiac.Regions.Combination := Zodiac.Regions.combination
example : Zodiac.Regions.Monotone := Zodiac.Regions.monotone
example : Zodiac.Regions.WithBase := Zodiac.Regions.withBase
example : Zodiac.Regions.Unique := Zodiac.Regions.unique
example : Zodiac.Regions.Distinguish := Zodiac.Regions.distinguish
example : Zodiac.Regions.Tagged := Zodiac.Regions.tagged

example : Zodiac.Orders.Inverse := Zodiac.Orders.inverse
example : Zodiac.Orders.Population := Zodiac.Orders.population
example : Zodiac.Orders.Fixed := Zodiac.Orders.fixed
example : Zodiac.Orders.Routes := Zodiac.Orders.routes

example : Zodiac.Symmetry.Rigidity := Zodiac.Symmetry.rigidity
example : Zodiac.Symmetry.Edges := Zodiac.Symmetry.edges
example : Zodiac.Symmetry.Fingerprint := Zodiac.Symmetry.fingerprint

example : Zodiac.Swap.Count := Zodiac.Swap.count
example : Zodiac.Swap.Criterion := Zodiac.Swap.criterion

example : Zodiac.Swap.Retained := Zodiac.Swap.retained
example : Zodiac.Swap.Units := Zodiac.Swap.units

example : Zodiac.Distance.Complete := Zodiac.Distance.complete
example : Zodiac.Distance.Labelings := Zodiac.Distance.labelings
example : Zodiac.Distance.Separate := Zodiac.Distance.separate
example : Zodiac.Distance.Closest := Zodiac.Distance.closest

example : Zodiac.Anchors.Barriers := Zodiac.Anchors.barriers
example : Zodiac.Anchors.Six := Zodiac.Anchors.six
example : Zodiac.Anchors.Eleven := Zodiac.Anchors.eleven
example : Zodiac.Anchors.Thirteen := Zodiac.Anchors.thirteen

example : Zodiac.Anchors.PairForcesWindow := Zodiac.Anchors.pairForcesWindow
example : Zodiac.Anchors.Choices := Zodiac.Anchors.choices

example : Zodiac.Anchors.Ordinary := Zodiac.Anchors.counts

example : Zodiac.Anchors.WindowSet := Zodiac.Anchors.windows
example : Zodiac.Anchors.Alternatives := Zodiac.Anchors.alternatives

example : Zodiac.Anchors.Classification := Zodiac.Anchors.classification
example : Zodiac.Anchors.Spectrum := Zodiac.Anchors.spectrum

example : Zodiac.Turns.Limits := Zodiac.Turns.limits
example : Zodiac.Turns.Minima := Zodiac.Turns.minima

example : Zodiac.Turns.Necessary := Zodiac.Turns.necessary
example : Zodiac.Turns.Criterion := Zodiac.Turns.criterion
example : Zodiac.Turns.Count := Zodiac.Turns.count
example : Zodiac.Turns.Spots := Zodiac.Turns.spots
example : Zodiac.Turns.Three := Zodiac.Turns.threeSkips
example : Zodiac.Turns.Sizes := Zodiac.Turns.sizes

example : Zodiac.Phrasing.Split := Zodiac.Phrasing.split
example : Zodiac.Phrasing.NoInteraction := Zodiac.Phrasing.noInteraction
example : Zodiac.Phrasing.Marginals := Zodiac.Phrasing.marginals

example : Zodiac.Only.Nearest := Zodiac.Only.nearest
example : Zodiac.Only.Forced := Zodiac.Only.forced
example : Zodiac.Only.Places := Zodiac.Only.places
example : Zodiac.Only.Retain := Zodiac.Only.retained

example : Zodiac.Only.Tight := Zodiac.Only.tight
example : Zodiac.Only.Letters := Zodiac.Only.letters

example : Zodiac.Free.ExactRule := Zodiac.Free.rule
example : Zodiac.Free.Individual := Zodiac.Free.individual
example : Zodiac.Free.Total := Zodiac.Free.total

example : Zodiac.Pruning.Projection := Zodiac.Pruning.projection
example : Zodiac.Pruning.Costs := Zodiac.Pruning.costs
example : Zodiac.Pruning.Necessary := Zodiac.Pruning.necessary
example : Zodiac.Pruning.Completion := Zodiac.Pruning.completion
example : Zodiac.Pruning.Feasible := Zodiac.Pruning.feasible

example : Zodiac.Competition.Distance := Zodiac.Competition.distance
example : Zodiac.Competition.Unrestricted := Zodiac.Competition.unrestricted
example : Zodiac.Competition.Scanned := Zodiac.Competition.scanned
example : Zodiac.Competition.Coverage := Zodiac.Competition.coverage
example : Zodiac.Competition.Census := Zodiac.Competition.census

example : Zodiac.Numbers.First := Zodiac.Numbers.first
example : Zodiac.Numbers.Second := Zodiac.Numbers.second
example : Zodiac.Numbers.Minimum := Zodiac.Numbers.minimum

example : Zodiac.Numbers.Count := Zodiac.Numbers.count
example : Zodiac.Numbers.Edges := Zodiac.Numbers.edges

example : Zodiac.Precedence.Geometry := Zodiac.Precedence.geometry
example : Zodiac.Precedence.Exclusion := Zodiac.Precedence.exclusion
example : Zodiac.Precedence.Minimum := Zodiac.Precedence.minimum

example : Zodiac.Precedence.Enough := Zodiac.Precedence.enough

example : Zodiac.Precedence.Criterion := Zodiac.Precedence.criterion
example : Zodiac.Precedence.Totals := Zodiac.Precedence.totals

example : Zodiac.Planting.Calibration := Zodiac.Planting.calibration
example : Zodiac.Planting.Bound := Zodiac.Planting.bound

example : Zodiac.Substitution.Coefficient := Zodiac.Substitution.coefficient
example : Zodiac.Substitution.Product := Zodiac.Substitution.product
example : Zodiac.Substitution.Normalized := Zodiac.Substitution.normalized

example : Zodiac.Intervals.Fixed := Zodiac.Intervals.fixed

example : Zodiac.Intervals.GapCriterion := Zodiac.Intervals.gapCriterion

example : Zodiac.Intervals.Spacing := Zodiac.Intervals.spacing

example : Zodiac.Intervals.OverlapBound := Zodiac.Intervals.overlapBound
example : Zodiac.Intervals.LongCounts := Zodiac.Intervals.longCounts
example : Zodiac.Intervals.ShortCounts := Zodiac.Intervals.shortCounts
example : Zodiac.Intervals.SourceMatch := Zodiac.Intervals.sourceMatch

example : Zodiac.Intervals.ComparePrinted := Zodiac.Intervals.comparePrinted

example : Zodiac.Typos.Paths := Zodiac.Typos.necessaryPaths
example : Zodiac.Typos.Readings := Zodiac.Typos.readings
example : Zodiac.Typos.Escape := Zodiac.Typos.escape
example : Zodiac.Typos.Price := Zodiac.Typos.price

example : Zodiac.Prefix.Forced := Zodiac.Prefix.forced
example : Zodiac.Prefix.Four := Zodiac.Prefix.four
example : Zodiac.Prefix.Three := Zodiac.Prefix.three
example : Zodiac.Prefix.Totals := Zodiac.Prefix.totals

example : Zodiac.Diagonal.Route := Zodiac.Diagonal.route
example : Zodiac.Diagonal.Native := Zodiac.Diagonal.native
example : Zodiac.Diagonal.Cluster := Zodiac.Diagonal.cluster
example : Zodiac.Diagonal.Singles := Zodiac.Diagonal.singles

example : Zodiac.Emission.Partition := Zodiac.Emission.partition
example : Zodiac.Emission.Restart := Zodiac.Emission.restart
example : Zodiac.Emission.ProbabilityLaw := Zodiac.Emission.probabilityLaw
example : Zodiac.Emission.Forward := Zodiac.Emission.forward

example : Zodiac.Emission.OrbitSymmetry := Zodiac.Emission.orbitSymmetry
example : Zodiac.Emission.StepReversal := Zodiac.Emission.stepReversal

example : Zodiac.Emission.Cardinalities := Zodiac.Emission.cardinalities
example : Zodiac.Emission.Tie := Zodiac.Emission.tie
example : Zodiac.Emission.SpecificAlignment := Zodiac.Emission.specificAlignment

example : Zodiac.Emission.UniformWeight := Zodiac.Emission.uniformWeight
example : Zodiac.Emission.LabelSplit := Zodiac.Emission.labelSplit
example : Zodiac.Emission.Exchange := Zodiac.Emission.exchange

example : Zodiac.Emission.ASlot := Zodiac.Emission.aSlot
example : Zodiac.Emission.Phases := Zodiac.Emission.phases

example : Zodiac.Emission.WheelCount := Zodiac.Emission.wheelCount
example : Zodiac.Emission.Combined := Zodiac.Emission.combined

example : Zodiac.Marginal.Spacing := Zodiac.Marginal.spacing
example : Zodiac.Marginal.Coverage := Zodiac.Marginal.coverage
example : Zodiac.Marginal.Triple := Zodiac.Marginal.triple
example : Zodiac.Marginal.Exclusion := Zodiac.Marginal.exclusion
example : Zodiac.Marginal.Entire := Zodiac.Marginal.entire

example : Zodiac.Emission.Recomputation := Zodiac.Emission.recomputation

example : Zodiac.Marginal.StateReduction := Zodiac.Marginal.stateReduction
example : Zodiac.Marginal.Evidence := Zodiac.Marginal.evidence

example : Zodiac.Marginal.BlockParameterization := Zodiac.Marginal.blockParameterization
example : Zodiac.Marginal.CueEffect := Zodiac.Marginal.cueEffect

example : Zodiac.Marginal.OnlyOne := Zodiac.Marginal.onlyOne
example : Zodiac.Marginal.RejectAnchors := Zodiac.Marginal.rejectAnchors
example : Zodiac.Marginal.RepairSites := Zodiac.Marginal.repairSites
example : Zodiac.Marginal.CompleteRepair := Zodiac.Marginal.completeRepair

example : Zodiac.Marginal.DegreeLimit := Zodiac.Marginal.degreeLimit
example : Zodiac.Marginal.CoefficientRule := Zodiac.Marginal.coefficientRule
example : Zodiac.Marginal.UniformAverage := Zodiac.Marginal.uniformAverage

example : Zodiac.Emission.SingleLikelihood := Zodiac.Emission.singleLikelihood
example : Zodiac.Emission.Reweighting := Zodiac.Emission.reweighting
example : Zodiac.Emission.Switch := Zodiac.Emission.switch
example : Zodiac.Emission.Scaling := Zodiac.Emission.scaling

example : Zodiac.Marginal.ExactRepairs := Zodiac.Marginal.exactRepairs
example : Zodiac.Marginal.CountRepairs := Zodiac.Marginal.countRepairs

example : Zodiac.Marginal.LinkTest := Zodiac.Marginal.linkTest
example : Zodiac.Marginal.Determines := Zodiac.Marginal.determines
example : Zodiac.Marginal.Possibilities := Zodiac.Marginal.possibilities
example : Zodiac.Marginal.UniqueExtension := Zodiac.Marginal.uniqueExtension
example : Zodiac.Marginal.SlotCounts := Zodiac.Marginal.slotCounts

example : Zodiac.Marginal.Decomposition := Zodiac.Marginal.decomposition
example : Zodiac.Marginal.AllGroups := Zodiac.Marginal.allGroups

example : Zodiac.Marginal.Tensor.Feasible := Zodiac.Marginal.Tensor.feasible
example : Zodiac.Marginal.Tensor.Factorization := Zodiac.Marginal.Tensor.factorization
example : Zodiac.Marginal.Tensor.ExactProduct := Zodiac.Marginal.Tensor.exactProduct
example : Zodiac.Marginal.Tensor.Bound := Zodiac.Marginal.Tensor.bound

example : Zodiac.Marginal.Recovery.Average := Zodiac.Marginal.Recovery.average
example : Zodiac.Marginal.Recovery.Formula := Zodiac.Marginal.Recovery.formula
example : Zodiac.Marginal.Recovery.Displacement := Zodiac.Marginal.Recovery.displacement
example : Zodiac.Marginal.Recovery.Excess := Zodiac.Marginal.Recovery.excess

example : Zodiac.Emission.Capacity.Marginalization := Zodiac.Emission.Capacity.marginalization
example : Zodiac.Emission.Capacity.UpdateRule := Zodiac.Emission.Capacity.updateRule
example : Zodiac.Emission.Capacity.ShortInvariant := Zodiac.Emission.Capacity.shortInvariant

example : Zodiac.Marginal.Leaders.Feasibility := Zodiac.Marginal.Leaders.feasibility
example : Zodiac.Marginal.Leaders.FrameCount := Zodiac.Marginal.Leaders.frameCount
example : Zodiac.Marginal.Leaders.Separation := Zodiac.Marginal.Leaders.separation
example : Zodiac.Marginal.Leaders.RowTotal := Zodiac.Marginal.Leaders.rowTotal
example : Zodiac.Marginal.Leaders.Pruning := Zodiac.Marginal.Leaders.pruning

example : Zodiac.Marginal.Ordering.Sites := Zodiac.Marginal.Ordering.sites
example : Zodiac.Marginal.Ordering.Census := Zodiac.Marginal.Ordering.census
example : Zodiac.Marginal.Ordering.Weights := Zodiac.Marginal.Ordering.weights
example : Zodiac.Marginal.Ordering.Rearrangement := Zodiac.Marginal.Ordering.rearrangement

example : Zodiac.Marginal.Ordering.KnownOrders := Zodiac.Marginal.Ordering.knownOrders
example : Zodiac.Marginal.Ordering.Partition := Zodiac.Marginal.Ordering.partition
example : Zodiac.Marginal.Ordering.Original := Zodiac.Marginal.Ordering.original

example : Zodiac.Marginal.Coincidence.Locations := Zodiac.Marginal.Coincidence.locations
example : Zodiac.Marginal.Coincidence.Extension := Zodiac.Marginal.Coincidence.extension
example : Zodiac.Marginal.Coincidence.Equivalence := Zodiac.Marginal.Coincidence.equivalence
example : Zodiac.Marginal.Coincidence.Formula := Zodiac.Marginal.Coincidence.formula
example : Zodiac.Marginal.Coincidence.Population := Zodiac.Marginal.Coincidence.population

example : Zodiac.Marginal.Coincidence.Unrestricted := Zodiac.Marginal.Coincidence.unrestricted
example : Zodiac.Marginal.Coincidence.Prescribed := Zodiac.Marginal.Coincidence.prescribed
example : Zodiac.Marginal.Coincidence.Odds := Zodiac.Marginal.Coincidence.odds
example : Zodiac.Marginal.Coincidence.Examples := Zodiac.Marginal.Coincidence.examples
example : Zodiac.Marginal.Coincidence.Reading := Zodiac.Marginal.Coincidence.reading

example : Zodiac.Ends.Inverse := Zodiac.Ends.inverse
example : Zodiac.Ends.Distances := Zodiac.Ends.distances
example : Zodiac.Ends.Choices := Zodiac.Ends.choices
example : Zodiac.Ends.Chronology := Zodiac.Ends.chronology
example : Zodiac.Ends.Exchanges := Zodiac.Ends.exchanges
example : Zodiac.Ends.Labelings := Zodiac.Ends.labelings
example : Zodiac.Ends.Denominators := Zodiac.Ends.denominators

example : Zodiac.Ends.FixedPositions := Zodiac.Ends.fixedPositions
example : Zodiac.Ends.Blank := Zodiac.Ends.blank
example : Zodiac.Ends.Distinguish := Zodiac.Ends.distinguish

example : Zodiac.Ends.Frame := Zodiac.Ends.frame
example : Zodiac.Ends.Mismatch := Zodiac.Ends.mismatch

example : Zodiac.Ends.SeparateMarks := Zodiac.Ends.separated
example : Zodiac.Ends.Rebuild := Zodiac.Ends.rebuild

example : Zodiac.Ends.Minimum := Zodiac.Ends.minimum
example : Zodiac.Ends.Historical := Zodiac.Ends.historicalRebuild
example : Zodiac.Ends.MaskSizes := Zodiac.Ends.maskSizes

example : Zodiac.Ends.Connection := Zodiac.Ends.connection
example : Zodiac.Ends.Five := Zodiac.Ends.fiveExact
example : Zodiac.Ends.CountFive := Zodiac.Ends.countFive

example : Zodiac.Ends.Moves := Zodiac.Ends.moves

example : Zodiac.Marginal.Tensor.Shifted.Move := Zodiac.Marginal.Tensor.Shifted.move
example : Zodiac.Marginal.Tensor.Shifted.Factorization := Zodiac.Marginal.Tensor.Shifted.factorization
example : Zodiac.Marginal.Tensor.Shifted.ExactProduct := Zodiac.Marginal.Tensor.Shifted.exactProduct
example : Zodiac.Marginal.Tensor.Shifted.JointBound := Zodiac.Marginal.Tensor.Shifted.jointBound

example : Zodiac.Ends.PriorPatterns := Zodiac.Ends.priorPatterns

example : Zodiac.Runs.Limits := Zodiac.Runs.limits
example : Zodiac.Runs.Attained := Zodiac.Runs.attained
example : Zodiac.Runs.Classification := Zodiac.Runs.classification

example : Zodiac.Runs.TwelveSites := Zodiac.Runs.twelveSites
example : Zodiac.Runs.BothSites := Zodiac.Runs.bothSites

example : Zodiac.Runs.OneBreak := Zodiac.Runs.oneBreak
example : Zodiac.Runs.OneSkip := Zodiac.Runs.oneSkip
example : Zodiac.Runs.TightSizes := Zodiac.Runs.tightSizes

example : Zodiac.Runs.RobustThree := Zodiac.Runs.robustThree
example : Zodiac.Runs.RobustCounts := Zodiac.Runs.robustCounts

example : Zodiac.Window.Limit := Zodiac.Window.limit
example : Zodiac.Window.Pairs := Zodiac.Window.pairs
example : Zodiac.Window.Extension := Zodiac.Window.extension
example : Zodiac.Window.Variable := Zodiac.Window.variableKey

example : Zodiac.Window.Counts := Zodiac.Window.counts

example : Zodiac.Window.PairTotals := Zodiac.Window.pairTotals

example : Zodiac.Inverse.GapTheorem := Zodiac.Inverse.gapTheorem
example : Zodiac.Inverse.Decode := Zodiac.Inverse.decode
example : Zodiac.Inverse.Recovery := Zodiac.Inverse.recovery

example : Zodiac.Inverse.Passage := Zodiac.Inverse.spellings

example : Zodiac.Terms.Exact := Zodiac.Terms.exactPlaces
example : Zodiac.Terms.ForwardSwap := Zodiac.Terms.swapPlaces

example : Zodiac.Terms.Repeated := Zodiac.Terms.repeated
example : Zodiac.Terms.Since := Zodiac.Terms.sinceOnly

example : Zodiac.Terms.Lower := Zodiac.Terms.lower
example : Zodiac.Terms.Tight := Zodiac.Terms.tight

example : Zodiac.Truncation.BranchBound := Zodiac.Truncation.branchBound
example : Zodiac.Truncation.ExactBound := Zodiac.Truncation.exactBound
example : Zodiac.Truncation.Truncated := Zodiac.Truncation.truncated
example : Zodiac.Truncation.ListCutoff := Zodiac.Truncation.listCutoff
example : Zodiac.Truncation.Approximation := Zodiac.Truncation.approximation
example : Zodiac.Truncation.VariationCount := Zodiac.Truncation.variationCount

example : Zodiac.Truncation.Grid := Zodiac.Truncation.gridBound
example : Zodiac.Truncation.ExactFloor := Zodiac.Truncation.exactFloor
example : Zodiac.Truncation.PowerBounds := Zodiac.Truncation.powerBounds
example : Zodiac.Truncation.Millionth := Zodiac.Truncation.millionth

example : Zodiac.Terms.Three := Zodiac.Terms.three
example : Zodiac.Terms.ForcedLetters := Zodiac.Terms.forcedLetters

example : Zodiac.Terms.OneLink := Zodiac.Terms.oneLink
example : Zodiac.Terms.Fourth := Zodiac.Terms.fourth
example : Zodiac.Terms.Singular := Zodiac.Terms.singular
example : Zodiac.Terms.Excludes := Zodiac.Terms.excludes
example : Zodiac.Terms.BothForms := Zodiac.Terms.bothForms

example : Zodiac.Projection.Criterion := Zodiac.Projection.criterion
example : Zodiac.Projection.Cardinalities := Zodiac.Projection.cardinalities

example : Zodiac.Projection.FourSites := Zodiac.Projection.fourSites
example : Zodiac.Projection.Crossings := Zodiac.Projection.crossings

example : Zodiac.Amend.SingleD := Zodiac.Amend.singleD
example : Zodiac.Amend.ThreeSuffice := Zodiac.Amend.threeSuffice

example : Zodiac.Amend.SingleC := Zodiac.Amend.singleC
example : Zodiac.Amend.NewN := Zodiac.Amend.newN
example : Zodiac.Amend.SingleH := Zodiac.Amend.singleH
example : Zodiac.Amend.FullRule := Zodiac.Amend.fullRule

example : Zodiac.Omission.Outcome := Zodiac.Omission.outcome
example : Zodiac.Omission.OmissionOnly := Zodiac.Omission.omissionOnly
example : Zodiac.Omission.Reduction := Zodiac.Omission.reduction
example : Zodiac.Omission.ExtraShape := Zodiac.Omission.extraShape

example : Zodiac.Census.SubstitutionTotals := Zodiac.Census.substitutionTotals
example : Zodiac.Census.AdditionalTotals := Zodiac.Census.additionalTotals
example : Zodiac.Census.EditTotals := Zodiac.Census.editTotals

example : Zodiac.Alternatives.Increase := Zodiac.Alternatives.increase
example : Zodiac.Alternatives.Forties := Zodiac.Alternatives.forties
example : Zodiac.Alternatives.Joint := Zodiac.Alternatives.joint
example : Zodiac.Alternatives.Near := Zodiac.Alternatives.near
example : Zodiac.Alternatives.Replacement := Zodiac.Alternatives.replacement
example : Zodiac.Alternatives.Optimal := Zodiac.Alternatives.optimal

example : Zodiac.Exchanges.Limits := Zodiac.Exchanges.limits
example : Zodiac.Exchanges.Totals := Zodiac.Exchanges.totals
example : Zodiac.Exchanges.Reversible := Zodiac.Exchanges.reversible
example : Zodiac.Exchanges.Balance := Zodiac.Exchanges.balance
example : Zodiac.Exchanges.Classification := Zodiac.Exchanges.classification

example : Zodiac.Grammar.Alignment := Zodiac.Grammar.alignment
example : Zodiac.Grammar.Classification := Zodiac.Grammar.classification
example : Zodiac.Grammar.Conjunction := Zodiac.Grammar.conjunction
example : Zodiac.Grammar.Sizes := Zodiac.Grammar.sizes

example : Zodiac.Forward.Classification := Zodiac.Forward.classification
example : Zodiac.Forward.Tight := Zodiac.Forward.tight
example : Zodiac.Forward.Count := Zodiac.Forward.count

example : Zodiac.Conjunction.Criterion := Zodiac.Conjunction.criterion
example : Zodiac.Conjunction.Totals := Zodiac.Conjunction.totals
example : Zodiac.Conjunction.Separation := Zodiac.Conjunction.separation

example : Zodiac.Ambiguity.All := Zodiac.Ambiguity.allCases
example : Zodiac.Ambiguity.Distribution := Zodiac.Ambiguity.distribution
example : Zodiac.Ambiguity.Exhaustion := Zodiac.Ambiguity.exhaustion

example : Zodiac.Attestation.Classification := Zodiac.Attestation.classification
example : Zodiac.Attestation.Readings := Zodiac.Attestation.readings
example : Zodiac.Attestation.Change := Zodiac.Attestation.change

example : Zodiac.Outside.Shapes := Zodiac.Outside.shapes
example : Zodiac.Outside.Opening := Zodiac.Outside.opening
example : Zodiac.Outside.Closing := Zodiac.Outside.closing
example : Zodiac.Outside.Extra := Zodiac.Outside.extra
example : Zodiac.Outside.Survival := Zodiac.Outside.survival
example : Zodiac.Outside.Narrowing := Zodiac.Outside.narrowing

example : Zodiac.Unlink.Classification := Zodiac.Unlink.classification
example : Zodiac.Unlink.Only := Zodiac.Unlink.only
example : Zodiac.Unlink.Error := Zodiac.Unlink.error

example : Zodiac.Unlink.Forced := Zodiac.Unlink.forced
example : Zodiac.Unlink.Incompatible := Zodiac.Unlink.incompatible

example : Zodiac.Sections.Returned := Zodiac.Sections.returned
example : Zodiac.Sections.Tokens := Zodiac.Sections.tokens
example : Zodiac.Sections.Eighteen := Zodiac.Sections.eighteen
example : Zodiac.Sections.Size := Zodiac.Sections.size
example : Zodiac.Sections.Condition := Zodiac.Sections.condition
example : Zodiac.Sections.Count := Zodiac.Sections.count

example : Zodiac.Local.Budget := Zodiac.Local.budget
example : Zodiac.Local.Restriction := Zodiac.Local.restriction
example : Zodiac.Local.Applies := Zodiac.Local.applies
example : Zodiac.Local.Alone := Zodiac.Local.classification
example : Zodiac.Local.Irredundant := Zodiac.Local.irredundant

example : Zodiac.Controls.Consistency := Zodiac.Controls.consistency
example : Zodiac.Controls.Coverage := Zodiac.Controls.coverage
example : Zodiac.Controls.Rejection := Zodiac.Controls.rejection

example : Zodiac.Floating.Criterion := Zodiac.Floating.criterion
example : Zodiac.Floating.Bound := Zodiac.Floating.bound
example : Zodiac.Floating.Sharp := Zodiac.Floating.sharp

example : Zodiac.Floating.Reduced := Zodiac.Floating.reduced
example : Zodiac.Floating.Optimal := Zodiac.Floating.optimal

example : Zodiac.Whole.Exact := Zodiac.Whole.exactExclusion
example : Zodiac.Whole.Restriction := Zodiac.Whole.restriction
example : Zodiac.Whole.NoFirst := Zodiac.Whole.noFirst
example : Zodiac.Whole.TotalSources := Zodiac.Whole.totalSources
example : Zodiac.Whole.TotalReadings := Zodiac.Whole.totalReadings
example : Zodiac.Whole.Initial := Zodiac.Whole.initial

example : Zodiac.Connected.Obstruction := Zodiac.Connected.obstruction
example : Zodiac.Connected.NoRotation := Zodiac.Connected.noRotation
example : Zodiac.Connected.Sharp := Zodiac.Connected.sharp
example : Zodiac.Connected.Census := Zodiac.Connected.census

example : Zodiac.Overlap.Constraint := Zodiac.Overlap.constraint
example : Zodiac.Overlap.Equivalence := Zodiac.Overlap.equivalence
example : Zodiac.Overlap.Injective := Zodiac.Overlap.injective
example : Zodiac.Overlap.Reduction := Zodiac.Overlap.reduction

example : Zodiac.Exempt.Classification := Zodiac.Exempt.classification
example : Zodiac.Exempt.Distinct := Zodiac.Exempt.distinct
example : Zodiac.Exempt.Additive := Zodiac.Exempt.additive
example : Zodiac.Exempt.Lower := Zodiac.Exempt.lower
example : Zodiac.Exempt.Census := Zodiac.Exempt.census

example : Zodiac.Copied.Necessary := Zodiac.Copied.necessary
example : Zodiac.Copied.Attained := Zodiac.Copied.attained
example : Zodiac.Copied.Classification := Zodiac.Copied.classification
example : Zodiac.Copied.Counts := Zodiac.Copied.counts

example : Zodiac.Diagnosis.Coverage := Zodiac.Diagnosis.coverage
example : Zodiac.Diagnosis.Cut := Zodiac.Diagnosis.cut
example : Zodiac.Diagnosis.Robust := Zodiac.Diagnosis.robust
example : Zodiac.Diagnosis.Reject := Zodiac.Diagnosis.reject
example : Zodiac.Diagnosis.Attained := Zodiac.Diagnosis.attained
example : Zodiac.Diagnosis.Exact := Zodiac.Diagnosis.classification
example : Zodiac.Diagnosis.FalsePositive := Zodiac.Diagnosis.falsePositive

example : Zodiac.Twins.Characterization := Zodiac.Twins.characterization
example : Zodiac.Twins.Invariance := Zodiac.Twins.invariance
example : Zodiac.Twins.UniquePair := Zodiac.Twins.uniquePair
example : Zodiac.Twins.Endpoints := Zodiac.Twins.endpoints

example : Zodiac.Retention.CountLimit := Zodiac.Retention.countLimit
example : Zodiac.Retention.Period := Zodiac.Retention.period
example : Zodiac.Retention.Rule := Zodiac.Retention.rule
example : Zodiac.Retention.AndReadings := Zodiac.Retention.andReadings
example : Zodiac.Retention.Survivors := Zodiac.Retention.survivors
example : Zodiac.Retention.Nine := Zodiac.Retention.nine
example : Zodiac.Retention.Flexible := Zodiac.Retention.flexible
example : Zodiac.Retention.FreeExact := Zodiac.Retention.freeExact
example : Zodiac.Retention.FreeAltered := Zodiac.Retention.freeAltered
example : Zodiac.Retention.Lists := Zodiac.Retention.lists

example : Zodiac.Keyboard.Moments := Zodiac.Keyboard.moments
example : Zodiac.Keyboard.Recovery := Zodiac.Keyboard.recovery
example : Zodiac.Keyboard.Historical := Zodiac.Keyboard.historical
example : Zodiac.Keyboard.Chances := Zodiac.Keyboard.chances

example : Zodiac.LastRow.EndExclusion := Zodiac.LastRow.endExclusion
example : Zodiac.LastRow.Classification := Zodiac.LastRow.classification
example : Zodiac.LastRow.Examples := Zodiac.LastRow.examples
example : Zodiac.LastRow.Relaxed := Zodiac.LastRow.relaxed
example : Zodiac.LastRow.Pins := Zodiac.LastRow.pins
example : Zodiac.LastRow.Printed := Zodiac.LastRow.printed
example : Zodiac.LastRow.Both := Zodiac.LastRow.both

example : Zodiac.Visible.Exhaustion := Zodiac.Visible.exhaustion
example : Zodiac.Visible.Short := Zodiac.Visible.short
example : Zodiac.Visible.Calibration := Zodiac.Visible.calibration
example : Zodiac.Visible.Family := Zodiac.Visible.family

example : Zodiac.Flips.Physical := Zodiac.Flips.physical
example : Zodiac.Flips.Individual := Zodiac.Flips.individual

example : Zodiac.Survivor.Attained := Zodiac.Survivor.attained
example : Zodiac.Survivor.Domains := Zodiac.Survivor.domains
example : Zodiac.Survivor.Robust := Zodiac.Survivor.robust
example : Zodiac.Survivor.Counts := Zodiac.Survivor.counts

example : Zodiac.Transfer.Exact := Zodiac.Transfer.exactResult
example : Zodiac.Transfer.Classification := Zodiac.Transfer.classification
example : Zodiac.Transfer.Complete := Zodiac.Transfer.completeResult

example : Zodiac.Correction.Necessary := Zodiac.Correction.necessary
example : Zodiac.Correction.Sufficient := Zodiac.Correction.sufficient
example : Zodiac.Correction.Exclusive := Zodiac.Correction.exclusive

example : Zodiac.Correction.Geometry := Zodiac.Correction.classification
example : Zodiac.Correction.Primary := Zodiac.Correction.primary
example : Zodiac.Correction.Link := Zodiac.Correction.link
example : Zodiac.Correction.Blocks := Zodiac.Correction.blocks

run_cmd do
  let env ← getEnv
  let allowed := #[``propext, ``Quot.sound, ``Classical.choice]
  let mut count : Nat := 0
  for (name, decl) in env.constants do
    if !(`Zodiac).isPrefixOf name then continue
    if decl.isAxiom then throwError "Unexpected axiom {name}"
    if !decl.isTheorem then continue
    let dependencies ← collectAxioms name
    for ax in dependencies do
      unless allowed.contains ax do
        throwError "{name} depends on {ax}"
    count := count + 1
  logInfo m!"Audited {count} theorems in Zodiac"
