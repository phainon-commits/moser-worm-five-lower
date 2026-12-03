import Dec03.SemanticRoute
import CropShard30
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.Chain30
abbrev source := FifthStrict.CropIntegerSnapshot.Block0030_000.source
abbrev target := FifthStrict.CropIntegerSnapshot.Block0030_000.target
/-- Actual part 30, mixed-to-stationary: four source rows, including its checked area branches. -/
theorem carries : SemanticRoute.Carries source target := by
  intro p w hit
  exact FifthStrict.CropShard30.shard p w hit
#print axioms carries
end FifthStrict.CloudRoute.Chain30
