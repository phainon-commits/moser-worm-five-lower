import Dec03.ClosedNative270a17854Rules
open MoserWorm WormCoverage WormCoverage.Historical FifthStrict
set_option maxHeartbeats 0
set_option maxRecDepth 131072
namespace FifthStrict.ClosedNative270a17854
def bn0 : Box := [(9432317002704587,14148475504056880),(141484755040568805,169781706048682566),(0,3537118876014220),(-21757574346970227,0),(0,8610882487532388),(-21757574346970227,0),(0,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]
def tn0 : ProofTree := (.leaf rule1)
theorem checkn0 : accepted tn0 bn0 = true := by decide +kernel
theorem strictn0 : Excludes bn0 := sound tn0 bn0 checkn0
end FifthStrict.ClosedNative270a17854
