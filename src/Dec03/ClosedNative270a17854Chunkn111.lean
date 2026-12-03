import Dec03.ClosedNative270a17854Rules
open MoserWorm WormCoverage WormCoverage.Historical FifthStrict
set_option maxHeartbeats 0
set_option maxRecDepth 131072
namespace FifthStrict.ClosedNative270a17854
def bn111 : Box := [(9432317002704587,14148475504056880),(141484755040568805,169781706048682566),(3537118876014220,7074237752028440),(-21757574346970227,0),(0,8610882487532388),(-21757574346970227,0),(0,17221764975064777),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]
def tn111 : ProofTree := (.leaf rule1)
theorem checkn111 : accepted tn111 bn111 = true := by decide +kernel
theorem strictn111 : Excludes bn111 := sound tn111 bn111 checkn111
end FifthStrict.ClosedNative270a17854
