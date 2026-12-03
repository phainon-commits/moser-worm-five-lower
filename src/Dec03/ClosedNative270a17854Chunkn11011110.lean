import Dec03.ClosedNative270a17854Rules
open MoserWorm WormCoverage WormCoverage.Historical FifthStrict
set_option maxHeartbeats 0
set_option maxRecDepth 131072
namespace FifthStrict.ClosedNative270a17854
def bn11011110 : Box := [(9432317002704587,14148475504056880),(141484755040568805,169781706048682566),(3537118876014220,7074237752028440),(-2719696793371279,0),(4305441243766194,8610882487532388),(-21757574346970227,-10878787173485114),(0,17221764975064777),(-6799241983428197,-5439393586742557),(0,2152720621883097)]
def tn11011110 : ProofTree := (.split 3 (.split 4 (.split 6 (.leaf rule38) (.leaf rule64)) (.leaf rule65)) (.split 4 (.split 6 (.leaf rule38) (.leaf rule66)) (.leaf rule67)))
theorem checkn11011110 : accepted tn11011110 bn11011110 = true := by decide +kernel
theorem strictn11011110 : Excludes bn11011110 := sound tn11011110 bn11011110 checkn11011110
end FifthStrict.ClosedNative270a17854
