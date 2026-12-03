import Dec03.ClosedNative270a17854Rules
open MoserWorm WormCoverage WormCoverage.Historical FifthStrict
set_option maxHeartbeats 0
set_option maxRecDepth 131072
namespace FifthStrict.ClosedNative270a17854
def bn11011001 : Box := [(9432317002704587,14148475504056880),(141484755040568805,169781706048682566),(3537118876014220,7074237752028440),(-10878787173485114,-8159090380113836),(4305441243766194,8610882487532388),(-10878787173485114,0),(0,17221764975064777),(-6799241983428197,-5439393586742557),(0,2152720621883097)]
def tn11011001 : ProofTree := (.split 3 (.leaf rule43) (.split 4 (.split 6 (.leaf rule44) (.leaf rule45)) (.leaf rule46)))
theorem checkn11011001 : accepted tn11011001 bn11011001 = true := by decide +kernel
theorem strictn11011001 : Excludes bn11011001 := sound tn11011001 bn11011001 checkn11011001
end FifthStrict.ClosedNative270a17854
