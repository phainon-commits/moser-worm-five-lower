import Dec03.ClosedNative270a17854Rules
open MoserWorm WormCoverage WormCoverage.Historical FifthStrict
set_option maxHeartbeats 0
set_option maxRecDepth 131072
namespace FifthStrict.ClosedNative270a17854
def bn110111011 : Box := [(9432317002704587,14148475504056880),(141484755040568805,169781706048682566),(3537118876014220,7074237752028440),(-4079545190056918,-2719696793371279),(4305441243766194,8610882487532388),(-10878787173485114,0),(0,17221764975064777),(-6799241983428197,-5439393586742557),(0,2152720621883097)]
def tn110111011 : ProofTree := (.split 4 (.leaf rule34) (.split 6 (.leaf rule57) (.split 1 (.split 0 (.split 2 (.leaf rule1) (.split 7 (.leaf rule1) (.split 5 (.leaf rule93) (.leaf rule88)))) (.leaf rule1)) (.split 0 (.leaf rule92) (.leaf rule1)))))
theorem checkn110111011 : accepted tn110111011 bn110111011 = true := by decide +kernel
theorem strictn110111011 : Excludes bn110111011 := sound tn110111011 bn110111011 checkn110111011
end FifthStrict.ClosedNative270a17854
