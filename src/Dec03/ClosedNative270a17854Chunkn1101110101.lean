import Dec03.ClosedNative270a17854Rules
open MoserWorm WormCoverage WormCoverage.Historical FifthStrict
set_option maxHeartbeats 0
set_option maxRecDepth 131072
namespace FifthStrict.ClosedNative270a17854
def bn1101110101 : Box := [(9432317002704587,14148475504056880),(141484755040568805,169781706048682566),(3537118876014220,7074237752028440),(-5439393586742557,-4079545190056918),(6458161865649291,8610882487532388),(-10878787173485114,0),(0,17221764975064777),(-6799241983428197,-5439393586742557),(0,2152720621883097)]
def tn1101110101 : ProofTree := (.split 6 (.leaf rule57) (.split 1 (.split 0 (.split 2 (.leaf rule1) (.split 7 (.leaf rule1) (.split 5 (.split 8 (.leaf rule58) (.leaf rule1)) (.leaf rule91)))) (.leaf rule1)) (.split 0 (.leaf rule92) (.leaf rule1))))
theorem checkn1101110101 : accepted tn1101110101 bn1101110101 = true := by decide +kernel
theorem strictn1101110101 : Excludes bn1101110101 := sound tn1101110101 bn1101110101 checkn1101110101
end FifthStrict.ClosedNative270a17854
