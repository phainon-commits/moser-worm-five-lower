import Dec03.ClosedNative270a17854Rules
open MoserWorm WormCoverage WormCoverage.Historical FifthStrict
set_option maxHeartbeats 0
set_option maxRecDepth 131072
namespace FifthStrict.ClosedNative270a17854
def bn110111111 : Box := [(9432317002704587,14148475504056880),(141484755040568805,169781706048682566),(3537118876014220,7074237752028440),(-1359848396685640,0),(4305441243766194,8610882487532388),(-10878787173485114,0),(0,17221764975064777),(-6799241983428197,-5439393586742557),(0,2152720621883097)]
def tn110111111 : ProofTree := (.split 4 (.split 6 (.split 1 (.leaf rule68) (.leaf rule57)) (.split 1 (.split 0 (.split 2 (.leaf rule1) (.split 7 (.leaf rule1) (.split 5 (.leaf rule94) (.leaf rule58)))) (.leaf rule1)) (.split 0 (.split 2 (.leaf rule1) (.split 7 (.leaf rule1) (.split 5 (.split 8 (.split 4 (.leaf rule124) (.split 4 (.leaf rule125) (.split 6 (.leaf rule126) (.leaf rule127)))) (.leaf rule1)) (.split 8 (.split 4 (.leaf rule128) (.leaf rule34)) (.leaf rule1))))) (.leaf rule1)))) (.split 6 (.leaf rule57) (.leaf rule34)))
theorem checkn110111111 : accepted tn110111111 bn110111111 = true := by decide +kernel
theorem strictn110111111 : Excludes bn110111111 := sound tn110111111 bn110111111 checkn110111111
end FifthStrict.ClosedNative270a17854
