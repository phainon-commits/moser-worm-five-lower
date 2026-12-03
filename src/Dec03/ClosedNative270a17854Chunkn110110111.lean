import Dec03.ClosedNative270a17854Rules
open MoserWorm WormCoverage WormCoverage.Historical FifthStrict
set_option maxHeartbeats 0
set_option maxRecDepth 131072
namespace FifthStrict.ClosedNative270a17854
def bn110110111 : Box := [(9432317002704587,14148475504056880),(141484755040568805,169781706048682566),(3537118876014220,7074237752028440),(-6799241983428197,-5439393586742557),(4305441243766194,8610882487532388),(-10878787173485114,0),(0,17221764975064777),(-6799241983428197,-5439393586742557),(0,2152720621883097)]
def tn110110111 : ProofTree := (.split 4 (.split 6 (.split 1 (.leaf rule56) (.leaf rule57)) (.split 1 (.leaf rule58) (.split 0 (.split 2 (.leaf rule1) (.split 7 (.leaf rule1) (.split 5 (.split 8 (.leaf rule120) (.leaf rule1)) (.leaf rule88)))) (.leaf rule1)))) (.split 6 (.leaf rule59) (.split 1 (.split 0 (.split 2 (.leaf rule1) (.split 7 (.leaf rule1) (.leaf rule89))) (.leaf rule1)) (.leaf rule55))))
theorem checkn110110111 : accepted tn110110111 bn110110111 = true := by decide +kernel
theorem strictn110110111 : Excludes bn110110111 := sound tn110110111 bn110110111 checkn110110111
end FifthStrict.ClosedNative270a17854
