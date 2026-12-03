import Dec03.ClosedNative270a17854Rules
open MoserWorm WormCoverage WormCoverage.Historical FifthStrict
set_option maxHeartbeats 0
set_option maxRecDepth 131072
namespace FifthStrict.ClosedNative270a17854
def bn11001 : Box := [(9432317002704587,14148475504056880),(141484755040568805,169781706048682566),(3537118876014220,7074237752028440),(-21757574346970227,-10878787173485114),(4305441243766194,8610882487532388),(-21757574346970227,0),(0,17221764975064777),(-6799241983428197,-5439393586742557),(0,2152720621883097)]
def tn11001 : ProofTree := (.split 3 (.split 3 (.split 5 (.split 3 (.split 4 (.split 6 (.leaf rule2) (.leaf rule4)) (.leaf rule18)) (.split 4 (.split 6 (.split 1 (.split 0 (.split 2 (.leaf rule1) (.split 7 (.leaf rule1) (.split 5 (.split 8 (.leaf rule108) (.leaf rule1)) (.leaf rule75)))) (.leaf rule1)) (.leaf rule19)) (.leaf rule4)) (.leaf rule20))) (.leaf rule21)) (.split 5 (.leaf rule22) (.leaf rule6))) (.split 3 (.split 5 (.leaf rule23) (.leaf rule11)) (.split 5 (.leaf rule24) (.leaf rule25))))
theorem checkn11001 : accepted tn11001 bn11001 = true := by decide +kernel
theorem strictn11001 : Excludes bn11001 := sound tn11001 bn11001 checkn11001
end FifthStrict.ClosedNative270a17854
