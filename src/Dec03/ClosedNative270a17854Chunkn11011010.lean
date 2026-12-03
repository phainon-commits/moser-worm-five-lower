import Dec03.ClosedNative270a17854Rules
open MoserWorm WormCoverage WormCoverage.Historical FifthStrict
set_option maxHeartbeats 0
set_option maxRecDepth 131072
namespace FifthStrict.ClosedNative270a17854
def bn11011010 : Box := [(9432317002704587,14148475504056880),(141484755040568805,169781706048682566),(3537118876014220,7074237752028440),(-8159090380113836,-5439393586742557),(4305441243766194,8610882487532388),(-21757574346970227,-10878787173485114),(0,17221764975064777),(-6799241983428197,-5439393586742557),(0,2152720621883097)]
def tn11011010 : ProofTree := (.split 3 (.split 4 (.split 6 (.split 1 (.split 0 (.split 2 (.leaf rule1) (.split 7 (.leaf rule1) (.split 5 (.leaf rule38) (.split 8 (.leaf rule47) (.leaf rule1))))) (.leaf rule1)) (.leaf rule47)) (.leaf rule41)) (.leaf rule48)) (.split 4 (.split 6 (.split 1 (.split 0 (.leaf rule87) (.leaf rule1)) (.leaf rule47)) (.leaf rule41)) (.leaf rule49)))
theorem checkn11011010 : accepted tn11011010 bn11011010 = true := by decide +kernel
theorem strictn11011010 : Excludes bn11011010 := sound tn11011010 bn11011010 checkn11011010
end FifthStrict.ClosedNative270a17854
