import Dec03.ClosedNative270a17854Rules
open MoserWorm WormCoverage WormCoverage.Historical FifthStrict
set_option maxHeartbeats 0
set_option maxRecDepth 131072
namespace FifthStrict.ClosedNative270a17854
def bn1101011 : Box := [(9432317002704587,14148475504056880),(141484755040568805,169781706048682566),(3537118876014220,7074237752028440),(-2719696793371279,0),(0,4305441243766194),(-21757574346970227,0),(0,17221764975064777),(-6799241983428197,-5439393586742557),(0,2152720621883097)]
def tn1101011 : ProofTree := (.split 5 (.split 3 (.split 4 (.split 6 (.leaf rule35) (.leaf rule28)) (.split 6 (.split 1 (.split 0 (.leaf rule85) (.leaf rule1)) (.leaf rule36)) (.leaf rule10))) (.leaf rule37)) (.leaf rule34))
theorem checkn1101011 : accepted tn1101011 bn1101011 = true := by decide +kernel
theorem strictn1101011 : Excludes bn1101011 := sound tn1101011 bn1101011 checkn1101011
end FifthStrict.ClosedNative270a17854
