import Dec03.ClosedNative270a17854Rules
open MoserWorm WormCoverage WormCoverage.Historical FifthStrict
set_option maxHeartbeats 0
set_option maxRecDepth 131072
namespace FifthStrict.ClosedNative270a17854
def bn1101001010 : Box := [(9432317002704587,14148475504056880),(141484755040568805,169781706048682566),(3537118876014220,7074237752028440),(-6799241983428197,-5439393586742557),(0,2152720621883097),(-21757574346970227,-10878787173485114),(0,17221764975064777),(-6799241983428197,-5439393586742557),(0,2152720621883097)]
def tn1101001010 : ProofTree := (.split 6 (.split 1 (.split 0 (.split 2 (.leaf rule1) (.split 7 (.leaf rule1) (.split 5 (.leaf rule32) (.leaf rule79)))) (.leaf rule1)) (.split 0 (.leaf rule80) (.leaf rule1))) (.leaf rule28))
theorem checkn1101001010 : accepted tn1101001010 bn1101001010 = true := by decide +kernel
theorem strictn1101001010 : Excludes bn1101001010 := sound tn1101001010 bn1101001010 checkn1101001010
end FifthStrict.ClosedNative270a17854
