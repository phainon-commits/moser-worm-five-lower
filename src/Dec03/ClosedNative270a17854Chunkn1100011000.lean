import Dec03.ClosedNative270a17854Rules
open MoserWorm WormCoverage WormCoverage.Historical FifthStrict
set_option maxHeartbeats 0
set_option maxRecDepth 131072
namespace FifthStrict.ClosedNative270a17854
def bn1100011000 : Box := [(9432317002704587,14148475504056880),(141484755040568805,169781706048682566),(3537118876014220,7074237752028440),(-13598483966856393,-12238635570170754),(0,2152720621883097),(-21757574346970227,-10878787173485114),(0,17221764975064777),(-6799241983428197,-5439393586742557),(0,2152720621883097)]
def tn1100011000 : ProofTree := (.split 6 (.split 1 (.split 0 (.split 2 (.leaf rule1) (.split 7 (.leaf rule1) (.split 5 (.split 8 (.split 4 (.leaf rule99) (.split 4 (.split 6 (.leaf rule38) (.leaf rule100)) (.split 6 (.leaf rule38) (.leaf rule4)))) (.leaf rule1)) (.split 8 (.leaf rule101) (.leaf rule1))))) (.leaf rule1)) (.split 0 (.split 2 (.leaf rule1) (.leaf rule7)) (.leaf rule1))) (.leaf rule16))
theorem checkn1100011000 : accepted tn1100011000 bn1100011000 = true := by decide +kernel
theorem strictn1100011000 : Excludes bn1100011000 := sound tn1100011000 bn1100011000 checkn1100011000
end FifthStrict.ClosedNative270a17854
