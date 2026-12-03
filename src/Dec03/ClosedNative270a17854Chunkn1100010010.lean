import Dec03.ClosedNative270a17854Rules
open MoserWorm WormCoverage WormCoverage.Historical FifthStrict
set_option maxHeartbeats 0
set_option maxRecDepth 131072
namespace FifthStrict.ClosedNative270a17854
def bn1100010010 : Box := [(9432317002704587,14148475504056880),(141484755040568805,169781706048682566),(3537118876014220,7074237752028440),(-14958332363542032,-13598483966856393),(0,2152720621883097),(-21757574346970227,-10878787173485114),(0,17221764975064777),(-6799241983428197,-5439393586742557),(0,2152720621883097)]
def tn1100010010 : ProofTree := (.split 6 (.split 1 (.split 0 (.split 2 (.leaf rule1) (.split 7 (.leaf rule1) (.split 5 (.split 8 (.leaf rule95) (.leaf rule1)) (.split 8 (.leaf rule96) (.leaf rule1))))) (.leaf rule1)) (.leaf rule15)) (.leaf rule16))
theorem checkn1100010010 : accepted tn1100010010 bn1100010010 = true := by decide +kernel
theorem strictn1100010010 : Excludes bn1100010010 := sound tn1100010010 bn1100010010 checkn1100010010
end FifthStrict.ClosedNative270a17854
