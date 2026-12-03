import Dec03.ClosedNative270a17854Rules
open MoserWorm WormCoverage WormCoverage.Historical FifthStrict
set_option maxHeartbeats 0
set_option maxRecDepth 131072
namespace FifthStrict.ClosedNative270a17854
def bn1100011011 : Box := [(9432317002704587,14148475504056880),(141484755040568805,169781706048682566),(3537118876014220,7074237752028440),(-12238635570170754,-10878787173485114),(2152720621883097,4305441243766194),(-21757574346970227,-10878787173485114),(0,17221764975064777),(-6799241983428197,-5439393586742557),(0,2152720621883097)]
def tn1100011011 : ProofTree := (.split 6 (.split 1 (.split 0 (.split 2 (.leaf rule1) (.split 7 (.leaf rule1) (.split 5 (.split 8 (.split 4 (.split 3 (.split 6 (.leaf rule83) (.leaf rule104)) (.leaf rule105)) (.leaf rule38)) (.leaf rule1)) (.split 8 (.split 4 (.leaf rule96) (.split 4 (.split 6 (.leaf rule106) (.leaf rule107)) (.split 6 (.leaf rule106) (.leaf rule107)))) (.leaf rule1))))) (.leaf rule1)) (.split 0 (.leaf rule74) (.leaf rule1))) (.leaf rule10))
theorem checkn1100011011 : accepted tn1100011011 bn1100011011 = true := by decide +kernel
theorem strictn1100011011 : Excludes bn1100011011 := sound tn1100011011 bn1100011011 checkn1100011011
end FifthStrict.ClosedNative270a17854
