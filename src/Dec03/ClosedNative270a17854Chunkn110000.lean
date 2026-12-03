import Dec03.ClosedNative270a17854Rules
open MoserWorm WormCoverage WormCoverage.Historical FifthStrict
set_option maxHeartbeats 0
set_option maxRecDepth 131072
namespace FifthStrict.ClosedNative270a17854
def bn110000 : Box := [(9432317002704587,14148475504056880),(141484755040568805,169781706048682566),(3537118876014220,7074237752028440),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-21757574346970227,0),(0,17221764975064777),(-6799241983428197,-5439393586742557),(0,2152720621883097)]
def tn110000 : ProofTree := (.split 3 (.split 5 (.split 3 (.split 4 (.split 6 (.leaf rule2) (.leaf rule3)) (.split 6 (.leaf rule2) (.leaf rule4))) (.split 4 (.split 6 (.leaf rule5) (.leaf rule3)) (.split 6 (.leaf rule2) (.leaf rule4)))) (.leaf rule6)) (.split 5 (.split 3 (.split 4 (.split 6 (.leaf rule7) (.leaf rule3)) (.split 6 (.leaf rule8) (.leaf rule4))) (.split 4 (.split 6 (.leaf rule7) (.leaf rule3)) (.split 6 (.leaf rule9) (.leaf rule10)))) (.leaf rule11)))
theorem checkn110000 : accepted tn110000 bn110000 = true := by decide +kernel
theorem strictn110000 : Excludes bn110000 := sound tn110000 bn110000 checkn110000
end FifthStrict.ClosedNative270a17854
