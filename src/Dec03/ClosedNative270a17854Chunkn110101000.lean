import Dec03.ClosedNative270a17854Rules
open MoserWorm WormCoverage WormCoverage.Historical FifthStrict
set_option maxHeartbeats 0
set_option maxRecDepth 131072
namespace FifthStrict.ClosedNative270a17854
def bn110101000 : Box := [(9432317002704587,14148475504056880),(141484755040568805,169781706048682566),(3537118876014220,7074237752028440),(-5439393586742557,-4079545190056918),(0,4305441243766194),(-21757574346970227,-10878787173485114),(0,17221764975064777),(-6799241983428197,-5439393586742557),(0,2152720621883097)]
def tn110101000 : ProofTree := (.split 4 (.split 6 (.split 1 (.split 0 (.leaf rule32) (.leaf rule1)) (.leaf rule31)) (.leaf rule28)) (.split 6 (.split 1 (.split 0 (.split 2 (.leaf rule1) (.split 7 (.leaf rule1) (.split 5 (.leaf rule83) (.split 8 (.split 4 (.split 3 (.split 6 (.leaf rule47) (.leaf rule117)) (.split 6 (.leaf rule47) (.leaf rule117))) (.leaf rule47)) (.leaf rule1))))) (.leaf rule1)) (.split 0 (.split 2 (.leaf rule1) (.split 7 (.leaf rule1) (.split 5 (.leaf rule82) (.leaf rule84)))) (.leaf rule1))) (.leaf rule10)))
theorem checkn110101000 : accepted tn110101000 bn110101000 = true := by decide +kernel
theorem strictn110101000 : Excludes bn110101000 := sound tn110101000 bn110101000 checkn110101000
end FifthStrict.ClosedNative270a17854
