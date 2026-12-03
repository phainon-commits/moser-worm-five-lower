import Dec03.ClosedNative270a17854Rules
open MoserWorm WormCoverage WormCoverage.Historical FifthStrict
set_option maxHeartbeats 0
set_option maxRecDepth 131072
namespace FifthStrict.ClosedNative270a17854
def bn11011100 : Box := [(9432317002704587,14148475504056880),(141484755040568805,169781706048682566),(3537118876014220,7074237752028440),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388),(-21757574346970227,-10878787173485114),(0,17221764975064777),(-6799241983428197,-5439393586742557),(0,2152720621883097)]
def tn11011100 : ProofTree := (.split 3 (.split 4 (.split 6 (.leaf rule60) (.leaf rule41)) (.leaf rule61)) (.split 4 (.split 6 (.leaf rule60) (.leaf rule62)) (.leaf rule63)))
theorem checkn11011100 : accepted tn11011100 bn11011100 = true := by decide +kernel
theorem strictn11011100 : Excludes bn11011100 := sound tn11011100 bn11011100 checkn11011100
end FifthStrict.ClosedNative270a17854
