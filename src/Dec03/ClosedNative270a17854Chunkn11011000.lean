import Dec03.ClosedNative270a17854Rules
open MoserWorm WormCoverage WormCoverage.Historical FifthStrict
set_option maxHeartbeats 0
set_option maxRecDepth 131072
namespace FifthStrict.ClosedNative270a17854
def bn11011000 : Box := [(9432317002704587,14148475504056880),(141484755040568805,169781706048682566),(3537118876014220,7074237752028440),(-10878787173485114,-8159090380113836),(4305441243766194,8610882487532388),(-21757574346970227,-10878787173485114),(0,17221764975064777),(-6799241983428197,-5439393586742557),(0,2152720621883097)]
def tn11011000 : ProofTree := (.split 3 (.split 4 (.leaf rule24) (.split 6 (.leaf rule38) (.split 1 (.leaf rule39) (.split 0 (.split 2 (.leaf rule1) (.split 7 (.leaf rule1) (.split 5 (.split 8 (.split 4 (.leaf rule118) (.leaf rule119)) (.leaf rule1)) (.leaf rule20)))) (.leaf rule1))))) (.split 4 (.split 6 (.split 1 (.split 0 (.split 2 (.leaf rule1) (.split 7 (.leaf rule1) (.split 5 (.leaf rule38) (.split 8 (.leaf rule47) (.leaf rule1))))) (.leaf rule1)) (.leaf rule40)) (.leaf rule41)) (.leaf rule42)))
theorem checkn11011000 : accepted tn11011000 bn11011000 = true := by decide +kernel
theorem strictn11011000 : Excludes bn11011000 := sound tn11011000 bn11011000 checkn11011000
end FifthStrict.ClosedNative270a17854
