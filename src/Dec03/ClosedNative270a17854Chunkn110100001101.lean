import Dec03.ClosedNative270a17854Rules
open MoserWorm WormCoverage WormCoverage.Historical FifthStrict
set_option maxHeartbeats 0
set_option maxRecDepth 131072
namespace FifthStrict.ClosedNative270a17854
def bn110100001101 : Box := [(9432317002704587,14148475504056880),(155633230544625685,169781706048682566),(3537118876014220,7074237752028440),(-9518938776799475,-8159090380113836),(2152720621883097,4305441243766194),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-6799241983428197,-5439393586742557),(0,2152720621883097)]
def tn110100001101 : ProofTree := (.split 0 (.split 2 (.leaf rule1) (.split 7 (.leaf rule1) (.split 5 (.leaf rule38) (.split 8 (.split 4 (.split 3 (.leaf rule111) (.split 6 (.leaf rule57) (.leaf rule107))) (.leaf rule47)) (.leaf rule1))))) (.leaf rule1))
theorem checkn110100001101 : accepted tn110100001101 bn110100001101 = true := by decide +kernel
theorem strictn110100001101 : Excludes bn110100001101 := sound tn110100001101 bn110100001101 checkn110100001101
end FifthStrict.ClosedNative270a17854
