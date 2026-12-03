import Dec03.ClosedNative270a17854Rules
open MoserWorm WormCoverage WormCoverage.Historical FifthStrict
set_option maxHeartbeats 0
set_option maxRecDepth 131072
namespace FifthStrict.ClosedNative270a17854
def bn11010010010 : Box := [(9432317002704587,14148475504056880),(141484755040568805,169781706048682566),(3537118876014220,7074237752028440),(-8159090380113836,-6799241983428197),(2152720621883097,4305441243766194),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-6799241983428197,-5439393586742557),(0,2152720621883097)]
def tn11010010010 : ProofTree := (.split 1 (.split 0 (.split 2 (.leaf rule1) (.split 7 (.leaf rule1) (.split 5 (.split 8 (.leaf rule83) (.leaf rule1)) (.split 8 (.split 4 (.split 3 (.split 6 (.leaf rule47) (.leaf rule109)) (.split 6 (.leaf rule47) (.leaf rule109))) (.split 4 (.split 6 (.leaf rule47) (.split 0 (.leaf rule110) (.leaf rule1))) (.leaf rule47))) (.leaf rule1))))) (.leaf rule1)) (.split 0 (.split 2 (.leaf rule1) (.split 7 (.leaf rule1) (.split 5 (.leaf rule38) (.split 8 (.leaf rule115) (.leaf rule1))))) (.leaf rule1)))
theorem checkn11010010010 : accepted tn11010010010 bn11010010010 = true := by decide +kernel
theorem strictn11010010010 : Excludes bn11010010010 := sound tn11010010010 bn11010010010 checkn11010010010
end FifthStrict.ClosedNative270a17854
