import Dec03.ClosedNative270a17854Rules
open MoserWorm WormCoverage WormCoverage.Historical FifthStrict
set_option maxHeartbeats 0
set_option maxRecDepth 131072
namespace FifthStrict.ClosedNative270a17854
def bn110001000 : Box := [(9432317002704587,14148475504056880),(141484755040568805,169781706048682566),(3537118876014220,7074237752028440),(-16318180760227671,-14958332363542032),(0,4305441243766194),(-21757574346970227,-10878787173485114),(0,17221764975064777),(-6799241983428197,-5439393586742557),(0,2152720621883097)]
def tn110001000 : ProofTree := (.split 4 (.split 6 (.leaf rule12) (.leaf rule13)) (.split 6 (.leaf rule14) (.leaf rule10)))
theorem checkn110001000 : accepted tn110001000 bn110001000 = true := by decide +kernel
theorem strictn110001000 : Excludes bn110001000 := sound tn110001000 bn110001000 checkn110001000
end FifthStrict.ClosedNative270a17854
