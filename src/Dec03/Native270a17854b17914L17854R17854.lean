import Dec03.NativePartition
open MoserWorm WormCoverage WormCoverage.Historical FifthStrict
open FifthStrict.NativePartition
set_option maxHeartbeats 0
set_option maxRecDepth 131072
namespace FifthStrict.Native270a17854b17914
def bxb17854_17854 : Box := [(9432317002704587,14148475504056880),(141484755040568805,169781706048682566),(0,7074237752028440),(-21757574346970227,0),(0,8610882487532388),(-21757574346970227,0),(0,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]
def tgb17854_17854 : Plan := (.keep 17854)
theorem okb17854_17854 : valid tgb17854_17854 bxb17854_17854 = true := by decide +kernel
#print axioms okb17854_17854
end FifthStrict.Native270a17854b17914
