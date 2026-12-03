import Dec03.NativePartition
open MoserWorm WormCoverage WormCoverage.Historical FifthStrict
open FifthStrict.NativePartition
set_option maxHeartbeats 0
set_option maxRecDepth 131072
namespace FifthStrict.Native270a17854b17914
def bxb17901_17901 : Box := [(9432317002704587,14148475504056880),(141484755040568805,155633230544625685),(7074237752028440,14148475504056880),(-5439393586742557,0),(0,8610882487532388),(-10878787173485114,0),(0,17221764975064777),(-8159090380113836,-6799241983428197),(0,4305441243766194)]
def tgb17901_17901 : Plan := (.reject (.plain [⟨⟨69229576184104192,[9, 2, 1, 4, 12]⟩,.terminal⟩,⟨⟨2828017853823744,[9, 1, 4, 12]⟩,.terminal⟩]))
theorem okb17901_17901 : valid tgb17901_17901 bxb17901_17901 = true := by decide +kernel
#print axioms okb17901_17901
end FifthStrict.Native270a17854b17914
