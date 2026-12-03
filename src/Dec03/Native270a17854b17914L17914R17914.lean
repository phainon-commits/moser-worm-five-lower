import Dec03.NativePartition
open MoserWorm WormCoverage WormCoverage.Historical FifthStrict
open FifthStrict.NativePartition
set_option maxHeartbeats 0
set_option maxRecDepth 131072
namespace FifthStrict.Native270a17854b17914
def bxb17914_17914 : Box := [(9432317002704587,14148475504056880),(155633230544625685,169781706048682566),(7074237752028440,14148475504056880),(-21757574346970227,0),(0,8610882487532388),(-21757574346970227,0),(0,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]
def tgb17914_17914 : Plan := (.reject (.corner [⟨⟨42828250522044928,[9, 8, 1, 6, 12]⟩,.terminal⟩,⟨⟨24666751863965696,[9, 8, 1, 6, 7]⟩,.terminal⟩,⟨⟨4562591651917312,[9, 8, 1, 4]⟩,.terminal⟩] (.branch (1,3) (.branch (2,0) .done .done) .done)))
theorem okb17914_17914 : valid tgb17914_17914 bxb17914_17914 = true := by decide +kernel
#print axioms okb17914_17914
end FifthStrict.Native270a17854b17914
