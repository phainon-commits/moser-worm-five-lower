import Dec03.NativePartition
open MoserWorm WormCoverage WormCoverage.Historical FifthStrict
open FifthStrict.NativePartition
set_option maxHeartbeats 0
set_option maxRecDepth 131072
namespace FifthStrict.Native270a17854b17914
def bxb17868_17871 : Box := [(9432317002704587,14148475504056880),(141484755040568805,155633230544625685),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-10878787173485114,0),(0,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]
def tgb17868_17871 : Plan := (.split 6 (.split 4 (.split 5 (.reject (.plain [⟨⟨57321638601290752,[8, 1, 6, 4, 12, 9]⟩,.terminal⟩,⟨⟨12408512369776384,[2, 1, 6, 4]⟩,.terminal⟩,⟨⟨2327443066860800,[2, 1, 6, 12]⟩,.terminal⟩])) (.reject (.plain [⟨⟨72057594037927936,[8, 1, 6, 4, 12, 9]⟩,.terminal⟩]))) (.reject (.plain [⟨⟨72057594037927936,[8, 1, 6, 4, 12, 9]⟩,.terminal⟩]))) (.reject (.plain [⟨⟨72057594037927936,[2, 1, 6, 4, 0]⟩,.terminal⟩])))
theorem okb17868_17871 : valid tgb17868_17871 bxb17868_17871 = true := by decide +kernel
#print axioms okb17868_17871
end FifthStrict.Native270a17854b17914
