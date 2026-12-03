import Dec03.NativePartition
open MoserWorm WormCoverage WormCoverage.Historical FifthStrict
open FifthStrict.NativePartition
set_option maxHeartbeats 0
set_option maxRecDepth 131072
namespace FifthStrict.Native270a17854b17914
def bxb17893_17900 : Box := [(9432317002704587,14148475504056880),(141484755040568805,155633230544625685),(7074237752028440,14148475504056880),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-10878787173485114,0),(0,17221764975064777),(-8159090380113836,-6799241983428197),(0,4305441243766194)]
def tgb17893_17900 : Plan := (.split 8 (.split 2 (.reject (.plain [⟨⟨57462260389076736,[9, 2, 1, 4, 12]⟩,.terminal⟩,⟨⟨14595333648851200,[4, 12, 9, 2, 10, 1]⟩,.terminal⟩])) (.split 3 (.split 6 (.reject (.plain [⟨⟨72057594037927936,[8, 1, 6, 4, 7, 12, 9]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩])) (.split 4 (.reject (.plain [⟨⟨72057594037927936,[1, 6, 7, 12, 9, 2]⟩,.terminal⟩])) (.reject (.plain [⟨⟨72057594037927936,[8, 1, 6, 4, 7, 12]⟩,(.cut 0 2 true (.side 1 true) .terminal .terminal)⟩])))) (.split 3 (.split 6 (.reject (.plain [⟨⟨72057594037927936,[8, 1, 6, 4, 7, 9]⟩,.terminal⟩])) (.reject (.plain [⟨⟨36332604008869632,[9, 8, 1, 6, 7]⟩,.terminal⟩,⟨⟨23371238605493760,[9, 2, 1, 4, 12]⟩,.terminal⟩,⟨⟨6841610141288960,[9, 1, 6, 4, 12]⟩,.terminal⟩,⟨⟨5512141282275584,[1, 6, 4, 12, 0, 2]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩]))) (.reject (.corner [⟨⟨72057594037927936,[9, 8, 1, 6, 4, 7, 12]⟩,(.cut 1 5 true (.side 1 true) .terminal .terminal)⟩] .done))))) (.reject (.corner [⟨⟨66934536255451392,[9, 2, 1, 4, 12]⟩,.terminal⟩,⟨⟨3397310846620416,[8, 1, 6, 4, 12]⟩,.terminal⟩,⟨⟨1725746935856128,[9, 1, 6, 4]⟩,.terminal⟩] (.branch (0,3) (.branch (2,0) .done (.branch (2,3) .done (.branch (0,0) .done .done))) .done))))
theorem okb17893_17900 : valid tgb17893_17900 bxb17893_17900 = true := by decide +kernel
#print axioms okb17893_17900
end FifthStrict.Native270a17854b17914
