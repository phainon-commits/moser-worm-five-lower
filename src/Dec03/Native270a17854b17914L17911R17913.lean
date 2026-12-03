import Dec03.NativePartition
open MoserWorm WormCoverage WormCoverage.Historical FifthStrict
open FifthStrict.NativePartition
set_option maxHeartbeats 0
set_option maxRecDepth 131072
namespace FifthStrict.Native270a17854b17914
def bxb17911_17913 : Box := [(9432317002704587,14148475504056880),(141484755040568805,155633230544625685),(7074237752028440,14148475504056880),(-10878787173485114,0),(4305441243766194,8610882487532388),(-10878787173485114,0),(0,17221764975064777),(-6799241983428197,-5439393586742557),(0,4305441243766194)]
def tgb17911_17913 : Plan := (.split 3 (.split 6 (.reject (.plain [⟨⟨30354277538737152,[1, 6, 7, 12, 0, 9, 8]⟩,(.cut 2 6 true (.side 12 true) .terminal .terminal)⟩,⟨⟨40729763544638464,[8, 1, 11, 6, 4, 7, 12, 9]⟩,(.cut 0 3 true (.side 1 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨973552954552320,[8, 1, 6, 4, 12, 9]⟩,.terminal⟩])) (.reject (.plain [⟨⟨72057594037927936,[6, 7, 12, 9, 8, 1]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩]))) (.reject (.plain [⟨⟨72057594037927936,[8, 1, 6, 4, 7, 9]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩])))
theorem okb17911_17913 : valid tgb17911_17913 bxb17911_17913 = true := by decide +kernel
#print axioms okb17911_17913
end FifthStrict.Native270a17854b17914
