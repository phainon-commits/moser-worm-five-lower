import Dec03.NativePartition
open MoserWorm WormCoverage WormCoverage.Historical FifthStrict
open FifthStrict.NativePartition
set_option maxHeartbeats 0
set_option maxRecDepth 131072
namespace FifthStrict.Native270a17854b17914
def bxb17862_17867 : Box := [(9432317002704587,14148475504056880),(141484755040568805,155633230544625685),(7074237752028440,14148475504056880),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-21757574346970227,-10878787173485114),(0,17221764975064777),(-6799241983428197,-5439393586742557),(0,4305441243766194)]
def tgb17862_17867 : Plan := (.split 8 (.split 6 (.reject (.plain [⟨⟨72057594037927936,[8, 1, 6, 4, 7, 9]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩])) (.split 1 (.reject (.plain [⟨⟨72057594037927936,[9, 8, 1, 6, 7]⟩,.terminal⟩])) (.reject (.plain [⟨⟨72057594037927936,[9, 8, 1, 6, 7]⟩,.terminal⟩])))) (.split 1 (.reject (.plain [⟨⟨22571789736192512,[8, 1, 11, 4, 7, 9]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨32879102991040256,[2, 1, 11, 4, 12, 9]⟩,.terminal⟩,⟨⟨16606701310695168,[2, 1, 6, 4, 7, 0]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩])) (.split 6 (.reject (.plain [⟨⟨72057594037927936,[8, 1, 6, 4, 7, 9]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩])) (.reject (.plain [⟨⟨72057594037927936,[7, 9, 8, 1, 11, 6]⟩,.terminal⟩])))))
theorem okb17862_17867 : valid tgb17862_17867 bxb17862_17867 = true := by decide +kernel
#print axioms okb17862_17867
end FifthStrict.Native270a17854b17914
