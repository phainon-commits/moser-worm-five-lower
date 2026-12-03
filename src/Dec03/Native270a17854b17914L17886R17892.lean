import Dec03.NativePartition
open MoserWorm WormCoverage WormCoverage.Historical FifthStrict
open FifthStrict.NativePartition
set_option maxHeartbeats 0
set_option maxRecDepth 131072
namespace FifthStrict.Native270a17854b17914
def bxb17886_17892 : Box := [(9432317002704587,14148475504056880),(141484755040568805,155633230544625685),(7074237752028440,14148475504056880),(-10878787173485114,0),(0,8610882487532388),(-21757574346970227,-10878787173485114),(0,17221764975064777),(-6799241983428197,-5439393586742557),(0,4305441243766194)]
def tgb17886_17892 : Plan := (.split 3 (.split 8 (.reject (.corner [⟨⟨23386493250352896,[2, 1, 6, 4, 7, 0, 9]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨20450684724992000,[4, 12, 9, 2, 3, 1]⟩,.terminal⟩,⟨⟨17312010576075520,[9, 8, 1, 4, 7]⟩,.terminal⟩,⟨⟨10908405486507520,[8, 1, 4, 0]⟩,.terminal⟩] (.branch (1,0) .done (.branch (0,0) .done .done)))) (.split 4 (.reject (.corner [⟨⟨72057594037927936,[2, 1, 11, 4, 12, 9]⟩,.terminal⟩] (.branch (2,1) .done .done))) (.split 6 (.split 5 (.reject (.plain [⟨⟨72057594037927936,[9, 8, 1, 4, 7]⟩,.terminal⟩])) (.reject (.plain [⟨⟨72057594037927936,[8, 1, 6, 4, 7, 12, 9]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩]))) (.split 5 (.reject (.plain [⟨⟨72057594037927936,[7, 9, 8, 1, 11, 6]⟩,.terminal⟩])) (.reject (.corner [⟨⟨72057594037927936,[9, 8, 1, 6, 7]⟩,.terminal⟩] (.branch (1,1) (.branch (1,3) .done .done) .done))))))) (.reject (.plain [⟨⟨25780695870579456,[4, 12, 9, 2, 3, 1]⟩,.terminal⟩,⟨⟨16920116745197312,[9, 8, 1, 4, 7]⟩,.terminal⟩,⟨⟨22781109626088960,[9, 2, 1, 4, 7]⟩,.terminal⟩,⟨⟨6575671796062208,[9, 2, 1, 4, 12]⟩,.terminal⟩])))
theorem okb17886_17892 : valid tgb17886_17892 bxb17886_17892 = true := by decide +kernel
#print axioms okb17886_17892
end FifthStrict.Native270a17854b17914
