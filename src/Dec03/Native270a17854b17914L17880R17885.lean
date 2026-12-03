import Dec03.NativePartition
open MoserWorm WormCoverage WormCoverage.Historical FifthStrict
open FifthStrict.NativePartition
set_option maxHeartbeats 0
set_option maxRecDepth 131072
namespace FifthStrict.Native270a17854b17914
def bxb17880_17885 : Box := [(9432317002704587,14148475504056880),(141484755040568805,155633230544625685),(7074237752028440,14148475504056880),(-10878787173485114,0),(0,8610882487532388),(-21757574346970227,-10878787173485114),(0,17221764975064777),(-8159090380113836,-6799241983428197),(0,4305441243766194)]
def tgb17880_17885 : Plan := (.split 3 (.split 8 (.split 6 (.split 4 (.split 5 (.reject (.plain [⟨⟨13314953234936320,[9, 8, 1, 4, 7]⟩,.terminal⟩,⟨⟨45908986402939136,[9, 2, 1, 4, 7]⟩,.terminal⟩,⟨⟨12833654400052480,[8, 1, 11, 4, 7, 9]⟩,.terminal⟩])) (.reject (.corner [⟨⟨72057594037927936,[8, 1, 6, 4, 7, 12, 9]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩] (.branch (1,3) .done .done)))) (.reject (.plain [⟨⟨6121480302344704,[8, 1, 4, 7, 12, 9]⟩,(.cut 0 2 true (.side 1 true) .terminal .terminal)⟩,⟨⟨55569044124515840,[8, 1, 6, 7, 12, 9]⟩,(.cut 0 2 true (.side 1 true) .terminal .terminal)⟩,⟨⟨10367069611067392,[9, 8, 1, 4, 12]⟩,.terminal⟩]))) (.reject (.plain [⟨⟨72057594037927936,[9, 8, 1, 6, 7]⟩,.terminal⟩]))) (.reject (.corner [⟨⟨72057594037927936,[9, 2, 1, 4, 12]⟩,.terminal⟩] (.branch (0,3) (.branch (2,0) .done (.branch (2,3) .done .done)) .done)))) (.reject (.plain [⟨⟨72057594037927936,[9, 2, 1, 4, 12]⟩,.terminal⟩])))
theorem okb17880_17885 : valid tgb17880_17885 bxb17880_17885 = true := by decide +kernel
#print axioms okb17880_17885
end FifthStrict.Native270a17854b17914
