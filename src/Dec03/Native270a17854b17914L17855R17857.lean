import Dec03.NativePartition
open MoserWorm WormCoverage WormCoverage.Historical FifthStrict
open FifthStrict.NativePartition
set_option maxHeartbeats 0
set_option maxRecDepth 131072
namespace FifthStrict.Native270a17854b17914
def bxb17855_17857 : Box := [(9432317002704587,14148475504056880),(141484755040568805,155633230544625685),(7074237752028440,14148475504056880),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-21757574346970227,-10878787173485114),(0,17221764975064777),(-8159090380113836,-6799241983428197),(0,4305441243766194)]
def tgb17855_17857 : Plan := (.split 8 (.split 6 (.reject (.plain [⟨⟨72057594037927936,[8, 1, 6, 4, 7, 9]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩])) (.reject (.plain [⟨⟨72057594037927936,[9, 8, 1, 6, 7]⟩,.terminal⟩]))) (.reject (.plain [⟨⟨13204352368884224,[2, 1, 11, 4, 12, 9]⟩,(.cut 1 4 true (.side 11 true) .terminal .terminal)⟩,⟨⟨12631494488762368,[9, 8, 1, 6, 7]⟩,.terminal⟩,⟨⟨29556849970556160,[9, 2, 1, 4, 12]⟩,.terminal⟩,⟨⟨5754560599206400,[8, 1, 11, 6, 7, 9]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨10910336610518784,[8, 1, 11, 6, 4, 12, 9]⟩,(.cut 1 5 true (.side 11 true) .terminal .terminal)⟩])))
theorem okb17855_17857 : valid tgb17855_17857 bxb17855_17857 = true := by decide +kernel
#print axioms okb17855_17857
end FifthStrict.Native270a17854b17914
