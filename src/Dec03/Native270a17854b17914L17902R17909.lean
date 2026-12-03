import Dec03.NativePartition
open MoserWorm WormCoverage WormCoverage.Historical FifthStrict
open FifthStrict.NativePartition
set_option maxHeartbeats 0
set_option maxRecDepth 131072
namespace FifthStrict.Native270a17854b17914
def bxb17902_17909 : Box := [(9432317002704587,14148475504056880),(141484755040568805,155633230544625685),(7074237752028440,14148475504056880),(-10878787173485114,-5439393586742557),(0,4305441243766194),(-10878787173485114,0),(0,17221764975064777),(-6799241983428197,-5439393586742557),(0,4305441243766194)]
def tgb17902_17909 : Plan := (.split 8 (.split 3 (.split 3 (.split 4 (.reject (.plain [⟨⟨31944343621765632,[4, 12, 9, 2, 8, 1]⟩,(.cut 0 2 true (.side 12 true) .terminal .terminal)⟩,⟨⟨40113250416162304,[9, 2, 3, 1, 6, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩])) (.split 6 (.split 6 (.reject (.plain [⟨⟨72057594037927936,[8, 1, 6, 4, 12, 9]⟩,.terminal⟩])) (.reject (.corner [⟨⟨48765361915558400,[8, 1, 6, 4, 12, 9]⟩,.terminal⟩,⟨⟨23292232122369536,[2, 1, 6, 4, 12, 9]⟩,.terminal⟩] (.branch (1,0) .done .done)))) (.reject (.plain [⟨⟨72057594037927936,[1, 6, 4, 12, 9, 2]⟩,.terminal⟩])))) (.split 6 (.reject (.plain [⟨⟨72057594037927936,[8, 1, 6, 4, 7, 9]⟩,.terminal⟩])) (.reject (.plain [⟨⟨72057594037927936,[1, 6, 7, 12, 0, 9, 2]⟩,.terminal⟩])))) (.reject (.plain [⟨⟨13903472157077760,[4, 12, 9, 2, 3, 1]⟩,.terminal⟩,⟨⟨432190081119488,[1, 6, 7, 12, 0, 9, 2]⟩,(.rotate 6 .terminal)⟩,⟨⟨28819664652114944,[2, 1, 6, 4, 12, 9]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨28902267147615744,[1, 4, 7, 0, 9, 8]⟩,(.cut 2 5 true (.side 0 true) .terminal .terminal)⟩]))) (.reject (.corner [⟨⟨72057594037927936,[2, 1, 11, 4, 12, 9]⟩,.terminal⟩] (.branch (2,1) .done .done))))
theorem okb17902_17909 : valid tgb17902_17909 bxb17902_17909 = true := by decide +kernel
#print axioms okb17902_17909
end FifthStrict.Native270a17854b17914
