import Dec03.NativePartition
open MoserWorm WormCoverage WormCoverage.Historical FifthStrict
open FifthStrict.NativePartition
set_option maxHeartbeats 0
set_option maxRecDepth 131072
namespace FifthStrict.Native270a17854b17914
def bxb17910_17910 : Box := [(9432317002704587,14148475504056880),(141484755040568805,155633230544625685),(7074237752028440,14148475504056880),(-5439393586742557,0),(0,4305441243766194),(-10878787173485114,0),(0,17221764975064777),(-6799241983428197,-5439393586742557),(0,4305441243766194)]
def tgb17910_17910 : Plan := (.reject (.plain [⟨⟨22702589615123968,[12, 9, 2, 3, 1, 4]⟩,.terminal⟩,⟨⟨44715628226781184,[8, 1, 6, 4, 7, 12, 0, 9]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨4639376196022784,[1, 4, 7, 12, 0, 9, 2]⟩,(.cut 3 6 true (.side 0 true) .terminal .terminal)⟩]))
theorem okb17910_17910 : valid tgb17910_17910 bxb17910_17910 = true := by decide +kernel
#print axioms okb17910_17910
end FifthStrict.Native270a17854b17914
