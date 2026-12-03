import Cloud.Late.Part0768Holes
import Cloud.LateUnion.Core
import Dec03.CloudFourWeightedCorner0512
import Dec03.CloudFourWeightedFloor0759
open MoserWorm WormCoverage WormCoverage.TerminalCuts WormCoverage.GlobalData WormCoverage.Historical.Later
open FifthStrict.TerminalCutArea FifthStrict.CloudGeometry
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace FifthStrict.CloudLateUnion
namespace P0768H024
def bank : List Cut := [⟨3067,[(71067360526655314,71355590902807024),(344869090411386463,344892783981067922),(3537118876014220,3597886077638097),(-14278408165199213,-13598483966856393),(-8072702332061615,-7534522176590841),(-14958332363542032,-14278408165199213),(-9687242798473938,-8610882487532389),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]⟩,⟨3071,[(71067360526655314,71355590902807024),(344869090411386463,344892783981067922),(3597886077638097,3886116453789807),(-14278408165199213,-13935491528299065),(-8072702332061615,-7534522176590841),(-14958332363542032,-14278408165199213),(-9687242798473938,-8610882487532389),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]⟩]
theorem bank_sound : Sound bank := (cons_ok (FifthStrict.CloudFourWeightedCorner0512.area3067) (cons_ok (FifthStrict.CloudFourWeightedFloor0759.area3071) nil_ok))
def t0 : Program := .cut 2 (3597886077638097) (.hit 0) (.hit 1)
theorem reaches : CloudLate.Reaches CloudLate.Part0768.hole24 :=
  applies bank bank_sound CloudLate.Part0768.hole24 t0 (by native_decide)
end P0768H024
end FifthStrict.CloudLateUnion
