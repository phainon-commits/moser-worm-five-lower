import Cloud.Late.Part0768Holes
import Cloud.LateUnion.Core
import Dec03.CloudFourWeightedFloor0748
import Dec03.CloudFourWeightedFloor0759
open MoserWorm WormCoverage WormCoverage.TerminalCuts WormCoverage.GlobalData WormCoverage.Historical.Later
open FifthStrict.TerminalCutArea FifthStrict.CloudGeometry
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace FifthStrict.CloudLateUnion
namespace P0768H022
def bank : List Cut := [⟨3071,[(71067360526655314,71355590902807024),(344869090411386463,344892783981067922),(3597886077638097,3886116453789807),(-14278408165199213,-13935491528299065),(-8072702332061615,-7534522176590841),(-14958332363542032,-14278408165199213),(-9687242798473938,-8610882487532389),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]⟩,⟨3081,[(71067360526655314,71355590902807024),(344869090411386463,344892783981067922),(3597886077638097,3886116453789807),(-13935491528299065,-13647261152147355),(-7623028441388459,-7534522176590841),(-14361341137461124,-14278408165199213),(-9106757289762995,-8818526913611285),(-3128784976958787,-2719696793371279),(-2152720621883098,-1076360310941549)]⟩]
theorem bank_sound : Sound bank := (cons_ok (FifthStrict.CloudFourWeightedFloor0759.area3071) (cons_ok (FifthStrict.CloudFourWeightedFloor0748.area3081) nil_ok))
def t0 : Program := .cut 3 (-13935491528299065) (.hit 0) (.hit 1)
def t1 : Program := .cut 2 (3690531555686861) t0 t0
def t2 : Program := .cut 8 (-1319120378695543) t1 t1
def t3 : Program := .cut 0 (71190887830720333) t2 t2
theorem reaches : CloudLate.Reaches CloudLate.Part0768.hole22 :=
  applies bank bank_sound CloudLate.Part0768.hole22 t3 (by native_decide)
end P0768H022
end FifthStrict.CloudLateUnion
