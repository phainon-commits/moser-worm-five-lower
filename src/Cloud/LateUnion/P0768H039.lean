import Cloud.Late.Part0768Holes
import Cloud.LateUnion.Core
import Dec03.CloudFourPrimaryFloor0185
import Dec03.CloudFourWeightedFloor0748
open MoserWorm WormCoverage WormCoverage.TerminalCuts WormCoverage.GlobalData WormCoverage.Historical.Later
open FifthStrict.TerminalCutArea FifthStrict.CloudGeometry
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace FifthStrict.CloudLateUnion
namespace P0768H039
def bank : List Cut := [⟨1460,[(70742377520284405,71067360526655314),(344869090411386463,345753370130390018),(3537118876014220,5305678314021330),(-14278408165199213,-13598483966856393),(-8072702332061615,-7534522176590841),(-14278408165199213,-13598483966856393),(-9687242798473938,-8610882487532389),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]⟩,⟨3085,[(71067360526655314,71355590902807024),(344869090411386463,344892783981067922),(3597886077638097,3886116453789807),(-13935491528299065,-13647261152147355),(-7623028441388459,-7534522176590841),(-14278408165199213,-14073110761309414),(-9106757289762995,-8818526913611285),(-3128784976958787,-2719696793371279),(-2152720621883098,-1076360310941549)]⟩]
theorem bank_sound : Sound bank := (cons_ok (FifthStrict.CloudFourPrimaryFloor0185.area1460) (cons_ok (FifthStrict.CloudFourWeightedFloor0748.area3085) nil_ok))
def t0 : Program := .cut 0 (71067360526655314) (.hit 0) (.hit 1)
def t1 : Program := .cut 8 (-1319120378695543) t0 t0
def t2 : Program := .cut 0 (71160006004704078) t1 (.hit 1)
def t3 : Program := .cut 2 (3690531555686861) t2 t2
def t4 : Program := .cut 0 (71160006004704078) t0 (.hit 1)
def t5 : Program := .cut 2 (3690531555686861) t0 t0
def t6 : Program := .cut 8 (-1319120378695543) t4 t5
def t7 : Program := .cut 0 (71190887830720333) t6 (.hit 1)
def t8 : Program := .cut 5 (-14108427115613508) t3 t7
theorem reaches : CloudLate.Reaches CloudLate.Part0768.hole39 :=
  applies bank bank_sound CloudLate.Part0768.hole39 t8 (by native_decide)
end P0768H039
end FifthStrict.CloudLateUnion
