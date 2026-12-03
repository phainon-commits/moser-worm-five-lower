import Cloud.Late.Part0768Holes
import Cloud.LateUnion.Core
import Dec03.CloudFourWeightedCorner0899
import Dec03.CloudFourWeightedFloor0209
import Dec03.CloudFourWeightedFloor0603
open MoserWorm WormCoverage WormCoverage.TerminalCuts WormCoverage.GlobalData WormCoverage.Historical.Later
open FifthStrict.TerminalCutArea FifthStrict.CloudGeometry
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace FifthStrict.CloudLateUnion
namespace P0768H017
def bank : List Cut := [⟨4684,[(71067360526655314,71355590902807024),(344604553604916212,344869090411386463),(3537118876014220,3597886077638097),(-14958332363542032,-13598483966856393),(-8610882487532389,-7534522176590841),(-14958332363542032,-13598483966856393),(-9687242798473938,-8610882487532389),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]⟩,⟨4686,[(71067360526655314,71355590902807024),(344604553604916212,344869090411386463),(3597886077638097,3886116453789807),(-14958332363542032,-13935491528299065),(-8610882487532389,-7534522176590841),(-14958332363542032,-13598483966856393),(-9687242798473938,-8610882487532389),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]⟩,⟨4691,[(71067360526655314,71355590902807024),(344604553604916212,344869090411386463),(3597886077638097,3886116453789807),(-13935491528299065,-13647261152147355),(-7623028441388459,-7534522176590841),(-14361341137461124,-14073110761309414),(-9687242798473938,-9106757289762995),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]⟩]
theorem bank_sound : Sound bank := (cons_ok (FifthStrict.CloudFourWeightedFloor0603.area4684) (cons_ok (FifthStrict.CloudFourWeightedCorner0899.area4686) (cons_ok (FifthStrict.CloudFourWeightedFloor0209.area4691) nil_ok)))
def t0 : Program := .cut 3 (-13935491528299065) (.hit 1) (.hit 2)
def t1 : Program := .cut 3 (-13842846050250301) t0 (.hit 2)
def t2 : Program := .cut 8 (-1319120378695543) t1 t0
def t3 : Program := .cut 0 (71190887830720333) t2 t0
def t4 : Program := .cut 0 (71232063598742005) t3 t2
def t5 : Program := .cut 5 (-14108427115613508) t0 t4
def t6 : Program := .cut 2 (3597886077638097) (.hit 0) t5
def t7 : Program := .cut 5 (-14108427115613508) t0 t0
def t8 : Program := .cut 8 (-1319120378695543) t7 t7
def t9 : Program := .cut 0 (71190887830720333) t8 t0
def t10 : Program := .cut 0 (71232063598742005) t9 t8
def t11 : Program := .cut 3 (-13842846050250301) t10 (.hit 2)
def t12 : Program := .cut 2 (3721413381703116) t6 t11
def t13 : Program := .cut 2 (3597886077638097) (.hit 0) (.hit 2)
def t14 : Program := .cut 2 (3721413381703116) t13 (.hit 2)
def t15 : Program := .cut 3 (-13739906630196119) t12 t14
def t16 : Program := .cut 8 (-1319120378695543) t0 t0
def t17 : Program := .cut 5 (-14108427115613508) t0 t16
def t18 : Program := .cut 3 (-13768465016442098) t17 (.hit 2)
def t19 : Program := .cut 3 (-13768465016442098) t0 (.hit 2)
def t20 : Program := .cut 0 (71190887830720333) t18 t19
def t21 : Program := .cut 2 (3597886077638097) (.hit 0) t20
def t22 : Program := .cut 0 (71160006004704078) t0 t0
def t23 : Program := .cut 8 (-1319120378695543) t22 t0
def t24 : Program := .cut 5 (-14108427115613508) t23 t16
def t25 : Program := .cut 0 (71190887830720333) t24 t8
def t26 : Program := .cut 3 (-13768465016442098) t25 (.hit 2)
def t27 : Program := .cut 2 (3690531555686861) t21 t26
def t28 : Program := .cut 1 (344857067785495492) t15 t27
theorem reaches : CloudLate.Reaches CloudLate.Part0768.hole17 :=
  applies bank bank_sound CloudLate.Part0768.hole17 t28 (by native_decide)
end P0768H017
end FifthStrict.CloudLateUnion
