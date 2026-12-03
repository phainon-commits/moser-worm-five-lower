import Cloud.Late.Part0768Holes
import Cloud.LateUnion.Core
import Dec03.CloudFourTree15217
import Dec03.CloudFourTree15218
open MoserWorm WormCoverage WormCoverage.TerminalCuts WormCoverage.GlobalData WormCoverage.Historical.Later
open FifthStrict.TerminalCutArea FifthStrict.CloudGeometry
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace FifthStrict.CloudLateUnion
namespace P0768H071
def bank : List Cut := [⟨15217,[(71067360526655314,71355590902807024),(344869090411386463,344892783981067922),(0,3597886077638097),(-16318180760227671,-13598483966856393),(-7534522176590841,-6996342021120067),(-16318180760227671,-13598483966856393),(-9149062643003164,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩,⟨15218,[(71067360526655314,71355590902807024),(344869090411386463,344892783981067922),(3597886077638097,3886116453789807),(-13647261152147355,-13598483966856393),(-7534522176590841,-6996342021120067),(-16318180760227671,-13598483966856393),(-9149062643003164,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩]
theorem bank_sound : Sound bank := (cons_ok (FifthStrict.CloudFourTree15217.arean) (cons_ok (FifthStrict.CloudFourTree15218.arean) nil_ok))
def t0 : Program := .cut 2 (3597886077638097) (.hit 0) (.hit 1)
theorem reaches : CloudLate.Reaches CloudLate.Part0768.hole71 :=
  applies bank bank_sound CloudLate.Part0768.hole71 t0 (by native_decide)
end P0768H071
end FifthStrict.CloudLateUnion
