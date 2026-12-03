import Cloud.Late.Part0768Holes
import Cloud.LateUnion.Core
import Dec03.CloudFourTree36998
import Dec03.CloudFourWeightedCorner0788
open MoserWorm WormCoverage WormCoverage.TerminalCuts WormCoverage.GlobalData WormCoverage.Historical.Later
open FifthStrict.TerminalCutArea FifthStrict.CloudGeometry
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace FifthStrict.CloudLateUnion
namespace P0768H067
def bank : List Cut := [⟨25509,[(71232063598742005,71355590902807024),(344604553604916212,344869090411386463),(3537118876014220,3597886077638097),(-16318180760227671,-13598483966856393),(-7534522176590841,-6996342021120067),(-16318180760227671,-13598483966856393),(-9149062643003164,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩,⟨36998,[(71232063598742005,71355590902807024),(344604553604916212,344869090411386463),(3597886077638097,3886116453789807),(-13647261152147355,-13598483966856393),(-7534522176590841,-6996342021120067),(-16318180760227671,-13598483966856393),(-9149062643003164,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩]
theorem bank_sound : Sound bank := (cons_ok (FifthStrict.CloudFourWeightedCorner0788.area25509) (cons_ok (FifthStrict.CloudFourTree36998.arean) nil_ok))
def t0 : Program := .cut 2 (3597886077638097) (.hit 0) (.hit 1)
def t1 : Program := .cut 8 (-1076360310941549) t0 t0
theorem reaches : CloudLate.Reaches CloudLate.Part0768.hole67 :=
  applies bank bank_sound CloudLate.Part0768.hole67 t1 (by native_decide)
end P0768H067
end FifthStrict.CloudLateUnion
