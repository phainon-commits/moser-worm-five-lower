import Cloud.Late.ContractCore
import Cloud.Late.Part0113Holes
open MoserWorm WormCoverage WormCoverage.GlobalData
namespace FifthStrict.CloudLate
set_option maxHeartbeats 0
set_option maxRecDepth 131072
def contractP0113H1Tight : Box := [(66026219018932111,70742377520284405),(82238013867330617,83122293586334172),(0,3537118876014220),(16318180760227669,17678029156913308),(-10763603109415486,-9687242798473938),(6799241983428195,8159090380113834),(-15069044353181680,-14530864197710906),(1359848396685639,2719696793371278),(-6346148335717333,-4305441243766195)]
theorem contractP0113H1Geometry : Reaches contractP0113H1Tight :=
  geometry (.corner [⟨⟨72057594037927936,[0,9,5,10,3,1,4,12]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩] .done) contractP0113H1Tight (by decide +kernel)
theorem contractP0113H1 (moves : Preserves Part0113.hole1 contractP0113H1Tight) : Reaches Part0113.hole1 :=
  underContraction moves contractP0113H1Geometry

end FifthStrict.CloudLate
