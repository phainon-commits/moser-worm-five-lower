import Cloud.Late.ContractCore
import Cloud.Late.Part0321Holes
open MoserWorm WormCoverage WormCoverage.GlobalData
namespace FifthStrict.CloudLate
set_option maxHeartbeats 0
set_option maxRecDepth 131072
def contractP0321H1Tight : Box := [(56593902016227524,61310060517579817),(212227132560853208,213111412279856763),(0,3537118876014220),(5439393586742556,8159090380113834),(-5654148275405675,-4305441243766195),(-679924198342820,0),(-6458161865649292,-5381801554707744),(-1359848396685640,0),(-2152720621883098,0)]
theorem contractP0321H1Geometry : Reaches contractP0321H1Tight :=
  geometry (.corner [⟨⟨72057594037927936,[0,2,8,1,5,4,12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] (.branch (0,0) .done (.branch (0,3) .done .done))) contractP0321H1Tight (by decide +kernel)
theorem contractP0321H1 (moves : Preserves Part0321.hole1 contractP0321H1Tight) : Reaches Part0321.hole1 :=
  underContraction moves contractP0321H1Geometry
def contractP0321H3Tight : Box := [(61310060517579817,66026219018932111),(212227132560853208,213111412279856763),(3537118876014220,7074237752028440),(5439393586742556,8159090380113834),(-5549077494659270,-4305441243766195),(-679924198342820,0),(-6458161865649292,-5381801554707744),(-1359848396685640,0),(-2152720621883098,0)]
theorem contractP0321H3Geometry : Reaches contractP0321H3Tight :=
  geometry (.corner [⟨⟨72057594037927936,[0,9,2,8,1,3,5,6,12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 6 true) .terminal .terminal))⟩] (.branch (1,1) (.branch (0,0) .done (.branch (2,0) .done (.branch (2,1) .done (.branch (2,3) (.branch (1,0) .done .done) .done)))) .done)) contractP0321H3Tight (by decide +kernel)
theorem contractP0321H3 (moves : Preserves Part0321.hole3 contractP0321H3Tight) : Reaches Part0321.hole3 :=
  underContraction moves contractP0321H3Geometry
def contractP0321H4Tight : Box := [(61310060517579817,66026219018932111),(212227132560853208,213111412279856763),(3537118876014220,7074237752028440),(8159090380113834,9518938776799473),(-5138907654996875,-4305441243766195),(-679924198342820,0),(-6458161865649292,-5381801554707744),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]
theorem contractP0321H4Geometry : Reaches contractP0321H4Tight :=
  geometry (.corner [⟨⟨72057594037927936,[0,9,2,10,1,3,6]⟩,.terminal⟩] .done) contractP0321H4Tight (by decide +kernel)
theorem contractP0321H4 (moves : Preserves Part0321.hole4 contractP0321H4Tight) : Reaches Part0321.hole4 :=
  underContraction moves contractP0321H4Geometry

end FifthStrict.CloudLate
