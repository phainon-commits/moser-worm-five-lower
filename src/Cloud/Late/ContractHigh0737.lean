import Cloud.Late.ContractCore
import Cloud.Late.Part0737Holes
open MoserWorm WormCoverage WormCoverage.GlobalData
namespace FifthStrict.CloudLate
set_option maxHeartbeats 0
set_option maxRecDepth 131072
def contractP0737H1Tight : Box := [(66026219018932111,70742377520284405),(325414936593308252,332489174345336692),(196310097618789216,198078657056796327),(16318180760227669,19037877553598947),(-8610882487532389,-7760133782947651),(10878787173485113,13598483966856391),(-12703436775472929,-11227138082646429),(-8159090380113836,-7479166181771017),(-12751246268541154,-11839963420357035)]
theorem contractP0737H1Geometry : Reaches contractP0737H1Tight :=
  geometry (.corner [⟨⟨72057594037927936,[11,6,12,7,3,4,10]⟩,(.rotate 3 .terminal)⟩] .done) contractP0737H1Tight (by decide +kernel)
theorem contractP0737H1 (moves : Preserves Part0737.hole1 contractP0737H1Tight) : Reaches Part0737.hole1 :=
  underContraction moves contractP0737H1Geometry
def contractP0737H3Tight : Box := [(66026219018932111,70742377520284405),(332489174345336692,339563412097365133),(196310097618789216,198078657056796327),(16318180760227669,19037877553598947),(-8610882487532389,-7815164167514417),(10878787173485113,13598483966856391),(-10763603109415486,-9943508425910423),(-7479166181771017,-6799241983428197),(-12658601099310649,-11839963420357035)]
theorem contractP0737H3Geometry : Reaches contractP0737H3Tight :=
  geometry (.corner [⟨⟨72057594037927936,[11,0,6,12,9,3,5,10]⟩,(.cut 2 6 true (.side 12 true) .terminal .terminal)⟩] .done) contractP0737H3Tight (by decide +kernel)
theorem contractP0737H3 (moves : Preserves Part0737.hole3 contractP0737H3Tight) : Reaches Part0737.hole3 :=
  underContraction moves contractP0737H3Geometry
def contractP0737H4Tight : Box := [(66026219018932111,70742377520284405),(325414936593308252,332489174345336692),(196310097618789216,198078657056796327),(16476066875100114,19037877553598947),(-8610882487532389,-7857335153849174),(11474260321975444,13598483966856391),(-12494525957686287,-11350588593904088),(-6799241983428197,-6119317785085377),(-12604537727655873,-11839963420357035)]
theorem contractP0737H4Geometry : Reaches contractP0737H4Tight :=
  geometry (.corner [⟨⟨72057594037927936,[0,6,2,12,7,9,3,4,10]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩] .done) contractP0737H4Tight (by decide +kernel)
theorem contractP0737H4 (moves : Preserves Part0737.hole4 contractP0737H4Tight) : Reaches Part0737.hole4 :=
  underContraction moves contractP0737H4Geometry

end FifthStrict.CloudLate
