import Cloud.Late.ContractCore
import Cloud.Late.Part0992Holes
open MoserWorm WormCoverage WormCoverage.GlobalData
namespace FifthStrict.CloudLate
set_option maxHeartbeats 0
set_option maxRecDepth 131072
def contractP0992H3Tight : Box := [(66026219018932111,75458536021636699),(346637649849393573,353711887601422013),(196310097618789216,198078657056796327),(19037877553598947,21757574346970226),(-10763603109415486,-8610882487532389),(10878787173485113,13598483966856391),(-10763603109415486,-8999244816935145),(-8159090380113836,-6799241983428197),(-13992684042240132,-12916323731298583)]
theorem contractP0992H3Geometry : Reaches contractP0992H3Tight :=
  geometry (.corner [⟨⟨72057594037927936,[11,6,12,2,3,8,10,0]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩] .done) contractP0992H3Tight (by decide +kernel)
theorem contractP0992H3 (moves : Preserves Part0992.hole3 contractP0992H3Tight) : Reaches Part0992.hole3 :=
  underContraction moves contractP0992H3Geometry
def contractP0992H12Tight : Box := [(66026219018932111,75458536021636699),(339563412097365133,353711887601422013),(196310097618789216,198078657056796327),(14936802094875453,16318180760227669),(-9179192805374182,-8610882487532389),(10878787173485113,13598483966856391),(-10763603109415486,-8610882487532389),(-8159090380113836,-6799241983428197),(-11839963420357035,-11261627008880803)]
theorem contractP0992H12Geometry : Reaches contractP0992H12Tight :=
  geometry (.corner [⟨⟨72057594037927936,[11,0,6,2,9,7,1,8,10]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 2 5 true (.side 11 true) .terminal .terminal))⟩] .done) contractP0992H12Tight (by decide +kernel)
theorem contractP0992H12 (moves : Preserves Part0992.hole12 contractP0992H12Tight) : Reaches Part0992.hole12 :=
  underContraction moves contractP0992H12Geometry

end FifthStrict.CloudLate
