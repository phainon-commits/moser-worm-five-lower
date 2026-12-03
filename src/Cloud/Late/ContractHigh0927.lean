import Cloud.Late.ContractCore
import Cloud.Late.Part0927Holes
open MoserWorm WormCoverage WormCoverage.GlobalData
namespace FifthStrict.CloudLate
set_option maxHeartbeats 0
set_option maxRecDepth 131072
def contractP0927H4Tight : Box := [(0,4716158501352293),(431528502873734856,438602740625763297),(196310097618789216,198078657056796327),(-19037877553598949,-16318180760227671),(8610882487532388,10609757984416689),(-16318180760227671,-13598483966856393),(12916323731298582,13198118643726767),(2719696793371278,5439393586742556),(12916323731298582,13992684042240130)]
theorem contractP0927H4Geometry : Reaches contractP0927H4Tight :=
  geometry (.corner [⟨⟨72057594037927936,[0,2,6,12,1,7,4,8,11]⟩,(.cut 3 8 true (.side 1 true) (.cut 2 5 true (.side 4 true) .terminal .terminal) .terminal)⟩] .done) contractP0927H4Tight (by decide +kernel)
theorem contractP0927H4 (moves : Preserves Part0927.hole4 contractP0927H4Tight) : Reaches Part0927.hole4 :=
  underContraction moves contractP0927H4Geometry
def contractP0927H6Tight : Box := [(0,9432317002704587),(431528502873734856,438602740625763297),(196310097618789216,198078657056796327),(-19037877553598949,-16318180760227671),(8610882487532388,10467057286911797),(-15725049483543572,-13598483966856393),(12916323731298582,12921997546253129),(5439393586742556,7595485062874748),(12916323731298582,13992684042240130)]
theorem contractP0927H6Geometry : Reaches contractP0927H6Tight :=
  geometry (.corner [⟨⟨72057594037927936,[0,6,12,1,8]⟩,.terminal⟩] .done) contractP0927H6Tight (by decide +kernel)
theorem contractP0927H6 (moves : Preserves Part0927.hole6 contractP0927H6Tight) : Reaches Part0927.hole6 :=
  underContraction moves contractP0927H6Geometry
def contractP0927H7Tight : Box := [(9432317002704587,18864634005409174),(424454265121706416,438602740625763297),(196310097618789216,198078657056796327),(-21757574346970227,-19037877553598949),(12916323731298582,13428728885381990),(-21757574346970227,-19037877553598949),(13302130898416754,15069044353181679),(0,2719696793371278),(15069044353181679,15607224508652453)]
theorem contractP0927H7Geometry : Reaches contractP0927H7Tight :=
  geometry (.corner [⟨⟨72057594037927936,[5,2,6,12,1,10,4,8,11]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 4 true (.side 10 true) .terminal .terminal))⟩] .done) contractP0927H7Tight (by decide +kernel)
theorem contractP0927H7 (moves : Preserves Part0927.hole7 contractP0927H7Tight) : Reaches Part0927.hole7 :=
  underContraction moves contractP0927H7Geometry

end FifthStrict.CloudLate
