import Cloud.Late.ContractCore
import Cloud.Late.Part0159Holes
open MoserWorm WormCoverage WormCoverage.GlobalData
namespace FifthStrict.CloudLate
set_option maxHeartbeats 0
set_option maxRecDepth 131072
def contractP0159H1Tight : Box := [(0,9432317002704587),(84890853024341283,99039328528398163),(196310097618789216,198078657056796327),(-19037877553598949,-16318180760227671),(8610882487532388,11350708930086133),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(2719696793371278,5439393586742556),(12916323731298582,13992684042240130)]
theorem contractP0159H1Geometry : Reaches contractP0159H1Tight :=
  geometry (.corner [⟨⟨72057594037927936,[0,2,5,12,1,6,4,7,11,8]⟩,(.cut 3 8 true (.side 1 true) (.cut 2 5 true (.side 4 true) .terminal .terminal) (.cut 1 4 true (.side 0 true) .terminal .terminal))⟩] .done) contractP0159H1Tight (by decide +kernel)
theorem contractP0159H1 (moves : Preserves Part0159.hole1 contractP0159H1Tight) : Reaches Part0159.hole1 :=
  underContraction moves contractP0159H1Geometry
def contractP0159H11Tight : Box := [(9432317002704587,18864634005409174),(99039328528398163,113187804032455044),(196310097618789216,198078657056796327),(-21757574346970227,-19037877553598949),(12916323731298582,13437793010136021),(-21757574346970227,-19037877553598949),(11592944223387493,12916323731298582),(0,2719696793371278),(15069044353181679,16145404664123228)]
theorem contractP0159H11Geometry : Reaches contractP0159H11Tight :=
  geometry (.corner [⟨⟨72057594037927936,[8,2,5,12,1,10,4,7]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done) contractP0159H11Tight (by decide +kernel)
theorem contractP0159H11 (moves : Preserves Part0159.hole11 contractP0159H11Tight) : Reaches Part0159.hole11 :=
  underContraction moves contractP0159H11Geometry
def contractP0159H12Tight : Box := [(9432317002704587,18864634005409174),(99039328528398163,113187804032455044),(196310097618789216,198078657056796327),(-21757574346970227,-19037877553598949),(12916323731298582,13472601872087923),(-19037877553598949,-16318180760227671),(11513971262049746,12916323731298582),(0,2719696793371278),(15069044353181679,16145404664123228)]
theorem contractP0159H12Geometry : Reaches contractP0159H12Tight :=
  geometry (.corner [⟨⟨72057594037927936,[12,1,10,11,0]⟩,.terminal⟩] .done) contractP0159H12Tight (by decide +kernel)
theorem contractP0159H12 (moves : Preserves Part0159.hole12 contractP0159H12Tight) : Reaches Part0159.hole12 :=
  underContraction moves contractP0159H12Geometry
def contractP0159H13Tight : Box := [(9432317002704587,18864634005409174),(99039328528398163,113187804032455044),(196310097618789216,198078657056796327),(-19037877553598949,-17094389486659871),(12916323731298582,13467698352813642),(-19037877553598949,-16318180760227671),(11828615069872000,12916323731298582),(411166396187939,2719696793371278),(15069044353181679,16145404664123228)]
theorem contractP0159H13Geometry : Reaches contractP0159H13Tight :=
  geometry (.corner [⟨⟨72057594037927936,[0,2,5,12,1,9,4,11,8]⟩,(.cut 2 6 true (.side 12 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩] (.branch (1,3) .done .done)) contractP0159H13Tight (by decide +kernel)
theorem contractP0159H13 (moves : Preserves Part0159.hole13 contractP0159H13Tight) : Reaches Part0159.hole13 :=
  underContraction moves contractP0159H13Geometry

end FifthStrict.CloudLate
