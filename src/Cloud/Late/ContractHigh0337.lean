import Cloud.Late.ContractCore
import Cloud.Late.Part0337Holes
open MoserWorm WormCoverage WormCoverage.GlobalData
namespace FifthStrict.CloudLate
set_option maxHeartbeats 0
set_option maxRecDepth 131072
def contractP0337H1Tight : Box := [(61310060517579817,66026219018932111),(212227132560853208,213111412279856763),(7074237752028440,10611356628042660),(4079545190056917,5439393586742556),(-4305441243766195,-2572383328984049),(-679924198342820,0),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-2152720621883098,0)]
theorem contractP0337H1Geometry : Reaches contractP0337H1Tight :=
  geometry (.corner [⟨⟨72057594037927936,[0,9,2,8,1,11,6,4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done) contractP0337H1Tight (by decide +kernel)
theorem contractP0337H1 (moves : Preserves Part0337.hole1 contractP0337H1Tight) : Reaches Part0337.hole1 :=
  underContraction moves contractP0337H1Geometry
def contractP0337H2Tight : Box := [(56593902016227524,61310060517579817),(212227132560853208,213111412279856763),(0,3537118876014220),(8159090380113834,9518938776799473),(-6458161865649292,-5599690028135569),(-679924198342820,0),(-8610882487532389,-6991933537516825),(0,2719696793371278),(-4305441243766195,-2152720621883098)]
theorem contractP0337H2Geometry : Reaches contractP0337H2Tight :=
  geometry (.corner [⟨⟨72057594037927936,[0,7,2,8,10,1,4,12]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩] .done) contractP0337H2Tight (by decide +kernel)
theorem contractP0337H2 (moves : Preserves Part0337.hole2 contractP0337H2Tight) : Reaches Part0337.hole2 :=
  underContraction moves contractP0337H2Geometry
def contractP0337H3Tight : Box := [(56593902016227524,61310060517579817),(212227132560853208,213111412279856763),(0,3537118876014220),(9518938776799473,10878787173485113),(-6458161865649292,-4918443843158131),(-679924198342820,0),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-4305441243766195,-2152720621883098)]
theorem contractP0337H3Geometry : Reaches contractP0337H3Tight :=
  geometry (.corner [⟨⟨72057594037927936,[0,7,2,10,1,4,12]⟩,(.rotate 1 .terminal)⟩] .done) contractP0337H3Tight (by decide +kernel)
theorem contractP0337H3 (moves : Preserves Part0337.hole3 contractP0337H3Tight) : Reaches Part0337.hole3 :=
  underContraction moves contractP0337H3Geometry
def contractP0337H14Tight : Box := [(61310060517579817,66026219018932111),(212227132560853208,213111412279856763),(3537118876014220,7074237752028440),(9518938776799473,10878787173485113),(-5549076774083330,-4305441243766195),(-679924198342820,0),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-2152720621883098,0)]
theorem contractP0337H14Geometry : Reaches contractP0337H14Tight :=
  geometry (.corner [⟨⟨72057594037927936,[0,7,2,1,11,3,6]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩] .done) contractP0337H14Tight (by decide +kernel)
theorem contractP0337H14 (moves : Preserves Part0337.hole14 contractP0337H14Tight) : Reaches Part0337.hole14 :=
  underContraction moves contractP0337H14Geometry
def contractP0337H15Tight : Box := [(56593902016227524,61310060517579817),(212227132560853208,213111412279856763),(7074237752028440,10611356628042660),(8159090380113834,9518938776799473),(-5858172867740604,-4305441243766195),(-679924198342820,0),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-2152720621883098,0)]
theorem contractP0337H15Geometry : Reaches contractP0337H15Tight :=
  geometry (.corner [⟨⟨72057594037927936,[0,9,2,8,1,11,4,6]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done) contractP0337H15Tight (by decide +kernel)
theorem contractP0337H15 (moves : Preserves Part0337.hole15 contractP0337H15Tight) : Reaches Part0337.hole15 :=
  underContraction moves contractP0337H15Geometry
def contractP0337H18Tight : Box := [(66026219018932111,70742377520284405),(212227132560853208,213111412279856763),(7074237752028440,10611356628042660),(6799241983428195,7025319261986478),(-4364568102554016,-4305441243766195),(-294084335091354,-219607767621571),(-6205699438026127,-6178337007842103),(0,2719696793371278),(-2152720621883098,-308518912329030)]
theorem contractP0337H18Geometry : Reaches contractP0337H18Tight :=
  geometry (.corner [⟨⟨67765438436218880,[0,7,8,1,5,6]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩,⟨⟨4292155601709056,[0,7,8,1,6]⟩,.terminal⟩] .done) contractP0337H18Tight (by decide +kernel)
theorem contractP0337H18 (moves : Preserves Part0337.hole18 contractP0337H18Tight) : Reaches Part0337.hole18 :=
  underContraction moves contractP0337H18Geometry

end FifthStrict.CloudLate
