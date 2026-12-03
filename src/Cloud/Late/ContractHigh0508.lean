import Cloud.Late.ContractCore
import Cloud.Late.Part0508Holes
open MoserWorm WormCoverage WormCoverage.GlobalData
namespace FifthStrict.CloudLate
set_option maxHeartbeats 0
set_option maxRecDepth 131072
def contractP0508H4Tight : Box := [(0,1179039625338073),(120262041784483484,123799160660497704),(225491328345906533,226375608064910089),(14278408165199210,14958332363542030),(4601113728230143,4958018594379703),(10878787173485113,12111346010446738),(5600905639746989,6506669957091713),(4079545190056917,4759469388399736),(-538180155470775,0)]
theorem contractP0508H4Geometry : Reaches contractP0508H4Tight :=
  geometry (.corner [⟨⟨72057594037927936,[0,8,2,12,9,1,6,4,7]⟩,(.cut 3 7 true (.side 9 true) .terminal (.cut 2 5 true (.side 8 true) .terminal .terminal))⟩] .done) contractP0508H4Tight (by decide +kernel)
theorem contractP0508H4 (moves : Preserves Part0508.hole4 contractP0508H4Tight) : Reaches Part0508.hole4 :=
  underContraction moves contractP0508H4Geometry

end FifthStrict.CloudLate
