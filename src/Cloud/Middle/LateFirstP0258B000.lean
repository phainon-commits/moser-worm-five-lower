import Cloud.Middle.SnapshotCoverage
import Dec03.DirectRoute
import Coverage.Historical.Snapshots.stationaryView
import Coverage.Historical.Snapshots.tailAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.LateFirstP0258B000
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(16506554754733027,17685594380071100),(120262041784483484,127336279536511924),(0,7074237752028440),(-27196967933712784,-21757574346970227),(-4843621399236970,-4305441243766195),(-21757574346970227,-16318180760227671),(-2175906593916682,0),(-8159090380113836,-5439393586742557),(0,4305441243766194)]
def ruleR00 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 5, 1, 6, 4, 12, 9]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩] .done
def boxR01 : Box := [(16506554754733027,17685594380071100),(120262041784483484,127336279536511924),(0,7074237752028440),(-27196967933712784,-21757574346970227),(-5381801554707744,-4843621399236970),(-21757574346970227,-16318180760227671),(-2485184993286872,0),(-8159090380113836,-5439393586742557),(0,4305441243766194)]
def ruleR01 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 5, 1, 6, 4, 12, 9]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩] .done
def boxR02 : Box := [(16506554754733027,17685594380071100),(120262041784483484,127336279536511924),(0,7074237752028440),(-27196967933712784,-21757574346970227),(-5919981710178518,-5381801554707744),(-21757574346970227,-16318180760227671),(-2785253711563075,0),(-8159090380113836,-5439393586742557),(0,4305441243766194)]
def ruleR02 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 5, 1, 6, 4, 12, 9]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩] .done
def boxR03 : Box := [(16506554754733027,18864634005409174),(134410517288540364,141484755040568805),(0,14148475504056880),(-27196967933712784,-21757574346970227),(-2152720621883098,-643797132779986),(-16318180760227671,-10878787173485114),(-2274549116698963,0),(-8159090380113836,-5439393586742557),(0,4305441243766194)]
def ruleR03 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 8, 5, 1, 11, 6, 4, 9]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩] .done
def boxR04 : Box := [(9432317002704587,18864634005409174),(141484755040568805,155633230544625685),(0,7074237752028440),(-27196967933712784,-21757574346970227),(-8610882487532389,0),(-21757574346970227,-10878787173485114),(-8217822723574300,0),(-5439393586742557,0),(0,4305441243766194)]
def boxR04L : Box := [(9432317002704587,18864634005409174),(141484755040568805,155633230544625685),(0,7074237752028440),(-27196967933712784,-21757574346970227),(-8610882487532389,-4305441243766195),(-21757574346970227,-10878787173485114),(-8217822723574300,0),(-5439393586742557,0),(0,4305441243766194)]
def ruleR04L : FullHigh.Rule := .corner [⟨⟨48715713946407424,[10, 1, 11, 4, 9, 2]⟩,(.cut 2 5 true (.side 4 true) .terminal .terminal)⟩,⟨⟨23341880091520512,[2, 3, 1, 4, 0]⟩,.terminal⟩] .done
def boxR04R : Box := [(9432317002704587,18864634005409174),(141484755040568805,155633230544625685),(0,7074237752028440),(-27196967933712784,-21757574346970227),(-4305441243766195,0),(-21757574346970227,-10878787173485114),(-8217822723574300,0),(-5439393586742557,0),(0,4305441243766194)]
def boxR04RL : Box := [(9432317002704587,18864634005409174),(141484755040568805,155633230544625685),(0,3537118876014220),(-27196967933712784,-21757574346970227),(-4305441243766195,0),(-21757574346970227,-10878787173485114),(-8217822723574300,0),(-5439393586742557,0),(0,4305441243766194)]
def ruleR04RL : FullHigh.Rule := .corner [⟨⟨48715713946407424,[10, 1, 11, 4, 9, 2]⟩,(.cut 2 5 true (.side 4 true) .terminal .terminal)⟩,⟨⟨23341880091520512,[2, 3, 1, 4, 0]⟩,.terminal⟩] .done
def boxR04RR : Box := [(9432317002704587,18864634005409174),(141484755040568805,155633230544625685),(3537118876014220,7074237752028440),(-27196967933712784,-21757574346970227),(-4305441243766195,0),(-21757574346970227,-10878787173485114),(-8217822723574300,0),(-5439393586742557,0),(0,4305441243766194)]
def boxR04RRL : Box := [(9432317002704587,18864634005409174),(141484755040568805,155633230544625685),(3537118876014220,7074237752028440),(-27196967933712784,-21757574346970227),(-4305441243766195,-2152720621883098),(-21757574346970227,-10878787173485114),(-8217822723574300,0),(-5439393586742557,0),(0,4305441243766194)]
def ruleR04RRL : FullHigh.Rule := .corner [⟨⟨48715713946407424,[10, 1, 11, 4, 9, 2]⟩,(.cut 2 5 true (.side 4 true) .terminal .terminal)⟩,⟨⟨23341880091520512,[2, 3, 1, 4, 0]⟩,.terminal⟩] .done
def boxR04RRR : Box := [(9432317002704587,18864634005409174),(141484755040568805,155633230544625685),(3537118876014220,7074237752028440),(-27196967933712784,-21757574346970227),(-2152720621883098,0),(-21757574346970227,-10878787173485114),(-8217822723574300,0),(-5439393586742557,0),(0,4305441243766194)]
def boxR04RRRL : Box := [(9432317002704587,18864634005409174),(141484755040568805,155633230544625685),(3537118876014220,7074237752028440),(-27196967933712784,-21757574346970227),(-2152720621883098,0),(-21757574346970227,-16318180760227671),(-8217822723574300,0),(-5439393586742557,0),(0,4305441243766194)]
def boxR04RRRLL : Box := [(9432317002704587,14148475504056880),(141484755040568805,155633230544625685),(3537118876014220,7074237752028440),(-27196967933712784,-21757574346970227),(-2152720621883098,0),(-21757574346970227,-16318180760227671),(-8217822723574300,0),(-5439393586742557,0),(0,4305441243766194)]
def ruleR04RRRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 8, 1, 4, 0]⟩,.terminal⟩] (.branch (1,1) .done (.branch (1,3) .done .done))
def boxR04RRRLR : Box := [(14148475504056880,18864634005409174),(141484755040568805,155633230544625685),(3537118876014220,7074237752028440),(-27196967933712784,-21757574346970227),(-2152720621883098,0),(-21757574346970227,-16318180760227671),(-8217822723574300,0),(-5439393586742557,0),(0,4305441243766194)]
def ruleR04RRRLR : FullHigh.Rule := .corner [⟨⟨48715713946407424,[10, 1, 11, 4, 9, 2]⟩,(.cut 2 5 true (.side 4 true) .terminal .terminal)⟩,⟨⟨23341880091520512,[2, 3, 1, 4, 0]⟩,.terminal⟩] .done
def boxR04RRRR : Box := [(9432317002704587,18864634005409174),(141484755040568805,155633230544625685),(3537118876014220,7074237752028440),(-27196967933712784,-21757574346970227),(-2152720621883098,0),(-16318180760227671,-10878787173485114),(-8217822723574300,0),(-5439393586742557,0),(0,4305441243766194)]
def ruleR04RRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 8, 1, 4, 0]⟩,.terminal⟩] .done
def boxR05 : Box := [(9432317002704587,14148475504056880),(127336279536511924,141484755040568805),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(-8610882487532389,0),(-21757574346970227,-16318180760227671),(-8610882487532389,0),(-5439393586742557,0),(0,8610882487532388)]
def boxR05L : Box := [(9432317002704587,14148475504056880),(127336279536511924,141484755040568805),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(-8610882487532389,0),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(0,8610882487532388)]
def ruleR05L : FullHigh.Rule := .corner [⟨⟨24894101470138624,[12, 9, 2, 10, 1, 11, 4]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨9193366953519616,[0, 2, 3, 1, 4]⟩,.terminal⟩,⟨⟨8190486102116096,[9, 2, 3, 1, 11, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨11742499374547968,[8, 5, 1, 4, 0]⟩,.terminal⟩,⟨⟨4473188313344256,[8, 1, 4, 0]⟩,.terminal⟩,⟨⟨13563951824261376,[0, 2, 3, 10, 1, 11, 4]⟩,(.cut 1 5 true (.side 3 true) .terminal .terminal)⟩] .done
def boxR05R : Box := [(9432317002704587,14148475504056880),(127336279536511924,141484755040568805),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(-8610882487532389,0),(-21757574346970227,-16318180760227671),(-4305441243766195,0),(-5439393586742557,0),(0,8610882487532388)]
def boxR05RL : Box := [(9432317002704587,14148475504056880),(127336279536511924,141484755040568805),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(-8610882487532389,0),(-21757574346970227,-16318180760227671),(-4305441243766195,0),(-5439393586742557,0),(0,4305441243766194)]
def boxR05RLL : Box := [(9432317002704587,14148475504056880),(127336279536511924,141484755040568805),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(-8610882487532389,0),(-21757574346970227,-16318180760227671),(-4305441243766195,-2152720621883098),(-5439393586742557,0),(0,4305441243766194)]
def ruleR05RLL : FullHigh.Rule := .corner [⟨⟨24894101470138624,[12, 9, 2, 10, 1, 11, 4]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨9193366953519616,[0, 2, 3, 1, 4]⟩,.terminal⟩,⟨⟨8190486102116096,[9, 2, 3, 1, 11, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨11742499374547968,[8, 5, 1, 4, 0]⟩,.terminal⟩,⟨⟨4473188313344256,[8, 1, 4, 0]⟩,.terminal⟩,⟨⟨13563951824261376,[0, 2, 3, 10, 1, 11, 4]⟩,(.cut 1 5 true (.side 3 true) .terminal .terminal)⟩] .done
def boxR05RLR : Box := [(9432317002704587,14148475504056880),(127336279536511924,141484755040568805),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(-8610882487532389,0),(-21757574346970227,-16318180760227671),(-2152720621883098,0),(-5439393586742557,0),(0,4305441243766194)]
def boxR05RLRL : Box := [(9432317002704587,14148475504056880),(127336279536511924,141484755040568805),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-21757574346970227,-16318180760227671),(-2152720621883098,0),(-5439393586742557,0),(0,4305441243766194)]
def ruleR05RLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 11, 6, 4, 7]⟩,(.rotate 2 .terminal)⟩] .done
def boxR05RLRR : Box := [(9432317002704587,14148475504056880),(127336279536511924,141484755040568805),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(-4305441243766195,0),(-21757574346970227,-16318180760227671),(-2152720621883098,0),(-5439393586742557,0),(0,4305441243766194)]
def ruleR05RLRR : FullHigh.Rule := .corner [⟨⟨24894101470138624,[12, 9, 2, 10, 1, 11, 4]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨9193366953519616,[0, 2, 3, 1, 4]⟩,.terminal⟩,⟨⟨8190486102116096,[9, 2, 3, 1, 11, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨11742499374547968,[8, 5, 1, 4, 0]⟩,.terminal⟩,⟨⟨4473188313344256,[8, 1, 4, 0]⟩,.terminal⟩,⟨⟨13563951824261376,[0, 2, 3, 10, 1, 11, 4]⟩,(.cut 1 5 true (.side 3 true) .terminal .terminal)⟩] (.branch (2,1) (.branch (1,1) .done (.branch (0,3) .done (.branch (1,3) .done (.branch (0,0) (.branch (2,3) (.branch (1,0) (.branch (0,1) .done .done) .done) .done) .done)))) .done)
def boxR05RR : Box := [(9432317002704587,14148475504056880),(127336279536511924,141484755040568805),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(-8610882487532389,0),(-21757574346970227,-16318180760227671),(-4305441243766195,0),(-5439393586742557,0),(4305441243766194,8610882487532388)]
def ruleR05RR : FullHigh.Rule := .corner [⟨⟨24894101470138624,[12, 9, 2, 10, 1, 11, 4]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨9193366953519616,[0, 2, 3, 1, 4]⟩,.terminal⟩,⟨⟨8190486102116096,[9, 2, 3, 1, 11, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨11742499374547968,[8, 5, 1, 4, 0]⟩,.terminal⟩,⟨⟨4473188313344256,[8, 1, 4, 0]⟩,.terminal⟩,⟨⟨13563951824261376,[0, 2, 3, 10, 1, 11, 4]⟩,(.cut 1 5 true (.side 3 true) .terminal .terminal)⟩] .done
def boxR06 : Box := [(56593902016227524,58951981266903670),(141484755040568805,148558992792597245),(0,14148475504056880),(-24477271140341506,-21757574346970227),(-10763603109415486,-8610882487532389),(-16318180760227671,-10878787173485114),(-12916323731298583,-8763558838355890),(-5439393586742557,0),(0,4259144239596826)]
def boxR06L : Box := [(56593902016227524,57772941641565597),(141484755040568805,148558992792597245),(0,14148475504056880),(-24477271140341506,-21757574346970227),(-10763603109415486,-8610882487532389),(-16318180760227671,-10878787173485114),(-12916323731298583,-8763558838355890),(-5439393586742557,0),(0,4259144239596826)]
def ruleR06L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4]⟩,.terminal⟩] .done
def boxR06R : Box := [(57772941641565597,58951981266903670),(141484755040568805,148558992792597245),(0,14148475504056880),(-24477271140341506,-21757574346970227),(-10763603109415486,-8610882487532389),(-16318180760227671,-10878787173485114),(-12916323731298583,-8763558838355890),(-5439393586742557,0),(0,4259144239596826)]
def boxR06RL : Box := [(57772941641565597,58951981266903670),(141484755040568805,148558992792597245),(0,14148475504056880),(-24477271140341506,-21757574346970227),(-10763603109415486,-9687242798473938),(-16318180760227671,-10878787173485114),(-12916323731298583,-8763558838355890),(-5439393586742557,0),(0,4259144239596826)]
def ruleR06RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 2, 1, 11, 12]⟩,.terminal⟩] .done
def boxR06RR : Box := [(57772941641565597,58951981266903670),(141484755040568805,148558992792597245),(0,14148475504056880),(-24477271140341506,-21757574346970227),(-9687242798473938,-8610882487532389),(-16318180760227671,-10878787173485114),(-12916323731298583,-8763558838355890),(-5439393586742557,0),(0,4259144239596826)]
def boxR06RRL : Box := [(57772941641565597,58951981266903670),(141484755040568805,148558992792597245),(0,14148475504056880),(-24477271140341506,-21757574346970227),(-9687242798473938,-9149062643003164),(-16318180760227671,-10878787173485114),(-12916323731298583,-8763558838355890),(-5439393586742557,0),(0,4259144239596826)]
def ruleR06RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 2, 1, 11, 12]⟩,.terminal⟩] .done
def boxR06RRR : Box := [(57772941641565597,58951981266903670),(141484755040568805,148558992792597245),(0,14148475504056880),(-24477271140341506,-21757574346970227),(-9149062643003164,-8610882487532389),(-16318180760227671,-10878787173485114),(-12916323731298583,-8763558838355890),(-5439393586742557,0),(0,4259144239596826)]
def boxR06RRRL : Box := [(57772941641565597,58951981266903670),(141484755040568805,148558992792597245),(0,7074237752028440),(-24477271140341506,-21757574346970227),(-9149062643003164,-8610882487532389),(-16318180760227671,-10878787173485114),(-12916323731298583,-8763558838355890),(-5439393586742557,0),(0,4259144239596826)]
def boxR06RRRLL : Box := [(57772941641565597,58951981266903670),(141484755040568805,148558992792597245),(0,7074237752028440),(-24477271140341506,-21757574346970227),(-9149062643003164,-8610882487532389),(-16318180760227671,-13598483966856393),(-12916323731298583,-8763558838355890),(-5439393586742557,0),(0,4259144239596826)]
def boxR06RRRLLL : Box := [(57772941641565597,58951981266903670),(141484755040568805,148558992792597245),(0,7074237752028440),(-24477271140341506,-21757574346970227),(-9149062643003164,-8610882487532389),(-16318180760227671,-13598483966856393),(-12916323731298583,-8763558838355890),(-5439393586742557,-2719696793371279),(0,4259144239596826)]
def boxR06RRRLLLL : Box := [(57772941641565597,58951981266903670),(141484755040568805,148558992792597245),(0,7074237752028440),(-24477271140341506,-21757574346970227),(-9149062643003164,-8610882487532389),(-16318180760227671,-13598483966856393),(-12916323731298583,-8763558838355890),(-5439393586742557,-2719696793371279),(0,2129572119798413)]
def boxR06RRRLLLLL : Box := [(57772941641565597,58951981266903670),(141484755040568805,148558992792597245),(0,7074237752028440),(-24477271140341506,-21757574346970227),(-9149062643003164,-8610882487532389),(-16318180760227671,-13598483966856393),(-12916323731298583,-10839941284827237),(-5439393586742557,-2719696793371279),(0,2129572119798413)]
def ruleR06RRRLLLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 2, 5, 1, 11, 12]⟩,(.rotate 1 .terminal)⟩] .done
def boxR06RRRLLLLR : Box := [(57772941641565597,58951981266903670),(141484755040568805,148558992792597245),(0,7074237752028440),(-24477271140341506,-21757574346970227),(-9149062643003164,-8610882487532389),(-16318180760227671,-13598483966856393),(-10839941284827237,-8763558838355890),(-5439393586742557,-2719696793371279),(0,2129572119798413)]
def ruleR06RRRLLLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 2, 5, 1, 11, 6, 12]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩] .done
def boxR06RRRLLLR : Box := [(57772941641565597,58951981266903670),(141484755040568805,148558992792597245),(0,7074237752028440),(-24477271140341506,-21757574346970227),(-9149062643003164,-8610882487532389),(-16318180760227671,-13598483966856393),(-12916323731298583,-8763558838355890),(-5439393586742557,-2719696793371279),(2129572119798413,4259144239596826)]
def ruleR06RRRLLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 2, 5, 1, 11, 12]⟩,(.rotate 5 .terminal)⟩] .done
def boxR06RRRLLR : Box := [(57772941641565597,58951981266903670),(141484755040568805,148558992792597245),(0,7074237752028440),(-24477271140341506,-21757574346970227),(-9149062643003164,-8610882487532389),(-16318180760227671,-13598483966856393),(-12916323731298583,-8763558838355890),(-2719696793371279,0),(0,4259144239596826)]
def ruleR06RRRLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 2, 1, 11, 12]⟩,.terminal⟩] .done
def boxR06RRRLR : Box := [(57772941641565597,58951981266903670),(141484755040568805,148558992792597245),(0,7074237752028440),(-24477271140341506,-21757574346970227),(-9149062643003164,-8610882487532389),(-13598483966856393,-10878787173485114),(-12916323731298583,-8763558838355890),(-5439393586742557,0),(0,4259144239596826)]
def ruleR06RRRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 2, 5, 1, 11, 12]⟩,(.cut 1 4 true (.side 5 true) .terminal .terminal)⟩] (.branch (2,1) (.branch (1,1) .done (.branch (0,0) .done (.branch (1,3) .done (.branch (1,0) (.branch (2,0) (.branch (2,3) (.branch (0,1) .done .done) .done) .done) .done)))) .done)
def boxR06RRRR : Box := [(57772941641565597,58951981266903670),(141484755040568805,148558992792597245),(7074237752028440,14148475504056880),(-24477271140341506,-21757574346970227),(-9149062643003164,-8610882487532389),(-16318180760227671,-10878787173485114),(-12916323731298583,-8763558838355890),(-5439393586742557,0),(0,4259144239596826)]
def ruleR06RRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 2, 5, 1, 11]⟩,.terminal⟩] .done
def boxR07 : Box := [(66026219018932111,75458536021636699),(152096111668611465,155633230544625685),(0,3537118876014220),(-21757574346970227,-20816606652346242),(-6871324257192082,-6458161865649292),(-19915663348330626,-19037877553598949),(-11763612634866327,-11470008923927206),(-6119317785085377,-5439393586742557),(0,425992966737184)]
def ruleR07 : FullHigh.Rule := .corner [⟨⟨59711160943934208,[9, 8, 1, 6, 12]⟩,.terminal⟩,⟨⟨12346433093993728,[8, 2, 1, 4]⟩,.terminal⟩] .done
def boxR08 : Box := [(66026219018932111,75458536021636699),(152096111668611465,155633230544625685),(0,3537118876014220),(-19037877553598949,-16318180760227671),(-4305441243766195,-312827235876558),(-21757574346970227,-19037877553598949),(-11232925748599557,-8610882487532389),(-8159090380113836,-5439393586742557),(0,4305441243766194)]
def ruleR08 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 2, 1, 11, 3, 4]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩] .done
def boxR09 : Box := [(66026219018932111,75458536021636699),(152096111668611465,155633230544625685),(0,3537118876014220),(-16318180760227671,-13598483966856393),(-6982450037565494,-4305441243766195),(-19037877553598949,-16318180760227671),(-12543460269797444,-9754073334640353),(-8159090380113836,-5439393586742557),(0,2054042790879738)]
def ruleR09 : FullHigh.Rule := .corner [⟨⟨59711160943934208,[9, 8, 1, 6, 12]⟩,.terminal⟩,⟨⟨12346433093993728,[8, 2, 1, 4]⟩,.terminal⟩] .done
private def batchRules : List (FullHigh.Rule × Box) := [(ruleR00,boxR00),(ruleR01,boxR01),(ruleR02,boxR02),(ruleR03,boxR03),(ruleR04L,boxR04L),(ruleR04RL,boxR04RL),(ruleR04RRL,boxR04RRL),(ruleR04RRRLL,boxR04RRRLL),(ruleR04RRRLR,boxR04RRRLR),(ruleR04RRRR,boxR04RRRR),(ruleR05L,boxR05L),(ruleR05RLL,boxR05RLL),(ruleR05RLRL,boxR05RLRL),(ruleR05RLRR,boxR05RLRR),(ruleR05RR,boxR05RR),(ruleR06L,boxR06L),(ruleR06RL,boxR06RL),(ruleR06RRL,boxR06RRL),(ruleR06RRRLLLLL,boxR06RRRLLLLL),(ruleR06RRRLLLLR,boxR06RRRLLLLR),(ruleR06RRRLLLR,boxR06RRRLLLR),(ruleR06RRRLLR,boxR06RRRLLR),(ruleR06RRRLR,boxR06RRRLR),(ruleR06RRRR,boxR06RRRR),(ruleR07,boxR07),(ruleR08,boxR08),(ruleR09,boxR09)]
private def batchLook_stationaryView : List (Later.SourceId × Box) := [((258,213,0,0),boxR00),((258,213,1,0),boxR01),((258,213,2,0),boxR02),((258,247,3,0),boxR03),((258,330,3,0),boxR04),((258,396,1,0),boxR05),((258,1024,2,0),boxR06),((258,1495,1,0),boxR07),((258,1495,7,0),boxR08),((258,1495,10,0),boxR09)]
private theorem batchAll : (CloudMiddle.checkRules batchRules && CloudMiddle.checkLookupPart stationaryView 258 batchLook_stationaryView) = true := by native_decide
private theorem batchRulesOK : CloudMiddle.checkRules batchRules = true := (Bool.and_eq_true_iff.mp batchAll).1
private theorem batchLookOK_stationaryView : CloudMiddle.checkLookupPart stationaryView 258 batchLook_stationaryView = true := (Bool.and_eq_true_iff.mp batchAll).2
theorem geometryR00 : EfficientHigh.check ruleR00 boxR00 = true := CloudMiddle.rule_of_checkRules batchRulesOK 0 rfl
theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00 boxR00).symm.trans geometryR00) hit
theorem source_R00 : stationaryView.lookup (258,213,0,0) = some boxR00 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 0 rfl
theorem geometryR01 : EfficientHigh.check ruleR01 boxR01 = true := CloudMiddle.rule_of_checkRules batchRulesOK 1 rfl
theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01 boxR01).symm.trans geometryR01) hit
theorem source_R01 : stationaryView.lookup (258,213,1,0) = some boxR01 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 1 rfl
theorem geometryR02 : EfficientHigh.check ruleR02 boxR02 = true := CloudMiddle.rule_of_checkRules batchRulesOK 2 rfl
theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02 boxR02).symm.trans geometryR02) hit
theorem source_R02 : stationaryView.lookup (258,213,2,0) = some boxR02 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 2 rfl
theorem geometryR03 : EfficientHigh.check ruleR03 boxR03 = true := CloudMiddle.rule_of_checkRules batchRulesOK 3 rfl
theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03 boxR03).symm.trans geometryR03) hit
theorem source_R03 : stationaryView.lookup (258,247,3,0) = some boxR03 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 3 rfl
theorem geometryR04L : EfficientHigh.check ruleR04L boxR04L = true := CloudMiddle.rule_of_checkRules batchRulesOK 4 rfl
theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04L boxR04L).symm.trans geometryR04L) hit
theorem geometryR04RL : EfficientHigh.check ruleR04RL boxR04RL = true := CloudMiddle.rule_of_checkRules batchRulesOK 5 rfl
theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RL boxR04RL).symm.trans geometryR04RL) hit
theorem geometryR04RRL : EfficientHigh.check ruleR04RRL boxR04RRL = true := CloudMiddle.rule_of_checkRules batchRulesOK 6 rfl
theorem areaR04RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRL boxR04RRL).symm.trans geometryR04RRL) hit
theorem geometryR04RRRLL : EfficientHigh.check ruleR04RRRLL boxR04RRRLL = true := CloudMiddle.rule_of_checkRules batchRulesOK 7 rfl
theorem areaR04RRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRRLL boxR04RRRLL).symm.trans geometryR04RRRLL) hit
theorem geometryR04RRRLR : EfficientHigh.check ruleR04RRRLR boxR04RRRLR = true := CloudMiddle.rule_of_checkRules batchRulesOK 8 rfl
theorem areaR04RRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRRLR boxR04RRRLR).symm.trans geometryR04RRRLR) hit
theorem areaR04RRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04RRRL 0 hit with left | right
  · exact areaR04RRRLL p w left
  · exact areaR04RRRLR p w right
theorem geometryR04RRRR : EfficientHigh.check ruleR04RRRR boxR04RRRR = true := CloudMiddle.rule_of_checkRules batchRulesOK 9 rfl
theorem areaR04RRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRRR boxR04RRRR).symm.trans geometryR04RRRR) hit
theorem areaR04RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04RRR 5 hit with left | right
  · exact areaR04RRRL p w left
  · exact areaR04RRRR p w right
theorem areaR04RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04RR 4 hit with left | right
  · exact areaR04RRL p w left
  · exact areaR04RRR p w right
theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04R 2 hit with left | right
  · exact areaR04RL p w left
  · exact areaR04RR p w right
theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04 4 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right
theorem source_R04 : stationaryView.lookup (258,330,3,0) = some boxR04 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 4 rfl
theorem geometryR05L : EfficientHigh.check ruleR05L boxR05L = true := CloudMiddle.rule_of_checkRules batchRulesOK 10 rfl
theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05L boxR05L).symm.trans geometryR05L) hit
theorem geometryR05RLL : EfficientHigh.check ruleR05RLL boxR05RLL = true := CloudMiddle.rule_of_checkRules batchRulesOK 11 rfl
theorem areaR05RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RLL boxR05RLL).symm.trans geometryR05RLL) hit
theorem geometryR05RLRL : EfficientHigh.check ruleR05RLRL boxR05RLRL = true := CloudMiddle.rule_of_checkRules batchRulesOK 12 rfl
theorem areaR05RLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RLRL boxR05RLRL).symm.trans geometryR05RLRL) hit
theorem geometryR05RLRR : EfficientHigh.check ruleR05RLRR boxR05RLRR = true := CloudMiddle.rule_of_checkRules batchRulesOK 13 rfl
theorem areaR05RLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RLRR boxR05RLRR).symm.trans geometryR05RLRR) hit
theorem areaR05RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05RLR 4 hit with left | right
  · exact areaR05RLRL p w left
  · exact areaR05RLRR p w right
theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05RL 6 hit with left | right
  · exact areaR05RLL p w left
  · exact areaR05RLR p w right
theorem geometryR05RR : EfficientHigh.check ruleR05RR boxR05RR = true := CloudMiddle.rule_of_checkRules batchRulesOK 14 rfl
theorem areaR05RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RR boxR05RR).symm.trans geometryR05RR) hit
theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05R 8 hit with left | right
  · exact areaR05RL p w left
  · exact areaR05RR p w right
theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05 6 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right
theorem source_R05 : stationaryView.lookup (258,396,1,0) = some boxR05 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 5 rfl
theorem geometryR06L : EfficientHigh.check ruleR06L boxR06L = true := CloudMiddle.rule_of_checkRules batchRulesOK 15 rfl
theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06L boxR06L).symm.trans geometryR06L) hit
theorem geometryR06RL : EfficientHigh.check ruleR06RL boxR06RL = true := CloudMiddle.rule_of_checkRules batchRulesOK 16 rfl
theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RL boxR06RL).symm.trans geometryR06RL) hit
theorem geometryR06RRL : EfficientHigh.check ruleR06RRL boxR06RRL = true := CloudMiddle.rule_of_checkRules batchRulesOK 17 rfl
theorem areaR06RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRL boxR06RRL).symm.trans geometryR06RRL) hit
theorem geometryR06RRRLLLLL : EfficientHigh.check ruleR06RRRLLLLL boxR06RRRLLLLL = true := CloudMiddle.rule_of_checkRules batchRulesOK 18 rfl
theorem areaR06RRRLLLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRRLLLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRRLLLLL boxR06RRRLLLLL).symm.trans geometryR06RRRLLLLL) hit
theorem geometryR06RRRLLLLR : EfficientHigh.check ruleR06RRRLLLLR boxR06RRRLLLLR = true := CloudMiddle.rule_of_checkRules batchRulesOK 19 rfl
theorem areaR06RRRLLLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRRLLLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRRLLLLR boxR06RRRLLLLR).symm.trans geometryR06RRRLLLLR) hit
theorem areaR06RRRLLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRRLLLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06RRRLLLL 6 hit with left | right
  · exact areaR06RRRLLLLL p w left
  · exact areaR06RRRLLLLR p w right
theorem geometryR06RRRLLLR : EfficientHigh.check ruleR06RRRLLLR boxR06RRRLLLR = true := CloudMiddle.rule_of_checkRules batchRulesOK 20 rfl
theorem areaR06RRRLLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRRLLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRRLLLR boxR06RRRLLLR).symm.trans geometryR06RRRLLLR) hit
theorem areaR06RRRLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRRLLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06RRRLLL 8 hit with left | right
  · exact areaR06RRRLLLL p w left
  · exact areaR06RRRLLLR p w right
theorem geometryR06RRRLLR : EfficientHigh.check ruleR06RRRLLR boxR06RRRLLR = true := CloudMiddle.rule_of_checkRules batchRulesOK 21 rfl
theorem areaR06RRRLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRRLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRRLLR boxR06RRRLLR).symm.trans geometryR06RRRLLR) hit
theorem areaR06RRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRRLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06RRRLL 7 hit with left | right
  · exact areaR06RRRLLL p w left
  · exact areaR06RRRLLR p w right
theorem geometryR06RRRLR : EfficientHigh.check ruleR06RRRLR boxR06RRRLR = true := CloudMiddle.rule_of_checkRules batchRulesOK 22 rfl
theorem areaR06RRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRRLR boxR06RRRLR).symm.trans geometryR06RRRLR) hit
theorem areaR06RRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06RRRL 5 hit with left | right
  · exact areaR06RRRLL p w left
  · exact areaR06RRRLR p w right
theorem geometryR06RRRR : EfficientHigh.check ruleR06RRRR boxR06RRRR = true := CloudMiddle.rule_of_checkRules batchRulesOK 23 rfl
theorem areaR06RRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRRR boxR06RRRR).symm.trans geometryR06RRRR) hit
theorem areaR06RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06RRR 2 hit with left | right
  · exact areaR06RRRL p w left
  · exact areaR06RRRR p w right
theorem areaR06RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06RR 4 hit with left | right
  · exact areaR06RRL p w left
  · exact areaR06RRR p w right
theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06R 4 hit with left | right
  · exact areaR06RL p w left
  · exact areaR06RR p w right
theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06 0 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right
theorem source_R06 : stationaryView.lookup (258,1024,2,0) = some boxR06 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 6 rfl
theorem geometryR07 : EfficientHigh.check ruleR07 boxR07 = true := CloudMiddle.rule_of_checkRules batchRulesOK 24 rfl
theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07 boxR07).symm.trans geometryR07) hit
theorem source_R07 : stationaryView.lookup (258,1495,1,0) = some boxR07 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 7 rfl
theorem geometryR08 : EfficientHigh.check ruleR08 boxR08 = true := CloudMiddle.rule_of_checkRules batchRulesOK 25 rfl
theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08 boxR08).symm.trans geometryR08) hit
theorem source_R08 : stationaryView.lookup (258,1495,7,0) = some boxR08 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 8 rfl
theorem geometryR09 : EfficientHigh.check ruleR09 boxR09 = true := CloudMiddle.rule_of_checkRules batchRulesOK 26 rfl
theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09 boxR09).symm.trans geometryR09) hit
theorem source_R09 : stationaryView.lookup (258,1495,10,0) = some boxR09 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 9 rfl
end FifthStrict.CloudMiddle.LateFirstP0258B000
