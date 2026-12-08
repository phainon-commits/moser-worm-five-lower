import Cloud.Middle.SnapshotCoverage
import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0014B002
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(16506554754733027,18864634005409174),(0,14148475504056880),(14148475504056880,28296951008113761),(-16318180760227671,-10878787173485114),(8610882487532388,10763603109415485),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777),(-8159090380113836,-5439393586742557),(0,8610882487532388)]
def boxR00L : Box := [(16506554754733027,18864634005409174),(0,14148475504056880),(14148475504056880,28296951008113761),(-16318180760227671,-10878787173485114),(8610882487532388,10763603109415485),(-10878787173485114,-5439393586742557),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(0,8610882487532388)]
def boxR00LL : Box := [(16506554754733027,18864634005409174),(0,14148475504056880),(14148475504056880,28296951008113761),(-16318180760227671,-10878787173485114),(8610882487532388,10763603109415485),(-10878787173485114,-5439393586742557),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(0,4305441243766194)]
def boxR00LLL : Box := [(16506554754733027,18864634005409174),(0,14148475504056880),(14148475504056880,21222713256085320),(-16318180760227671,-10878787173485114),(8610882487532388,10763603109415485),(-10878787173485114,-5439393586742557),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(0,4305441243766194)]
def ruleR00LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 1, 11, 4, 12, 0]⟩,(.cut 0 2 true (.side 1 true) .terminal .terminal)⟩] (.branch (2,3) .done .done)
def boxR00LLR : Box := [(16506554754733027,18864634005409174),(0,14148475504056880),(21222713256085320,28296951008113761),(-16318180760227671,-10878787173485114),(8610882487532388,10763603109415485),(-10878787173485114,-5439393586742557),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(0,4305441243766194)]
def ruleR00LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 1, 11, 7, 4, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done
def boxR00LR : Box := [(16506554754733027,18864634005409174),(0,14148475504056880),(14148475504056880,28296951008113761),(-16318180760227671,-10878787173485114),(8610882487532388,10763603109415485),(-10878787173485114,-5439393586742557),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(4305441243766194,8610882487532388)]
def ruleR00LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 1, 11, 7, 4, 12]⟩,(.rotate 6 .terminal)⟩] .done
def boxR00R : Box := [(16506554754733027,18864634005409174),(0,14148475504056880),(14148475504056880,28296951008113761),(-16318180760227671,-10878787173485114),(8610882487532388,10763603109415485),(-10878787173485114,-5439393586742557),(12916323731298582,17221764975064777),(-8159090380113836,-5439393586742557),(0,8610882487532388)]
def ruleR00R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 1, 7, 8, 12]⟩,.terminal⟩] .done
def boxR01 : Box := [(14148475504056880,18864634005409174),(0,14148475504056880),(0,14148475504056880),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,17221764975064777),(-5439393586742557,-2719696793371279),(0,4305441243766194)]
def boxR01L : Box := [(14148475504056880,18864634005409174),(0,14148475504056880),(0,14148475504056880),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(0,4305441243766194)]
def ruleR01L : FullHigh.Rule := .corner [⟨⟨38720545804422912,[0, 2, 1, 4, 8]⟩,.terminal⟩,⟨⟨29364627843515136,[0, 2, 6, 1, 7, 4]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨2849220947160832,[0, 2, 6, 1, 4]⟩,.terminal⟩,⟨⟨1123199442829056,[0, 5, 1, 4]⟩,.terminal⟩] .done
def boxR01R : Box := [(14148475504056880,18864634005409174),(0,14148475504056880),(0,14148475504056880),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-16318180760227671,-10878787173485114),(12916323731298582,17221764975064777),(-5439393586742557,-2719696793371279),(0,4305441243766194)]
def ruleR01R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 7, 8]⟩,.terminal⟩] .done
def boxR02 : Box := [(14148475504056880,18864634005409174),(0,14148475504056880),(0,14148475504056880),(-21757574346970227,-16318180760227671),(12916323731298582,17221764975064777),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(-5439393586742557,-2719696793371279),(0,4305441243766194)]
def boxR02L : Box := [(14148475504056880,18864634005409174),(0,14148475504056880),(0,14148475504056880),(-21757574346970227,-16318180760227671),(12916323731298582,17221764975064777),(-21757574346970227,-16318180760227671),(8610882487532388,17221764975064777),(-5439393586742557,-2719696793371279),(0,4305441243766194)]
def boxR02LL : Box := [(14148475504056880,18864634005409174),(0,14148475504056880),(0,14148475504056880),(-21757574346970227,-16318180760227671),(12916323731298582,17221764975064777),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(0,4305441243766194)]
def boxR02LLL : Box := [(14148475504056880,18864634005409174),(0,7074237752028440),(0,14148475504056880),(-21757574346970227,-16318180760227671),(12916323731298582,17221764975064777),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(0,4305441243766194)]
def boxR02LLR : Box := [(14148475504056880,18864634005409174),(7074237752028440,14148475504056880),(0,14148475504056880),(-21757574346970227,-16318180760227671),(12916323731298582,17221764975064777),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(0,4305441243766194)]
def ruleR02LLR : FullHigh.Rule := .corner [⟨⟨24019198012642816,[0, 1, 7, 4, 8]⟩,.terminal⟩,⟨⟨24019198012642560,[0, 5, 1, 4, 8]⟩,.terminal⟩,⟨⟨24019198012642560,[0, 5, 1, 7, 4]⟩,.terminal⟩] .done
def boxR02LR : Box := [(14148475504056880,18864634005409174),(0,14148475504056880),(0,14148475504056880),(-21757574346970227,-16318180760227671),(12916323731298582,17221764975064777),(-21757574346970227,-16318180760227671),(12916323731298582,17221764975064777),(-5439393586742557,-2719696793371279),(0,4305441243766194)]
def ruleR02LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 1, 7, 4, 8]⟩,.terminal⟩] .done
def boxR02R : Box := [(14148475504056880,18864634005409174),(0,14148475504056880),(0,14148475504056880),(-21757574346970227,-16318180760227671),(12916323731298582,17221764975064777),(-16318180760227671,-10878787173485114),(8610882487532388,17221764975064777),(-5439393586742557,-2719696793371279),(0,4305441243766194)]
def boxR02RL : Box := [(14148475504056880,18864634005409174),(0,14148475504056880),(0,14148475504056880),(-21757574346970227,-16318180760227671),(12916323731298582,17221764975064777),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(0,4305441243766194)]
def boxR02RLL : Box := [(14148475504056880,18864634005409174),(0,7074237752028440),(0,14148475504056880),(-21757574346970227,-16318180760227671),(12916323731298582,17221764975064777),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(0,4305441243766194)]
def boxR02RLR : Box := [(14148475504056880,18864634005409174),(7074237752028440,14148475504056880),(0,14148475504056880),(-21757574346970227,-16318180760227671),(12916323731298582,17221764975064777),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(0,4305441243766194)]
def ruleR02RLR : FullHigh.Rule := .corner [⟨⟨24019198012642816,[0, 1, 7, 4, 8]⟩,.terminal⟩,⟨⟨24019198012642560,[0, 5, 1, 4, 8]⟩,.terminal⟩,⟨⟨24019198012642560,[0, 5, 1, 7, 4]⟩,.terminal⟩] .done
def boxR02RR : Box := [(14148475504056880,18864634005409174),(0,14148475504056880),(0,14148475504056880),(-21757574346970227,-16318180760227671),(12916323731298582,17221764975064777),(-16318180760227671,-10878787173485114),(12916323731298582,17221764975064777),(-5439393586742557,-2719696793371279),(0,4305441243766194)]
def boxR02RRL : Box := [(14148475504056880,18864634005409174),(0,7074237752028440),(0,14148475504056880),(-21757574346970227,-16318180760227671),(12916323731298582,17221764975064777),(-16318180760227671,-10878787173485114),(12916323731298582,17221764975064777),(-5439393586742557,-2719696793371279),(0,4305441243766194)]
def boxR02RRR : Box := [(14148475504056880,18864634005409174),(7074237752028440,14148475504056880),(0,14148475504056880),(-21757574346970227,-16318180760227671),(12916323731298582,17221764975064777),(-16318180760227671,-10878787173485114),(12916323731298582,17221764975064777),(-5439393586742557,-2719696793371279),(0,4305441243766194)]
def ruleR02RRR : FullHigh.Rule := .corner [⟨⟨24019198012642816,[0, 1, 7, 4, 8]⟩,.terminal⟩,⟨⟨24019198012642560,[0, 5, 1, 4, 8]⟩,.terminal⟩,⟨⟨24019198012642560,[0, 5, 1, 7, 4]⟩,.terminal⟩] .done
def boxR03 : Box := [(56593902016227524,75458536021636699),(0,28296951008113761),(0,28296951008113761),(-32636361520455340,-27196967933712784),(0,4305441243766194),(-32636361520455340,-21757574346970227),(0,17221764975064777),(-10878787173485114,0),(0,17221764975064777)]
def boxR03L : Box := [(56593902016227524,75458536021636699),(0,28296951008113761),(0,28296951008113761),(-32636361520455340,-27196967933712784),(0,4305441243766194),(-32636361520455340,-21757574346970227),(0,8610882487532388),(-10878787173485114,0),(0,17221764975064777)]
def boxR03LL : Box := [(56593902016227524,75458536021636699),(0,28296951008113761),(0,28296951008113761),(-32636361520455340,-27196967933712784),(0,4305441243766194),(-32636361520455340,-21757574346970227),(0,8610882487532388),(-10878787173485114,0),(0,8610882487532388)]
def boxR03LLL : Box := [(56593902016227524,75458536021636699),(0,14148475504056880),(0,28296951008113761),(-32636361520455340,-27196967933712784),(0,4305441243766194),(-32636361520455340,-21757574346970227),(0,8610882487532388),(-10878787173485114,0),(0,8610882487532388)]
def boxR03LLR : Box := [(56593902016227524,75458536021636699),(14148475504056880,28296951008113761),(0,28296951008113761),(-32636361520455340,-27196967933712784),(0,4305441243766194),(-32636361520455340,-21757574346970227),(0,8610882487532388),(-10878787173485114,0),(0,8610882487532388)]
def ruleR03LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 5, 2, 1, 7]⟩,.terminal⟩] .done
def boxR03LR : Box := [(56593902016227524,75458536021636699),(0,28296951008113761),(0,28296951008113761),(-32636361520455340,-27196967933712784),(0,4305441243766194),(-32636361520455340,-21757574346970227),(0,8610882487532388),(-10878787173485114,0),(8610882487532388,17221764975064777)]
def ruleR03LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 5, 2, 1, 11]⟩,.terminal⟩] .done
def boxR03R : Box := [(56593902016227524,75458536021636699),(0,28296951008113761),(0,28296951008113761),(-32636361520455340,-27196967933712784),(0,4305441243766194),(-32636361520455340,-21757574346970227),(8610882487532388,17221764975064777),(-10878787173485114,0),(0,17221764975064777)]
def ruleR03R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 2, 1, 11, 7, 8]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩] .done
def boxR04 : Box := [(56593902016227524,66026219018932111),(0,7074237752028440),(0,14148475504056880),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-21757574346970227,-10878787173485114),(2152720621883097,4305441243766194),(-10878787173485114,-5439393586742557),(0,8610882487532388)]
def boxR04L : Box := [(56593902016227524,66026219018932111),(0,7074237752028440),(0,14148475504056880),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-21757574346970227,-10878787173485114),(2152720621883097,4305441243766194),(-10878787173485114,-5439393586742557),(0,8610882487532388)]
def boxR04LL : Box := [(56593902016227524,66026219018932111),(0,7074237752028440),(0,14148475504056880),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-21757574346970227,-16318180760227671),(2152720621883097,4305441243766194),(-10878787173485114,-5439393586742557),(0,8610882487532388)]
def boxR04LLL : Box := [(56593902016227524,66026219018932111),(0,7074237752028440),(0,14148475504056880),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-21757574346970227,-16318180760227671),(2152720621883097,4305441243766194),(-10878787173485114,-5439393586742557),(0,8610882487532388)]
def ruleR04LLL : FullHigh.Rule := .corner [⟨⟨24420955231241216,[0, 2, 1, 3, 4]⟩,.terminal⟩,⟨⟨35673602708845056,[0, 2, 1, 4]⟩,.terminal⟩,⟨⟨11963036097841664,[0, 2, 1, 8]⟩,.terminal⟩] .done
def boxR04LLR : Box := [(56593902016227524,66026219018932111),(0,7074237752028440),(0,14148475504056880),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-21757574346970227,-16318180760227671),(2152720621883097,4305441243766194),(-10878787173485114,-5439393586742557),(0,8610882487532388)]
def ruleR04LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 5, 2, 1, 3, 8, 4]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩] (.branch (0,3) (.branch (2,0) .done (.branch (0,0) (.branch (1,0) .done (.branch (1,3) .done (.branch (2,1) .done .done))) .done)) .done)
def boxR04LR : Box := [(56593902016227524,66026219018932111),(0,7074237752028440),(0,14148475504056880),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-16318180760227671,-10878787173485114),(2152720621883097,4305441243766194),(-10878787173485114,-5439393586742557),(0,8610882487532388)]
def boxR04LRL : Box := [(56593902016227524,66026219018932111),(0,7074237752028440),(0,14148475504056880),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-16318180760227671,-10878787173485114),(2152720621883097,4305441243766194),(-10878787173485114,-5439393586742557),(0,8610882487532388)]
def ruleR04LRL : FullHigh.Rule := .corner [⟨⟨24420955231241216,[0, 2, 1, 3, 4]⟩,.terminal⟩,⟨⟨35673602708845056,[0, 2, 1, 4]⟩,.terminal⟩,⟨⟨11963036097841664,[0, 2, 1, 8]⟩,.terminal⟩] .done
def boxR04LRR : Box := [(56593902016227524,66026219018932111),(0,7074237752028440),(0,14148475504056880),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-16318180760227671,-10878787173485114),(2152720621883097,4305441243766194),(-10878787173485114,-5439393586742557),(0,8610882487532388)]
def ruleR04LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 5, 2, 6, 1, 11, 7, 8, 4]⟩,(.cut 0 6 true (.side 5 true) (.cut 3 6 true (.side 1 true) .terminal .terminal) .terminal)⟩] (.branch (2,1) (.branch (2,3) (.branch (1,0) (.branch (2,0) .done (.branch (0,0) .done .done)) .done) .done) .done)
def boxR04R : Box := [(56593902016227524,66026219018932111),(0,7074237752028440),(0,14148475504056880),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-21757574346970227,-10878787173485114),(2152720621883097,4305441243766194),(-10878787173485114,-5439393586742557),(0,8610882487532388)]
def ruleR04R : FullHigh.Rule := .corner [⟨⟨24420955231241216,[0, 2, 1, 3, 4]⟩,.terminal⟩,⟨⟨35673602708845056,[0, 2, 1, 4]⟩,.terminal⟩,⟨⟨11963036097841664,[0, 2, 1, 8]⟩,.terminal⟩] .done
def boxR05 : Box := [(56593902016227524,66026219018932111),(0,7074237752028440),(0,14148475504056880),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-21757574346970227,-10878787173485114),(2152720621883097,4305441243766194),(-5439393586742557,0),(0,8610882487532388)]
def boxR05L : Box := [(56593902016227524,66026219018932111),(0,7074237752028440),(0,14148475504056880),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-21757574346970227,-10878787173485114),(2152720621883097,4305441243766194),(-5439393586742557,0),(0,8610882487532388)]
def boxR05LL : Box := [(56593902016227524,66026219018932111),(0,7074237752028440),(0,14148475504056880),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-21757574346970227,-16318180760227671),(2152720621883097,4305441243766194),(-5439393586742557,0),(0,8610882487532388)]
def boxR05LLL : Box := [(56593902016227524,66026219018932111),(0,7074237752028440),(0,14148475504056880),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-21757574346970227,-16318180760227671),(2152720621883097,4305441243766194),(-5439393586742557,0),(0,8610882487532388)]
def ruleR05LLL : FullHigh.Rule := .corner [⟨⟨24420955231241216,[0, 2, 1, 3, 4]⟩,.terminal⟩,⟨⟨35673602708845056,[0, 2, 1, 4]⟩,.terminal⟩,⟨⟨11963036097841664,[0, 2, 1, 8]⟩,.terminal⟩] .done
def boxR05LLR : Box := [(56593902016227524,66026219018932111),(0,7074237752028440),(0,14148475504056880),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-21757574346970227,-16318180760227671),(2152720621883097,4305441243766194),(-5439393586742557,0),(0,8610882487532388)]
def ruleR05LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 3, 4]⟩,.terminal⟩] .done
def boxR05LR : Box := [(56593902016227524,66026219018932111),(0,7074237752028440),(0,14148475504056880),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-16318180760227671,-10878787173485114),(2152720621883097,4305441243766194),(-5439393586742557,0),(0,8610882487532388)]
def boxR05LRL : Box := [(56593902016227524,66026219018932111),(0,7074237752028440),(0,14148475504056880),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-16318180760227671,-10878787173485114),(2152720621883097,4305441243766194),(-5439393586742557,0),(0,8610882487532388)]
def ruleR05LRL : FullHigh.Rule := .corner [⟨⟨24420955231241216,[0, 2, 1, 3, 4]⟩,.terminal⟩,⟨⟨35673602708845056,[0, 2, 1, 4]⟩,.terminal⟩,⟨⟨11963036097841664,[0, 2, 1, 8]⟩,.terminal⟩] .done
def boxR05LRR : Box := [(56593902016227524,66026219018932111),(0,7074237752028440),(0,14148475504056880),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-16318180760227671,-10878787173485114),(2152720621883097,4305441243766194),(-5439393586742557,0),(0,8610882487532388)]
def ruleR05LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 2, 6, 1, 7, 8, 4]⟩,(.cut 0 4 true (.side 5 true) .terminal .terminal)⟩] .done
def boxR05R : Box := [(56593902016227524,66026219018932111),(0,7074237752028440),(0,14148475504056880),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-21757574346970227,-10878787173485114),(2152720621883097,4305441243766194),(-5439393586742557,0),(0,8610882487532388)]
def ruleR05R : FullHigh.Rule := .corner [⟨⟨24420955231241216,[0, 2, 1, 3, 4]⟩,.terminal⟩,⟨⟨35673602708845056,[0, 2, 1, 4]⟩,.terminal⟩,⟨⟨11963036097841664,[0, 2, 1, 8]⟩,.terminal⟩] .done
def boxR06 : Box := [(56593902016227524,66026219018932111),(0,7074237752028440),(0,14148475504056880),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-10878787173485114,-5439393586742557),(2152720621883097,4305441243766194),(-10878787173485114,0),(0,8610882487532388)]
def boxR06L : Box := [(56593902016227524,66026219018932111),(0,7074237752028440),(0,14148475504056880),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-10878787173485114,-5439393586742557),(2152720621883097,4305441243766194),(-10878787173485114,-5439393586742557),(0,8610882487532388)]
def boxR06LL : Box := [(56593902016227524,66026219018932111),(0,7074237752028440),(0,14148475504056880),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-10878787173485114,-5439393586742557),(2152720621883097,4305441243766194),(-10878787173485114,-5439393586742557),(0,8610882487532388)]
def ruleR06LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 6, 1, 11, 7, 8, 4]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩] .done
def boxR06LR : Box := [(56593902016227524,66026219018932111),(0,7074237752028440),(0,14148475504056880),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-10878787173485114,-5439393586742557),(2152720621883097,4305441243766194),(-10878787173485114,-5439393586742557),(0,8610882487532388)]
def ruleR06LR : FullHigh.Rule := .corner [⟨⟨24420955231241216,[0, 2, 1, 3, 4]⟩,.terminal⟩,⟨⟨35673602708845056,[0, 2, 1, 4]⟩,.terminal⟩,⟨⟨11963036097841664,[0, 2, 1, 8]⟩,.terminal⟩] .done
def boxR06R : Box := [(56593902016227524,66026219018932111),(0,7074237752028440),(0,14148475504056880),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-10878787173485114,-5439393586742557),(2152720621883097,4305441243766194),(-5439393586742557,0),(0,8610882487532388)]
def ruleR06R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 6, 1, 7, 8, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done
private def batchRules : List (FullHigh.Rule × Box) := [(ruleR00LLL,boxR00LLL),(ruleR00LLR,boxR00LLR),(ruleR00LR,boxR00LR),(ruleR00R,boxR00R),(ruleR01L,boxR01L),(ruleR01R,boxR01R),(ruleR02LLR,boxR02LLR),(ruleR02LR,boxR02LR),(ruleR02RLR,boxR02RLR),(ruleR02RRR,boxR02RRR),(ruleR03LLR,boxR03LLR),(ruleR03LR,boxR03LR),(ruleR03R,boxR03R),(ruleR04LLL,boxR04LLL),(ruleR04LLR,boxR04LLR),(ruleR04LRL,boxR04LRL),(ruleR04LRR,boxR04LRR),(ruleR04R,boxR04R),(ruleR05LLL,boxR05LLL),(ruleR05LLR,boxR05LLR),(ruleR05LRL,boxR05LRL),(ruleR05LRR,boxR05LRR),(ruleR05R,boxR05R),(ruleR06LL,boxR06LL),(ruleR06LR,boxR06LR),(ruleR06R,boxR06R)]
private def batchLook_hybridView : List (Later.SourceId × Box) := [((14,739,0,0),boxR00),((14,792,0,0),boxR01),((14,795,0,0),boxR02),((14,899,0,0),boxR03),((14,951,0,0),boxR04),((14,951,1,0),boxR05),((14,951,2,0),boxR06)]
private def batchLook_native3View : List (Later.SourceId × Box) := [((14,795,0,0),boxR02LLL),((14,795,1,0),boxR02RLL),((14,795,2,0),boxR02RRL),((14,899,0,0),boxR03LLL)]
private theorem batchAll : (CloudMiddle.checkRules batchRules && (CloudMiddle.checkLookupPart hybridView 14 batchLook_hybridView && CloudMiddle.checkLookupPart native3View 14 batchLook_native3View)) = true := by native_decide
private theorem batchRulesOK : CloudMiddle.checkRules batchRules = true := (Bool.and_eq_true_iff.mp batchAll).1
private theorem batchLookOK_hybridView : CloudMiddle.checkLookupPart hybridView 14 batchLook_hybridView = true := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp batchAll).2).1
private theorem batchLookOK_native3View : CloudMiddle.checkLookupPart native3View 14 batchLook_native3View = true := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp batchAll).2).2
theorem geometryR00LLL : EfficientHigh.check ruleR00LLL boxR00LLL = true := CloudMiddle.rule_of_checkRules batchRulesOK 0 rfl
theorem areaR00LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LLL boxR00LLL).symm.trans geometryR00LLL) hit)
theorem geometryR00LLR : EfficientHigh.check ruleR00LLR boxR00LLR = true := CloudMiddle.rule_of_checkRules batchRulesOK 1 rfl
theorem areaR00LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LLR boxR00LLR).symm.trans geometryR00LLR) hit)
theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LL 2 hit with left | right
  · exact areaR00LLL p w left
  · exact areaR00LLR p w right
theorem geometryR00LR : EfficientHigh.check ruleR00LR boxR00LR = true := CloudMiddle.rule_of_checkRules batchRulesOK 2 rfl
theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LR boxR00LR).symm.trans geometryR00LR) hit)
theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 8 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right
theorem geometryR00R : EfficientHigh.check ruleR00R boxR00R = true := CloudMiddle.rule_of_checkRules batchRulesOK 3 rfl
theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00R boxR00R).symm.trans geometryR00R) hit)
theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 6 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right
theorem source_R00 : hybridView.lookup (14,739,0,0) = some boxR00 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 0 rfl
theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := CloudMiddle.rule_of_checkRules batchRulesOK 4 rfl
theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit)
theorem geometryR01R : EfficientHigh.check ruleR01R boxR01R = true := CloudMiddle.rule_of_checkRules batchRulesOK 5 rfl
theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01R boxR01R).symm.trans geometryR01R) hit)
theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 6 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right
theorem source_R01 : hybridView.lookup (14,792,0,0) = some boxR01 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 1 rfl
theorem exactR02LLL : native3View.lookup (14,795,0,0) = some boxR02LLL := CloudMiddle.lookup_of_checkPart batchLookOK_native3View 0 rfl
theorem areaR02LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(14,795,0,0),boxR02LLL,exactR02LLL,hit⟩
theorem geometryR02LLR : EfficientHigh.check ruleR02LLR boxR02LLR = true := CloudMiddle.rule_of_checkRules batchRulesOK 6 rfl
theorem areaR02LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LLR boxR02LLR).symm.trans geometryR02LLR) hit)
theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02LL 1 hit with left | right
  · exact areaR02LLL p w left
  · exact areaR02LLR p w right
theorem geometryR02LR : EfficientHigh.check ruleR02LR boxR02LR = true := CloudMiddle.rule_of_checkRules batchRulesOK 7 rfl
theorem areaR02LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LR boxR02LR).symm.trans geometryR02LR) hit)
theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02L 6 hit with left | right
  · exact areaR02LL p w left
  · exact areaR02LR p w right
theorem exactR02RLL : native3View.lookup (14,795,1,0) = some boxR02RLL := CloudMiddle.lookup_of_checkPart batchLookOK_native3View 1 rfl
theorem areaR02RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(14,795,1,0),boxR02RLL,exactR02RLL,hit⟩
theorem geometryR02RLR : EfficientHigh.check ruleR02RLR boxR02RLR = true := CloudMiddle.rule_of_checkRules batchRulesOK 8 rfl
theorem areaR02RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RLR boxR02RLR).symm.trans geometryR02RLR) hit)
theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02RL 1 hit with left | right
  · exact areaR02RLL p w left
  · exact areaR02RLR p w right
theorem exactR02RRL : native3View.lookup (14,795,2,0) = some boxR02RRL := CloudMiddle.lookup_of_checkPart batchLookOK_native3View 2 rfl
theorem areaR02RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(14,795,2,0),boxR02RRL,exactR02RRL,hit⟩
theorem geometryR02RRR : EfficientHigh.check ruleR02RRR boxR02RRR = true := CloudMiddle.rule_of_checkRules batchRulesOK 9 rfl
theorem areaR02RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RRR boxR02RRR).symm.trans geometryR02RRR) hit)
theorem areaR02RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02RR 1 hit with left | right
  · exact areaR02RRL p w left
  · exact areaR02RRR p w right
theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02R 6 hit with left | right
  · exact areaR02RL p w left
  · exact areaR02RR p w right
theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 5 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right
theorem source_R02 : hybridView.lookup (14,795,0,0) = some boxR02 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 2 rfl
theorem exactR03LLL : native3View.lookup (14,899,0,0) = some boxR03LLL := CloudMiddle.lookup_of_checkPart batchLookOK_native3View 3 rfl
theorem areaR03LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(14,899,0,0),boxR03LLL,exactR03LLL,hit⟩
theorem geometryR03LLR : EfficientHigh.check ruleR03LLR boxR03LLR = true := CloudMiddle.rule_of_checkRules batchRulesOK 10 rfl
theorem areaR03LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LLR boxR03LLR).symm.trans geometryR03LLR) hit)
theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03LL 1 hit with left | right
  · exact areaR03LLL p w left
  · exact areaR03LLR p w right
theorem geometryR03LR : EfficientHigh.check ruleR03LR boxR03LR = true := CloudMiddle.rule_of_checkRules batchRulesOK 11 rfl
theorem areaR03LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LR boxR03LR).symm.trans geometryR03LR) hit)
theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03L 8 hit with left | right
  · exact areaR03LL p w left
  · exact areaR03LR p w right
theorem geometryR03R : EfficientHigh.check ruleR03R boxR03R = true := CloudMiddle.rule_of_checkRules batchRulesOK 12 rfl
theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03R boxR03R).symm.trans geometryR03R) hit)
theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 6 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right
theorem source_R03 : hybridView.lookup (14,899,0,0) = some boxR03 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 3 rfl
theorem geometryR04LLL : EfficientHigh.check ruleR04LLL boxR04LLL = true := CloudMiddle.rule_of_checkRules batchRulesOK 13 rfl
theorem areaR04LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LLL boxR04LLL).symm.trans geometryR04LLL) hit)
theorem geometryR04LLR : EfficientHigh.check ruleR04LLR boxR04LLR = true := CloudMiddle.rule_of_checkRules batchRulesOK 14 rfl
theorem areaR04LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LLR boxR04LLR).symm.trans geometryR04LLR) hit)
theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04LL 4 hit with left | right
  · exact areaR04LLL p w left
  · exact areaR04LLR p w right
theorem geometryR04LRL : EfficientHigh.check ruleR04LRL boxR04LRL = true := CloudMiddle.rule_of_checkRules batchRulesOK 15 rfl
theorem areaR04LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LRL boxR04LRL).symm.trans geometryR04LRL) hit)
theorem geometryR04LRR : EfficientHigh.check ruleR04LRR boxR04LRR = true := CloudMiddle.rule_of_checkRules batchRulesOK 16 rfl
theorem areaR04LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LRR boxR04LRR).symm.trans geometryR04LRR) hit)
theorem areaR04LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04LR 4 hit with left | right
  · exact areaR04LRL p w left
  · exact areaR04LRR p w right
theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04L 5 hit with left | right
  · exact areaR04LL p w left
  · exact areaR04LR p w right
theorem geometryR04R : EfficientHigh.check ruleR04R boxR04R = true := CloudMiddle.rule_of_checkRules batchRulesOK 17 rfl
theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04R boxR04R).symm.trans geometryR04R) hit)
theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 3 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right
theorem source_R04 : hybridView.lookup (14,951,0,0) = some boxR04 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 4 rfl
theorem geometryR05LLL : EfficientHigh.check ruleR05LLL boxR05LLL = true := CloudMiddle.rule_of_checkRules batchRulesOK 18 rfl
theorem areaR05LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LLL boxR05LLL).symm.trans geometryR05LLL) hit)
theorem geometryR05LLR : EfficientHigh.check ruleR05LLR boxR05LLR = true := CloudMiddle.rule_of_checkRules batchRulesOK 19 rfl
theorem areaR05LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LLR boxR05LLR).symm.trans geometryR05LLR) hit)
theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05LL 4 hit with left | right
  · exact areaR05LLL p w left
  · exact areaR05LLR p w right
theorem geometryR05LRL : EfficientHigh.check ruleR05LRL boxR05LRL = true := CloudMiddle.rule_of_checkRules batchRulesOK 20 rfl
theorem areaR05LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LRL boxR05LRL).symm.trans geometryR05LRL) hit)
theorem geometryR05LRR : EfficientHigh.check ruleR05LRR boxR05LRR = true := CloudMiddle.rule_of_checkRules batchRulesOK 21 rfl
theorem areaR05LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LRR boxR05LRR).symm.trans geometryR05LRR) hit)
theorem areaR05LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05LR 4 hit with left | right
  · exact areaR05LRL p w left
  · exact areaR05LRR p w right
theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05L 5 hit with left | right
  · exact areaR05LL p w left
  · exact areaR05LR p w right
theorem geometryR05R : EfficientHigh.check ruleR05R boxR05R = true := CloudMiddle.rule_of_checkRules batchRulesOK 22 rfl
theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05R boxR05R).symm.trans geometryR05R) hit)
theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 3 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right
theorem source_R05 : hybridView.lookup (14,951,1,0) = some boxR05 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 5 rfl
theorem geometryR06LL : EfficientHigh.check ruleR06LL boxR06LL = true := CloudMiddle.rule_of_checkRules batchRulesOK 23 rfl
theorem areaR06LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LL boxR06LL).symm.trans geometryR06LL) hit)
theorem geometryR06LR : EfficientHigh.check ruleR06LR boxR06LR = true := CloudMiddle.rule_of_checkRules batchRulesOK 24 rfl
theorem areaR06LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LR boxR06LR).symm.trans geometryR06LR) hit)
theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06L 3 hit with left | right
  · exact areaR06LL p w left
  · exact areaR06LR p w right
theorem geometryR06R : EfficientHigh.check ruleR06R boxR06R = true := CloudMiddle.rule_of_checkRules batchRulesOK 25 rfl
theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06R boxR06R).symm.trans geometryR06R) hit)
theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 7 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right
theorem source_R06 : hybridView.lookup (14,951,2,0) = some boxR06 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 6 rfl
end FifthStrict.CloudMiddle.Native3P0014B002
