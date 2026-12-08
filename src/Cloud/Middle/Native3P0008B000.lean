import Cloud.Middle.SnapshotCoverage
import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0008B000
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(61310060517579817,66026219018932111),(0,14148475504056880),(3537118876014220,7074237752028440),(-24477271140341506,-21757574346970227),(0,2152720621883097),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-6799241983428197,-5439393586742557),(-2152720621883098,0)]
def boxR00L : Box := [(61310060517579817,66026219018932111),(0,14148475504056880),(3537118876014220,7074237752028440),(-24477271140341506,-21757574346970227),(0,2152720621883097),(-21757574346970227,-16318180760227671),(-8610882487532389,0),(-6799241983428197,-5439393586742557),(-2152720621883098,0)]
def boxR00LL : Box := [(61310060517579817,66026219018932111),(0,14148475504056880),(3537118876014220,7074237752028440),(-24477271140341506,-21757574346970227),(0,2152720621883097),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-6799241983428197,-5439393586742557),(-2152720621883098,0)]
def ruleR00LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 9, 5, 6, 1, 3]⟩,(.rotate 3 .terminal)⟩] .done
def boxR00LR : Box := [(61310060517579817,66026219018932111),(0,14148475504056880),(3537118876014220,7074237752028440),(-24477271140341506,-21757574346970227),(0,2152720621883097),(-21757574346970227,-16318180760227671),(-4305441243766195,0),(-6799241983428197,-5439393586742557),(-2152720621883098,0)]
def ruleR00LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 9, 5, 2, 6, 10, 1, 7, 8]⟩,(.cut 1 5 true (.side 5 true) .terminal (.cut 2 5 true (.side 8 true) .terminal .terminal))⟩] (.branch (1,1) (.branch (1,0) (.branch (2,1) .done (.branch (1,3) .done .done)) .done) .done)
def boxR00R : Box := [(61310060517579817,66026219018932111),(0,14148475504056880),(3537118876014220,7074237752028440),(-24477271140341506,-21757574346970227),(0,2152720621883097),(-16318180760227671,-10878787173485114),(-8610882487532389,0),(-6799241983428197,-5439393586742557),(-2152720621883098,0)]
def boxR00RL : Box := [(61310060517579817,66026219018932111),(0,14148475504056880),(3537118876014220,7074237752028440),(-24477271140341506,-21757574346970227),(0,2152720621883097),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-6799241983428197,-5439393586742557),(-2152720621883098,0)]
def ruleR00RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 9, 5, 6, 1, 3]⟩,(.rotate 3 .terminal)⟩] .done
def boxR00RR : Box := [(61310060517579817,66026219018932111),(0,14148475504056880),(3537118876014220,7074237752028440),(-24477271140341506,-21757574346970227),(0,2152720621883097),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-6799241983428197,-5439393586742557),(-2152720621883098,0)]
def ruleR00RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 9, 2, 6, 10, 1, 7, 8]⟩,(.rotate 1 .terminal)⟩] .done
def boxR01 : Box := [(56593902016227524,66026219018932111),(0,14148475504056880),(0,3537118876014220),(-27196967933712784,-21757574346970227),(2152720621883097,4305441243766194),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-6799241983428197,-5439393586742557),(-2152720621883098,0)]
def boxR01L : Box := [(56593902016227524,66026219018932111),(0,14148475504056880),(0,3537118876014220),(-27196967933712784,-21757574346970227),(2152720621883097,4305441243766194),(-21757574346970227,-16318180760227671),(-8610882487532389,0),(-6799241983428197,-5439393586742557),(-2152720621883098,0)]
def boxR01LL : Box := [(56593902016227524,66026219018932111),(0,14148475504056880),(0,3537118876014220),(-27196967933712784,-21757574346970227),(2152720621883097,4305441243766194),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-6799241983428197,-5439393586742557),(-2152720621883098,0)]
def ruleR01LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 9, 5, 6, 10, 1, 3]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done
def boxR01LR : Box := [(56593902016227524,66026219018932111),(0,14148475504056880),(0,3537118876014220),(-27196967933712784,-21757574346970227),(2152720621883097,4305441243766194),(-21757574346970227,-16318180760227671),(-4305441243766195,0),(-6799241983428197,-5439393586742557),(-2152720621883098,0)]
def ruleR01LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 9, 2, 10, 1]⟩,.terminal⟩] .done
def boxR01R : Box := [(56593902016227524,66026219018932111),(0,14148475504056880),(0,3537118876014220),(-27196967933712784,-21757574346970227),(2152720621883097,4305441243766194),(-16318180760227671,-10878787173485114),(-8610882487532389,0),(-6799241983428197,-5439393586742557),(-2152720621883098,0)]
def ruleR01R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 9, 2, 10, 1]⟩,.terminal⟩] .done
def boxR02 : Box := [(56593902016227524,61310060517579817),(0,28296951008113761),(0,28296951008113761),(-27196967933712784,-21757574346970227),(0,4305441243766194),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]
def boxR02L : Box := [(56593902016227524,61310060517579817),(0,14148475504056880),(0,28296951008113761),(-27196967933712784,-21757574346970227),(0,4305441243766194),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]
def boxR02LL : Box := [(56593902016227524,61310060517579817),(0,14148475504056880),(0,14148475504056880),(-27196967933712784,-21757574346970227),(0,4305441243766194),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]
def boxR02LLL : Box := [(56593902016227524,61310060517579817),(0,14148475504056880),(0,14148475504056880),(-27196967933712784,-21757574346970227),(0,4305441243766194),(-21757574346970227,-16318180760227671),(-8610882487532389,0),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]
def boxR02LLR : Box := [(56593902016227524,61310060517579817),(0,14148475504056880),(0,14148475504056880),(-27196967933712784,-21757574346970227),(0,4305441243766194),(-16318180760227671,-10878787173485114),(-8610882487532389,0),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]
def boxR02LR : Box := [(56593902016227524,61310060517579817),(0,14148475504056880),(14148475504056880,28296951008113761),(-27196967933712784,-21757574346970227),(0,4305441243766194),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]
def ruleR02LR : FullHigh.Rule := .corner [⟨⟨31402540699030272,[4, 9, 2, 1, 11]⟩,.terminal⟩,⟨⟨35796435518022656,[4, 0, 2, 10, 1]⟩,.terminal⟩,⟨⟨4858617820875008,[4, 9, 2, 10, 1]⟩,.terminal⟩] .done
def boxR02R : Box := [(56593902016227524,61310060517579817),(14148475504056880,28296951008113761),(0,28296951008113761),(-27196967933712784,-21757574346970227),(0,4305441243766194),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]
def boxR02RL : Box := [(56593902016227524,61310060517579817),(14148475504056880,28296951008113761),(0,14148475504056880),(-27196967933712784,-21757574346970227),(0,4305441243766194),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]
def boxR02RLL : Box := [(56593902016227524,61310060517579817),(14148475504056880,28296951008113761),(0,14148475504056880),(-27196967933712784,-21757574346970227),(0,4305441243766194),(-21757574346970227,-16318180760227671),(-8610882487532389,0),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]
def boxR02RLR : Box := [(56593902016227524,61310060517579817),(14148475504056880,28296951008113761),(0,14148475504056880),(-27196967933712784,-21757574346970227),(0,4305441243766194),(-16318180760227671,-10878787173485114),(-8610882487532389,0),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]
def ruleR02RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 9, 2, 5, 6, 10, 1, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] (.branch (1,0) (.branch (2,1) .done (.branch (0,0) .done .done)) .done)
def boxR02RR : Box := [(56593902016227524,61310060517579817),(14148475504056880,28296951008113761),(14148475504056880,28296951008113761),(-27196967933712784,-21757574346970227),(0,4305441243766194),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]
def ruleR02RR : FullHigh.Rule := .corner [⟨⟨31402540699030272,[4, 9, 2, 1, 11]⟩,.terminal⟩,⟨⟨35796435518022656,[4, 0, 2, 10, 1]⟩,.terminal⟩,⟨⟨4858617820875008,[4, 9, 2, 10, 1]⟩,.terminal⟩] .done
def boxR03 : Box := [(56593902016227524,66026219018932111),(0,28296951008113761),(0,28296951008113761),(-27196967933712784,-21757574346970227),(4305441243766194,8610882487532388),(-32636361520455340,-21757574346970227),(-17221764975064777,0),(-10878787173485114,0),(-17221764975064777,0)]
def boxR03L : Box := [(56593902016227524,66026219018932111),(0,28296951008113761),(0,28296951008113761),(-27196967933712784,-21757574346970227),(4305441243766194,8610882487532388),(-32636361520455340,-21757574346970227),(-17221764975064777,-8610882487532389),(-10878787173485114,0),(-17221764975064777,0)]
def ruleR03L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 8, 5, 6, 1]⟩,.terminal⟩] .done
def boxR03R : Box := [(56593902016227524,66026219018932111),(0,28296951008113761),(0,28296951008113761),(-27196967933712784,-21757574346970227),(4305441243766194,8610882487532388),(-32636361520455340,-21757574346970227),(-8610882487532389,0),(-10878787173485114,0),(-17221764975064777,0)]
def boxR03RL : Box := [(56593902016227524,66026219018932111),(0,28296951008113761),(0,28296951008113761),(-27196967933712784,-21757574346970227),(4305441243766194,8610882487532388),(-32636361520455340,-21757574346970227),(-8610882487532389,0),(-10878787173485114,0),(-17221764975064777,-8610882487532389)]
def boxR03RLL : Box := [(56593902016227524,66026219018932111),(0,14148475504056880),(0,28296951008113761),(-27196967933712784,-21757574346970227),(4305441243766194,8610882487532388),(-32636361520455340,-21757574346970227),(-8610882487532389,0),(-10878787173485114,0),(-17221764975064777,-8610882487532389)]
def ruleR03RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 9, 10, 1, 3]⟩,.terminal⟩] .done
def boxR03RLR : Box := [(56593902016227524,66026219018932111),(14148475504056880,28296951008113761),(0,28296951008113761),(-27196967933712784,-21757574346970227),(4305441243766194,8610882487532388),(-32636361520455340,-21757574346970227),(-8610882487532389,0),(-10878787173485114,0),(-17221764975064777,-8610882487532389)]
def boxR03RR : Box := [(56593902016227524,66026219018932111),(0,28296951008113761),(0,28296951008113761),(-27196967933712784,-21757574346970227),(4305441243766194,8610882487532388),(-32636361520455340,-21757574346970227),(-8610882487532389,0),(-10878787173485114,0),(-8610882487532389,0)]
def boxR03RRL : Box := [(56593902016227524,66026219018932111),(0,14148475504056880),(0,28296951008113761),(-27196967933712784,-21757574346970227),(4305441243766194,8610882487532388),(-32636361520455340,-21757574346970227),(-8610882487532389,0),(-10878787173485114,0),(-8610882487532389,0)]
def ruleR03RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 5, 6, 1, 3]⟩,.terminal⟩] (.branch (1,1) .done (.branch (0,1) (.branch (1,0) .done (.branch (0,3) .done .done)) .done))
def boxR03RRR : Box := [(56593902016227524,66026219018932111),(14148475504056880,28296951008113761),(0,28296951008113761),(-27196967933712784,-21757574346970227),(4305441243766194,8610882487532388),(-32636361520455340,-21757574346970227),(-8610882487532389,0),(-10878787173485114,0),(-8610882487532389,0)]
def boxR04 : Box := [(56593902016227524,66026219018932111),(28296951008113761,56593902016227522),(0,28296951008113761),(-27196967933712784,-21757574346970227),(4305441243766194,8610882487532388),(-32636361520455340,-21757574346970227),(-17221764975064777,0),(-10878787173485114,0),(-17221764975064777,0)]
def boxR04L : Box := [(56593902016227524,66026219018932111),(28296951008113761,56593902016227522),(0,28296951008113761),(-27196967933712784,-21757574346970227),(4305441243766194,8610882487532388),(-32636361520455340,-21757574346970227),(-17221764975064777,-8610882487532389),(-10878787173485114,0),(-17221764975064777,0)]
def ruleR04L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[8, 5, 1, 3, 4]⟩,.terminal⟩] .done
def boxR04R : Box := [(56593902016227524,66026219018932111),(28296951008113761,56593902016227522),(0,28296951008113761),(-27196967933712784,-21757574346970227),(4305441243766194,8610882487532388),(-32636361520455340,-21757574346970227),(-8610882487532389,0),(-10878787173485114,0),(-17221764975064777,0)]
def boxR04RL : Box := [(56593902016227524,66026219018932111),(28296951008113761,56593902016227522),(0,28296951008113761),(-27196967933712784,-21757574346970227),(4305441243766194,8610882487532388),(-32636361520455340,-21757574346970227),(-8610882487532389,0),(-10878787173485114,0),(-17221764975064777,-8610882487532389)]
def ruleR04RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 10, 1, 3, 4]⟩,.terminal⟩] .done
def boxR04RR : Box := [(56593902016227524,66026219018932111),(28296951008113761,56593902016227522),(0,28296951008113761),(-27196967933712784,-21757574346970227),(4305441243766194,8610882487532388),(-32636361520455340,-21757574346970227),(-8610882487532389,0),(-10878787173485114,0),(-8610882487532389,0)]
def boxR04RRL : Box := [(56593902016227524,66026219018932111),(28296951008113761,42445426512170641),(0,28296951008113761),(-27196967933712784,-21757574346970227),(4305441243766194,8610882487532388),(-32636361520455340,-21757574346970227),(-8610882487532389,0),(-10878787173485114,0),(-8610882487532389,0)]
def boxR04RRR : Box := [(56593902016227524,66026219018932111),(42445426512170641,56593902016227522),(0,28296951008113761),(-27196967933712784,-21757574346970227),(4305441243766194,8610882487532388),(-32636361520455340,-21757574346970227),(-8610882487532389,0),(-10878787173485114,0),(-8610882487532389,0)]
def ruleR04RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[8, 5, 1, 3, 4]⟩,.terminal⟩] .done
def boxR05 : Box := [(56593902016227524,66026219018932111),(0,28296951008113761),(0,28296951008113761),(-27196967933712784,-21757574346970227),(4305441243766194,8610882487532388),(-21757574346970227,-10878787173485114),(-17221764975064777,0),(-10878787173485114,0),(-17221764975064777,0)]
def boxR05L : Box := [(56593902016227524,66026219018932111),(0,28296951008113761),(0,28296951008113761),(-27196967933712784,-21757574346970227),(4305441243766194,8610882487532388),(-21757574346970227,-10878787173485114),(-17221764975064777,-8610882487532389),(-10878787173485114,0),(-17221764975064777,0)]
def ruleR05L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 9, 5, 6, 10, 1, 3]⟩,(.cut 3 6 true (.side 10 true) .terminal .terminal)⟩] .done
def boxR05R : Box := [(56593902016227524,66026219018932111),(0,28296951008113761),(0,28296951008113761),(-27196967933712784,-21757574346970227),(4305441243766194,8610882487532388),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-10878787173485114,0),(-17221764975064777,0)]
def boxR05RL : Box := [(56593902016227524,66026219018932111),(0,28296951008113761),(0,28296951008113761),(-27196967933712784,-21757574346970227),(4305441243766194,8610882487532388),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-10878787173485114,0),(-17221764975064777,-8610882487532389)]
def ruleR05RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 9, 10, 1, 3]⟩,.terminal⟩] .done
def boxR05RR : Box := [(56593902016227524,66026219018932111),(0,28296951008113761),(0,28296951008113761),(-27196967933712784,-21757574346970227),(4305441243766194,8610882487532388),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-10878787173485114,0),(-8610882487532389,0)]
def boxR05RRL : Box := [(56593902016227524,66026219018932111),(0,14148475504056880),(0,28296951008113761),(-27196967933712784,-21757574346970227),(4305441243766194,8610882487532388),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-10878787173485114,0),(-8610882487532389,0)]
def boxR05RRR : Box := [(56593902016227524,66026219018932111),(14148475504056880,28296951008113761),(0,28296951008113761),(-27196967933712784,-21757574346970227),(4305441243766194,8610882487532388),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-10878787173485114,0),(-8610882487532389,0)]
def boxR06 : Box := [(56593902016227524,66026219018932111),(0,28296951008113761),(0,28296951008113761),(-27196967933712784,-21757574346970227),(4305441243766194,8610882487532388),(-10878787173485114,0),(-17221764975064777,0),(-10878787173485114,0),(-17221764975064777,0)]
def boxR06L : Box := [(56593902016227524,66026219018932111),(0,28296951008113761),(0,28296951008113761),(-27196967933712784,-21757574346970227),(4305441243766194,8610882487532388),(-10878787173485114,0),(-17221764975064777,-8610882487532389),(-10878787173485114,0),(-17221764975064777,0)]
def ruleR06L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 9, 5, 6, 1, 3]⟩,(.cut 3 5 true (.side 1 true) .terminal .terminal)⟩] .done
def boxR06R : Box := [(56593902016227524,66026219018932111),(0,28296951008113761),(0,28296951008113761),(-27196967933712784,-21757574346970227),(4305441243766194,8610882487532388),(-10878787173485114,0),(-8610882487532389,0),(-10878787173485114,0),(-17221764975064777,0)]
def boxR06RL : Box := [(56593902016227524,66026219018932111),(0,28296951008113761),(0,28296951008113761),(-27196967933712784,-21757574346970227),(4305441243766194,8610882487532388),(-10878787173485114,0),(-8610882487532389,0),(-10878787173485114,0),(-17221764975064777,-8610882487532389)]
def ruleR06RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 9, 10, 1, 3]⟩,.terminal⟩] .done
def boxR06RR : Box := [(56593902016227524,66026219018932111),(0,28296951008113761),(0,28296951008113761),(-27196967933712784,-21757574346970227),(4305441243766194,8610882487532388),(-10878787173485114,0),(-8610882487532389,0),(-10878787173485114,0),(-8610882487532389,0)]
def boxR06RRL : Box := [(56593902016227524,66026219018932111),(0,14148475504056880),(0,28296951008113761),(-27196967933712784,-21757574346970227),(4305441243766194,8610882487532388),(-10878787173485114,0),(-8610882487532389,0),(-10878787173485114,0),(-8610882487532389,0)]
def boxR06RRR : Box := [(56593902016227524,66026219018932111),(14148475504056880,28296951008113761),(0,28296951008113761),(-27196967933712784,-21757574346970227),(4305441243766194,8610882487532388),(-10878787173485114,0),(-8610882487532389,0),(-10878787173485114,0),(-8610882487532389,0)]
def boxR07 : Box := [(56593902016227524,66026219018932111),(28296951008113761,56593902016227522),(0,28296951008113761),(-27196967933712784,-21757574346970227),(4305441243766194,8610882487532388),(-21757574346970227,-10878787173485114),(-17221764975064777,0),(-10878787173485114,0),(-17221764975064777,0)]
def boxR07L : Box := [(56593902016227524,66026219018932111),(28296951008113761,56593902016227522),(0,28296951008113761),(-27196967933712784,-21757574346970227),(4305441243766194,8610882487532388),(-21757574346970227,-10878787173485114),(-17221764975064777,-8610882487532389),(-10878787173485114,0),(-17221764975064777,0)]
def ruleR07L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 9, 5, 10, 3]⟩,.terminal⟩] .done
def boxR07R : Box := [(56593902016227524,66026219018932111),(28296951008113761,56593902016227522),(0,28296951008113761),(-27196967933712784,-21757574346970227),(4305441243766194,8610882487532388),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-10878787173485114,0),(-17221764975064777,0)]
def boxR07RL : Box := [(56593902016227524,66026219018932111),(28296951008113761,56593902016227522),(0,28296951008113761),(-27196967933712784,-21757574346970227),(4305441243766194,8610882487532388),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-10878787173485114,0),(-17221764975064777,-8610882487532389)]
def ruleR07RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 9, 5, 10, 1, 3]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done
def boxR07RR : Box := [(56593902016227524,66026219018932111),(28296951008113761,56593902016227522),(0,28296951008113761),(-27196967933712784,-21757574346970227),(4305441243766194,8610882487532388),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-10878787173485114,0),(-8610882487532389,0)]
def boxR07RRL : Box := [(56593902016227524,66026219018932111),(28296951008113761,42445426512170641),(0,28296951008113761),(-27196967933712784,-21757574346970227),(4305441243766194,8610882487532388),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-10878787173485114,0),(-8610882487532389,0)]
def boxR07RRR : Box := [(56593902016227524,66026219018932111),(42445426512170641,56593902016227522),(0,28296951008113761),(-27196967933712784,-21757574346970227),(4305441243766194,8610882487532388),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-10878787173485114,0),(-8610882487532389,0)]
def ruleR07RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 9, 5, 1, 3]⟩,.terminal⟩] (.branch (1,1) .done (.branch (0,1) (.branch (2,0) .done (.branch (2,3) (.branch (2,1) .done .done) (.branch (2,1) .done .done))) .done))
def boxR08 : Box := [(56593902016227524,66026219018932111),(28296951008113761,56593902016227522),(0,28296951008113761),(-27196967933712784,-21757574346970227),(4305441243766194,8610882487532388),(-10878787173485114,0),(-17221764975064777,0),(-10878787173485114,0),(-17221764975064777,0)]
def boxR08L : Box := [(56593902016227524,66026219018932111),(28296951008113761,56593902016227522),(0,28296951008113761),(-27196967933712784,-21757574346970227),(4305441243766194,8610882487532388),(-10878787173485114,0),(-17221764975064777,-8610882487532389),(-10878787173485114,0),(-17221764975064777,0)]
def ruleR08L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 9, 5, 6, 10, 1, 3]⟩,(.cut 2 6 true (.side 6 true) .terminal .terminal)⟩] .done
def boxR08R : Box := [(56593902016227524,66026219018932111),(28296951008113761,56593902016227522),(0,28296951008113761),(-27196967933712784,-21757574346970227),(4305441243766194,8610882487532388),(-10878787173485114,0),(-8610882487532389,0),(-10878787173485114,0),(-17221764975064777,0)]
def ruleR08R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 5, 1, 7]⟩,.terminal⟩] .done
def boxR09 : Box := [(56593902016227524,66026219018932111),(0,14148475504056880),(0,14148475504056880),(-21757574346970227,-16318180760227671),(0,2152720621883097),(-21757574346970227,-16318180760227671),(-2152720621883098,0),(-2719696793371279,0),(-4305441243766195,0)]
def boxR09L : Box := [(56593902016227524,66026219018932111),(0,7074237752028440),(0,14148475504056880),(-21757574346970227,-16318180760227671),(0,2152720621883097),(-21757574346970227,-16318180760227671),(-2152720621883098,0),(-2719696793371279,0),(-4305441243766195,0)]
def ruleR09L : FullHigh.Rule := .corner [⟨⟨13985055121369600,[0, 5, 2, 1, 4]⟩,.terminal⟩,⟨⟨4851701781397760,[0, 2, 1, 3, 4]⟩,.terminal⟩,⟨⟨2276624292721152,[0, 2, 1, 8, 4]⟩,.terminal⟩,⟨⟨3215681891926528,[5, 2, 1, 7, 4]⟩,.terminal⟩,⟨⟨47728530950512896,[0, 5, 6, 1, 7, 8]⟩,.terminal⟩] (.branch (0,0) (.branch (1,1) (.branch (1,3) (.branch (0,1) .done .done) .done) .done) .done)
def boxR09R : Box := [(56593902016227524,66026219018932111),(7074237752028440,14148475504056880),(0,14148475504056880),(-21757574346970227,-16318180760227671),(0,2152720621883097),(-21757574346970227,-16318180760227671),(-2152720621883098,0),(-2719696793371279,0),(-4305441243766195,0)]
def ruleR09R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 2, 1, 7, 4]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩] .done
private def batchRules : List (FullHigh.Rule × Box) := [(ruleR00LL,boxR00LL),(ruleR00LR,boxR00LR),(ruleR00RL,boxR00RL),(ruleR00RR,boxR00RR),(ruleR01LL,boxR01LL),(ruleR01LR,boxR01LR),(ruleR01R,boxR01R),(ruleR02LR,boxR02LR),(ruleR02RLR,boxR02RLR),(ruleR02RR,boxR02RR),(ruleR03L,boxR03L),(ruleR03RLL,boxR03RLL),(ruleR03RRL,boxR03RRL),(ruleR04L,boxR04L),(ruleR04RL,boxR04RL),(ruleR04RRR,boxR04RRR),(ruleR05L,boxR05L),(ruleR05RL,boxR05RL),(ruleR06L,boxR06L),(ruleR06RL,boxR06RL),(ruleR07L,boxR07L),(ruleR07RL,boxR07RL),(ruleR07RRR,boxR07RRR),(ruleR08L,boxR08L),(ruleR08R,boxR08R),(ruleR09L,boxR09L),(ruleR09R,boxR09R)]
private def batchLook_hybridView : List (Later.SourceId × Box) := [((8,101,0,0),boxR00),((8,102,0,0),boxR01),((8,108,0,0),boxR02),((8,114,0,0),boxR03),((8,114,1,0),boxR04),((8,114,2,0),boxR05),((8,114,3,0),boxR06),((8,114,4,0),boxR07),((8,114,5,0),boxR08),((8,181,0,0),boxR09)]
private def batchLook_native3View : List (Later.SourceId × Box) := [((8,108,0,0),boxR02LLL),((8,108,1,0),boxR02LLR),((8,108,2,0),boxR02RLL),((8,114,0,0),boxR03RLR),((8,114,1,0),boxR03RRR),((8,114,2,0),boxR04RRL),((8,114,3,0),boxR05RRL),((8,114,4,0),boxR05RRR),((8,114,5,0),boxR06RRL),((8,114,6,0),boxR06RRR),((8,114,7,0),boxR07RRL)]
private theorem batchAll : (CloudMiddle.checkRules batchRules && (CloudMiddle.checkLookupPart hybridView 8 batchLook_hybridView && CloudMiddle.checkLookupPart native3View 8 batchLook_native3View)) = true := by native_decide
private theorem batchRulesOK : CloudMiddle.checkRules batchRules = true := (Bool.and_eq_true_iff.mp batchAll).1
private theorem batchLookOK_hybridView : CloudMiddle.checkLookupPart hybridView 8 batchLook_hybridView = true := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp batchAll).2).1
private theorem batchLookOK_native3View : CloudMiddle.checkLookupPart native3View 8 batchLook_native3View = true := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp batchAll).2).2
theorem geometryR00LL : EfficientHigh.check ruleR00LL boxR00LL = true := CloudMiddle.rule_of_checkRules batchRulesOK 0 rfl
theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LL boxR00LL).symm.trans geometryR00LL) hit)
theorem geometryR00LR : EfficientHigh.check ruleR00LR boxR00LR = true := CloudMiddle.rule_of_checkRules batchRulesOK 1 rfl
theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LR boxR00LR).symm.trans geometryR00LR) hit)
theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 6 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right
theorem geometryR00RL : EfficientHigh.check ruleR00RL boxR00RL = true := CloudMiddle.rule_of_checkRules batchRulesOK 2 rfl
theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RL boxR00RL).symm.trans geometryR00RL) hit)
theorem geometryR00RR : EfficientHigh.check ruleR00RR boxR00RR = true := CloudMiddle.rule_of_checkRules batchRulesOK 3 rfl
theorem areaR00RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RR boxR00RR).symm.trans geometryR00RR) hit)
theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00R 6 hit with left | right
  · exact areaR00RL p w left
  · exact areaR00RR p w right
theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 5 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right
theorem source_R00 : hybridView.lookup (8,101,0,0) = some boxR00 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 0 rfl
theorem geometryR01LL : EfficientHigh.check ruleR01LL boxR01LL = true := CloudMiddle.rule_of_checkRules batchRulesOK 4 rfl
theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LL boxR01LL).symm.trans geometryR01LL) hit)
theorem geometryR01LR : EfficientHigh.check ruleR01LR boxR01LR = true := CloudMiddle.rule_of_checkRules batchRulesOK 5 rfl
theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LR boxR01LR).symm.trans geometryR01LR) hit)
theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 6 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right
theorem geometryR01R : EfficientHigh.check ruleR01R boxR01R = true := CloudMiddle.rule_of_checkRules batchRulesOK 6 rfl
theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01R boxR01R).symm.trans geometryR01R) hit)
theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 5 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right
theorem source_R01 : hybridView.lookup (8,102,0,0) = some boxR01 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 1 rfl
theorem exactR02LLL : native3View.lookup (8,108,0,0) = some boxR02LLL := CloudMiddle.lookup_of_checkPart batchLookOK_native3View 0 rfl
theorem areaR02LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(8,108,0,0),boxR02LLL,exactR02LLL,hit⟩
theorem exactR02LLR : native3View.lookup (8,108,1,0) = some boxR02LLR := CloudMiddle.lookup_of_checkPart batchLookOK_native3View 1 rfl
theorem areaR02LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(8,108,1,0),boxR02LLR,exactR02LLR,hit⟩
theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02LL 5 hit with left | right
  · exact areaR02LLL p w left
  · exact areaR02LLR p w right
theorem geometryR02LR : EfficientHigh.check ruleR02LR boxR02LR = true := CloudMiddle.rule_of_checkRules batchRulesOK 7 rfl
theorem areaR02LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LR boxR02LR).symm.trans geometryR02LR) hit)
theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02L 2 hit with left | right
  · exact areaR02LL p w left
  · exact areaR02LR p w right
theorem exactR02RLL : native3View.lookup (8,108,2,0) = some boxR02RLL := CloudMiddle.lookup_of_checkPart batchLookOK_native3View 2 rfl
theorem areaR02RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(8,108,2,0),boxR02RLL,exactR02RLL,hit⟩
theorem geometryR02RLR : EfficientHigh.check ruleR02RLR boxR02RLR = true := CloudMiddle.rule_of_checkRules batchRulesOK 8 rfl
theorem areaR02RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RLR boxR02RLR).symm.trans geometryR02RLR) hit)
theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02RL 5 hit with left | right
  · exact areaR02RLL p w left
  · exact areaR02RLR p w right
theorem geometryR02RR : EfficientHigh.check ruleR02RR boxR02RR = true := CloudMiddle.rule_of_checkRules batchRulesOK 9 rfl
theorem areaR02RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RR boxR02RR).symm.trans geometryR02RR) hit)
theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02R 2 hit with left | right
  · exact areaR02RL p w left
  · exact areaR02RR p w right
theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 1 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right
theorem source_R02 : hybridView.lookup (8,108,0,0) = some boxR02 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 2 rfl
theorem geometryR03L : EfficientHigh.check ruleR03L boxR03L = true := CloudMiddle.rule_of_checkRules batchRulesOK 10 rfl
theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03L boxR03L).symm.trans geometryR03L) hit)
theorem geometryR03RLL : EfficientHigh.check ruleR03RLL boxR03RLL = true := CloudMiddle.rule_of_checkRules batchRulesOK 11 rfl
theorem areaR03RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RLL boxR03RLL).symm.trans geometryR03RLL) hit)
theorem exactR03RLR : native3View.lookup (8,114,0,0) = some boxR03RLR := CloudMiddle.lookup_of_checkPart batchLookOK_native3View 3 rfl
theorem areaR03RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(8,114,0,0),boxR03RLR,exactR03RLR,hit⟩
theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03RL 1 hit with left | right
  · exact areaR03RLL p w left
  · exact areaR03RLR p w right
theorem geometryR03RRL : EfficientHigh.check ruleR03RRL boxR03RRL = true := CloudMiddle.rule_of_checkRules batchRulesOK 12 rfl
theorem areaR03RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RRL boxR03RRL).symm.trans geometryR03RRL) hit)
theorem exactR03RRR : native3View.lookup (8,114,1,0) = some boxR03RRR := CloudMiddle.lookup_of_checkPart batchLookOK_native3View 4 rfl
theorem areaR03RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(8,114,1,0),boxR03RRR,exactR03RRR,hit⟩
theorem areaR03RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03RR 1 hit with left | right
  · exact areaR03RRL p w left
  · exact areaR03RRR p w right
theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03R 8 hit with left | right
  · exact areaR03RL p w left
  · exact areaR03RR p w right
theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 6 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right
theorem source_R03 : hybridView.lookup (8,114,0,0) = some boxR03 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 3 rfl
theorem geometryR04L : EfficientHigh.check ruleR04L boxR04L = true := CloudMiddle.rule_of_checkRules batchRulesOK 13 rfl
theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04L boxR04L).symm.trans geometryR04L) hit)
theorem geometryR04RL : EfficientHigh.check ruleR04RL boxR04RL = true := CloudMiddle.rule_of_checkRules batchRulesOK 14 rfl
theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RL boxR04RL).symm.trans geometryR04RL) hit)
theorem exactR04RRL : native3View.lookup (8,114,2,0) = some boxR04RRL := CloudMiddle.lookup_of_checkPart batchLookOK_native3View 5 rfl
theorem areaR04RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(8,114,2,0),boxR04RRL,exactR04RRL,hit⟩
theorem geometryR04RRR : EfficientHigh.check ruleR04RRR boxR04RRR = true := CloudMiddle.rule_of_checkRules batchRulesOK 15 rfl
theorem areaR04RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRR boxR04RRR).symm.trans geometryR04RRR) hit)
theorem areaR04RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04RR 1 hit with left | right
  · exact areaR04RRL p w left
  · exact areaR04RRR p w right
theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04R 8 hit with left | right
  · exact areaR04RL p w left
  · exact areaR04RR p w right
theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 6 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right
theorem source_R04 : hybridView.lookup (8,114,1,0) = some boxR04 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 4 rfl
theorem geometryR05L : EfficientHigh.check ruleR05L boxR05L = true := CloudMiddle.rule_of_checkRules batchRulesOK 16 rfl
theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05L boxR05L).symm.trans geometryR05L) hit)
theorem geometryR05RL : EfficientHigh.check ruleR05RL boxR05RL = true := CloudMiddle.rule_of_checkRules batchRulesOK 17 rfl
theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RL boxR05RL).symm.trans geometryR05RL) hit)
theorem exactR05RRL : native3View.lookup (8,114,3,0) = some boxR05RRL := CloudMiddle.lookup_of_checkPart batchLookOK_native3View 6 rfl
theorem areaR05RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(8,114,3,0),boxR05RRL,exactR05RRL,hit⟩
theorem exactR05RRR : native3View.lookup (8,114,4,0) = some boxR05RRR := CloudMiddle.lookup_of_checkPart batchLookOK_native3View 7 rfl
theorem areaR05RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(8,114,4,0),boxR05RRR,exactR05RRR,hit⟩
theorem areaR05RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05RR 1 hit with left | right
  · exact areaR05RRL p w left
  · exact areaR05RRR p w right
theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05R 8 hit with left | right
  · exact areaR05RL p w left
  · exact areaR05RR p w right
theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 6 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right
theorem source_R05 : hybridView.lookup (8,114,2,0) = some boxR05 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 5 rfl
theorem geometryR06L : EfficientHigh.check ruleR06L boxR06L = true := CloudMiddle.rule_of_checkRules batchRulesOK 18 rfl
theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06L boxR06L).symm.trans geometryR06L) hit)
theorem geometryR06RL : EfficientHigh.check ruleR06RL boxR06RL = true := CloudMiddle.rule_of_checkRules batchRulesOK 19 rfl
theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RL boxR06RL).symm.trans geometryR06RL) hit)
theorem exactR06RRL : native3View.lookup (8,114,5,0) = some boxR06RRL := CloudMiddle.lookup_of_checkPart batchLookOK_native3View 8 rfl
theorem areaR06RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(8,114,5,0),boxR06RRL,exactR06RRL,hit⟩
theorem exactR06RRR : native3View.lookup (8,114,6,0) = some boxR06RRR := CloudMiddle.lookup_of_checkPart batchLookOK_native3View 9 rfl
theorem areaR06RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(8,114,6,0),boxR06RRR,exactR06RRR,hit⟩
theorem areaR06RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06RR 1 hit with left | right
  · exact areaR06RRL p w left
  · exact areaR06RRR p w right
theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06R 8 hit with left | right
  · exact areaR06RL p w left
  · exact areaR06RR p w right
theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 6 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right
theorem source_R06 : hybridView.lookup (8,114,3,0) = some boxR06 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 6 rfl
theorem geometryR07L : EfficientHigh.check ruleR07L boxR07L = true := CloudMiddle.rule_of_checkRules batchRulesOK 20 rfl
theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07L boxR07L).symm.trans geometryR07L) hit)
theorem geometryR07RL : EfficientHigh.check ruleR07RL boxR07RL = true := CloudMiddle.rule_of_checkRules batchRulesOK 21 rfl
theorem areaR07RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RL boxR07RL).symm.trans geometryR07RL) hit)
theorem exactR07RRL : native3View.lookup (8,114,7,0) = some boxR07RRL := CloudMiddle.lookup_of_checkPart batchLookOK_native3View 10 rfl
theorem areaR07RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(8,114,7,0),boxR07RRL,exactR07RRL,hit⟩
theorem geometryR07RRR : EfficientHigh.check ruleR07RRR boxR07RRR = true := CloudMiddle.rule_of_checkRules batchRulesOK 22 rfl
theorem areaR07RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RRR boxR07RRR).symm.trans geometryR07RRR) hit)
theorem areaR07RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07RR 1 hit with left | right
  · exact areaR07RRL p w left
  · exact areaR07RRR p w right
theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07R 8 hit with left | right
  · exact areaR07RL p w left
  · exact areaR07RR p w right
theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 6 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right
theorem source_R07 : hybridView.lookup (8,114,4,0) = some boxR07 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 7 rfl
theorem geometryR08L : EfficientHigh.check ruleR08L boxR08L = true := CloudMiddle.rule_of_checkRules batchRulesOK 23 rfl
theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08L boxR08L).symm.trans geometryR08L) hit)
theorem geometryR08R : EfficientHigh.check ruleR08R boxR08R = true := CloudMiddle.rule_of_checkRules batchRulesOK 24 rfl
theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08R boxR08R).symm.trans geometryR08R) hit)
theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 6 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right
theorem source_R08 : hybridView.lookup (8,114,5,0) = some boxR08 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 8 rfl
theorem geometryR09L : EfficientHigh.check ruleR09L boxR09L = true := CloudMiddle.rule_of_checkRules batchRulesOK 25 rfl
theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09L boxR09L).symm.trans geometryR09L) hit)
theorem geometryR09R : EfficientHigh.check ruleR09R boxR09R = true := CloudMiddle.rule_of_checkRules batchRulesOK 26 rfl
theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09R boxR09R).symm.trans geometryR09R) hit)
theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 1 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right
theorem source_R09 : hybridView.lookup (8,181,0,0) = some boxR09 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 9 rfl
end FifthStrict.CloudMiddle.Native3P0008B000
