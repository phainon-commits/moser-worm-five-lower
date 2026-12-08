import Cloud.Middle.SnapshotCoverage
import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0080B000
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(56593902016227524,66026219018932111),(14148475504056880,28296951008113761),(0,28296951008113761),(0,5439393586742556),(-15069044353181680,-12916323731298583),(-5439393586742557,0),(-12916323731298583,-8610882487532389),(0,10878787173485113),(-8610882487532389,0)]
def boxR00L : Box := [(56593902016227524,66026219018932111),(14148475504056880,28296951008113761),(0,14148475504056880),(0,5439393586742556),(-15069044353181680,-12916323731298583),(-5439393586742557,0),(-12916323731298583,-8610882487532389),(0,10878787173485113),(-8610882487532389,0)]
def boxR00LL : Box := [(56593902016227524,66026219018932111),(14148475504056880,28296951008113761),(0,14148475504056880),(0,5439393586742556),(-15069044353181680,-12916323731298583),(-5439393586742557,0),(-12916323731298583,-8610882487532389),(0,5439393586742556),(-8610882487532389,0)]
def boxR00LLL : Box := [(56593902016227524,66026219018932111),(14148475504056880,28296951008113761),(0,14148475504056880),(0,5439393586742556),(-15069044353181680,-12916323731298583),(-5439393586742557,0),(-12916323731298583,-8610882487532389),(0,5439393586742556),(-8610882487532389,-4305441243766195)]
def ruleR00LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 2, 10, 1, 7, 8]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (2,1) .done (.branch (1,0) .done .done)) .done)
def boxR00LLR : Box := [(56593902016227524,66026219018932111),(14148475504056880,28296951008113761),(0,14148475504056880),(0,5439393586742556),(-15069044353181680,-12916323731298583),(-5439393586742557,0),(-12916323731298583,-8610882487532389),(0,5439393586742556),(-4305441243766195,0)]
def boxR00LR : Box := [(56593902016227524,66026219018932111),(14148475504056880,28296951008113761),(0,14148475504056880),(0,5439393586742556),(-15069044353181680,-12916323731298583),(-5439393586742557,0),(-12916323731298583,-8610882487532389),(5439393586742556,10878787173485113),(-8610882487532389,0)]
def ruleR00LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 2, 10, 11, 7, 8]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩] (.branch (1,1) .done .done)
def boxR00R : Box := [(56593902016227524,66026219018932111),(14148475504056880,28296951008113761),(14148475504056880,28296951008113761),(0,5439393586742556),(-15069044353181680,-12916323731298583),(-5439393586742557,0),(-12916323731298583,-8610882487532389),(0,10878787173485113),(-8610882487532389,0)]
def ruleR00R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 11]⟩,.terminal⟩] .done
def boxR01 : Box := [(56593902016227524,66026219018932111),(0,28296951008113761),(0,28296951008113761),(0,2719696793371278),(-2152720621883098,0),(-10878787173485114,0),(-17221764975064777,0),(0,10878787173485113),(-17221764975064777,0)]
def boxR01L : Box := [(56593902016227524,66026219018932111),(0,28296951008113761),(0,28296951008113761),(0,2719696793371278),(-2152720621883098,0),(-10878787173485114,0),(-17221764975064777,-8610882487532389),(0,10878787173485113),(-17221764975064777,0)]
def ruleR01L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 6, 1, 4]⟩,.terminal⟩] .done
def boxR01R : Box := [(56593902016227524,66026219018932111),(0,28296951008113761),(0,28296951008113761),(0,2719696793371278),(-2152720621883098,0),(-10878787173485114,0),(-8610882487532389,0),(0,10878787173485113),(-17221764975064777,0)]
def boxR01RL : Box := [(56593902016227524,66026219018932111),(0,28296951008113761),(0,28296951008113761),(0,2719696793371278),(-2152720621883098,0),(-10878787173485114,0),(-8610882487532389,0),(0,10878787173485113),(-17221764975064777,-8610882487532389)]
def ruleR01RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 2, 10, 11, 1, 3, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 4 true (.side 11 true) .terminal .terminal))⟩] .done
def boxR01RR : Box := [(56593902016227524,66026219018932111),(0,28296951008113761),(0,28296951008113761),(0,2719696793371278),(-2152720621883098,0),(-10878787173485114,0),(-8610882487532389,0),(0,10878787173485113),(-8610882487532389,0)]
def boxR01RRL : Box := [(56593902016227524,66026219018932111),(0,14148475504056880),(0,28296951008113761),(0,2719696793371278),(-2152720621883098,0),(-10878787173485114,0),(-8610882487532389,0),(0,10878787173485113),(-8610882487532389,0)]
def boxR01RRR : Box := [(56593902016227524,66026219018932111),(14148475504056880,28296951008113761),(0,28296951008113761),(0,2719696793371278),(-2152720621883098,0),(-10878787173485114,0),(-8610882487532389,0),(0,10878787173485113),(-8610882487532389,0)]
def ruleR01RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 2, 10, 1, 11, 7, 4]⟩,(.cut 2 7 true (.side 10 true) (.cut 0 4 true (.side 10 true) .terminal .terminal) .terminal)⟩] (.branch (2,0) (.branch (1,0) .done (.branch (2,3) .done .done)) .done)
def boxR02 : Box := [(56593902016227524,66026219018932111),(0,28296951008113761),(0,28296951008113761),(0,2719696793371278),(-2152720621883098,0),(-10878787173485114,0),(-17221764975064777,0),(10878787173485113,21757574346970226),(-17221764975064777,0)]
def boxR02L : Box := [(56593902016227524,66026219018932111),(0,28296951008113761),(0,28296951008113761),(0,2719696793371278),(-2152720621883098,0),(-10878787173485114,0),(-17221764975064777,-8610882487532389),(10878787173485113,21757574346970226),(-17221764975064777,0)]
def ruleR02L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 6, 10, 11, 3, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done
def boxR02R : Box := [(56593902016227524,66026219018932111),(0,28296951008113761),(0,28296951008113761),(0,2719696793371278),(-2152720621883098,0),(-10878787173485114,0),(-8610882487532389,0),(10878787173485113,21757574346970226),(-17221764975064777,0)]
def ruleR02R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 11, 4]⟩,.terminal⟩] .done
def boxR03 : Box := [(56593902016227524,66026219018932111),(28296951008113761,56593902016227522),(0,28296951008113761),(0,2719696793371278),(-2152720621883098,0),(-21757574346970227,-10878787173485114),(-17221764975064777,0),(0,10878787173485113),(-17221764975064777,0)]
def boxR03L : Box := [(56593902016227524,66026219018932111),(28296951008113761,56593902016227522),(0,28296951008113761),(0,2719696793371278),(-2152720621883098,0),(-21757574346970227,-10878787173485114),(-17221764975064777,-8610882487532389),(0,10878787173485113),(-17221764975064777,0)]
def ruleR03L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 1, 3, 4]⟩,.terminal⟩] .done
def boxR03R : Box := [(56593902016227524,66026219018932111),(28296951008113761,56593902016227522),(0,28296951008113761),(0,2719696793371278),(-2152720621883098,0),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(0,10878787173485113),(-17221764975064777,0)]
def boxR03RL : Box := [(56593902016227524,66026219018932111),(28296951008113761,56593902016227522),(0,28296951008113761),(0,2719696793371278),(-2152720621883098,0),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(0,10878787173485113),(-17221764975064777,-8610882487532389)]
def ruleR03RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 5, 2, 10, 11, 1, 3, 4, 8]⟩,(.cut 2 7 true (.side 10 true) (.cut 0 4 true (.side 10 true) .terminal .terminal) .terminal)⟩] .done
def boxR03RR : Box := [(56593902016227524,66026219018932111),(28296951008113761,56593902016227522),(0,28296951008113761),(0,2719696793371278),(-2152720621883098,0),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(0,10878787173485113),(-8610882487532389,0)]
def boxR03RRL : Box := [(56593902016227524,66026219018932111),(28296951008113761,42445426512170641),(0,28296951008113761),(0,2719696793371278),(-2152720621883098,0),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(0,10878787173485113),(-8610882487532389,0)]
def ruleR03RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 2, 1, 4]⟩,.terminal⟩] .done
def boxR03RRR : Box := [(56593902016227524,66026219018932111),(42445426512170641,56593902016227522),(0,28296951008113761),(0,2719696793371278),(-2152720621883098,0),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(0,10878787173485113),(-8610882487532389,0)]
def boxR04 : Box := [(56593902016227524,66026219018932111),(28296951008113761,56593902016227522),(0,28296951008113761),(0,2719696793371278),(-2152720621883098,0),(-21757574346970227,-10878787173485114),(-17221764975064777,0),(10878787173485113,21757574346970226),(-17221764975064777,0)]
def boxR04L : Box := [(56593902016227524,66026219018932111),(28296951008113761,56593902016227522),(0,28296951008113761),(0,2719696793371278),(-2152720621883098,0),(-21757574346970227,-10878787173485114),(-17221764975064777,-8610882487532389),(10878787173485113,21757574346970226),(-17221764975064777,0)]
def ruleR04L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 10, 11, 3, 4]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩] .done
def boxR04R : Box := [(56593902016227524,66026219018932111),(28296951008113761,56593902016227522),(0,28296951008113761),(0,2719696793371278),(-2152720621883098,0),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(10878787173485113,21757574346970226),(-17221764975064777,0)]
def ruleR04R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 2, 10, 11, 3, 4, 8]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done
def boxR05 : Box := [(56593902016227524,66026219018932111),(28296951008113761,56593902016227522),(0,28296951008113761),(0,2719696793371278),(-2152720621883098,0),(-10878787173485114,0),(-17221764975064777,0),(0,10878787173485113),(-17221764975064777,0)]
def boxR05L : Box := [(56593902016227524,66026219018932111),(28296951008113761,56593902016227522),(0,28296951008113761),(0,2719696793371278),(-2152720621883098,0),(-10878787173485114,0),(-17221764975064777,-8610882487532389),(0,10878787173485113),(-17221764975064777,0)]
def ruleR05L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 1, 3, 4]⟩,.terminal⟩] .done
def boxR05R : Box := [(56593902016227524,66026219018932111),(28296951008113761,56593902016227522),(0,28296951008113761),(0,2719696793371278),(-2152720621883098,0),(-10878787173485114,0),(-8610882487532389,0),(0,10878787173485113),(-17221764975064777,0)]
def boxR05RL : Box := [(56593902016227524,66026219018932111),(28296951008113761,56593902016227522),(0,28296951008113761),(0,2719696793371278),(-2152720621883098,0),(-10878787173485114,0),(-8610882487532389,0),(0,10878787173485113),(-17221764975064777,-8610882487532389)]
def ruleR05RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 10, 1, 3, 7, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done
def boxR05RR : Box := [(56593902016227524,66026219018932111),(28296951008113761,56593902016227522),(0,28296951008113761),(0,2719696793371278),(-2152720621883098,0),(-10878787173485114,0),(-8610882487532389,0),(0,10878787173485113),(-8610882487532389,0)]
def boxR05RRL : Box := [(56593902016227524,66026219018932111),(28296951008113761,42445426512170641),(0,28296951008113761),(0,2719696793371278),(-2152720621883098,0),(-10878787173485114,0),(-8610882487532389,0),(0,10878787173485113),(-8610882487532389,0)]
def boxR05RRR : Box := [(56593902016227524,66026219018932111),(42445426512170641,56593902016227522),(0,28296951008113761),(0,2719696793371278),(-2152720621883098,0),(-10878787173485114,0),(-8610882487532389,0),(0,10878787173485113),(-8610882487532389,0)]
def ruleR05RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 1, 7]⟩,.terminal⟩] .done
def boxR06 : Box := [(56593902016227524,66026219018932111),(28296951008113761,56593902016227522),(0,28296951008113761),(0,2719696793371278),(-2152720621883098,0),(-10878787173485114,0),(-17221764975064777,0),(10878787173485113,21757574346970226),(-17221764975064777,0)]
def boxR06L : Box := [(56593902016227524,66026219018932111),(28296951008113761,56593902016227522),(0,28296951008113761),(0,2719696793371278),(-2152720621883098,0),(-10878787173485114,0),(-17221764975064777,-8610882487532389),(10878787173485113,21757574346970226),(-17221764975064777,0)]
def ruleR06L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 10, 11, 3, 4]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩] .done
def boxR06R : Box := [(56593902016227524,66026219018932111),(28296951008113761,56593902016227522),(0,28296951008113761),(0,2719696793371278),(-2152720621883098,0),(-10878787173485114,0),(-8610882487532389,0),(10878787173485113,21757574346970226),(-17221764975064777,0)]
def ruleR06R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 10, 11, 7]⟩,.terminal⟩] .done
def boxR07 : Box := [(61310060517579817,66026219018932111),(0,28296951008113761),(0,28296951008113761),(8159090380113834,10878787173485113),(-4305441243766195,-2152720621883098),(-10878787173485114,0),(-17221764975064777,0),(0,10878787173485113),(-17221764975064777,0)]
def boxR07L : Box := [(61310060517579817,66026219018932111),(0,28296951008113761),(0,28296951008113761),(8159090380113834,10878787173485113),(-4305441243766195,-2152720621883098),(-10878787173485114,0),(-17221764975064777,-8610882487532389),(0,10878787173485113),(-17221764975064777,0)]
def ruleR07L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 6, 1, 4]⟩,.terminal⟩] .done
def boxR07R : Box := [(61310060517579817,66026219018932111),(0,28296951008113761),(0,28296951008113761),(8159090380113834,10878787173485113),(-4305441243766195,-2152720621883098),(-10878787173485114,0),(-8610882487532389,0),(0,10878787173485113),(-17221764975064777,0)]
def boxR07RL : Box := [(61310060517579817,66026219018932111),(0,28296951008113761),(0,28296951008113761),(8159090380113834,10878787173485113),(-4305441243766195,-2152720621883098),(-10878787173485114,0),(-8610882487532389,0),(0,10878787173485113),(-17221764975064777,-8610882487532389)]
def boxR07RLL : Box := [(61310060517579817,66026219018932111),(0,14148475504056880),(0,28296951008113761),(8159090380113834,10878787173485113),(-4305441243766195,-2152720621883098),(-10878787173485114,0),(-8610882487532389,0),(0,10878787173485113),(-17221764975064777,-8610882487532389)]
def ruleR07RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 3, 4, 8]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done
def boxR07RLR : Box := [(61310060517579817,66026219018932111),(14148475504056880,28296951008113761),(0,28296951008113761),(8159090380113834,10878787173485113),(-4305441243766195,-2152720621883098),(-10878787173485114,0),(-8610882487532389,0),(0,10878787173485113),(-17221764975064777,-8610882487532389)]
def ruleR07RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 2, 11, 1, 3, 7, 4, 8]⟩,(.cut 3 8 true (.side 11 true) (.cut 0 4 true (.side 11 true) .terminal .terminal) (.cut 1 5 true (.side 0 true) .terminal .terminal))⟩] .done
def boxR07RR : Box := [(61310060517579817,66026219018932111),(0,28296951008113761),(0,28296951008113761),(8159090380113834,10878787173485113),(-4305441243766195,-2152720621883098),(-10878787173485114,0),(-8610882487532389,0),(0,10878787173485113),(-8610882487532389,0)]
def ruleR07RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 2, 1, 11, 3, 7, 4, 8]⟩,(.cut 2 6 true (.side 1 true) .terminal (.cut 2 4 true (.side 0 true) .terminal .terminal))⟩] .done
def boxR08 : Box := [(61310060517579817,66026219018932111),(28296951008113761,56593902016227522),(0,28296951008113761),(8159090380113834,10878787173485113),(-4305441243766195,-2152720621883098),(-10878787173485114,0),(-17221764975064777,0),(0,10878787173485113),(-17221764975064777,0)]
def boxR08L : Box := [(61310060517579817,66026219018932111),(28296951008113761,56593902016227522),(0,28296951008113761),(8159090380113834,10878787173485113),(-4305441243766195,-2152720621883098),(-10878787173485114,0),(-17221764975064777,-8610882487532389),(0,10878787173485113),(-17221764975064777,0)]
def ruleR08L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 1, 3, 4]⟩,.terminal⟩] .done
def boxR08R : Box := [(61310060517579817,66026219018932111),(28296951008113761,56593902016227522),(0,28296951008113761),(8159090380113834,10878787173485113),(-4305441243766195,-2152720621883098),(-10878787173485114,0),(-8610882487532389,0),(0,10878787173485113),(-17221764975064777,0)]
def boxR08RL : Box := [(61310060517579817,66026219018932111),(28296951008113761,56593902016227522),(0,28296951008113761),(8159090380113834,10878787173485113),(-4305441243766195,-2152720621883098),(-10878787173485114,0),(-8610882487532389,0),(0,10878787173485113),(-17221764975064777,-8610882487532389)]
def ruleR08RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 2, 10, 1, 3, 7, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 7 true) .terminal .terminal))⟩] .done
def boxR08RR : Box := [(61310060517579817,66026219018932111),(28296951008113761,56593902016227522),(0,28296951008113761),(8159090380113834,10878787173485113),(-4305441243766195,-2152720621883098),(-10878787173485114,0),(-8610882487532389,0),(0,10878787173485113),(-8610882487532389,0)]
def boxR08RRL : Box := [(61310060517579817,66026219018932111),(28296951008113761,42445426512170641),(0,28296951008113761),(8159090380113834,10878787173485113),(-4305441243766195,-2152720621883098),(-10878787173485114,0),(-8610882487532389,0),(0,10878787173485113),(-8610882487532389,0)]
def boxR08RRR : Box := [(61310060517579817,66026219018932111),(42445426512170641,56593902016227522),(0,28296951008113761),(8159090380113834,10878787173485113),(-4305441243766195,-2152720621883098),(-10878787173485114,0),(-8610882487532389,0),(0,10878787173485113),(-8610882487532389,0)]
def ruleR08RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 2, 1, 7]⟩,.terminal⟩] .done
private def batchRules : List (FullHigh.Rule × Box) := [(ruleR00LLL,boxR00LLL),(ruleR00LR,boxR00LR),(ruleR00R,boxR00R),(ruleR01L,boxR01L),(ruleR01RL,boxR01RL),(ruleR01RRR,boxR01RRR),(ruleR02L,boxR02L),(ruleR02R,boxR02R),(ruleR03L,boxR03L),(ruleR03RL,boxR03RL),(ruleR03RRL,boxR03RRL),(ruleR04L,boxR04L),(ruleR04R,boxR04R),(ruleR05L,boxR05L),(ruleR05RL,boxR05RL),(ruleR05RRR,boxR05RRR),(ruleR06L,boxR06L),(ruleR06R,boxR06R),(ruleR07L,boxR07L),(ruleR07RLL,boxR07RLL),(ruleR07RLR,boxR07RLR),(ruleR07RR,boxR07RR),(ruleR08L,boxR08L),(ruleR08RL,boxR08RL),(ruleR08RRR,boxR08RRR)]
private def batchLook_hybridView : List (Later.SourceId × Box) := [((80,41,0,0),boxR00),((80,165,0,0),boxR01),((80,165,1,0),boxR02),((80,165,2,0),boxR03),((80,165,3,0),boxR04),((80,165,4,0),boxR05),((80,165,5,0),boxR06),((80,190,0,0),boxR07),((80,190,1,0),boxR08)]
private def batchLook_native3View : List (Later.SourceId × Box) := [((80,41,0,0),boxR00LLR),((80,165,0,0),boxR01RRL),((80,165,1,0),boxR03RRR),((80,165,2,0),boxR05RRL),((80,190,0,0),boxR08RRL)]
private theorem batchAll : (CloudMiddle.checkRules batchRules && (CloudMiddle.checkLookupPart hybridView 80 batchLook_hybridView && CloudMiddle.checkLookupPart native3View 80 batchLook_native3View)) = true := by native_decide
private theorem batchRulesOK : CloudMiddle.checkRules batchRules = true := (Bool.and_eq_true_iff.mp batchAll).1
private theorem batchLookOK_hybridView : CloudMiddle.checkLookupPart hybridView 80 batchLook_hybridView = true := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp batchAll).2).1
private theorem batchLookOK_native3View : CloudMiddle.checkLookupPart native3View 80 batchLook_native3View = true := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp batchAll).2).2
theorem geometryR00LLL : EfficientHigh.check ruleR00LLL boxR00LLL = true := CloudMiddle.rule_of_checkRules batchRulesOK 0 rfl
theorem areaR00LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LLL boxR00LLL).symm.trans geometryR00LLL) hit)
theorem exactR00LLR : native3View.lookup (80,41,0,0) = some boxR00LLR := CloudMiddle.lookup_of_checkPart batchLookOK_native3View 0 rfl
theorem areaR00LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(80,41,0,0),boxR00LLR,exactR00LLR,hit⟩
theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LL 8 hit with left | right
  · exact areaR00LLL p w left
  · exact areaR00LLR p w right
theorem geometryR00LR : EfficientHigh.check ruleR00LR boxR00LR = true := CloudMiddle.rule_of_checkRules batchRulesOK 1 rfl
theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LR boxR00LR).symm.trans geometryR00LR) hit)
theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 7 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right
theorem geometryR00R : EfficientHigh.check ruleR00R boxR00R = true := CloudMiddle.rule_of_checkRules batchRulesOK 2 rfl
theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00R boxR00R).symm.trans geometryR00R) hit)
theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 2 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right
theorem source_R00 : hybridView.lookup (80,41,0,0) = some boxR00 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 0 rfl
theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := CloudMiddle.rule_of_checkRules batchRulesOK 3 rfl
theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit)
theorem geometryR01RL : EfficientHigh.check ruleR01RL boxR01RL = true := CloudMiddle.rule_of_checkRules batchRulesOK 4 rfl
theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RL boxR01RL).symm.trans geometryR01RL) hit)
theorem exactR01RRL : native3View.lookup (80,165,0,0) = some boxR01RRL := CloudMiddle.lookup_of_checkPart batchLookOK_native3View 1 rfl
theorem areaR01RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(80,165,0,0),boxR01RRL,exactR01RRL,hit⟩
theorem geometryR01RRR : EfficientHigh.check ruleR01RRR boxR01RRR = true := CloudMiddle.rule_of_checkRules batchRulesOK 5 rfl
theorem areaR01RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRR boxR01RRR).symm.trans geometryR01RRR) hit)
theorem areaR01RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RR 1 hit with left | right
  · exact areaR01RRL p w left
  · exact areaR01RRR p w right
theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01R 8 hit with left | right
  · exact areaR01RL p w left
  · exact areaR01RR p w right
theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 6 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right
theorem source_R01 : hybridView.lookup (80,165,0,0) = some boxR01 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 1 rfl
theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := CloudMiddle.rule_of_checkRules batchRulesOK 6 rfl
theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit)
theorem geometryR02R : EfficientHigh.check ruleR02R boxR02R = true := CloudMiddle.rule_of_checkRules batchRulesOK 7 rfl
theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02R boxR02R).symm.trans geometryR02R) hit)
theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 6 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right
theorem source_R02 : hybridView.lookup (80,165,1,0) = some boxR02 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 2 rfl
theorem geometryR03L : EfficientHigh.check ruleR03L boxR03L = true := CloudMiddle.rule_of_checkRules batchRulesOK 8 rfl
theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03L boxR03L).symm.trans geometryR03L) hit)
theorem geometryR03RL : EfficientHigh.check ruleR03RL boxR03RL = true := CloudMiddle.rule_of_checkRules batchRulesOK 9 rfl
theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RL boxR03RL).symm.trans geometryR03RL) hit)
theorem geometryR03RRL : EfficientHigh.check ruleR03RRL boxR03RRL = true := CloudMiddle.rule_of_checkRules batchRulesOK 10 rfl
theorem areaR03RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RRL boxR03RRL).symm.trans geometryR03RRL) hit)
theorem exactR03RRR : native3View.lookup (80,165,1,0) = some boxR03RRR := CloudMiddle.lookup_of_checkPart batchLookOK_native3View 2 rfl
theorem areaR03RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(80,165,1,0),boxR03RRR,exactR03RRR,hit⟩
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
theorem source_R03 : hybridView.lookup (80,165,2,0) = some boxR03 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 3 rfl
theorem geometryR04L : EfficientHigh.check ruleR04L boxR04L = true := CloudMiddle.rule_of_checkRules batchRulesOK 11 rfl
theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04L boxR04L).symm.trans geometryR04L) hit)
theorem geometryR04R : EfficientHigh.check ruleR04R boxR04R = true := CloudMiddle.rule_of_checkRules batchRulesOK 12 rfl
theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04R boxR04R).symm.trans geometryR04R) hit)
theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 6 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right
theorem source_R04 : hybridView.lookup (80,165,3,0) = some boxR04 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 4 rfl
theorem geometryR05L : EfficientHigh.check ruleR05L boxR05L = true := CloudMiddle.rule_of_checkRules batchRulesOK 13 rfl
theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05L boxR05L).symm.trans geometryR05L) hit)
theorem geometryR05RL : EfficientHigh.check ruleR05RL boxR05RL = true := CloudMiddle.rule_of_checkRules batchRulesOK 14 rfl
theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RL boxR05RL).symm.trans geometryR05RL) hit)
theorem exactR05RRL : native3View.lookup (80,165,2,0) = some boxR05RRL := CloudMiddle.lookup_of_checkPart batchLookOK_native3View 3 rfl
theorem areaR05RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(80,165,2,0),boxR05RRL,exactR05RRL,hit⟩
theorem geometryR05RRR : EfficientHigh.check ruleR05RRR boxR05RRR = true := CloudMiddle.rule_of_checkRules batchRulesOK 15 rfl
theorem areaR05RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RRR boxR05RRR).symm.trans geometryR05RRR) hit)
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
theorem source_R05 : hybridView.lookup (80,165,4,0) = some boxR05 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 5 rfl
theorem geometryR06L : EfficientHigh.check ruleR06L boxR06L = true := CloudMiddle.rule_of_checkRules batchRulesOK 16 rfl
theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06L boxR06L).symm.trans geometryR06L) hit)
theorem geometryR06R : EfficientHigh.check ruleR06R boxR06R = true := CloudMiddle.rule_of_checkRules batchRulesOK 17 rfl
theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06R boxR06R).symm.trans geometryR06R) hit)
theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 6 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right
theorem source_R06 : hybridView.lookup (80,165,5,0) = some boxR06 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 6 rfl
theorem geometryR07L : EfficientHigh.check ruleR07L boxR07L = true := CloudMiddle.rule_of_checkRules batchRulesOK 18 rfl
theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07L boxR07L).symm.trans geometryR07L) hit)
theorem geometryR07RLL : EfficientHigh.check ruleR07RLL boxR07RLL = true := CloudMiddle.rule_of_checkRules batchRulesOK 19 rfl
theorem areaR07RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RLL boxR07RLL).symm.trans geometryR07RLL) hit)
theorem geometryR07RLR : EfficientHigh.check ruleR07RLR boxR07RLR = true := CloudMiddle.rule_of_checkRules batchRulesOK 20 rfl
theorem areaR07RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RLR boxR07RLR).symm.trans geometryR07RLR) hit)
theorem areaR07RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07RL 1 hit with left | right
  · exact areaR07RLL p w left
  · exact areaR07RLR p w right
theorem geometryR07RR : EfficientHigh.check ruleR07RR boxR07RR = true := CloudMiddle.rule_of_checkRules batchRulesOK 21 rfl
theorem areaR07RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RR boxR07RR).symm.trans geometryR07RR) hit)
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
theorem source_R07 : hybridView.lookup (80,190,0,0) = some boxR07 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 7 rfl
theorem geometryR08L : EfficientHigh.check ruleR08L boxR08L = true := CloudMiddle.rule_of_checkRules batchRulesOK 22 rfl
theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08L boxR08L).symm.trans geometryR08L) hit)
theorem geometryR08RL : EfficientHigh.check ruleR08RL boxR08RL = true := CloudMiddle.rule_of_checkRules batchRulesOK 23 rfl
theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RL boxR08RL).symm.trans geometryR08RL) hit)
theorem exactR08RRL : native3View.lookup (80,190,0,0) = some boxR08RRL := CloudMiddle.lookup_of_checkPart batchLookOK_native3View 4 rfl
theorem areaR08RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(80,190,0,0),boxR08RRL,exactR08RRL,hit⟩
theorem geometryR08RRR : EfficientHigh.check ruleR08RRR boxR08RRR = true := CloudMiddle.rule_of_checkRules batchRulesOK 24 rfl
theorem areaR08RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RRR boxR08RRR).symm.trans geometryR08RRR) hit)
theorem areaR08RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08RR 1 hit with left | right
  · exact areaR08RRL p w left
  · exact areaR08RRR p w right
theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08R 8 hit with left | right
  · exact areaR08RL p w left
  · exact areaR08RR p w right
theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 6 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right
theorem source_R08 : hybridView.lookup (80,190,1,0) = some boxR08 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 8 rfl
end FifthStrict.CloudMiddle.Native3P0080B000
