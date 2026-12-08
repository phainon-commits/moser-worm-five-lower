import Cloud.Middle.SnapshotCoverage
import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0015B024
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(0,4716158501352293),(99039328528398163,113187804032455044),(7074237752028440,10611356628042660),(-5439393586742557,-2719696793371279),(6458161865649291,8610882487532388),(-5439393586742557,0),(8610882487532388,17221764975064777),(-2719696793371279,0),(4305441243766194,6458161865649291)]
def boxR00L : Box := [(0,4716158501352293),(99039328528398163,113187804032455044),(7074237752028440,10611356628042660),(-5439393586742557,-2719696793371279),(6458161865649291,8610882487532388),(-5439393586742557,0),(8610882487532388,12916323731298582),(-2719696793371279,0),(4305441243766194,6458161865649291)]
def ruleR00L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩] .done
def boxR00R : Box := [(0,4716158501352293),(99039328528398163,113187804032455044),(7074237752028440,10611356628042660),(-5439393586742557,-2719696793371279),(6458161865649291,8610882487532388),(-5439393586742557,0),(12916323731298582,17221764975064777),(-2719696793371279,0),(4305441243766194,6458161865649291)]
def ruleR00R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩] .done
def boxR01 : Box := [(56593902016227524,61310060517579817),(84890853024341283,99039328528398163),(0,14148475504056880),(-19037877553598949,-16318180760227671),(2152720621883097,4305441243766194),(-21757574346970227,-10878787173485114),(0,4305441243766194),(-10878787173485114,0),(0,8610882487532388)]
def boxR01L : Box := [(56593902016227524,61310060517579817),(84890853024341283,99039328528398163),(0,14148475504056880),(-19037877553598949,-16318180760227671),(2152720621883097,4305441243766194),(-21757574346970227,-10878787173485114),(0,4305441243766194),(-10878787173485114,-5439393586742557),(0,8610882487532388)]
def boxR01LL : Box := [(56593902016227524,61310060517579817),(84890853024341283,99039328528398163),(0,14148475504056880),(-19037877553598949,-16318180760227671),(2152720621883097,4305441243766194),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-10878787173485114,-5439393586742557),(0,8610882487532388)]
def ruleR01LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 2, 5, 1, 7, 4]⟩,(.cut 2 5 true (.side 5 true) .terminal .terminal)⟩] .done
def boxR01LR : Box := [(56593902016227524,61310060517579817),(84890853024341283,99039328528398163),(0,14148475504056880),(-19037877553598949,-16318180760227671),(2152720621883097,4305441243766194),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-10878787173485114,-5439393586742557),(0,8610882487532388)]
def ruleR01LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 5, 1, 11, 7, 4]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩] .done
def boxR01R : Box := [(56593902016227524,61310060517579817),(84890853024341283,99039328528398163),(0,14148475504056880),(-19037877553598949,-16318180760227671),(2152720621883097,4305441243766194),(-21757574346970227,-10878787173485114),(0,4305441243766194),(-5439393586742557,0),(0,8610882487532388)]
def ruleR01R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 5, 1, 7, 4]⟩,(.cut 2 5 true (.side 5 true) .terminal .terminal)⟩] .done
def boxR02 : Box := [(56593902016227524,61310060517579817),(99039328528398163,113187804032455044),(0,14148475504056880),(-19037877553598949,-16318180760227671),(2152720621883097,4305441243766194),(-21757574346970227,-10878787173485114),(0,4305441243766194),(-10878787173485114,0),(0,8610882487532388)]
def boxR02L : Box := [(56593902016227524,61310060517579817),(99039328528398163,113187804032455044),(0,14148475504056880),(-19037877553598949,-16318180760227671),(2152720621883097,4305441243766194),(-21757574346970227,-10878787173485114),(0,4305441243766194),(-10878787173485114,-5439393586742557),(0,8610882487532388)]
def boxR02LL : Box := [(56593902016227524,61310060517579817),(99039328528398163,113187804032455044),(0,14148475504056880),(-19037877553598949,-16318180760227671),(2152720621883097,4305441243766194),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-10878787173485114,-5439393586742557),(0,8610882487532388)]
def boxR02LLL : Box := [(56593902016227524,61310060517579817),(99039328528398163,113187804032455044),(0,14148475504056880),(-19037877553598949,-16318180760227671),(2152720621883097,4305441243766194),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-10878787173485114,-5439393586742557),(0,4305441243766194)]
def boxR02LLR : Box := [(56593902016227524,61310060517579817),(99039328528398163,113187804032455044),(0,14148475504056880),(-19037877553598949,-16318180760227671),(2152720621883097,4305441243766194),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388)]
def ruleR02LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 1, 11, 4]⟩,.terminal⟩] .done
def boxR02LR : Box := [(56593902016227524,61310060517579817),(99039328528398163,113187804032455044),(0,14148475504056880),(-19037877553598949,-16318180760227671),(2152720621883097,4305441243766194),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-10878787173485114,-5439393586742557),(0,8610882487532388)]
def boxR02LRL : Box := [(56593902016227524,61310060517579817),(99039328528398163,113187804032455044),(0,14148475504056880),(-19037877553598949,-16318180760227671),(2152720621883097,4305441243766194),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-10878787173485114,-5439393586742557),(0,4305441243766194)]
def ruleR02LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 5, 1, 6, 7, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] (.branch (1,0) (.branch (2,0) .done (.branch (1,1) (.branch (0,0) .done .done) .done)) .done)
def boxR02LRR : Box := [(56593902016227524,61310060517579817),(99039328528398163,113187804032455044),(0,14148475504056880),(-19037877553598949,-16318180760227671),(2152720621883097,4305441243766194),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388)]
def ruleR02LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 1, 11, 4]⟩,.terminal⟩] .done
def boxR02R : Box := [(56593902016227524,61310060517579817),(99039328528398163,113187804032455044),(0,14148475504056880),(-19037877553598949,-16318180760227671),(2152720621883097,4305441243766194),(-21757574346970227,-10878787173485114),(0,4305441243766194),(-5439393586742557,0),(0,8610882487532388)]
def boxR02RL : Box := [(56593902016227524,61310060517579817),(99039328528398163,113187804032455044),(0,14148475504056880),(-19037877553598949,-16318180760227671),(2152720621883097,4305441243766194),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-5439393586742557,0),(0,8610882487532388)]
def boxR02RLL : Box := [(56593902016227524,61310060517579817),(99039328528398163,113187804032455044),(0,14148475504056880),(-19037877553598949,-16318180760227671),(2152720621883097,4305441243766194),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-5439393586742557,0),(0,4305441243766194)]
def boxR02RLR : Box := [(56593902016227524,61310060517579817),(99039328528398163,113187804032455044),(0,14148475504056880),(-19037877553598949,-16318180760227671),(2152720621883097,4305441243766194),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-5439393586742557,0),(4305441243766194,8610882487532388)]
def ruleR02RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[8, 2, 1, 11, 4]⟩,.terminal⟩] .done
def boxR02RR : Box := [(56593902016227524,61310060517579817),(99039328528398163,113187804032455044),(0,14148475504056880),(-19037877553598949,-16318180760227671),(2152720621883097,4305441243766194),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-5439393586742557,0),(0,8610882487532388)]
def boxR02RRL : Box := [(56593902016227524,61310060517579817),(99039328528398163,113187804032455044),(0,14148475504056880),(-19037877553598949,-16318180760227671),(2152720621883097,4305441243766194),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-5439393586742557,0),(0,4305441243766194)]
def boxR02RRR : Box := [(56593902016227524,61310060517579817),(99039328528398163,113187804032455044),(0,14148475504056880),(-19037877553598949,-16318180760227671),(2152720621883097,4305441243766194),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-5439393586742557,0),(4305441243766194,8610882487532388)]
def ruleR02RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 1, 11, 7, 4]⟩,.terminal⟩] .done
def boxR03 : Box := [(56593902016227524,61310060517579817),(99039328528398163,113187804032455044),(0,14148475504056880),(-19037877553598949,-16318180760227671),(2152720621883097,4305441243766194),(-10878787173485114,0),(0,4305441243766194),(-10878787173485114,0),(0,8610882487532388)]
def boxR03L : Box := [(56593902016227524,61310060517579817),(99039328528398163,113187804032455044),(0,14148475504056880),(-19037877553598949,-16318180760227671),(2152720621883097,4305441243766194),(-10878787173485114,-5439393586742557),(0,4305441243766194),(-10878787173485114,0),(0,8610882487532388)]
def boxR03LL : Box := [(56593902016227524,61310060517579817),(99039328528398163,113187804032455044),(0,14148475504056880),(-19037877553598949,-16318180760227671),(2152720621883097,4305441243766194),(-10878787173485114,-5439393586742557),(0,4305441243766194),(-10878787173485114,-5439393586742557),(0,8610882487532388)]
def ruleR03LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 5, 1, 7, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done
def boxR03LR : Box := [(56593902016227524,61310060517579817),(99039328528398163,113187804032455044),(0,14148475504056880),(-19037877553598949,-16318180760227671),(2152720621883097,4305441243766194),(-10878787173485114,-5439393586742557),(0,4305441243766194),(-5439393586742557,0),(0,8610882487532388)]
def ruleR03LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 1, 7, 4]⟩,.terminal⟩] .done
def boxR03R : Box := [(56593902016227524,61310060517579817),(99039328528398163,113187804032455044),(0,14148475504056880),(-19037877553598949,-16318180760227671),(2152720621883097,4305441243766194),(-5439393586742557,0),(0,4305441243766194),(-10878787173485114,0),(0,8610882487532388)]
def ruleR03R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 0, 2, 5, 1, 11, 6, 7, 4]⟩,(.cut 2 7 true (.side 5 true) (.cut 1 4 true (.side 1 true) .terminal .terminal) .terminal)⟩] .done
def boxR04 : Box := [(56593902016227524,66026219018932111),(84890853024341283,113187804032455044),(0,28296951008113761),(-21757574346970227,-10878787173485114),(0,17221764975064777),(-21757574346970227,-10878787173485114),(4305441243766194,8610882487532388),(-10878787173485114,0),(0,8610882487532388)]
def boxR04L : Box := [(56593902016227524,66026219018932111),(84890853024341283,113187804032455044),(0,28296951008113761),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-21757574346970227,-10878787173485114),(4305441243766194,8610882487532388),(-10878787173485114,0),(0,8610882487532388)]
def boxR04LL : Box := [(56593902016227524,66026219018932111),(84890853024341283,99039328528398163),(0,28296951008113761),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-21757574346970227,-10878787173485114),(4305441243766194,8610882487532388),(-10878787173485114,0),(0,8610882487532388)]
def ruleR04LL : FullHigh.Rule := .corner [⟨⟨32592997637425920,[2, 1, 4, 0]⟩,.terminal⟩,⟨⟨26488659069828352,[2, 1, 3, 4, 0]⟩,.terminal⟩,⟨⟨12975937330673664,[2, 1, 7, 0]⟩,.terminal⟩] .done
def boxR04LR : Box := [(56593902016227524,66026219018932111),(99039328528398163,113187804032455044),(0,28296951008113761),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-21757574346970227,-10878787173485114),(4305441243766194,8610882487532388),(-10878787173485114,0),(0,8610882487532388)]
def boxR04LRL : Box := [(56593902016227524,66026219018932111),(99039328528398163,113187804032455044),(0,14148475504056880),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-21757574346970227,-10878787173485114),(4305441243766194,8610882487532388),(-10878787173485114,0),(0,8610882487532388)]
def boxR04LRR : Box := [(56593902016227524,66026219018932111),(99039328528398163,113187804032455044),(14148475504056880,28296951008113761),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-21757574346970227,-10878787173485114),(4305441243766194,8610882487532388),(-10878787173485114,0),(0,8610882487532388)]
def boxR04R : Box := [(56593902016227524,66026219018932111),(84890853024341283,113187804032455044),(0,28296951008113761),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(-21757574346970227,-10878787173485114),(4305441243766194,8610882487532388),(-10878787173485114,0),(0,8610882487532388)]
def boxR04RL : Box := [(56593902016227524,66026219018932111),(84890853024341283,99039328528398163),(0,28296951008113761),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(-21757574346970227,-10878787173485114),(4305441243766194,8610882487532388),(-10878787173485114,0),(0,8610882487532388)]
def ruleR04RL : FullHigh.Rule := .corner [⟨⟨32592997637425920,[2, 1, 4, 0]⟩,.terminal⟩,⟨⟨26488659069828352,[2, 1, 3, 4, 0]⟩,.terminal⟩,⟨⟨12975937330673664,[2, 1, 7, 0]⟩,.terminal⟩] .done
def boxR04RR : Box := [(56593902016227524,66026219018932111),(99039328528398163,113187804032455044),(0,28296951008113761),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(-21757574346970227,-10878787173485114),(4305441243766194,8610882487532388),(-10878787173485114,0),(0,8610882487532388)]
def boxR04RRL : Box := [(56593902016227524,66026219018932111),(99039328528398163,113187804032455044),(0,14148475504056880),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(-21757574346970227,-10878787173485114),(4305441243766194,8610882487532388),(-10878787173485114,0),(0,8610882487532388)]
def ruleR04RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 3, 4]⟩,.terminal⟩] .done
def boxR04RRR : Box := [(56593902016227524,66026219018932111),(99039328528398163,113187804032455044),(14148475504056880,28296951008113761),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(-21757574346970227,-10878787173485114),(4305441243766194,8610882487532388),(-10878787173485114,0),(0,8610882487532388)]
def ruleR04RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 3, 4]⟩,.terminal⟩] .done
def boxR05 : Box := [(56593902016227524,66026219018932111),(84890853024341283,113187804032455044),(0,28296951008113761),(-21757574346970227,-10878787173485114),(0,17221764975064777),(-10878787173485114,0),(4305441243766194,8610882487532388),(-10878787173485114,0),(0,8610882487532388)]
def boxR05L : Box := [(56593902016227524,66026219018932111),(84890853024341283,113187804032455044),(0,28296951008113761),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-10878787173485114,0),(4305441243766194,8610882487532388),(-10878787173485114,0),(0,8610882487532388)]
def boxR05LL : Box := [(56593902016227524,66026219018932111),(84890853024341283,99039328528398163),(0,28296951008113761),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-10878787173485114,0),(4305441243766194,8610882487532388),(-10878787173485114,0),(0,8610882487532388)]
def ruleR05LL : FullHigh.Rule := .corner [⟨⟨32592997637425920,[2, 1, 4, 0]⟩,.terminal⟩,⟨⟨26488659069828352,[2, 1, 3, 4, 0]⟩,.terminal⟩,⟨⟨12975937330673664,[2, 1, 7, 0]⟩,.terminal⟩] .done
def boxR05LR : Box := [(56593902016227524,66026219018932111),(99039328528398163,113187804032455044),(0,28296951008113761),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-10878787173485114,0),(4305441243766194,8610882487532388),(-10878787173485114,0),(0,8610882487532388)]
def boxR05LRL : Box := [(56593902016227524,66026219018932111),(99039328528398163,113187804032455044),(0,14148475504056880),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-10878787173485114,0),(4305441243766194,8610882487532388),(-10878787173485114,0),(0,8610882487532388)]
def boxR05LRR : Box := [(56593902016227524,66026219018932111),(99039328528398163,113187804032455044),(14148475504056880,28296951008113761),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-10878787173485114,0),(4305441243766194,8610882487532388),(-10878787173485114,0),(0,8610882487532388)]
def boxR05R : Box := [(56593902016227524,66026219018932111),(84890853024341283,113187804032455044),(0,28296951008113761),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(-10878787173485114,0),(4305441243766194,8610882487532388),(-10878787173485114,0),(0,8610882487532388)]
def boxR05RL : Box := [(56593902016227524,66026219018932111),(84890853024341283,99039328528398163),(0,28296951008113761),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(-10878787173485114,0),(4305441243766194,8610882487532388),(-10878787173485114,0),(0,8610882487532388)]
def ruleR05RL : FullHigh.Rule := .corner [⟨⟨32592997637425920,[2, 1, 4, 0]⟩,.terminal⟩,⟨⟨26488659069828352,[2, 1, 3, 4, 0]⟩,.terminal⟩,⟨⟨12975937330673664,[2, 1, 7, 0]⟩,.terminal⟩] .done
def boxR05RR : Box := [(56593902016227524,66026219018932111),(99039328528398163,113187804032455044),(0,28296951008113761),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(-10878787173485114,0),(4305441243766194,8610882487532388),(-10878787173485114,0),(0,8610882487532388)]
def boxR05RRL : Box := [(56593902016227524,66026219018932111),(99039328528398163,113187804032455044),(0,14148475504056880),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(-10878787173485114,0),(4305441243766194,8610882487532388),(-10878787173485114,0),(0,8610882487532388)]
def ruleR05RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 3, 4]⟩,.terminal⟩] .done
def boxR05RRR : Box := [(56593902016227524,66026219018932111),(99039328528398163,113187804032455044),(14148475504056880,28296951008113761),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(-10878787173485114,0),(4305441243766194,8610882487532388),(-10878787173485114,0),(0,8610882487532388)]
def ruleR05RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 3, 4]⟩,.terminal⟩] .done
private def batchRules : List (FullHigh.Rule × Box) := [(ruleR00L,boxR00L),(ruleR00R,boxR00R),(ruleR01LL,boxR01LL),(ruleR01LR,boxR01LR),(ruleR01R,boxR01R),(ruleR02LLR,boxR02LLR),(ruleR02LRL,boxR02LRL),(ruleR02LRR,boxR02LRR),(ruleR02RLR,boxR02RLR),(ruleR02RRR,boxR02RRR),(ruleR03LL,boxR03LL),(ruleR03LR,boxR03LR),(ruleR03R,boxR03R),(ruleR04LL,boxR04LL),(ruleR04RL,boxR04RL),(ruleR04RRL,boxR04RRL),(ruleR04RRR,boxR04RRR),(ruleR05LL,boxR05LL),(ruleR05RL,boxR05RL),(ruleR05RRL,boxR05RRL),(ruleR05RRR,boxR05RRR)]
private def batchLook_hybridView : List (Later.SourceId × Box) := [((15,7120,1,0),boxR00),((15,7404,0,0),boxR01),((15,7404,1,0),boxR02),((15,7404,2,0),boxR03),((15,7417,0,0),boxR04),((15,7417,1,0),boxR05)]
private def batchLook_native3View : List (Later.SourceId × Box) := [((15,7404,0,0),boxR02LLL),((15,7404,1,0),boxR02RLL),((15,7404,2,0),boxR02RRL),((15,7417,0,0),boxR04LRL),((15,7417,1,0),boxR04LRR),((15,7417,2,0),boxR05LRL),((15,7417,3,0),boxR05LRR)]
private theorem batchAll : (CloudMiddle.checkRules batchRules && (CloudMiddle.checkLookupPart hybridView 15 batchLook_hybridView && CloudMiddle.checkLookupPart native3View 15 batchLook_native3View)) = true := by native_decide
private theorem batchRulesOK : CloudMiddle.checkRules batchRules = true := (Bool.and_eq_true_iff.mp batchAll).1
private theorem batchLookOK_hybridView : CloudMiddle.checkLookupPart hybridView 15 batchLook_hybridView = true := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp batchAll).2).1
private theorem batchLookOK_native3View : CloudMiddle.checkLookupPart native3View 15 batchLook_native3View = true := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp batchAll).2).2
theorem geometryR00L : EfficientHigh.check ruleR00L boxR00L = true := CloudMiddle.rule_of_checkRules batchRulesOK 0 rfl
theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00L boxR00L).symm.trans geometryR00L) hit)
theorem geometryR00R : EfficientHigh.check ruleR00R boxR00R = true := CloudMiddle.rule_of_checkRules batchRulesOK 1 rfl
theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00R boxR00R).symm.trans geometryR00R) hit)
theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 6 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right
theorem source_R00 : hybridView.lookup (15,7120,1,0) = some boxR00 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 0 rfl
theorem geometryR01LL : EfficientHigh.check ruleR01LL boxR01LL = true := CloudMiddle.rule_of_checkRules batchRulesOK 2 rfl
theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LL boxR01LL).symm.trans geometryR01LL) hit)
theorem geometryR01LR : EfficientHigh.check ruleR01LR boxR01LR = true := CloudMiddle.rule_of_checkRules batchRulesOK 3 rfl
theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LR boxR01LR).symm.trans geometryR01LR) hit)
theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 5 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right
theorem geometryR01R : EfficientHigh.check ruleR01R boxR01R = true := CloudMiddle.rule_of_checkRules batchRulesOK 4 rfl
theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01R boxR01R).symm.trans geometryR01R) hit)
theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 7 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right
theorem source_R01 : hybridView.lookup (15,7404,0,0) = some boxR01 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 1 rfl
theorem exactR02LLL : native3View.lookup (15,7404,0,0) = some boxR02LLL := CloudMiddle.lookup_of_checkPart batchLookOK_native3View 0 rfl
theorem areaR02LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(15,7404,0,0),boxR02LLL,exactR02LLL,hit⟩
theorem geometryR02LLR : EfficientHigh.check ruleR02LLR boxR02LLR = true := CloudMiddle.rule_of_checkRules batchRulesOK 5 rfl
theorem areaR02LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LLR boxR02LLR).symm.trans geometryR02LLR) hit)
theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02LL 8 hit with left | right
  · exact areaR02LLL p w left
  · exact areaR02LLR p w right
theorem geometryR02LRL : EfficientHigh.check ruleR02LRL boxR02LRL = true := CloudMiddle.rule_of_checkRules batchRulesOK 6 rfl
theorem areaR02LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LRL boxR02LRL).symm.trans geometryR02LRL) hit)
theorem geometryR02LRR : EfficientHigh.check ruleR02LRR boxR02LRR = true := CloudMiddle.rule_of_checkRules batchRulesOK 7 rfl
theorem areaR02LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LRR boxR02LRR).symm.trans geometryR02LRR) hit)
theorem areaR02LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02LR 8 hit with left | right
  · exact areaR02LRL p w left
  · exact areaR02LRR p w right
theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02L 5 hit with left | right
  · exact areaR02LL p w left
  · exact areaR02LR p w right
theorem exactR02RLL : native3View.lookup (15,7404,1,0) = some boxR02RLL := CloudMiddle.lookup_of_checkPart batchLookOK_native3View 1 rfl
theorem areaR02RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(15,7404,1,0),boxR02RLL,exactR02RLL,hit⟩
theorem geometryR02RLR : EfficientHigh.check ruleR02RLR boxR02RLR = true := CloudMiddle.rule_of_checkRules batchRulesOK 8 rfl
theorem areaR02RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RLR boxR02RLR).symm.trans geometryR02RLR) hit)
theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02RL 8 hit with left | right
  · exact areaR02RLL p w left
  · exact areaR02RLR p w right
theorem exactR02RRL : native3View.lookup (15,7404,2,0) = some boxR02RRL := CloudMiddle.lookup_of_checkPart batchLookOK_native3View 2 rfl
theorem areaR02RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(15,7404,2,0),boxR02RRL,exactR02RRL,hit⟩
theorem geometryR02RRR : EfficientHigh.check ruleR02RRR boxR02RRR = true := CloudMiddle.rule_of_checkRules batchRulesOK 9 rfl
theorem areaR02RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RRR boxR02RRR).symm.trans geometryR02RRR) hit)
theorem areaR02RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02RR 8 hit with left | right
  · exact areaR02RRL p w left
  · exact areaR02RRR p w right
theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02R 5 hit with left | right
  · exact areaR02RL p w left
  · exact areaR02RR p w right
theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 7 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right
theorem source_R02 : hybridView.lookup (15,7404,1,0) = some boxR02 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 2 rfl
theorem geometryR03LL : EfficientHigh.check ruleR03LL boxR03LL = true := CloudMiddle.rule_of_checkRules batchRulesOK 10 rfl
theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LL boxR03LL).symm.trans geometryR03LL) hit)
theorem geometryR03LR : EfficientHigh.check ruleR03LR boxR03LR = true := CloudMiddle.rule_of_checkRules batchRulesOK 11 rfl
theorem areaR03LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LR boxR03LR).symm.trans geometryR03LR) hit)
theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03L 7 hit with left | right
  · exact areaR03LL p w left
  · exact areaR03LR p w right
theorem geometryR03R : EfficientHigh.check ruleR03R boxR03R = true := CloudMiddle.rule_of_checkRules batchRulesOK 12 rfl
theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03R boxR03R).symm.trans geometryR03R) hit)
theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 5 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right
theorem source_R03 : hybridView.lookup (15,7404,2,0) = some boxR03 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 3 rfl
theorem geometryR04LL : EfficientHigh.check ruleR04LL boxR04LL = true := CloudMiddle.rule_of_checkRules batchRulesOK 13 rfl
theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LL boxR04LL).symm.trans geometryR04LL) hit)
theorem exactR04LRL : native3View.lookup (15,7417,0,0) = some boxR04LRL := CloudMiddle.lookup_of_checkPart batchLookOK_native3View 3 rfl
theorem areaR04LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(15,7417,0,0),boxR04LRL,exactR04LRL,hit⟩
theorem exactR04LRR : native3View.lookup (15,7417,1,0) = some boxR04LRR := CloudMiddle.lookup_of_checkPart batchLookOK_native3View 4 rfl
theorem areaR04LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(15,7417,1,0),boxR04LRR,exactR04LRR,hit⟩
theorem areaR04LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04LR 2 hit with left | right
  · exact areaR04LRL p w left
  · exact areaR04LRR p w right
theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04L 1 hit with left | right
  · exact areaR04LL p w left
  · exact areaR04LR p w right
theorem geometryR04RL : EfficientHigh.check ruleR04RL boxR04RL = true := CloudMiddle.rule_of_checkRules batchRulesOK 14 rfl
theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RL boxR04RL).symm.trans geometryR04RL) hit)
theorem geometryR04RRL : EfficientHigh.check ruleR04RRL boxR04RRL = true := CloudMiddle.rule_of_checkRules batchRulesOK 15 rfl
theorem areaR04RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRL boxR04RRL).symm.trans geometryR04RRL) hit)
theorem geometryR04RRR : EfficientHigh.check ruleR04RRR boxR04RRR = true := CloudMiddle.rule_of_checkRules batchRulesOK 16 rfl
theorem areaR04RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRR boxR04RRR).symm.trans geometryR04RRR) hit)
theorem areaR04RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04RR 2 hit with left | right
  · exact areaR04RRL p w left
  · exact areaR04RRR p w right
theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04R 1 hit with left | right
  · exact areaR04RL p w left
  · exact areaR04RR p w right
theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 4 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right
theorem source_R04 : hybridView.lookup (15,7417,0,0) = some boxR04 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 4 rfl
theorem geometryR05LL : EfficientHigh.check ruleR05LL boxR05LL = true := CloudMiddle.rule_of_checkRules batchRulesOK 17 rfl
theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LL boxR05LL).symm.trans geometryR05LL) hit)
theorem exactR05LRL : native3View.lookup (15,7417,2,0) = some boxR05LRL := CloudMiddle.lookup_of_checkPart batchLookOK_native3View 5 rfl
theorem areaR05LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(15,7417,2,0),boxR05LRL,exactR05LRL,hit⟩
theorem exactR05LRR : native3View.lookup (15,7417,3,0) = some boxR05LRR := CloudMiddle.lookup_of_checkPart batchLookOK_native3View 6 rfl
theorem areaR05LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(15,7417,3,0),boxR05LRR,exactR05LRR,hit⟩
theorem areaR05LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05LR 2 hit with left | right
  · exact areaR05LRL p w left
  · exact areaR05LRR p w right
theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05L 1 hit with left | right
  · exact areaR05LL p w left
  · exact areaR05LR p w right
theorem geometryR05RL : EfficientHigh.check ruleR05RL boxR05RL = true := CloudMiddle.rule_of_checkRules batchRulesOK 18 rfl
theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RL boxR05RL).symm.trans geometryR05RL) hit)
theorem geometryR05RRL : EfficientHigh.check ruleR05RRL boxR05RRL = true := CloudMiddle.rule_of_checkRules batchRulesOK 19 rfl
theorem areaR05RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RRL boxR05RRL).symm.trans geometryR05RRL) hit)
theorem geometryR05RRR : EfficientHigh.check ruleR05RRR boxR05RRR = true := CloudMiddle.rule_of_checkRules batchRulesOK 20 rfl
theorem areaR05RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RRR boxR05RRR).symm.trans geometryR05RRR) hit)
theorem areaR05RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05RR 2 hit with left | right
  · exact areaR05RRL p w left
  · exact areaR05RRR p w right
theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05R 1 hit with left | right
  · exact areaR05RL p w left
  · exact areaR05RR p w right
theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 4 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right
theorem source_R05 : hybridView.lookup (15,7417,1,0) = some boxR05 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 5 rfl
end FifthStrict.CloudMiddle.Native3P0015B024
