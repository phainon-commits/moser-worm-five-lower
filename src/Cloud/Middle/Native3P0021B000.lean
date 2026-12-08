import Cloud.Middle.SnapshotCoverage
import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0021B000
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(0,4716158501352293),(84890853024341283,99039328528398163),(0,28296951008113761),(-21757574346970227,-10878787173485114),(-2152720621883098,0),(-16318180760227671,-10878787173485114),(8610882487532388,10763603109415485),(0,10878787173485113),(-17221764975064777,0)]
def boxR00L : Box := [(0,4716158501352293),(84890853024341283,99039328528398163),(0,28296951008113761),(-21757574346970227,-10878787173485114),(-2152720621883098,0),(-16318180760227671,-10878787173485114),(8610882487532388,10763603109415485),(0,10878787173485113),(-17221764975064777,-8610882487532389)]
def ruleR00L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 9, 10, 11, 1, 6, 7]⟩,(.cut 0 3 true (.side 2 true) .terminal (.cut 3 5 true (.side 7 true) .terminal .terminal))⟩] .done
def boxR00R : Box := [(0,4716158501352293),(84890853024341283,99039328528398163),(0,28296951008113761),(-21757574346970227,-10878787173485114),(-2152720621883098,0),(-16318180760227671,-10878787173485114),(8610882487532388,10763603109415485),(0,10878787173485113),(-8610882487532389,0)]
def ruleR00R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 7]⟩,.terminal⟩] .done
def boxR01 : Box := [(0,4716158501352293),(84890853024341283,99039328528398163),(0,28296951008113761),(-10878787173485114,0),(-2152720621883098,0),(-16318180760227671,-10878787173485114),(8610882487532388,10763603109415485),(0,10878787173485113),(-17221764975064777,0)]
def boxR01L : Box := [(0,4716158501352293),(84890853024341283,99039328528398163),(0,28296951008113761),(-10878787173485114,0),(-2152720621883098,0),(-16318180760227671,-10878787173485114),(8610882487532388,10763603109415485),(0,10878787173485113),(-17221764975064777,-8610882487532389)]
def ruleR01L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 10, 11, 1, 4, 7]⟩,(.cut 0 2 true (.side 9 true) .terminal (.cut 3 5 true (.side 7 true) .terminal .terminal))⟩] .done
def boxR01R : Box := [(0,4716158501352293),(84890853024341283,99039328528398163),(0,28296951008113761),(-10878787173485114,0),(-2152720621883098,0),(-16318180760227671,-10878787173485114),(8610882487532388,10763603109415485),(0,10878787173485113),(-8610882487532389,0)]
def ruleR01R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 7]⟩,.terminal⟩] .done
def boxR02 : Box := [(56593902016227524,75458536021636699),(99039328528398163,106113566280426603),(0,28296951008113761),(-10878787173485114,0),(-2152720621883098,0),(-21757574346970227,-10878787173485114),(0,2152720621883097),(0,21757574346970226),(-17221764975064777,0)]
def boxR02L : Box := [(56593902016227524,75458536021636699),(99039328528398163,106113566280426603),(0,28296951008113761),(-10878787173485114,0),(-2152720621883098,0),(-21757574346970227,-10878787173485114),(0,2152720621883097),(0,10878787173485113),(-17221764975064777,0)]
def boxR02LL : Box := [(56593902016227524,75458536021636699),(99039328528398163,106113566280426603),(0,28296951008113761),(-10878787173485114,0),(-2152720621883098,0),(-21757574346970227,-10878787173485114),(0,2152720621883097),(0,10878787173485113),(-17221764975064777,-8610882487532389)]
def ruleR02LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 9, 2, 10, 11, 1, 3, 7]⟩,(.cut 0 4 true (.side 8 true) .terminal (.cut 3 5 true (.side 7 true) .terminal .terminal))⟩] (.branch (2,1) .done .done)
def boxR02LR : Box := [(56593902016227524,75458536021636699),(99039328528398163,106113566280426603),(0,28296951008113761),(-10878787173485114,0),(-2152720621883098,0),(-21757574346970227,-10878787173485114),(0,2152720621883097),(0,10878787173485113),(-8610882487532389,0)]
def ruleR02LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 10, 1, 11, 7]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] (.branch (2,0) (.branch (1,0) .done (.branch (2,3) (.branch (2,1) (.branch (0,1) .done (.branch (0,0) .done (.branch (1,1) (.branch (1,3) .done .done) .done))) .done) .done)) .done)
def boxR02R : Box := [(56593902016227524,75458536021636699),(99039328528398163,106113566280426603),(0,28296951008113761),(-10878787173485114,0),(-2152720621883098,0),(-21757574346970227,-10878787173485114),(0,2152720621883097),(10878787173485113,21757574346970226),(-17221764975064777,0)]
def ruleR02R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 10, 11, 3, 7]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩] (.branch (0,3) .done .done)
def boxR03 : Box := [(56593902016227524,75458536021636699),(99039328528398163,106113566280426603),(0,28296951008113761),(-10878787173485114,0),(-2152720621883098,0),(-10878787173485114,0),(0,2152720621883097),(0,21757574346970226),(-17221764975064777,0)]
def boxR03L : Box := [(56593902016227524,75458536021636699),(99039328528398163,106113566280426603),(0,28296951008113761),(-10878787173485114,0),(-2152720621883098,0),(-10878787173485114,0),(0,2152720621883097),(0,10878787173485113),(-17221764975064777,0)]
def boxR03LL : Box := [(56593902016227524,75458536021636699),(99039328528398163,106113566280426603),(0,28296951008113761),(-10878787173485114,0),(-2152720621883098,0),(-10878787173485114,0),(0,2152720621883097),(0,10878787173485113),(-17221764975064777,-8610882487532389)]
def ruleR03LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 11, 1, 6, 7, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal (.cut 3 6 true (.side 7 true) .terminal .terminal))⟩] .done
def boxR03LR : Box := [(56593902016227524,75458536021636699),(99039328528398163,106113566280426603),(0,28296951008113761),(-10878787173485114,0),(-2152720621883098,0),(-10878787173485114,0),(0,2152720621883097),(0,10878787173485113),(-8610882487532389,0)]
def boxR03LRL : Box := [(56593902016227524,75458536021636699),(99039328528398163,106113566280426603),(0,14148475504056880),(-10878787173485114,0),(-2152720621883098,0),(-10878787173485114,0),(0,2152720621883097),(0,10878787173485113),(-8610882487532389,0)]
def boxR03LRR : Box := [(56593902016227524,75458536021636699),(99039328528398163,106113566280426603),(14148475504056880,28296951008113761),(-10878787173485114,0),(-2152720621883098,0),(-10878787173485114,0),(0,2152720621883097),(0,10878787173485113),(-8610882487532389,0)]
def ruleR03LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 11, 7, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] (.branch (2,0) .done .done)
def boxR03R : Box := [(56593902016227524,75458536021636699),(99039328528398163,106113566280426603),(0,28296951008113761),(-10878787173485114,0),(-2152720621883098,0),(-10878787173485114,0),(0,2152720621883097),(10878787173485113,21757574346970226),(-17221764975064777,0)]
def ruleR03R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 11, 7]⟩,.terminal⟩] .done
def boxR04 : Box := [(56593902016227524,75458536021636699),(99039328528398163,106113566280426603),(28296951008113761,56593902016227522),(-21757574346970227,-10878787173485114),(-2152720621883098,0),(-21757574346970227,-10878787173485114),(0,2152720621883097),(0,21757574346970226),(-17221764975064777,0)]
def boxR04L : Box := [(56593902016227524,75458536021636699),(99039328528398163,106113566280426603),(28296951008113761,56593902016227522),(-21757574346970227,-10878787173485114),(-2152720621883098,0),(-21757574346970227,-10878787173485114),(0,2152720621883097),(0,10878787173485113),(-17221764975064777,0)]
def boxR04LL : Box := [(56593902016227524,75458536021636699),(99039328528398163,106113566280426603),(28296951008113761,56593902016227522),(-21757574346970227,-10878787173485114),(-2152720621883098,0),(-21757574346970227,-10878787173485114),(0,2152720621883097),(0,10878787173485113),(-17221764975064777,-8610882487532389)]
def ruleR04LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 1, 11, 7]⟩,.terminal⟩] .done
def boxR04LR : Box := [(56593902016227524,75458536021636699),(99039328528398163,106113566280426603),(28296951008113761,56593902016227522),(-21757574346970227,-10878787173485114),(-2152720621883098,0),(-21757574346970227,-10878787173485114),(0,2152720621883097),(0,10878787173485113),(-8610882487532389,0)]
def ruleR04LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 9, 2, 1, 11, 7, 4]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done
def boxR04R : Box := [(56593902016227524,75458536021636699),(99039328528398163,106113566280426603),(28296951008113761,56593902016227522),(-21757574346970227,-10878787173485114),(-2152720621883098,0),(-21757574346970227,-10878787173485114),(0,2152720621883097),(10878787173485113,21757574346970226),(-17221764975064777,0)]
def ruleR04R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 11, 7]⟩,.terminal⟩] .done
def boxR05 : Box := [(56593902016227524,75458536021636699),(99039328528398163,106113566280426603),(28296951008113761,56593902016227522),(-10878787173485114,0),(-2152720621883098,0),(-21757574346970227,-10878787173485114),(0,2152720621883097),(0,21757574346970226),(-17221764975064777,0)]
def boxR05L : Box := [(56593902016227524,75458536021636699),(99039328528398163,106113566280426603),(28296951008113761,56593902016227522),(-10878787173485114,0),(-2152720621883098,0),(-21757574346970227,-10878787173485114),(0,2152720621883097),(0,10878787173485113),(-17221764975064777,0)]
def boxR05LL : Box := [(56593902016227524,75458536021636699),(99039328528398163,106113566280426603),(28296951008113761,56593902016227522),(-10878787173485114,0),(-2152720621883098,0),(-21757574346970227,-10878787173485114),(0,2152720621883097),(0,10878787173485113),(-17221764975064777,-8610882487532389)]
def ruleR05LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 1, 11, 7]⟩,.terminal⟩] .done
def boxR05LR : Box := [(56593902016227524,75458536021636699),(99039328528398163,106113566280426603),(28296951008113761,56593902016227522),(-10878787173485114,0),(-2152720621883098,0),(-21757574346970227,-10878787173485114),(0,2152720621883097),(0,10878787173485113),(-8610882487532389,0)]
def ruleR05LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 9, 2, 1, 11, 7]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done
def boxR05R : Box := [(56593902016227524,75458536021636699),(99039328528398163,106113566280426603),(28296951008113761,56593902016227522),(-10878787173485114,0),(-2152720621883098,0),(-21757574346970227,-10878787173485114),(0,2152720621883097),(10878787173485113,21757574346970226),(-17221764975064777,0)]
def ruleR05R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 9, 10, 11, 7]⟩,(.rotate 3 .terminal)⟩] (.branch (2,1) .done (.branch (2,3) (.branch (2,0) .done .done) .done))
def boxR06 : Box := [(56593902016227524,75458536021636699),(99039328528398163,106113566280426603),(28296951008113761,56593902016227522),(-10878787173485114,0),(-2152720621883098,0),(-10878787173485114,0),(0,2152720621883097),(0,21757574346970226),(-17221764975064777,0)]
def boxR06L : Box := [(56593902016227524,75458536021636699),(99039328528398163,106113566280426603),(28296951008113761,56593902016227522),(-10878787173485114,0),(-2152720621883098,0),(-10878787173485114,0),(0,2152720621883097),(0,10878787173485113),(-17221764975064777,0)]
def boxR06LL : Box := [(56593902016227524,75458536021636699),(99039328528398163,106113566280426603),(28296951008113761,56593902016227522),(-10878787173485114,0),(-2152720621883098,0),(-10878787173485114,0),(0,2152720621883097),(0,10878787173485113),(-17221764975064777,-8610882487532389)]
def ruleR06LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 1, 11, 7]⟩,.terminal⟩] .done
def boxR06LR : Box := [(56593902016227524,75458536021636699),(99039328528398163,106113566280426603),(28296951008113761,56593902016227522),(-10878787173485114,0),(-2152720621883098,0),(-10878787173485114,0),(0,2152720621883097),(0,10878787173485113),(-8610882487532389,0)]
def ruleR06LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 11, 7, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done
def boxR06R : Box := [(56593902016227524,75458536021636699),(99039328528398163,106113566280426603),(28296951008113761,56593902016227522),(-10878787173485114,0),(-2152720621883098,0),(-10878787173485114,0),(0,2152720621883097),(10878787173485113,21757574346970226),(-17221764975064777,0)]
def boxR06RL : Box := [(56593902016227524,75458536021636699),(99039328528398163,106113566280426603),(28296951008113761,56593902016227522),(-10878787173485114,0),(-2152720621883098,0),(-10878787173485114,0),(0,2152720621883097),(10878787173485113,21757574346970226),(-17221764975064777,-8610882487532389)]
def ruleR06RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 10, 11, 7, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done
def boxR06RR : Box := [(56593902016227524,75458536021636699),(99039328528398163,106113566280426603),(28296951008113761,56593902016227522),(-10878787173485114,0),(-2152720621883098,0),(-10878787173485114,0),(0,2152720621883097),(10878787173485113,21757574346970226),(-8610882487532389,0)]
def ruleR06RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 11, 7]⟩,.terminal⟩] .done
def boxR07 : Box := [(56593902016227524,75458536021636699),(106113566280426603,109650685156440823),(0,28296951008113761),(-21757574346970227,-10878787173485114),(-2152720621883098,0),(-21757574346970227,-10878787173485114),(0,2152720621883097),(0,21757574346970226),(-17221764975064777,0)]
def boxR07L : Box := [(56593902016227524,75458536021636699),(106113566280426603,109650685156440823),(0,28296951008113761),(-21757574346970227,-10878787173485114),(-2152720621883098,0),(-21757574346970227,-10878787173485114),(0,2152720621883097),(0,10878787173485113),(-17221764975064777,0)]
def boxR07LL : Box := [(56593902016227524,75458536021636699),(106113566280426603,109650685156440823),(0,28296951008113761),(-21757574346970227,-10878787173485114),(-2152720621883098,0),(-21757574346970227,-10878787173485114),(0,2152720621883097),(0,10878787173485113),(-17221764975064777,-8610882487532389)]
def ruleR07LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 9, 2, 10, 11, 1, 6, 7, 4]⟩,(.cut 0 4 true (.side 8 true) .terminal (.cut 3 6 true (.side 7 true) .terminal .terminal))⟩] .done
def boxR07LR : Box := [(56593902016227524,75458536021636699),(106113566280426603,109650685156440823),(0,28296951008113761),(-21757574346970227,-10878787173485114),(-2152720621883098,0),(-21757574346970227,-10878787173485114),(0,2152720621883097),(0,10878787173485113),(-8610882487532389,0)]
def ruleR07LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 10, 1, 11, 6, 7, 4]⟩,(.cut 1 6 true (.side 2 true) (.cut 1 5 true (.side 10 true) .terminal .terminal) .terminal)⟩] (.branch (2,0) (.branch (2,3) .done (.branch (2,1) .done (.branch (1,0) .done .done))) .done)
def boxR07R : Box := [(56593902016227524,75458536021636699),(106113566280426603,109650685156440823),(0,28296951008113761),(-21757574346970227,-10878787173485114),(-2152720621883098,0),(-21757574346970227,-10878787173485114),(0,2152720621883097),(10878787173485113,21757574346970226),(-17221764975064777,0)]
def ruleR07R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 10, 11, 6, 7, 4]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done
def boxR08 : Box := [(56593902016227524,75458536021636699),(106113566280426603,109650685156440823),(28296951008113761,56593902016227522),(-21757574346970227,-10878787173485114),(-2152720621883098,0),(-21757574346970227,-10878787173485114),(0,2152720621883097),(0,21757574346970226),(-17221764975064777,0)]
def boxR08L : Box := [(56593902016227524,75458536021636699),(106113566280426603,109650685156440823),(28296951008113761,56593902016227522),(-21757574346970227,-10878787173485114),(-2152720621883098,0),(-21757574346970227,-10878787173485114),(0,2152720621883097),(0,10878787173485113),(-17221764975064777,0)]
def boxR08LL : Box := [(56593902016227524,75458536021636699),(106113566280426603,109650685156440823),(28296951008113761,56593902016227522),(-21757574346970227,-10878787173485114),(-2152720621883098,0),(-21757574346970227,-10878787173485114),(0,2152720621883097),(0,10878787173485113),(-17221764975064777,-8610882487532389)]
def ruleR08LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 1, 11, 7]⟩,.terminal⟩] .done
def boxR08LR : Box := [(56593902016227524,75458536021636699),(106113566280426603,109650685156440823),(28296951008113761,56593902016227522),(-21757574346970227,-10878787173485114),(-2152720621883098,0),(-21757574346970227,-10878787173485114),(0,2152720621883097),(0,10878787173485113),(-8610882487532389,0)]
def ruleR08LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 9, 2, 1, 11, 7, 4]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] (.branch (2,3) .done .done)
def boxR08R : Box := [(56593902016227524,75458536021636699),(106113566280426603,109650685156440823),(28296951008113761,56593902016227522),(-21757574346970227,-10878787173485114),(-2152720621883098,0),(-21757574346970227,-10878787173485114),(0,2152720621883097),(10878787173485113,21757574346970226),(-17221764975064777,0)]
def ruleR08R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 11, 7]⟩,.terminal⟩] .done
def boxR09 : Box := [(56593902016227524,75458536021636699),(109650685156440823,113187804032455044),(0,28296951008113761),(-10878787173485114,0),(-2152720621883098,0),(-21757574346970227,-10878787173485114),(0,2152720621883097),(0,21757574346970226),(-17221764975064777,0)]
def boxR09L : Box := [(56593902016227524,75458536021636699),(109650685156440823,113187804032455044),(0,28296951008113761),(-10878787173485114,0),(-2152720621883098,0),(-21757574346970227,-10878787173485114),(0,2152720621883097),(0,10878787173485113),(-17221764975064777,0)]
def boxR09LL : Box := [(56593902016227524,75458536021636699),(109650685156440823,113187804032455044),(0,28296951008113761),(-10878787173485114,0),(-2152720621883098,0),(-21757574346970227,-10878787173485114),(0,2152720621883097),(0,10878787173485113),(-17221764975064777,-8610882487532389)]
def ruleR09LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 9, 2, 10, 11, 1, 3, 6, 7]⟩,(.cut 0 4 true (.side 8 true) .terminal (.cut 4 6 true (.side 7 true) .terminal (.cut 0 4 true (.side 10 true) .terminal .terminal)))⟩] .done
def boxR09LR : Box := [(56593902016227524,75458536021636699),(109650685156440823,113187804032455044),(0,28296951008113761),(-10878787173485114,0),(-2152720621883098,0),(-21757574346970227,-10878787173485114),(0,2152720621883097),(0,10878787173485113),(-8610882487532389,0)]
def boxR09LRL : Box := [(56593902016227524,75458536021636699),(109650685156440823,113187804032455044),(0,14148475504056880),(-10878787173485114,0),(-2152720621883098,0),(-21757574346970227,-10878787173485114),(0,2152720621883097),(0,10878787173485113),(-8610882487532389,0)]
def boxR09LRR : Box := [(56593902016227524,75458536021636699),(109650685156440823,113187804032455044),(14148475504056880,28296951008113761),(-10878787173485114,0),(-2152720621883098,0),(-21757574346970227,-10878787173485114),(0,2152720621883097),(0,10878787173485113),(-8610882487532389,0)]
def boxR09R : Box := [(56593902016227524,75458536021636699),(109650685156440823,113187804032455044),(0,28296951008113761),(-10878787173485114,0),(-2152720621883098,0),(-21757574346970227,-10878787173485114),(0,2152720621883097),(10878787173485113,21757574346970226),(-17221764975064777,0)]
def ruleR09R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 10, 11, 3, 6, 7]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done
def boxR10 : Box := [(56593902016227524,75458536021636699),(109650685156440823,113187804032455044),(28296951008113761,56593902016227522),(-21757574346970227,-10878787173485114),(-2152720621883098,0),(-21757574346970227,-10878787173485114),(0,2152720621883097),(0,21757574346970226),(-17221764975064777,0)]
def boxR10L : Box := [(56593902016227524,75458536021636699),(109650685156440823,113187804032455044),(28296951008113761,56593902016227522),(-21757574346970227,-10878787173485114),(-2152720621883098,0),(-21757574346970227,-10878787173485114),(0,2152720621883097),(0,10878787173485113),(-17221764975064777,0)]
def boxR10LL : Box := [(56593902016227524,75458536021636699),(109650685156440823,113187804032455044),(28296951008113761,56593902016227522),(-21757574346970227,-10878787173485114),(-2152720621883098,0),(-21757574346970227,-10878787173485114),(0,2152720621883097),(0,10878787173485113),(-17221764975064777,-8610882487532389)]
def ruleR10LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 1, 6, 7]⟩,.terminal⟩] .done
def boxR10LR : Box := [(56593902016227524,75458536021636699),(109650685156440823,113187804032455044),(28296951008113761,56593902016227522),(-21757574346970227,-10878787173485114),(-2152720621883098,0),(-21757574346970227,-10878787173485114),(0,2152720621883097),(0,10878787173485113),(-8610882487532389,0)]
def ruleR10LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 9, 2, 1, 11, 7, 4]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] (.branch (2,3) .done .done)
def boxR10R : Box := [(56593902016227524,75458536021636699),(109650685156440823,113187804032455044),(28296951008113761,56593902016227522),(-21757574346970227,-10878787173485114),(-2152720621883098,0),(-21757574346970227,-10878787173485114),(0,2152720621883097),(10878787173485113,21757574346970226),(-17221764975064777,0)]
def ruleR10R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 11, 7]⟩,.terminal⟩] .done
def boxR11 : Box := [(56593902016227524,75458536021636699),(109650685156440823,113187804032455044),(28296951008113761,56593902016227522),(-10878787173485114,0),(-2152720621883098,0),(-21757574346970227,-10878787173485114),(0,2152720621883097),(0,21757574346970226),(-17221764975064777,0)]
def boxR11L : Box := [(56593902016227524,75458536021636699),(109650685156440823,113187804032455044),(28296951008113761,56593902016227522),(-10878787173485114,0),(-2152720621883098,0),(-21757574346970227,-10878787173485114),(0,2152720621883097),(0,10878787173485113),(-17221764975064777,0)]
def boxR11LL : Box := [(56593902016227524,75458536021636699),(109650685156440823,113187804032455044),(28296951008113761,56593902016227522),(-10878787173485114,0),(-2152720621883098,0),(-21757574346970227,-10878787173485114),(0,2152720621883097),(0,10878787173485113),(-17221764975064777,-8610882487532389)]
def ruleR11LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 1, 6, 7]⟩,.terminal⟩] .done
def boxR11LR : Box := [(56593902016227524,75458536021636699),(109650685156440823,113187804032455044),(28296951008113761,56593902016227522),(-10878787173485114,0),(-2152720621883098,0),(-21757574346970227,-10878787173485114),(0,2152720621883097),(0,10878787173485113),(-8610882487532389,0)]
def ruleR11LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 9, 2, 1, 11, 7]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] (.branch (2,3) .done .done)
def boxR11R : Box := [(56593902016227524,75458536021636699),(109650685156440823,113187804032455044),(28296951008113761,56593902016227522),(-10878787173485114,0),(-2152720621883098,0),(-21757574346970227,-10878787173485114),(0,2152720621883097),(10878787173485113,21757574346970226),(-17221764975064777,0)]
def boxR11RL : Box := [(56593902016227524,75458536021636699),(109650685156440823,113187804032455044),(28296951008113761,56593902016227522),(-10878787173485114,0),(-2152720621883098,0),(-21757574346970227,-10878787173485114),(0,2152720621883097),(10878787173485113,21757574346970226),(-17221764975064777,-8610882487532389)]
def ruleR11RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 9, 10, 11, 7]⟩,(.rotate 3 .terminal)⟩] .done
def boxR11RR : Box := [(56593902016227524,75458536021636699),(109650685156440823,113187804032455044),(28296951008113761,56593902016227522),(-10878787173485114,0),(-2152720621883098,0),(-21757574346970227,-10878787173485114),(0,2152720621883097),(10878787173485113,21757574346970226),(-8610882487532389,0)]
def ruleR11RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 1, 11, 7]⟩,.terminal⟩] .done
private def batchRules : List (FullHigh.Rule × Box) := [(ruleR00L,boxR00L),(ruleR00R,boxR00R),(ruleR01L,boxR01L),(ruleR01R,boxR01R),(ruleR02LL,boxR02LL),(ruleR02LR,boxR02LR),(ruleR02R,boxR02R),(ruleR03LL,boxR03LL),(ruleR03LRR,boxR03LRR),(ruleR03R,boxR03R),(ruleR04LL,boxR04LL),(ruleR04LR,boxR04LR),(ruleR04R,boxR04R),(ruleR05LL,boxR05LL),(ruleR05LR,boxR05LR),(ruleR05R,boxR05R),(ruleR06LL,boxR06LL),(ruleR06LR,boxR06LR),(ruleR06RL,boxR06RL),(ruleR06RR,boxR06RR),(ruleR07LL,boxR07LL),(ruleR07LR,boxR07LR),(ruleR07R,boxR07R),(ruleR08LL,boxR08LL),(ruleR08LR,boxR08LR),(ruleR08R,boxR08R),(ruleR09LL,boxR09LL),(ruleR09R,boxR09R),(ruleR10LL,boxR10LL),(ruleR10LR,boxR10LR),(ruleR10R,boxR10R),(ruleR11LL,boxR11LL),(ruleR11LR,boxR11LR),(ruleR11RL,boxR11RL),(ruleR11RR,boxR11RR)]
private def batchLook_hybridView : List (Later.SourceId × Box) := [((21,147,0,0),boxR00),((21,147,1,0),boxR01),((21,195,0,0),boxR02),((21,195,1,0),boxR03),((21,195,2,0),boxR04),((21,195,3,0),boxR05),((21,195,4,0),boxR06),((21,196,0,0),boxR07),((21,196,1,0),boxR08),((21,197,0,0),boxR09),((21,197,1,0),boxR10),((21,197,2,0),boxR11)]
private def batchLook_native3View : List (Later.SourceId × Box) := [((21,195,0,0),boxR03LRL),((21,197,0,0),boxR09LRL),((21,197,1,0),boxR09LRR)]
private theorem batchAll : (CloudMiddle.checkRules batchRules && (CloudMiddle.checkLookupPart hybridView 21 batchLook_hybridView && CloudMiddle.checkLookupPart native3View 21 batchLook_native3View)) = true := by native_decide
private theorem batchRulesOK : CloudMiddle.checkRules batchRules = true := (Bool.and_eq_true_iff.mp batchAll).1
private theorem batchLookOK_hybridView : CloudMiddle.checkLookupPart hybridView 21 batchLook_hybridView = true := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp batchAll).2).1
private theorem batchLookOK_native3View : CloudMiddle.checkLookupPart native3View 21 batchLook_native3View = true := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp batchAll).2).2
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
  rcases closedChildren_cover (nativeCoord p) boxR00 8 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right
theorem source_R00 : hybridView.lookup (21,147,0,0) = some boxR00 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 0 rfl
theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := CloudMiddle.rule_of_checkRules batchRulesOK 2 rfl
theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit)
theorem geometryR01R : EfficientHigh.check ruleR01R boxR01R = true := CloudMiddle.rule_of_checkRules batchRulesOK 3 rfl
theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01R boxR01R).symm.trans geometryR01R) hit)
theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 8 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right
theorem source_R01 : hybridView.lookup (21,147,1,0) = some boxR01 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 1 rfl
theorem geometryR02LL : EfficientHigh.check ruleR02LL boxR02LL = true := CloudMiddle.rule_of_checkRules batchRulesOK 4 rfl
theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LL boxR02LL).symm.trans geometryR02LL) hit)
theorem geometryR02LR : EfficientHigh.check ruleR02LR boxR02LR = true := CloudMiddle.rule_of_checkRules batchRulesOK 5 rfl
theorem areaR02LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LR boxR02LR).symm.trans geometryR02LR) hit)
theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02L 8 hit with left | right
  · exact areaR02LL p w left
  · exact areaR02LR p w right
theorem geometryR02R : EfficientHigh.check ruleR02R boxR02R = true := CloudMiddle.rule_of_checkRules batchRulesOK 6 rfl
theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02R boxR02R).symm.trans geometryR02R) hit)
theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 7 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right
theorem source_R02 : hybridView.lookup (21,195,0,0) = some boxR02 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 2 rfl
theorem geometryR03LL : EfficientHigh.check ruleR03LL boxR03LL = true := CloudMiddle.rule_of_checkRules batchRulesOK 7 rfl
theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LL boxR03LL).symm.trans geometryR03LL) hit)
theorem exactR03LRL : native3View.lookup (21,195,0,0) = some boxR03LRL := CloudMiddle.lookup_of_checkPart batchLookOK_native3View 0 rfl
theorem areaR03LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(21,195,0,0),boxR03LRL,exactR03LRL,hit⟩
theorem geometryR03LRR : EfficientHigh.check ruleR03LRR boxR03LRR = true := CloudMiddle.rule_of_checkRules batchRulesOK 8 rfl
theorem areaR03LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LRR boxR03LRR).symm.trans geometryR03LRR) hit)
theorem areaR03LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03LR 2 hit with left | right
  · exact areaR03LRL p w left
  · exact areaR03LRR p w right
theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03L 8 hit with left | right
  · exact areaR03LL p w left
  · exact areaR03LR p w right
theorem geometryR03R : EfficientHigh.check ruleR03R boxR03R = true := CloudMiddle.rule_of_checkRules batchRulesOK 9 rfl
theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03R boxR03R).symm.trans geometryR03R) hit)
theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 7 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right
theorem source_R03 : hybridView.lookup (21,195,1,0) = some boxR03 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 3 rfl
theorem geometryR04LL : EfficientHigh.check ruleR04LL boxR04LL = true := CloudMiddle.rule_of_checkRules batchRulesOK 10 rfl
theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LL boxR04LL).symm.trans geometryR04LL) hit)
theorem geometryR04LR : EfficientHigh.check ruleR04LR boxR04LR = true := CloudMiddle.rule_of_checkRules batchRulesOK 11 rfl
theorem areaR04LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LR boxR04LR).symm.trans geometryR04LR) hit)
theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04L 8 hit with left | right
  · exact areaR04LL p w left
  · exact areaR04LR p w right
theorem geometryR04R : EfficientHigh.check ruleR04R boxR04R = true := CloudMiddle.rule_of_checkRules batchRulesOK 12 rfl
theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04R boxR04R).symm.trans geometryR04R) hit)
theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 7 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right
theorem source_R04 : hybridView.lookup (21,195,2,0) = some boxR04 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 4 rfl
theorem geometryR05LL : EfficientHigh.check ruleR05LL boxR05LL = true := CloudMiddle.rule_of_checkRules batchRulesOK 13 rfl
theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LL boxR05LL).symm.trans geometryR05LL) hit)
theorem geometryR05LR : EfficientHigh.check ruleR05LR boxR05LR = true := CloudMiddle.rule_of_checkRules batchRulesOK 14 rfl
theorem areaR05LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LR boxR05LR).symm.trans geometryR05LR) hit)
theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05L 8 hit with left | right
  · exact areaR05LL p w left
  · exact areaR05LR p w right
theorem geometryR05R : EfficientHigh.check ruleR05R boxR05R = true := CloudMiddle.rule_of_checkRules batchRulesOK 15 rfl
theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05R boxR05R).symm.trans geometryR05R) hit)
theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 7 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right
theorem source_R05 : hybridView.lookup (21,195,3,0) = some boxR05 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 5 rfl
theorem geometryR06LL : EfficientHigh.check ruleR06LL boxR06LL = true := CloudMiddle.rule_of_checkRules batchRulesOK 16 rfl
theorem areaR06LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LL boxR06LL).symm.trans geometryR06LL) hit)
theorem geometryR06LR : EfficientHigh.check ruleR06LR boxR06LR = true := CloudMiddle.rule_of_checkRules batchRulesOK 17 rfl
theorem areaR06LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LR boxR06LR).symm.trans geometryR06LR) hit)
theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06L 8 hit with left | right
  · exact areaR06LL p w left
  · exact areaR06LR p w right
theorem geometryR06RL : EfficientHigh.check ruleR06RL boxR06RL = true := CloudMiddle.rule_of_checkRules batchRulesOK 18 rfl
theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RL boxR06RL).symm.trans geometryR06RL) hit)
theorem geometryR06RR : EfficientHigh.check ruleR06RR boxR06RR = true := CloudMiddle.rule_of_checkRules batchRulesOK 19 rfl
theorem areaR06RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RR boxR06RR).symm.trans geometryR06RR) hit)
theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06R 8 hit with left | right
  · exact areaR06RL p w left
  · exact areaR06RR p w right
theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 7 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right
theorem source_R06 : hybridView.lookup (21,195,4,0) = some boxR06 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 6 rfl
theorem geometryR07LL : EfficientHigh.check ruleR07LL boxR07LL = true := CloudMiddle.rule_of_checkRules batchRulesOK 20 rfl
theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LL boxR07LL).symm.trans geometryR07LL) hit)
theorem geometryR07LR : EfficientHigh.check ruleR07LR boxR07LR = true := CloudMiddle.rule_of_checkRules batchRulesOK 21 rfl
theorem areaR07LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LR boxR07LR).symm.trans geometryR07LR) hit)
theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07L 8 hit with left | right
  · exact areaR07LL p w left
  · exact areaR07LR p w right
theorem geometryR07R : EfficientHigh.check ruleR07R boxR07R = true := CloudMiddle.rule_of_checkRules batchRulesOK 22 rfl
theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07R boxR07R).symm.trans geometryR07R) hit)
theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 7 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right
theorem source_R07 : hybridView.lookup (21,196,0,0) = some boxR07 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 7 rfl
theorem geometryR08LL : EfficientHigh.check ruleR08LL boxR08LL = true := CloudMiddle.rule_of_checkRules batchRulesOK 23 rfl
theorem areaR08LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LL boxR08LL).symm.trans geometryR08LL) hit)
theorem geometryR08LR : EfficientHigh.check ruleR08LR boxR08LR = true := CloudMiddle.rule_of_checkRules batchRulesOK 24 rfl
theorem areaR08LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LR boxR08LR).symm.trans geometryR08LR) hit)
theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08L 8 hit with left | right
  · exact areaR08LL p w left
  · exact areaR08LR p w right
theorem geometryR08R : EfficientHigh.check ruleR08R boxR08R = true := CloudMiddle.rule_of_checkRules batchRulesOK 25 rfl
theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08R boxR08R).symm.trans geometryR08R) hit)
theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 7 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right
theorem source_R08 : hybridView.lookup (21,196,1,0) = some boxR08 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 8 rfl
theorem geometryR09LL : EfficientHigh.check ruleR09LL boxR09LL = true := CloudMiddle.rule_of_checkRules batchRulesOK 26 rfl
theorem areaR09LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LL boxR09LL).symm.trans geometryR09LL) hit)
theorem exactR09LRL : native3View.lookup (21,197,0,0) = some boxR09LRL := CloudMiddle.lookup_of_checkPart batchLookOK_native3View 1 rfl
theorem areaR09LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(21,197,0,0),boxR09LRL,exactR09LRL,hit⟩
theorem exactR09LRR : native3View.lookup (21,197,1,0) = some boxR09LRR := CloudMiddle.lookup_of_checkPart batchLookOK_native3View 2 rfl
theorem areaR09LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(21,197,1,0),boxR09LRR,exactR09LRR,hit⟩
theorem areaR09LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09LR 2 hit with left | right
  · exact areaR09LRL p w left
  · exact areaR09LRR p w right
theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09L 8 hit with left | right
  · exact areaR09LL p w left
  · exact areaR09LR p w right
theorem geometryR09R : EfficientHigh.check ruleR09R boxR09R = true := CloudMiddle.rule_of_checkRules batchRulesOK 27 rfl
theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09R boxR09R).symm.trans geometryR09R) hit)
theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 7 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right
theorem source_R09 : hybridView.lookup (21,197,0,0) = some boxR09 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 9 rfl
theorem geometryR10LL : EfficientHigh.check ruleR10LL boxR10LL = true := CloudMiddle.rule_of_checkRules batchRulesOK 28 rfl
theorem areaR10LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LL boxR10LL).symm.trans geometryR10LL) hit)
theorem geometryR10LR : EfficientHigh.check ruleR10LR boxR10LR = true := CloudMiddle.rule_of_checkRules batchRulesOK 29 rfl
theorem areaR10LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LR boxR10LR).symm.trans geometryR10LR) hit)
theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10L 8 hit with left | right
  · exact areaR10LL p w left
  · exact areaR10LR p w right
theorem geometryR10R : EfficientHigh.check ruleR10R boxR10R = true := CloudMiddle.rule_of_checkRules batchRulesOK 30 rfl
theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10R boxR10R).symm.trans geometryR10R) hit)
theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 7 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right
theorem source_R10 : hybridView.lookup (21,197,1,0) = some boxR10 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 10 rfl
theorem geometryR11LL : EfficientHigh.check ruleR11LL boxR11LL = true := CloudMiddle.rule_of_checkRules batchRulesOK 31 rfl
theorem areaR11LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LL boxR11LL).symm.trans geometryR11LL) hit)
theorem geometryR11LR : EfficientHigh.check ruleR11LR boxR11LR = true := CloudMiddle.rule_of_checkRules batchRulesOK 32 rfl
theorem areaR11LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LR boxR11LR).symm.trans geometryR11LR) hit)
theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11L 8 hit with left | right
  · exact areaR11LL p w left
  · exact areaR11LR p w right
theorem geometryR11RL : EfficientHigh.check ruleR11RL boxR11RL = true := CloudMiddle.rule_of_checkRules batchRulesOK 33 rfl
theorem areaR11RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RL boxR11RL).symm.trans geometryR11RL) hit)
theorem geometryR11RR : EfficientHigh.check ruleR11RR boxR11RR = true := CloudMiddle.rule_of_checkRules batchRulesOK 34 rfl
theorem areaR11RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RR boxR11RR).symm.trans geometryR11RR) hit)
theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11R 8 hit with left | right
  · exact areaR11RL p w left
  · exact areaR11RR p w right
theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 7 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right
theorem source_R11 : hybridView.lookup (21,197,2,0) = some boxR11 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 11 rfl
end FifthStrict.CloudMiddle.Native3P0021B000
