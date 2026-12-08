import Cloud.Middle.SnapshotCoverage
import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0151B000
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(9432317002704587,18864634005409174),(84890853024341283,113187804032455044),(198078657056796327,226375608064910089),(-27196967933712784,-21757574346970227),(-8610882487532389,-4305441243766195),(-21757574346970227,0),(0,17221764975064777),(0,21757574346970226),(0,17221764975064777)]
def boxR00L : Box := [(9432317002704587,18864634005409174),(84890853024341283,113187804032455044),(198078657056796327,226375608064910089),(-27196967933712784,-21757574346970227),(-8610882487532389,-4305441243766195),(-21757574346970227,-10878787173485114),(0,17221764975064777),(0,21757574346970226),(0,17221764975064777)]
def boxR00LL : Box := [(9432317002704587,18864634005409174),(84890853024341283,113187804032455044),(198078657056796327,226375608064910089),(-27196967933712784,-21757574346970227),(-8610882487532389,-4305441243766195),(-21757574346970227,-10878787173485114),(0,17221764975064777),(0,10878787173485113),(0,17221764975064777)]
def boxR00LLL : Box := [(9432317002704587,18864634005409174),(84890853024341283,113187804032455044),(198078657056796327,226375608064910089),(-27196967933712784,-21757574346970227),(-8610882487532389,-4305441243766195),(-21757574346970227,-10878787173485114),(0,8610882487532388),(0,10878787173485113),(0,17221764975064777)]
def boxR00LLR : Box := [(9432317002704587,18864634005409174),(84890853024341283,113187804032455044),(198078657056796327,226375608064910089),(-27196967933712784,-21757574346970227),(-8610882487532389,-4305441243766195),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(0,10878787173485113),(0,17221764975064777)]
def ruleR00LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 3, 12, 1, 9, 6, 7, 8, 0]⟩,(.cut 0 5 true (.side 3 true) (.cut 1 5 true (.side 12 true) .terminal .terminal) .terminal)⟩] .done
def boxR00LR : Box := [(9432317002704587,18864634005409174),(84890853024341283,113187804032455044),(198078657056796327,226375608064910089),(-27196967933712784,-21757574346970227),(-8610882487532389,-4305441243766195),(-21757574346970227,-10878787173485114),(0,17221764975064777),(10878787173485113,21757574346970226),(0,17221764975064777)]
def boxR00LRL : Box := [(9432317002704587,18864634005409174),(84890853024341283,113187804032455044),(198078657056796327,226375608064910089),(-27196967933712784,-21757574346970227),(-8610882487532389,-4305441243766195),(-21757574346970227,-10878787173485114),(0,8610882487532388),(10878787173485113,21757574346970226),(0,17221764975064777)]
def ruleR00LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 12, 9, 4, 0]⟩,.terminal⟩] .done
def boxR00LRR : Box := [(9432317002704587,18864634005409174),(84890853024341283,113187804032455044),(198078657056796327,226375608064910089),(-27196967933712784,-21757574346970227),(-8610882487532389,-4305441243766195),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(10878787173485113,21757574346970226),(0,17221764975064777)]
def ruleR00LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 3, 12, 9, 6, 7, 8, 0]⟩,(.cut 0 4 true (.side 3 true) .terminal .terminal)⟩] .done
def boxR00R : Box := [(9432317002704587,18864634005409174),(84890853024341283,113187804032455044),(198078657056796327,226375608064910089),(-27196967933712784,-21757574346970227),(-8610882487532389,-4305441243766195),(-10878787173485114,0),(0,17221764975064777),(0,21757574346970226),(0,17221764975064777)]
def boxR00RL : Box := [(9432317002704587,18864634005409174),(84890853024341283,113187804032455044),(198078657056796327,226375608064910089),(-27196967933712784,-21757574346970227),(-8610882487532389,-4305441243766195),(-10878787173485114,0),(0,17221764975064777),(0,10878787173485113),(0,17221764975064777)]
def boxR00RLL : Box := [(9432317002704587,18864634005409174),(84890853024341283,113187804032455044),(198078657056796327,226375608064910089),(-27196967933712784,-21757574346970227),(-8610882487532389,-4305441243766195),(-10878787173485114,0),(0,8610882487532388),(0,10878787173485113),(0,17221764975064777)]
def ruleR00RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 5, 1, 7, 0]⟩,.terminal⟩] .done
def boxR00RLR : Box := [(9432317002704587,18864634005409174),(84890853024341283,113187804032455044),(198078657056796327,226375608064910089),(-27196967933712784,-21757574346970227),(-8610882487532389,-4305441243766195),(-10878787173485114,0),(8610882487532388,17221764975064777),(0,10878787173485113),(0,17221764975064777)]
def ruleR00RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 3, 1, 6, 4]⟩,.terminal⟩] .done
def boxR00RR : Box := [(9432317002704587,18864634005409174),(84890853024341283,113187804032455044),(198078657056796327,226375608064910089),(-27196967933712784,-21757574346970227),(-8610882487532389,-4305441243766195),(-10878787173485114,0),(0,17221764975064777),(10878787173485113,21757574346970226),(0,17221764975064777)]
def ruleR00RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 12, 9, 4, 0]⟩,.terminal⟩] .done
def boxR01 : Box := [(9432317002704587,14148475504056880),(84890853024341283,113187804032455044),(198078657056796327,226375608064910089),(-24477271140341506,-21757574346970227),(-4305441243766195,-2152720621883098),(-21757574346970227,-10878787173485114),(0,17221764975064777),(0,10878787173485113),(0,17221764975064777)]
def boxR01L : Box := [(9432317002704587,14148475504056880),(84890853024341283,113187804032455044),(198078657056796327,226375608064910089),(-24477271140341506,-21757574346970227),(-4305441243766195,-2152720621883098),(-21757574346970227,-10878787173485114),(0,8610882487532388),(0,10878787173485113),(0,17221764975064777)]
def boxR01LL : Box := [(9432317002704587,14148475504056880),(84890853024341283,113187804032455044),(198078657056796327,226375608064910089),(-24477271140341506,-21757574346970227),(-4305441243766195,-2152720621883098),(-21757574346970227,-10878787173485114),(0,8610882487532388),(0,10878787173485113),(0,8610882487532388)]
def boxR01LLL : Box := [(9432317002704587,14148475504056880),(84890853024341283,113187804032455044),(198078657056796327,212227132560853208),(-24477271140341506,-21757574346970227),(-4305441243766195,-2152720621883098),(-21757574346970227,-10878787173485114),(0,8610882487532388),(0,10878787173485113),(0,8610882487532388)]
def ruleR01LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 12, 1, 10, 0]⟩,.terminal⟩] .done
def boxR01LLR : Box := [(9432317002704587,14148475504056880),(84890853024341283,113187804032455044),(212227132560853208,226375608064910089),(-24477271140341506,-21757574346970227),(-4305441243766195,-2152720621883098),(-21757574346970227,-10878787173485114),(0,8610882487532388),(0,10878787173485113),(0,8610882487532388)]
def boxR01LR : Box := [(9432317002704587,14148475504056880),(84890853024341283,113187804032455044),(198078657056796327,226375608064910089),(-24477271140341506,-21757574346970227),(-4305441243766195,-2152720621883098),(-21757574346970227,-10878787173485114),(0,8610882487532388),(0,10878787173485113),(8610882487532388,17221764975064777)]
def boxR01LRL : Box := [(9432317002704587,14148475504056880),(84890853024341283,113187804032455044),(198078657056796327,212227132560853208),(-24477271140341506,-21757574346970227),(-4305441243766195,-2152720621883098),(-21757574346970227,-10878787173485114),(0,8610882487532388),(0,10878787173485113),(8610882487532388,17221764975064777)]
def ruleR01LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 1, 9, 10, 11]⟩,.terminal⟩] .done
def boxR01LRR : Box := [(9432317002704587,14148475504056880),(84890853024341283,113187804032455044),(212227132560853208,226375608064910089),(-24477271140341506,-21757574346970227),(-4305441243766195,-2152720621883098),(-21757574346970227,-10878787173485114),(0,8610882487532388),(0,10878787173485113),(8610882487532388,17221764975064777)]
def ruleR01LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 1, 9, 10, 0]⟩,.terminal⟩] .done
def boxR01R : Box := [(9432317002704587,14148475504056880),(84890853024341283,113187804032455044),(198078657056796327,226375608064910089),(-24477271140341506,-21757574346970227),(-4305441243766195,-2152720621883098),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(0,10878787173485113),(0,17221764975064777)]
def ruleR01R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 3, 1, 6, 7]⟩,.terminal⟩] .done
def boxR02 : Box := [(9432317002704587,14148475504056880),(84890853024341283,113187804032455044),(198078657056796327,226375608064910089),(-24477271140341506,-21757574346970227),(-4305441243766195,-2152720621883098),(-21757574346970227,-10878787173485114),(0,17221764975064777),(10878787173485113,21757574346970226),(0,17221764975064777)]
def boxR02L : Box := [(9432317002704587,14148475504056880),(84890853024341283,113187804032455044),(198078657056796327,226375608064910089),(-24477271140341506,-21757574346970227),(-4305441243766195,-2152720621883098),(-21757574346970227,-10878787173485114),(0,8610882487532388),(10878787173485113,21757574346970226),(0,17221764975064777)]
def ruleR02L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 12, 9, 4, 0]⟩,.terminal⟩] .done
def boxR02R : Box := [(9432317002704587,14148475504056880),(84890853024341283,113187804032455044),(198078657056796327,226375608064910089),(-24477271140341506,-21757574346970227),(-4305441243766195,-2152720621883098),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(10878787173485113,21757574346970226),(0,17221764975064777)]
def ruleR02R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 12, 9, 7, 0]⟩,.terminal⟩] .done
def boxR03 : Box := [(9432317002704587,14148475504056880),(84890853024341283,113187804032455044),(198078657056796327,226375608064910089),(-24477271140341506,-21757574346970227),(-4305441243766195,-2152720621883098),(-10878787173485114,0),(0,17221764975064777),(0,10878787173485113),(0,17221764975064777)]
def boxR03L : Box := [(9432317002704587,14148475504056880),(84890853024341283,113187804032455044),(198078657056796327,226375608064910089),(-24477271140341506,-21757574346970227),(-4305441243766195,-2152720621883098),(-10878787173485114,0),(0,8610882487532388),(0,10878787173485113),(0,17221764975064777)]
def ruleR03L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 5, 1, 6, 4]⟩,.terminal⟩] .done
def boxR03R : Box := [(9432317002704587,14148475504056880),(84890853024341283,113187804032455044),(198078657056796327,226375608064910089),(-24477271140341506,-21757574346970227),(-4305441243766195,-2152720621883098),(-10878787173485114,0),(8610882487532388,17221764975064777),(0,10878787173485113),(0,17221764975064777)]
def ruleR03R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 3, 12, 1, 9, 6, 7, 4, 0]⟩,(.cut 1 5 true (.side 12 true) .terminal (.cut 0 3 true (.side 7 true) .terminal .terminal))⟩] .done
def boxR04 : Box := [(56593902016227524,75458536021636699),(99039328528398163,106113566280426603),(198078657056796327,226375608064910089),(-21757574346970227,-10878787173485114),(-2152720621883098,0),(-21757574346970227,-10878787173485114),(0,2152720621883097),(0,21757574346970226),(0,17221764975064777)]
def boxR04L : Box := [(56593902016227524,75458536021636699),(99039328528398163,106113566280426603),(198078657056796327,226375608064910089),(-21757574346970227,-10878787173485114),(-2152720621883098,0),(-21757574346970227,-10878787173485114),(0,2152720621883097),(0,10878787173485113),(0,17221764975064777)]
def boxR04LL : Box := [(56593902016227524,75458536021636699),(99039328528398163,106113566280426603),(198078657056796327,226375608064910089),(-21757574346970227,-10878787173485114),(-2152720621883098,0),(-21757574346970227,-10878787173485114),(0,2152720621883097),(0,10878787173485113),(0,8610882487532388)]
def boxR04LLL : Box := [(56593902016227524,75458536021636699),(99039328528398163,106113566280426603),(198078657056796327,212227132560853208),(-21757574346970227,-10878787173485114),(-2152720621883098,0),(-21757574346970227,-10878787173485114),(0,2152720621883097),(0,10878787173485113),(0,8610882487532388)]
def ruleR04LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 1, 10]⟩,.terminal⟩] .done
def boxR04LLR : Box := [(56593902016227524,75458536021636699),(99039328528398163,106113566280426603),(212227132560853208,226375608064910089),(-21757574346970227,-10878787173485114),(-2152720621883098,0),(-21757574346970227,-10878787173485114),(0,2152720621883097),(0,10878787173485113),(0,8610882487532388)]
def ruleR04LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 12, 9, 7, 4]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩] (.branch (2,0) (.branch (0,0) .done (.branch (1,0) .done .done)) .done)
def boxR04LR : Box := [(56593902016227524,75458536021636699),(99039328528398163,106113566280426603),(198078657056796327,226375608064910089),(-21757574346970227,-10878787173485114),(-2152720621883098,0),(-21757574346970227,-10878787173485114),(0,2152720621883097),(0,10878787173485113),(8610882487532388,17221764975064777)]
def ruleR04LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 9, 10]⟩,.terminal⟩] .done
def boxR04R : Box := [(56593902016227524,75458536021636699),(99039328528398163,106113566280426603),(198078657056796327,226375608064910089),(-21757574346970227,-10878787173485114),(-2152720621883098,0),(-21757574346970227,-10878787173485114),(0,2152720621883097),(10878787173485113,21757574346970226),(0,17221764975064777)]
def ruleR04R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 12, 9, 10, 7, 4]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] (.branch (2,1) (.branch (2,3) .done .done) .done)
def boxR05 : Box := [(56593902016227524,75458536021636699),(99039328528398163,106113566280426603),(198078657056796327,226375608064910089),(-21757574346970227,-10878787173485114),(-2152720621883098,0),(-10878787173485114,0),(0,2152720621883097),(0,21757574346970226),(0,17221764975064777)]
def boxR05L : Box := [(56593902016227524,75458536021636699),(99039328528398163,106113566280426603),(198078657056796327,226375608064910089),(-21757574346970227,-10878787173485114),(-2152720621883098,0),(-10878787173485114,0),(0,2152720621883097),(0,10878787173485113),(0,17221764975064777)]
def boxR05LL : Box := [(56593902016227524,75458536021636699),(99039328528398163,106113566280426603),(198078657056796327,226375608064910089),(-21757574346970227,-10878787173485114),(-2152720621883098,0),(-10878787173485114,0),(0,2152720621883097),(0,10878787173485113),(0,8610882487532388)]
def ruleR05LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 7, 4]⟩,.terminal⟩] .done
def boxR05LR : Box := [(56593902016227524,75458536021636699),(99039328528398163,106113566280426603),(198078657056796327,226375608064910089),(-21757574346970227,-10878787173485114),(-2152720621883098,0),(-10878787173485114,0),(0,2152720621883097),(0,10878787173485113),(8610882487532388,17221764975064777)]
def ruleR05LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 9, 10]⟩,.terminal⟩] .done
def boxR05R : Box := [(56593902016227524,75458536021636699),(99039328528398163,106113566280426603),(198078657056796327,226375608064910089),(-21757574346970227,-10878787173485114),(-2152720621883098,0),(-10878787173485114,0),(0,2152720621883097),(10878787173485113,21757574346970226),(0,17221764975064777)]
def ruleR05R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 9, 10, 4]⟩,(.rotate 1 .terminal)⟩] (.branch (2,1) (.branch (2,3) .done .done) .done)
def boxR06 : Box := [(56593902016227524,75458536021636699),(99039328528398163,106113566280426603),(198078657056796327,226375608064910089),(-10878787173485114,0),(-2152720621883098,0),(-21757574346970227,-10878787173485114),(0,2152720621883097),(0,21757574346970226),(0,17221764975064777)]
def boxR06L : Box := [(56593902016227524,75458536021636699),(99039328528398163,106113566280426603),(198078657056796327,226375608064910089),(-10878787173485114,0),(-2152720621883098,0),(-21757574346970227,-10878787173485114),(0,2152720621883097),(0,10878787173485113),(0,17221764975064777)]
def boxR06LL : Box := [(56593902016227524,75458536021636699),(99039328528398163,106113566280426603),(198078657056796327,226375608064910089),(-10878787173485114,0),(-2152720621883098,0),(-21757574346970227,-10878787173485114),(0,2152720621883097),(0,10878787173485113),(0,8610882487532388)]
def boxR06LLL : Box := [(56593902016227524,75458536021636699),(99039328528398163,106113566280426603),(198078657056796327,212227132560853208),(-10878787173485114,0),(-2152720621883098,0),(-21757574346970227,-10878787173485114),(0,2152720621883097),(0,10878787173485113),(0,8610882487532388)]
def ruleR06LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 1, 10]⟩,.terminal⟩] .done
def boxR06LLR : Box := [(56593902016227524,75458536021636699),(99039328528398163,106113566280426603),(212227132560853208,226375608064910089),(-10878787173485114,0),(-2152720621883098,0),(-21757574346970227,-10878787173485114),(0,2152720621883097),(0,10878787173485113),(0,8610882487532388)]
def boxR06LR : Box := [(56593902016227524,75458536021636699),(99039328528398163,106113566280426603),(198078657056796327,226375608064910089),(-10878787173485114,0),(-2152720621883098,0),(-21757574346970227,-10878787173485114),(0,2152720621883097),(0,10878787173485113),(8610882487532388,17221764975064777)]
def ruleR06LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 9, 10]⟩,.terminal⟩] .done
def boxR06R : Box := [(56593902016227524,75458536021636699),(99039328528398163,106113566280426603),(198078657056796327,226375608064910089),(-10878787173485114,0),(-2152720621883098,0),(-21757574346970227,-10878787173485114),(0,2152720621883097),(10878787173485113,21757574346970226),(0,17221764975064777)]
def ruleR06R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 12, 9, 10, 7]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩] (.branch (2,1) (.branch (2,3) .done (.branch (2,0) .done .done)) .done)
def boxR07 : Box := [(56593902016227524,75458536021636699),(99039328528398163,106113566280426603),(198078657056796327,226375608064910089),(-10878787173485114,0),(-2152720621883098,0),(-10878787173485114,0),(0,2152720621883097),(0,21757574346970226),(0,17221764975064777)]
def boxR07L : Box := [(56593902016227524,75458536021636699),(99039328528398163,106113566280426603),(198078657056796327,226375608064910089),(-10878787173485114,0),(-2152720621883098,0),(-10878787173485114,0),(0,2152720621883097),(0,10878787173485113),(0,17221764975064777)]
def boxR07LL : Box := [(56593902016227524,75458536021636699),(99039328528398163,106113566280426603),(198078657056796327,226375608064910089),(-10878787173485114,0),(-2152720621883098,0),(-10878787173485114,0),(0,2152720621883097),(0,10878787173485113),(0,8610882487532388)]
def ruleR07LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 9, 6, 7, 10]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] (.branch (2,3) .done (.branch (2,0) (.branch (1,1) (.branch (1,0) (.branch (0,1) .done (.branch (2,1) .done .done)) .done) .done) .done))
def boxR07LR : Box := [(56593902016227524,75458536021636699),(99039328528398163,106113566280426603),(198078657056796327,226375608064910089),(-10878787173485114,0),(-2152720621883098,0),(-10878787173485114,0),(0,2152720621883097),(0,10878787173485113),(8610882487532388,17221764975064777)]
def ruleR07LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 9, 10, 11]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩] .done
def boxR07R : Box := [(56593902016227524,75458536021636699),(99039328528398163,106113566280426603),(198078657056796327,226375608064910089),(-10878787173485114,0),(-2152720621883098,0),(-10878787173485114,0),(0,2152720621883097),(10878787173485113,21757574346970226),(0,17221764975064777)]
def boxR07RL : Box := [(56593902016227524,75458536021636699),(99039328528398163,106113566280426603),(198078657056796327,226375608064910089),(-10878787173485114,0),(-2152720621883098,0),(-10878787173485114,0),(0,2152720621883097),(10878787173485113,21757574346970226),(0,8610882487532388)]
def boxR07RLL : Box := [(56593902016227524,75458536021636699),(99039328528398163,106113566280426603),(198078657056796327,212227132560853208),(-10878787173485114,0),(-2152720621883098,0),(-10878787173485114,0),(0,2152720621883097),(10878787173485113,21757574346970226),(0,8610882487532388)]
def ruleR07RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 9, 10]⟩,.terminal⟩] .done
def boxR07RLR : Box := [(56593902016227524,75458536021636699),(99039328528398163,106113566280426603),(212227132560853208,226375608064910089),(-10878787173485114,0),(-2152720621883098,0),(-10878787173485114,0),(0,2152720621883097),(10878787173485113,21757574346970226),(0,8610882487532388)]
def ruleR07RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 9, 7, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done
def boxR07RR : Box := [(56593902016227524,75458536021636699),(99039328528398163,106113566280426603),(198078657056796327,226375608064910089),(-10878787173485114,0),(-2152720621883098,0),(-10878787173485114,0),(0,2152720621883097),(10878787173485113,21757574346970226),(8610882487532388,17221764975064777)]
def ruleR07RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 9, 10]⟩,.terminal⟩] .done
private def batchRules : List (FullHigh.Rule × Box) := [(ruleR00LLR,boxR00LLR),(ruleR00LRL,boxR00LRL),(ruleR00LRR,boxR00LRR),(ruleR00RLL,boxR00RLL),(ruleR00RLR,boxR00RLR),(ruleR00RR,boxR00RR),(ruleR01LLL,boxR01LLL),(ruleR01LRL,boxR01LRL),(ruleR01LRR,boxR01LRR),(ruleR01R,boxR01R),(ruleR02L,boxR02L),(ruleR02R,boxR02R),(ruleR03L,boxR03L),(ruleR03R,boxR03R),(ruleR04LLL,boxR04LLL),(ruleR04LLR,boxR04LLR),(ruleR04LR,boxR04LR),(ruleR04R,boxR04R),(ruleR05LL,boxR05LL),(ruleR05LR,boxR05LR),(ruleR05R,boxR05R),(ruleR06LLL,boxR06LLL),(ruleR06LR,boxR06LR),(ruleR06R,boxR06R),(ruleR07LL,boxR07LL),(ruleR07LR,boxR07LR),(ruleR07RLL,boxR07RLL),(ruleR07RLR,boxR07RLR),(ruleR07RR,boxR07RR)]
private def batchLook_hybridView : List (Later.SourceId × Box) := [((151,366,0,0),boxR00),((151,398,0,0),boxR01),((151,398,1,0),boxR02),((151,398,2,0),boxR03),((151,568,0,0),boxR04),((151,568,1,0),boxR05),((151,568,2,0),boxR06),((151,568,3,0),boxR07)]
private def batchLook_native3View : List (Later.SourceId × Box) := [((151,366,0,0),boxR00LLL),((151,398,0,0),boxR01LLR),((151,568,0,0),boxR06LLR)]
private theorem batchAll : (CloudMiddle.checkRules batchRules && (CloudMiddle.checkLookupPart hybridView 151 batchLook_hybridView && CloudMiddle.checkLookupPart native3View 151 batchLook_native3View)) = true := by native_decide
private theorem batchRulesOK : CloudMiddle.checkRules batchRules = true := (Bool.and_eq_true_iff.mp batchAll).1
private theorem batchLookOK_hybridView : CloudMiddle.checkLookupPart hybridView 151 batchLook_hybridView = true := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp batchAll).2).1
private theorem batchLookOK_native3View : CloudMiddle.checkLookupPart native3View 151 batchLook_native3View = true := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp batchAll).2).2
theorem exactR00LLL : native3View.lookup (151,366,0,0) = some boxR00LLL := CloudMiddle.lookup_of_checkPart batchLookOK_native3View 0 rfl
theorem areaR00LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(151,366,0,0),boxR00LLL,exactR00LLL,hit⟩
theorem geometryR00LLR : EfficientHigh.check ruleR00LLR boxR00LLR = true := CloudMiddle.rule_of_checkRules batchRulesOK 0 rfl
theorem areaR00LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LLR boxR00LLR).symm.trans geometryR00LLR) hit)
theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LL 6 hit with left | right
  · exact areaR00LLL p w left
  · exact areaR00LLR p w right
theorem geometryR00LRL : EfficientHigh.check ruleR00LRL boxR00LRL = true := CloudMiddle.rule_of_checkRules batchRulesOK 1 rfl
theorem areaR00LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LRL boxR00LRL).symm.trans geometryR00LRL) hit)
theorem geometryR00LRR : EfficientHigh.check ruleR00LRR boxR00LRR = true := CloudMiddle.rule_of_checkRules batchRulesOK 2 rfl
theorem areaR00LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LRR boxR00LRR).symm.trans geometryR00LRR) hit)
theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LR 6 hit with left | right
  · exact areaR00LRL p w left
  · exact areaR00LRR p w right
theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 7 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right
theorem geometryR00RLL : EfficientHigh.check ruleR00RLL boxR00RLL = true := CloudMiddle.rule_of_checkRules batchRulesOK 3 rfl
theorem areaR00RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RLL boxR00RLL).symm.trans geometryR00RLL) hit)
theorem geometryR00RLR : EfficientHigh.check ruleR00RLR boxR00RLR = true := CloudMiddle.rule_of_checkRules batchRulesOK 4 rfl
theorem areaR00RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RLR boxR00RLR).symm.trans geometryR00RLR) hit)
theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00RL 6 hit with left | right
  · exact areaR00RLL p w left
  · exact areaR00RLR p w right
theorem geometryR00RR : EfficientHigh.check ruleR00RR boxR00RR = true := CloudMiddle.rule_of_checkRules batchRulesOK 5 rfl
theorem areaR00RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RR boxR00RR).symm.trans geometryR00RR) hit)
theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00R 7 hit with left | right
  · exact areaR00RL p w left
  · exact areaR00RR p w right
theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 5 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right
theorem source_R00 : hybridView.lookup (151,366,0,0) = some boxR00 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 0 rfl
theorem geometryR01LLL : EfficientHigh.check ruleR01LLL boxR01LLL = true := CloudMiddle.rule_of_checkRules batchRulesOK 6 rfl
theorem areaR01LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LLL boxR01LLL).symm.trans geometryR01LLL) hit)
theorem exactR01LLR : native3View.lookup (151,398,0,0) = some boxR01LLR := CloudMiddle.lookup_of_checkPart batchLookOK_native3View 1 rfl
theorem areaR01LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(151,398,0,0),boxR01LLR,exactR01LLR,hit⟩
theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01LL 2 hit with left | right
  · exact areaR01LLL p w left
  · exact areaR01LLR p w right
theorem geometryR01LRL : EfficientHigh.check ruleR01LRL boxR01LRL = true := CloudMiddle.rule_of_checkRules batchRulesOK 7 rfl
theorem areaR01LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LRL boxR01LRL).symm.trans geometryR01LRL) hit)
theorem geometryR01LRR : EfficientHigh.check ruleR01LRR boxR01LRR = true := CloudMiddle.rule_of_checkRules batchRulesOK 8 rfl
theorem areaR01LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LRR boxR01LRR).symm.trans geometryR01LRR) hit)
theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01LR 2 hit with left | right
  · exact areaR01LRL p w left
  · exact areaR01LRR p w right
theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 8 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right
theorem geometryR01R : EfficientHigh.check ruleR01R boxR01R = true := CloudMiddle.rule_of_checkRules batchRulesOK 9 rfl
theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01R boxR01R).symm.trans geometryR01R) hit)
theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 6 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right
theorem source_R01 : hybridView.lookup (151,398,0,0) = some boxR01 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 1 rfl
theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := CloudMiddle.rule_of_checkRules batchRulesOK 10 rfl
theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit)
theorem geometryR02R : EfficientHigh.check ruleR02R boxR02R = true := CloudMiddle.rule_of_checkRules batchRulesOK 11 rfl
theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02R boxR02R).symm.trans geometryR02R) hit)
theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 6 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right
theorem source_R02 : hybridView.lookup (151,398,1,0) = some boxR02 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 2 rfl
theorem geometryR03L : EfficientHigh.check ruleR03L boxR03L = true := CloudMiddle.rule_of_checkRules batchRulesOK 12 rfl
theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03L boxR03L).symm.trans geometryR03L) hit)
theorem geometryR03R : EfficientHigh.check ruleR03R boxR03R = true := CloudMiddle.rule_of_checkRules batchRulesOK 13 rfl
theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03R boxR03R).symm.trans geometryR03R) hit)
theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 6 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right
theorem source_R03 : hybridView.lookup (151,398,2,0) = some boxR03 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 3 rfl
theorem geometryR04LLL : EfficientHigh.check ruleR04LLL boxR04LLL = true := CloudMiddle.rule_of_checkRules batchRulesOK 14 rfl
theorem areaR04LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LLL boxR04LLL).symm.trans geometryR04LLL) hit)
theorem geometryR04LLR : EfficientHigh.check ruleR04LLR boxR04LLR = true := CloudMiddle.rule_of_checkRules batchRulesOK 15 rfl
theorem areaR04LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LLR boxR04LLR).symm.trans geometryR04LLR) hit)
theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04LL 2 hit with left | right
  · exact areaR04LLL p w left
  · exact areaR04LLR p w right
theorem geometryR04LR : EfficientHigh.check ruleR04LR boxR04LR = true := CloudMiddle.rule_of_checkRules batchRulesOK 16 rfl
theorem areaR04LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LR boxR04LR).symm.trans geometryR04LR) hit)
theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04L 8 hit with left | right
  · exact areaR04LL p w left
  · exact areaR04LR p w right
theorem geometryR04R : EfficientHigh.check ruleR04R boxR04R = true := CloudMiddle.rule_of_checkRules batchRulesOK 17 rfl
theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04R boxR04R).symm.trans geometryR04R) hit)
theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 7 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right
theorem source_R04 : hybridView.lookup (151,568,0,0) = some boxR04 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 4 rfl
theorem geometryR05LL : EfficientHigh.check ruleR05LL boxR05LL = true := CloudMiddle.rule_of_checkRules batchRulesOK 18 rfl
theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LL boxR05LL).symm.trans geometryR05LL) hit)
theorem geometryR05LR : EfficientHigh.check ruleR05LR boxR05LR = true := CloudMiddle.rule_of_checkRules batchRulesOK 19 rfl
theorem areaR05LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LR boxR05LR).symm.trans geometryR05LR) hit)
theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05L 8 hit with left | right
  · exact areaR05LL p w left
  · exact areaR05LR p w right
theorem geometryR05R : EfficientHigh.check ruleR05R boxR05R = true := CloudMiddle.rule_of_checkRules batchRulesOK 20 rfl
theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05R boxR05R).symm.trans geometryR05R) hit)
theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 7 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right
theorem source_R05 : hybridView.lookup (151,568,1,0) = some boxR05 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 5 rfl
theorem geometryR06LLL : EfficientHigh.check ruleR06LLL boxR06LLL = true := CloudMiddle.rule_of_checkRules batchRulesOK 21 rfl
theorem areaR06LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LLL boxR06LLL).symm.trans geometryR06LLL) hit)
theorem exactR06LLR : native3View.lookup (151,568,0,0) = some boxR06LLR := CloudMiddle.lookup_of_checkPart batchLookOK_native3View 2 rfl
theorem areaR06LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(151,568,0,0),boxR06LLR,exactR06LLR,hit⟩
theorem areaR06LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06LL 2 hit with left | right
  · exact areaR06LLL p w left
  · exact areaR06LLR p w right
theorem geometryR06LR : EfficientHigh.check ruleR06LR boxR06LR = true := CloudMiddle.rule_of_checkRules batchRulesOK 22 rfl
theorem areaR06LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LR boxR06LR).symm.trans geometryR06LR) hit)
theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06L 8 hit with left | right
  · exact areaR06LL p w left
  · exact areaR06LR p w right
theorem geometryR06R : EfficientHigh.check ruleR06R boxR06R = true := CloudMiddle.rule_of_checkRules batchRulesOK 23 rfl
theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06R boxR06R).symm.trans geometryR06R) hit)
theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 7 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right
theorem source_R06 : hybridView.lookup (151,568,2,0) = some boxR06 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 6 rfl
theorem geometryR07LL : EfficientHigh.check ruleR07LL boxR07LL = true := CloudMiddle.rule_of_checkRules batchRulesOK 24 rfl
theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LL boxR07LL).symm.trans geometryR07LL) hit)
theorem geometryR07LR : EfficientHigh.check ruleR07LR boxR07LR = true := CloudMiddle.rule_of_checkRules batchRulesOK 25 rfl
theorem areaR07LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LR boxR07LR).symm.trans geometryR07LR) hit)
theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07L 8 hit with left | right
  · exact areaR07LL p w left
  · exact areaR07LR p w right
theorem geometryR07RLL : EfficientHigh.check ruleR07RLL boxR07RLL = true := CloudMiddle.rule_of_checkRules batchRulesOK 26 rfl
theorem areaR07RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RLL boxR07RLL).symm.trans geometryR07RLL) hit)
theorem geometryR07RLR : EfficientHigh.check ruleR07RLR boxR07RLR = true := CloudMiddle.rule_of_checkRules batchRulesOK 27 rfl
theorem areaR07RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RLR boxR07RLR).symm.trans geometryR07RLR) hit)
theorem areaR07RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07RL 2 hit with left | right
  · exact areaR07RLL p w left
  · exact areaR07RLR p w right
theorem geometryR07RR : EfficientHigh.check ruleR07RR boxR07RR = true := CloudMiddle.rule_of_checkRules batchRulesOK 28 rfl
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
  rcases closedChildren_cover (nativeCoord p) boxR07 7 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right
theorem source_R07 : hybridView.lookup (151,568,3,0) = some boxR07 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 7 rfl
end FifthStrict.CloudMiddle.Native3P0151B000
