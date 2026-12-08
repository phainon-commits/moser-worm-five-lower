import Cloud.Middle.SnapshotCoverage
import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0451B000
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(56593902016227524,75458536021636699),(198078657056796327,226375608064910089),(219301370312881648,222838489188895868),(0,10878787173485113),(-8610882487532389,-6458161865649292),(-21757574346970227,-10878787173485114),(-17221764975064777,0),(-10878787173485114,0),(0,2152720621883097)]
def boxR00L : Box := [(56593902016227524,75458536021636699),(198078657056796327,226375608064910089),(219301370312881648,222838489188895868),(0,10878787173485113),(-8610882487532389,-6458161865649292),(-21757574346970227,-10878787173485114),(-17221764975064777,-8610882487532389),(-10878787173485114,0),(0,2152720621883097)]
def ruleR00L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 7, 8, 2, 1, 10]⟩,(.cut 1 4 true (.side 8 true) .terminal .terminal)⟩] (.branch (1,1) .done (.branch (1,0) .done .done))
def boxR00R : Box := [(56593902016227524,75458536021636699),(198078657056796327,226375608064910089),(219301370312881648,222838489188895868),(0,10878787173485113),(-8610882487532389,-6458161865649292),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-10878787173485114,0),(0,2152720621883097)]
def ruleR00R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 2, 1, 6]⟩,.terminal⟩] .done
def boxR01 : Box := [(56593902016227524,75458536021636699),(198078657056796327,226375608064910089),(219301370312881648,222838489188895868),(10878787173485113,21757574346970226),(-8610882487532389,-6458161865649292),(-21757574346970227,-10878787173485114),(-17221764975064777,0),(-10878787173485114,0),(0,2152720621883097)]
def boxR01L : Box := [(56593902016227524,75458536021636699),(198078657056796327,226375608064910089),(219301370312881648,222838489188895868),(10878787173485113,21757574346970226),(-8610882487532389,-6458161865649292),(-21757574346970227,-10878787173485114),(-17221764975064777,-8610882487532389),(-10878787173485114,0),(0,2152720621883097)]
def ruleR01L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 7, 8, 2, 1, 3, 10]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩] (.branch (1,1) .done .done)
def boxR01R : Box := [(56593902016227524,75458536021636699),(198078657056796327,226375608064910089),(219301370312881648,222838489188895868),(10878787173485113,21757574346970226),(-8610882487532389,-6458161865649292),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-10878787173485114,0),(0,2152720621883097)]
def ruleR01R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 7, 2, 1, 6]⟩,.terminal⟩] .done
def boxR02 : Box := [(56593902016227524,75458536021636699),(198078657056796327,226375608064910089),(219301370312881648,222838489188895868),(0,10878787173485113),(-8610882487532389,-6458161865649292),(-10878787173485114,0),(-17221764975064777,0),(-10878787173485114,0),(0,2152720621883097)]
def boxR02L : Box := [(56593902016227524,75458536021636699),(198078657056796327,226375608064910089),(219301370312881648,222838489188895868),(0,10878787173485113),(-8610882487532389,-6458161865649292),(-10878787173485114,0),(-17221764975064777,-8610882487532389),(-10878787173485114,0),(0,2152720621883097)]
def ruleR02L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 8, 1, 10]⟩,.terminal⟩] .done
def boxR02R : Box := [(56593902016227524,75458536021636699),(198078657056796327,226375608064910089),(219301370312881648,222838489188895868),(0,10878787173485113),(-8610882487532389,-6458161865649292),(-10878787173485114,0),(-8610882487532389,0),(-10878787173485114,0),(0,2152720621883097)]
def boxR02RL : Box := [(56593902016227524,75458536021636699),(198078657056796327,212227132560853208),(219301370312881648,222838489188895868),(0,10878787173485113),(-8610882487532389,-6458161865649292),(-10878787173485114,0),(-8610882487532389,0),(-10878787173485114,0),(0,2152720621883097)]
def boxR02RLL : Box := [(56593902016227524,75458536021636699),(198078657056796327,212227132560853208),(219301370312881648,222838489188895868),(0,10878787173485113),(-8610882487532389,-6458161865649292),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(-10878787173485114,0),(0,2152720621883097)]
def ruleR02RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 0, 7, 2, 1, 6, 10]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩] .done
def boxR02RLR : Box := [(56593902016227524,75458536021636699),(198078657056796327,212227132560853208),(219301370312881648,222838489188895868),(0,10878787173485113),(-8610882487532389,-6458161865649292),(-5439393586742557,0),(-8610882487532389,0),(-10878787173485114,0),(0,2152720621883097)]
def ruleR02RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 0, 2, 1, 6, 10]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (0,1) .done (.branch (2,0) .done (.branch (1,3) .done (.branch (2,1) .done .done)))) .done)
def boxR02RR : Box := [(56593902016227524,75458536021636699),(212227132560853208,226375608064910089),(219301370312881648,222838489188895868),(0,10878787173485113),(-8610882487532389,-6458161865649292),(-10878787173485114,0),(-8610882487532389,0),(-10878787173485114,0),(0,2152720621883097)]
def boxR02RRL : Box := [(56593902016227524,75458536021636699),(212227132560853208,226375608064910089),(219301370312881648,222838489188895868),(0,10878787173485113),(-8610882487532389,-6458161865649292),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(-10878787173485114,0),(0,2152720621883097)]
def ruleR02RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 0, 7, 2, 1, 5, 6, 10]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (0,0) (.branch (0,3) (.branch (2,0) .done (.branch (0,1) .done .done)) .done) .done) .done)
def boxR02RRR : Box := [(56593902016227524,75458536021636699),(212227132560853208,226375608064910089),(219301370312881648,222838489188895868),(0,10878787173485113),(-8610882487532389,-6458161865649292),(-5439393586742557,0),(-8610882487532389,0),(-10878787173485114,0),(0,2152720621883097)]
def boxR03 : Box := [(56593902016227524,75458536021636699),(198078657056796327,226375608064910089),(219301370312881648,222838489188895868),(10878787173485113,21757574346970226),(-8610882487532389,-6458161865649292),(-10878787173485114,0),(-17221764975064777,0),(-10878787173485114,0),(0,2152720621883097)]
def boxR03L : Box := [(56593902016227524,75458536021636699),(198078657056796327,226375608064910089),(219301370312881648,222838489188895868),(10878787173485113,21757574346970226),(-8610882487532389,-6458161865649292),(-10878787173485114,0),(-17221764975064777,-8610882487532389),(-10878787173485114,0),(0,2152720621883097)]
def ruleR03L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 8, 1, 10]⟩,.terminal⟩] .done
def boxR03R : Box := [(56593902016227524,75458536021636699),(198078657056796327,226375608064910089),(219301370312881648,222838489188895868),(10878787173485113,21757574346970226),(-8610882487532389,-6458161865649292),(-10878787173485114,0),(-8610882487532389,0),(-10878787173485114,0),(0,2152720621883097)]
def ruleR03R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 0, 7, 8, 2, 1, 5, 6, 10]⟩,(.cut 2 6 true (.side 8 true) .terminal (.cut 1 5 true (.side 10 true) .terminal .terminal))⟩] (.branch (1,1) .done .done)
def boxR04 : Box := [(56593902016227524,75458536021636699),(198078657056796327,226375608064910089),(219301370312881648,222838489188895868),(0,10878787173485113),(-6458161865649292,-4305441243766195),(-21757574346970227,-10878787173485114),(-17221764975064777,0),(-10878787173485114,0),(2152720621883097,4305441243766194)]
def boxR04L : Box := [(56593902016227524,75458536021636699),(198078657056796327,226375608064910089),(219301370312881648,222838489188895868),(0,10878787173485113),(-6458161865649292,-4305441243766195),(-21757574346970227,-10878787173485114),(-17221764975064777,-8610882487532389),(-10878787173485114,0),(2152720621883097,4305441243766194)]
def ruleR04L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 0, 8, 1, 10]⟩,.terminal⟩] .done
def boxR04R : Box := [(56593902016227524,75458536021636699),(198078657056796327,226375608064910089),(219301370312881648,222838489188895868),(0,10878787173485113),(-6458161865649292,-4305441243766195),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-10878787173485114,0),(2152720621883097,4305441243766194)]
def ruleR04R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 0, 7, 8, 2, 1, 6, 10]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩] (.branch (1,3) .done (.branch (0,0) (.branch (1,0) .done (.branch (2,0) .done (.branch (0,3) .done .done))) .done))
def boxR05 : Box := [(56593902016227524,75458536021636699),(198078657056796327,226375608064910089),(219301370312881648,222838489188895868),(10878787173485113,21757574346970226),(-6458161865649292,-4305441243766195),(-21757574346970227,-10878787173485114),(-17221764975064777,0),(-10878787173485114,0),(2152720621883097,4305441243766194)]
def boxR05L : Box := [(56593902016227524,75458536021636699),(198078657056796327,226375608064910089),(219301370312881648,222838489188895868),(10878787173485113,21757574346970226),(-6458161865649292,-4305441243766195),(-21757574346970227,-10878787173485114),(-17221764975064777,-8610882487532389),(-10878787173485114,0),(2152720621883097,4305441243766194)]
def ruleR05L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 0, 7, 8, 2, 1, 3, 10]⟩,(.cut 3 7 true (.side 2 true) .terminal .terminal)⟩] .done
def boxR05R : Box := [(56593902016227524,75458536021636699),(198078657056796327,226375608064910089),(219301370312881648,222838489188895868),(10878787173485113,21757574346970226),(-6458161865649292,-4305441243766195),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-10878787173485114,0),(2152720621883097,4305441243766194)]
def ruleR05R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 2, 1, 6]⟩,.terminal⟩] .done
def boxR06 : Box := [(56593902016227524,75458536021636699),(198078657056796327,226375608064910089),(219301370312881648,222838489188895868),(0,10878787173485113),(-6458161865649292,-4305441243766195),(-10878787173485114,0),(-17221764975064777,0),(-10878787173485114,0),(2152720621883097,4305441243766194)]
def boxR06L : Box := [(56593902016227524,75458536021636699),(198078657056796327,226375608064910089),(219301370312881648,222838489188895868),(0,10878787173485113),(-6458161865649292,-4305441243766195),(-10878787173485114,0),(-17221764975064777,-8610882487532389),(-10878787173485114,0),(2152720621883097,4305441243766194)]
def ruleR06L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 0, 8, 1, 10]⟩,.terminal⟩] .done
def boxR06R : Box := [(56593902016227524,75458536021636699),(198078657056796327,226375608064910089),(219301370312881648,222838489188895868),(0,10878787173485113),(-6458161865649292,-4305441243766195),(-10878787173485114,0),(-8610882487532389,0),(-10878787173485114,0),(2152720621883097,4305441243766194)]
def boxR06RL : Box := [(56593902016227524,75458536021636699),(198078657056796327,212227132560853208),(219301370312881648,222838489188895868),(0,10878787173485113),(-6458161865649292,-4305441243766195),(-10878787173485114,0),(-8610882487532389,0),(-10878787173485114,0),(2152720621883097,4305441243766194)]
def boxR06RLL : Box := [(56593902016227524,75458536021636699),(198078657056796327,212227132560853208),(219301370312881648,222838489188895868),(0,10878787173485113),(-6458161865649292,-4305441243766195),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(-10878787173485114,0),(2152720621883097,4305441243766194)]
def ruleR06RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 0, 7, 8, 2, 1, 6, 10]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩] (.branch (0,0) (.branch (2,0) .done (.branch (0,3) (.branch (1,0) .done (.branch (1,3) .done .done)) .done)) .done)
def boxR06RLR : Box := [(56593902016227524,75458536021636699),(198078657056796327,212227132560853208),(219301370312881648,222838489188895868),(0,10878787173485113),(-6458161865649292,-4305441243766195),(-5439393586742557,0),(-8610882487532389,0),(-10878787173485114,0),(2152720621883097,4305441243766194)]
def boxR06RR : Box := [(56593902016227524,75458536021636699),(212227132560853208,226375608064910089),(219301370312881648,222838489188895868),(0,10878787173485113),(-6458161865649292,-4305441243766195),(-10878787173485114,0),(-8610882487532389,0),(-10878787173485114,0),(2152720621883097,4305441243766194)]
def boxR06RRL : Box := [(56593902016227524,75458536021636699),(212227132560853208,226375608064910089),(219301370312881648,222838489188895868),(0,10878787173485113),(-6458161865649292,-4305441243766195),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(-10878787173485114,0),(2152720621883097,4305441243766194)]
def boxR06RRR : Box := [(56593902016227524,75458536021636699),(212227132560853208,226375608064910089),(219301370312881648,222838489188895868),(0,10878787173485113),(-6458161865649292,-4305441243766195),(-5439393586742557,0),(-8610882487532389,0),(-10878787173485114,0),(2152720621883097,4305441243766194)]
def boxR07 : Box := [(56593902016227524,75458536021636699),(198078657056796327,226375608064910089),(219301370312881648,222838489188895868),(10878787173485113,21757574346970226),(-6458161865649292,-4305441243766195),(-10878787173485114,0),(-17221764975064777,0),(-10878787173485114,0),(2152720621883097,4305441243766194)]
def boxR07L : Box := [(56593902016227524,75458536021636699),(198078657056796327,226375608064910089),(219301370312881648,222838489188895868),(10878787173485113,21757574346970226),(-6458161865649292,-4305441243766195),(-10878787173485114,0),(-17221764975064777,-8610882487532389),(-10878787173485114,0),(2152720621883097,4305441243766194)]
def ruleR07L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 0, 8, 1, 10]⟩,.terminal⟩] .done
def boxR07R : Box := [(56593902016227524,75458536021636699),(198078657056796327,226375608064910089),(219301370312881648,222838489188895868),(10878787173485113,21757574346970226),(-6458161865649292,-4305441243766195),(-10878787173485114,0),(-8610882487532389,0),(-10878787173485114,0),(2152720621883097,4305441243766194)]
def ruleR07R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 0, 7, 2, 1, 3, 6, 10]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩] (.branch (0,3) (.branch (0,0) (.branch (2,0) .done .done) .done) .done)
def boxR08 : Box := [(56593902016227524,58951981266903670),(212227132560853208,226375608064910089),(212227132560853208,226375608064910089),(0,5439393586742556),(-4305441243766195,-2152720621883098),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-5439393586742557,0),(0,8610882487532388)]
def boxR08L : Box := [(56593902016227524,58951981266903670),(212227132560853208,226375608064910089),(212227132560853208,226375608064910089),(0,5439393586742556),(-4305441243766195,-2152720621883098),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-5439393586742557,0),(0,4305441243766194)]
def ruleR08L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 2, 1, 5, 6, 10]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (1,3) .done .done) .done)
def boxR08R : Box := [(56593902016227524,58951981266903670),(212227132560853208,226375608064910089),(212227132560853208,226375608064910089),(0,5439393586742556),(-4305441243766195,-2152720621883098),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-5439393586742557,0),(4305441243766194,8610882487532388)]
def ruleR08R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 2, 1, 9, 5, 10, 11]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] .done
def boxR09 : Box := [(56593902016227524,61310060517579817),(198078657056796327,212227132560853208),(212227132560853208,226375608064910089),(0,5439393586742556),(-2152720621883098,0),(-10878787173485114,0),(-8610882487532389,0),(-10878787173485114,0),(0,8610882487532388)]
def boxR09L : Box := [(56593902016227524,61310060517579817),(198078657056796327,212227132560853208),(212227132560853208,226375608064910089),(0,5439393586742556),(-2152720621883098,0),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(-10878787173485114,0),(0,8610882487532388)]
def boxR09LL : Box := [(56593902016227524,61310060517579817),(198078657056796327,212227132560853208),(212227132560853208,226375608064910089),(0,5439393586742556),(-2152720621883098,0),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(-10878787173485114,-5439393586742557),(0,8610882487532388)]
def boxR09LLL : Box := [(56593902016227524,61310060517579817),(198078657056796327,212227132560853208),(212227132560853208,226375608064910089),(0,5439393586742556),(-2152720621883098,0),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(-10878787173485114,-5439393586742557),(0,8610882487532388)]
def ruleR09LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 0, 7, 8, 1, 3, 4, 10]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩] .done
def boxR09LLR : Box := [(56593902016227524,61310060517579817),(198078657056796327,212227132560853208),(212227132560853208,226375608064910089),(0,5439393586742556),(-2152720621883098,0),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-10878787173485114,-5439393586742557),(0,8610882487532388)]
def ruleR09LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 0, 7, 2, 1, 3, 6, 10]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩] (.branch (2,1) (.branch (2,3) .done (.branch (2,0) .done (.branch (0,0) (.branch (1,0) .done .done) .done))) .done)
def boxR09LR : Box := [(56593902016227524,61310060517579817),(198078657056796327,212227132560853208),(212227132560853208,226375608064910089),(0,5439393586742556),(-2152720621883098,0),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(-5439393586742557,0),(0,8610882487532388)]
def boxR09LRL : Box := [(56593902016227524,61310060517579817),(198078657056796327,212227132560853208),(212227132560853208,226375608064910089),(0,5439393586742556),(-2152720621883098,0),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(0,8610882487532388)]
def ruleR09LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 1, 3, 4]⟩,.terminal⟩] .done
def boxR09LRR : Box := [(56593902016227524,61310060517579817),(198078657056796327,212227132560853208),(212227132560853208,226375608064910089),(0,5439393586742556),(-2152720621883098,0),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-5439393586742557,0),(0,8610882487532388)]
def boxR09R : Box := [(56593902016227524,61310060517579817),(198078657056796327,212227132560853208),(212227132560853208,226375608064910089),(0,5439393586742556),(-2152720621883098,0),(-5439393586742557,0),(-8610882487532389,0),(-10878787173485114,0),(0,8610882487532388)]
def boxR09RL : Box := [(56593902016227524,61310060517579817),(198078657056796327,212227132560853208),(212227132560853208,226375608064910089),(0,5439393586742556),(-2152720621883098,0),(-5439393586742557,0),(-8610882487532389,0),(-10878787173485114,-5439393586742557),(0,8610882487532388)]
def ruleR09RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4, 10]⟩,.terminal⟩] .done
def boxR09RR : Box := [(56593902016227524,61310060517579817),(198078657056796327,212227132560853208),(212227132560853208,226375608064910089),(0,5439393586742556),(-2152720621883098,0),(-5439393586742557,0),(-8610882487532389,0),(-5439393586742557,0),(0,8610882487532388)]
def boxR09RRL : Box := [(56593902016227524,61310060517579817),(198078657056796327,212227132560853208),(212227132560853208,226375608064910089),(0,5439393586742556),(-2152720621883098,0),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(0,8610882487532388)]
def ruleR09RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 1, 3, 4]⟩,.terminal⟩] .done
def boxR09RRR : Box := [(56593902016227524,61310060517579817),(198078657056796327,212227132560853208),(212227132560853208,226375608064910089),(0,5439393586742556),(-2152720621883098,0),(-5439393586742557,0),(-4305441243766195,0),(-5439393586742557,0),(0,8610882487532388)]
def ruleR09RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 1, 3, 6, 10]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] (.branch (2,1) (.branch (1,0) .done .done) .done)
def boxR10 : Box := [(56593902016227524,61310060517579817),(212227132560853208,226375608064910089),(212227132560853208,226375608064910089),(0,5439393586742556),(-2152720621883098,0),(-10878787173485114,0),(-8610882487532389,0),(-10878787173485114,0),(0,8610882487532388)]
def boxR10L : Box := [(56593902016227524,61310060517579817),(212227132560853208,226375608064910089),(212227132560853208,226375608064910089),(0,5439393586742556),(-2152720621883098,0),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(-10878787173485114,0),(0,8610882487532388)]
def boxR10LL : Box := [(56593902016227524,61310060517579817),(212227132560853208,226375608064910089),(212227132560853208,226375608064910089),(0,5439393586742556),(-2152720621883098,0),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(-10878787173485114,-5439393586742557),(0,8610882487532388)]
def ruleR10LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4, 10]⟩,.terminal⟩] .done
def boxR10LR : Box := [(56593902016227524,61310060517579817),(212227132560853208,226375608064910089),(212227132560853208,226375608064910089),(0,5439393586742556),(-2152720621883098,0),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(-5439393586742557,0),(0,8610882487532388)]
def boxR10LRL : Box := [(56593902016227524,61310060517579817),(212227132560853208,226375608064910089),(212227132560853208,226375608064910089),(0,5439393586742556),(-2152720621883098,0),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(0,8610882487532388)]
def ruleR10LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 8, 1, 3, 4, 10, 11]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩] .done
def boxR10LRR : Box := [(56593902016227524,61310060517579817),(212227132560853208,226375608064910089),(212227132560853208,226375608064910089),(0,5439393586742556),(-2152720621883098,0),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-5439393586742557,0),(0,8610882487532388)]
def ruleR10LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 2, 1, 3, 5, 4, 10, 11]⟩,(.cut 1 5 true (.side 2 true) .terminal (.cut 2 5 true (.side 11 true) .terminal .terminal))⟩] (.branch (2,1) (.branch (1,3) (.branch (2,3) .done .done) .done) .done)
def boxR10R : Box := [(56593902016227524,61310060517579817),(212227132560853208,226375608064910089),(212227132560853208,226375608064910089),(0,5439393586742556),(-2152720621883098,0),(-5439393586742557,0),(-8610882487532389,0),(-10878787173485114,0),(0,8610882487532388)]
def ruleR10R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 2, 8, 1, 3, 5, 4, 10]⟩,(.cut 1 4 true (.side 2 true) .terminal (.cut 3 6 true (.side 10 true) .terminal .terminal))⟩] (.branch (1,1) .done (.branch (2,1) (.branch (1,3) (.branch (2,0) .done .done) .done) .done))
private def batchRules : List (FullHigh.Rule × Box) := [(ruleR00L,boxR00L),(ruleR00R,boxR00R),(ruleR01L,boxR01L),(ruleR01R,boxR01R),(ruleR02L,boxR02L),(ruleR02RLL,boxR02RLL),(ruleR02RLR,boxR02RLR),(ruleR02RRL,boxR02RRL),(ruleR03L,boxR03L),(ruleR03R,boxR03R),(ruleR04L,boxR04L),(ruleR04R,boxR04R),(ruleR05L,boxR05L),(ruleR05R,boxR05R),(ruleR06L,boxR06L),(ruleR06RLL,boxR06RLL),(ruleR07L,boxR07L),(ruleR07R,boxR07R),(ruleR08L,boxR08L),(ruleR08R,boxR08R),(ruleR09LLL,boxR09LLL),(ruleR09LLR,boxR09LLR),(ruleR09LRL,boxR09LRL),(ruleR09RL,boxR09RL),(ruleR09RRL,boxR09RRL),(ruleR09RRR,boxR09RRR),(ruleR10LL,boxR10LL),(ruleR10LRL,boxR10LRL),(ruleR10LRR,boxR10LRR),(ruleR10R,boxR10R)]
private def batchLook_hybridView : List (Later.SourceId × Box) := [((451,28,0,0),boxR00),((451,28,1,0),boxR01),((451,28,2,0),boxR02),((451,28,3,0),boxR03),((451,103,0,0),boxR04),((451,103,1,0),boxR05),((451,103,2,0),boxR06),((451,103,3,0),boxR07),((451,126,0,0),boxR08),((451,155,0,0),boxR09),((451,155,1,0),boxR10)]
private def batchLook_native3View : List (Later.SourceId × Box) := [((451,28,0,0),boxR02RRR),((451,103,0,0),boxR06RLR),((451,103,1,0),boxR06RRL),((451,103,2,0),boxR06RRR),((451,155,0,0),boxR09LRR)]
private theorem batchAll : (CloudMiddle.checkRules batchRules && (CloudMiddle.checkLookupPart hybridView 451 batchLook_hybridView && CloudMiddle.checkLookupPart native3View 451 batchLook_native3View)) = true := by native_decide
private theorem batchRulesOK : CloudMiddle.checkRules batchRules = true := (Bool.and_eq_true_iff.mp batchAll).1
private theorem batchLookOK_hybridView : CloudMiddle.checkLookupPart hybridView 451 batchLook_hybridView = true := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp batchAll).2).1
private theorem batchLookOK_native3View : CloudMiddle.checkLookupPart native3View 451 batchLook_native3View = true := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp batchAll).2).2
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
theorem source_R00 : hybridView.lookup (451,28,0,0) = some boxR00 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 0 rfl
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
  rcases closedChildren_cover (nativeCoord p) boxR01 6 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right
theorem source_R01 : hybridView.lookup (451,28,1,0) = some boxR01 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 1 rfl
theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := CloudMiddle.rule_of_checkRules batchRulesOK 4 rfl
theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit)
theorem geometryR02RLL : EfficientHigh.check ruleR02RLL boxR02RLL = true := CloudMiddle.rule_of_checkRules batchRulesOK 5 rfl
theorem areaR02RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RLL boxR02RLL).symm.trans geometryR02RLL) hit)
theorem geometryR02RLR : EfficientHigh.check ruleR02RLR boxR02RLR = true := CloudMiddle.rule_of_checkRules batchRulesOK 6 rfl
theorem areaR02RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RLR boxR02RLR).symm.trans geometryR02RLR) hit)
theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02RL 5 hit with left | right
  · exact areaR02RLL p w left
  · exact areaR02RLR p w right
theorem geometryR02RRL : EfficientHigh.check ruleR02RRL boxR02RRL = true := CloudMiddle.rule_of_checkRules batchRulesOK 7 rfl
theorem areaR02RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RRL boxR02RRL).symm.trans geometryR02RRL) hit)
theorem exactR02RRR : native3View.lookup (451,28,0,0) = some boxR02RRR := CloudMiddle.lookup_of_checkPart batchLookOK_native3View 0 rfl
theorem areaR02RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(451,28,0,0),boxR02RRR,exactR02RRR,hit⟩
theorem areaR02RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02RR 5 hit with left | right
  · exact areaR02RRL p w left
  · exact areaR02RRR p w right
theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02R 1 hit with left | right
  · exact areaR02RL p w left
  · exact areaR02RR p w right
theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 6 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right
theorem source_R02 : hybridView.lookup (451,28,2,0) = some boxR02 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 2 rfl
theorem geometryR03L : EfficientHigh.check ruleR03L boxR03L = true := CloudMiddle.rule_of_checkRules batchRulesOK 8 rfl
theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03L boxR03L).symm.trans geometryR03L) hit)
theorem geometryR03R : EfficientHigh.check ruleR03R boxR03R = true := CloudMiddle.rule_of_checkRules batchRulesOK 9 rfl
theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03R boxR03R).symm.trans geometryR03R) hit)
theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 6 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right
theorem source_R03 : hybridView.lookup (451,28,3,0) = some boxR03 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 3 rfl
theorem geometryR04L : EfficientHigh.check ruleR04L boxR04L = true := CloudMiddle.rule_of_checkRules batchRulesOK 10 rfl
theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04L boxR04L).symm.trans geometryR04L) hit)
theorem geometryR04R : EfficientHigh.check ruleR04R boxR04R = true := CloudMiddle.rule_of_checkRules batchRulesOK 11 rfl
theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04R boxR04R).symm.trans geometryR04R) hit)
theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 6 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right
theorem source_R04 : hybridView.lookup (451,103,0,0) = some boxR04 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 4 rfl
theorem geometryR05L : EfficientHigh.check ruleR05L boxR05L = true := CloudMiddle.rule_of_checkRules batchRulesOK 12 rfl
theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05L boxR05L).symm.trans geometryR05L) hit)
theorem geometryR05R : EfficientHigh.check ruleR05R boxR05R = true := CloudMiddle.rule_of_checkRules batchRulesOK 13 rfl
theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05R boxR05R).symm.trans geometryR05R) hit)
theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 6 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right
theorem source_R05 : hybridView.lookup (451,103,1,0) = some boxR05 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 5 rfl
theorem geometryR06L : EfficientHigh.check ruleR06L boxR06L = true := CloudMiddle.rule_of_checkRules batchRulesOK 14 rfl
theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06L boxR06L).symm.trans geometryR06L) hit)
theorem geometryR06RLL : EfficientHigh.check ruleR06RLL boxR06RLL = true := CloudMiddle.rule_of_checkRules batchRulesOK 15 rfl
theorem areaR06RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RLL boxR06RLL).symm.trans geometryR06RLL) hit)
theorem exactR06RLR : native3View.lookup (451,103,0,0) = some boxR06RLR := CloudMiddle.lookup_of_checkPart batchLookOK_native3View 1 rfl
theorem areaR06RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(451,103,0,0),boxR06RLR,exactR06RLR,hit⟩
theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06RL 5 hit with left | right
  · exact areaR06RLL p w left
  · exact areaR06RLR p w right
theorem exactR06RRL : native3View.lookup (451,103,1,0) = some boxR06RRL := CloudMiddle.lookup_of_checkPart batchLookOK_native3View 2 rfl
theorem areaR06RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(451,103,1,0),boxR06RRL,exactR06RRL,hit⟩
theorem exactR06RRR : native3View.lookup (451,103,2,0) = some boxR06RRR := CloudMiddle.lookup_of_checkPart batchLookOK_native3View 3 rfl
theorem areaR06RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(451,103,2,0),boxR06RRR,exactR06RRR,hit⟩
theorem areaR06RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06RR 5 hit with left | right
  · exact areaR06RRL p w left
  · exact areaR06RRR p w right
theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06R 1 hit with left | right
  · exact areaR06RL p w left
  · exact areaR06RR p w right
theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 6 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right
theorem source_R06 : hybridView.lookup (451,103,2,0) = some boxR06 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 6 rfl
theorem geometryR07L : EfficientHigh.check ruleR07L boxR07L = true := CloudMiddle.rule_of_checkRules batchRulesOK 16 rfl
theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07L boxR07L).symm.trans geometryR07L) hit)
theorem geometryR07R : EfficientHigh.check ruleR07R boxR07R = true := CloudMiddle.rule_of_checkRules batchRulesOK 17 rfl
theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07R boxR07R).symm.trans geometryR07R) hit)
theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 6 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right
theorem source_R07 : hybridView.lookup (451,103,3,0) = some boxR07 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 7 rfl
theorem geometryR08L : EfficientHigh.check ruleR08L boxR08L = true := CloudMiddle.rule_of_checkRules batchRulesOK 18 rfl
theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08L boxR08L).symm.trans geometryR08L) hit)
theorem geometryR08R : EfficientHigh.check ruleR08R boxR08R = true := CloudMiddle.rule_of_checkRules batchRulesOK 19 rfl
theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08R boxR08R).symm.trans geometryR08R) hit)
theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 8 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right
theorem source_R08 : hybridView.lookup (451,126,0,0) = some boxR08 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 8 rfl
theorem geometryR09LLL : EfficientHigh.check ruleR09LLL boxR09LLL = true := CloudMiddle.rule_of_checkRules batchRulesOK 20 rfl
theorem areaR09LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LLL boxR09LLL).symm.trans geometryR09LLL) hit)
theorem geometryR09LLR : EfficientHigh.check ruleR09LLR boxR09LLR = true := CloudMiddle.rule_of_checkRules batchRulesOK 21 rfl
theorem areaR09LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LLR boxR09LLR).symm.trans geometryR09LLR) hit)
theorem areaR09LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09LL 6 hit with left | right
  · exact areaR09LLL p w left
  · exact areaR09LLR p w right
theorem geometryR09LRL : EfficientHigh.check ruleR09LRL boxR09LRL = true := CloudMiddle.rule_of_checkRules batchRulesOK 22 rfl
theorem areaR09LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LRL boxR09LRL).symm.trans geometryR09LRL) hit)
theorem exactR09LRR : native3View.lookup (451,155,0,0) = some boxR09LRR := CloudMiddle.lookup_of_checkPart batchLookOK_native3View 4 rfl
theorem areaR09LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(451,155,0,0),boxR09LRR,exactR09LRR,hit⟩
theorem areaR09LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09LR 6 hit with left | right
  · exact areaR09LRL p w left
  · exact areaR09LRR p w right
theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09L 7 hit with left | right
  · exact areaR09LL p w left
  · exact areaR09LR p w right
theorem geometryR09RL : EfficientHigh.check ruleR09RL boxR09RL = true := CloudMiddle.rule_of_checkRules batchRulesOK 23 rfl
theorem areaR09RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RL boxR09RL).symm.trans geometryR09RL) hit)
theorem geometryR09RRL : EfficientHigh.check ruleR09RRL boxR09RRL = true := CloudMiddle.rule_of_checkRules batchRulesOK 24 rfl
theorem areaR09RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RRL boxR09RRL).symm.trans geometryR09RRL) hit)
theorem geometryR09RRR : EfficientHigh.check ruleR09RRR boxR09RRR = true := CloudMiddle.rule_of_checkRules batchRulesOK 25 rfl
theorem areaR09RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RRR boxR09RRR).symm.trans geometryR09RRR) hit)
theorem areaR09RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09RR 6 hit with left | right
  · exact areaR09RRL p w left
  · exact areaR09RRR p w right
theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09R 7 hit with left | right
  · exact areaR09RL p w left
  · exact areaR09RR p w right
theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 5 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right
theorem source_R09 : hybridView.lookup (451,155,0,0) = some boxR09 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 9 rfl
theorem geometryR10LL : EfficientHigh.check ruleR10LL boxR10LL = true := CloudMiddle.rule_of_checkRules batchRulesOK 26 rfl
theorem areaR10LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LL boxR10LL).symm.trans geometryR10LL) hit)
theorem geometryR10LRL : EfficientHigh.check ruleR10LRL boxR10LRL = true := CloudMiddle.rule_of_checkRules batchRulesOK 27 rfl
theorem areaR10LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LRL boxR10LRL).symm.trans geometryR10LRL) hit)
theorem geometryR10LRR : EfficientHigh.check ruleR10LRR boxR10LRR = true := CloudMiddle.rule_of_checkRules batchRulesOK 28 rfl
theorem areaR10LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LRR boxR10LRR).symm.trans geometryR10LRR) hit)
theorem areaR10LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10LR 6 hit with left | right
  · exact areaR10LRL p w left
  · exact areaR10LRR p w right
theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10L 7 hit with left | right
  · exact areaR10LL p w left
  · exact areaR10LR p w right
theorem geometryR10R : EfficientHigh.check ruleR10R boxR10R = true := CloudMiddle.rule_of_checkRules batchRulesOK 29 rfl
theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10R boxR10R).symm.trans geometryR10R) hit)
theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 5 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right
theorem source_R10 : hybridView.lookup (451,155,1,0) = some boxR10 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 10 rfl
end FifthStrict.CloudMiddle.Native3P0451B000
