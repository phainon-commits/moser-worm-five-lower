import Cloud.Middle.SnapshotCoverage
import Dec03.DirectRoute
import Coverage.Historical.Snapshots.stationaryView
import Coverage.Historical.Snapshots.tailAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.LateFirstP0321B000
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(56593902016227524,75458536021636699),(212227132560853208,226375608064910089),(14148475504056880,28296951008113761),(0,5439393586742556),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-8610882487532389,0)]
def boxR00L : Box := [(56593902016227524,75458536021636699),(212227132560853208,219301370312881648),(14148475504056880,28296951008113761),(0,5439393586742556),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-8610882487532389,0)]
def ruleR00L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 1, 11, 6]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done
def boxR00R : Box := [(56593902016227524,75458536021636699),(219301370312881648,226375608064910089),(14148475504056880,28296951008113761),(0,5439393586742556),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-8610882487532389,0)]
def ruleR00R : FullHigh.Rule := .corner [⟨⟨67765438436218880,[8, 1, 5, 6, 0, 7]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨4292155601709056,[0, 7, 8, 1, 6]⟩,.terminal⟩] .done
def boxR01 : Box := [(56593902016227524,75458536021636699),(212227132560853208,226375608064910089),(14148475504056880,28296951008113761),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-8610882487532389,0)]
def boxR01L : Box := [(56593902016227524,75458536021636699),(212227132560853208,219301370312881648),(14148475504056880,28296951008113761),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-8610882487532389,0)]
def boxR01LL : Box := [(56593902016227524,75458536021636699),(212227132560853208,215764251436867428),(14148475504056880,28296951008113761),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-8610882487532389,0)]
def boxR01LLL : Box := [(56593902016227524,75458536021636699),(212227132560853208,215764251436867428),(14148475504056880,28296951008113761),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(-5439393586742557,-2719696793371279),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-8610882487532389,0)]
def ruleR01LLL : FullHigh.Rule := .corner [⟨⟨67765438436218880,[8, 1, 5, 6, 0, 7]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨4292155601709056,[0, 7, 8, 1, 6]⟩,.terminal⟩] .done
def boxR01LLR : Box := [(56593902016227524,75458536021636699),(212227132560853208,215764251436867428),(14148475504056880,28296951008113761),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-8610882487532389,0)]
def boxR01LLRL : Box := [(56593902016227524,75458536021636699),(212227132560853208,215764251436867428),(14148475504056880,28296951008113761),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]
def ruleR01LLRL : FullHigh.Rule := .corner [⟨⟨23727618672665600,[8, 1, 5, 6, 0, 7]⟩,.terminal⟩,⟨⟨37579757477230080,[0, 7, 8, 1, 6]⟩,.terminal⟩,⟨⟨10750217888032256,[0, 9, 2, 1, 6]⟩,.terminal⟩] .done
def boxR01LLRR : Box := [(56593902016227524,75458536021636699),(212227132560853208,215764251436867428),(14148475504056880,28296951008113761),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-4305441243766195,0)]
def ruleR01LLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 11, 6]⟩,.terminal⟩] (.branch (2,3) .done .done)
def boxR01LR : Box := [(56593902016227524,75458536021636699),(215764251436867428,219301370312881648),(14148475504056880,28296951008113761),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-8610882487532389,0)]
def ruleR01LR : FullHigh.Rule := .corner [⟨⟨67765438436218880,[8, 1, 5, 6, 0, 7]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨4292155601709056,[0, 7, 8, 1, 6]⟩,.terminal⟩] .done
def boxR01R : Box := [(56593902016227524,75458536021636699),(219301370312881648,226375608064910089),(14148475504056880,28296951008113761),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-8610882487532389,0)]
def ruleR01R : FullHigh.Rule := .corner [⟨⟨67765438436218880,[8, 1, 5, 6, 0, 7]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨4292155601709056,[0, 7, 8, 1, 6]⟩,.terminal⟩] .done
def boxR02 : Box := [(56593902016227524,75458536021636699),(212227132560853208,226375608064910089),(14148475504056880,28296951008113761),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-8610882487532389,0)]
def ruleR02 : FullHigh.Rule := .corner [⟨⟨34855424691460352,[8, 1, 5, 6, 0, 7]⟩,.terminal⟩,⟨⟨28500586737257216,[0, 7, 8, 1, 6]⟩,.terminal⟩,⟨⟨4319855574409216,[0, 2, 1, 11, 6]⟩,.terminal⟩,⟨⟨4381727034801152,[0, 9, 2, 1, 6]⟩,.terminal⟩] (.branch (1,0) .done .done)
def boxR03 : Box := [(61310060517579817,66026219018932111),(205152894808824767,212227132560853208),(0,14148475504056880),(2719696793371278,5439393586742556),(-3229080932824647,-2152720621883098),(-10878787173485114,-5439393586742557),(-4305441243766195,-1667508562637722),(-5439393586742557,0),(-4305441243766195,0)]
def ruleR03 : FullHigh.Rule := .corner [⟨⟨26935117801824512,[0, 2, 1, 3, 4]⟩,.terminal⟩,⟨⟨45122476236103424,[0, 2, 1, 3, 6]⟩,.terminal⟩] .done
def boxR04 : Box := [(56593902016227524,61310060517579817),(198078657056796327,212227132560853208),(0,14148475504056880),(0,1359848396685639),(-2152720621883098,-1076360310941549),(-21757574346970227,-10878787173485114),(-8378771286193356,0),(-10878787173485114,0),(-8610882487532389,0)]
def boxR04L : Box := [(56593902016227524,58951981266903670),(198078657056796327,212227132560853208),(0,14148475504056880),(0,1359848396685639),(-2152720621883098,-1076360310941549),(-21757574346970227,-10878787173485114),(-8378771286193356,0),(-10878787173485114,0),(-8610882487532389,0)]
def ruleR04L : FullHigh.Rule := .corner [⟨⟨42060854469202432,[2, 1, 3, 4, 0]⟩,.terminal⟩,⟨⟨29996739568725504,[2, 1, 4, 0]⟩,.terminal⟩] .done
def boxR04R : Box := [(58951981266903670,61310060517579817),(198078657056796327,212227132560853208),(0,14148475504056880),(0,1359848396685639),(-2152720621883098,-1076360310941549),(-21757574346970227,-10878787173485114),(-8378771286193356,0),(-10878787173485114,0),(-8610882487532389,0)]
def ruleR04R : FullHigh.Rule := .corner [⟨⟨49389478805551616,[2, 1, 3, 4, 0]⟩,.terminal⟩,⟨⟨22668115232376320,[2, 1, 4, 0]⟩,.terminal⟩] .done
def boxR05 : Box := [(56593902016227524,66026219018932111),(198078657056796327,212227132560853208),(0,28296951008113761),(0,2719696793371278),(-2152720621883098,0),(-10878787173485114,0),(-8610882487532389,0),(-10878787173485114,0),(-8610882487532389,0)]
def boxR05L : Box := [(56593902016227524,66026219018932111),(198078657056796327,212227132560853208),(0,28296951008113761),(0,2719696793371278),(-2152720621883098,-1076360310941549),(-10878787173485114,0),(-8610882487532389,0),(-10878787173485114,0),(-8610882487532389,0)]
def boxR05LL : Box := [(56593902016227524,66026219018932111),(198078657056796327,212227132560853208),(0,28296951008113761),(0,1359848396685639),(-2152720621883098,-1076360310941549),(-10878787173485114,0),(-8610882487532389,0),(-10878787173485114,0),(-8610882487532389,0)]
def boxR05LLL : Box := [(56593902016227524,61310060517579817),(198078657056796327,212227132560853208),(0,28296951008113761),(0,1359848396685639),(-2152720621883098,-1076360310941549),(-10878787173485114,0),(-8610882487532389,0),(-10878787173485114,0),(-8610882487532389,0)]
def boxR05LLLL : Box := [(56593902016227524,61310060517579817),(198078657056796327,212227132560853208),(0,14148475504056880),(0,1359848396685639),(-2152720621883098,-1076360310941549),(-10878787173485114,0),(-8610882487532389,0),(-10878787173485114,0),(-8610882487532389,0)]
def boxR05LLLLL : Box := [(56593902016227524,58951981266903670),(198078657056796327,212227132560853208),(0,14148475504056880),(0,1359848396685639),(-2152720621883098,-1076360310941549),(-10878787173485114,0),(-8610882487532389,0),(-10878787173485114,0),(-8610882487532389,0)]
def ruleR05LLLLL : FullHigh.Rule := .corner [⟨⟨42060854469202432,[2, 1, 3, 4, 0]⟩,.terminal⟩,⟨⟨29996739568725504,[2, 1, 4, 0]⟩,.terminal⟩] .done
def boxR05LLLLR : Box := [(58951981266903670,61310060517579817),(198078657056796327,212227132560853208),(0,14148475504056880),(0,1359848396685639),(-2152720621883098,-1076360310941549),(-10878787173485114,0),(-8610882487532389,0),(-10878787173485114,0),(-8610882487532389,0)]
def ruleR05LLLLR : FullHigh.Rule := .corner [⟨⟨49389478805551616,[2, 1, 3, 4, 0]⟩,.terminal⟩,⟨⟨22668115232376320,[2, 1, 4, 0]⟩,.terminal⟩] .done
def boxR05LLLR : Box := [(56593902016227524,61310060517579817),(198078657056796327,212227132560853208),(14148475504056880,28296951008113761),(0,1359848396685639),(-2152720621883098,-1076360310941549),(-10878787173485114,0),(-8610882487532389,0),(-10878787173485114,0),(-8610882487532389,0)]
def boxR05LLLRL : Box := [(56593902016227524,58951981266903670),(198078657056796327,212227132560853208),(14148475504056880,28296951008113761),(0,1359848396685639),(-2152720621883098,-1076360310941549),(-10878787173485114,0),(-8610882487532389,0),(-10878787173485114,0),(-8610882487532389,0)]
def ruleR05LLLRL : FullHigh.Rule := .corner [⟨⟨42060854469202432,[2, 1, 3, 4, 0]⟩,.terminal⟩,⟨⟨29996739568725504,[2, 1, 4, 0]⟩,.terminal⟩] .done
def boxR05LLLRR : Box := [(58951981266903670,61310060517579817),(198078657056796327,212227132560853208),(14148475504056880,28296951008113761),(0,1359848396685639),(-2152720621883098,-1076360310941549),(-10878787173485114,0),(-8610882487532389,0),(-10878787173485114,0),(-8610882487532389,0)]
def ruleR05LLLRR : FullHigh.Rule := .corner [⟨⟨49389478805551616,[2, 1, 3, 4, 0]⟩,.terminal⟩,⟨⟨22668115232376320,[2, 1, 4, 0]⟩,.terminal⟩] .done
def boxR05LLR : Box := [(61310060517579817,66026219018932111),(198078657056796327,212227132560853208),(0,28296951008113761),(0,1359848396685639),(-2152720621883098,-1076360310941549),(-10878787173485114,0),(-8610882487532389,0),(-10878787173485114,0),(-8610882487532389,0)]
def ruleR05LLR : FullHigh.Rule := .corner [⟨⟨49389478805551616,[2, 1, 3, 4, 0]⟩,.terminal⟩,⟨⟨22668115232376320,[2, 1, 4, 0]⟩,.terminal⟩] (.branch (0,1) (.branch (0,0) .done .done) .done)
def boxR05LR : Box := [(56593902016227524,66026219018932111),(198078657056796327,212227132560853208),(0,28296951008113761),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549),(-10878787173485114,0),(-8610882487532389,0),(-10878787173485114,0),(-8610882487532389,0)]
def ruleR05LR : FullHigh.Rule := .corner [⟨⟨49389478805551616,[2, 1, 3, 4, 0]⟩,.terminal⟩,⟨⟨22668115232376320,[2, 1, 4, 0]⟩,.terminal⟩] .done
def boxR05R : Box := [(56593902016227524,66026219018932111),(198078657056796327,212227132560853208),(0,28296951008113761),(0,2719696793371278),(-1076360310941549,0),(-10878787173485114,0),(-8610882487532389,0),(-10878787173485114,0),(-8610882487532389,0)]
def ruleR05R : FullHigh.Rule := .corner [⟨⟨49389478805551616,[2, 1, 3, 4, 0]⟩,.terminal⟩,⟨⟨22668115232376320,[2, 1, 4, 0]⟩,.terminal⟩] .done
def boxR06 : Box := [(57772941641565597,58951981266903670),(205152894808824767,212227132560853208),(0,7074237752028440),(5439393586742556,6799241983428195),(-3767261088295421,-3229080932824647),(-7816550555623708,-5439393586742557),(-4305441243766195,-2596708531579372),(-5439393586742557,0),(-3906134806980957,0)]
def boxR06L : Box := [(57772941641565597,58951981266903670),(205152894808824767,212227132560853208),(0,7074237752028440),(5439393586742556,6799241983428195),(-3767261088295421,-3229080932824647),(-7816550555623708,-5439393586742557),(-4305441243766195,-2596708531579372),(-5439393586742557,-2719696793371279),(-3906134806980957,0)]
def ruleR06L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 6, 12]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done
def boxR06R : Box := [(57772941641565597,58951981266903670),(205152894808824767,212227132560853208),(0,7074237752028440),(5439393586742556,6799241983428195),(-3767261088295421,-3229080932824647),(-7816550555623708,-5439393586742557),(-4305441243766195,-2596708531579372),(-2719696793371279,0),(-3906134806980957,0)]
def ruleR06R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 2, 1, 6]⟩,.terminal⟩] .done
def boxR07 : Box := [(56593902016227524,58951981266903670),(212227132560853208,226375608064910089),(0,14148475504056880),(5439393586742556,6799241983428195),(-4305441243766195,-3229080932824647),(-10878787173485114,-5439393586742557),(-4305441243766195,-892759002484788),(-5439393586742557,0),(-4305441243766195,0)]
def ruleR07 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 2, 1, 5, 6]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (1,3) .done .done) .done)
def boxR08 : Box := [(57772941641565597,58951981266903670),(205152894808824767,212227132560853208),(7074237752028440,14148475504056880),(6799241983428195,8159090380113834),(-3767261088295421,-3229080932824647),(-5439393586742557,0),(-6302200409113601,-4305441243766195),(-4344541856018996,0),(-2576902060706168,0)]
def ruleR08 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 8, 1, 11, 4, 6]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done
def boxR09 : Box := [(57772941641565597,58951981266903670),(205152894808824767,212227132560853208),(7074237752028440,14148475504056880),(6799241983428195,8159090380113834),(-4305441243766195,-3767261088295421),(-5439393586742557,0),(-8143985306963635,-4305441243766195),(-4365935035112916,0),(-2648970463383202,0)]
def boxR09L : Box := [(57772941641565597,58951981266903670),(205152894808824767,212227132560853208),(7074237752028440,14148475504056880),(6799241983428195,8159090380113834),(-4305441243766195,-3767261088295421),(-5439393586742557,-2719696793371279),(-8143985306963635,-4305441243766195),(-4365935035112916,0),(-2648970463383202,0)]
def ruleR09L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 2, 1, 11, 4, 6]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done
def boxR09R : Box := [(57772941641565597,58951981266903670),(205152894808824767,212227132560853208),(7074237752028440,14148475504056880),(6799241983428195,8159090380113834),(-4305441243766195,-3767261088295421),(-2719696793371279,0),(-8143985306963635,-4305441243766195),(-4365935035112916,0),(-2648970463383202,0)]
def ruleR09R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 11, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done
def boxR10 : Box := [(57772941641565597,58951981266903670),(198078657056796327,205152894808824767),(7074237752028440,14148475504056880),(6799241983428195,8159090380113834),(-3767261088295421,-3229080932824647),(-5439393586742557,0),(-5809572182289843,-4305441243766195),(-4344541856018996,0),(-2576902060706168,0)]
def ruleR10 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 1, 6]⟩,.terminal⟩] .done
def boxR11 : Box := [(56593902016227524,58951981266903670),(212227132560853208,226375608064910089),(0,14148475504056880),(6799241983428195,8159090380113834),(-4305441243766195,-3229080932824647),(-10878787173485114,-5439393586742557),(-4305441243766195,-1122208396300060),(-5439393586742557,0),(-4305441243766195,0)]
def ruleR11 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 2, 1, 5, 6]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩] (.branch (1,1) .done .done)
def boxR12 : Box := [(58951981266903670,61310060517579817),(205152894808824767,212227132560853208),(7074237752028440,14148475504056880),(6799241983428195,7479166181771014),(-4305441243766195,-3229080932824647),(-2719696793371279,0),(-7253594117018932,-4305441243766195),(-2719696793371279,0),(-4022708141463636,0)]
def ruleR12 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 11, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done
def boxR13 : Box := [(58951981266903670,61310060517579817),(198078657056796327,205152894808824767),(0,7074237752028440),(7479166181771014,8159090380113834),(-4305441243766195,-3767261088295421),(-2719696793371279,0),(-8610882487532389,-4305441243766195),(-679924198342820,0),(-4305441243766195,-2152720621883098)]
def boxR13L : Box := [(58951981266903670,61310060517579817),(198078657056796327,205152894808824767),(0,7074237752028440),(7479166181771014,8159090380113834),(-4305441243766195,-3767261088295421),(-2719696793371279,0),(-8610882487532389,-4305441243766195),(-679924198342820,-339962099171410),(-4305441243766195,-2152720621883098)]
def ruleR13L : FullHigh.Rule := .corner [⟨⟨42021532823045120,[2, 1, 3, 4, 12, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨30036061214882816,[0, 9, 2, 1, 4]⟩,.terminal⟩] .done
def boxR13R : Box := [(58951981266903670,61310060517579817),(198078657056796327,205152894808824767),(0,7074237752028440),(7479166181771014,8159090380113834),(-4305441243766195,-3767261088295421),(-2719696793371279,0),(-8610882487532389,-4305441243766195),(-339962099171410,0),(-4305441243766195,-2152720621883098)]
def boxR13RL : Box := [(58951981266903670,61310060517579817),(198078657056796327,205152894808824767),(0,3537118876014220),(7479166181771014,8159090380113834),(-4305441243766195,-3767261088295421),(-2719696793371279,0),(-8610882487532389,-4305441243766195),(-339962099171410,0),(-4305441243766195,-2152720621883098)]
def boxR13RLL : Box := [(58951981266903670,60131020892241743),(198078657056796327,205152894808824767),(0,3537118876014220),(7479166181771014,8159090380113834),(-4305441243766195,-3767261088295421),(-2719696793371279,0),(-8610882487532389,-4305441243766195),(-339962099171410,0),(-4305441243766195,-2152720621883098)]
def ruleR13RLL : FullHigh.Rule := .corner [⟨⟨42021532823045120,[2, 1, 3, 4, 12, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨30036061214882816,[0, 9, 2, 1, 4]⟩,.terminal⟩] .done
def boxR13RLR : Box := [(60131020892241743,61310060517579817),(198078657056796327,205152894808824767),(0,3537118876014220),(7479166181771014,8159090380113834),(-4305441243766195,-3767261088295421),(-2719696793371279,0),(-8610882487532389,-4305441243766195),(-339962099171410,0),(-4305441243766195,-2152720621883098)]
def ruleR13RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 10, 1, 3, 6, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done
def boxR13RR : Box := [(58951981266903670,61310060517579817),(198078657056796327,205152894808824767),(3537118876014220,7074237752028440),(7479166181771014,8159090380113834),(-4305441243766195,-3767261088295421),(-2719696793371279,0),(-8610882487532389,-4305441243766195),(-339962099171410,0),(-4305441243766195,-2152720621883098)]
def ruleR13RR : FullHigh.Rule := .corner [⟨⟨42021532823045120,[2, 1, 3, 4, 12, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨30036061214882816,[0, 9, 2, 1, 4]⟩,.terminal⟩] .done
def boxR14 : Box := [(57772941641565597,58951981266903670),(205152894808824767,212227132560853208),(7074237752028440,14148475504056880),(8159090380113834,9518938776799473),(-3767261088295421,-3229080932824647),(-5439393586742557,0),(-6264071853804371,-4305441243766195),(-4138970187140072,0),(-2373538957084507,0)]
def ruleR14 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 4]⟩,.terminal⟩] .done
private def batchRules : List (FullHigh.Rule × Box) := [(ruleR00L,boxR00L),(ruleR00R,boxR00R),(ruleR01LLL,boxR01LLL),(ruleR01LLRL,boxR01LLRL),(ruleR01LLRR,boxR01LLRR),(ruleR01LR,boxR01LR),(ruleR01R,boxR01R),(ruleR02,boxR02),(ruleR03,boxR03),(ruleR04L,boxR04L),(ruleR04R,boxR04R),(ruleR05LLLLL,boxR05LLLLL),(ruleR05LLLLR,boxR05LLLLR),(ruleR05LLLRL,boxR05LLLRL),(ruleR05LLLRR,boxR05LLLRR),(ruleR05LLR,boxR05LLR),(ruleR05LR,boxR05LR),(ruleR05R,boxR05R),(ruleR06L,boxR06L),(ruleR06R,boxR06R),(ruleR07,boxR07),(ruleR08,boxR08),(ruleR09L,boxR09L),(ruleR09R,boxR09R),(ruleR10,boxR10),(ruleR11,boxR11),(ruleR12,boxR12),(ruleR13L,boxR13L),(ruleR13RLL,boxR13RLL),(ruleR13RLR,boxR13RLR),(ruleR13RR,boxR13RR),(ruleR14,boxR14)]
private def batchLook_stationaryView : List (Later.SourceId × Box) := [((321,114,2,0),boxR00),((321,114,3,0),boxR01),((321,114,5,0),boxR02),((321,138,2,0),boxR03),((321,142,0,0),boxR04),((321,142,2,0),boxR05),((321,228,0,0),boxR06),((321,228,3,0),boxR07),((321,245,0,0),boxR08),((321,245,2,0),boxR09),((321,245,4,0),boxR10),((321,245,8,0),boxR11),((321,248,4,0),boxR12),((321,249,0,0),boxR13),((321,310,0,0),boxR14)]
private theorem batchAll : (CloudMiddle.checkRules batchRules && CloudMiddle.checkLookupPart stationaryView 321 batchLook_stationaryView) = true := by native_decide
private theorem batchRulesOK : CloudMiddle.checkRules batchRules = true := (Bool.and_eq_true_iff.mp batchAll).1
private theorem batchLookOK_stationaryView : CloudMiddle.checkLookupPart stationaryView 321 batchLook_stationaryView = true := (Bool.and_eq_true_iff.mp batchAll).2
theorem geometryR00L : EfficientHigh.check ruleR00L boxR00L = true := CloudMiddle.rule_of_checkRules batchRulesOK 0 rfl
theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00L boxR00L).symm.trans geometryR00L) hit
theorem geometryR00R : EfficientHigh.check ruleR00R boxR00R = true := CloudMiddle.rule_of_checkRules batchRulesOK 1 rfl
theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00R boxR00R).symm.trans geometryR00R) hit
theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00 1 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right
theorem source_R00 : stationaryView.lookup (321,114,2,0) = some boxR00 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 0 rfl
theorem geometryR01LLL : EfficientHigh.check ruleR01LLL boxR01LLL = true := CloudMiddle.rule_of_checkRules batchRulesOK 2 rfl
theorem areaR01LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LLL boxR01LLL).symm.trans geometryR01LLL) hit
theorem geometryR01LLRL : EfficientHigh.check ruleR01LLRL boxR01LLRL = true := CloudMiddle.rule_of_checkRules batchRulesOK 3 rfl
theorem areaR01LLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LLRL boxR01LLRL).symm.trans geometryR01LLRL) hit
theorem geometryR01LLRR : EfficientHigh.check ruleR01LLRR boxR01LLRR = true := CloudMiddle.rule_of_checkRules batchRulesOK 4 rfl
theorem areaR01LLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LLRR boxR01LLRR).symm.trans geometryR01LLRR) hit
theorem areaR01LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01LLR 8 hit with left | right
  · exact areaR01LLRL p w left
  · exact areaR01LLRR p w right
theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01LL 5 hit with left | right
  · exact areaR01LLL p w left
  · exact areaR01LLR p w right
theorem geometryR01LR : EfficientHigh.check ruleR01LR boxR01LR = true := CloudMiddle.rule_of_checkRules batchRulesOK 5 rfl
theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LR boxR01LR).symm.trans geometryR01LR) hit
theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 1 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right
theorem geometryR01R : EfficientHigh.check ruleR01R boxR01R = true := CloudMiddle.rule_of_checkRules batchRulesOK 6 rfl
theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01R boxR01R).symm.trans geometryR01R) hit
theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01 1 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right
theorem source_R01 : stationaryView.lookup (321,114,3,0) = some boxR01 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 1 rfl
theorem geometryR02 : EfficientHigh.check ruleR02 boxR02 = true := CloudMiddle.rule_of_checkRules batchRulesOK 7 rfl
theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02 boxR02).symm.trans geometryR02) hit
theorem source_R02 : stationaryView.lookup (321,114,5,0) = some boxR02 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 2 rfl
theorem geometryR03 : EfficientHigh.check ruleR03 boxR03 = true := CloudMiddle.rule_of_checkRules batchRulesOK 8 rfl
theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03 boxR03).symm.trans geometryR03) hit
theorem source_R03 : stationaryView.lookup (321,138,2,0) = some boxR03 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 3 rfl
theorem geometryR04L : EfficientHigh.check ruleR04L boxR04L = true := CloudMiddle.rule_of_checkRules batchRulesOK 9 rfl
theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04L boxR04L).symm.trans geometryR04L) hit
theorem geometryR04R : EfficientHigh.check ruleR04R boxR04R = true := CloudMiddle.rule_of_checkRules batchRulesOK 10 rfl
theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04R boxR04R).symm.trans geometryR04R) hit
theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04 0 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right
theorem source_R04 : stationaryView.lookup (321,142,0,0) = some boxR04 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 4 rfl
theorem geometryR05LLLLL : EfficientHigh.check ruleR05LLLLL boxR05LLLLL = true := CloudMiddle.rule_of_checkRules batchRulesOK 11 rfl
theorem areaR05LLLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LLLLL boxR05LLLLL).symm.trans geometryR05LLLLL) hit
theorem geometryR05LLLLR : EfficientHigh.check ruleR05LLLLR boxR05LLLLR = true := CloudMiddle.rule_of_checkRules batchRulesOK 12 rfl
theorem areaR05LLLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LLLLR boxR05LLLLR).symm.trans geometryR05LLLLR) hit
theorem areaR05LLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05LLLL 0 hit with left | right
  · exact areaR05LLLLL p w left
  · exact areaR05LLLLR p w right
theorem geometryR05LLLRL : EfficientHigh.check ruleR05LLLRL boxR05LLLRL = true := CloudMiddle.rule_of_checkRules batchRulesOK 13 rfl
theorem areaR05LLLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LLLRL boxR05LLLRL).symm.trans geometryR05LLLRL) hit
theorem geometryR05LLLRR : EfficientHigh.check ruleR05LLLRR boxR05LLLRR = true := CloudMiddle.rule_of_checkRules batchRulesOK 14 rfl
theorem areaR05LLLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LLLRR boxR05LLLRR).symm.trans geometryR05LLLRR) hit
theorem areaR05LLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05LLLR 0 hit with left | right
  · exact areaR05LLLRL p w left
  · exact areaR05LLLRR p w right
theorem areaR05LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05LLL 2 hit with left | right
  · exact areaR05LLLL p w left
  · exact areaR05LLLR p w right
theorem geometryR05LLR : EfficientHigh.check ruleR05LLR boxR05LLR = true := CloudMiddle.rule_of_checkRules batchRulesOK 15 rfl
theorem areaR05LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LLR boxR05LLR).symm.trans geometryR05LLR) hit
theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05LL 0 hit with left | right
  · exact areaR05LLL p w left
  · exact areaR05LLR p w right
theorem geometryR05LR : EfficientHigh.check ruleR05LR boxR05LR = true := CloudMiddle.rule_of_checkRules batchRulesOK 16 rfl
theorem areaR05LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LR boxR05LR).symm.trans geometryR05LR) hit
theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05L 3 hit with left | right
  · exact areaR05LL p w left
  · exact areaR05LR p w right
theorem geometryR05R : EfficientHigh.check ruleR05R boxR05R = true := CloudMiddle.rule_of_checkRules batchRulesOK 17 rfl
theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05R boxR05R).symm.trans geometryR05R) hit
theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05 4 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right
theorem source_R05 : stationaryView.lookup (321,142,2,0) = some boxR05 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 5 rfl
theorem geometryR06L : EfficientHigh.check ruleR06L boxR06L = true := CloudMiddle.rule_of_checkRules batchRulesOK 18 rfl
theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06L boxR06L).symm.trans geometryR06L) hit
theorem geometryR06R : EfficientHigh.check ruleR06R boxR06R = true := CloudMiddle.rule_of_checkRules batchRulesOK 19 rfl
theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06R boxR06R).symm.trans geometryR06R) hit
theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06 7 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right
theorem source_R06 : stationaryView.lookup (321,228,0,0) = some boxR06 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 6 rfl
theorem geometryR07 : EfficientHigh.check ruleR07 boxR07 = true := CloudMiddle.rule_of_checkRules batchRulesOK 20 rfl
theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07 boxR07).symm.trans geometryR07) hit
theorem source_R07 : stationaryView.lookup (321,228,3,0) = some boxR07 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 7 rfl
theorem geometryR08 : EfficientHigh.check ruleR08 boxR08 = true := CloudMiddle.rule_of_checkRules batchRulesOK 21 rfl
theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08 boxR08).symm.trans geometryR08) hit
theorem source_R08 : stationaryView.lookup (321,245,0,0) = some boxR08 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 8 rfl
theorem geometryR09L : EfficientHigh.check ruleR09L boxR09L = true := CloudMiddle.rule_of_checkRules batchRulesOK 22 rfl
theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09L boxR09L).symm.trans geometryR09L) hit
theorem geometryR09R : EfficientHigh.check ruleR09R boxR09R = true := CloudMiddle.rule_of_checkRules batchRulesOK 23 rfl
theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09R boxR09R).symm.trans geometryR09R) hit
theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09 5 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right
theorem source_R09 : stationaryView.lookup (321,245,2,0) = some boxR09 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 9 rfl
theorem geometryR10 : EfficientHigh.check ruleR10 boxR10 = true := CloudMiddle.rule_of_checkRules batchRulesOK 24 rfl
theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10 boxR10).symm.trans geometryR10) hit
theorem source_R10 : stationaryView.lookup (321,245,4,0) = some boxR10 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 10 rfl
theorem geometryR11 : EfficientHigh.check ruleR11 boxR11 = true := CloudMiddle.rule_of_checkRules batchRulesOK 25 rfl
theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11 boxR11).symm.trans geometryR11) hit
theorem source_R11 : stationaryView.lookup (321,245,8,0) = some boxR11 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 11 rfl
theorem geometryR12 : EfficientHigh.check ruleR12 boxR12 = true := CloudMiddle.rule_of_checkRules batchRulesOK 26 rfl
theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12 boxR12).symm.trans geometryR12) hit
theorem source_R12 : stationaryView.lookup (321,248,4,0) = some boxR12 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 12 rfl
theorem geometryR13L : EfficientHigh.check ruleR13L boxR13L = true := CloudMiddle.rule_of_checkRules batchRulesOK 27 rfl
theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13L boxR13L).symm.trans geometryR13L) hit
theorem geometryR13RLL : EfficientHigh.check ruleR13RLL boxR13RLL = true := CloudMiddle.rule_of_checkRules batchRulesOK 28 rfl
theorem areaR13RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RLL boxR13RLL).symm.trans geometryR13RLL) hit
theorem geometryR13RLR : EfficientHigh.check ruleR13RLR boxR13RLR = true := CloudMiddle.rule_of_checkRules batchRulesOK 29 rfl
theorem areaR13RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RLR boxR13RLR).symm.trans geometryR13RLR) hit
theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13RL 0 hit with left | right
  · exact areaR13RLL p w left
  · exact areaR13RLR p w right
theorem geometryR13RR : EfficientHigh.check ruleR13RR boxR13RR = true := CloudMiddle.rule_of_checkRules batchRulesOK 30 rfl
theorem areaR13RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RR boxR13RR).symm.trans geometryR13RR) hit
theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13R 2 hit with left | right
  · exact areaR13RL p w left
  · exact areaR13RR p w right
theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13 7 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right
theorem source_R13 : stationaryView.lookup (321,249,0,0) = some boxR13 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 13 rfl
theorem geometryR14 : EfficientHigh.check ruleR14 boxR14 = true := CloudMiddle.rule_of_checkRules batchRulesOK 31 rfl
theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14 boxR14).symm.trans geometryR14) hit
theorem source_R14 : stationaryView.lookup (321,310,0,0) = some boxR14 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 14 rfl
end FifthStrict.CloudMiddle.LateFirstP0321B000
