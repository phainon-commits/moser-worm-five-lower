import Cloud.Middle.SnapshotCoverage
import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0371B004
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(70742377520284405,73100456770960552),(212227132560853208,226375608064910089),(10611356628042660,14148475504056880),(19037877553598947,20397725950284586),(-8610882487532389,-6458161865649292),(10878787173485113,16318180760227669),(-12916323731298583,-8610882487532389),(6799241983428195,8159090380113834),(0,2152720621883097)]
def boxR00L : Box := [(70742377520284405,73100456770960552),(212227132560853208,219301370312881648),(10611356628042660,14148475504056880),(19037877553598947,20397725950284586),(-8610882487532389,-6458161865649292),(10878787173485113,16318180760227669),(-12916323731298583,-8610882487532389),(6799241983428195,8159090380113834),(0,2152720621883097)]
def boxR00LL : Box := [(70742377520284405,73100456770960552),(212227132560853208,219301370312881648),(10611356628042660,14148475504056880),(19037877553598947,20397725950284586),(-8610882487532389,-6458161865649292),(10878787173485113,13598483966856391),(-12916323731298583,-8610882487532389),(6799241983428195,8159090380113834),(0,2152720621883097)]
def boxR00LLL : Box := [(70742377520284405,73100456770960552),(212227132560853208,219301370312881648),(10611356628042660,14148475504056880),(19037877553598947,20397725950284586),(-8610882487532389,-6458161865649292),(10878787173485113,13598483966856391),(-12916323731298583,-10763603109415486),(6799241983428195,8159090380113834),(0,2152720621883097)]
def ruleR00LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 8, 3, 11, 12]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩] .done
def boxR00LLR : Box := [(70742377520284405,73100456770960552),(212227132560853208,219301370312881648),(10611356628042660,14148475504056880),(19037877553598947,20397725950284586),(-8610882487532389,-6458161865649292),(10878787173485113,13598483966856391),(-10763603109415486,-8610882487532389),(6799241983428195,8159090380113834),(0,2152720621883097)]
def ruleR00LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 2, 8, 3, 11, 6, 12]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩] .done
def boxR00LR : Box := [(70742377520284405,73100456770960552),(212227132560853208,219301370312881648),(10611356628042660,14148475504056880),(19037877553598947,20397725950284586),(-8610882487532389,-6458161865649292),(13598483966856391,16318180760227669),(-12916323731298583,-8610882487532389),(6799241983428195,8159090380113834),(0,2152720621883097)]
def boxR00LRL : Box := [(70742377520284405,73100456770960552),(212227132560853208,219301370312881648),(10611356628042660,14148475504056880),(19037877553598947,20397725950284586),(-8610882487532389,-6458161865649292),(13598483966856391,16318180760227669),(-12916323731298583,-10763603109415486),(6799241983428195,8159090380113834),(0,2152720621883097)]
def ruleR00LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 2, 8, 3, 11, 12]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩] .done
def boxR00LRR : Box := [(70742377520284405,73100456770960552),(212227132560853208,219301370312881648),(10611356628042660,14148475504056880),(19037877553598947,20397725950284586),(-8610882487532389,-6458161865649292),(13598483966856391,16318180760227669),(-10763603109415486,-8610882487532389),(6799241983428195,8159090380113834),(0,2152720621883097)]
def ruleR00LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 3, 11, 6, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done
def boxR00R : Box := [(70742377520284405,73100456770960552),(219301370312881648,226375608064910089),(10611356628042660,14148475504056880),(19037877553598947,20397725950284586),(-8610882487532389,-6458161865649292),(10878787173485113,16318180760227669),(-12916323731298583,-8610882487532389),(6799241983428195,8159090380113834),(0,2152720621883097)]
def boxR00RL : Box := [(70742377520284405,73100456770960552),(219301370312881648,226375608064910089),(10611356628042660,14148475504056880),(19037877553598947,20397725950284586),(-8610882487532389,-6458161865649292),(10878787173485113,13598483966856391),(-12916323731298583,-8610882487532389),(6799241983428195,8159090380113834),(0,2152720621883097)]
def boxR00RLL : Box := [(70742377520284405,73100456770960552),(219301370312881648,226375608064910089),(10611356628042660,14148475504056880),(19037877553598947,20397725950284586),(-8610882487532389,-6458161865649292),(10878787173485113,13598483966856391),(-12916323731298583,-10763603109415486),(6799241983428195,8159090380113834),(0,2152720621883097)]
def ruleR00RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 2, 8, 3, 11, 12]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩] .done
def boxR00RLR : Box := [(70742377520284405,73100456770960552),(219301370312881648,226375608064910089),(10611356628042660,14148475504056880),(19037877553598947,20397725950284586),(-8610882487532389,-6458161865649292),(10878787173485113,13598483966856391),(-10763603109415486,-8610882487532389),(6799241983428195,8159090380113834),(0,2152720621883097)]
def boxR00RR : Box := [(70742377520284405,73100456770960552),(219301370312881648,226375608064910089),(10611356628042660,14148475504056880),(19037877553598947,20397725950284586),(-8610882487532389,-6458161865649292),(13598483966856391,16318180760227669),(-12916323731298583,-8610882487532389),(6799241983428195,8159090380113834),(0,2152720621883097)]
def boxR00RRL : Box := [(70742377520284405,73100456770960552),(219301370312881648,226375608064910089),(10611356628042660,14148475504056880),(19037877553598947,20397725950284586),(-8610882487532389,-6458161865649292),(13598483966856391,16318180760227669),(-12916323731298583,-10763603109415486),(6799241983428195,8159090380113834),(0,2152720621883097)]
def ruleR00RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 2, 8, 3, 11, 12]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩] .done
def boxR00RRR : Box := [(70742377520284405,73100456770960552),(219301370312881648,226375608064910089),(10611356628042660,14148475504056880),(19037877553598947,20397725950284586),(-8610882487532389,-6458161865649292),(13598483966856391,16318180760227669),(-10763603109415486,-8610882487532389),(6799241983428195,8159090380113834),(0,2152720621883097)]
def boxR01 : Box := [(73100456770960552,75458536021636699),(219301370312881648,226375608064910089),(10611356628042660,12379916066049770),(19037877553598947,20397725950284586),(-8610882487532389,-7534522176590841),(10878787173485113,13598483966856391),(-12916323731298583,-8610882487532389),(6799241983428195,8159090380113834),(0,1076360310941548)]
def boxR01L : Box := [(73100456770960552,75458536021636699),(219301370312881648,226375608064910089),(10611356628042660,12379916066049770),(19037877553598947,20397725950284586),(-8610882487532389,-7534522176590841),(10878787173485113,13598483966856391),(-12916323731298583,-10763603109415486),(6799241983428195,8159090380113834),(0,1076360310941548)]
def ruleR01L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 2, 8, 3, 11, 12]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩] .done
def boxR01R : Box := [(73100456770960552,75458536021636699),(219301370312881648,226375608064910089),(10611356628042660,12379916066049770),(19037877553598947,20397725950284586),(-8610882487532389,-7534522176590841),(10878787173485113,13598483966856391),(-10763603109415486,-8610882487532389),(6799241983428195,8159090380113834),(0,1076360310941548)]
def ruleR01R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 2, 8, 3, 11, 6, 12]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩] .done
def boxR02 : Box := [(70742377520284405,75458536021636699),(198078657056796327,212227132560853208),(7074237752028440,10611356628042660),(16318180760227669,21757574346970226),(-8610882487532389,0),(10878787173485113,16318180760227669),(-17221764975064777,-8610882487532389),(8159090380113834,9518938776799473),(0,2152720621883097)]
def boxR02L : Box := [(70742377520284405,75458536021636699),(198078657056796327,212227132560853208),(7074237752028440,10611356628042660),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(10878787173485113,16318180760227669),(-17221764975064777,-8610882487532389),(8159090380113834,9518938776799473),(0,2152720621883097)]
def boxR02LL : Box := [(70742377520284405,75458536021636699),(198078657056796327,212227132560853208),(7074237752028440,10611356628042660),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(10878787173485113,16318180760227669),(-17221764975064777,-12916323731298583),(8159090380113834,9518938776799473),(0,2152720621883097)]
def ruleR02LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 8, 10, 11, 4, 12]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩] .done
def boxR02LR : Box := [(70742377520284405,75458536021636699),(198078657056796327,212227132560853208),(7074237752028440,10611356628042660),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(10878787173485113,16318180760227669),(-12916323731298583,-8610882487532389),(8159090380113834,9518938776799473),(0,2152720621883097)]
def ruleR02LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 10, 11, 6, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩] .done
def boxR02R : Box := [(70742377520284405,75458536021636699),(198078657056796327,212227132560853208),(7074237752028440,10611356628042660),(16318180760227669,21757574346970226),(-4305441243766195,0),(10878787173485113,16318180760227669),(-17221764975064777,-8610882487532389),(8159090380113834,9518938776799473),(0,2152720621883097)]
def ruleR02R : FullHigh.Rule := .corner [⟨⟨52316257313585408,[2, 10, 11, 4, 12, 0]⟩,.terminal⟩,⟨⟨19741336724342528,[0, 2, 10, 3, 4]⟩,.terminal⟩] (.branch (2,1) (.branch (0,3) .done .done) .done)
def boxR03 : Box := [(70742377520284405,75458536021636699),(198078657056796327,212227132560853208),(7074237752028440,10611356628042660),(16318180760227669,21757574346970226),(-8610882487532389,0),(16318180760227669,21757574346970226),(-17221764975064777,-8610882487532389),(8159090380113834,9518938776799473),(0,2152720621883097)]
def boxR03L : Box := [(70742377520284405,75458536021636699),(198078657056796327,212227132560853208),(7074237752028440,10611356628042660),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(16318180760227669,21757574346970226),(-17221764975064777,-8610882487532389),(8159090380113834,9518938776799473),(0,2152720621883097)]
def boxR03LL : Box := [(70742377520284405,75458536021636699),(198078657056796327,212227132560853208),(7074237752028440,10611356628042660),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(16318180760227669,21757574346970226),(-17221764975064777,-12916323731298583),(8159090380113834,9518938776799473),(0,2152720621883097)]
def ruleR03LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 11, 12]⟩,.terminal⟩] .done
def boxR03LR : Box := [(70742377520284405,75458536021636699),(198078657056796327,212227132560853208),(7074237752028440,10611356628042660),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(16318180760227669,21757574346970226),(-12916323731298583,-8610882487532389),(8159090380113834,9518938776799473),(0,2152720621883097)]
def ruleR03LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 10, 11, 6]⟩,.terminal⟩] .done
def boxR03R : Box := [(70742377520284405,75458536021636699),(198078657056796327,212227132560853208),(7074237752028440,10611356628042660),(16318180760227669,21757574346970226),(-4305441243766195,0),(16318180760227669,21757574346970226),(-17221764975064777,-8610882487532389),(8159090380113834,9518938776799473),(0,2152720621883097)]
def ruleR03R : FullHigh.Rule := .corner [⟨⟨52316257313585408,[2, 10, 11, 4, 12, 0]⟩,.terminal⟩,⟨⟨19741336724342528,[0, 2, 10, 3, 4]⟩,.terminal⟩] (.branch (2,1) (.branch (0,3) .done .done) .done)
def boxR04 : Box := [(70742377520284405,75458536021636699),(212227132560853208,226375608064910089),(7074237752028440,10611356628042660),(16318180760227669,21757574346970226),(-8610882487532389,0),(10878787173485113,16318180760227669),(-17221764975064777,-8610882487532389),(8159090380113834,9518938776799473),(0,2152720621883097)]
def boxR04L : Box := [(70742377520284405,75458536021636699),(212227132560853208,226375608064910089),(7074237752028440,10611356628042660),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(10878787173485113,16318180760227669),(-17221764975064777,-8610882487532389),(8159090380113834,9518938776799473),(0,2152720621883097)]
def boxR04LL : Box := [(70742377520284405,75458536021636699),(212227132560853208,226375608064910089),(7074237752028440,10611356628042660),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(10878787173485113,16318180760227669),(-17221764975064777,-12916323731298583),(8159090380113834,9518938776799473),(0,2152720621883097)]
def ruleR04LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 8, 10, 11, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done
def boxR04LR : Box := [(70742377520284405,75458536021636699),(212227132560853208,226375608064910089),(7074237752028440,10611356628042660),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(10878787173485113,16318180760227669),(-12916323731298583,-8610882487532389),(8159090380113834,9518938776799473),(0,2152720621883097)]
def boxR04LRL : Box := [(70742377520284405,75458536021636699),(212227132560853208,219301370312881648),(7074237752028440,10611356628042660),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(10878787173485113,16318180760227669),(-12916323731298583,-8610882487532389),(8159090380113834,9518938776799473),(0,2152720621883097)]
def boxR04LRR : Box := [(70742377520284405,75458536021636699),(219301370312881648,226375608064910089),(7074237752028440,10611356628042660),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(10878787173485113,16318180760227669),(-12916323731298583,-8610882487532389),(8159090380113834,9518938776799473),(0,2152720621883097)]
def boxR04R : Box := [(70742377520284405,75458536021636699),(212227132560853208,226375608064910089),(7074237752028440,10611356628042660),(16318180760227669,21757574346970226),(-4305441243766195,0),(10878787173485113,16318180760227669),(-17221764975064777,-8610882487532389),(8159090380113834,9518938776799473),(0,2152720621883097)]
def ruleR04R : FullHigh.Rule := .corner [⟨⟨52316257313585408,[2, 10, 11, 4, 12, 0]⟩,.terminal⟩,⟨⟨19741336724342528,[0, 2, 10, 3, 4]⟩,.terminal⟩] (.branch (2,1) (.branch (0,3) .done .done) .done)
def boxR05 : Box := [(70742377520284405,75458536021636699),(212227132560853208,226375608064910089),(7074237752028440,10611356628042660),(16318180760227669,21757574346970226),(-8610882487532389,0),(16318180760227669,21757574346970226),(-17221764975064777,-8610882487532389),(8159090380113834,9518938776799473),(0,2152720621883097)]
def boxR05L : Box := [(70742377520284405,75458536021636699),(212227132560853208,226375608064910089),(7074237752028440,10611356628042660),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(16318180760227669,21757574346970226),(-17221764975064777,-8610882487532389),(8159090380113834,9518938776799473),(0,2152720621883097)]
def boxR05LL : Box := [(70742377520284405,75458536021636699),(212227132560853208,226375608064910089),(7074237752028440,10611356628042660),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(16318180760227669,21757574346970226),(-17221764975064777,-12916323731298583),(8159090380113834,9518938776799473),(0,2152720621883097)]
def ruleR05LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 8, 11, 4, 12]⟩,(.cut 1 4 true (.side 8 true) .terminal .terminal)⟩] .done
def boxR05LR : Box := [(70742377520284405,75458536021636699),(212227132560853208,226375608064910089),(7074237752028440,10611356628042660),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(16318180760227669,21757574346970226),(-12916323731298583,-8610882487532389),(8159090380113834,9518938776799473),(0,2152720621883097)]
def boxR05LRL : Box := [(70742377520284405,75458536021636699),(212227132560853208,219301370312881648),(7074237752028440,10611356628042660),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(16318180760227669,21757574346970226),(-12916323731298583,-8610882487532389),(8159090380113834,9518938776799473),(0,2152720621883097)]
def boxR05LRR : Box := [(70742377520284405,75458536021636699),(219301370312881648,226375608064910089),(7074237752028440,10611356628042660),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(16318180760227669,21757574346970226),(-12916323731298583,-8610882487532389),(8159090380113834,9518938776799473),(0,2152720621883097)]
def boxR05R : Box := [(70742377520284405,75458536021636699),(212227132560853208,226375608064910089),(7074237752028440,10611356628042660),(16318180760227669,21757574346970226),(-4305441243766195,0),(16318180760227669,21757574346970226),(-17221764975064777,-8610882487532389),(8159090380113834,9518938776799473),(0,2152720621883097)]
def ruleR05R : FullHigh.Rule := .corner [⟨⟨52316257313585408,[2, 10, 11, 4, 12, 0]⟩,.terminal⟩,⟨⟨19741336724342528,[0, 2, 10, 3, 4]⟩,.terminal⟩] (.branch (2,1) (.branch (0,3) .done .done) .done)
def boxR06 : Box := [(70742377520284405,75458536021636699),(212227132560853208,226375608064910089),(7074237752028440,10611356628042660),(16318180760227669,21757574346970226),(-8610882487532389,0),(10878787173485113,16318180760227669),(-8610882487532389,0),(8159090380113834,9518938776799473),(0,2152720621883097)]
def boxR06L : Box := [(70742377520284405,75458536021636699),(212227132560853208,226375608064910089),(7074237752028440,10611356628042660),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(10878787173485113,16318180760227669),(-8610882487532389,0),(8159090380113834,9518938776799473),(0,2152720621883097)]
def boxR06LL : Box := [(70742377520284405,75458536021636699),(212227132560853208,226375608064910089),(7074237752028440,10611356628042660),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(8159090380113834,9518938776799473),(0,2152720621883097)]
def boxR06LLL : Box := [(70742377520284405,75458536021636699),(212227132560853208,219301370312881648),(7074237752028440,10611356628042660),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(8159090380113834,9518938776799473),(0,2152720621883097)]
def boxR06LLR : Box := [(70742377520284405,75458536021636699),(219301370312881648,226375608064910089),(7074237752028440,10611356628042660),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(8159090380113834,9518938776799473),(0,2152720621883097)]
def boxR06LR : Box := [(70742377520284405,75458536021636699),(212227132560853208,226375608064910089),(7074237752028440,10611356628042660),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(10878787173485113,16318180760227669),(-4305441243766195,0),(8159090380113834,9518938776799473),(0,2152720621883097)]
def ruleR06LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 11, 5, 6]⟩,.terminal⟩] .done
def boxR06R : Box := [(70742377520284405,75458536021636699),(212227132560853208,226375608064910089),(7074237752028440,10611356628042660),(16318180760227669,21757574346970226),(-4305441243766195,0),(10878787173485113,16318180760227669),(-8610882487532389,0),(8159090380113834,9518938776799473),(0,2152720621883097)]
def ruleR06R : FullHigh.Rule := .corner [⟨⟨52316257313585408,[2, 10, 11, 4, 12, 0]⟩,.terminal⟩,⟨⟨19741336724342528,[0, 2, 10, 3, 4]⟩,.terminal⟩] (.branch (2,1) (.branch (0,3) .done .done) .done)
def boxR07 : Box := [(70742377520284405,75458536021636699),(212227132560853208,226375608064910089),(7074237752028440,10611356628042660),(16318180760227669,21757574346970226),(-8610882487532389,0),(16318180760227669,21757574346970226),(-8610882487532389,0),(8159090380113834,9518938776799473),(0,2152720621883097)]
def boxR07L : Box := [(70742377520284405,75458536021636699),(212227132560853208,226375608064910089),(7074237752028440,10611356628042660),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(16318180760227669,21757574346970226),(-8610882487532389,0),(8159090380113834,9518938776799473),(0,2152720621883097)]
def ruleR07L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 10, 11, 6, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (0,1) .done (.branch (0,0) .done (.branch (2,1) (.branch (1,0) (.branch (1,3) .done .done) .done) .done))) .done)
def boxR07R : Box := [(70742377520284405,75458536021636699),(212227132560853208,226375608064910089),(7074237752028440,10611356628042660),(16318180760227669,21757574346970226),(-4305441243766195,0),(16318180760227669,21757574346970226),(-8610882487532389,0),(8159090380113834,9518938776799473),(0,2152720621883097)]
def ruleR07R : FullHigh.Rule := .corner [⟨⟨52316257313585408,[2, 10, 11, 4, 12, 0]⟩,.terminal⟩,⟨⟨19741336724342528,[0, 2, 10, 3, 4]⟩,.terminal⟩] (.branch (2,1) (.branch (0,3) .done .done) .done)
private def batchRules : List (FullHigh.Rule × Box) := [(ruleR00LLL,boxR00LLL),(ruleR00LLR,boxR00LLR),(ruleR00LRL,boxR00LRL),(ruleR00LRR,boxR00LRR),(ruleR00RLL,boxR00RLL),(ruleR00RRL,boxR00RRL),(ruleR01L,boxR01L),(ruleR01R,boxR01R),(ruleR02LL,boxR02LL),(ruleR02LR,boxR02LR),(ruleR02R,boxR02R),(ruleR03LL,boxR03LL),(ruleR03LR,boxR03LR),(ruleR03R,boxR03R),(ruleR04LL,boxR04LL),(ruleR04R,boxR04R),(ruleR05LL,boxR05LL),(ruleR05R,boxR05R),(ruleR06LR,boxR06LR),(ruleR06R,boxR06R),(ruleR07L,boxR07L),(ruleR07R,boxR07R)]
private def batchLook_hybridView : List (Later.SourceId × Box) := [((371,859,0,0),boxR00),((371,862,0,0),boxR01),((371,1011,0,0),boxR02),((371,1011,1,0),boxR03),((371,1011,2,0),boxR04),((371,1011,3,0),boxR05),((371,1011,4,0),boxR06),((371,1011,5,0),boxR07)]
private def batchLook_native3View : List (Later.SourceId × Box) := [((371,859,0,0),boxR00RLR),((371,859,1,0),boxR00RRR),((371,1011,0,0),boxR04LRL),((371,1011,1,0),boxR04LRR),((371,1011,2,0),boxR05LRL),((371,1011,3,0),boxR05LRR),((371,1011,4,0),boxR06LLL),((371,1011,5,0),boxR06LLR)]
private theorem batchAll : (CloudMiddle.checkRules batchRules && (CloudMiddle.checkLookupPart hybridView 371 batchLook_hybridView && CloudMiddle.checkLookupPart native3View 371 batchLook_native3View)) = true := by native_decide
private theorem batchRulesOK : CloudMiddle.checkRules batchRules = true := (Bool.and_eq_true_iff.mp batchAll).1
private theorem batchLookOK_hybridView : CloudMiddle.checkLookupPart hybridView 371 batchLook_hybridView = true := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp batchAll).2).1
private theorem batchLookOK_native3View : CloudMiddle.checkLookupPart native3View 371 batchLook_native3View = true := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp batchAll).2).2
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
  rcases closedChildren_cover (nativeCoord p) boxR00LL 6 hit with left | right
  · exact areaR00LLL p w left
  · exact areaR00LLR p w right
theorem geometryR00LRL : EfficientHigh.check ruleR00LRL boxR00LRL = true := CloudMiddle.rule_of_checkRules batchRulesOK 2 rfl
theorem areaR00LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LRL boxR00LRL).symm.trans geometryR00LRL) hit)
theorem geometryR00LRR : EfficientHigh.check ruleR00LRR boxR00LRR = true := CloudMiddle.rule_of_checkRules batchRulesOK 3 rfl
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
  rcases closedChildren_cover (nativeCoord p) boxR00L 5 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right
theorem geometryR00RLL : EfficientHigh.check ruleR00RLL boxR00RLL = true := CloudMiddle.rule_of_checkRules batchRulesOK 4 rfl
theorem areaR00RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RLL boxR00RLL).symm.trans geometryR00RLL) hit)
theorem exactR00RLR : native3View.lookup (371,859,0,0) = some boxR00RLR := CloudMiddle.lookup_of_checkPart batchLookOK_native3View 0 rfl
theorem areaR00RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(371,859,0,0),boxR00RLR,exactR00RLR,hit⟩
theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00RL 6 hit with left | right
  · exact areaR00RLL p w left
  · exact areaR00RLR p w right
theorem geometryR00RRL : EfficientHigh.check ruleR00RRL boxR00RRL = true := CloudMiddle.rule_of_checkRules batchRulesOK 5 rfl
theorem areaR00RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RRL boxR00RRL).symm.trans geometryR00RRL) hit)
theorem exactR00RRR : native3View.lookup (371,859,1,0) = some boxR00RRR := CloudMiddle.lookup_of_checkPart batchLookOK_native3View 1 rfl
theorem areaR00RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(371,859,1,0),boxR00RRR,exactR00RRR,hit⟩
theorem areaR00RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00RR 6 hit with left | right
  · exact areaR00RRL p w left
  · exact areaR00RRR p w right
theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00R 5 hit with left | right
  · exact areaR00RL p w left
  · exact areaR00RR p w right
theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 1 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right
theorem source_R00 : hybridView.lookup (371,859,0,0) = some boxR00 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 0 rfl
theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := CloudMiddle.rule_of_checkRules batchRulesOK 6 rfl
theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit)
theorem geometryR01R : EfficientHigh.check ruleR01R boxR01R = true := CloudMiddle.rule_of_checkRules batchRulesOK 7 rfl
theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01R boxR01R).symm.trans geometryR01R) hit)
theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 6 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right
theorem source_R01 : hybridView.lookup (371,862,0,0) = some boxR01 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 1 rfl
theorem geometryR02LL : EfficientHigh.check ruleR02LL boxR02LL = true := CloudMiddle.rule_of_checkRules batchRulesOK 8 rfl
theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LL boxR02LL).symm.trans geometryR02LL) hit)
theorem geometryR02LR : EfficientHigh.check ruleR02LR boxR02LR = true := CloudMiddle.rule_of_checkRules batchRulesOK 9 rfl
theorem areaR02LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LR boxR02LR).symm.trans geometryR02LR) hit)
theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02L 6 hit with left | right
  · exact areaR02LL p w left
  · exact areaR02LR p w right
theorem geometryR02R : EfficientHigh.check ruleR02R boxR02R = true := CloudMiddle.rule_of_checkRules batchRulesOK 10 rfl
theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02R boxR02R).symm.trans geometryR02R) hit)
theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 4 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right
theorem source_R02 : hybridView.lookup (371,1011,0,0) = some boxR02 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 2 rfl
theorem geometryR03LL : EfficientHigh.check ruleR03LL boxR03LL = true := CloudMiddle.rule_of_checkRules batchRulesOK 11 rfl
theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LL boxR03LL).symm.trans geometryR03LL) hit)
theorem geometryR03LR : EfficientHigh.check ruleR03LR boxR03LR = true := CloudMiddle.rule_of_checkRules batchRulesOK 12 rfl
theorem areaR03LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LR boxR03LR).symm.trans geometryR03LR) hit)
theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03L 6 hit with left | right
  · exact areaR03LL p w left
  · exact areaR03LR p w right
theorem geometryR03R : EfficientHigh.check ruleR03R boxR03R = true := CloudMiddle.rule_of_checkRules batchRulesOK 13 rfl
theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03R boxR03R).symm.trans geometryR03R) hit)
theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 4 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right
theorem source_R03 : hybridView.lookup (371,1011,1,0) = some boxR03 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 3 rfl
theorem geometryR04LL : EfficientHigh.check ruleR04LL boxR04LL = true := CloudMiddle.rule_of_checkRules batchRulesOK 14 rfl
theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LL boxR04LL).symm.trans geometryR04LL) hit)
theorem exactR04LRL : native3View.lookup (371,1011,0,0) = some boxR04LRL := CloudMiddle.lookup_of_checkPart batchLookOK_native3View 2 rfl
theorem areaR04LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(371,1011,0,0),boxR04LRL,exactR04LRL,hit⟩
theorem exactR04LRR : native3View.lookup (371,1011,1,0) = some boxR04LRR := CloudMiddle.lookup_of_checkPart batchLookOK_native3View 3 rfl
theorem areaR04LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(371,1011,1,0),boxR04LRR,exactR04LRR,hit⟩
theorem areaR04LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04LR 1 hit with left | right
  · exact areaR04LRL p w left
  · exact areaR04LRR p w right
theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04L 6 hit with left | right
  · exact areaR04LL p w left
  · exact areaR04LR p w right
theorem geometryR04R : EfficientHigh.check ruleR04R boxR04R = true := CloudMiddle.rule_of_checkRules batchRulesOK 15 rfl
theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04R boxR04R).symm.trans geometryR04R) hit)
theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 4 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right
theorem source_R04 : hybridView.lookup (371,1011,2,0) = some boxR04 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 4 rfl
theorem geometryR05LL : EfficientHigh.check ruleR05LL boxR05LL = true := CloudMiddle.rule_of_checkRules batchRulesOK 16 rfl
theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LL boxR05LL).symm.trans geometryR05LL) hit)
theorem exactR05LRL : native3View.lookup (371,1011,2,0) = some boxR05LRL := CloudMiddle.lookup_of_checkPart batchLookOK_native3View 4 rfl
theorem areaR05LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(371,1011,2,0),boxR05LRL,exactR05LRL,hit⟩
theorem exactR05LRR : native3View.lookup (371,1011,3,0) = some boxR05LRR := CloudMiddle.lookup_of_checkPart batchLookOK_native3View 5 rfl
theorem areaR05LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(371,1011,3,0),boxR05LRR,exactR05LRR,hit⟩
theorem areaR05LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05LR 1 hit with left | right
  · exact areaR05LRL p w left
  · exact areaR05LRR p w right
theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05L 6 hit with left | right
  · exact areaR05LL p w left
  · exact areaR05LR p w right
theorem geometryR05R : EfficientHigh.check ruleR05R boxR05R = true := CloudMiddle.rule_of_checkRules batchRulesOK 17 rfl
theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05R boxR05R).symm.trans geometryR05R) hit)
theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 4 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right
theorem source_R05 : hybridView.lookup (371,1011,3,0) = some boxR05 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 5 rfl
theorem exactR06LLL : native3View.lookup (371,1011,4,0) = some boxR06LLL := CloudMiddle.lookup_of_checkPart batchLookOK_native3View 6 rfl
theorem areaR06LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(371,1011,4,0),boxR06LLL,exactR06LLL,hit⟩
theorem exactR06LLR : native3View.lookup (371,1011,5,0) = some boxR06LLR := CloudMiddle.lookup_of_checkPart batchLookOK_native3View 7 rfl
theorem areaR06LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(371,1011,5,0),boxR06LLR,exactR06LLR,hit⟩
theorem areaR06LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06LL 1 hit with left | right
  · exact areaR06LLL p w left
  · exact areaR06LLR p w right
theorem geometryR06LR : EfficientHigh.check ruleR06LR boxR06LR = true := CloudMiddle.rule_of_checkRules batchRulesOK 18 rfl
theorem areaR06LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LR boxR06LR).symm.trans geometryR06LR) hit)
theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06L 6 hit with left | right
  · exact areaR06LL p w left
  · exact areaR06LR p w right
theorem geometryR06R : EfficientHigh.check ruleR06R boxR06R = true := CloudMiddle.rule_of_checkRules batchRulesOK 19 rfl
theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06R boxR06R).symm.trans geometryR06R) hit)
theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 4 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right
theorem source_R06 : hybridView.lookup (371,1011,4,0) = some boxR06 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 6 rfl
theorem geometryR07L : EfficientHigh.check ruleR07L boxR07L = true := CloudMiddle.rule_of_checkRules batchRulesOK 20 rfl
theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07L boxR07L).symm.trans geometryR07L) hit)
theorem geometryR07R : EfficientHigh.check ruleR07R boxR07R = true := CloudMiddle.rule_of_checkRules batchRulesOK 21 rfl
theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07R boxR07R).symm.trans geometryR07R) hit)
theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 4 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right
theorem source_R07 : hybridView.lookup (371,1011,5,0) = some boxR07 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 7 rfl
end FifthStrict.CloudMiddle.Native3P0371B004
