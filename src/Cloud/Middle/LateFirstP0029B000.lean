import Cloud.Middle.SnapshotCoverage
import Dec03.DirectRoute
import Coverage.Historical.Snapshots.stationaryView
import Coverage.Historical.Snapshots.tailAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.LateFirstP0029B000
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(0,18864634005409174),(81353734148327062,83122293586334172),(0,14148475504056880),(-16318180760227671,-10878787173485114),(833793552707612,4305441243766194),(-10878787173485114,-5439393586742557),(10763603109415485,12916323731298582),(0,5439393586742556),(-3826712926832353,0)]
def ruleR00 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 7]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done
def boxR01 : Box := [(0,18864634005409174),(81353734148327062,83122293586334172),(0,14148475504056880),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(10763603109415485,12916323731298582),(0,5439393586742556),(-4305441243766195,0)]
def boxR01L : Box := [(0,18864634005409174),(81353734148327062,83122293586334172),(0,14148475504056880),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(10763603109415485,11839963420357033),(0,5439393586742556),(-4305441243766195,0)]
def ruleR01L : FullHigh.Rule := .corner [⟨⟨34368644380065280,[4, 0, 2, 5, 10, 1]⟩,.terminal⟩,⟨⟨37688949657862656,[7, 0, 2, 5, 10, 1]⟩,.terminal⟩] .done
def boxR01R : Box := [(0,18864634005409174),(81353734148327062,83122293586334172),(0,14148475504056880),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(11839963420357033,12916323731298582),(0,5439393586742556),(-4305441243766195,0)]
def boxR01RL : Box := [(0,18864634005409174),(81353734148327062,83122293586334172),(0,14148475504056880),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(11839963420357033,12378143575827807),(0,5439393586742556),(-4305441243766195,0)]
def boxR01RLL : Box := [(0,9432317002704587),(81353734148327062,83122293586334172),(0,14148475504056880),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(11839963420357033,12378143575827807),(0,5439393586742556),(-4305441243766195,0)]
def ruleR01RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 9, 5, 10, 1, 7]⟩,(.cut 3 6 true (.side 10 true) .terminal .terminal)⟩] .done
def boxR01RLR : Box := [(9432317002704587,18864634005409174),(81353734148327062,83122293586334172),(0,14148475504056880),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(11839963420357033,12378143575827807),(0,5439393586742556),(-4305441243766195,0)]
def boxR01RLRL : Box := [(9432317002704587,18864634005409174),(81353734148327062,83122293586334172),(0,7074237752028440),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(11839963420357033,12378143575827807),(0,5439393586742556),(-4305441243766195,0)]
def ruleR01RLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 7]⟩,.terminal⟩] .done
def boxR01RLRR : Box := [(9432317002704587,18864634005409174),(81353734148327062,83122293586334172),(7074237752028440,14148475504056880),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(11839963420357033,12378143575827807),(0,5439393586742556),(-4305441243766195,0)]
def ruleR01RLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 11, 4]⟩,.terminal⟩] .done
def boxR01RR : Box := [(0,18864634005409174),(81353734148327062,83122293586334172),(0,14148475504056880),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(12378143575827807,12916323731298582),(0,5439393586742556),(-4305441243766195,0)]
def boxR01RRL : Box := [(0,9432317002704587),(81353734148327062,83122293586334172),(0,14148475504056880),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(12378143575827807,12916323731298582),(0,5439393586742556),(-4305441243766195,0)]
def ruleR01RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 9, 10, 1, 7]⟩,(.cut 3 5 true (.side 1 true) .terminal .terminal)⟩] (.branch (2,1) .done (.branch (2,3) .done .done))
def boxR01RRR : Box := [(9432317002704587,18864634005409174),(81353734148327062,83122293586334172),(0,14148475504056880),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(12378143575827807,12916323731298582),(0,5439393586742556),(-4305441243766195,0)]
def boxR01RRRL : Box := [(9432317002704587,18864634005409174),(81353734148327062,83122293586334172),(0,7074237752028440),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(12378143575827807,12916323731298582),(0,5439393586742556),(-4305441243766195,0)]
def ruleR01RRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 7, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done
def boxR01RRRR : Box := [(9432317002704587,18864634005409174),(81353734148327062,83122293586334172),(7074237752028440,14148475504056880),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(12378143575827807,12916323731298582),(0,5439393586742556),(-4305441243766195,0)]
def ruleR01RRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 11, 4]⟩,.terminal⟩] .done
def boxR02 : Box := [(0,4716158501352293),(84890853024341283,99039328528398163),(0,14148475504056880),(-16318180760227671,-13598483966856393),(0,8610882487532388),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(0,2719696793371278),(-4305441243766195,0)]
def boxR02L : Box := [(0,4716158501352293),(84890853024341283,99039328528398163),(0,14148475504056880),(-16318180760227671,-13598483966856393),(0,8610882487532388),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(0,2719696793371278),(-4305441243766195,-2152720621883098)]
def ruleR02L : FullHigh.Rule := .corner [⟨⟨21397520530790400,[0, 2, 3, 10, 1, 11, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨42886028791601920,[0, 2, 10, 1, 11, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨7774044715535616,[0, 9, 10, 1, 4]⟩,.terminal⟩] .done
def boxR02R : Box := [(0,4716158501352293),(84890853024341283,99039328528398163),(0,14148475504056880),(-16318180760227671,-13598483966856393),(0,8610882487532388),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(0,2719696793371278),(-2152720621883098,0)]
def ruleR02R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[8, 0, 2, 5, 10, 1, 11, 4, 7]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩] (.branch (0,1) (.branch (1,0) .done (.branch (1,3) .done .done)) .done)
def boxR03 : Box := [(0,4716158501352293),(84890853024341283,99039328528398163),(0,14148475504056880),(-16318180760227671,-13598483966856393),(0,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(0,2719696793371278),(-4305441243766195,0)]
def boxR03L : Box := [(0,4716158501352293),(84890853024341283,99039328528398163),(0,14148475504056880),(-16318180760227671,-13598483966856393),(0,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(0,2719696793371278),(-4305441243766195,-2152720621883098)]
def ruleR03L : FullHigh.Rule := .corner [⟨⟨21397520530790400,[0, 2, 3, 10, 1, 11, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨42886028791601920,[0, 2, 10, 1, 11, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨7774044715535616,[0, 9, 10, 1, 4]⟩,.terminal⟩] .done
def boxR03R : Box := [(0,4716158501352293),(84890853024341283,99039328528398163),(0,14148475504056880),(-16318180760227671,-13598483966856393),(0,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(0,2719696793371278),(-2152720621883098,0)]
def ruleR03R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 10, 1, 11, 6, 4, 7, 8]⟩,(.cut 2 6 true (.side 10 true) .terminal (.cut 3 6 true (.side 0 true) .terminal .terminal))⟩] .done
def boxR04 : Box := [(0,4716158501352293),(99039328528398163,113187804032455044),(0,14148475504056880),(-16318180760227671,-13598483966856393),(0,8610882487532388),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(0,2719696793371278),(-4305441243766195,0)]
def boxR04L : Box := [(0,4716158501352293),(99039328528398163,113187804032455044),(0,14148475504056880),(-16318180760227671,-13598483966856393),(0,8610882487532388),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(0,2719696793371278),(-4305441243766195,-2152720621883098)]
def ruleR04L : FullHigh.Rule := .corner [⟨⟨21397520530790400,[0, 2, 3, 10, 1, 11, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨42886028791601920,[0, 2, 10, 1, 11, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨7774044715535616,[0, 9, 10, 1, 4]⟩,.terminal⟩] .done
def boxR04R : Box := [(0,4716158501352293),(99039328528398163,113187804032455044),(0,14148475504056880),(-16318180760227671,-13598483966856393),(0,8610882487532388),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(0,2719696793371278),(-2152720621883098,0)]
def ruleR04R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 4, 7]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩] .done
def boxR05 : Box := [(0,4716158501352293),(99039328528398163,113187804032455044),(0,14148475504056880),(-16318180760227671,-13598483966856393),(0,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(0,2719696793371278),(-4305441243766195,0)]
def boxR05L : Box := [(0,4716158501352293),(99039328528398163,113187804032455044),(0,14148475504056880),(-16318180760227671,-13598483966856393),(0,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(0,2719696793371278),(-4305441243766195,-2152720621883098)]
def ruleR05L : FullHigh.Rule := .corner [⟨⟨21397520530790400,[0, 2, 3, 10, 1, 11, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨42886028791601920,[0, 2, 10, 1, 11, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨7774044715535616,[0, 9, 10, 1, 4]⟩,.terminal⟩] .done
def boxR05R : Box := [(0,4716158501352293),(99039328528398163,113187804032455044),(0,14148475504056880),(-16318180760227671,-13598483966856393),(0,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(0,2719696793371278),(-2152720621883098,0)]
def boxR05RL : Box := [(0,4716158501352293),(99039328528398163,113187804032455044),(0,14148475504056880),(-16318180760227671,-13598483966856393),(0,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(0,1359848396685639),(-2152720621883098,0)]
def boxR05RLL : Box := [(0,2358079250676146),(99039328528398163,113187804032455044),(0,14148475504056880),(-16318180760227671,-13598483966856393),(0,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(0,1359848396685639),(-2152720621883098,0)]
def boxR05RLLL : Box := [(0,2358079250676146),(99039328528398163,113187804032455044),(0,14148475504056880),(-16318180760227671,-13598483966856393),(0,4305441243766194),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(0,1359848396685639),(-2152720621883098,0)]
def boxR05RLLLL : Box := [(0,2358079250676146),(99039328528398163,113187804032455044),(0,14148475504056880),(-16318180760227671,-13598483966856393),(0,4305441243766194),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(0,1359848396685639),(-2152720621883098,-1076360310941549)]
def ruleR05RLLLL : FullHigh.Rule := .corner [⟨⟨21397520530790400,[0, 2, 3, 10, 1, 11, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨42886028791601920,[0, 2, 10, 1, 11, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨7774044715535616,[0, 9, 10, 1, 4]⟩,.terminal⟩] .done
def boxR05RLLLR : Box := [(0,2358079250676146),(99039328528398163,113187804032455044),(0,14148475504056880),(-16318180760227671,-13598483966856393),(0,4305441243766194),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(0,1359848396685639),(-1076360310941549,0)]
def ruleR05RLLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 10, 1, 11, 6, 7]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done
def boxR05RLLR : Box := [(0,2358079250676146),(99039328528398163,113187804032455044),(0,14148475504056880),(-16318180760227671,-13598483966856393),(4305441243766194,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(0,1359848396685639),(-2152720621883098,0)]
def boxR05RLLRL : Box := [(0,2358079250676146),(99039328528398163,113187804032455044),(0,14148475504056880),(-16318180760227671,-13598483966856393),(4305441243766194,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(0,1359848396685639),(-2152720621883098,-1076360310941549)]
def ruleR05RLLRL : FullHigh.Rule := .corner [⟨⟨21397520530790400,[0, 2, 3, 10, 1, 11, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨42886028791601920,[0, 2, 10, 1, 11, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨7774044715535616,[0, 9, 10, 1, 4]⟩,.terminal⟩] .done
def boxR05RLLRR : Box := [(0,2358079250676146),(99039328528398163,113187804032455044),(0,14148475504056880),(-16318180760227671,-13598483966856393),(4305441243766194,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(0,1359848396685639),(-1076360310941549,0)]
def boxR05RLLRRL : Box := [(0,2358079250676146),(99039328528398163,113187804032455044),(0,14148475504056880),(-16318180760227671,-13598483966856393),(4305441243766194,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(0,679924198342819),(-1076360310941549,0)]
def boxR05RLLRRLL : Box := [(0,1179039625338073),(99039328528398163,113187804032455044),(0,14148475504056880),(-16318180760227671,-13598483966856393),(4305441243766194,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(0,679924198342819),(-1076360310941549,0)]
def ruleR05RLLRRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 10, 1, 11, 6, 4, 7]⟩,(.cut 1 6 true (.side 5 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩] .done
def boxR05RLLRRLR : Box := [(1179039625338073,2358079250676146),(99039328528398163,113187804032455044),(0,14148475504056880),(-16318180760227671,-13598483966856393),(4305441243766194,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(0,679924198342819),(-1076360310941549,0)]
def ruleR05RLLRRLR : FullHigh.Rule := .corner [⟨⟨21397520530790400,[0, 2, 3, 10, 1, 11, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨42886028791601920,[0, 2, 10, 1, 11, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨7774044715535616,[0, 9, 10, 1, 4]⟩,.terminal⟩] .done
def boxR05RLLRRR : Box := [(0,2358079250676146),(99039328528398163,113187804032455044),(0,14148475504056880),(-16318180760227671,-13598483966856393),(4305441243766194,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(679924198342819,1359848396685639),(-1076360310941549,0)]
def ruleR05RLLRRR : FullHigh.Rule := .corner [⟨⟨21397520530790400,[0, 2, 3, 10, 1, 11, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨42886028791601920,[0, 2, 10, 1, 11, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨7774044715535616,[0, 9, 10, 1, 4]⟩,.terminal⟩] .done
def boxR05RLR : Box := [(2358079250676146,4716158501352293),(99039328528398163,113187804032455044),(0,14148475504056880),(-16318180760227671,-13598483966856393),(0,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(0,1359848396685639),(-2152720621883098,0)]
def ruleR05RLR : FullHigh.Rule := .corner [⟨⟨21397520530790400,[0, 2, 3, 10, 1, 11, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨42886028791601920,[0, 2, 10, 1, 11, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨7774044715535616,[0, 9, 10, 1, 4]⟩,.terminal⟩] .done
def boxR05RR : Box := [(0,4716158501352293),(99039328528398163,113187804032455044),(0,14148475504056880),(-16318180760227671,-13598483966856393),(0,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(1359848396685639,2719696793371278),(-2152720621883098,0)]
def ruleR05RR : FullHigh.Rule := .corner [⟨⟨21397520530790400,[0, 2, 3, 10, 1, 11, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨42886028791601920,[0, 2, 10, 1, 11, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨7774044715535616,[0, 9, 10, 1, 4]⟩,.terminal⟩] .done
private def batchRules : List (FullHigh.Rule × Box) := [(ruleR00,boxR00),(ruleR01L,boxR01L),(ruleR01RLL,boxR01RLL),(ruleR01RLRL,boxR01RLRL),(ruleR01RLRR,boxR01RLRR),(ruleR01RRL,boxR01RRL),(ruleR01RRRL,boxR01RRRL),(ruleR01RRRR,boxR01RRRR),(ruleR02L,boxR02L),(ruleR02R,boxR02R),(ruleR03L,boxR03L),(ruleR03R,boxR03R),(ruleR04L,boxR04L),(ruleR04R,boxR04R),(ruleR05L,boxR05L),(ruleR05RLLLL,boxR05RLLLL),(ruleR05RLLLR,boxR05RLLLR),(ruleR05RLLRL,boxR05RLLRL),(ruleR05RLLRRLL,boxR05RLLRRLL),(ruleR05RLLRRLR,boxR05RLLRRLR),(ruleR05RLLRRR,boxR05RLLRRR),(ruleR05RLR,boxR05RLR),(ruleR05RR,boxR05RR)]
private def batchLook_stationaryView : List (Later.SourceId × Box) := [((29,132,2,0),boxR00),((29,132,3,0),boxR01),((29,334,2,0),boxR02),((29,334,3,0),boxR03),((29,334,4,0),boxR04),((29,334,5,0),boxR05)]
private theorem batchAll : (CloudMiddle.checkRules batchRules && CloudMiddle.checkLookupPart stationaryView 29 batchLook_stationaryView) = true := by native_decide
private theorem batchRulesOK : CloudMiddle.checkRules batchRules = true := (Bool.and_eq_true_iff.mp batchAll).1
private theorem batchLookOK_stationaryView : CloudMiddle.checkLookupPart stationaryView 29 batchLook_stationaryView = true := (Bool.and_eq_true_iff.mp batchAll).2
theorem geometryR00 : EfficientHigh.check ruleR00 boxR00 = true := CloudMiddle.rule_of_checkRules batchRulesOK 0 rfl
theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00 boxR00).symm.trans geometryR00) hit
theorem source_R00 : stationaryView.lookup (29,132,2,0) = some boxR00 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 0 rfl
theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := CloudMiddle.rule_of_checkRules batchRulesOK 1 rfl
theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit
theorem geometryR01RLL : EfficientHigh.check ruleR01RLL boxR01RLL = true := CloudMiddle.rule_of_checkRules batchRulesOK 2 rfl
theorem areaR01RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RLL boxR01RLL).symm.trans geometryR01RLL) hit
theorem geometryR01RLRL : EfficientHigh.check ruleR01RLRL boxR01RLRL = true := CloudMiddle.rule_of_checkRules batchRulesOK 3 rfl
theorem areaR01RLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RLRL boxR01RLRL).symm.trans geometryR01RLRL) hit
theorem geometryR01RLRR : EfficientHigh.check ruleR01RLRR boxR01RLRR = true := CloudMiddle.rule_of_checkRules batchRulesOK 4 rfl
theorem areaR01RLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RLRR boxR01RLRR).symm.trans geometryR01RLRR) hit
theorem areaR01RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01RLR 2 hit with left | right
  · exact areaR01RLRL p w left
  · exact areaR01RLRR p w right
theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01RL 0 hit with left | right
  · exact areaR01RLL p w left
  · exact areaR01RLR p w right
theorem geometryR01RRL : EfficientHigh.check ruleR01RRL boxR01RRL = true := CloudMiddle.rule_of_checkRules batchRulesOK 5 rfl
theorem areaR01RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRL boxR01RRL).symm.trans geometryR01RRL) hit
theorem geometryR01RRRL : EfficientHigh.check ruleR01RRRL boxR01RRRL = true := CloudMiddle.rule_of_checkRules batchRulesOK 6 rfl
theorem areaR01RRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRRL boxR01RRRL).symm.trans geometryR01RRRL) hit
theorem geometryR01RRRR : EfficientHigh.check ruleR01RRRR boxR01RRRR = true := CloudMiddle.rule_of_checkRules batchRulesOK 7 rfl
theorem areaR01RRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRRR boxR01RRRR).symm.trans geometryR01RRRR) hit
theorem areaR01RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01RRR 2 hit with left | right
  · exact areaR01RRRL p w left
  · exact areaR01RRRR p w right
theorem areaR01RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01RR 0 hit with left | right
  · exact areaR01RRL p w left
  · exact areaR01RRR p w right
theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01R 6 hit with left | right
  · exact areaR01RL p w left
  · exact areaR01RR p w right
theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01 6 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right
theorem source_R01 : stationaryView.lookup (29,132,3,0) = some boxR01 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 1 rfl
theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := CloudMiddle.rule_of_checkRules batchRulesOK 8 rfl
theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit
theorem geometryR02R : EfficientHigh.check ruleR02R boxR02R = true := CloudMiddle.rule_of_checkRules batchRulesOK 9 rfl
theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02R boxR02R).symm.trans geometryR02R) hit
theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02 8 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right
theorem source_R02 : stationaryView.lookup (29,334,2,0) = some boxR02 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 2 rfl
theorem geometryR03L : EfficientHigh.check ruleR03L boxR03L = true := CloudMiddle.rule_of_checkRules batchRulesOK 10 rfl
theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03L boxR03L).symm.trans geometryR03L) hit
theorem geometryR03R : EfficientHigh.check ruleR03R boxR03R = true := CloudMiddle.rule_of_checkRules batchRulesOK 11 rfl
theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03R boxR03R).symm.trans geometryR03R) hit
theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03 8 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right
theorem source_R03 : stationaryView.lookup (29,334,3,0) = some boxR03 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 3 rfl
theorem geometryR04L : EfficientHigh.check ruleR04L boxR04L = true := CloudMiddle.rule_of_checkRules batchRulesOK 12 rfl
theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04L boxR04L).symm.trans geometryR04L) hit
theorem geometryR04R : EfficientHigh.check ruleR04R boxR04R = true := CloudMiddle.rule_of_checkRules batchRulesOK 13 rfl
theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04R boxR04R).symm.trans geometryR04R) hit
theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04 8 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right
theorem source_R04 : stationaryView.lookup (29,334,4,0) = some boxR04 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 4 rfl
theorem geometryR05L : EfficientHigh.check ruleR05L boxR05L = true := CloudMiddle.rule_of_checkRules batchRulesOK 14 rfl
theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05L boxR05L).symm.trans geometryR05L) hit
theorem geometryR05RLLLL : EfficientHigh.check ruleR05RLLLL boxR05RLLLL = true := CloudMiddle.rule_of_checkRules batchRulesOK 15 rfl
theorem areaR05RLLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RLLLL boxR05RLLLL).symm.trans geometryR05RLLLL) hit
theorem geometryR05RLLLR : EfficientHigh.check ruleR05RLLLR boxR05RLLLR = true := CloudMiddle.rule_of_checkRules batchRulesOK 16 rfl
theorem areaR05RLLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RLLLR boxR05RLLLR).symm.trans geometryR05RLLLR) hit
theorem areaR05RLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05RLLL 8 hit with left | right
  · exact areaR05RLLLL p w left
  · exact areaR05RLLLR p w right
theorem geometryR05RLLRL : EfficientHigh.check ruleR05RLLRL boxR05RLLRL = true := CloudMiddle.rule_of_checkRules batchRulesOK 17 rfl
theorem areaR05RLLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RLLRL boxR05RLLRL).symm.trans geometryR05RLLRL) hit
theorem geometryR05RLLRRLL : EfficientHigh.check ruleR05RLLRRLL boxR05RLLRRLL = true := CloudMiddle.rule_of_checkRules batchRulesOK 18 rfl
theorem areaR05RLLRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLLRRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RLLRRLL boxR05RLLRRLL).symm.trans geometryR05RLLRRLL) hit
theorem geometryR05RLLRRLR : EfficientHigh.check ruleR05RLLRRLR boxR05RLLRRLR = true := CloudMiddle.rule_of_checkRules batchRulesOK 19 rfl
theorem areaR05RLLRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLLRRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RLLRRLR boxR05RLLRRLR).symm.trans geometryR05RLLRRLR) hit
theorem areaR05RLLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLLRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05RLLRRL 0 hit with left | right
  · exact areaR05RLLRRLL p w left
  · exact areaR05RLLRRLR p w right
theorem geometryR05RLLRRR : EfficientHigh.check ruleR05RLLRRR boxR05RLLRRR = true := CloudMiddle.rule_of_checkRules batchRulesOK 20 rfl
theorem areaR05RLLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLLRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RLLRRR boxR05RLLRRR).symm.trans geometryR05RLLRRR) hit
theorem areaR05RLLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05RLLRR 7 hit with left | right
  · exact areaR05RLLRRL p w left
  · exact areaR05RLLRRR p w right
theorem areaR05RLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05RLLR 8 hit with left | right
  · exact areaR05RLLRL p w left
  · exact areaR05RLLRR p w right
theorem areaR05RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05RLL 4 hit with left | right
  · exact areaR05RLLL p w left
  · exact areaR05RLLR p w right
theorem geometryR05RLR : EfficientHigh.check ruleR05RLR boxR05RLR = true := CloudMiddle.rule_of_checkRules batchRulesOK 21 rfl
theorem areaR05RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RLR boxR05RLR).symm.trans geometryR05RLR) hit
theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05RL 0 hit with left | right
  · exact areaR05RLL p w left
  · exact areaR05RLR p w right
theorem geometryR05RR : EfficientHigh.check ruleR05RR boxR05RR = true := CloudMiddle.rule_of_checkRules batchRulesOK 22 rfl
theorem areaR05RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RR boxR05RR).symm.trans geometryR05RR) hit
theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05R 7 hit with left | right
  · exact areaR05RL p w left
  · exact areaR05RR p w right
theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05 8 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right
theorem source_R05 : stationaryView.lookup (29,334,5,0) = some boxR05 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 5 rfl
end FifthStrict.CloudMiddle.LateFirstP0029B000
