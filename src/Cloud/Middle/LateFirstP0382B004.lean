import Dec03.DirectRoute
import Coverage.Historical.Snapshots.stationaryView
import Coverage.Historical.Snapshots.tailAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.LateFirstP0382B004
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(0,9432317002704587),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(19037877553598947,21757574346970226),(8610882487532388,10763603109415485),(2719696793371278,5439393586742556),(8610882487532388,12916323731298582),(2719696793371278,5439393586742556),(0,4305441243766194)]

def boxR00L : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(19037877553598947,21757574346970226),(8610882487532388,10763603109415485),(2719696793371278,5439393586742556),(8610882487532388,12916323731298582),(2719696793371278,5439393586742556),(0,4305441243766194)]

def boxR00LL : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(19037877553598947,21757574346970226),(8610882487532388,10763603109415485),(2719696793371278,5439393586742556),(8610882487532388,12916323731298582),(2719696793371278,5439393586742556),(0,4305441243766194)]

def boxR00LLL : Box := [(0,2358079250676146),(120262041784483484,123799160660497704),(7074237752028440,10611356628042660),(19037877553598947,21757574346970226),(8610882487532388,10763603109415485),(2719696793371278,5439393586742556),(8610882487532388,12916323731298582),(2719696793371278,5439393586742556),(0,4305441243766194)]

def ruleR00LLL : FullHigh.Rule := .corner [⟨⟨57140841195047424,[7, 12, 0, 9, 8, 2, 5, 10, 1, 11, 6, 4]⟩,(.cut 0 10 true (.side 12 true) (.cut 3 10 true (.side 8 true) (.cut 3 7 true (.side 10 true) .terminal .terminal) .terminal) .terminal)⟩,⟨⟨14916752842880512,[12, 0, 9, 8, 10, 1, 11, 6, 4, 7]⟩,(.cut 0 6 true (.side 0 true) (.cut 0 2 true (.side 0 true) .terminal (.cut 2 4 true (.side 1 true) .terminal .terminal)) .terminal)⟩] .done

theorem geometryR00LLL : EfficientHigh.check ruleR00LLL boxR00LLL = true := by decide +kernel

theorem areaR00LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LLL boxR00LLL).symm.trans geometryR00LLL) hit

def boxR00LLR : Box := [(0,2358079250676146),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(19037877553598947,21757574346970226),(8610882487532388,10763603109415485),(2719696793371278,5439393586742556),(8610882487532388,12916323731298582),(2719696793371278,5439393586742556),(0,4305441243766194)]

def ruleR00LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 10, 3, 11, 4, 7]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR00LLR : EfficientHigh.check ruleR00LLR boxR00LLR = true := by decide +kernel

theorem areaR00LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LLR boxR00LLR).symm.trans geometryR00LLR) hit

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00LL 1 hit with left | right
  · exact areaR00LLL p w left
  · exact areaR00LLR p w right

def boxR00LR : Box := [(2358079250676146,4716158501352293),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(19037877553598947,21757574346970226),(8610882487532388,10763603109415485),(2719696793371278,5439393586742556),(8610882487532388,12916323731298582),(2719696793371278,5439393586742556),(0,4305441243766194)]

def ruleR00LR : FullHigh.Rule := .corner [⟨⟨57140841195047424,[7, 12, 0, 9, 8, 2, 5, 10, 1, 11, 6, 4]⟩,(.cut 0 10 true (.side 12 true) (.cut 3 10 true (.side 8 true) (.cut 3 7 true (.side 10 true) .terminal .terminal) .terminal) .terminal)⟩,⟨⟨14916752842880512,[12, 0, 9, 8, 10, 1, 11, 6, 4, 7]⟩,(.cut 0 6 true (.side 0 true) (.cut 0 2 true (.side 0 true) .terminal (.cut 2 4 true (.side 1 true) .terminal .terminal)) .terminal)⟩] .done

theorem geometryR00LR : EfficientHigh.check ruleR00LR boxR00LR = true := by decide +kernel

theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LR boxR00LR).symm.trans geometryR00LR) hit

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 0 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right

def boxR00R : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(19037877553598947,21757574346970226),(8610882487532388,10763603109415485),(2719696793371278,5439393586742556),(8610882487532388,12916323731298582),(2719696793371278,5439393586742556),(0,4305441243766194)]

def ruleR00R : FullHigh.Rule := .corner [⟨⟨57140841195047424,[7, 12, 0, 9, 8, 2, 5, 10, 1, 11, 6, 4]⟩,(.cut 0 10 true (.side 12 true) (.cut 3 10 true (.side 8 true) (.cut 3 7 true (.side 10 true) .terminal .terminal) .terminal) .terminal)⟩,⟨⟨14916752842880512,[12, 0, 9, 8, 10, 1, 11, 6, 4, 7]⟩,(.cut 0 6 true (.side 0 true) (.cut 0 2 true (.side 0 true) .terminal (.cut 2 4 true (.side 1 true) .terminal .terminal)) .terminal)⟩] .done

theorem geometryR00R : EfficientHigh.check ruleR00R boxR00R = true := by decide +kernel

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00R boxR00R).symm.trans geometryR00R) hit

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00 0 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : stationaryView.lookup (382,4695,41,0) = some boxR00 := by native_decide

def boxR01 : Box := [(0,9432317002704587),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(19037877553598947,20561803794068726),(10763603109415485,11421021289196462),(4118933852541884,5439393586742556),(9042018204756059,10118650893403072),(2719696793371278,5439393586742556),(847444143322157,4305441243766194)]

def ruleR01 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 10, 1, 3, 4, 7]⟩,(.rotate 7 .terminal)⟩] .done

theorem geometryR01 : EfficientHigh.check ruleR01 boxR01 = true := by decide +kernel

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01 boxR01).symm.trans geometryR01) hit

theorem source_R01 : stationaryView.lookup (382,4695,42,0) = some boxR01 := by native_decide

def boxR02 : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(0,7074237752028440),(19037877553598947,21757574346970226),(8610882487532388,10763603109415485),(16318180760227669,19037877553598947),(12916323731298582,15069044353181679),(0,5439393586742556),(1480921187484031,4305441243766194)]

def ruleR02 : FullHigh.Rule := .corner [⟨⟨20703442362308608,[6, 4, 7, 0, 2, 1]⟩,.terminal⟩,⟨⟨33020670840821760,[3, 6, 4, 7, 12, 0]⟩,.terminal⟩,⟨⟨18333480834797568,[6, 4, 7, 0, 10, 3]⟩,.terminal⟩] .done

theorem geometryR02 : EfficientHigh.check ruleR02 boxR02 = true := by decide +kernel

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02 boxR02).symm.trans geometryR02) hit

theorem source_R02 : stationaryView.lookup (382,5022,3,0) = some boxR02 := by native_decide

def boxR03 : Box := [(0,9432317002704587),(127336279536511924,134410517288540364),(0,7074237752028440),(8159090380113834,10878787173485113),(10763603109415485,11839963420357033),(2719696793371278,5439393586742556),(12916323731298582,13454503886769356),(0,2719696793371278),(0,4305441243766194)]

def boxR03L : Box := [(0,9432317002704587),(127336279536511924,130873398412526144),(0,7074237752028440),(8159090380113834,10878787173485113),(10763603109415485,11839963420357033),(2719696793371278,5439393586742556),(12916323731298582,13454503886769356),(0,2719696793371278),(0,4305441243766194)]

def ruleR03L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 1, 6, 4, 7]⟩,.terminal⟩] .done

theorem geometryR03L : EfficientHigh.check ruleR03L boxR03L = true := by decide +kernel

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03L boxR03L).symm.trans geometryR03L) hit

def boxR03R : Box := [(0,9432317002704587),(130873398412526144,134410517288540364),(0,7074237752028440),(8159090380113834,10878787173485113),(10763603109415485,11839963420357033),(2719696793371278,5439393586742556),(12916323731298582,13454503886769356),(0,2719696793371278),(0,4305441243766194)]

def boxR03RL : Box := [(0,9432317002704587),(130873398412526144,134410517288540364),(0,7074237752028440),(8159090380113834,10878787173485113),(10763603109415485,11301783264886259),(2719696793371278,5439393586742556),(12916323731298582,13454503886769356),(0,2719696793371278),(0,4305441243766194)]

def boxR03RLL : Box := [(0,9432317002704587),(130873398412526144,132641957850533254),(0,7074237752028440),(8159090380113834,10878787173485113),(10763603109415485,11301783264886259),(2719696793371278,5439393586742556),(12916323731298582,13454503886769356),(0,2719696793371278),(0,4305441243766194)]

def ruleR03RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 1, 6, 4, 7]⟩,.terminal⟩] .done

theorem geometryR03RLL : EfficientHigh.check ruleR03RLL boxR03RLL = true := by decide +kernel

theorem areaR03RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RLL boxR03RLL).symm.trans geometryR03RLL) hit

def boxR03RLR : Box := [(0,9432317002704587),(132641957850533254,134410517288540364),(0,7074237752028440),(8159090380113834,10878787173485113),(10763603109415485,11301783264886259),(2719696793371278,5439393586742556),(12916323731298582,13454503886769356),(0,2719696793371278),(0,4305441243766194)]

def boxR03RLRL : Box := [(0,9432317002704587),(132641957850533254,134410517288540364),(0,7074237752028440),(8159090380113834,10878787173485113),(10763603109415485,11301783264886259),(2719696793371278,5439393586742556),(12916323731298582,13454503886769356),(0,2719696793371278),(0,2152720621883097)]

def ruleR03RLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 10, 1, 6, 4, 7]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR03RLRL : EfficientHigh.check ruleR03RLRL boxR03RLRL = true := by decide +kernel

theorem areaR03RLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RLRL boxR03RLRL).symm.trans geometryR03RLRL) hit

def boxR03RLRR : Box := [(0,9432317002704587),(132641957850533254,134410517288540364),(0,7074237752028440),(8159090380113834,10878787173485113),(10763603109415485,11301783264886259),(2719696793371278,5439393586742556),(12916323731298582,13454503886769356),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR03RLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR03RLRR : EfficientHigh.check ruleR03RLRR boxR03RLRR = true := by decide +kernel

theorem areaR03RLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RLRR boxR03RLRR).symm.trans geometryR03RLRR) hit

theorem areaR03RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03RLR 8 hit with left | right
  · exact areaR03RLRL p w left
  · exact areaR03RLRR p w right

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03RL 1 hit with left | right
  · exact areaR03RLL p w left
  · exact areaR03RLR p w right

def boxR03RR : Box := [(0,9432317002704587),(130873398412526144,134410517288540364),(0,7074237752028440),(8159090380113834,10878787173485113),(11301783264886259,11839963420357033),(2719696793371278,5439393586742556),(12916323731298582,13454503886769356),(0,2719696793371278),(0,4305441243766194)]

def ruleR03RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 1, 6, 4, 7]⟩,.terminal⟩] .done

theorem geometryR03RR : EfficientHigh.check ruleR03RR boxR03RR = true := by decide +kernel

theorem areaR03RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RR boxR03RR).symm.trans geometryR03RR) hit

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03R 4 hit with left | right
  · exact areaR03RL p w left
  · exact areaR03RR p w right

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03 1 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : stationaryView.lookup (382,5027,0,0) = some boxR03 := by native_decide

def boxR04 : Box := [(0,2358079250676146),(134410517288540364,141484755040568805),(0,7074237752028440),(19037877553598947,21757574346970226),(8610882487532388,12916323731298582),(8159090380113834,10878787173485113),(12916323731298582,13992684042240130),(0,5439393586742556),(0,4305441243766194)]

def boxR04L : Box := [(0,2358079250676146),(134410517288540364,137947636164554584),(0,7074237752028440),(19037877553598947,21757574346970226),(8610882487532388,12916323731298582),(8159090380113834,10878787173485113),(12916323731298582,13992684042240130),(0,5439393586742556),(0,4305441243766194)]

def ruleR04L : FullHigh.Rule := .corner [⟨⟨20438052270813184,[6, 4, 7, 0, 2, 1]⟩,(.cut 2 5 true (.side 0 true) .terminal .terminal)⟩,⟨⟨37183827746396672,[0, 8, 1, 6, 4, 7]⟩,(.cut 2 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨4337418072999424,[0, 1, 6, 4, 7]⟩,.terminal⟩,⟨⟨10098295947718656,[7, 0, 8, 3, 6, 4]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR04L : EfficientHigh.check ruleR04L boxR04L = true := by decide +kernel

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04L boxR04L).symm.trans geometryR04L) hit

def boxR04R : Box := [(0,2358079250676146),(137947636164554584,141484755040568805),(0,7074237752028440),(19037877553598947,21757574346970226),(8610882487532388,12916323731298582),(8159090380113834,10878787173485113),(12916323731298582,13992684042240130),(0,5439393586742556),(0,4305441243766194)]

def ruleR04R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 3, 4, 7]⟩,.terminal⟩] .done

theorem geometryR04R : EfficientHigh.check ruleR04R boxR04R = true := by decide +kernel

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04R boxR04R).symm.trans geometryR04R) hit

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04 1 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : stationaryView.lookup (382,5033,0,0) = some boxR04 := by native_decide

def boxR05 : Box := [(0,2358079250676146),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(12916323731298582,13185413809033969),(8490526849938658,10878787173485113),(12916323731298582,14515702559349385),(2719696793371278,3399620991714097),(2152720621883097,4305441243766194)]

def ruleR05 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 1, 3, 11, 4, 7]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR05 : EfficientHigh.check ruleR05 boxR05 = true := by decide +kernel

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05 boxR05).symm.trans geometryR05) hit

theorem source_R05 : stationaryView.lookup (382,5059,0,0) = some boxR05 := by native_decide

def boxR06 : Box := [(4716158501352293,9432317002704587),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(10878787173485113,13527466524188402),(12916323731298582,13992684042240130),(2719696793371278,5439393586742556),(12916323731298582,15092754183923920),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR06L : Box := [(4716158501352293,9432317002704587),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(10878787173485113,13527466524188402),(12916323731298582,13454503886769356),(2719696793371278,5439393586742556),(12916323731298582,15092754183923920),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR06LL : Box := [(4716158501352293,9432317002704587),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(10878787173485113,13527466524188402),(12916323731298582,13185413809033969),(2719696793371278,5439393586742556),(12916323731298582,15092754183923920),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR06LLL : Box := [(4716158501352293,9432317002704587),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(10878787173485113,13527466524188402),(12916323731298582,13185413809033969),(2719696793371278,5439393586742556),(12916323731298582,15092754183923920),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR06LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 1, 11, 4, 7]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR06LLL : EfficientHigh.check ruleR06LLL boxR06LLL = true := by decide +kernel

theorem areaR06LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LLL boxR06LLL).symm.trans geometryR06LLL) hit

def boxR06LLR : Box := [(4716158501352293,9432317002704587),(134410517288540364,141484755040568805),(10611356628042660,14148475504056880),(10878787173485113,13527466524188402),(12916323731298582,13185413809033969),(2719696793371278,5439393586742556),(12916323731298582,15092754183923920),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR06LLR : FullHigh.Rule := .corner [⟨⟨24938438445518080,[12, 0, 10, 1, 11, 4]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨37206358216728832,[9, 1, 11, 4, 12, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨4956398687840512,[0, 1, 11, 4, 12]⟩,.terminal⟩,⟨⟨4956398687840512,[0, 9, 1, 3, 4]⟩,.terminal⟩] .done

theorem geometryR06LLR : EfficientHigh.check ruleR06LLR boxR06LLR = true := by decide +kernel

theorem areaR06LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LLR boxR06LLR).symm.trans geometryR06LLR) hit

theorem areaR06LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06LL 2 hit with left | right
  · exact areaR06LLL p w left
  · exact areaR06LLR p w right

def boxR06LR : Box := [(4716158501352293,9432317002704587),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(10878787173485113,13527466524188402),(13185413809033969,13454503886769356),(2719696793371278,5439393586742556),(12916323731298582,15092754183923920),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR06LR : FullHigh.Rule := .corner [⟨⟨24938438445518080,[12, 0, 10, 1, 11, 4]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨37206358216728832,[9, 1, 11, 4, 12, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨4956398687840512,[0, 1, 11, 4, 12]⟩,.terminal⟩,⟨⟨4956398687840512,[0, 9, 1, 3, 4]⟩,.terminal⟩] .done

theorem geometryR06LR : EfficientHigh.check ruleR06LR boxR06LR = true := by decide +kernel

theorem areaR06LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LR boxR06LR).symm.trans geometryR06LR) hit

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06L 4 hit with left | right
  · exact areaR06LL p w left
  · exact areaR06LR p w right

def boxR06R : Box := [(4716158501352293,9432317002704587),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(10878787173485113,13527466524188402),(13454503886769356,13992684042240130),(2719696793371278,5439393586742556),(12916323731298582,15092754183923920),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR06R : FullHigh.Rule := .corner [⟨⟨24938438445518080,[12, 0, 10, 1, 11, 4]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨37206358216728832,[9, 1, 11, 4, 12, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨4956398687840512,[0, 1, 11, 4, 12]⟩,.terminal⟩,⟨⟨4956398687840512,[0, 9, 1, 3, 4]⟩,.terminal⟩] .done

theorem geometryR06R : EfficientHigh.check ruleR06R boxR06R = true := by decide +kernel

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06R boxR06R).symm.trans geometryR06R) hit

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06 4 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : stationaryView.lookup (382,5093,10,0) = some boxR06 := by native_decide

def boxR07 : Box := [(4716158501352293,5895198126690366),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(20397725950284586,21077650148627406),(10763603109415485,11747507762598850),(13598483966856391,16226214373533003),(10763603109415485,12914076254940540),(122280295930482,2719696793371278),(4305441243766194,5773518165112966)]

def boxR07L : Box := [(4716158501352293,5895198126690366),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(20397725950284586,20737688049455996),(10763603109415485,11747507762598850),(13598483966856391,16226214373533003),(10763603109415485,12914076254940540),(122280295930482,2719696793371278),(4305441243766194,5773518165112966)]

def boxR07LL : Box := [(4716158501352293,5895198126690366),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(20397725950284586,20737688049455996),(10763603109415485,11255555436007167),(13598483966856391,16226214373533003),(10763603109415485,12914076254940540),(122280295930482,2719696793371278),(4305441243766194,5773518165112966)]

def ruleR07LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 1, 3, 6, 4, 7, 12]⟩,(.cut 0 5 true (.side 8 true) (.cut 3 5 true (.side 3 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR07LL : EfficientHigh.check ruleR07LL boxR07LL = true := by decide +kernel

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LL boxR07LL).symm.trans geometryR07LL) hit

def boxR07LR : Box := [(4716158501352293,5895198126690366),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(20397725950284586,20737688049455996),(11255555436007167,11747507762598850),(13598483966856391,16226214373533003),(10763603109415485,12914076254940540),(122280295930482,2719696793371278),(4305441243766194,5773518165112966)]

def ruleR07LR : FullHigh.Rule := .corner [⟨⟨16530898155709184,[5, 3, 6, 4, 7, 0]⟩,(.cut 2 5 true (.side 4 true) .terminal .terminal)⟩,⟨⟨27763347941109504,[0, 8, 3, 4, 7]⟩,.terminal⟩,⟨⟨27763347941109248,[0, 2, 1, 3, 6, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR07LR : EfficientHigh.check ruleR07LR boxR07LR = true := by decide +kernel

theorem areaR07LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LR boxR07LR).symm.trans geometryR07LR) hit

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR07L 4 hit with left | right
  · exact areaR07LL p w left
  · exact areaR07LR p w right

def boxR07R : Box := [(4716158501352293,5895198126690366),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(20737688049455996,21077650148627406),(10763603109415485,11747507762598850),(13598483966856391,16226214373533003),(10763603109415485,12914076254940540),(122280295930482,2719696793371278),(4305441243766194,5773518165112966)]

def ruleR07R : FullHigh.Rule := .corner [⟨⟨16530898155709184,[5, 3, 6, 4, 7, 0]⟩,(.cut 2 5 true (.side 4 true) .terminal .terminal)⟩,⟨⟨27763347941109504,[0, 8, 3, 4, 7]⟩,.terminal⟩,⟨⟨27763347941109248,[0, 2, 1, 3, 6, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR07R : EfficientHigh.check ruleR07R boxR07R = true := by decide +kernel

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07R boxR07R).symm.trans geometryR07R) hit

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR07 3 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : stationaryView.lookup (382,6416,0,0) = some boxR07 := by native_decide

def boxR08 : Box := [(4716158501352293,7074237752028440),(113187804032455044,116724922908469264),(12379916066049770,14148475504056880),(16318180760227669,19037877553598947),(10763603109415485,12646142341301491),(13598483966856391,16318180760227669),(10851550844090657,12916323731298582),(0,2719696793371278),(5381801554707742,5919981710178516)]

def boxR08L : Box := [(4716158501352293,5895198126690366),(113187804032455044,116724922908469264),(12379916066049770,14148475504056880),(16318180760227669,19037877553598947),(10763603109415485,12646142341301491),(13598483966856391,16318180760227669),(10851550844090657,12916323731298582),(0,2719696793371278),(5381801554707742,5919981710178516)]

def ruleR08L : FullHigh.Rule := .corner [⟨⟨27444619492267008,[5, 1, 3, 6, 4, 12, 0]⟩,.terminal⟩,⟨⟨44612974545660928,[11, 4, 12, 0, 2, 1]⟩,.terminal⟩] .done

theorem geometryR08L : EfficientHigh.check ruleR08L boxR08L = true := by decide +kernel

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08L boxR08L).symm.trans geometryR08L) hit

def boxR08R : Box := [(5895198126690366,7074237752028440),(113187804032455044,116724922908469264),(12379916066049770,14148475504056880),(16318180760227669,19037877553598947),(10763603109415485,12646142341301491),(13598483966856391,16318180760227669),(10851550844090657,12916323731298582),(0,2719696793371278),(5381801554707742,5919981710178516)]

def ruleR08R : FullHigh.Rule := .corner [⟨⟨59313377839593472,[11, 4, 12, 0, 2, 1]⟩,.terminal⟩,⟨⟨12744216198334464,[11, 4, 12, 0, 9, 1]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR08R : EfficientHigh.check ruleR08R boxR08R = true := by decide +kernel

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08R boxR08R).symm.trans geometryR08R) hit

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08 0 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : stationaryView.lookup (382,6455,1,0) = some boxR08 := by native_decide

def boxR09 : Box := [(0,4716158501352293),(113187804032455044,120262041784483484),(10611356628042660,14148475504056880),(16318180760227669,17678029156913308),(8610882487532388,10467803083010090),(16318180760227669,19469513710813213),(8610882487532388,12916323731298582),(0,1359848396685639),(6458161865649291,8610882487532388)]

def ruleR09 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 1, 6, 4, 12]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR09 : EfficientHigh.check ruleR09 boxR09 = true := by decide +kernel

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09 boxR09).symm.trans geometryR09) hit

theorem source_R09 : stationaryView.lookup (382,6569,2,0) = some boxR09 := by native_decide

def boxR10 : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(10611356628042660,14148475504056880),(16318180760227669,17678029156913308),(8610882487532388,10722675837153824),(16318180760227669,20526450176705898),(8610882487532388,12916323731298582),(0,1359848396685639),(6458161865649291,8610882487532388)]

def ruleR10 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 1, 6, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR10 : EfficientHigh.check ruleR10 boxR10 = true := by decide +kernel

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10 boxR10).symm.trans geometryR10) hit

theorem source_R10 : stationaryView.lookup (382,6569,3,0) = some boxR10 := by native_decide

def boxR11 : Box := [(0,2358079250676146),(113187804032455044,120262041784483484),(12379916066049770,14148475504056880),(16318180760227669,17678029156913308),(8610882487532388,10682388436327218),(16318180760227669,19037877553598947),(9391569593434047,12916323731298582),(1359848396685639,2719696793371278),(6458161865649291,7534522176590839)]

def ruleR11 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 3, 1, 11, 6, 4, 12]⟩,(.cut 0 5 true (.side 2 true) (.cut 1 5 true (.side 5 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR11 : EfficientHigh.check ruleR11 boxR11 = true := by decide +kernel

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11 boxR11).symm.trans geometryR11) hit

theorem source_R11 : stationaryView.lookup (382,6589,1,0) = some boxR11 := by native_decide

def boxR12 : Box := [(0,9432317002704587),(159170349420639905,160054629139643460),(7074237752028440,10611356628042660),(5439393586742556,8159090380113834),(4305441243766194,5215314645410932),(2719696793371278,5439393586742556),(6458161865649291,8610882487532388),(0,1359848396685639),(1076360310941548,1614540466412322)]

def ruleR12 : FullHigh.Rule := .corner [⟨⟨32673432797230848,[1, 6, 12, 0, 9, 8]⟩,.terminal⟩,⟨⟨28694554756125440,[0, 8, 10, 1, 11, 6]⟩,.terminal⟩,⟨⟨6087034754433024,[0, 9, 8, 1, 11, 6]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨2979022517129472,[0, 8, 1, 11, 6]⟩,.terminal⟩,⟨⟨1141893008675328,[3, 1, 11, 4, 0, 9, 2]⟩,(.cut 3 6 true (.side 0 true) .terminal .terminal)⟩,⟨⟨481656204333824,[0, 8, 1, 4]⟩,.terminal⟩] .done

theorem geometryR12 : EfficientHigh.check ruleR12 boxR12 = true := by decide +kernel

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12 boxR12).symm.trans geometryR12) hit

theorem source_R12 : stationaryView.lookup (382,7165,0,0) = some boxR12 := by native_decide

def boxR13 : Box := [(11790396253380733,14148475504056880),(120262041784483484,123799160660497704),(7074237752028440,10611356628042660),(4079545190056917,5439393586742556),(12916323731298582,13185413809033969),(2719696793371278,4677492616182526),(10763603109415485,12630634105912649),(0,679924198342819),(2152720621883097,4305441243766194)]

def boxR13L : Box := [(11790396253380733,14148475504056880),(120262041784483484,123799160660497704),(7074237752028440,10611356628042660),(4079545190056917,5439393586742556),(12916323731298582,13185413809033969),(2719696793371278,4677492616182526),(10763603109415485,12630634105912649),(0,339962099171409),(2152720621883097,4305441243766194)]

def boxR13LL : Box := [(11790396253380733,14148475504056880),(120262041784483484,123799160660497704),(7074237752028440,10611356628042660),(4079545190056917,4759469388399736),(12916323731298582,13185413809033969),(2719696793371278,4677492616182526),(10763603109415485,12630634105912649),(0,339962099171409),(2152720621883097,4305441243766194)]

def ruleR13LL : FullHigh.Rule := .corner [⟨⟨34619192870736384,[0, 10, 1, 11, 4]⟩,.terminal⟩,⟨⟨373657441957888,[0, 9, 1, 11, 4]⟩,.terminal⟩,⟨⟨37064743725233664,[0, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR13LL : EfficientHigh.check ruleR13LL boxR13LL = true := by decide +kernel

theorem areaR13LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LL boxR13LL).symm.trans geometryR13LL) hit

def boxR13LR : Box := [(11790396253380733,14148475504056880),(120262041784483484,123799160660497704),(7074237752028440,10611356628042660),(4759469388399736,5439393586742556),(12916323731298582,13185413809033969),(2719696793371278,4677492616182526),(10763603109415485,12630634105912649),(0,339962099171409),(2152720621883097,4305441243766194)]

def boxR13LRL : Box := [(11790396253380733,14148475504056880),(120262041784483484,123799160660497704),(7074237752028440,10611356628042660),(4759469388399736,5439393586742556),(12916323731298582,13185413809033969),(2719696793371278,4677492616182526),(10763603109415485,12630634105912649),(0,169981049585704),(2152720621883097,4305441243766194)]

def boxR13LRLL : Box := [(11790396253380733,14148475504056880),(120262041784483484,123799160660497704),(7074237752028440,10611356628042660),(4759469388399736,5439393586742556),(12916323731298582,13185413809033969),(2719696793371278,4677492616182526),(10763603109415485,12630634105912649),(0,169981049585704),(2152720621883097,3229080932824645)]

def ruleR13LRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 10, 1, 11, 6, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR13LRLL : EfficientHigh.check ruleR13LRLL boxR13LRLL = true := by decide +kernel

theorem areaR13LRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LRLL boxR13LRLL).symm.trans geometryR13LRLL) hit

def boxR13LRLR : Box := [(11790396253380733,14148475504056880),(120262041784483484,123799160660497704),(7074237752028440,10611356628042660),(4759469388399736,5439393586742556),(12916323731298582,13185413809033969),(2719696793371278,4677492616182526),(10763603109415485,12630634105912649),(0,169981049585704),(3229080932824645,4305441243766194)]

def ruleR13LRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 1, 11, 6, 4]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR13LRLR : EfficientHigh.check ruleR13LRLR boxR13LRLR = true := by decide +kernel

theorem areaR13LRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LRLR boxR13LRLR).symm.trans geometryR13LRLR) hit

theorem areaR13LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13LRL 8 hit with left | right
  · exact areaR13LRLL p w left
  · exact areaR13LRLR p w right

def boxR13LRR : Box := [(11790396253380733,14148475504056880),(120262041784483484,123799160660497704),(7074237752028440,10611356628042660),(4759469388399736,5439393586742556),(12916323731298582,13185413809033969),(2719696793371278,4677492616182526),(10763603109415485,12630634105912649),(169981049585704,339962099171409),(2152720621883097,4305441243766194)]

def ruleR13LRR : FullHigh.Rule := .corner [⟨⟨34619192870736384,[0, 10, 1, 11, 4]⟩,.terminal⟩,⟨⟨373657441957888,[0, 9, 1, 11, 4]⟩,.terminal⟩,⟨⟨37064743725233664,[0, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR13LRR : EfficientHigh.check ruleR13LRR boxR13LRR = true := by decide +kernel

theorem areaR13LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LRR boxR13LRR).symm.trans geometryR13LRR) hit

theorem areaR13LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13LR 7 hit with left | right
  · exact areaR13LRL p w left
  · exact areaR13LRR p w right

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13L 3 hit with left | right
  · exact areaR13LL p w left
  · exact areaR13LR p w right

def boxR13R : Box := [(11790396253380733,14148475504056880),(120262041784483484,123799160660497704),(7074237752028440,10611356628042660),(4079545190056917,5439393586742556),(12916323731298582,13185413809033969),(2719696793371278,4677492616182526),(10763603109415485,12630634105912649),(339962099171409,679924198342819),(2152720621883097,4305441243766194)]

def ruleR13R : FullHigh.Rule := .corner [⟨⟨34619192870736384,[0, 10, 1, 11, 4]⟩,.terminal⟩,⟨⟨373657441957888,[0, 9, 1, 11, 4]⟩,.terminal⟩,⟨⟨37064743725233664,[0, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR13R : EfficientHigh.check ruleR13R boxR13R = true := by decide +kernel

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13R boxR13R).symm.trans geometryR13R) hit

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13 7 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : stationaryView.lookup (382,8010,0,0) = some boxR13 := by native_decide

def boxR14 : Box := [(16506554754733027,18864634005409174),(120262041784483484,127336279536511924),(0,7074237752028440),(5439393586742556,10878787173485113),(10763603109415485,12916323731298582),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(0,2719696793371278),(0,4305441243766194)]

def boxR14L : Box := [(16506554754733027,17685594380071100),(120262041784483484,127336279536511924),(0,7074237752028440),(5439393586742556,10878787173485113),(10763603109415485,12916323731298582),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(0,2719696793371278),(0,4305441243766194)]

def boxR14LL : Box := [(16506554754733027,17685594380071100),(120262041784483484,127336279536511924),(0,7074237752028440),(5439393586742556,10878787173485113),(10763603109415485,11839963420357033),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(0,2719696793371278),(0,4305441243766194)]

def ruleR14LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 6, 4]⟩,.terminal⟩] (.branch (1,0) (.branch (1,1) .done .done) .done)

theorem geometryR14LL : EfficientHigh.check ruleR14LL boxR14LL = true := by decide +kernel

theorem areaR14LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LL boxR14LL).symm.trans geometryR14LL) hit

def boxR14LR : Box := [(16506554754733027,17685594380071100),(120262041784483484,127336279536511924),(0,7074237752028440),(5439393586742556,10878787173485113),(11839963420357033,12916323731298582),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(0,2719696793371278),(0,4305441243766194)]

def boxR14LRL : Box := [(16506554754733027,17685594380071100),(120262041784483484,127336279536511924),(0,7074237752028440),(5439393586742556,10878787173485113),(11839963420357033,12378143575827807),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(0,2719696793371278),(0,4305441243766194)]

def ruleR14LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 6, 4]⟩,.terminal⟩] (.branch (1,0) (.branch (1,1) .done .done) .done)

theorem geometryR14LRL : EfficientHigh.check ruleR14LRL boxR14LRL = true := by decide +kernel

theorem areaR14LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LRL boxR14LRL).symm.trans geometryR14LRL) hit

def boxR14LRR : Box := [(16506554754733027,17685594380071100),(120262041784483484,127336279536511924),(0,7074237752028440),(5439393586742556,10878787173485113),(12378143575827807,12916323731298582),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(0,2719696793371278),(0,4305441243766194)]

def boxR14LRRL : Box := [(16506554754733027,17685594380071100),(120262041784483484,127336279536511924),(0,7074237752028440),(5439393586742556,8159090380113834),(12378143575827807,12916323731298582),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(0,2719696793371278),(0,4305441243766194)]

def ruleR14LRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 6, 4]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR14LRRL : EfficientHigh.check ruleR14LRRL boxR14LRRL = true := by decide +kernel

theorem areaR14LRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LRRL boxR14LRRL).symm.trans geometryR14LRRL) hit

def boxR14LRRR : Box := [(16506554754733027,17685594380071100),(120262041784483484,127336279536511924),(0,7074237752028440),(8159090380113834,10878787173485113),(12378143575827807,12916323731298582),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(0,2719696793371278),(0,4305441243766194)]

def boxR14LRRRL : Box := [(16506554754733027,17685594380071100),(120262041784483484,127336279536511924),(0,7074237752028440),(8159090380113834,10878787173485113),(12378143575827807,12916323731298582),(5439393586742556,8159090380113834),(8610882487532388,12916323731298582),(0,2719696793371278),(0,4305441243766194)]

def boxR14LRRRLL : Box := [(16506554754733027,17685594380071100),(120262041784483484,127336279536511924),(0,7074237752028440),(8159090380113834,10878787173485113),(12378143575827807,12916323731298582),(5439393586742556,8159090380113834),(8610882487532388,10763603109415485),(0,2719696793371278),(0,4305441243766194)]

def boxR14LRRRLLL : Box := [(16506554754733027,17685594380071100),(120262041784483484,127336279536511924),(0,7074237752028440),(8159090380113834,10878787173485113),(12378143575827807,12916323731298582),(5439393586742556,8159090380113834),(8610882487532388,10763603109415485),(0,2719696793371278),(0,2152720621883097)]

def ruleR14LRRRLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 10, 1, 6, 4]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR14LRRRLLL : EfficientHigh.check ruleR14LRRRLLL boxR14LRRRLLL = true := by decide +kernel

theorem areaR14LRRRLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRRRLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LRRRLLL boxR14LRRRLLL).symm.trans geometryR14LRRRLLL) hit

def boxR14LRRRLLR : Box := [(16506554754733027,17685594380071100),(120262041784483484,127336279536511924),(0,7074237752028440),(8159090380113834,10878787173485113),(12378143575827807,12916323731298582),(5439393586742556,8159090380113834),(8610882487532388,10763603109415485),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR14LRRRLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 10, 1, 11, 6, 4, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR14LRRRLLR : EfficientHigh.check ruleR14LRRRLLR boxR14LRRRLLR = true := by decide +kernel

theorem areaR14LRRRLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRRRLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LRRRLLR boxR14LRRRLLR).symm.trans geometryR14LRRRLLR) hit

theorem areaR14LRRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRRRLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR14LRRRLL 8 hit with left | right
  · exact areaR14LRRRLLL p w left
  · exact areaR14LRRRLLR p w right

def boxR14LRRRLR : Box := [(16506554754733027,17685594380071100),(120262041784483484,127336279536511924),(0,7074237752028440),(8159090380113834,10878787173485113),(12378143575827807,12916323731298582),(5439393586742556,8159090380113834),(10763603109415485,12916323731298582),(0,2719696793371278),(0,4305441243766194)]

def ruleR14LRRRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 6, 4]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR14LRRRLR : EfficientHigh.check ruleR14LRRRLR boxR14LRRRLR = true := by decide +kernel

theorem areaR14LRRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRRRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LRRRLR boxR14LRRRLR).symm.trans geometryR14LRRRLR) hit

theorem areaR14LRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR14LRRRL 6 hit with left | right
  · exact areaR14LRRRLL p w left
  · exact areaR14LRRRLR p w right

def boxR14LRRRR : Box := [(16506554754733027,17685594380071100),(120262041784483484,127336279536511924),(0,7074237752028440),(8159090380113834,10878787173485113),(12378143575827807,12916323731298582),(8159090380113834,10878787173485113),(8610882487532388,12916323731298582),(0,2719696793371278),(0,4305441243766194)]

def ruleR14LRRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 6, 4]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR14LRRRR : EfficientHigh.check ruleR14LRRRR boxR14LRRRR = true := by decide +kernel

theorem areaR14LRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LRRRR boxR14LRRRR).symm.trans geometryR14LRRRR) hit

theorem areaR14LRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR14LRRR 5 hit with left | right
  · exact areaR14LRRRL p w left
  · exact areaR14LRRRR p w right

theorem areaR14LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR14LRR 3 hit with left | right
  · exact areaR14LRRL p w left
  · exact areaR14LRRR p w right

theorem areaR14LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR14LR 4 hit with left | right
  · exact areaR14LRL p w left
  · exact areaR14LRR p w right

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR14L 4 hit with left | right
  · exact areaR14LL p w left
  · exact areaR14LR p w right

def boxR14R : Box := [(17685594380071100,18864634005409174),(120262041784483484,127336279536511924),(0,7074237752028440),(5439393586742556,10878787173485113),(10763603109415485,12916323731298582),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(0,2719696793371278),(0,4305441243766194)]

def ruleR14R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR14R : EfficientHigh.check ruleR14R boxR14R = true := by decide +kernel

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14R boxR14R).symm.trans geometryR14R) hit

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR14 0 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : stationaryView.lookup (382,8058,5,0) = some boxR14 := by native_decide

def boxR15 : Box := [(16506554754733027,17685594380071100),(113187804032455044,120262041784483484),(0,7074237752028440),(2719696793371278,5439393586742556),(12916323731298582,13454503886769356),(0,5185923793954742),(8909952487555225,12916323731298582),(0,2719696793371278),(581449299538669,4305441243766194)]

def ruleR15 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 11, 4]⟩,.terminal⟩] .done

theorem geometryR15 : EfficientHigh.check ruleR15 boxR15 = true := by decide +kernel

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15 boxR15).symm.trans geometryR15) hit

theorem source_R15 : stationaryView.lookup (382,8065,0,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.LateFirstP0382B004
