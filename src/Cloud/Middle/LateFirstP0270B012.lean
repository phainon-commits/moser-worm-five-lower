import Dec03.DirectRoute
import Coverage.Historical.Snapshots.stationaryView
import Coverage.Historical.Snapshots.tailAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.LateFirstP0270B012
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(2358079250676146,4716158501352293),(125567720098504814,127336279536511924),(7074237752028440,10611356628042660),(-10198862975142295,-9518938776799475),(8610882487532388,9687242798473936),(-12238635570170754,-11558711371827934),(10763603109415485,11301783264886259),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)]

def boxR00L : Box := [(2358079250676146,4716158501352293),(125567720098504814,127336279536511924),(7074237752028440,10611356628042660),(-10198862975142295,-9518938776799475),(8610882487532388,9687242798473936),(-12238635570170754,-11898673470999344),(10763603109415485,11301783264886259),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)]

def ruleR00L : FullHigh.Rule := .corner [⟨⟨52556309123135744,[0, 2, 1, 4, 7]⟩,.terminal⟩,⟨⟨11577832039749888,[4, 7, 0, 2, 5, 1]⟩,.terminal⟩,⟨⟨7923452875042304,[7, 0, 2, 8, 1, 4]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR00L : EfficientHigh.check ruleR00L boxR00L = true := by decide +kernel

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00L boxR00L).symm.trans geometryR00L) hit

def boxR00R : Box := [(2358079250676146,4716158501352293),(125567720098504814,127336279536511924),(7074237752028440,10611356628042660),(-10198862975142295,-9518938776799475),(8610882487532388,9687242798473936),(-11898673470999344,-11558711371827934),(10763603109415485,11301783264886259),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)]

def ruleR00R : FullHigh.Rule := .corner [⟨⟨58542524760281600,[0, 2, 1, 4, 7]⟩,.terminal⟩,⟨⟨13515069277646336,[7, 0, 2, 8, 1, 4]⟩,.terminal⟩] .done

theorem geometryR00R : EfficientHigh.check ruleR00R boxR00R = true := by decide +kernel

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00R boxR00R).symm.trans geometryR00R) hit

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00 5 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : stationaryView.lookup (270,10125,1,0) = some boxR00 := by native_decide

def boxR01 : Box := [(2358079250676146,4716158501352293),(120262041784483484,122030601222490594),(7074237752028440,10611356628042660),(-10198862975142295,-9518938776799475),(9687242798473936,10763603109415485),(-12238635570170754,-11558711371827934),(10763603109415485,11301783264886259),(-4079545190056918,-2719696793371279),(2152720621883097,3229080932824645)]

def ruleR01 : FullHigh.Rule := .corner [⟨⟨10681797009699328,[7, 0, 9, 5, 10, 1, 11, 4]⟩,.terminal⟩,⟨⟨42019006973502208,[0, 2, 1, 4, 7]⟩,.terminal⟩,⟨⟨19356790054726400,[7, 0, 5, 10, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR01 : EfficientHigh.check ruleR01 boxR01 = true := by decide +kernel

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01 boxR01).symm.trans geometryR01) hit

theorem source_R01 : stationaryView.lookup (270,10126,2,0) = some boxR01 := by native_decide

def boxR02 : Box := [(2358079250676146,4716158501352293),(122030601222490594,123799160660497704),(7074237752028440,10611356628042660),(-10198862975142295,-9518938776799475),(9687242798473936,10763603109415485),(-12238635570170754,-11558711371827934),(10763603109415485,11301783264886259),(-4079545190056918,-2719696793371279),(2152720621883097,3229080932824645)]

def boxR02L : Box := [(2358079250676146,4716158501352293),(122030601222490594,123799160660497704),(7074237752028440,10611356628042660),(-10198862975142295,-9518938776799475),(9687242798473936,10763603109415485),(-12238635570170754,-11898673470999344),(10763603109415485,11301783264886259),(-4079545190056918,-2719696793371279),(2152720621883097,3229080932824645)]

def ruleR02L : FullHigh.Rule := .corner [⟨⟨53440804317031936,[0, 2, 1, 4, 7]⟩,.terminal⟩,⟨⟨16361340877201920,[4, 7, 0, 8, 5, 1]⟩,.terminal⟩,⟨⟨2255448843694080,[0, 8, 1, 4, 7]⟩,.terminal⟩] .done

theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := by decide +kernel

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit

def boxR02R : Box := [(2358079250676146,4716158501352293),(122030601222490594,123799160660497704),(7074237752028440,10611356628042660),(-10198862975142295,-9518938776799475),(9687242798473936,10763603109415485),(-11898673470999344,-11558711371827934),(10763603109415485,11301783264886259),(-4079545190056918,-2719696793371279),(2152720621883097,3229080932824645)]

def boxR02RL : Box := [(2358079250676146,4716158501352293),(122030601222490594,123799160660497704),(7074237752028440,10611356628042660),(-10198862975142295,-9858900875970885),(9687242798473936,10763603109415485),(-11898673470999344,-11558711371827934),(10763603109415485,11301783264886259),(-4079545190056918,-2719696793371279),(2152720621883097,3229080932824645)]

def boxR02RLL : Box := [(2358079250676146,3537118876014219),(122030601222490594,123799160660497704),(7074237752028440,10611356628042660),(-10198862975142295,-9858900875970885),(9687242798473936,10763603109415485),(-11898673470999344,-11558711371827934),(10763603109415485,11301783264886259),(-4079545190056918,-2719696793371279),(2152720621883097,3229080932824645)]

def boxR02RLLL : Box := [(2358079250676146,3537118876014219),(122030601222490594,123799160660497704),(7074237752028440,8842797190035550),(-10198862975142295,-9858900875970885),(9687242798473936,10763603109415485),(-11898673470999344,-11558711371827934),(10763603109415485,11301783264886259),(-4079545190056918,-2719696793371279),(2152720621883097,3229080932824645)]

def ruleR02RLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 10, 1, 11, 4, 7]⟩,(.rotate 7 .terminal)⟩] (.branch (0,1) (.branch (2,0) (.branch (2,1) .done (.branch (1,3) (.branch (1,1) .done (.branch (1,0) .done (.branch (0,3) .done .done))) .done)) .done) .done)

theorem geometryR02RLLL : EfficientHigh.check ruleR02RLLL boxR02RLLL = true := by decide +kernel

theorem areaR02RLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RLLL boxR02RLLL).symm.trans geometryR02RLLL) hit

def boxR02RLLR : Box := [(2358079250676146,3537118876014219),(122030601222490594,123799160660497704),(8842797190035550,10611356628042660),(-10198862975142295,-9858900875970885),(9687242798473936,10763603109415485),(-11898673470999344,-11558711371827934),(10763603109415485,11301783264886259),(-4079545190056918,-2719696793371279),(2152720621883097,3229080932824645)]

def ruleR02RLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 1, 11, 4, 7]⟩,.terminal⟩] .done

theorem geometryR02RLLR : EfficientHigh.check ruleR02RLLR boxR02RLLR = true := by decide +kernel

theorem areaR02RLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RLLR boxR02RLLR).symm.trans geometryR02RLLR) hit

theorem areaR02RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02RLL 2 hit with left | right
  · exact areaR02RLLL p w left
  · exact areaR02RLLR p w right

def boxR02RLR : Box := [(3537118876014219,4716158501352293),(122030601222490594,123799160660497704),(7074237752028440,10611356628042660),(-10198862975142295,-9858900875970885),(9687242798473936,10763603109415485),(-11898673470999344,-11558711371827934),(10763603109415485,11301783264886259),(-4079545190056918,-2719696793371279),(2152720621883097,3229080932824645)]

def ruleR02RLR : FullHigh.Rule := .corner [⟨⟨53440804317031936,[0, 2, 1, 4, 7]⟩,.terminal⟩,⟨⟨16361340877201920,[4, 7, 0, 8, 5, 1]⟩,.terminal⟩,⟨⟨2255448843694080,[0, 8, 1, 4, 7]⟩,.terminal⟩] .done

theorem geometryR02RLR : EfficientHigh.check ruleR02RLR boxR02RLR = true := by decide +kernel

theorem areaR02RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RLR boxR02RLR).symm.trans geometryR02RLR) hit

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02RL 0 hit with left | right
  · exact areaR02RLL p w left
  · exact areaR02RLR p w right

def boxR02RR : Box := [(2358079250676146,4716158501352293),(122030601222490594,123799160660497704),(7074237752028440,10611356628042660),(-9858900875970885,-9518938776799475),(9687242798473936,10763603109415485),(-11898673470999344,-11558711371827934),(10763603109415485,11301783264886259),(-4079545190056918,-2719696793371279),(2152720621883097,3229080932824645)]

def ruleR02RR : FullHigh.Rule := .corner [⟨⟨53440804317031936,[0, 2, 1, 4, 7]⟩,.terminal⟩,⟨⟨16361340877201920,[4, 7, 0, 8, 5, 1]⟩,.terminal⟩,⟨⟨2255448843694080,[0, 8, 1, 4, 7]⟩,.terminal⟩] .done

theorem geometryR02RR : EfficientHigh.check ruleR02RR boxR02RR = true := by decide +kernel

theorem areaR02RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RR boxR02RR).symm.trans geometryR02RR) hit

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02R 3 hit with left | right
  · exact areaR02RL p w left
  · exact areaR02RR p w right

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02 5 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : stationaryView.lookup (270,10126,3,0) = some boxR02 := by native_decide

def boxR03 : Box := [(2358079250676146,4716158501352293),(125567720098504814,127336279536511924),(7074237752028440,10611356628042660),(-10198862975142295,-9518938776799475),(9687242798473936,10293757332098700),(-12238635570170754,-11558711371827934),(10763603109415485,11301783264886259),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)]

def ruleR03 : FullHigh.Rule := .corner [⟨⟨46908297837390848,[0, 2, 1, 4, 7]⟩,.terminal⟩,⟨⟨25149296200537088,[0, 8, 1, 4, 7]⟩,.terminal⟩] .done

theorem geometryR03 : EfficientHigh.check ruleR03 boxR03 = true := by decide +kernel

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03 boxR03).symm.trans geometryR03) hit

theorem source_R03 : stationaryView.lookup (270,10126,5,0) = some boxR03 := by native_decide

def boxR04 : Box := [(0,4716158501352293),(120262041784483484,123799160660497704),(7074237752028440,10611356628042660),(-9518938776799475,-9178976677628066),(9687242798473936,10763603109415485),(-11898673470999344,-11558711371827934),(10763603109415485,11839963420357033),(-4079545190056918,-2719696793371279),(2152720621883097,3229080932824645)]

def boxR04L : Box := [(0,4716158501352293),(120262041784483484,123799160660497704),(7074237752028440,10611356628042660),(-9518938776799475,-9178976677628066),(9687242798473936,10763603109415485),(-11898673470999344,-11728692421413639),(10763603109415485,11839963420357033),(-4079545190056918,-2719696793371279),(2152720621883097,3229080932824645)]

def ruleR04L : FullHigh.Rule := .corner [⟨⟨18364435430100736,[4, 7, 0, 2, 3, 1]⟩,.terminal⟩,⟨⟨32341917859799040,[0, 2, 1, 4, 7]⟩,.terminal⟩,⟨⟨17898236928794880,[4, 7, 0, 8, 5, 1]⟩,.terminal⟩,⟨⟨3453003819233280,[0, 8, 1, 4, 7]⟩,.terminal⟩] .done

theorem geometryR04L : EfficientHigh.check ruleR04L boxR04L = true := by decide +kernel

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04L boxR04L).symm.trans geometryR04L) hit

def boxR04R : Box := [(0,4716158501352293),(120262041784483484,123799160660497704),(7074237752028440,10611356628042660),(-9518938776799475,-9178976677628066),(9687242798473936,10763603109415485),(-11728692421413639,-11558711371827934),(10763603109415485,11839963420357033),(-4079545190056918,-2719696793371279),(2152720621883097,3229080932824645)]

def boxR04RL : Box := [(0,4716158501352293),(120262041784483484,123799160660497704),(7074237752028440,10611356628042660),(-9518938776799475,-9348957727213771),(9687242798473936,10763603109415485),(-11728692421413639,-11558711371827934),(10763603109415485,11839963420357033),(-4079545190056918,-2719696793371279),(2152720621883097,3229080932824645)]

def boxR04RLL : Box := [(0,2358079250676146),(120262041784483484,123799160660497704),(7074237752028440,10611356628042660),(-9518938776799475,-9348957727213771),(9687242798473936,10763603109415485),(-11728692421413639,-11558711371827934),(10763603109415485,11839963420357033),(-4079545190056918,-2719696793371279),(2152720621883097,3229080932824645)]

def ruleR04RLL : FullHigh.Rule := .corner [⟨⟨18364435430100736,[4, 7, 0, 2, 3, 1]⟩,.terminal⟩,⟨⟨32341917859799040,[0, 2, 1, 4, 7]⟩,.terminal⟩,⟨⟨17898236928794880,[4, 7, 0, 8, 5, 1]⟩,.terminal⟩,⟨⟨3453003819233280,[0, 8, 1, 4, 7]⟩,.terminal⟩] .done

theorem geometryR04RLL : EfficientHigh.check ruleR04RLL boxR04RLL = true := by decide +kernel

theorem areaR04RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RLL boxR04RLL).symm.trans geometryR04RLL) hit

def boxR04RLR : Box := [(2358079250676146,4716158501352293),(120262041784483484,123799160660497704),(7074237752028440,10611356628042660),(-9518938776799475,-9348957727213771),(9687242798473936,10763603109415485),(-11728692421413639,-11558711371827934),(10763603109415485,11839963420357033),(-4079545190056918,-2719696793371279),(2152720621883097,3229080932824645)]

def ruleR04RLR : FullHigh.Rule := .corner [⟨⟨54051026914552320,[0, 2, 1, 4, 7]⟩,.terminal⟩,⟨⟨18006567123375616,[4, 7, 0, 8, 5, 1]⟩,.terminal⟩] .done

theorem geometryR04RLR : EfficientHigh.check ruleR04RLR boxR04RLR = true := by decide +kernel

theorem areaR04RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RLR boxR04RLR).symm.trans geometryR04RLR) hit

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04RL 0 hit with left | right
  · exact areaR04RLL p w left
  · exact areaR04RLR p w right

def boxR04RR : Box := [(0,4716158501352293),(120262041784483484,123799160660497704),(7074237752028440,10611356628042660),(-9348957727213771,-9178976677628066),(9687242798473936,10763603109415485),(-11728692421413639,-11558711371827934),(10763603109415485,11839963420357033),(-4079545190056918,-2719696793371279),(2152720621883097,3229080932824645)]

def ruleR04RR : FullHigh.Rule := .corner [⟨⟨18364435430100736,[4, 7, 0, 2, 3, 1]⟩,.terminal⟩,⟨⟨32341917859799040,[0, 2, 1, 4, 7]⟩,.terminal⟩,⟨⟨17898236928794880,[4, 7, 0, 8, 5, 1]⟩,.terminal⟩,⟨⟨3453003819233280,[0, 8, 1, 4, 7]⟩,.terminal⟩] .done

theorem geometryR04RR : EfficientHigh.check ruleR04RR boxR04RR = true := by decide +kernel

theorem areaR04RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RR boxR04RR).symm.trans geometryR04RR) hit

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04R 3 hit with left | right
  · exact areaR04RL p w left
  · exact areaR04RR p w right

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04 5 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : stationaryView.lookup (270,10144,0,0) = some boxR04 := by native_decide

def boxR05 : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,3537118876014220),(-10878787173485114,-9518938776799475),(9687242798473936,10763603109415485),(-4079545190056918,-2719696793371279),(10763603109415485,11839963420357033),(-1359848396685640,0),(2922127111438118,4305441243766194)]

def ruleR05 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 6, 4, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR05 : EfficientHigh.check ruleR05 boxR05 = true := by decide +kernel

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05 boxR05).symm.trans geometryR05) hit

theorem source_R05 : stationaryView.lookup (270,10353,5,0) = some boxR05 := by native_decide

def boxR06 : Box := [(0,1179039625338073),(119819901924981706,120262041784483484),(0,1768559438007110),(-8159090380113836,-6799241983428197),(9687242798473936,10410593676799617),(-9518938776799475,-8159090380113836),(10763603109415485,11839963420357033),(-2719696793371279,-1359848396685640),(3453707511870959,4305441243766194)]

def ruleR06 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 4, 7, 12]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR06 : EfficientHigh.check ruleR06 boxR06 = true := by decide +kernel

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06 boxR06).symm.trans geometryR06) hit

theorem source_R06 : stationaryView.lookup (270,10355,1,0) = some boxR06 := by native_decide

def boxR07 : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,3537118876014220),(-4079545190056918,-3343315998380793),(9687242798473936,10008886280981036),(-6330740260384203,-5439393586742557),(10763603109415485,11374118280661234),(-1359848396685640,0),(2800579641239001,3229080932824645)]

def ruleR07 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 4, 7]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR07 : EfficientHigh.check ruleR07 boxR07 = true := by decide +kernel

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07 boxR07).symm.trans geometryR07) hit

theorem source_R07 : stationaryView.lookup (270,10386,1,0) = some boxR07 := by native_decide

def boxR08 : Box := [(0,9432317002704587),(120262041784483484,127336279536511924),(0,3537118876014220),(-8159090380113836,-5439393586742557),(10763603109415485,12332839525304283),(-8159090380113836,-5439393586742557),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(6458161865649291,8610882487532388)]

def boxR08L : Box := [(0,9432317002704587),(120262041784483484,127336279536511924),(0,3537118876014220),(-8159090380113836,-5439393586742557),(10763603109415485,12332839525304283),(-8159090380113836,-5439393586742557),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(6458161865649291,7534522176590839)]

def boxR08LL : Box := [(0,9432317002704587),(120262041784483484,127336279536511924),(0,3537118876014220),(-8159090380113836,-5439393586742557),(10763603109415485,11548221317359884),(-8159090380113836,-5439393586742557),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(6458161865649291,7534522176590839)]

def boxR08LLL : Box := [(0,9432317002704587),(120262041784483484,127336279536511924),(0,3537118876014220),(-8159090380113836,-5439393586742557),(10763603109415485,11548221317359884),(-8159090380113836,-5439393586742557),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(6458161865649291,6996342021120065)]

def boxR08LLLL : Box := [(0,9432317002704587),(120262041784483484,127336279536511924),(0,3537118876014220),(-8159090380113836,-5439393586742557),(10763603109415485,11548221317359884),(-8159090380113836,-5439393586742557),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(6458161865649291,6996342021120065)]

def ruleR08LLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 1, 11, 4, 12, 9]⟩,.terminal⟩] .done

theorem geometryR08LLLL : EfficientHigh.check ruleR08LLLL boxR08LLLL = true := by decide +kernel

theorem areaR08LLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LLLL boxR08LLLL).symm.trans geometryR08LLLL) hit

def boxR08LLLR : Box := [(0,9432317002704587),(120262041784483484,127336279536511924),(0,3537118876014220),(-8159090380113836,-5439393586742557),(10763603109415485,11548221317359884),(-8159090380113836,-5439393586742557),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(6458161865649291,6996342021120065)]

def ruleR08LLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 1, 11, 6, 4, 7, 12, 9]⟩,(.cut 1 5 true (.side 11 true) .terminal .terminal)⟩] .done

theorem geometryR08LLLR : EfficientHigh.check ruleR08LLLR boxR08LLLR = true := by decide +kernel

theorem areaR08LLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LLLR boxR08LLLR).symm.trans geometryR08LLLR) hit

theorem areaR08LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08LLL 6 hit with left | right
  · exact areaR08LLLL p w left
  · exact areaR08LLLR p w right

def boxR08LLR : Box := [(0,9432317002704587),(120262041784483484,127336279536511924),(0,3537118876014220),(-8159090380113836,-5439393586742557),(10763603109415485,11548221317359884),(-8159090380113836,-5439393586742557),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(6996342021120065,7534522176590839)]

def ruleR08LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 1, 11, 4, 12]⟩,.terminal⟩] .done

theorem geometryR08LLR : EfficientHigh.check ruleR08LLR boxR08LLR = true := by decide +kernel

theorem areaR08LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LLR boxR08LLR).symm.trans geometryR08LLR) hit

theorem areaR08LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08LL 8 hit with left | right
  · exact areaR08LLL p w left
  · exact areaR08LLR p w right

def boxR08LR : Box := [(0,9432317002704587),(120262041784483484,127336279536511924),(0,3537118876014220),(-8159090380113836,-5439393586742557),(11548221317359884,12332839525304283),(-8159090380113836,-5439393586742557),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(6458161865649291,7534522176590839)]

def ruleR08LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 1, 11, 4, 12]⟩,.terminal⟩] .done

theorem geometryR08LR : EfficientHigh.check ruleR08LR boxR08LR = true := by decide +kernel

theorem areaR08LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LR boxR08LR).symm.trans geometryR08LR) hit

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08L 4 hit with left | right
  · exact areaR08LL p w left
  · exact areaR08LR p w right

def boxR08R : Box := [(0,9432317002704587),(120262041784483484,127336279536511924),(0,3537118876014220),(-8159090380113836,-5439393586742557),(10763603109415485,12332839525304283),(-8159090380113836,-5439393586742557),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(7534522176590839,8610882487532388)]

def ruleR08R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 1, 11, 4, 12]⟩,.terminal⟩] .done

theorem geometryR08R : EfficientHigh.check ruleR08R boxR08R = true := by decide +kernel

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08R boxR08R).symm.trans geometryR08R) hit

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08 8 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : stationaryView.lookup (270,11317,3,0) = some boxR08 := by native_decide

def boxR09 : Box := [(4716158501352293,9432317002704587),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(-16318180760227671,-13598483966856393),(0,4305441243766194),(-16318180760227671,-13598483966856393),(4305441243766194,8610882487532388),(-10878787173485114,-8159090380113836),(0,2152720621883097)]

def boxR09L : Box := [(4716158501352293,9432317002704587),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(-16318180760227671,-13598483966856393),(0,4305441243766194),(-16318180760227671,-13598483966856393),(4305441243766194,8610882487532388),(-10878787173485114,-9518938776799475),(0,2152720621883097)]

def ruleR09L : FullHigh.Rule := .corner [⟨⟨43335960547983104,[4, 12, 9, 2, 3, 1]⟩,.terminal⟩,⟨⟨28721633489944832,[9, 2, 1, 4, 12]⟩,.terminal⟩] .done

theorem geometryR09L : EfficientHigh.check ruleR09L boxR09L = true := by decide +kernel

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09L boxR09L).symm.trans geometryR09L) hit

def boxR09R : Box := [(4716158501352293,9432317002704587),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(-16318180760227671,-13598483966856393),(0,4305441243766194),(-16318180760227671,-13598483966856393),(4305441243766194,8610882487532388),(-9518938776799475,-8159090380113836),(0,2152720621883097)]

def boxR09RL : Box := [(4716158501352293,9432317002704587),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(-16318180760227671,-13598483966856393),(0,2152720621883097),(-16318180760227671,-13598483966856393),(4305441243766194,8610882487532388),(-9518938776799475,-8159090380113836),(0,2152720621883097)]

def ruleR09RL : FullHigh.Rule := .corner [⟨⟨43335960547983104,[4, 12, 9, 2, 3, 1]⟩,.terminal⟩,⟨⟨28721633489944832,[9, 2, 1, 4, 12]⟩,.terminal⟩] .done

theorem geometryR09RL : EfficientHigh.check ruleR09RL boxR09RL = true := by decide +kernel

theorem areaR09RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RL boxR09RL).symm.trans geometryR09RL) hit

def boxR09RR : Box := [(4716158501352293,9432317002704587),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(-16318180760227671,-13598483966856393),(2152720621883097,4305441243766194),(-16318180760227671,-13598483966856393),(4305441243766194,8610882487532388),(-9518938776799475,-8159090380113836),(0,2152720621883097)]

def boxR09RRL : Box := [(4716158501352293,9432317002704587),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(-16318180760227671,-13598483966856393),(2152720621883097,4305441243766194),(-16318180760227671,-13598483966856393),(4305441243766194,8610882487532388),(-9518938776799475,-8839014578456656),(0,2152720621883097)]

def ruleR09RRL : FullHigh.Rule := .corner [⟨⟨43335960547983104,[4, 12, 9, 2, 3, 1]⟩,.terminal⟩,⟨⟨28721633489944832,[9, 2, 1, 4, 12]⟩,.terminal⟩] .done

theorem geometryR09RRL : EfficientHigh.check ruleR09RRL boxR09RRL = true := by decide +kernel

theorem areaR09RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RRL boxR09RRL).symm.trans geometryR09RRL) hit

def boxR09RRR : Box := [(4716158501352293,9432317002704587),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(-16318180760227671,-13598483966856393),(2152720621883097,4305441243766194),(-16318180760227671,-13598483966856393),(4305441243766194,8610882487532388),(-8839014578456656,-8159090380113836),(0,2152720621883097)]

def boxR09RRRL : Box := [(4716158501352293,9432317002704587),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(-16318180760227671,-13598483966856393),(2152720621883097,4305441243766194),(-16318180760227671,-13598483966856393),(4305441243766194,6458161865649291),(-8839014578456656,-8159090380113836),(0,2152720621883097)]

def ruleR09RRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 8, 3, 1, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR09RRRL : EfficientHigh.check ruleR09RRRL boxR09RRRL = true := by decide +kernel

theorem areaR09RRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RRRL boxR09RRRL).symm.trans geometryR09RRRL) hit

def boxR09RRRR : Box := [(4716158501352293,9432317002704587),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(-16318180760227671,-13598483966856393),(2152720621883097,4305441243766194),(-16318180760227671,-13598483966856393),(6458161865649291,8610882487532388),(-8839014578456656,-8159090380113836),(0,2152720621883097)]

def ruleR09RRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 3, 1, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR09RRRR : EfficientHigh.check ruleR09RRRR boxR09RRRR = true := by decide +kernel

theorem areaR09RRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RRRR boxR09RRRR).symm.trans geometryR09RRRR) hit

theorem areaR09RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09RRR 6 hit with left | right
  · exact areaR09RRRL p w left
  · exact areaR09RRRR p w right

theorem areaR09RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09RR 7 hit with left | right
  · exact areaR09RRL p w left
  · exact areaR09RRR p w right

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09R 4 hit with left | right
  · exact areaR09RL p w left
  · exact areaR09RR p w right

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09 7 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : stationaryView.lookup (270,11595,2,0) = some boxR09 := by native_decide

def boxR10 : Box := [(4716158501352293,9432317002704587),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(-16318180760227671,-13598483966856393),(0,4305441243766194),(-13598483966856393,-10878787173485114),(4305441243766194,8610882487532388),(-10878787173485114,-8159090380113836),(0,2152720621883097)]

def boxR10L : Box := [(4716158501352293,9432317002704587),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(-16318180760227671,-13598483966856393),(0,4305441243766194),(-13598483966856393,-10878787173485114),(4305441243766194,8610882487532388),(-10878787173485114,-9518938776799475),(0,2152720621883097)]

def ruleR10L : FullHigh.Rule := .corner [⟨⟨43335960547983104,[4, 12, 9, 2, 3, 1]⟩,.terminal⟩,⟨⟨28721633489944832,[9, 2, 1, 4, 12]⟩,.terminal⟩] .done

theorem geometryR10L : EfficientHigh.check ruleR10L boxR10L = true := by decide +kernel

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10L boxR10L).symm.trans geometryR10L) hit

def boxR10R : Box := [(4716158501352293,9432317002704587),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(-16318180760227671,-13598483966856393),(0,4305441243766194),(-13598483966856393,-10878787173485114),(4305441243766194,8610882487532388),(-9518938776799475,-8159090380113836),(0,2152720621883097)]

def boxR10RL : Box := [(4716158501352293,9432317002704587),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(-16318180760227671,-13598483966856393),(0,2152720621883097),(-13598483966856393,-10878787173485114),(4305441243766194,8610882487532388),(-9518938776799475,-8159090380113836),(0,2152720621883097)]

def ruleR10RL : FullHigh.Rule := .corner [⟨⟨43335960547983104,[4, 12, 9, 2, 3, 1]⟩,.terminal⟩,⟨⟨28721633489944832,[9, 2, 1, 4, 12]⟩,.terminal⟩] .done

theorem geometryR10RL : EfficientHigh.check ruleR10RL boxR10RL = true := by decide +kernel

theorem areaR10RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RL boxR10RL).symm.trans geometryR10RL) hit

def boxR10RR : Box := [(4716158501352293,9432317002704587),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(-16318180760227671,-13598483966856393),(2152720621883097,4305441243766194),(-13598483966856393,-10878787173485114),(4305441243766194,8610882487532388),(-9518938776799475,-8159090380113836),(0,2152720621883097)]

def ruleR10RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 8, 3, 1, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR10RR : EfficientHigh.check ruleR10RR boxR10RR = true := by decide +kernel

theorem areaR10RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RR boxR10RR).symm.trans geometryR10RR) hit

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10R 4 hit with left | right
  · exact areaR10RL p w left
  · exact areaR10RR p w right

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10 7 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : stationaryView.lookup (270,11595,3,0) = some boxR10 := by native_decide

def boxR11 : Box := [(4716158501352293,9432317002704587),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(-17678029156913310,-16318180760227671),(0,1076360310941548),(-16318180760227671,-13598483966856393),(0,4305441243766194),(-2719696793371279,0),(0,3442188384888056)]

def ruleR11 : FullHigh.Rule := .corner [⟨⟨48884366954421504,[2, 3, 1, 11, 4, 7, 0]⟩,.terminal⟩,⟨⟨23173227083506432,[0, 2, 8, 3, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR11 : EfficientHigh.check ruleR11 boxR11 = true := by decide +kernel

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11 boxR11).symm.trans geometryR11) hit

theorem source_R11 : stationaryView.lookup (270,12351,5,0) = some boxR11 := by native_decide

def boxR12 : Box := [(4716158501352293,9432317002704587),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(-17678029156913310,-16318180760227671),(0,1076360310941548),(-13598483966856393,-10878787173485114),(0,4305441243766194),(-2719696793371279,0),(0,3442188384888056)]

def boxR12L : Box := [(4716158501352293,7074237752028440),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(-17678029156913310,-16318180760227671),(0,1076360310941548),(-13598483966856393,-10878787173485114),(0,4305441243766194),(-2719696793371279,0),(0,3442188384888056)]

def ruleR12L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 4]⟩,.terminal⟩] .done

theorem geometryR12L : EfficientHigh.check ruleR12L boxR12L = true := by decide +kernel

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12L boxR12L).symm.trans geometryR12L) hit

def boxR12R : Box := [(7074237752028440,9432317002704587),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(-17678029156913310,-16318180760227671),(0,1076360310941548),(-13598483966856393,-10878787173485114),(0,4305441243766194),(-2719696793371279,0),(0,3442188384888056)]

def boxR12RL : Box := [(7074237752028440,9432317002704587),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(-17678029156913310,-16318180760227671),(0,538180155470774),(-13598483966856393,-10878787173485114),(0,4305441243766194),(-2719696793371279,0),(0,3442188384888056)]

def ruleR12RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 4]⟩,.terminal⟩] .done

theorem geometryR12RL : EfficientHigh.check ruleR12RL boxR12RL = true := by decide +kernel

theorem areaR12RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RL boxR12RL).symm.trans geometryR12RL) hit

def boxR12RR : Box := [(7074237752028440,9432317002704587),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(-17678029156913310,-16318180760227671),(538180155470774,1076360310941548),(-13598483966856393,-10878787173485114),(0,4305441243766194),(-2719696793371279,0),(0,3442188384888056)]

def boxR12RRL : Box := [(7074237752028440,8253277377366513),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(-17678029156913310,-16318180760227671),(538180155470774,1076360310941548),(-13598483966856393,-10878787173485114),(0,4305441243766194),(-2719696793371279,0),(0,3442188384888056)]

def ruleR12RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 4]⟩,.terminal⟩] .done

theorem geometryR12RRL : EfficientHigh.check ruleR12RRL boxR12RRL = true := by decide +kernel

theorem areaR12RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RRL boxR12RRL).symm.trans geometryR12RRL) hit

def boxR12RRR : Box := [(8253277377366513,9432317002704587),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(-17678029156913310,-16318180760227671),(538180155470774,1076360310941548),(-13598483966856393,-10878787173485114),(0,4305441243766194),(-2719696793371279,0),(0,3442188384888056)]

def boxR12RRRL : Box := [(8253277377366513,9432317002704587),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(-17678029156913310,-16318180760227671),(538180155470774,1076360310941548),(-13598483966856393,-10878787173485114),(0,2152720621883097),(-2719696793371279,0),(0,3442188384888056)]

def ruleR12RRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 5, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR12RRRL : EfficientHigh.check ruleR12RRRL boxR12RRRL = true := by decide +kernel

theorem areaR12RRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RRRL boxR12RRRL).symm.trans geometryR12RRRL) hit

def boxR12RRRR : Box := [(8253277377366513,9432317002704587),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(-17678029156913310,-16318180760227671),(538180155470774,1076360310941548),(-13598483966856393,-10878787173485114),(2152720621883097,4305441243766194),(-2719696793371279,0),(0,3442188384888056)]

def ruleR12RRRR : FullHigh.Rule := .corner [⟨⟨23943906148619520,[0, 2, 3, 1, 4]⟩,.terminal⟩,⟨⟨19882354183981568,[3, 1, 11, 4, 7, 0, 2]⟩,.terminal⟩,⟨⟨28231333705326848,[0, 2, 3, 1, 11, 6, 4]⟩,.terminal⟩] .done

theorem geometryR12RRRR : EfficientHigh.check ruleR12RRRR boxR12RRRR = true := by decide +kernel

theorem areaR12RRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RRRR boxR12RRRR).symm.trans geometryR12RRRR) hit

theorem areaR12RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12RRR 6 hit with left | right
  · exact areaR12RRRL p w left
  · exact areaR12RRRR p w right

theorem areaR12RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12RR 0 hit with left | right
  · exact areaR12RRL p w left
  · exact areaR12RRR p w right

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12R 4 hit with left | right
  · exact areaR12RL p w left
  · exact areaR12RR p w right

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12 0 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : stationaryView.lookup (270,12351,7,0) = some boxR12 := by native_decide

def boxR13 : Box := [(8253277377366513,9432317002704587),(127336279536511924,134410517288540364),(0,7074237752028440),(-9518938776799475,-8159090380113836),(1614540466412322,2152720621883097),(-13598483966856393,-10878787173485114),(2152720621883097,4305441243766194),(-2719696793371279,0),(0,4305441243766194)]

def boxR13L : Box := [(8253277377366513,9432317002704587),(127336279536511924,134410517288540364),(0,7074237752028440),(-9518938776799475,-8159090380113836),(1614540466412322,1883630544147709),(-13598483966856393,-10878787173485114),(2152720621883097,4305441243766194),(-2719696793371279,0),(0,4305441243766194)]

def ruleR13L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 4]⟩,.terminal⟩] .done

theorem geometryR13L : EfficientHigh.check ruleR13L boxR13L = true := by decide +kernel

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13L boxR13L).symm.trans geometryR13L) hit

def boxR13R : Box := [(8253277377366513,9432317002704587),(127336279536511924,134410517288540364),(0,7074237752028440),(-9518938776799475,-8159090380113836),(1883630544147709,2152720621883097),(-13598483966856393,-10878787173485114),(2152720621883097,4305441243766194),(-2719696793371279,0),(0,4305441243766194)]

def boxR13RL : Box := [(8253277377366513,9432317002704587),(127336279536511924,134410517288540364),(0,7074237752028440),(-9518938776799475,-8839014578456656),(1883630544147709,2152720621883097),(-13598483966856393,-10878787173485114),(2152720621883097,4305441243766194),(-2719696793371279,0),(0,4305441243766194)]

def ruleR13RL : FullHigh.Rule := .corner [⟨⟨37120716926280448,[4, 7, 0, 2, 5, 3, 10, 11]⟩,.terminal⟩,⟨⟨34936877111647488,[4, 7, 0, 2, 5, 3, 10, 1]⟩,.terminal⟩] .done

theorem geometryR13RL : EfficientHigh.check ruleR13RL boxR13RL = true := by decide +kernel

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RL boxR13RL).symm.trans geometryR13RL) hit

def boxR13RR : Box := [(8253277377366513,9432317002704587),(127336279536511924,134410517288540364),(0,7074237752028440),(-8839014578456656,-8159090380113836),(1883630544147709,2152720621883097),(-13598483966856393,-10878787173485114),(2152720621883097,4305441243766194),(-2719696793371279,0),(0,4305441243766194)]

def boxR13RRL : Box := [(8253277377366513,9432317002704587),(127336279536511924,134410517288540364),(0,7074237752028440),(-8839014578456656,-8499052479285246),(1883630544147709,2152720621883097),(-13598483966856393,-10878787173485114),(2152720621883097,4305441243766194),(-2719696793371279,0),(0,4305441243766194)]

def boxR13RRLL : Box := [(8253277377366513,9432317002704587),(127336279536511924,134410517288540364),(0,7074237752028440),(-8839014578456656,-8499052479285246),(1883630544147709,2152720621883097),(-13598483966856393,-10878787173485114),(2152720621883097,4305441243766194),(-2719696793371279,0),(0,2152720621883097)]

def boxR13RRLLL : Box := [(8253277377366513,8842797190035550),(127336279536511924,134410517288540364),(0,7074237752028440),(-8839014578456656,-8499052479285246),(1883630544147709,2152720621883097),(-13598483966856393,-10878787173485114),(2152720621883097,4305441243766194),(-2719696793371279,0),(0,2152720621883097)]

def ruleR13RRLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 4]⟩,.terminal⟩] .done

theorem geometryR13RRLLL : EfficientHigh.check ruleR13RRLLL boxR13RRLLL = true := by decide +kernel

theorem areaR13RRLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RRLLL boxR13RRLLL).symm.trans geometryR13RRLLL) hit

def boxR13RRLLR : Box := [(8842797190035550,9432317002704587),(127336279536511924,134410517288540364),(0,7074237752028440),(-8839014578456656,-8499052479285246),(1883630544147709,2152720621883097),(-13598483966856393,-10878787173485114),(2152720621883097,4305441243766194),(-2719696793371279,0),(0,2152720621883097)]

def boxR13RRLLRL : Box := [(8842797190035550,9432317002704587),(127336279536511924,130873398412526144),(0,7074237752028440),(-8839014578456656,-8499052479285246),(1883630544147709,2152720621883097),(-13598483966856393,-10878787173485114),(2152720621883097,4305441243766194),(-2719696793371279,0),(0,2152720621883097)]

def ruleR13RRLLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 10, 1, 4, 7]⟩,.terminal⟩] .done

theorem geometryR13RRLLRL : EfficientHigh.check ruleR13RRLLRL boxR13RRLLRL = true := by decide +kernel

theorem areaR13RRLLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRLLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RRLLRL boxR13RRLLRL).symm.trans geometryR13RRLLRL) hit

def boxR13RRLLRR : Box := [(8842797190035550,9432317002704587),(130873398412526144,134410517288540364),(0,7074237752028440),(-8839014578456656,-8499052479285246),(1883630544147709,2152720621883097),(-13598483966856393,-10878787173485114),(2152720621883097,4305441243766194),(-2719696793371279,0),(0,2152720621883097)]

def boxR13RRLLRRL : Box := [(8842797190035550,9432317002704587),(130873398412526144,134410517288540364),(0,3537118876014220),(-8839014578456656,-8499052479285246),(1883630544147709,2152720621883097),(-13598483966856393,-10878787173485114),(2152720621883097,4305441243766194),(-2719696793371279,0),(0,2152720621883097)]

def boxR13RRLLRRLL : Box := [(8842797190035550,9432317002704587),(130873398412526144,134410517288540364),(0,3537118876014220),(-8839014578456656,-8499052479285246),(1883630544147709,2152720621883097),(-13598483966856393,-12238635570170754),(2152720621883097,4305441243766194),(-2719696793371279,0),(0,2152720621883097)]

def ruleR13RRLLRRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 10, 1, 4, 7]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR13RRLLRRLL : EfficientHigh.check ruleR13RRLLRRLL boxR13RRLLRRLL = true := by decide +kernel

theorem areaR13RRLLRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRLLRRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RRLLRRLL boxR13RRLLRRLL).symm.trans geometryR13RRLLRRLL) hit

def boxR13RRLLRRLR : Box := [(8842797190035550,9432317002704587),(130873398412526144,134410517288540364),(0,3537118876014220),(-8839014578456656,-8499052479285246),(1883630544147709,2152720621883097),(-12238635570170754,-10878787173485114),(2152720621883097,4305441243766194),(-2719696793371279,0),(0,2152720621883097)]

def ruleR13RRLLRRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 10, 1, 4, 7]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] (.branch (2,1) .done .done)

theorem geometryR13RRLLRRLR : EfficientHigh.check ruleR13RRLLRRLR boxR13RRLLRRLR = true := by decide +kernel

theorem areaR13RRLLRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRLLRRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RRLLRRLR boxR13RRLLRRLR).symm.trans geometryR13RRLLRRLR) hit

theorem areaR13RRLLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRLLRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13RRLLRRL 5 hit with left | right
  · exact areaR13RRLLRRLL p w left
  · exact areaR13RRLLRRLR p w right

def boxR13RRLLRRR : Box := [(8842797190035550,9432317002704587),(130873398412526144,134410517288540364),(3537118876014220,7074237752028440),(-8839014578456656,-8499052479285246),(1883630544147709,2152720621883097),(-13598483966856393,-10878787173485114),(2152720621883097,4305441243766194),(-2719696793371279,0),(0,2152720621883097)]

def ruleR13RRLLRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 3, 10, 1, 11, 4, 7]⟩,.terminal⟩] .done

theorem geometryR13RRLLRRR : EfficientHigh.check ruleR13RRLLRRR boxR13RRLLRRR = true := by decide +kernel

theorem areaR13RRLLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRLLRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RRLLRRR boxR13RRLLRRR).symm.trans geometryR13RRLLRRR) hit

theorem areaR13RRLLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRLLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13RRLLRR 2 hit with left | right
  · exact areaR13RRLLRRL p w left
  · exact areaR13RRLLRRR p w right

theorem areaR13RRLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRLLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13RRLLR 1 hit with left | right
  · exact areaR13RRLLRL p w left
  · exact areaR13RRLLRR p w right

theorem areaR13RRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13RRLL 0 hit with left | right
  · exact areaR13RRLLL p w left
  · exact areaR13RRLLR p w right

def boxR13RRLR : Box := [(8253277377366513,9432317002704587),(127336279536511924,134410517288540364),(0,7074237752028440),(-8839014578456656,-8499052479285246),(1883630544147709,2152720621883097),(-13598483966856393,-10878787173485114),(2152720621883097,4305441243766194),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR13RRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 3, 1, 4, 7]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR13RRLR : EfficientHigh.check ruleR13RRLR boxR13RRLR = true := by decide +kernel

theorem areaR13RRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RRLR boxR13RRLR).symm.trans geometryR13RRLR) hit

theorem areaR13RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13RRL 8 hit with left | right
  · exact areaR13RRLL p w left
  · exact areaR13RRLR p w right

def boxR13RRR : Box := [(8253277377366513,9432317002704587),(127336279536511924,134410517288540364),(0,7074237752028440),(-8499052479285246,-8159090380113836),(1883630544147709,2152720621883097),(-13598483966856393,-10878787173485114),(2152720621883097,4305441243766194),(-2719696793371279,0),(0,4305441243766194)]

def ruleR13RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 4]⟩,.terminal⟩] .done

theorem geometryR13RRR : EfficientHigh.check ruleR13RRR boxR13RRR = true := by decide +kernel

theorem areaR13RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RRR boxR13RRR).symm.trans geometryR13RRR) hit

theorem areaR13RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13RR 3 hit with left | right
  · exact areaR13RRL p w left
  · exact areaR13RRR p w right

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13R 3 hit with left | right
  · exact areaR13RL p w left
  · exact areaR13RR p w right

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13 4 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : stationaryView.lookup (270,12372,0,0) = some boxR13 := by native_decide

def boxR14 : Box := [(4716158501352293,9432317002704587),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(-9518938776799475,-8159090380113836),(1076360310941548,2152720621883097),(-13598483966856393,-10878787173485114),(0,4305441243766194),(-2719696793371279,0),(0,4305441243766194)]

def boxR14L : Box := [(4716158501352293,9432317002704587),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(-9518938776799475,-8159090380113836),(1076360310941548,1614540466412322),(-13598483966856393,-10878787173485114),(0,4305441243766194),(-2719696793371279,0),(0,4305441243766194)]

def ruleR14L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 4]⟩,.terminal⟩] .done

theorem geometryR14L : EfficientHigh.check ruleR14L boxR14L = true := by decide +kernel

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14L boxR14L).symm.trans geometryR14L) hit

def boxR14R : Box := [(4716158501352293,9432317002704587),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(-9518938776799475,-8159090380113836),(1614540466412322,2152720621883097),(-13598483966856393,-10878787173485114),(0,4305441243766194),(-2719696793371279,0),(0,4305441243766194)]

def boxR14RL : Box := [(4716158501352293,7074237752028440),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(-9518938776799475,-8159090380113836),(1614540466412322,2152720621883097),(-13598483966856393,-10878787173485114),(0,4305441243766194),(-2719696793371279,0),(0,4305441243766194)]

def ruleR14RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 4]⟩,.terminal⟩] .done

theorem geometryR14RL : EfficientHigh.check ruleR14RL boxR14RL = true := by decide +kernel

theorem areaR14RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RL boxR14RL).symm.trans geometryR14RL) hit

def boxR14RR : Box := [(7074237752028440,9432317002704587),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(-9518938776799475,-8159090380113836),(1614540466412322,2152720621883097),(-13598483966856393,-10878787173485114),(0,4305441243766194),(-2719696793371279,0),(0,4305441243766194)]

def boxR14RRL : Box := [(7074237752028440,8253277377366513),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(-9518938776799475,-8159090380113836),(1614540466412322,2152720621883097),(-13598483966856393,-10878787173485114),(0,4305441243766194),(-2719696793371279,0),(0,4305441243766194)]

def ruleR14RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 4]⟩,.terminal⟩] .done

theorem geometryR14RRL : EfficientHigh.check ruleR14RRL boxR14RRL = true := by decide +kernel

theorem areaR14RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RRL boxR14RRL).symm.trans geometryR14RRL) hit

def boxR14RRR : Box := [(8253277377366513,9432317002704587),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(-9518938776799475,-8159090380113836),(1614540466412322,2152720621883097),(-13598483966856393,-10878787173485114),(0,4305441243766194),(-2719696793371279,0),(0,4305441243766194)]

def boxR14RRRL : Box := [(8253277377366513,9432317002704587),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(-9518938776799475,-8159090380113836),(1614540466412322,2152720621883097),(-13598483966856393,-10878787173485114),(0,2152720621883097),(-2719696793371279,0),(0,4305441243766194)]

def ruleR14RRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 1, 11, 4, 7]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR14RRRL : EfficientHigh.check ruleR14RRRL boxR14RRRL = true := by decide +kernel

theorem areaR14RRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RRRL boxR14RRRL).symm.trans geometryR14RRRL) hit

def boxR14RRRR : Box := [(8253277377366513,9432317002704587),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(-9518938776799475,-8159090380113836),(1614540466412322,2152720621883097),(-13598483966856393,-10878787173485114),(2152720621883097,4305441243766194),(-2719696793371279,0),(0,4305441243766194)]

def ruleR14RRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 11, 4, 7]⟩,.terminal⟩] (.branch (2,1) (.branch (2,3) (.branch (1,0) .done (.branch (2,0) (.branch (1,1) .done .done) .done)) .done) .done)

theorem geometryR14RRRR : EfficientHigh.check ruleR14RRRR boxR14RRRR = true := by decide +kernel

theorem areaR14RRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RRRR boxR14RRRR).symm.trans geometryR14RRRR) hit

theorem areaR14RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR14RRR 6 hit with left | right
  · exact areaR14RRRL p w left
  · exact areaR14RRRR p w right

theorem areaR14RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR14RR 0 hit with left | right
  · exact areaR14RRL p w left
  · exact areaR14RRR p w right

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR14R 0 hit with left | right
  · exact areaR14RL p w left
  · exact areaR14RR p w right

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR14 4 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : stationaryView.lookup (270,12372,2,0) = some boxR14 := by native_decide

def boxR15 : Box := [(4716158501352293,9432317002704587),(134410517288540364,141484755040568805),(0,7074237752028440),(-9518938776799475,-8159090380113836),(1076360310941548,2152720621883097),(-10878787173485114,-8159090380113836),(355243938606,4305441243766194),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR15L : Box := [(4716158501352293,9432317002704587),(134410517288540364,141484755040568805),(0,7074237752028440),(-9518938776799475,-8159090380113836),(1076360310941548,1614540466412322),(-10878787173485114,-8159090380113836),(355243938606,4305441243766194),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR15L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 4]⟩,.terminal⟩] .done

theorem geometryR15L : EfficientHigh.check ruleR15L boxR15L = true := by decide +kernel

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15L boxR15L).symm.trans geometryR15L) hit

def boxR15R : Box := [(4716158501352293,9432317002704587),(134410517288540364,141484755040568805),(0,7074237752028440),(-9518938776799475,-8159090380113836),(1614540466412322,2152720621883097),(-10878787173485114,-8159090380113836),(355243938606,4305441243766194),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR15RL : Box := [(4716158501352293,7074237752028440),(134410517288540364,141484755040568805),(0,7074237752028440),(-9518938776799475,-8159090380113836),(1614540466412322,2152720621883097),(-10878787173485114,-8159090380113836),(355243938606,4305441243766194),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR15RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 4]⟩,.terminal⟩] .done

theorem geometryR15RL : EfficientHigh.check ruleR15RL boxR15RL = true := by decide +kernel

theorem areaR15RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RL boxR15RL).symm.trans geometryR15RL) hit

def boxR15RR : Box := [(7074237752028440,9432317002704587),(134410517288540364,141484755040568805),(0,7074237752028440),(-9518938776799475,-8159090380113836),(1614540466412322,2152720621883097),(-10878787173485114,-8159090380113836),(355243938606,4305441243766194),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR15RRL : Box := [(7074237752028440,8253277377366513),(134410517288540364,141484755040568805),(0,7074237752028440),(-9518938776799475,-8159090380113836),(1614540466412322,2152720621883097),(-10878787173485114,-8159090380113836),(355243938606,4305441243766194),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR15RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 4]⟩,.terminal⟩] .done

theorem geometryR15RRL : EfficientHigh.check ruleR15RRL boxR15RRL = true := by decide +kernel

theorem areaR15RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RRL boxR15RRL).symm.trans geometryR15RRL) hit

def boxR15RRR : Box := [(8253277377366513,9432317002704587),(134410517288540364,141484755040568805),(0,7074237752028440),(-9518938776799475,-8159090380113836),(1614540466412322,2152720621883097),(-10878787173485114,-8159090380113836),(355243938606,4305441243766194),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR15RRRL : Box := [(8253277377366513,9432317002704587),(134410517288540364,141484755040568805),(0,7074237752028440),(-9518938776799475,-8159090380113836),(1614540466412322,2152720621883097),(-10878787173485114,-8159090380113836),(355243938606,4305441243766194),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR15RRRLL : Box := [(8253277377366513,9432317002704587),(134410517288540364,141484755040568805),(0,7074237752028440),(-9518938776799475,-8159090380113836),(1614540466412322,1883630544147709),(-10878787173485114,-8159090380113836),(355243938606,4305441243766194),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR15RRRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 4]⟩,.terminal⟩] .done

theorem geometryR15RRRLL : EfficientHigh.check ruleR15RRRLL boxR15RRRLL = true := by decide +kernel

theorem areaR15RRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RRRLL boxR15RRRLL).symm.trans geometryR15RRRLL) hit

def boxR15RRRLR : Box := [(8253277377366513,9432317002704587),(134410517288540364,141484755040568805),(0,7074237752028440),(-9518938776799475,-8159090380113836),(1883630544147709,2152720621883097),(-10878787173485114,-8159090380113836),(355243938606,4305441243766194),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR15RRRLRL : Box := [(8253277377366513,9432317002704587),(134410517288540364,141484755040568805),(0,7074237752028440),(-9518938776799475,-8839014578456656),(1883630544147709,2152720621883097),(-10878787173485114,-8159090380113836),(355243938606,4305441243766194),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR15RRRLRLL : Box := [(8253277377366513,9432317002704587),(134410517288540364,141484755040568805),(0,7074237752028440),(-9518938776799475,-9178976677628066),(1883630544147709,2152720621883097),(-10878787173485114,-8159090380113836),(355243938606,4305441243766194),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR15RRRLRLLL : Box := [(8253277377366513,9432317002704587),(134410517288540364,141484755040568805),(0,7074237752028440),(-9518938776799475,-9178976677628066),(1883630544147709,2152720621883097),(-10878787173485114,-8159090380113836),(355243938606,2152898243852400),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR15RRRLRLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 10, 1, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR15RRRLRLLL : EfficientHigh.check ruleR15RRRLRLLL boxR15RRRLRLLL = true := by decide +kernel

theorem areaR15RRRLRLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRRLRLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RRRLRLLL boxR15RRRLRLLL).symm.trans geometryR15RRRLRLLL) hit

def boxR15RRRLRLLR : Box := [(8253277377366513,9432317002704587),(134410517288540364,141484755040568805),(0,7074237752028440),(-9518938776799475,-9178976677628066),(1883630544147709,2152720621883097),(-10878787173485114,-8159090380113836),(2152898243852400,4305441243766194),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR15RRRLRLLRL : Box := [(8253277377366513,8842797190035550),(134410517288540364,141484755040568805),(0,7074237752028440),(-9518938776799475,-9178976677628066),(1883630544147709,2152720621883097),(-10878787173485114,-8159090380113836),(2152898243852400,4305441243766194),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR15RRRLRLLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 4]⟩,.terminal⟩] .done

theorem geometryR15RRRLRLLRL : EfficientHigh.check ruleR15RRRLRLLRL boxR15RRRLRLLRL = true := by decide +kernel

theorem areaR15RRRLRLLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRRLRLLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RRRLRLLRL boxR15RRRLRLLRL).symm.trans geometryR15RRRLRLLRL) hit

def boxR15RRRLRLLRR : Box := [(8842797190035550,9432317002704587),(134410517288540364,141484755040568805),(0,7074237752028440),(-9518938776799475,-9178976677628066),(1883630544147709,2152720621883097),(-10878787173485114,-8159090380113836),(2152898243852400,4305441243766194),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR15RRRLRLLRRL : Box := [(8842797190035550,9432317002704587),(134410517288540364,137947636164554584),(0,7074237752028440),(-9518938776799475,-9178976677628066),(1883630544147709,2152720621883097),(-10878787173485114,-8159090380113836),(2152898243852400,4305441243766194),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR15RRRLRLLRRLL : Box := [(8842797190035550,9432317002704587),(134410517288540364,137947636164554584),(0,3537118876014220),(-9518938776799475,-9178976677628066),(1883630544147709,2152720621883097),(-10878787173485114,-8159090380113836),(2152898243852400,4305441243766194),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR15RRRLRLLRRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 10, 1, 6, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR15RRRLRLLRRLL : EfficientHigh.check ruleR15RRRLRLLRRLL boxR15RRRLRLLRRLL = true := by decide +kernel

theorem areaR15RRRLRLLRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRRLRLLRRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RRRLRLLRRLL boxR15RRRLRLLRRLL).symm.trans geometryR15RRRLRLLRRLL) hit

def boxR15RRRLRLLRRLR : Box := [(8842797190035550,9432317002704587),(134410517288540364,137947636164554584),(3537118876014220,7074237752028440),(-9518938776799475,-9178976677628066),(1883630544147709,2152720621883097),(-10878787173485114,-8159090380113836),(2152898243852400,4305441243766194),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR15RRRLRLLRRLRL : Box := [(8842797190035550,9432317002704587),(134410517288540364,137947636164554584),(3537118876014220,7074237752028440),(-9518938776799475,-9178976677628066),(1883630544147709,2152720621883097),(-10878787173485114,-9518938776799475),(2152898243852400,4305441243766194),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR15RRRLRLLRRLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 8, 3, 10, 1, 4, 7, 12]⟩,(.cut 2 7 true (.side 8 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR15RRRLRLLRRLRL : EfficientHigh.check ruleR15RRRLRLLRRLRL boxR15RRRLRLLRRLRL = true := by decide +kernel

theorem areaR15RRRLRLLRRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRRLRLLRRLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RRRLRLLRRLRL boxR15RRRLRLLRRLRL).symm.trans geometryR15RRRLRLLRRLRL) hit

def boxR15RRRLRLLRRLRR : Box := [(8842797190035550,9432317002704587),(134410517288540364,137947636164554584),(3537118876014220,7074237752028440),(-9518938776799475,-9178976677628066),(1883630544147709,2152720621883097),(-9518938776799475,-8159090380113836),(2152898243852400,4305441243766194),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR15RRRLRLLRRLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 8, 3, 10, 1, 6, 4, 12]⟩,(.cut 2 7 true (.side 8 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR15RRRLRLLRRLRR : EfficientHigh.check ruleR15RRRLRLLRRLRR boxR15RRRLRLLRRLRR = true := by decide +kernel

theorem areaR15RRRLRLLRRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRRLRLLRRLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RRRLRLLRRLRR boxR15RRRLRLLRRLRR).symm.trans geometryR15RRRLRLLRRLRR) hit

theorem areaR15RRRLRLLRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRRLRLLRRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15RRRLRLLRRLR 5 hit with left | right
  · exact areaR15RRRLRLLRRLRL p w left
  · exact areaR15RRRLRLLRRLRR p w right

theorem areaR15RRRLRLLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRRLRLLRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15RRRLRLLRRL 2 hit with left | right
  · exact areaR15RRRLRLLRRLL p w left
  · exact areaR15RRRLRLLRRLR p w right

def boxR15RRRLRLLRRR : Box := [(8842797190035550,9432317002704587),(137947636164554584,141484755040568805),(0,7074237752028440),(-9518938776799475,-9178976677628066),(1883630544147709,2152720621883097),(-10878787173485114,-8159090380113836),(2152898243852400,4305441243766194),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR15RRRLRLLRRRL : Box := [(8842797190035550,9432317002704587),(137947636164554584,141484755040568805),(0,3537118876014220),(-9518938776799475,-9178976677628066),(1883630544147709,2152720621883097),(-10878787173485114,-8159090380113836),(2152898243852400,4305441243766194),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR15RRRLRLLRRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 10, 1, 6, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR15RRRLRLLRRRL : EfficientHigh.check ruleR15RRRLRLLRRRL boxR15RRRLRLLRRRL = true := by decide +kernel

theorem areaR15RRRLRLLRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRRLRLLRRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RRRLRLLRRRL boxR15RRRLRLLRRRL).symm.trans geometryR15RRRLRLLRRRL) hit

def boxR15RRRLRLLRRRR : Box := [(8842797190035550,9432317002704587),(137947636164554584,141484755040568805),(3537118876014220,7074237752028440),(-9518938776799475,-9178976677628066),(1883630544147709,2152720621883097),(-10878787173485114,-8159090380113836),(2152898243852400,4305441243766194),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR15RRRLRLLRRRRL : Box := [(8842797190035550,9432317002704587),(137947636164554584,141484755040568805),(3537118876014220,7074237752028440),(-9518938776799475,-9178976677628066),(1883630544147709,2152720621883097),(-10878787173485114,-9518938776799475),(2152898243852400,4305441243766194),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR15RRRLRLLRRRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 8, 1, 6, 4, 7, 12]⟩,(.cut 2 6 true (.side 8 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR15RRRLRLLRRRRL : EfficientHigh.check ruleR15RRRLRLLRRRRL boxR15RRRLRLLRRRRL = true := by decide +kernel

theorem areaR15RRRLRLLRRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRRLRLLRRRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RRRLRLLRRRRL boxR15RRRLRLLRRRRL).symm.trans geometryR15RRRLRLLRRRRL) hit

def boxR15RRRLRLLRRRRR : Box := [(8842797190035550,9432317002704587),(137947636164554584,141484755040568805),(3537118876014220,7074237752028440),(-9518938776799475,-9178976677628066),(1883630544147709,2152720621883097),(-9518938776799475,-8159090380113836),(2152898243852400,4305441243766194),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR15RRRLRLLRRRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 8, 10, 1, 6, 4, 12]⟩,(.cut 2 6 true (.side 8 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR15RRRLRLLRRRRR : EfficientHigh.check ruleR15RRRLRLLRRRRR boxR15RRRLRLLRRRRR = true := by decide +kernel

theorem areaR15RRRLRLLRRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRRLRLLRRRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RRRLRLLRRRRR boxR15RRRLRLLRRRRR).symm.trans geometryR15RRRLRLLRRRRR) hit

theorem areaR15RRRLRLLRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRRLRLLRRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15RRRLRLLRRRR 5 hit with left | right
  · exact areaR15RRRLRLLRRRRL p w left
  · exact areaR15RRRLRLLRRRRR p w right

theorem areaR15RRRLRLLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRRLRLLRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15RRRLRLLRRR 2 hit with left | right
  · exact areaR15RRRLRLLRRRL p w left
  · exact areaR15RRRLRLLRRRR p w right

theorem areaR15RRRLRLLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRRLRLLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15RRRLRLLRR 1 hit with left | right
  · exact areaR15RRRLRLLRRL p w left
  · exact areaR15RRRLRLLRRR p w right

theorem areaR15RRRLRLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRRLRLLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15RRRLRLLR 0 hit with left | right
  · exact areaR15RRRLRLLRL p w left
  · exact areaR15RRRLRLLRR p w right

theorem areaR15RRRLRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRRLRLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15RRRLRLL 6 hit with left | right
  · exact areaR15RRRLRLLL p w left
  · exact areaR15RRRLRLLR p w right

def boxR15RRRLRLR : Box := [(8253277377366513,9432317002704587),(134410517288540364,141484755040568805),(0,7074237752028440),(-9178976677628066,-8839014578456656),(1883630544147709,2152720621883097),(-10878787173485114,-8159090380113836),(355243938606,4305441243766194),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR15RRRLRLRL : Box := [(8253277377366513,9432317002704587),(134410517288540364,141484755040568805),(0,7074237752028440),(-9178976677628066,-8839014578456656),(1883630544147709,2152720621883097),(-10878787173485114,-8159090380113836),(355243938606,2152898243852400),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR15RRRLRLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 1, 4]⟩,.terminal⟩] .done

theorem geometryR15RRRLRLRL : EfficientHigh.check ruleR15RRRLRLRL boxR15RRRLRLRL = true := by decide +kernel

theorem areaR15RRRLRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRRLRLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RRRLRLRL boxR15RRRLRLRL).symm.trans geometryR15RRRLRLRL) hit

def boxR15RRRLRLRR : Box := [(8253277377366513,9432317002704587),(134410517288540364,141484755040568805),(0,7074237752028440),(-9178976677628066,-8839014578456656),(1883630544147709,2152720621883097),(-10878787173485114,-8159090380113836),(2152898243852400,4305441243766194),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR15RRRLRLRRL : Box := [(8253277377366513,8842797190035550),(134410517288540364,141484755040568805),(0,7074237752028440),(-9178976677628066,-8839014578456656),(1883630544147709,2152720621883097),(-10878787173485114,-8159090380113836),(2152898243852400,4305441243766194),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR15RRRLRLRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 4]⟩,.terminal⟩] .done

theorem geometryR15RRRLRLRRL : EfficientHigh.check ruleR15RRRLRLRRL boxR15RRRLRLRRL = true := by decide +kernel

theorem areaR15RRRLRLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRRLRLRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RRRLRLRRL boxR15RRRLRLRRL).symm.trans geometryR15RRRLRLRRL) hit

def boxR15RRRLRLRRR : Box := [(8842797190035550,9432317002704587),(134410517288540364,141484755040568805),(0,7074237752028440),(-9178976677628066,-8839014578456656),(1883630544147709,2152720621883097),(-10878787173485114,-8159090380113836),(2152898243852400,4305441243766194),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR15RRRLRLRRRL : Box := [(8842797190035550,9432317002704587),(134410517288540364,137947636164554584),(0,7074237752028440),(-9178976677628066,-8839014578456656),(1883630544147709,2152720621883097),(-10878787173485114,-8159090380113836),(2152898243852400,4305441243766194),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR15RRRLRLRRRLL : Box := [(8842797190035550,9432317002704587),(134410517288540364,137947636164554584),(0,3537118876014220),(-9178976677628066,-8839014578456656),(1883630544147709,2152720621883097),(-10878787173485114,-8159090380113836),(2152898243852400,4305441243766194),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR15RRRLRLRRRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 10, 1, 6, 4, 12]⟩,(.rotate 7 .terminal)⟩] .done

theorem geometryR15RRRLRLRRRLL : EfficientHigh.check ruleR15RRRLRLRRRLL boxR15RRRLRLRRRLL = true := by decide +kernel

theorem areaR15RRRLRLRRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRRLRLRRRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RRRLRLRRRLL boxR15RRRLRLRRRLL).symm.trans geometryR15RRRLRLRRRLL) hit

def boxR15RRRLRLRRRLR : Box := [(8842797190035550,9432317002704587),(134410517288540364,137947636164554584),(3537118876014220,7074237752028440),(-9178976677628066,-8839014578456656),(1883630544147709,2152720621883097),(-10878787173485114,-8159090380113836),(2152898243852400,4305441243766194),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR15RRRLRLRRRLRL : Box := [(8842797190035550,9432317002704587),(134410517288540364,137947636164554584),(3537118876014220,7074237752028440),(-9178976677628066,-8839014578456656),(1883630544147709,2152720621883097),(-10878787173485114,-9518938776799475),(2152898243852400,4305441243766194),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR15RRRLRLRRRLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 8, 3, 10, 1, 4, 7, 12]⟩,(.cut 2 7 true (.side 8 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR15RRRLRLRRRLRL : EfficientHigh.check ruleR15RRRLRLRRRLRL boxR15RRRLRLRRRLRL = true := by decide +kernel

theorem areaR15RRRLRLRRRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRRLRLRRRLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RRRLRLRRRLRL boxR15RRRLRLRRRLRL).symm.trans geometryR15RRRLRLRRRLRL) hit

def boxR15RRRLRLRRRLRR : Box := [(8842797190035550,9432317002704587),(134410517288540364,137947636164554584),(3537118876014220,7074237752028440),(-9178976677628066,-8839014578456656),(1883630544147709,2152720621883097),(-9518938776799475,-8159090380113836),(2152898243852400,4305441243766194),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR15RRRLRLRRRLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 8, 3, 10, 1, 6, 4, 12]⟩,(.cut 2 7 true (.side 8 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR15RRRLRLRRRLRR : EfficientHigh.check ruleR15RRRLRLRRRLRR boxR15RRRLRLRRRLRR = true := by decide +kernel

theorem areaR15RRRLRLRRRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRRLRLRRRLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RRRLRLRRRLRR boxR15RRRLRLRRRLRR).symm.trans geometryR15RRRLRLRRRLRR) hit

theorem areaR15RRRLRLRRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRRLRLRRRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15RRRLRLRRRLR 5 hit with left | right
  · exact areaR15RRRLRLRRRLRL p w left
  · exact areaR15RRRLRLRRRLRR p w right

theorem areaR15RRRLRLRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRRLRLRRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15RRRLRLRRRL 2 hit with left | right
  · exact areaR15RRRLRLRRRLL p w left
  · exact areaR15RRRLRLRRRLR p w right

def boxR15RRRLRLRRRR : Box := [(8842797190035550,9432317002704587),(137947636164554584,141484755040568805),(0,7074237752028440),(-9178976677628066,-8839014578456656),(1883630544147709,2152720621883097),(-10878787173485114,-8159090380113836),(2152898243852400,4305441243766194),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR15RRRLRLRRRRL : Box := [(8842797190035550,9432317002704587),(137947636164554584,141484755040568805),(0,3537118876014220),(-9178976677628066,-8839014578456656),(1883630544147709,2152720621883097),(-10878787173485114,-8159090380113836),(2152898243852400,4305441243766194),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR15RRRLRLRRRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 10, 1, 6, 4, 12]⟩,(.rotate 7 .terminal)⟩] .done

theorem geometryR15RRRLRLRRRRL : EfficientHigh.check ruleR15RRRLRLRRRRL boxR15RRRLRLRRRRL = true := by decide +kernel

theorem areaR15RRRLRLRRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRRLRLRRRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RRRLRLRRRRL boxR15RRRLRLRRRRL).symm.trans geometryR15RRRLRLRRRRL) hit

def boxR15RRRLRLRRRRR : Box := [(8842797190035550,9432317002704587),(137947636164554584,141484755040568805),(3537118876014220,7074237752028440),(-9178976677628066,-8839014578456656),(1883630544147709,2152720621883097),(-10878787173485114,-8159090380113836),(2152898243852400,4305441243766194),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR15RRRLRLRRRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 8, 3, 10, 1, 6, 4, 12]⟩,(.cut 2 7 true (.side 8 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR15RRRLRLRRRRR : EfficientHigh.check ruleR15RRRLRLRRRRR boxR15RRRLRLRRRRR = true := by decide +kernel

theorem areaR15RRRLRLRRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRRLRLRRRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RRRLRLRRRRR boxR15RRRLRLRRRRR).symm.trans geometryR15RRRLRLRRRRR) hit

theorem areaR15RRRLRLRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRRLRLRRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15RRRLRLRRRR 2 hit with left | right
  · exact areaR15RRRLRLRRRRL p w left
  · exact areaR15RRRLRLRRRRR p w right

theorem areaR15RRRLRLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRRLRLRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15RRRLRLRRR 1 hit with left | right
  · exact areaR15RRRLRLRRRL p w left
  · exact areaR15RRRLRLRRRR p w right

theorem areaR15RRRLRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRRLRLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15RRRLRLRR 0 hit with left | right
  · exact areaR15RRRLRLRRL p w left
  · exact areaR15RRRLRLRRR p w right

theorem areaR15RRRLRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRRLRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15RRRLRLR 6 hit with left | right
  · exact areaR15RRRLRLRL p w left
  · exact areaR15RRRLRLRR p w right

theorem areaR15RRRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRRLRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15RRRLRL 3 hit with left | right
  · exact areaR15RRRLRLL p w left
  · exact areaR15RRRLRLR p w right

def boxR15RRRLRR : Box := [(8253277377366513,9432317002704587),(134410517288540364,141484755040568805),(0,7074237752028440),(-8839014578456656,-8159090380113836),(1883630544147709,2152720621883097),(-10878787173485114,-8159090380113836),(355243938606,4305441243766194),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR15RRRLRRL : Box := [(8253277377366513,9432317002704587),(134410517288540364,141484755040568805),(0,7074237752028440),(-8839014578456656,-8499052479285246),(1883630544147709,2152720621883097),(-10878787173485114,-8159090380113836),(355243938606,4305441243766194),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR15RRRLRRLL : Box := [(8253277377366513,9432317002704587),(134410517288540364,141484755040568805),(0,7074237752028440),(-8839014578456656,-8499052479285246),(1883630544147709,2152720621883097),(-10878787173485114,-8159090380113836),(355243938606,2152898243852400),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR15RRRLRRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 1, 4]⟩,.terminal⟩] .done

theorem geometryR15RRRLRRLL : EfficientHigh.check ruleR15RRRLRRLL boxR15RRRLRRLL = true := by decide +kernel

theorem areaR15RRRLRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRRLRRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RRRLRRLL boxR15RRRLRRLL).symm.trans geometryR15RRRLRRLL) hit

def boxR15RRRLRRLR : Box := [(8253277377366513,9432317002704587),(134410517288540364,141484755040568805),(0,7074237752028440),(-8839014578456656,-8499052479285246),(1883630544147709,2152720621883097),(-10878787173485114,-8159090380113836),(2152898243852400,4305441243766194),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR15RRRLRRLRL : Box := [(8253277377366513,8842797190035550),(134410517288540364,141484755040568805),(0,7074237752028440),(-8839014578456656,-8499052479285246),(1883630544147709,2152720621883097),(-10878787173485114,-8159090380113836),(2152898243852400,4305441243766194),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR15RRRLRRLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 4]⟩,.terminal⟩] .done

theorem geometryR15RRRLRRLRL : EfficientHigh.check ruleR15RRRLRRLRL boxR15RRRLRRLRL = true := by decide +kernel

theorem areaR15RRRLRRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRRLRRLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RRRLRRLRL boxR15RRRLRRLRL).symm.trans geometryR15RRRLRRLRL) hit

def boxR15RRRLRRLRR : Box := [(8842797190035550,9432317002704587),(134410517288540364,141484755040568805),(0,7074237752028440),(-8839014578456656,-8499052479285246),(1883630544147709,2152720621883097),(-10878787173485114,-8159090380113836),(2152898243852400,4305441243766194),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR15RRRLRRLRRL : Box := [(8842797190035550,9432317002704587),(134410517288540364,137947636164554584),(0,7074237752028440),(-8839014578456656,-8499052479285246),(1883630544147709,2152720621883097),(-10878787173485114,-8159090380113836),(2152898243852400,4305441243766194),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR15RRRLRRLRRLL : Box := [(8842797190035550,9432317002704587),(134410517288540364,137947636164554584),(0,3537118876014220),(-8839014578456656,-8499052479285246),(1883630544147709,2152720621883097),(-10878787173485114,-8159090380113836),(2152898243852400,4305441243766194),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR15RRRLRRLRRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 10, 1, 4, 12]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR15RRRLRRLRRLL : EfficientHigh.check ruleR15RRRLRRLRRLL boxR15RRRLRRLRRLL = true := by decide +kernel

theorem areaR15RRRLRRLRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRRLRRLRRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RRRLRRLRRLL boxR15RRRLRRLRRLL).symm.trans geometryR15RRRLRRLRRLL) hit

def boxR15RRRLRRLRRLR : Box := [(8842797190035550,9432317002704587),(134410517288540364,137947636164554584),(3537118876014220,7074237752028440),(-8839014578456656,-8499052479285246),(1883630544147709,2152720621883097),(-10878787173485114,-8159090380113836),(2152898243852400,4305441243766194),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR15RRRLRRLRRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 8, 3, 10, 1, 4, 7, 12]⟩,(.cut 2 7 true (.side 8 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩] (.branch (2,1) .done .done)

theorem geometryR15RRRLRRLRRLR : EfficientHigh.check ruleR15RRRLRRLRRLR boxR15RRRLRRLRRLR = true := by decide +kernel

theorem areaR15RRRLRRLRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRRLRRLRRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RRRLRRLRRLR boxR15RRRLRRLRRLR).symm.trans geometryR15RRRLRRLRRLR) hit

theorem areaR15RRRLRRLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRRLRRLRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15RRRLRRLRRL 2 hit with left | right
  · exact areaR15RRRLRRLRRLL p w left
  · exact areaR15RRRLRRLRRLR p w right

def boxR15RRRLRRLRRR : Box := [(8842797190035550,9432317002704587),(137947636164554584,141484755040568805),(0,7074237752028440),(-8839014578456656,-8499052479285246),(1883630544147709,2152720621883097),(-10878787173485114,-8159090380113836),(2152898243852400,4305441243766194),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR15RRRLRRLRRRL : Box := [(8842797190035550,9432317002704587),(137947636164554584,141484755040568805),(0,3537118876014220),(-8839014578456656,-8499052479285246),(1883630544147709,2152720621883097),(-10878787173485114,-8159090380113836),(2152898243852400,4305441243766194),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR15RRRLRRLRRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 10, 1, 6, 4, 12]⟩,(.rotate 7 .terminal)⟩] .done

theorem geometryR15RRRLRRLRRRL : EfficientHigh.check ruleR15RRRLRRLRRRL boxR15RRRLRRLRRRL = true := by decide +kernel

theorem areaR15RRRLRRLRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRRLRRLRRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RRRLRRLRRRL boxR15RRRLRRLRRRL).symm.trans geometryR15RRRLRRLRRRL) hit

def boxR15RRRLRRLRRRR : Box := [(8842797190035550,9432317002704587),(137947636164554584,141484755040568805),(3537118876014220,7074237752028440),(-8839014578456656,-8499052479285246),(1883630544147709,2152720621883097),(-10878787173485114,-8159090380113836),(2152898243852400,4305441243766194),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR15RRRLRRLRRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 8, 3, 10, 1, 6, 4, 12]⟩,(.cut 2 7 true (.side 8 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩] (.branch (1,0) (.branch (2,0) .done (.branch (2,3) .done (.branch (1,3) .done .done))) .done)

theorem geometryR15RRRLRRLRRRR : EfficientHigh.check ruleR15RRRLRRLRRRR boxR15RRRLRRLRRRR = true := by decide +kernel

theorem areaR15RRRLRRLRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRRLRRLRRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RRRLRRLRRRR boxR15RRRLRRLRRRR).symm.trans geometryR15RRRLRRLRRRR) hit

theorem areaR15RRRLRRLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRRLRRLRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15RRRLRRLRRR 2 hit with left | right
  · exact areaR15RRRLRRLRRRL p w left
  · exact areaR15RRRLRRLRRRR p w right

theorem areaR15RRRLRRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRRLRRLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15RRRLRRLRR 1 hit with left | right
  · exact areaR15RRRLRRLRRL p w left
  · exact areaR15RRRLRRLRRR p w right

theorem areaR15RRRLRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRRLRRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15RRRLRRLR 0 hit with left | right
  · exact areaR15RRRLRRLRL p w left
  · exact areaR15RRRLRRLRR p w right

theorem areaR15RRRLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRRLRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15RRRLRRL 6 hit with left | right
  · exact areaR15RRRLRRLL p w left
  · exact areaR15RRRLRRLR p w right

def boxR15RRRLRRR : Box := [(8253277377366513,9432317002704587),(134410517288540364,141484755040568805),(0,7074237752028440),(-8499052479285246,-8159090380113836),(1883630544147709,2152720621883097),(-10878787173485114,-8159090380113836),(355243938606,4305441243766194),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR15RRRLRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 4]⟩,.terminal⟩] .done

theorem geometryR15RRRLRRR : EfficientHigh.check ruleR15RRRLRRR boxR15RRRLRRR = true := by decide +kernel

theorem areaR15RRRLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRRLRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RRRLRRR boxR15RRRLRRR).symm.trans geometryR15RRRLRRR) hit

theorem areaR15RRRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRRLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15RRRLRR 3 hit with left | right
  · exact areaR15RRRLRRL p w left
  · exact areaR15RRRLRRR p w right

theorem areaR15RRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15RRRLR 3 hit with left | right
  · exact areaR15RRRLRL p w left
  · exact areaR15RRRLRR p w right

theorem areaR15RRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15RRRL 4 hit with left | right
  · exact areaR15RRRLL p w left
  · exact areaR15RRRLR p w right

def boxR15RRRR : Box := [(8253277377366513,9432317002704587),(134410517288540364,141484755040568805),(0,7074237752028440),(-9518938776799475,-8159090380113836),(1614540466412322,2152720621883097),(-10878787173485114,-8159090380113836),(355243938606,4305441243766194),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR15RRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 11, 4, 12, 9]⟩,(.cut 1 5 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR15RRRR : EfficientHigh.check ruleR15RRRR boxR15RRRR = true := by decide +kernel

theorem areaR15RRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RRRR boxR15RRRR).symm.trans geometryR15RRRR) hit

theorem areaR15RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15RRR 8 hit with left | right
  · exact areaR15RRRL p w left
  · exact areaR15RRRR p w right

theorem areaR15RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15RR 0 hit with left | right
  · exact areaR15RRL p w left
  · exact areaR15RRR p w right

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15R 0 hit with left | right
  · exact areaR15RL p w left
  · exact areaR15RR p w right

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15 4 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : stationaryView.lookup (270,12379,8,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.LateFirstP0270B012
