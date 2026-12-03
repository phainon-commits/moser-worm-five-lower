import Dec03.DirectRoute
import Coverage.Historical.Snapshots.stationaryView
import Coverage.Historical.Snapshots.tailAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.LateFirstP0270B018
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(9432317002704587,14148475504056880),(141484755040568805,155633230544625685),(0,7074237752028440),(-5439393586742557,0),(97279193103083,8610882487532388),(-5439393586742557,0),(8610882487532388,15502353327441535),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR00L : Box := [(9432317002704587,14148475504056880),(141484755040568805,155633230544625685),(0,3537118876014220),(-5439393586742557,0),(97279193103083,8610882487532388),(-5439393586742557,0),(8610882487532388,15502353327441535),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR00L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[12, 9, 2, 10, 1, 11, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR00L : EfficientHigh.check ruleR00L boxR00L = true := by decide +kernel

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00L boxR00L).symm.trans geometryR00L) hit

def boxR00R : Box := [(9432317002704587,14148475504056880),(141484755040568805,155633230544625685),(3537118876014220,7074237752028440),(-5439393586742557,0),(97279193103083,8610882487532388),(-5439393586742557,0),(8610882487532388,15502353327441535),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR00RL : Box := [(9432317002704587,11790396253380733),(141484755040568805,155633230544625685),(3537118876014220,7074237752028440),(-5439393586742557,0),(97279193103083,8610882487532388),(-5439393586742557,0),(8610882487532388,15502353327441535),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR00RLL : Box := [(9432317002704587,11790396253380733),(141484755040568805,155633230544625685),(3537118876014220,5305678314021330),(-5439393586742557,0),(97279193103083,8610882487532388),(-5439393586742557,0),(8610882487532388,15502353327441535),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR00RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[12, 9, 2, 10, 1, 11, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR00RLL : EfficientHigh.check ruleR00RLL boxR00RLL = true := by decide +kernel

theorem areaR00RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RLL boxR00RLL).symm.trans geometryR00RLL) hit

def boxR00RLR : Box := [(9432317002704587,11790396253380733),(141484755040568805,155633230544625685),(5305678314021330,7074237752028440),(-5439393586742557,0),(97279193103083,8610882487532388),(-5439393586742557,0),(8610882487532388,15502353327441535),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR00RLRL : Box := [(9432317002704587,11790396253380733),(141484755040568805,155633230544625685),(5305678314021330,7074237752028440),(-5439393586742557,0),(97279193103083,4354080840317735),(-5439393586742557,0),(8610882487532388,15502353327441535),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR00RLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 3, 1, 6, 7, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR00RLRL : EfficientHigh.check ruleR00RLRL boxR00RLRL = true := by decide +kernel

theorem areaR00RLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RLRL boxR00RLRL).symm.trans geometryR00RLRL) hit

def boxR00RLRR : Box := [(9432317002704587,11790396253380733),(141484755040568805,155633230544625685),(5305678314021330,7074237752028440),(-5439393586742557,0),(4354080840317735,8610882487532388),(-5439393586742557,0),(8610882487532388,15502353327441535),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR00RLRRL : Box := [(9432317002704587,10611356628042660),(141484755040568805,155633230544625685),(5305678314021330,7074237752028440),(-5439393586742557,0),(4354080840317735,8610882487532388),(-5439393586742557,0),(8610882487532388,15502353327441535),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR00RLRRLL : Box := [(9432317002704587,10611356628042660),(141484755040568805,155633230544625685),(5305678314021330,7074237752028440),(-5439393586742557,0),(4354080840317735,8610882487532388),(-5439393586742557,0),(8610882487532388,15502353327441535),(-8159090380113836,-6799241983428197),(0,4305441243766194)]

def ruleR00RLRRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[12, 9, 2, 10, 1, 11, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR00RLRRLL : EfficientHigh.check ruleR00RLRRLL boxR00RLRRLL = true := by decide +kernel

theorem areaR00RLRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLRRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RLRRLL boxR00RLRRLL).symm.trans geometryR00RLRRLL) hit

def boxR00RLRRLR : Box := [(9432317002704587,10611356628042660),(141484755040568805,155633230544625685),(5305678314021330,7074237752028440),(-5439393586742557,0),(4354080840317735,8610882487532388),(-5439393586742557,0),(8610882487532388,15502353327441535),(-6799241983428197,-5439393586742557),(0,4305441243766194)]

def boxR00RLRRLRL : Box := [(9432317002704587,10611356628042660),(141484755040568805,155633230544625685),(5305678314021330,7074237752028440),(-5439393586742557,0),(4354080840317735,8610882487532388),(-5439393586742557,0),(8610882487532388,15502353327441535),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def boxR00RLRRLRLL : Box := [(9432317002704587,10611356628042660),(141484755040568805,155633230544625685),(5305678314021330,7074237752028440),(-5439393586742557,0),(4354080840317735,8610882487532388),(-5439393586742557,0),(8610882487532388,12056617907486961),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def ruleR00RLRRLRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 8, 10, 1, 6, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR00RLRRLRLL : EfficientHigh.check ruleR00RLRRLRLL boxR00RLRRLRLL = true := by decide +kernel

theorem areaR00RLRRLRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLRRLRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RLRRLRLL boxR00RLRRLRLL).symm.trans geometryR00RLRRLRLL) hit

def boxR00RLRRLRLR : Box := [(9432317002704587,10611356628042660),(141484755040568805,155633230544625685),(5305678314021330,7074237752028440),(-5439393586742557,0),(4354080840317735,8610882487532388),(-5439393586742557,0),(12056617907486961,15502353327441535),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def ruleR00RLRRLRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 10, 1, 6, 4, 7, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR00RLRRLRLR : EfficientHigh.check ruleR00RLRRLRLR boxR00RLRRLRLR = true := by decide +kernel

theorem areaR00RLRRLRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLRRLRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RLRRLRLR boxR00RLRRLRLR).symm.trans geometryR00RLRRLRLR) hit

theorem areaR00RLRRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLRRLRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00RLRRLRL 6 hit with left | right
  · exact areaR00RLRRLRLL p w left
  · exact areaR00RLRRLRLR p w right

def boxR00RLRRLRR : Box := [(9432317002704587,10611356628042660),(141484755040568805,155633230544625685),(5305678314021330,7074237752028440),(-5439393586742557,0),(4354080840317735,8610882487532388),(-5439393586742557,0),(8610882487532388,15502353327441535),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]

def ruleR00RLRRLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[12, 9, 2, 10, 1, 11, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR00RLRRLRR : EfficientHigh.check ruleR00RLRRLRR boxR00RLRRLRR = true := by decide +kernel

theorem areaR00RLRRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLRRLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RLRRLRR boxR00RLRRLRR).symm.trans geometryR00RLRRLRR) hit

theorem areaR00RLRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLRRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00RLRRLR 8 hit with left | right
  · exact areaR00RLRRLRL p w left
  · exact areaR00RLRRLRR p w right

theorem areaR00RLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00RLRRL 7 hit with left | right
  · exact areaR00RLRRLL p w left
  · exact areaR00RLRRLR p w right

def boxR00RLRRR : Box := [(10611356628042660,11790396253380733),(141484755040568805,155633230544625685),(5305678314021330,7074237752028440),(-5439393586742557,0),(4354080840317735,8610882487532388),(-5439393586742557,0),(8610882487532388,15502353327441535),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR00RLRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[12, 9, 2, 10, 1, 11, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR00RLRRR : EfficientHigh.check ruleR00RLRRR boxR00RLRRR = true := by decide +kernel

theorem areaR00RLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RLRRR boxR00RLRRR).symm.trans geometryR00RLRRR) hit

theorem areaR00RLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00RLRR 0 hit with left | right
  · exact areaR00RLRRL p w left
  · exact areaR00RLRRR p w right

theorem areaR00RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00RLR 4 hit with left | right
  · exact areaR00RLRL p w left
  · exact areaR00RLRR p w right

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00RL 2 hit with left | right
  · exact areaR00RLL p w left
  · exact areaR00RLR p w right

def boxR00RR : Box := [(11790396253380733,14148475504056880),(141484755040568805,155633230544625685),(3537118876014220,7074237752028440),(-5439393586742557,0),(97279193103083,8610882487532388),(-5439393586742557,0),(8610882487532388,15502353327441535),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR00RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[12, 9, 2, 10, 1, 11, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR00RR : EfficientHigh.check ruleR00RR boxR00RR = true := by decide +kernel

theorem areaR00RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RR boxR00RR).symm.trans geometryR00RR) hit

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00R 0 hit with left | right
  · exact areaR00RL p w left
  · exact areaR00RR p w right

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00 2 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : stationaryView.lookup (270,17854,35,0) = some boxR00 := by native_decide

def boxR01 : Box := [(9432317002704587,14148475504056880),(155633230544625685,169781706048682566),(0,7074237752028440),(-10878787173485114,-5439393586742557),(164255285609456,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,14603566707215473),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR01L : Box := [(9432317002704587,14148475504056880),(155633230544625685,169781706048682566),(0,3537118876014220),(-10878787173485114,-5439393586742557),(164255285609456,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,14603566707215473),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR01L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[12, 9, 2, 10, 1, 11, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := by decide +kernel

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit

def boxR01R : Box := [(9432317002704587,14148475504056880),(155633230544625685,169781706048682566),(3537118876014220,7074237752028440),(-10878787173485114,-5439393586742557),(164255285609456,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,14603566707215473),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR01RL : Box := [(9432317002704587,11790396253380733),(155633230544625685,169781706048682566),(3537118876014220,7074237752028440),(-10878787173485114,-5439393586742557),(164255285609456,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,14603566707215473),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR01RLL : Box := [(9432317002704587,11790396253380733),(155633230544625685,169781706048682566),(3537118876014220,5305678314021330),(-10878787173485114,-5439393586742557),(164255285609456,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,14603566707215473),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR01RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[12, 9, 2, 10, 1, 11, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR01RLL : EfficientHigh.check ruleR01RLL boxR01RLL = true := by decide +kernel

theorem areaR01RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RLL boxR01RLL).symm.trans geometryR01RLL) hit

def boxR01RLR : Box := [(9432317002704587,11790396253380733),(155633230544625685,169781706048682566),(5305678314021330,7074237752028440),(-10878787173485114,-5439393586742557),(164255285609456,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,14603566707215473),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR01RLRL : Box := [(9432317002704587,11790396253380733),(155633230544625685,169781706048682566),(5305678314021330,7074237752028440),(-10878787173485114,-5439393586742557),(164255285609456,4387568886570922),(-10878787173485114,-5439393586742557),(8610882487532388,14603566707215473),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR01RLRLL : Box := [(9432317002704587,10611356628042660),(155633230544625685,169781706048682566),(5305678314021330,7074237752028440),(-10878787173485114,-5439393586742557),(164255285609456,4387568886570922),(-10878787173485114,-5439393586742557),(8610882487532388,14603566707215473),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR01RLRLLL : Box := [(9432317002704587,10611356628042660),(155633230544625685,169781706048682566),(5305678314021330,7074237752028440),(-10878787173485114,-5439393586742557),(164255285609456,4387568886570922),(-10878787173485114,-5439393586742557),(8610882487532388,14603566707215473),(-8159090380113836,-6799241983428197),(0,4305441243766194)]

def ruleR01RLRLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[12, 9, 2, 10, 1, 11, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR01RLRLLL : EfficientHigh.check ruleR01RLRLLL boxR01RLRLLL = true := by decide +kernel

theorem areaR01RLRLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLRLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RLRLLL boxR01RLRLLL).symm.trans geometryR01RLRLLL) hit

def boxR01RLRLLR : Box := [(9432317002704587,10611356628042660),(155633230544625685,169781706048682566),(5305678314021330,7074237752028440),(-10878787173485114,-5439393586742557),(164255285609456,4387568886570922),(-10878787173485114,-5439393586742557),(8610882487532388,14603566707215473),(-6799241983428197,-5439393586742557),(0,4305441243766194)]

def boxR01RLRLLRL : Box := [(9432317002704587,10611356628042660),(155633230544625685,169781706048682566),(5305678314021330,7074237752028440),(-10878787173485114,-5439393586742557),(164255285609456,4387568886570922),(-10878787173485114,-5439393586742557),(8610882487532388,14603566707215473),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def boxR01RLRLLRLL : Box := [(9432317002704587,10611356628042660),(155633230544625685,162707468296654125),(5305678314021330,7074237752028440),(-10878787173485114,-5439393586742557),(164255285609456,4387568886570922),(-10878787173485114,-5439393586742557),(8610882487532388,14603566707215473),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def ruleR01RLRLLRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 3, 1, 6, 7, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR01RLRLLRLL : EfficientHigh.check ruleR01RLRLLRLL boxR01RLRLLRLL = true := by decide +kernel

theorem areaR01RLRLLRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLRLLRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RLRLLRLL boxR01RLRLLRLL).symm.trans geometryR01RLRLLRLL) hit

def boxR01RLRLLRLR : Box := [(9432317002704587,10611356628042660),(162707468296654125,169781706048682566),(5305678314021330,7074237752028440),(-10878787173485114,-5439393586742557),(164255285609456,4387568886570922),(-10878787173485114,-5439393586742557),(8610882487532388,14603566707215473),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def ruleR01RLRLLRLR : FullHigh.Rule := .corner [⟨⟨27775128833681408,[2, 1, 6, 7, 12, 9]⟩,.terminal⟩,⟨⟨44282465204246528,[9, 2, 3, 1, 6, 12]⟩,.terminal⟩] .done

theorem geometryR01RLRLLRLR : EfficientHigh.check ruleR01RLRLLRLR boxR01RLRLLRLR = true := by decide +kernel

theorem areaR01RLRLLRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLRLLRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RLRLLRLR boxR01RLRLLRLR).symm.trans geometryR01RLRLLRLR) hit

theorem areaR01RLRLLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLRLLRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01RLRLLRL 1 hit with left | right
  · exact areaR01RLRLLRLL p w left
  · exact areaR01RLRLLRLR p w right

def boxR01RLRLLRR : Box := [(9432317002704587,10611356628042660),(155633230544625685,169781706048682566),(5305678314021330,7074237752028440),(-10878787173485114,-5439393586742557),(164255285609456,4387568886570922),(-10878787173485114,-5439393586742557),(8610882487532388,14603566707215473),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]

def ruleR01RLRLLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[12, 9, 2, 10, 1, 11, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR01RLRLLRR : EfficientHigh.check ruleR01RLRLLRR boxR01RLRLLRR = true := by decide +kernel

theorem areaR01RLRLLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLRLLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RLRLLRR boxR01RLRLLRR).symm.trans geometryR01RLRLLRR) hit

theorem areaR01RLRLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLRLLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01RLRLLR 8 hit with left | right
  · exact areaR01RLRLLRL p w left
  · exact areaR01RLRLLRR p w right

theorem areaR01RLRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLRLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01RLRLL 7 hit with left | right
  · exact areaR01RLRLLL p w left
  · exact areaR01RLRLLR p w right

def boxR01RLRLR : Box := [(10611356628042660,11790396253380733),(155633230544625685,169781706048682566),(5305678314021330,7074237752028440),(-10878787173485114,-5439393586742557),(164255285609456,4387568886570922),(-10878787173485114,-5439393586742557),(8610882487532388,14603566707215473),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR01RLRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[12, 9, 2, 10, 1, 11, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR01RLRLR : EfficientHigh.check ruleR01RLRLR boxR01RLRLR = true := by decide +kernel

theorem areaR01RLRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RLRLR boxR01RLRLR).symm.trans geometryR01RLRLR) hit

theorem areaR01RLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01RLRL 0 hit with left | right
  · exact areaR01RLRLL p w left
  · exact areaR01RLRLR p w right

def boxR01RLRR : Box := [(9432317002704587,11790396253380733),(155633230544625685,169781706048682566),(5305678314021330,7074237752028440),(-10878787173485114,-5439393586742557),(4387568886570922,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,14603566707215473),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR01RLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 1, 6, 7]⟩,.terminal⟩] .done

theorem geometryR01RLRR : EfficientHigh.check ruleR01RLRR boxR01RLRR = true := by decide +kernel

theorem areaR01RLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RLRR boxR01RLRR).symm.trans geometryR01RLRR) hit

theorem areaR01RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01RLR 4 hit with left | right
  · exact areaR01RLRL p w left
  · exact areaR01RLRR p w right

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01RL 2 hit with left | right
  · exact areaR01RLL p w left
  · exact areaR01RLR p w right

def boxR01RR : Box := [(11790396253380733,14148475504056880),(155633230544625685,169781706048682566),(3537118876014220,7074237752028440),(-10878787173485114,-5439393586742557),(164255285609456,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,14603566707215473),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR01RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[12, 9, 2, 10, 1, 11, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR01RR : EfficientHigh.check ruleR01RR boxR01RR = true := by decide +kernel

theorem areaR01RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RR boxR01RR).symm.trans geometryR01RR) hit

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01R 0 hit with left | right
  · exact areaR01RL p w left
  · exact areaR01RR p w right

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01 2 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : stationaryView.lookup (270,17854,36,0) = some boxR01 := by native_decide

def boxR02 : Box := [(9432317002704587,14148475504056880),(155633230544625685,169781706048682566),(0,7074237752028440),(-10878787173485114,-5439393586742557),(3733597942088721,8610882487532388),(-5439393586742557,0),(9087934744828907,14300732418480095),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR02 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 8, 10, 1, 6, 4, 12]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR02 : EfficientHigh.check ruleR02 boxR02 = true := by decide +kernel

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02 boxR02).symm.trans geometryR02) hit

theorem source_R02 : stationaryView.lookup (270,17854,37,0) = some boxR02 := by native_decide

def boxR03 : Box := [(9432317002704587,14148475504056880),(155633230544625685,169781706048682566),(0,7074237752028440),(-5439393586742557,0),(0,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,14603566707215473),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR03L : Box := [(9432317002704587,14148475504056880),(155633230544625685,169781706048682566),(0,3537118876014220),(-5439393586742557,0),(0,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,14603566707215473),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR03L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[12, 9, 2, 10, 1, 11, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR03L : EfficientHigh.check ruleR03L boxR03L = true := by decide +kernel

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03L boxR03L).symm.trans geometryR03L) hit

def boxR03R : Box := [(9432317002704587,14148475504056880),(155633230544625685,169781706048682566),(3537118876014220,7074237752028440),(-5439393586742557,0),(0,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,14603566707215473),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR03RL : Box := [(9432317002704587,11790396253380733),(155633230544625685,169781706048682566),(3537118876014220,7074237752028440),(-5439393586742557,0),(0,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,14603566707215473),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR03RLL : Box := [(9432317002704587,11790396253380733),(155633230544625685,169781706048682566),(3537118876014220,5305678314021330),(-5439393586742557,0),(0,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,14603566707215473),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR03RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[12, 9, 2, 10, 1, 11, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR03RLL : EfficientHigh.check ruleR03RLL boxR03RLL = true := by decide +kernel

theorem areaR03RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RLL boxR03RLL).symm.trans geometryR03RLL) hit

def boxR03RLR : Box := [(9432317002704587,11790396253380733),(155633230544625685,169781706048682566),(5305678314021330,7074237752028440),(-5439393586742557,0),(0,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,14603566707215473),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR03RLRL : Box := [(9432317002704587,11790396253380733),(155633230544625685,169781706048682566),(5305678314021330,7074237752028440),(-5439393586742557,0),(0,4305441243766194),(-10878787173485114,-5439393586742557),(8610882487532388,14603566707215473),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR03RLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 3, 1, 6, 7, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] (.branch (1,1) .done .done)

theorem geometryR03RLRL : EfficientHigh.check ruleR03RLRL boxR03RLRL = true := by decide +kernel

theorem areaR03RLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RLRL boxR03RLRL).symm.trans geometryR03RLRL) hit

def boxR03RLRR : Box := [(9432317002704587,11790396253380733),(155633230544625685,169781706048682566),(5305678314021330,7074237752028440),(-5439393586742557,0),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,14603566707215473),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR03RLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 1, 6, 7]⟩,.terminal⟩] .done

theorem geometryR03RLRR : EfficientHigh.check ruleR03RLRR boxR03RLRR = true := by decide +kernel

theorem areaR03RLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RLRR boxR03RLRR).symm.trans geometryR03RLRR) hit

theorem areaR03RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03RLR 4 hit with left | right
  · exact areaR03RLRL p w left
  · exact areaR03RLRR p w right

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03RL 2 hit with left | right
  · exact areaR03RLL p w left
  · exact areaR03RLR p w right

def boxR03RR : Box := [(11790396253380733,14148475504056880),(155633230544625685,169781706048682566),(3537118876014220,7074237752028440),(-5439393586742557,0),(0,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,14603566707215473),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR03RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[12, 9, 2, 10, 1, 11, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR03RR : EfficientHigh.check ruleR03RR boxR03RR = true := by decide +kernel

theorem areaR03RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RR boxR03RR).symm.trans geometryR03RR) hit

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03R 0 hit with left | right
  · exact areaR03RL p w left
  · exact areaR03RR p w right

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03 2 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : stationaryView.lookup (270,17854,38,0) = some boxR03 := by native_decide

def boxR04 : Box := [(9432317002704587,14148475504056880),(155633230544625685,169781706048682566),(0,7074237752028440),(-5439393586742557,0),(0,8610882487532388),(-5439393586742557,0),(8610882487532388,14300732418480095),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR04L : Box := [(9432317002704587,14148475504056880),(155633230544625685,169781706048682566),(0,3537118876014220),(-5439393586742557,0),(0,8610882487532388),(-5439393586742557,0),(8610882487532388,14300732418480095),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR04L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[12, 9, 2, 10, 1, 11, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR04L : EfficientHigh.check ruleR04L boxR04L = true := by decide +kernel

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04L boxR04L).symm.trans geometryR04L) hit

def boxR04R : Box := [(9432317002704587,14148475504056880),(155633230544625685,169781706048682566),(3537118876014220,7074237752028440),(-5439393586742557,0),(0,8610882487532388),(-5439393586742557,0),(8610882487532388,14300732418480095),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR04RL : Box := [(9432317002704587,11790396253380733),(155633230544625685,169781706048682566),(3537118876014220,7074237752028440),(-5439393586742557,0),(0,8610882487532388),(-5439393586742557,0),(8610882487532388,14300732418480095),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR04RLL : Box := [(9432317002704587,11790396253380733),(155633230544625685,169781706048682566),(3537118876014220,5305678314021330),(-5439393586742557,0),(0,8610882487532388),(-5439393586742557,0),(8610882487532388,14300732418480095),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR04RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[12, 9, 2, 10, 1, 11, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR04RLL : EfficientHigh.check ruleR04RLL boxR04RLL = true := by decide +kernel

theorem areaR04RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RLL boxR04RLL).symm.trans geometryR04RLL) hit

def boxR04RLR : Box := [(9432317002704587,11790396253380733),(155633230544625685,169781706048682566),(5305678314021330,7074237752028440),(-5439393586742557,0),(0,8610882487532388),(-5439393586742557,0),(8610882487532388,14300732418480095),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR04RLRL : Box := [(9432317002704587,11790396253380733),(155633230544625685,169781706048682566),(5305678314021330,7074237752028440),(-5439393586742557,0),(0,4305441243766194),(-5439393586742557,0),(8610882487532388,14300732418480095),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR04RLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 3, 1, 6, 12]⟩,.terminal⟩] (.branch (0,1) .done .done)

theorem geometryR04RLRL : EfficientHigh.check ruleR04RLRL boxR04RLRL = true := by decide +kernel

theorem areaR04RLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RLRL boxR04RLRL).symm.trans geometryR04RLRL) hit

def boxR04RLRR : Box := [(9432317002704587,11790396253380733),(155633230544625685,169781706048682566),(5305678314021330,7074237752028440),(-5439393586742557,0),(4305441243766194,8610882487532388),(-5439393586742557,0),(8610882487532388,14300732418480095),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR04RLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 8, 1, 6, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR04RLRR : EfficientHigh.check ruleR04RLRR boxR04RLRR = true := by decide +kernel

theorem areaR04RLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RLRR boxR04RLRR).symm.trans geometryR04RLRR) hit

theorem areaR04RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04RLR 4 hit with left | right
  · exact areaR04RLRL p w left
  · exact areaR04RLRR p w right

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04RL 2 hit with left | right
  · exact areaR04RLL p w left
  · exact areaR04RLR p w right

def boxR04RR : Box := [(11790396253380733,14148475504056880),(155633230544625685,169781706048682566),(3537118876014220,7074237752028440),(-5439393586742557,0),(0,8610882487532388),(-5439393586742557,0),(8610882487532388,14300732418480095),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR04RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[12, 9, 2, 10, 1, 11, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR04RR : EfficientHigh.check ruleR04RR boxR04RR = true := by decide +kernel

theorem areaR04RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RR boxR04RR).symm.trans geometryR04RR) hit

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04R 0 hit with left | right
  · exact areaR04RL p w left
  · exact areaR04RR p w right

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04 2 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : stationaryView.lookup (270,17854,39,0) = some boxR04 := by native_decide

def boxR05 : Box := [(16506554754733027,18864634005409174),(148558992792597245,155633230544625685),(0,7074237752028440),(-16318180760227671,-10878787173485114),(0,2152720621883097),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR05L : Box := [(16506554754733027,17685594380071100),(148558992792597245,155633230544625685),(0,7074237752028440),(-16318180760227671,-10878787173485114),(0,2152720621883097),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR05LL : Box := [(16506554754733027,17685594380071100),(148558992792597245,155633230544625685),(0,7074237752028440),(-16318180760227671,-10878787173485114),(0,1076360310941548),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR05LLL : Box := [(16506554754733027,17685594380071100),(148558992792597245,155633230544625685),(0,7074237752028440),(-16318180760227671,-10878787173485114),(0,538180155470774),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR05LLLL : Box := [(16506554754733027,17685594380071100),(148558992792597245,155633230544625685),(0,7074237752028440),(-16318180760227671,-13598483966856393),(0,538180155470774),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR05LLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 8, 1, 4, 7]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] (.branch (1,1) .done (.branch (1,3) (.branch (2,0) .done (.branch (1,0) .done .done)) .done))

theorem geometryR05LLLL : EfficientHigh.check ruleR05LLLL boxR05LLLL = true := by decide +kernel

theorem areaR05LLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LLLL boxR05LLLL).symm.trans geometryR05LLLL) hit

def boxR05LLLR : Box := [(16506554754733027,17685594380071100),(148558992792597245,155633230544625685),(0,7074237752028440),(-13598483966856393,-10878787173485114),(0,538180155470774),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR05LLLRL : Box := [(16506554754733027,17685594380071100),(148558992792597245,155633230544625685),(0,7074237752028440),(-13598483966856393,-10878787173485114),(0,538180155470774),(-21757574346970227,-19037877553598949),(0,4305441243766194),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR05LLLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 1, 4, 7]⟩,.terminal⟩] (.branch (1,1) .done (.branch (2,0) .done (.branch (1,3) .done .done)))

theorem geometryR05LLLRL : EfficientHigh.check ruleR05LLLRL boxR05LLLRL = true := by decide +kernel

theorem areaR05LLLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LLLRL boxR05LLLRL).symm.trans geometryR05LLLRL) hit

def boxR05LLLRR : Box := [(16506554754733027,17685594380071100),(148558992792597245,155633230544625685),(0,7074237752028440),(-13598483966856393,-10878787173485114),(0,538180155470774),(-19037877553598949,-16318180760227671),(0,4305441243766194),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR05LLLRRL : Box := [(16506554754733027,17685594380071100),(148558992792597245,155633230544625685),(0,7074237752028440),(-13598483966856393,-10878787173485114),(0,538180155470774),(-19037877553598949,-16318180760227671),(0,2152720621883097),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR05LLLRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 1, 4, 12]⟩,.terminal⟩] .done

theorem geometryR05LLLRRL : EfficientHigh.check ruleR05LLLRRL boxR05LLLRRL = true := by decide +kernel

theorem areaR05LLLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLLRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LLLRRL boxR05LLLRRL).symm.trans geometryR05LLLRRL) hit

def boxR05LLLRRR : Box := [(16506554754733027,17685594380071100),(148558992792597245,155633230544625685),(0,7074237752028440),(-13598483966856393,-10878787173485114),(0,538180155470774),(-19037877553598949,-16318180760227671),(2152720621883097,4305441243766194),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR05LLLRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 1, 6, 4, 7, 12]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR05LLLRRR : EfficientHigh.check ruleR05LLLRRR boxR05LLLRRR = true := by decide +kernel

theorem areaR05LLLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLLRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LLLRRR boxR05LLLRRR).symm.trans geometryR05LLLRRR) hit

theorem areaR05LLLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05LLLRR 6 hit with left | right
  · exact areaR05LLLRRL p w left
  · exact areaR05LLLRRR p w right

theorem areaR05LLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05LLLR 5 hit with left | right
  · exact areaR05LLLRL p w left
  · exact areaR05LLLRR p w right

theorem areaR05LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05LLL 3 hit with left | right
  · exact areaR05LLLL p w left
  · exact areaR05LLLR p w right

def boxR05LLR : Box := [(16506554754733027,17685594380071100),(148558992792597245,155633230544625685),(0,7074237752028440),(-16318180760227671,-10878787173485114),(538180155470774,1076360310941548),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR05LLRL : Box := [(16506554754733027,17685594380071100),(148558992792597245,155633230544625685),(0,7074237752028440),(-16318180760227671,-13598483966856393),(538180155470774,1076360310941548),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR05LLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 8, 1, 4, 7]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR05LLRL : EfficientHigh.check ruleR05LLRL boxR05LLRL = true := by decide +kernel

theorem areaR05LLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LLRL boxR05LLRL).symm.trans geometryR05LLRL) hit

def boxR05LLRR : Box := [(16506554754733027,17685594380071100),(148558992792597245,155633230544625685),(0,7074237752028440),(-13598483966856393,-10878787173485114),(538180155470774,1076360310941548),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR05LLRRL : Box := [(16506554754733027,17685594380071100),(148558992792597245,155633230544625685),(0,7074237752028440),(-13598483966856393,-10878787173485114),(538180155470774,1076360310941548),(-21757574346970227,-19037877553598949),(0,4305441243766194),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR05LLRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 1, 4, 7]⟩,.terminal⟩] .done

theorem geometryR05LLRRL : EfficientHigh.check ruleR05LLRRL boxR05LLRRL = true := by decide +kernel

theorem areaR05LLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LLRRL boxR05LLRRL).symm.trans geometryR05LLRRL) hit

def boxR05LLRRR : Box := [(16506554754733027,17685594380071100),(148558992792597245,155633230544625685),(0,7074237752028440),(-13598483966856393,-10878787173485114),(538180155470774,1076360310941548),(-19037877553598949,-16318180760227671),(0,4305441243766194),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR05LLRRRL : Box := [(16506554754733027,17685594380071100),(148558992792597245,155633230544625685),(0,7074237752028440),(-13598483966856393,-10878787173485114),(538180155470774,1076360310941548),(-19037877553598949,-16318180760227671),(0,2152720621883097),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR05LLRRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 1, 4, 12]⟩,.terminal⟩] .done

theorem geometryR05LLRRRL : EfficientHigh.check ruleR05LLRRRL boxR05LLRRRL = true := by decide +kernel

theorem areaR05LLRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLRRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LLRRRL boxR05LLRRRL).symm.trans geometryR05LLRRRL) hit

def boxR05LLRRRR : Box := [(16506554754733027,17685594380071100),(148558992792597245,155633230544625685),(0,7074237752028440),(-13598483966856393,-10878787173485114),(538180155470774,1076360310941548),(-19037877553598949,-16318180760227671),(2152720621883097,4305441243766194),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR05LLRRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 1, 4, 7]⟩,.terminal⟩] .done

theorem geometryR05LLRRRR : EfficientHigh.check ruleR05LLRRRR boxR05LLRRRR = true := by decide +kernel

theorem areaR05LLRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLRRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LLRRRR boxR05LLRRRR).symm.trans geometryR05LLRRRR) hit

theorem areaR05LLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05LLRRR 6 hit with left | right
  · exact areaR05LLRRRL p w left
  · exact areaR05LLRRRR p w right

theorem areaR05LLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05LLRR 5 hit with left | right
  · exact areaR05LLRRL p w left
  · exact areaR05LLRRR p w right

theorem areaR05LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05LLR 3 hit with left | right
  · exact areaR05LLRL p w left
  · exact areaR05LLRR p w right

theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05LL 4 hit with left | right
  · exact areaR05LLL p w left
  · exact areaR05LLR p w right

def boxR05LR : Box := [(16506554754733027,17685594380071100),(148558992792597245,155633230544625685),(0,7074237752028440),(-16318180760227671,-10878787173485114),(1076360310941548,2152720621883097),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR05LRL : Box := [(16506554754733027,17685594380071100),(148558992792597245,155633230544625685),(0,7074237752028440),(-16318180760227671,-10878787173485114),(1076360310941548,1614540466412322),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR05LRLL : Box := [(16506554754733027,17685594380071100),(148558992792597245,155633230544625685),(0,7074237752028440),(-16318180760227671,-13598483966856393),(1076360310941548,1614540466412322),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR05LRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 8, 1, 4, 7]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR05LRLL : EfficientHigh.check ruleR05LRLL boxR05LRLL = true := by decide +kernel

theorem areaR05LRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LRLL boxR05LRLL).symm.trans geometryR05LRLL) hit

def boxR05LRLR : Box := [(16506554754733027,17685594380071100),(148558992792597245,155633230544625685),(0,7074237752028440),(-13598483966856393,-10878787173485114),(1076360310941548,1614540466412322),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR05LRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 1, 4, 7]⟩,.terminal⟩] .done

theorem geometryR05LRLR : EfficientHigh.check ruleR05LRLR boxR05LRLR = true := by decide +kernel

theorem areaR05LRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LRLR boxR05LRLR).symm.trans geometryR05LRLR) hit

theorem areaR05LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05LRL 3 hit with left | right
  · exact areaR05LRLL p w left
  · exact areaR05LRLR p w right

def boxR05LRR : Box := [(16506554754733027,17685594380071100),(148558992792597245,155633230544625685),(0,7074237752028440),(-16318180760227671,-10878787173485114),(1614540466412322,2152720621883097),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR05LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 1, 4, 7]⟩,.terminal⟩] .done

theorem geometryR05LRR : EfficientHigh.check ruleR05LRR boxR05LRR = true := by decide +kernel

theorem areaR05LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LRR boxR05LRR).symm.trans geometryR05LRR) hit

theorem areaR05LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05LR 4 hit with left | right
  · exact areaR05LRL p w left
  · exact areaR05LRR p w right

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05L 4 hit with left | right
  · exact areaR05LL p w left
  · exact areaR05LR p w right

def boxR05R : Box := [(17685594380071100,18864634005409174),(148558992792597245,155633230544625685),(0,7074237752028440),(-16318180760227671,-10878787173485114),(0,2152720621883097),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR05R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR05R : EfficientHigh.check ruleR05R boxR05R = true := by decide +kernel

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05R boxR05R).symm.trans geometryR05R) hit

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05 0 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : stationaryView.lookup (270,17918,3,0) = some boxR05 := by native_decide

def boxR06 : Box := [(16506554754733027,18864634005409174),(148558992792597245,155633230544625685),(7074237752028440,14148475504056880),(-16318180760227671,-10878787173485114),(0,2152720621883097),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR06L : Box := [(16506554754733027,17685594380071100),(148558992792597245,155633230544625685),(7074237752028440,14148475504056880),(-16318180760227671,-10878787173485114),(0,2152720621883097),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR06LL : Box := [(16506554754733027,17685594380071100),(148558992792597245,155633230544625685),(7074237752028440,14148475504056880),(-16318180760227671,-10878787173485114),(0,1076360310941548),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR06LLL : Box := [(16506554754733027,17685594380071100),(148558992792597245,155633230544625685),(7074237752028440,14148475504056880),(-16318180760227671,-10878787173485114),(0,538180155470774),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR06LLLL : Box := [(16506554754733027,17685594380071100),(148558992792597245,155633230544625685),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(0,538180155470774),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR06LLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 8, 1, 11, 6, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR06LLLL : EfficientHigh.check ruleR06LLLL boxR06LLLL = true := by decide +kernel

theorem areaR06LLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LLLL boxR06LLLL).symm.trans geometryR06LLLL) hit

def boxR06LLLR : Box := [(16506554754733027,17685594380071100),(148558992792597245,155633230544625685),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(0,538180155470774),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR06LLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 1, 4, 12]⟩,.terminal⟩] .done

theorem geometryR06LLLR : EfficientHigh.check ruleR06LLLR boxR06LLLR = true := by decide +kernel

theorem areaR06LLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LLLR boxR06LLLR).symm.trans geometryR06LLLR) hit

theorem areaR06LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06LLL 3 hit with left | right
  · exact areaR06LLLL p w left
  · exact areaR06LLLR p w right

def boxR06LLR : Box := [(16506554754733027,17685594380071100),(148558992792597245,155633230544625685),(7074237752028440,14148475504056880),(-16318180760227671,-10878787173485114),(538180155470774,1076360310941548),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR06LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 8, 1, 6, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] (.branch (1,0) (.branch (0,0) .done .done) .done)

theorem geometryR06LLR : EfficientHigh.check ruleR06LLR boxR06LLR = true := by decide +kernel

theorem areaR06LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LLR boxR06LLR).symm.trans geometryR06LLR) hit

theorem areaR06LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06LL 4 hit with left | right
  · exact areaR06LLL p w left
  · exact areaR06LLR p w right

def boxR06LR : Box := [(16506554754733027,17685594380071100),(148558992792597245,155633230544625685),(7074237752028440,14148475504056880),(-16318180760227671,-10878787173485114),(1076360310941548,2152720621883097),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR06LRL : Box := [(16506554754733027,17685594380071100),(148558992792597245,155633230544625685),(7074237752028440,14148475504056880),(-16318180760227671,-10878787173485114),(1076360310941548,1614540466412322),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR06LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 8, 1, 6, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR06LRL : EfficientHigh.check ruleR06LRL boxR06LRL = true := by decide +kernel

theorem areaR06LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LRL boxR06LRL).symm.trans geometryR06LRL) hit

def boxR06LRR : Box := [(16506554754733027,17685594380071100),(148558992792597245,155633230544625685),(7074237752028440,14148475504056880),(-16318180760227671,-10878787173485114),(1614540466412322,2152720621883097),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR06LRRL : Box := [(16506554754733027,17685594380071100),(148558992792597245,155633230544625685),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(1614540466412322,2152720621883097),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR06LRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 8, 1, 11, 6, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR06LRRL : EfficientHigh.check ruleR06LRRL boxR06LRRL = true := by decide +kernel

theorem areaR06LRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LRRL boxR06LRRL).symm.trans geometryR06LRRL) hit

def boxR06LRRR : Box := [(16506554754733027,17685594380071100),(148558992792597245,155633230544625685),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(1614540466412322,2152720621883097),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR06LRRRL : Box := [(16506554754733027,17685594380071100),(148558992792597245,155633230544625685),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(1614540466412322,2152720621883097),(-16318180760227671,-13598483966856393),(0,4305441243766194),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR06LRRRLL : Box := [(16506554754733027,17685594380071100),(148558992792597245,155633230544625685),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(1614540466412322,2152720621883097),(-16318180760227671,-13598483966856393),(0,2152720621883097),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR06LRRRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 1, 11, 4, 12]⟩,.terminal⟩] .done

theorem geometryR06LRRRLL : EfficientHigh.check ruleR06LRRRLL boxR06LRRRLL = true := by decide +kernel

theorem areaR06LRRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRRRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LRRRLL boxR06LRRRLL).symm.trans geometryR06LRRRLL) hit

def boxR06LRRRLR : Box := [(16506554754733027,17685594380071100),(148558992792597245,155633230544625685),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(1614540466412322,2152720621883097),(-16318180760227671,-13598483966856393),(2152720621883097,4305441243766194),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR06LRRRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 8, 1, 11, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR06LRRRLR : EfficientHigh.check ruleR06LRRRLR boxR06LRRRLR = true := by decide +kernel

theorem areaR06LRRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRRRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LRRRLR boxR06LRRRLR).symm.trans geometryR06LRRRLR) hit

theorem areaR06LRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06LRRRL 6 hit with left | right
  · exact areaR06LRRRLL p w left
  · exact areaR06LRRRLR p w right

def boxR06LRRRR : Box := [(16506554754733027,17685594380071100),(148558992792597245,155633230544625685),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(1614540466412322,2152720621883097),(-13598483966856393,-10878787173485114),(0,4305441243766194),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR06LRRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 8, 1, 4, 12]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR06LRRRR : EfficientHigh.check ruleR06LRRRR boxR06LRRRR = true := by decide +kernel

theorem areaR06LRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LRRRR boxR06LRRRR).symm.trans geometryR06LRRRR) hit

theorem areaR06LRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06LRRR 5 hit with left | right
  · exact areaR06LRRRL p w left
  · exact areaR06LRRRR p w right

theorem areaR06LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06LRR 3 hit with left | right
  · exact areaR06LRRL p w left
  · exact areaR06LRRR p w right

theorem areaR06LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06LR 4 hit with left | right
  · exact areaR06LRL p w left
  · exact areaR06LRR p w right

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06L 4 hit with left | right
  · exact areaR06LL p w left
  · exact areaR06LR p w right

def boxR06R : Box := [(17685594380071100,18864634005409174),(148558992792597245,155633230544625685),(7074237752028440,14148475504056880),(-16318180760227671,-10878787173485114),(0,2152720621883097),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR06R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR06R : EfficientHigh.check ruleR06R boxR06R = true := by decide +kernel

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06R boxR06R).symm.trans geometryR06R) hit

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06 0 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : stationaryView.lookup (270,17918,6,0) = some boxR06 := by native_decide

def boxR07 : Box := [(9432317002704587,11790396253380733),(113187804032455044,127336279536511924),(3537118876014220,7074237752028440),(-16318180760227671,-10878787173485114),(8610882487532388,12081619370602332),(-21757574346970227,-10878787173485114),(2554629058389043,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR07L : Box := [(9432317002704587,11790396253380733),(113187804032455044,127336279536511924),(3537118876014220,5305678314021330),(-16318180760227671,-10878787173485114),(8610882487532388,12081619370602332),(-21757574346970227,-10878787173485114),(2554629058389043,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR07L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[10, 1, 11, 4, 12, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR07L : EfficientHigh.check ruleR07L boxR07L = true := by decide +kernel

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07L boxR07L).symm.trans geometryR07L) hit

def boxR07R : Box := [(9432317002704587,11790396253380733),(113187804032455044,127336279536511924),(5305678314021330,7074237752028440),(-16318180760227671,-10878787173485114),(8610882487532388,12081619370602332),(-21757574346970227,-10878787173485114),(2554629058389043,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR07RL : Box := [(9432317002704587,11790396253380733),(113187804032455044,127336279536511924),(5305678314021330,7074237752028440),(-16318180760227671,-10878787173485114),(8610882487532388,12081619370602332),(-21757574346970227,-10878787173485114),(2554629058389043,8610882487532388),(-8159090380113836,-6799241983428197),(0,4305441243766194)]

def ruleR07RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[10, 1, 11, 4, 12, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR07RL : EfficientHigh.check ruleR07RL boxR07RL = true := by decide +kernel

theorem areaR07RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RL boxR07RL).symm.trans geometryR07RL) hit

def boxR07RR : Box := [(9432317002704587,11790396253380733),(113187804032455044,127336279536511924),(5305678314021330,7074237752028440),(-16318180760227671,-10878787173485114),(8610882487532388,12081619370602332),(-21757574346970227,-10878787173485114),(2554629058389043,8610882487532388),(-6799241983428197,-5439393586742557),(0,4305441243766194)]

def boxR07RRL : Box := [(9432317002704587,11790396253380733),(113187804032455044,127336279536511924),(5305678314021330,7074237752028440),(-16318180760227671,-10878787173485114),(8610882487532388,12081619370602332),(-21757574346970227,-10878787173485114),(2554629058389043,8610882487532388),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def boxR07RRLL : Box := [(9432317002704587,11790396253380733),(113187804032455044,127336279536511924),(5305678314021330,7074237752028440),(-16318180760227671,-10878787173485114),(8610882487532388,12081619370602332),(-21757574346970227,-16318180760227671),(2554629058389043,8610882487532388),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def ruleR07RRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 5, 10, 1, 4, 7]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR07RRLL : EfficientHigh.check ruleR07RRLL boxR07RRLL = true := by decide +kernel

theorem areaR07RRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RRLL boxR07RRLL).symm.trans geometryR07RRLL) hit

def boxR07RRLR : Box := [(9432317002704587,11790396253380733),(113187804032455044,127336279536511924),(5305678314021330,7074237752028440),(-16318180760227671,-10878787173485114),(8610882487532388,12081619370602332),(-16318180760227671,-10878787173485114),(2554629058389043,8610882487532388),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def boxR07RRLRL : Box := [(9432317002704587,10611356628042660),(113187804032455044,127336279536511924),(5305678314021330,7074237752028440),(-16318180760227671,-10878787173485114),(8610882487532388,12081619370602332),(-16318180760227671,-10878787173485114),(2554629058389043,8610882487532388),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def boxR07RRLRLL : Box := [(9432317002704587,10611356628042660),(113187804032455044,127336279536511924),(5305678314021330,6189958033024885),(-16318180760227671,-10878787173485114),(8610882487532388,12081619370602332),(-16318180760227671,-10878787173485114),(2554629058389043,8610882487532388),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def ruleR07RRLRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[10, 1, 11, 4, 12, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR07RRLRLL : EfficientHigh.check ruleR07RRLRLL boxR07RRLRLL = true := by decide +kernel

theorem areaR07RRLRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRLRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RRLRLL boxR07RRLRLL).symm.trans geometryR07RRLRLL) hit

def boxR07RRLRLR : Box := [(9432317002704587,10611356628042660),(113187804032455044,127336279536511924),(6189958033024885,7074237752028440),(-16318180760227671,-10878787173485114),(8610882487532388,12081619370602332),(-16318180760227671,-10878787173485114),(2554629058389043,8610882487532388),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def ruleR07RRLRLR : FullHigh.Rule := .corner [⟨⟨7391022789943296,[4, 12, 9, 8, 5, 10, 1]⟩,.terminal⟩,⟨⟨63252192363634432,[12, 9, 2, 10, 1, 11, 4]⟩,.terminal⟩,⟨⟨1414378884350208,[4, 12, 9, 8, 10, 1]⟩,.terminal⟩] .done

theorem geometryR07RRLRLR : EfficientHigh.check ruleR07RRLRLR boxR07RRLRLR = true := by decide +kernel

theorem areaR07RRLRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRLRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RRLRLR boxR07RRLRLR).symm.trans geometryR07RRLRLR) hit

theorem areaR07RRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRLRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR07RRLRL 2 hit with left | right
  · exact areaR07RRLRLL p w left
  · exact areaR07RRLRLR p w right

def boxR07RRLRR : Box := [(10611356628042660,11790396253380733),(113187804032455044,127336279536511924),(5305678314021330,7074237752028440),(-16318180760227671,-10878787173485114),(8610882487532388,12081619370602332),(-16318180760227671,-10878787173485114),(2554629058389043,8610882487532388),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def ruleR07RRLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[10, 1, 11, 4, 12, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR07RRLRR : EfficientHigh.check ruleR07RRLRR boxR07RRLRR = true := by decide +kernel

theorem areaR07RRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RRLRR boxR07RRLRR).symm.trans geometryR07RRLRR) hit

theorem areaR07RRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR07RRLR 0 hit with left | right
  · exact areaR07RRLRL p w left
  · exact areaR07RRLRR p w right

theorem areaR07RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR07RRL 5 hit with left | right
  · exact areaR07RRLL p w left
  · exact areaR07RRLR p w right

def boxR07RRR : Box := [(9432317002704587,11790396253380733),(113187804032455044,127336279536511924),(5305678314021330,7074237752028440),(-16318180760227671,-10878787173485114),(8610882487532388,12081619370602332),(-21757574346970227,-10878787173485114),(2554629058389043,8610882487532388),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]

def ruleR07RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[10, 1, 11, 4, 12, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR07RRR : EfficientHigh.check ruleR07RRR boxR07RRR = true := by decide +kernel

theorem areaR07RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RRR boxR07RRR).symm.trans geometryR07RRR) hit

theorem areaR07RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR07RR 8 hit with left | right
  · exact areaR07RRL p w left
  · exact areaR07RRR p w right

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR07R 7 hit with left | right
  · exact areaR07RL p w left
  · exact areaR07RR p w right

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR07 2 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : stationaryView.lookup (270,17947,0,0) = some boxR07 := by native_decide

def boxR08 : Box := [(9432317002704587,11790396253380733),(113187804032455044,127336279536511924),(3537118876014220,7074237752028440),(-21757574346970227,-16318180760227671),(8610882487532388,15500763736917058),(-21757574346970227,-10878787173485114),(2438555803608988,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR08L : Box := [(9432317002704587,11790396253380733),(113187804032455044,127336279536511924),(3537118876014220,5305678314021330),(-21757574346970227,-16318180760227671),(8610882487532388,15500763736917058),(-21757574346970227,-10878787173485114),(2438555803608988,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR08L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[10, 1, 11, 4, 12, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR08L : EfficientHigh.check ruleR08L boxR08L = true := by decide +kernel

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08L boxR08L).symm.trans geometryR08L) hit

def boxR08R : Box := [(9432317002704587,11790396253380733),(113187804032455044,127336279536511924),(5305678314021330,7074237752028440),(-21757574346970227,-16318180760227671),(8610882487532388,15500763736917058),(-21757574346970227,-10878787173485114),(2438555803608988,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR08RL : Box := [(9432317002704587,11790396253380733),(113187804032455044,127336279536511924),(5305678314021330,7074237752028440),(-21757574346970227,-16318180760227671),(8610882487532388,15500763736917058),(-21757574346970227,-10878787173485114),(2438555803608988,8610882487532388),(-8159090380113836,-6799241983428197),(0,4305441243766194)]

def ruleR08RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[10, 1, 11, 4, 12, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR08RL : EfficientHigh.check ruleR08RL boxR08RL = true := by decide +kernel

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RL boxR08RL).symm.trans geometryR08RL) hit

def boxR08RR : Box := [(9432317002704587,11790396253380733),(113187804032455044,127336279536511924),(5305678314021330,7074237752028440),(-21757574346970227,-16318180760227671),(8610882487532388,15500763736917058),(-21757574346970227,-10878787173485114),(2438555803608988,8610882487532388),(-6799241983428197,-5439393586742557),(0,4305441243766194)]

def boxR08RRL : Box := [(9432317002704587,11790396253380733),(113187804032455044,127336279536511924),(5305678314021330,7074237752028440),(-21757574346970227,-16318180760227671),(8610882487532388,15500763736917058),(-21757574346970227,-10878787173485114),(2438555803608988,8610882487532388),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def boxR08RRLL : Box := [(9432317002704587,11790396253380733),(113187804032455044,127336279536511924),(5305678314021330,7074237752028440),(-21757574346970227,-16318180760227671),(8610882487532388,15500763736917058),(-21757574346970227,-16318180760227671),(2438555803608988,8610882487532388),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def boxR08RRLLL : Box := [(9432317002704587,10611356628042660),(113187804032455044,127336279536511924),(5305678314021330,7074237752028440),(-21757574346970227,-16318180760227671),(8610882487532388,15500763736917058),(-21757574346970227,-16318180760227671),(2438555803608988,8610882487532388),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def boxR08RRLLLL : Box := [(9432317002704587,10611356628042660),(113187804032455044,127336279536511924),(5305678314021330,7074237752028440),(-21757574346970227,-16318180760227671),(8610882487532388,15500763736917058),(-21757574346970227,-16318180760227671),(2438555803608988,8610882487532388),(-6799241983428197,-6119317785085377),(0,2152720621883097)]

def ruleR08RRLLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[10, 1, 11, 4, 12, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR08RRLLLL : EfficientHigh.check ruleR08RRLLLL boxR08RRLLLL = true := by decide +kernel

theorem areaR08RRLLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRLLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RRLLLL boxR08RRLLLL).symm.trans geometryR08RRLLLL) hit

def boxR08RRLLLR : Box := [(9432317002704587,10611356628042660),(113187804032455044,127336279536511924),(5305678314021330,7074237752028440),(-21757574346970227,-16318180760227671),(8610882487532388,15500763736917058),(-21757574346970227,-16318180760227671),(2438555803608988,8610882487532388),(-6119317785085377,-5439393586742557),(0,2152720621883097)]

def boxR08RRLLLRL : Box := [(9432317002704587,10611356628042660),(113187804032455044,127336279536511924),(5305678314021330,7074237752028440),(-21757574346970227,-16318180760227671),(8610882487532388,15500763736917058),(-21757574346970227,-16318180760227671),(2438555803608988,8610882487532388),(-6119317785085377,-5439393586742557),(0,1076360310941548)]

def ruleR08RRLLLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 5, 10, 1, 4, 7]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩] (.branch (0,1) (.branch (1,1) .done (.branch (1,0) .done .done)) .done)

theorem geometryR08RRLLLRL : EfficientHigh.check ruleR08RRLLLRL boxR08RRLLLRL = true := by decide +kernel

theorem areaR08RRLLLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRLLLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RRLLLRL boxR08RRLLLRL).symm.trans geometryR08RRLLLRL) hit

def boxR08RRLLLRR : Box := [(9432317002704587,10611356628042660),(113187804032455044,127336279536511924),(5305678314021330,7074237752028440),(-21757574346970227,-16318180760227671),(8610882487532388,15500763736917058),(-21757574346970227,-16318180760227671),(2438555803608988,8610882487532388),(-6119317785085377,-5439393586742557),(1076360310941548,2152720621883097)]

def ruleR08RRLLLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[10, 1, 11, 4, 12, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR08RRLLLRR : EfficientHigh.check ruleR08RRLLLRR boxR08RRLLLRR = true := by decide +kernel

theorem areaR08RRLLLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRLLLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RRLLLRR boxR08RRLLLRR).symm.trans geometryR08RRLLLRR) hit

theorem areaR08RRLLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRLLLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08RRLLLR 8 hit with left | right
  · exact areaR08RRLLLRL p w left
  · exact areaR08RRLLLRR p w right

theorem areaR08RRLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRLLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08RRLLL 7 hit with left | right
  · exact areaR08RRLLLL p w left
  · exact areaR08RRLLLR p w right

def boxR08RRLLR : Box := [(10611356628042660,11790396253380733),(113187804032455044,127336279536511924),(5305678314021330,7074237752028440),(-21757574346970227,-16318180760227671),(8610882487532388,15500763736917058),(-21757574346970227,-16318180760227671),(2438555803608988,8610882487532388),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def ruleR08RRLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[10, 1, 11, 4, 12, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR08RRLLR : EfficientHigh.check ruleR08RRLLR boxR08RRLLR = true := by decide +kernel

theorem areaR08RRLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RRLLR boxR08RRLLR).symm.trans geometryR08RRLLR) hit

theorem areaR08RRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08RRLL 0 hit with left | right
  · exact areaR08RRLLL p w left
  · exact areaR08RRLLR p w right

def boxR08RRLR : Box := [(9432317002704587,11790396253380733),(113187804032455044,127336279536511924),(5305678314021330,7074237752028440),(-21757574346970227,-16318180760227671),(8610882487532388,15500763736917058),(-16318180760227671,-10878787173485114),(2438555803608988,8610882487532388),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def boxR08RRLRL : Box := [(9432317002704587,10611356628042660),(113187804032455044,127336279536511924),(5305678314021330,7074237752028440),(-21757574346970227,-16318180760227671),(8610882487532388,15500763736917058),(-16318180760227671,-10878787173485114),(2438555803608988,8610882487532388),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def boxR08RRLRLL : Box := [(9432317002704587,10611356628042660),(113187804032455044,127336279536511924),(5305678314021330,7074237752028440),(-21757574346970227,-16318180760227671),(8610882487532388,15500763736917058),(-16318180760227671,-10878787173485114),(2438555803608988,8610882487532388),(-6799241983428197,-6119317785085377),(0,2152720621883097)]

def ruleR08RRLRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[10, 1, 11, 4, 12, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR08RRLRLL : EfficientHigh.check ruleR08RRLRLL boxR08RRLRLL = true := by decide +kernel

theorem areaR08RRLRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRLRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RRLRLL boxR08RRLRLL).symm.trans geometryR08RRLRLL) hit

def boxR08RRLRLR : Box := [(9432317002704587,10611356628042660),(113187804032455044,127336279536511924),(5305678314021330,7074237752028440),(-21757574346970227,-16318180760227671),(8610882487532388,15500763736917058),(-16318180760227671,-10878787173485114),(2438555803608988,8610882487532388),(-6119317785085377,-5439393586742557),(0,2152720621883097)]

def boxR08RRLRLRL : Box := [(9432317002704587,10611356628042660),(113187804032455044,127336279536511924),(5305678314021330,7074237752028440),(-21757574346970227,-16318180760227671),(8610882487532388,15500763736917058),(-16318180760227671,-10878787173485114),(2438555803608988,8610882487532388),(-6119317785085377,-5439393586742557),(0,1076360310941548)]

def boxR08RRLRLRLL : Box := [(9432317002704587,10611356628042660),(113187804032455044,127336279536511924),(5305678314021330,7074237752028440),(-21757574346970227,-16318180760227671),(8610882487532388,12055823112224723),(-16318180760227671,-10878787173485114),(2438555803608988,8610882487532388),(-6119317785085377,-5439393586742557),(0,1076360310941548)]

def boxR08RRLRLRLLL : Box := [(9432317002704587,10611356628042660),(113187804032455044,127336279536511924),(5305678314021330,6189958033024885),(-21757574346970227,-16318180760227671),(8610882487532388,12055823112224723),(-16318180760227671,-10878787173485114),(2438555803608988,8610882487532388),(-6119317785085377,-5439393586742557),(0,1076360310941548)]

def ruleR08RRLRLRLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[10, 1, 11, 4, 12, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR08RRLRLRLLL : EfficientHigh.check ruleR08RRLRLRLLL boxR08RRLRLRLLL = true := by decide +kernel

theorem areaR08RRLRLRLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRLRLRLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RRLRLRLLL boxR08RRLRLRLLL).symm.trans geometryR08RRLRLRLLL) hit

def boxR08RRLRLRLLR : Box := [(9432317002704587,10611356628042660),(113187804032455044,127336279536511924),(6189958033024885,7074237752028440),(-21757574346970227,-16318180760227671),(8610882487532388,12055823112224723),(-16318180760227671,-10878787173485114),(2438555803608988,8610882487532388),(-6119317785085377,-5439393586742557),(0,1076360310941548)]

def boxR08RRLRLRLLRL : Box := [(9432317002704587,10611356628042660),(113187804032455044,127336279536511924),(6189958033024885,7074237752028440),(-21757574346970227,-16318180760227671),(8610882487532388,12055823112224723),(-16318180760227671,-10878787173485114),(2438555803608988,8610882487532388),(-6119317785085377,-5439393586742557),(0,538180155470774)]

def ruleR08RRLRLRLLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 5, 10, 1, 4, 0]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR08RRLRLRLLRL : EfficientHigh.check ruleR08RRLRLRLLRL boxR08RRLRLRLLRL = true := by decide +kernel

theorem areaR08RRLRLRLLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRLRLRLLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RRLRLRLLRL boxR08RRLRLRLLRL).symm.trans geometryR08RRLRLRLLRL) hit

def boxR08RRLRLRLLRR : Box := [(9432317002704587,10611356628042660),(113187804032455044,127336279536511924),(6189958033024885,7074237752028440),(-21757574346970227,-16318180760227671),(8610882487532388,12055823112224723),(-16318180760227671,-10878787173485114),(2438555803608988,8610882487532388),(-6119317785085377,-5439393586742557),(538180155470774,1076360310941548)]

def ruleR08RRLRLRLLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[10, 1, 11, 4, 12, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR08RRLRLRLLRR : EfficientHigh.check ruleR08RRLRLRLLRR boxR08RRLRLRLLRR = true := by decide +kernel

theorem areaR08RRLRLRLLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRLRLRLLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RRLRLRLLRR boxR08RRLRLRLLRR).symm.trans geometryR08RRLRLRLLRR) hit

theorem areaR08RRLRLRLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRLRLRLLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08RRLRLRLLR 8 hit with left | right
  · exact areaR08RRLRLRLLRL p w left
  · exact areaR08RRLRLRLLRR p w right

theorem areaR08RRLRLRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRLRLRLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08RRLRLRLL 2 hit with left | right
  · exact areaR08RRLRLRLLL p w left
  · exact areaR08RRLRLRLLR p w right

def boxR08RRLRLRLR : Box := [(9432317002704587,10611356628042660),(113187804032455044,127336279536511924),(5305678314021330,7074237752028440),(-21757574346970227,-16318180760227671),(12055823112224723,15500763736917058),(-16318180760227671,-10878787173485114),(2438555803608988,8610882487532388),(-6119317785085377,-5439393586742557),(0,1076360310941548)]

def ruleR08RRLRLRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 5, 10, 1, 4]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR08RRLRLRLR : EfficientHigh.check ruleR08RRLRLRLR boxR08RRLRLRLR = true := by decide +kernel

theorem areaR08RRLRLRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRLRLRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RRLRLRLR boxR08RRLRLRLR).symm.trans geometryR08RRLRLRLR) hit

theorem areaR08RRLRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRLRLRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08RRLRLRL 4 hit with left | right
  · exact areaR08RRLRLRLL p w left
  · exact areaR08RRLRLRLR p w right

def boxR08RRLRLRR : Box := [(9432317002704587,10611356628042660),(113187804032455044,127336279536511924),(5305678314021330,7074237752028440),(-21757574346970227,-16318180760227671),(8610882487532388,15500763736917058),(-16318180760227671,-10878787173485114),(2438555803608988,8610882487532388),(-6119317785085377,-5439393586742557),(1076360310941548,2152720621883097)]

def ruleR08RRLRLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[10, 1, 11, 4, 12, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR08RRLRLRR : EfficientHigh.check ruleR08RRLRLRR boxR08RRLRLRR = true := by decide +kernel

theorem areaR08RRLRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRLRLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RRLRLRR boxR08RRLRLRR).symm.trans geometryR08RRLRLRR) hit

theorem areaR08RRLRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRLRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08RRLRLR 8 hit with left | right
  · exact areaR08RRLRLRL p w left
  · exact areaR08RRLRLRR p w right

theorem areaR08RRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRLRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08RRLRL 7 hit with left | right
  · exact areaR08RRLRLL p w left
  · exact areaR08RRLRLR p w right

def boxR08RRLRR : Box := [(10611356628042660,11790396253380733),(113187804032455044,127336279536511924),(5305678314021330,7074237752028440),(-21757574346970227,-16318180760227671),(8610882487532388,15500763736917058),(-16318180760227671,-10878787173485114),(2438555803608988,8610882487532388),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def ruleR08RRLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[10, 1, 11, 4, 12, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR08RRLRR : EfficientHigh.check ruleR08RRLRR boxR08RRLRR = true := by decide +kernel

theorem areaR08RRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RRLRR boxR08RRLRR).symm.trans geometryR08RRLRR) hit

theorem areaR08RRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08RRLR 0 hit with left | right
  · exact areaR08RRLRL p w left
  · exact areaR08RRLRR p w right

theorem areaR08RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08RRL 5 hit with left | right
  · exact areaR08RRLL p w left
  · exact areaR08RRLR p w right

def boxR08RRR : Box := [(9432317002704587,11790396253380733),(113187804032455044,127336279536511924),(5305678314021330,7074237752028440),(-21757574346970227,-16318180760227671),(8610882487532388,15500763736917058),(-21757574346970227,-10878787173485114),(2438555803608988,8610882487532388),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]

def ruleR08RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[10, 1, 11, 4, 12, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR08RRR : EfficientHigh.check ruleR08RRR boxR08RRR = true := by decide +kernel

theorem areaR08RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RRR boxR08RRR).symm.trans geometryR08RRR) hit

theorem areaR08RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08RR 8 hit with left | right
  · exact areaR08RRL p w left
  · exact areaR08RRR p w right

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08R 7 hit with left | right
  · exact areaR08RL p w left
  · exact areaR08RR p w right

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08 2 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : stationaryView.lookup (270,17947,1,0) = some boxR08 := by native_decide

def boxR09 : Box := [(9432317002704587,18864634005409174),(127336279536511924,141484755040568805),(0,7074237752028440),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR09L : Box := [(9432317002704587,14148475504056880),(127336279536511924,141484755040568805),(0,7074237752028440),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR09LL : Box := [(9432317002704587,14148475504056880),(127336279536511924,141484755040568805),(0,3537118876014220),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR09LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[10, 1, 11, 4, 12, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR09LL : EfficientHigh.check ruleR09LL boxR09LL = true := by decide +kernel

theorem areaR09LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LL boxR09LL).symm.trans geometryR09LL) hit

def boxR09LR : Box := [(9432317002704587,14148475504056880),(127336279536511924,141484755040568805),(3537118876014220,7074237752028440),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR09LRL : Box := [(9432317002704587,11790396253380733),(127336279536511924,141484755040568805),(3537118876014220,7074237752028440),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR09LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 1, 6, 4, 7]⟩,(.cut 2 5 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR09LRL : EfficientHigh.check ruleR09LRL boxR09LRL = true := by decide +kernel

theorem areaR09LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LRL boxR09LRL).symm.trans geometryR09LRL) hit

def boxR09LRR : Box := [(11790396253380733,14148475504056880),(127336279536511924,141484755040568805),(3537118876014220,7074237752028440),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR09LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[10, 1, 11, 4, 12, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR09LRR : EfficientHigh.check ruleR09LRR boxR09LRR = true := by decide +kernel

theorem areaR09LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LRR boxR09LRR).symm.trans geometryR09LRR) hit

theorem areaR09LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09LR 0 hit with left | right
  · exact areaR09LRL p w left
  · exact areaR09LRR p w right

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09L 2 hit with left | right
  · exact areaR09LL p w left
  · exact areaR09LR p w right

def boxR09R : Box := [(14148475504056880,18864634005409174),(127336279536511924,141484755040568805),(0,7074237752028440),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR09R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[10, 1, 11, 4, 12, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR09R : EfficientHigh.check ruleR09R boxR09R = true := by decide +kernel

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09R boxR09R).symm.trans geometryR09R) hit

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09 0 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : stationaryView.lookup (270,17947,4,0) = some boxR09 := by native_decide

def boxR10 : Box := [(9432317002704587,18864634005409174),(127336279536511924,141484755040568805),(0,7074237752028440),(-21757574346970227,-10878787173485114),(8610882487532388,11687584667396909),(-10878787173485114,0),(709102209680620,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR10L : Box := [(9432317002704587,14148475504056880),(127336279536511924,141484755040568805),(0,7074237752028440),(-21757574346970227,-10878787173485114),(8610882487532388,11687584667396909),(-10878787173485114,0),(709102209680620,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR10LL : Box := [(9432317002704587,14148475504056880),(127336279536511924,141484755040568805),(0,3537118876014220),(-21757574346970227,-10878787173485114),(8610882487532388,11687584667396909),(-10878787173485114,0),(709102209680620,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR10LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[10, 1, 11, 4, 12, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR10LL : EfficientHigh.check ruleR10LL boxR10LL = true := by decide +kernel

theorem areaR10LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LL boxR10LL).symm.trans geometryR10LL) hit

def boxR10LR : Box := [(9432317002704587,14148475504056880),(127336279536511924,141484755040568805),(3537118876014220,7074237752028440),(-21757574346970227,-10878787173485114),(8610882487532388,11687584667396909),(-10878787173485114,0),(709102209680620,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR10LRL : Box := [(9432317002704587,11790396253380733),(127336279536511924,141484755040568805),(3537118876014220,7074237752028440),(-21757574346970227,-10878787173485114),(8610882487532388,11687584667396909),(-10878787173485114,0),(709102209680620,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR10LRLL : Box := [(9432317002704587,11790396253380733),(127336279536511924,141484755040568805),(3537118876014220,7074237752028440),(-21757574346970227,-10878787173485114),(8610882487532388,11687584667396909),(-10878787173485114,-5439393586742557),(709102209680620,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR10LRLLL : Box := [(9432317002704587,11790396253380733),(127336279536511924,141484755040568805),(3537118876014220,5305678314021330),(-21757574346970227,-10878787173485114),(8610882487532388,11687584667396909),(-10878787173485114,-5439393586742557),(709102209680620,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR10LRLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[10, 1, 11, 4, 12, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR10LRLLL : EfficientHigh.check ruleR10LRLLL boxR10LRLLL = true := by decide +kernel

theorem areaR10LRLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LRLLL boxR10LRLLL).symm.trans geometryR10LRLLL) hit

def boxR10LRLLR : Box := [(9432317002704587,11790396253380733),(127336279536511924,141484755040568805),(5305678314021330,7074237752028440),(-21757574346970227,-10878787173485114),(8610882487532388,11687584667396909),(-10878787173485114,-5439393586742557),(709102209680620,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR10LRLLRL : Box := [(9432317002704587,11790396253380733),(127336279536511924,141484755040568805),(5305678314021330,7074237752028440),(-21757574346970227,-10878787173485114),(8610882487532388,11687584667396909),(-10878787173485114,-5439393586742557),(709102209680620,8610882487532388),(-8159090380113836,-6799241983428197),(0,4305441243766194)]

def ruleR10LRLLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[10, 1, 11, 4, 12, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR10LRLLRL : EfficientHigh.check ruleR10LRLLRL boxR10LRLLRL = true := by decide +kernel

theorem areaR10LRLLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRLLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LRLLRL boxR10LRLLRL).symm.trans geometryR10LRLLRL) hit

def boxR10LRLLRR : Box := [(9432317002704587,11790396253380733),(127336279536511924,141484755040568805),(5305678314021330,7074237752028440),(-21757574346970227,-10878787173485114),(8610882487532388,11687584667396909),(-10878787173485114,-5439393586742557),(709102209680620,8610882487532388),(-6799241983428197,-5439393586742557),(0,4305441243766194)]

def boxR10LRLLRRL : Box := [(9432317002704587,11790396253380733),(127336279536511924,141484755040568805),(5305678314021330,7074237752028440),(-21757574346970227,-10878787173485114),(8610882487532388,11687584667396909),(-10878787173485114,-5439393586742557),(709102209680620,8610882487532388),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def boxR10LRLLRRLL : Box := [(9432317002704587,11790396253380733),(127336279536511924,141484755040568805),(5305678314021330,7074237752028440),(-21757574346970227,-16318180760227671),(8610882487532388,11687584667396909),(-10878787173485114,-5439393586742557),(709102209680620,8610882487532388),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def ruleR10LRLLRRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 8, 10, 1, 6, 4]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR10LRLLRRLL : EfficientHigh.check ruleR10LRLLRRLL boxR10LRLLRRLL = true := by decide +kernel

theorem areaR10LRLLRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRLLRRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LRLLRRLL boxR10LRLLRRLL).symm.trans geometryR10LRLLRRLL) hit

def boxR10LRLLRRLR : Box := [(9432317002704587,11790396253380733),(127336279536511924,141484755040568805),(5305678314021330,7074237752028440),(-16318180760227671,-10878787173485114),(8610882487532388,11687584667396909),(-10878787173485114,-5439393586742557),(709102209680620,8610882487532388),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def ruleR10LRLLRRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 10, 1, 4, 12]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩] (.branch (1,1) .done (.branch (0,1) (.branch (1,3) (.branch (2,1) .done (.branch (2,0) .done (.branch (2,3) .done .done))) .done) .done))

theorem geometryR10LRLLRRLR : EfficientHigh.check ruleR10LRLLRRLR boxR10LRLLRRLR = true := by decide +kernel

theorem areaR10LRLLRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRLLRRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LRLLRRLR boxR10LRLLRRLR).symm.trans geometryR10LRLLRRLR) hit

theorem areaR10LRLLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRLLRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10LRLLRRL 3 hit with left | right
  · exact areaR10LRLLRRLL p w left
  · exact areaR10LRLLRRLR p w right

def boxR10LRLLRRR : Box := [(9432317002704587,11790396253380733),(127336279536511924,141484755040568805),(5305678314021330,7074237752028440),(-21757574346970227,-10878787173485114),(8610882487532388,11687584667396909),(-10878787173485114,-5439393586742557),(709102209680620,8610882487532388),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]

def ruleR10LRLLRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[10, 1, 11, 4, 12, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR10LRLLRRR : EfficientHigh.check ruleR10LRLLRRR boxR10LRLLRRR = true := by decide +kernel

theorem areaR10LRLLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRLLRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LRLLRRR boxR10LRLLRRR).symm.trans geometryR10LRLLRRR) hit

theorem areaR10LRLLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRLLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10LRLLRR 8 hit with left | right
  · exact areaR10LRLLRRL p w left
  · exact areaR10LRLLRRR p w right

theorem areaR10LRLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRLLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10LRLLR 7 hit with left | right
  · exact areaR10LRLLRL p w left
  · exact areaR10LRLLRR p w right

theorem areaR10LRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10LRLL 2 hit with left | right
  · exact areaR10LRLLL p w left
  · exact areaR10LRLLR p w right

def boxR10LRLR : Box := [(9432317002704587,11790396253380733),(127336279536511924,141484755040568805),(3537118876014220,7074237752028440),(-21757574346970227,-10878787173485114),(8610882487532388,11687584667396909),(-5439393586742557,0),(709102209680620,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR10LRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 8, 5, 1, 6, 4, 12]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR10LRLR : EfficientHigh.check ruleR10LRLR boxR10LRLR = true := by decide +kernel

theorem areaR10LRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LRLR boxR10LRLR).symm.trans geometryR10LRLR) hit

theorem areaR10LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10LRL 5 hit with left | right
  · exact areaR10LRLL p w left
  · exact areaR10LRLR p w right

def boxR10LRR : Box := [(11790396253380733,14148475504056880),(127336279536511924,141484755040568805),(3537118876014220,7074237752028440),(-21757574346970227,-10878787173485114),(8610882487532388,11687584667396909),(-10878787173485114,0),(709102209680620,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR10LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[10, 1, 11, 4, 12, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR10LRR : EfficientHigh.check ruleR10LRR boxR10LRR = true := by decide +kernel

theorem areaR10LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LRR boxR10LRR).symm.trans geometryR10LRR) hit

theorem areaR10LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10LR 0 hit with left | right
  · exact areaR10LRL p w left
  · exact areaR10LRR p w right

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10L 2 hit with left | right
  · exact areaR10LL p w left
  · exact areaR10LR p w right

def boxR10R : Box := [(14148475504056880,18864634005409174),(127336279536511924,141484755040568805),(0,7074237752028440),(-21757574346970227,-10878787173485114),(8610882487532388,11687584667396909),(-10878787173485114,0),(709102209680620,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR10R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[10, 1, 11, 4, 12, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR10R : EfficientHigh.check ruleR10R boxR10R = true := by decide +kernel

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10R boxR10R).symm.trans geometryR10R) hit

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10 0 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : stationaryView.lookup (270,17947,6,0) = some boxR10 := by native_decide

def boxR11 : Box := [(9432317002704587,18864634005409174),(113187804032455044,127336279536511924),(0,7074237752028440),(-10878787173485114,0),(8610882487532388,12457698762525383),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR11L : Box := [(9432317002704587,14148475504056880),(113187804032455044,127336279536511924),(0,7074237752028440),(-10878787173485114,0),(8610882487532388,12457698762525383),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR11LL : Box := [(9432317002704587,14148475504056880),(113187804032455044,127336279536511924),(0,3537118876014220),(-10878787173485114,0),(8610882487532388,12457698762525383),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR11LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[10, 1, 11, 4, 12, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR11LL : EfficientHigh.check ruleR11LL boxR11LL = true := by decide +kernel

theorem areaR11LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LL boxR11LL).symm.trans geometryR11LL) hit

def boxR11LR : Box := [(9432317002704587,14148475504056880),(113187804032455044,127336279536511924),(3537118876014220,7074237752028440),(-10878787173485114,0),(8610882487532388,12457698762525383),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR11LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 5, 1, 4, 7, 12]⟩,(.cut 3 6 true (.side 4 true) .terminal .terminal)⟩] (.branch (1,1) .done (.branch (1,0) .done (.branch (0,0) (.branch (0,1) (.branch (2,0) .done (.branch (1,3) .done .done)) .done) .done)))

theorem geometryR11LR : EfficientHigh.check ruleR11LR boxR11LR = true := by decide +kernel

theorem areaR11LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LR boxR11LR).symm.trans geometryR11LR) hit

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11L 2 hit with left | right
  · exact areaR11LL p w left
  · exact areaR11LR p w right

def boxR11R : Box := [(14148475504056880,18864634005409174),(113187804032455044,127336279536511924),(0,7074237752028440),(-10878787173485114,0),(8610882487532388,12457698762525383),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR11R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[10, 1, 11, 4, 12, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR11R : EfficientHigh.check ruleR11R boxR11R = true := by decide +kernel

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11R boxR11R).symm.trans geometryR11R) hit

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11 0 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : stationaryView.lookup (270,17947,9,0) = some boxR11 := by native_decide

def boxR12 : Box := [(9432317002704587,18864634005409174),(127336279536511924,141484755040568805),(0,7074237752028440),(-10878787173485114,0),(8610882487532388,11081916089926152),(-10878787173485114,0),(1297675122965878,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR12L : Box := [(9432317002704587,14148475504056880),(127336279536511924,141484755040568805),(0,7074237752028440),(-10878787173485114,0),(8610882487532388,11081916089926152),(-10878787173485114,0),(1297675122965878,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR12LL : Box := [(9432317002704587,14148475504056880),(127336279536511924,141484755040568805),(0,3537118876014220),(-10878787173485114,0),(8610882487532388,11081916089926152),(-10878787173485114,0),(1297675122965878,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR12LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[10, 1, 11, 4, 12, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR12LL : EfficientHigh.check ruleR12LL boxR12LL = true := by decide +kernel

theorem areaR12LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LL boxR12LL).symm.trans geometryR12LL) hit

def boxR12LR : Box := [(9432317002704587,14148475504056880),(127336279536511924,141484755040568805),(3537118876014220,7074237752028440),(-10878787173485114,0),(8610882487532388,11081916089926152),(-10878787173485114,0),(1297675122965878,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR12LRL : Box := [(9432317002704587,11790396253380733),(127336279536511924,141484755040568805),(3537118876014220,7074237752028440),(-10878787173485114,0),(8610882487532388,11081916089926152),(-10878787173485114,0),(1297675122965878,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR12LRLL : Box := [(9432317002704587,11790396253380733),(127336279536511924,141484755040568805),(3537118876014220,7074237752028440),(-10878787173485114,-5439393586742557),(8610882487532388,11081916089926152),(-10878787173485114,0),(1297675122965878,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR12LRLLL : Box := [(9432317002704587,11790396253380733),(127336279536511924,141484755040568805),(3537118876014220,5305678314021330),(-10878787173485114,-5439393586742557),(8610882487532388,11081916089926152),(-10878787173485114,0),(1297675122965878,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR12LRLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[10, 1, 11, 4, 12, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR12LRLLL : EfficientHigh.check ruleR12LRLLL boxR12LRLLL = true := by decide +kernel

theorem areaR12LRLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LRLLL boxR12LRLLL).symm.trans geometryR12LRLLL) hit

def boxR12LRLLR : Box := [(9432317002704587,11790396253380733),(127336279536511924,141484755040568805),(5305678314021330,7074237752028440),(-10878787173485114,-5439393586742557),(8610882487532388,11081916089926152),(-10878787173485114,0),(1297675122965878,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR12LRLLRL : Box := [(9432317002704587,11790396253380733),(127336279536511924,141484755040568805),(5305678314021330,7074237752028440),(-10878787173485114,-5439393586742557),(8610882487532388,11081916089926152),(-10878787173485114,0),(1297675122965878,8610882487532388),(-8159090380113836,-6799241983428197),(0,4305441243766194)]

def ruleR12LRLLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[10, 1, 11, 4, 12, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR12LRLLRL : EfficientHigh.check ruleR12LRLLRL boxR12LRLLRL = true := by decide +kernel

theorem areaR12LRLLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRLLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LRLLRL boxR12LRLLRL).symm.trans geometryR12LRLLRL) hit

def boxR12LRLLRR : Box := [(9432317002704587,11790396253380733),(127336279536511924,141484755040568805),(5305678314021330,7074237752028440),(-10878787173485114,-5439393586742557),(8610882487532388,11081916089926152),(-10878787173485114,0),(1297675122965878,8610882487532388),(-6799241983428197,-5439393586742557),(0,4305441243766194)]

def boxR12LRLLRRL : Box := [(9432317002704587,11790396253380733),(127336279536511924,141484755040568805),(5305678314021330,7074237752028440),(-10878787173485114,-5439393586742557),(8610882487532388,11081916089926152),(-10878787173485114,0),(1297675122965878,8610882487532388),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def ruleR12LRLLRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 10, 1, 4, 12]⟩,.terminal⟩] .done

theorem geometryR12LRLLRRL : EfficientHigh.check ruleR12LRLLRRL boxR12LRLLRRL = true := by decide +kernel

theorem areaR12LRLLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRLLRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LRLLRRL boxR12LRLLRRL).symm.trans geometryR12LRLLRRL) hit

def boxR12LRLLRRR : Box := [(9432317002704587,11790396253380733),(127336279536511924,141484755040568805),(5305678314021330,7074237752028440),(-10878787173485114,-5439393586742557),(8610882487532388,11081916089926152),(-10878787173485114,0),(1297675122965878,8610882487532388),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]

def ruleR12LRLLRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[10, 1, 11, 4, 12, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR12LRLLRRR : EfficientHigh.check ruleR12LRLLRRR boxR12LRLLRRR = true := by decide +kernel

theorem areaR12LRLLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRLLRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LRLLRRR boxR12LRLLRRR).symm.trans geometryR12LRLLRRR) hit

theorem areaR12LRLLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRLLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12LRLLRR 8 hit with left | right
  · exact areaR12LRLLRRL p w left
  · exact areaR12LRLLRRR p w right

theorem areaR12LRLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRLLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12LRLLR 7 hit with left | right
  · exact areaR12LRLLRL p w left
  · exact areaR12LRLLRR p w right

theorem areaR12LRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12LRLL 2 hit with left | right
  · exact areaR12LRLLL p w left
  · exact areaR12LRLLR p w right

def boxR12LRLR : Box := [(9432317002704587,11790396253380733),(127336279536511924,141484755040568805),(3537118876014220,7074237752028440),(-5439393586742557,0),(8610882487532388,11081916089926152),(-10878787173485114,0),(1297675122965878,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR12LRLRL : Box := [(9432317002704587,11790396253380733),(127336279536511924,141484755040568805),(3537118876014220,5305678314021330),(-5439393586742557,0),(8610882487532388,11081916089926152),(-10878787173485114,0),(1297675122965878,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR12LRLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[10, 1, 11, 4, 12, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR12LRLRL : EfficientHigh.check ruleR12LRLRL boxR12LRLRL = true := by decide +kernel

theorem areaR12LRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LRLRL boxR12LRLRL).symm.trans geometryR12LRLRL) hit

def boxR12LRLRR : Box := [(9432317002704587,11790396253380733),(127336279536511924,141484755040568805),(5305678314021330,7074237752028440),(-5439393586742557,0),(8610882487532388,11081916089926152),(-10878787173485114,0),(1297675122965878,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR12LRLRRL : Box := [(9432317002704587,11790396253380733),(127336279536511924,141484755040568805),(5305678314021330,7074237752028440),(-5439393586742557,0),(8610882487532388,11081916089926152),(-10878787173485114,0),(1297675122965878,8610882487532388),(-8159090380113836,-6799241983428197),(0,4305441243766194)]

def ruleR12LRLRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[10, 1, 11, 4, 12, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR12LRLRRL : EfficientHigh.check ruleR12LRLRRL boxR12LRLRRL = true := by decide +kernel

theorem areaR12LRLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRLRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LRLRRL boxR12LRLRRL).symm.trans geometryR12LRLRRL) hit

def boxR12LRLRRR : Box := [(9432317002704587,11790396253380733),(127336279536511924,141484755040568805),(5305678314021330,7074237752028440),(-5439393586742557,0),(8610882487532388,11081916089926152),(-10878787173485114,0),(1297675122965878,8610882487532388),(-6799241983428197,-5439393586742557),(0,4305441243766194)]

def boxR12LRLRRRL : Box := [(9432317002704587,11790396253380733),(127336279536511924,141484755040568805),(5305678314021330,7074237752028440),(-5439393586742557,0),(8610882487532388,11081916089926152),(-10878787173485114,0),(1297675122965878,8610882487532388),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def ruleR12LRLRRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 10, 1, 4, 12]⟩,.terminal⟩] .done

theorem geometryR12LRLRRRL : EfficientHigh.check ruleR12LRLRRRL boxR12LRLRRRL = true := by decide +kernel

theorem areaR12LRLRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRLRRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LRLRRRL boxR12LRLRRRL).symm.trans geometryR12LRLRRRL) hit

def boxR12LRLRRRR : Box := [(9432317002704587,11790396253380733),(127336279536511924,141484755040568805),(5305678314021330,7074237752028440),(-5439393586742557,0),(8610882487532388,11081916089926152),(-10878787173485114,0),(1297675122965878,8610882487532388),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]

def ruleR12LRLRRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[10, 1, 11, 4, 12, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR12LRLRRRR : EfficientHigh.check ruleR12LRLRRRR boxR12LRLRRRR = true := by decide +kernel

theorem areaR12LRLRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRLRRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LRLRRRR boxR12LRLRRRR).symm.trans geometryR12LRLRRRR) hit

theorem areaR12LRLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRLRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12LRLRRR 8 hit with left | right
  · exact areaR12LRLRRRL p w left
  · exact areaR12LRLRRRR p w right

theorem areaR12LRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12LRLRR 7 hit with left | right
  · exact areaR12LRLRRL p w left
  · exact areaR12LRLRRR p w right

theorem areaR12LRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12LRLR 2 hit with left | right
  · exact areaR12LRLRL p w left
  · exact areaR12LRLRR p w right

theorem areaR12LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12LRL 3 hit with left | right
  · exact areaR12LRLL p w left
  · exact areaR12LRLR p w right

def boxR12LRR : Box := [(11790396253380733,14148475504056880),(127336279536511924,141484755040568805),(3537118876014220,7074237752028440),(-10878787173485114,0),(8610882487532388,11081916089926152),(-10878787173485114,0),(1297675122965878,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR12LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[10, 1, 11, 4, 12, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR12LRR : EfficientHigh.check ruleR12LRR boxR12LRR = true := by decide +kernel

theorem areaR12LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LRR boxR12LRR).symm.trans geometryR12LRR) hit

theorem areaR12LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12LR 0 hit with left | right
  · exact areaR12LRL p w left
  · exact areaR12LRR p w right

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12L 2 hit with left | right
  · exact areaR12LL p w left
  · exact areaR12LR p w right

def boxR12R : Box := [(14148475504056880,18864634005409174),(127336279536511924,141484755040568805),(0,7074237752028440),(-10878787173485114,0),(8610882487532388,11081916089926152),(-10878787173485114,0),(1297675122965878,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR12R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[10, 1, 11, 4, 12, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR12R : EfficientHigh.check ruleR12R boxR12R = true := by decide +kernel

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12R boxR12R).symm.trans geometryR12R) hit

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12 0 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : stationaryView.lookup (270,17947,14,0) = some boxR12 := by native_decide

def boxR13 : Box := [(9432317002704587,18864634005409174),(127336279536511924,141484755040568805),(0,7074237752028440),(-10878787173485114,0),(8610882487532388,14816823318498542),(-10878787173485114,0),(8610882487532388,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR13L : Box := [(9432317002704587,14148475504056880),(127336279536511924,141484755040568805),(0,7074237752028440),(-10878787173485114,0),(8610882487532388,14816823318498542),(-10878787173485114,0),(8610882487532388,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR13LL : Box := [(9432317002704587,14148475504056880),(127336279536511924,141484755040568805),(0,3537118876014220),(-10878787173485114,0),(8610882487532388,14816823318498542),(-10878787173485114,0),(8610882487532388,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR13LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[10, 1, 11, 4, 12, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR13LL : EfficientHigh.check ruleR13LL boxR13LL = true := by decide +kernel

theorem areaR13LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LL boxR13LL).symm.trans geometryR13LL) hit

def boxR13LR : Box := [(9432317002704587,14148475504056880),(127336279536511924,141484755040568805),(3537118876014220,7074237752028440),(-10878787173485114,0),(8610882487532388,14816823318498542),(-10878787173485114,0),(8610882487532388,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR13LRL : Box := [(9432317002704587,11790396253380733),(127336279536511924,141484755040568805),(3537118876014220,7074237752028440),(-10878787173485114,0),(8610882487532388,14816823318498542),(-10878787173485114,0),(8610882487532388,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR13LRLL : Box := [(9432317002704587,11790396253380733),(127336279536511924,141484755040568805),(3537118876014220,7074237752028440),(-10878787173485114,-5439393586742557),(8610882487532388,14816823318498542),(-10878787173485114,0),(8610882487532388,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR13LRLLL : Box := [(9432317002704587,11790396253380733),(127336279536511924,141484755040568805),(3537118876014220,5305678314021330),(-10878787173485114,-5439393586742557),(8610882487532388,14816823318498542),(-10878787173485114,0),(8610882487532388,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR13LRLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[10, 1, 11, 4, 12, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR13LRLLL : EfficientHigh.check ruleR13LRLLL boxR13LRLLL = true := by decide +kernel

theorem areaR13LRLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LRLLL boxR13LRLLL).symm.trans geometryR13LRLLL) hit

def boxR13LRLLR : Box := [(9432317002704587,11790396253380733),(127336279536511924,141484755040568805),(5305678314021330,7074237752028440),(-10878787173485114,-5439393586742557),(8610882487532388,14816823318498542),(-10878787173485114,0),(8610882487532388,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR13LRLLRL : Box := [(9432317002704587,11790396253380733),(127336279536511924,141484755040568805),(5305678314021330,7074237752028440),(-10878787173485114,-5439393586742557),(8610882487532388,14816823318498542),(-10878787173485114,0),(8610882487532388,17221764975064777),(-8159090380113836,-6799241983428197),(0,4305441243766194)]

def ruleR13LRLLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[10, 1, 11, 4, 12, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR13LRLLRL : EfficientHigh.check ruleR13LRLLRL boxR13LRLLRL = true := by decide +kernel

theorem areaR13LRLLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRLLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LRLLRL boxR13LRLLRL).symm.trans geometryR13LRLLRL) hit

def boxR13LRLLRR : Box := [(9432317002704587,11790396253380733),(127336279536511924,141484755040568805),(5305678314021330,7074237752028440),(-10878787173485114,-5439393586742557),(8610882487532388,14816823318498542),(-10878787173485114,0),(8610882487532388,17221764975064777),(-6799241983428197,-5439393586742557),(0,4305441243766194)]

def boxR13LRLLRRL : Box := [(9432317002704587,11790396253380733),(127336279536511924,141484755040568805),(5305678314021330,7074237752028440),(-10878787173485114,-5439393586742557),(8610882487532388,14816823318498542),(-10878787173485114,0),(8610882487532388,17221764975064777),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def boxR13LRLLRRLL : Box := [(9432317002704587,11790396253380733),(127336279536511924,141484755040568805),(5305678314021330,7074237752028440),(-10878787173485114,-5439393586742557),(8610882487532388,14816823318498542),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def boxR13LRLLRRLLL : Box := [(9432317002704587,11790396253380733),(127336279536511924,141484755040568805),(5305678314021330,7074237752028440),(-10878787173485114,-5439393586742557),(8610882487532388,14816823318498542),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777),(-6799241983428197,-6119317785085377),(0,2152720621883097)]

def ruleR13LRLLRRLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[10, 1, 11, 4, 12, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR13LRLLRRLLL : EfficientHigh.check ruleR13LRLLRRLLL boxR13LRLLRRLLL = true := by decide +kernel

theorem areaR13LRLLRRLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRLLRRLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LRLLRRLLL boxR13LRLLRRLLL).symm.trans geometryR13LRLLRRLLL) hit

def boxR13LRLLRRLLR : Box := [(9432317002704587,11790396253380733),(127336279536511924,141484755040568805),(5305678314021330,7074237752028440),(-10878787173485114,-5439393586742557),(8610882487532388,14816823318498542),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777),(-6119317785085377,-5439393586742557),(0,2152720621883097)]

def boxR13LRLLRRLLRL : Box := [(9432317002704587,11790396253380733),(127336279536511924,141484755040568805),(5305678314021330,7074237752028440),(-10878787173485114,-5439393586742557),(8610882487532388,14816823318498542),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777),(-6119317785085377,-5439393586742557),(0,1076360310941548)]

def ruleR13LRLLRRLLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 10, 1, 6, 4, 7, 12]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR13LRLLRRLLRL : EfficientHigh.check ruleR13LRLLRRLLRL boxR13LRLLRRLLRL = true := by decide +kernel

theorem areaR13LRLLRRLLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRLLRRLLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LRLLRRLLRL boxR13LRLLRRLLRL).symm.trans geometryR13LRLLRRLLRL) hit

def boxR13LRLLRRLLRR : Box := [(9432317002704587,11790396253380733),(127336279536511924,141484755040568805),(5305678314021330,7074237752028440),(-10878787173485114,-5439393586742557),(8610882487532388,14816823318498542),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777),(-6119317785085377,-5439393586742557),(1076360310941548,2152720621883097)]

def ruleR13LRLLRRLLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[10, 1, 11, 4, 12, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR13LRLLRRLLRR : EfficientHigh.check ruleR13LRLLRRLLRR boxR13LRLLRRLLRR = true := by decide +kernel

theorem areaR13LRLLRRLLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRLLRRLLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LRLLRRLLRR boxR13LRLLRRLLRR).symm.trans geometryR13LRLLRRLLRR) hit

theorem areaR13LRLLRRLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRLLRRLLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13LRLLRRLLR 8 hit with left | right
  · exact areaR13LRLLRRLLRL p w left
  · exact areaR13LRLLRRLLRR p w right

theorem areaR13LRLLRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRLLRRLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13LRLLRRLL 7 hit with left | right
  · exact areaR13LRLLRRLLL p w left
  · exact areaR13LRLLRRLLR p w right

def boxR13LRLLRRLR : Box := [(9432317002704587,11790396253380733),(127336279536511924,141484755040568805),(5305678314021330,7074237752028440),(-10878787173485114,-5439393586742557),(8610882487532388,14816823318498542),(-5439393586742557,0),(8610882487532388,17221764975064777),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def boxR13LRLLRRLRL : Box := [(9432317002704587,11790396253380733),(127336279536511924,141484755040568805),(5305678314021330,7074237752028440),(-10878787173485114,-5439393586742557),(8610882487532388,14816823318498542),(-5439393586742557,0),(8610882487532388,17221764975064777),(-6799241983428197,-6119317785085377),(0,2152720621883097)]

def ruleR13LRLLRRLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[10, 1, 11, 4, 12, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR13LRLLRRLRL : EfficientHigh.check ruleR13LRLLRRLRL boxR13LRLLRRLRL = true := by decide +kernel

theorem areaR13LRLLRRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRLLRRLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LRLLRRLRL boxR13LRLLRRLRL).symm.trans geometryR13LRLLRRLRL) hit

def boxR13LRLLRRLRR : Box := [(9432317002704587,11790396253380733),(127336279536511924,141484755040568805),(5305678314021330,7074237752028440),(-10878787173485114,-5439393586742557),(8610882487532388,14816823318498542),(-5439393586742557,0),(8610882487532388,17221764975064777),(-6119317785085377,-5439393586742557),(0,2152720621883097)]

def boxR13LRLLRRLRRL : Box := [(9432317002704587,11790396253380733),(127336279536511924,141484755040568805),(5305678314021330,7074237752028440),(-10878787173485114,-5439393586742557),(8610882487532388,14816823318498542),(-5439393586742557,0),(8610882487532388,17221764975064777),(-6119317785085377,-5439393586742557),(0,1076360310941548)]

def ruleR13LRLLRRLRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 10, 1, 6, 4, 12]⟩,.terminal⟩] .done

theorem geometryR13LRLLRRLRRL : EfficientHigh.check ruleR13LRLLRRLRRL boxR13LRLLRRLRRL = true := by decide +kernel

theorem areaR13LRLLRRLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRLLRRLRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LRLLRRLRRL boxR13LRLLRRLRRL).symm.trans geometryR13LRLLRRLRRL) hit

def boxR13LRLLRRLRRR : Box := [(9432317002704587,11790396253380733),(127336279536511924,141484755040568805),(5305678314021330,7074237752028440),(-10878787173485114,-5439393586742557),(8610882487532388,14816823318498542),(-5439393586742557,0),(8610882487532388,17221764975064777),(-6119317785085377,-5439393586742557),(1076360310941548,2152720621883097)]

def ruleR13LRLLRRLRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[10, 1, 11, 4, 12, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR13LRLLRRLRRR : EfficientHigh.check ruleR13LRLLRRLRRR boxR13LRLLRRLRRR = true := by decide +kernel

theorem areaR13LRLLRRLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRLLRRLRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LRLLRRLRRR boxR13LRLLRRLRRR).symm.trans geometryR13LRLLRRLRRR) hit

theorem areaR13LRLLRRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRLLRRLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13LRLLRRLRR 8 hit with left | right
  · exact areaR13LRLLRRLRRL p w left
  · exact areaR13LRLLRRLRRR p w right

theorem areaR13LRLLRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRLLRRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13LRLLRRLR 7 hit with left | right
  · exact areaR13LRLLRRLRL p w left
  · exact areaR13LRLLRRLRR p w right

theorem areaR13LRLLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRLLRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13LRLLRRL 5 hit with left | right
  · exact areaR13LRLLRRLL p w left
  · exact areaR13LRLLRRLR p w right

def boxR13LRLLRRR : Box := [(9432317002704587,11790396253380733),(127336279536511924,141484755040568805),(5305678314021330,7074237752028440),(-10878787173485114,-5439393586742557),(8610882487532388,14816823318498542),(-10878787173485114,0),(8610882487532388,17221764975064777),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]

def ruleR13LRLLRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[10, 1, 11, 4, 12, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR13LRLLRRR : EfficientHigh.check ruleR13LRLLRRR boxR13LRLLRRR = true := by decide +kernel

theorem areaR13LRLLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRLLRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LRLLRRR boxR13LRLLRRR).symm.trans geometryR13LRLLRRR) hit

theorem areaR13LRLLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRLLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13LRLLRR 8 hit with left | right
  · exact areaR13LRLLRRL p w left
  · exact areaR13LRLLRRR p w right

theorem areaR13LRLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRLLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13LRLLR 7 hit with left | right
  · exact areaR13LRLLRL p w left
  · exact areaR13LRLLRR p w right

theorem areaR13LRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13LRLL 2 hit with left | right
  · exact areaR13LRLLL p w left
  · exact areaR13LRLLR p w right

def boxR13LRLR : Box := [(9432317002704587,11790396253380733),(127336279536511924,141484755040568805),(3537118876014220,7074237752028440),(-5439393586742557,0),(8610882487532388,14816823318498542),(-10878787173485114,0),(8610882487532388,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR13LRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 1, 6, 4, 7, 12]⟩,(.cut 1 5 true (.side 1 true) .terminal .terminal)⟩] (.branch (1,3) .done .done)

theorem geometryR13LRLR : EfficientHigh.check ruleR13LRLR boxR13LRLR = true := by decide +kernel

theorem areaR13LRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LRLR boxR13LRLR).symm.trans geometryR13LRLR) hit

theorem areaR13LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13LRL 3 hit with left | right
  · exact areaR13LRLL p w left
  · exact areaR13LRLR p w right

def boxR13LRR : Box := [(11790396253380733,14148475504056880),(127336279536511924,141484755040568805),(3537118876014220,7074237752028440),(-10878787173485114,0),(8610882487532388,14816823318498542),(-10878787173485114,0),(8610882487532388,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR13LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[10, 1, 11, 4, 12, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR13LRR : EfficientHigh.check ruleR13LRR boxR13LRR = true := by decide +kernel

theorem areaR13LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LRR boxR13LRR).symm.trans geometryR13LRR) hit

theorem areaR13LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13LR 0 hit with left | right
  · exact areaR13LRL p w left
  · exact areaR13LRR p w right

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13L 2 hit with left | right
  · exact areaR13LL p w left
  · exact areaR13LR p w right

def boxR13R : Box := [(14148475504056880,18864634005409174),(127336279536511924,141484755040568805),(0,7074237752028440),(-10878787173485114,0),(8610882487532388,14816823318498542),(-10878787173485114,0),(8610882487532388,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR13R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[10, 1, 11, 4, 12, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR13R : EfficientHigh.check ruleR13R boxR13R = true := by decide +kernel

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13R boxR13R).symm.trans geometryR13R) hit

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13 0 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : stationaryView.lookup (270,17947,16,0) = some boxR13 := by native_decide

def boxR14 : Box := [(16506554754733027,18864634005409174),(113187804032455044,120262041784483484),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(8610882487532388,10533121130277650),(-16318180760227671,-13598483966856393),(6826081455623487,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR14 : FullHigh.Rule := .corner [⟨⟨11837928953919744,[9, 5, 1, 11, 4]⟩,.terminal⟩,⟨⟨60219665084008192,[9, 2, 5, 1, 4]⟩,.terminal⟩] .done

theorem geometryR14 : EfficientHigh.check ruleR14 boxR14 = true := by decide +kernel

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14 boxR14).symm.trans geometryR14) hit

theorem source_R14 : stationaryView.lookup (270,18033,2,0) = some boxR14 := by native_decide

def boxR15 : Box := [(14148475504056880,14737995316725916),(113187804032455044,120262041784483484),(8842797190035550,10611356628042660),(-21757574346970227,-19037877553598949),(8610882487532388,10763603109415485),(-19037877553598949,-16318180760227671),(10763603109415485,12916323731298582),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def boxR15L : Box := [(14148475504056880,14737995316725916),(113187804032455044,120262041784483484),(8842797190035550,9727076909039105),(-21757574346970227,-19037877553598949),(8610882487532388,10763603109415485),(-19037877553598949,-16318180760227671),(10763603109415485,12916323731298582),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def ruleR15L : FullHigh.Rule := .corner [⟨⟨36028797018963712,[2, 10, 1, 4, 0]⟩,.terminal⟩,⟨⟨36028797018964224,[9, 2, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR15L : EfficientHigh.check ruleR15L boxR15L = true := by decide +kernel

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15L boxR15L).symm.trans geometryR15L) hit

def boxR15R : Box := [(14148475504056880,14737995316725916),(113187804032455044,120262041784483484),(9727076909039105,10611356628042660),(-21757574346970227,-19037877553598949),(8610882487532388,10763603109415485),(-19037877553598949,-16318180760227671),(10763603109415485,12916323731298582),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def boxR15RL : Box := [(14148475504056880,14737995316725916),(113187804032455044,120262041784483484),(9727076909039105,10611356628042660),(-21757574346970227,-20397725950284588),(8610882487532388,10763603109415485),(-19037877553598949,-16318180760227671),(10763603109415485,12916323731298582),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def ruleR15RL : FullHigh.Rule := .corner [⟨⟨36028797018963712,[2, 10, 1, 4, 0]⟩,.terminal⟩,⟨⟨36028797018964224,[9, 2, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR15RL : EfficientHigh.check ruleR15RL boxR15RL = true := by decide +kernel

theorem areaR15RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RL boxR15RL).symm.trans geometryR15RL) hit

def boxR15RR : Box := [(14148475504056880,14737995316725916),(113187804032455044,120262041784483484),(9727076909039105,10611356628042660),(-20397725950284588,-19037877553598949),(8610882487532388,10763603109415485),(-19037877553598949,-16318180760227671),(10763603109415485,12916323731298582),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def boxR15RRL : Box := [(14148475504056880,14737995316725916),(113187804032455044,120262041784483484),(9727076909039105,10169216768540882),(-20397725950284588,-19037877553598949),(8610882487532388,10763603109415485),(-19037877553598949,-16318180760227671),(10763603109415485,12916323731298582),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def ruleR15RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 10, 1, 6, 4, 7]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR15RRL : EfficientHigh.check ruleR15RRL boxR15RRL = true := by decide +kernel

theorem areaR15RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RRL boxR15RRL).symm.trans geometryR15RRL) hit

def boxR15RRR : Box := [(14148475504056880,14737995316725916),(113187804032455044,120262041784483484),(10169216768540882,10611356628042660),(-20397725950284588,-19037877553598949),(8610882487532388,10763603109415485),(-19037877553598949,-16318180760227671),(10763603109415485,12916323731298582),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def boxR15RRRL : Box := [(14148475504056880,14737995316725916),(113187804032455044,116724922908469264),(10169216768540882,10611356628042660),(-20397725950284588,-19037877553598949),(8610882487532388,10763603109415485),(-19037877553598949,-16318180760227671),(10763603109415485,12916323731298582),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def boxR15RRRLL : Box := [(14148475504056880,14737995316725916),(113187804032455044,116724922908469264),(10169216768540882,10611356628042660),(-20397725950284588,-19717801751941769),(8610882487532388,10763603109415485),(-19037877553598949,-16318180760227671),(10763603109415485,12916323731298582),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def boxR15RRRLLL : Box := [(14148475504056880,14737995316725916),(113187804032455044,116724922908469264),(10169216768540882,10611356628042660),(-20397725950284588,-19717801751941769),(8610882487532388,9687242798473936),(-19037877553598949,-16318180760227671),(10763603109415485,12916323731298582),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def ruleR15RRRLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 10, 1, 6, 4, 7]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR15RRRLLL : EfficientHigh.check ruleR15RRRLLL boxR15RRRLLL = true := by decide +kernel

theorem areaR15RRRLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRRLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RRRLLL boxR15RRRLLL).symm.trans geometryR15RRRLLL) hit

def boxR15RRRLLR : Box := [(14148475504056880,14737995316725916),(113187804032455044,116724922908469264),(10169216768540882,10611356628042660),(-20397725950284588,-19717801751941769),(9687242798473936,10763603109415485),(-19037877553598949,-16318180760227671),(10763603109415485,12916323731298582),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def ruleR15RRRLLR : FullHigh.Rule := .corner [⟨⟨36028797018963712,[2, 10, 1, 4, 0]⟩,.terminal⟩,⟨⟨36028797018964224,[9, 2, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR15RRRLLR : EfficientHigh.check ruleR15RRRLLR boxR15RRRLLR = true := by decide +kernel

theorem areaR15RRRLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRRLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RRRLLR boxR15RRRLLR).symm.trans geometryR15RRRLLR) hit

theorem areaR15RRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRRLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15RRRLL 4 hit with left | right
  · exact areaR15RRRLLL p w left
  · exact areaR15RRRLLR p w right

def boxR15RRRLR : Box := [(14148475504056880,14737995316725916),(113187804032455044,116724922908469264),(10169216768540882,10611356628042660),(-19717801751941769,-19037877553598949),(8610882487532388,10763603109415485),(-19037877553598949,-16318180760227671),(10763603109415485,12916323731298582),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def boxR15RRRLRL : Box := [(14148475504056880,14737995316725916),(113187804032455044,116724922908469264),(10169216768540882,10611356628042660),(-19717801751941769,-19037877553598949),(8610882487532388,9687242798473936),(-19037877553598949,-16318180760227671),(10763603109415485,12916323731298582),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def ruleR15RRRLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 10, 1, 6, 4, 7]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR15RRRLRL : EfficientHigh.check ruleR15RRRLRL boxR15RRRLRL = true := by decide +kernel

theorem areaR15RRRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRRLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RRRLRL boxR15RRRLRL).symm.trans geometryR15RRRLRL) hit

def boxR15RRRLRR : Box := [(14148475504056880,14737995316725916),(113187804032455044,116724922908469264),(10169216768540882,10611356628042660),(-19717801751941769,-19037877553598949),(9687242798473936,10763603109415485),(-19037877553598949,-16318180760227671),(10763603109415485,12916323731298582),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def boxR15RRRLRRL : Box := [(14148475504056880,14737995316725916),(113187804032455044,116724922908469264),(10169216768540882,10611356628042660),(-19717801751941769,-19377839652770359),(9687242798473936,10763603109415485),(-19037877553598949,-16318180760227671),(10763603109415485,12916323731298582),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def ruleR15RRRLRRL : FullHigh.Rule := .corner [⟨⟨33400977586984192,[2, 10, 1, 4, 0]⟩,.terminal⟩,⟨⟨36028797018964224,[9, 2, 1, 11, 4]⟩,.terminal⟩,⟨⟨2627819431979520,[7, 2, 10, 1, 6, 4]⟩,.terminal⟩] .done

theorem geometryR15RRRLRRL : EfficientHigh.check ruleR15RRRLRRL boxR15RRRLRRL = true := by decide +kernel

theorem areaR15RRRLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRRLRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RRRLRRL boxR15RRRLRRL).symm.trans geometryR15RRRLRRL) hit

def boxR15RRRLRRR : Box := [(14148475504056880,14737995316725916),(113187804032455044,116724922908469264),(10169216768540882,10611356628042660),(-19377839652770359,-19037877553598949),(9687242798473936,10763603109415485),(-19037877553598949,-16318180760227671),(10763603109415485,12916323731298582),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def boxR15RRRLRRRL : Box := [(14148475504056880,14737995316725916),(113187804032455044,116724922908469264),(10169216768540882,10611356628042660),(-19377839652770359,-19037877553598949),(9687242798473936,10763603109415485),(-19037877553598949,-17678029156913310),(10763603109415485,12916323731298582),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def ruleR15RRRLRRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 1, 4, 7]⟩,.terminal⟩] .done

theorem geometryR15RRRLRRRL : EfficientHigh.check ruleR15RRRLRRRL boxR15RRRLRRRL = true := by decide +kernel

theorem areaR15RRRLRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRRLRRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RRRLRRRL boxR15RRRLRRRL).symm.trans geometryR15RRRLRRRL) hit

def boxR15RRRLRRRR : Box := [(14148475504056880,14737995316725916),(113187804032455044,116724922908469264),(10169216768540882,10611356628042660),(-19377839652770359,-19037877553598949),(9687242798473936,10763603109415485),(-17678029156913310,-16318180760227671),(10763603109415485,12916323731298582),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def boxR15RRRLRRRRL : Box := [(14148475504056880,14737995316725916),(113187804032455044,116724922908469264),(10169216768540882,10611356628042660),(-19377839652770359,-19037877553598949),(9687242798473936,10225422953944710),(-17678029156913310,-16318180760227671),(10763603109415485,12916323731298582),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def ruleR15RRRLRRRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 10, 1, 6, 4, 7]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR15RRRLRRRRL : EfficientHigh.check ruleR15RRRLRRRRL boxR15RRRLRRRRL = true := by decide +kernel

theorem areaR15RRRLRRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRRLRRRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RRRLRRRRL boxR15RRRLRRRRL).symm.trans geometryR15RRRLRRRRL) hit

def boxR15RRRLRRRRR : Box := [(14148475504056880,14737995316725916),(113187804032455044,116724922908469264),(10169216768540882,10611356628042660),(-19377839652770359,-19037877553598949),(10225422953944710,10763603109415485),(-17678029156913310,-16318180760227671),(10763603109415485,12916323731298582),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def boxR15RRRLRRRRRL : Box := [(14148475504056880,14737995316725916),(113187804032455044,116724922908469264),(10169216768540882,10611356628042660),(-19377839652770359,-19207858603184654),(10225422953944710,10763603109415485),(-17678029156913310,-16318180760227671),(10763603109415485,12916323731298582),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def ruleR15RRRLRRRRRL : FullHigh.Rule := .corner [⟨⟨28127573183262464,[2, 10, 1, 4, 0]⟩,.terminal⟩,⟨⟨35935862740099328,[9, 2, 1, 11, 4]⟩,.terminal⟩,⟨⟨7190001921131008,[9, 1, 6, 4, 7]⟩,.terminal⟩,⟨⟨804156193435136,[9, 10, 1, 6, 4]⟩,.terminal⟩] .done

theorem geometryR15RRRLRRRRRL : EfficientHigh.check ruleR15RRRLRRRRRL boxR15RRRLRRRRRL = true := by decide +kernel

theorem areaR15RRRLRRRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRRLRRRRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RRRLRRRRRL boxR15RRRLRRRRRL).symm.trans geometryR15RRRLRRRRRL) hit

def boxR15RRRLRRRRRR : Box := [(14148475504056880,14737995316725916),(113187804032455044,116724922908469264),(10169216768540882,10611356628042660),(-19207858603184654,-19037877553598949),(10225422953944710,10763603109415485),(-17678029156913310,-16318180760227671),(10763603109415485,12916323731298582),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def ruleR15RRRLRRRRRR : FullHigh.Rule := .corner [⟨⟨26289349058572288,[7, 9, 10, 1, 6, 4]⟩,.terminal⟩,⟨⟨45768244979355648,[9, 2, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR15RRRLRRRRRR : EfficientHigh.check ruleR15RRRLRRRRRR boxR15RRRLRRRRRR = true := by decide +kernel

theorem areaR15RRRLRRRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRRLRRRRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RRRLRRRRRR boxR15RRRLRRRRRR).symm.trans geometryR15RRRLRRRRRR) hit

theorem areaR15RRRLRRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRRLRRRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15RRRLRRRRR 3 hit with left | right
  · exact areaR15RRRLRRRRRL p w left
  · exact areaR15RRRLRRRRRR p w right

theorem areaR15RRRLRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRRLRRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15RRRLRRRR 4 hit with left | right
  · exact areaR15RRRLRRRRL p w left
  · exact areaR15RRRLRRRRR p w right

theorem areaR15RRRLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRRLRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15RRRLRRR 5 hit with left | right
  · exact areaR15RRRLRRRL p w left
  · exact areaR15RRRLRRRR p w right

theorem areaR15RRRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRRLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15RRRLRR 3 hit with left | right
  · exact areaR15RRRLRRL p w left
  · exact areaR15RRRLRRR p w right

theorem areaR15RRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15RRRLR 4 hit with left | right
  · exact areaR15RRRLRL p w left
  · exact areaR15RRRLRR p w right

theorem areaR15RRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15RRRL 3 hit with left | right
  · exact areaR15RRRLL p w left
  · exact areaR15RRRLR p w right

def boxR15RRRR : Box := [(14148475504056880,14737995316725916),(116724922908469264,120262041784483484),(10169216768540882,10611356628042660),(-20397725950284588,-19037877553598949),(8610882487532388,10763603109415485),(-19037877553598949,-16318180760227671),(10763603109415485,12916323731298582),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def ruleR15RRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 10, 1, 6, 4, 7]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR15RRRR : EfficientHigh.check ruleR15RRRR boxR15RRRR = true := by decide +kernel

theorem areaR15RRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RRRR boxR15RRRR).symm.trans geometryR15RRRR) hit

theorem areaR15RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15RRR 1 hit with left | right
  · exact areaR15RRRL p w left
  · exact areaR15RRRR p w right

theorem areaR15RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15RR 2 hit with left | right
  · exact areaR15RRL p w left
  · exact areaR15RRR p w right

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15R 3 hit with left | right
  · exact areaR15RL p w left
  · exact areaR15RR p w right

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15 2 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : stationaryView.lookup (270,18037,0,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.LateFirstP0270B018
