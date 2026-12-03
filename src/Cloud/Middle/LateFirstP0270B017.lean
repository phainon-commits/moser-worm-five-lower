import Dec03.DirectRoute
import Coverage.Historical.Snapshots.stationaryView
import Coverage.Historical.Snapshots.tailAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.LateFirstP0270B017
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(9432317002704587,14148475504056880),(155633230544625685,169781706048682566),(0,7074237752028440),(-21757574346970227,-16318180760227671),(6081071505681887,8610882487532388),(-16318180760227671,-11674842723043181),(11536956193395964,13888368425079244),(-8159090380113836,-5439393586742557),(408609072175533,4305441243766194)]

def ruleR00 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 8, 10, 1, 6, 4, 7]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR00 : EfficientHigh.check ruleR00 boxR00 = true := by decide +kernel

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00 boxR00).symm.trans geometryR00) hit

theorem source_R00 : stationaryView.lookup (270,17854,10,0) = some boxR00 := by native_decide

def boxR01 : Box := [(9432317002704587,14148475504056880),(155633230544625685,169781706048682566),(0,7074237752028440),(-16318180760227671,-10878787173485114),(4783748023774913,8610882487532388),(-10878787173485114,-5439393586742557),(10161053905190630,14603566707215473),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR01 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 8, 10, 1, 6, 4, 12]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR01 : EfficientHigh.check ruleR01 boxR01 = true := by decide +kernel

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01 boxR01).symm.trans geometryR01) hit

theorem source_R01 : stationaryView.lookup (270,17854,14,0) = some boxR01 := by native_decide

def boxR02 : Box := [(9432317002704587,14148475504056880),(141484755040568805,155633230544625685),(0,7074237752028440),(-10878787173485114,-5439393586742557),(0,8094090467123952),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR02L : Box := [(9432317002704587,14148475504056880),(141484755040568805,155633230544625685),(0,3537118876014220),(-10878787173485114,-5439393586742557),(0,8094090467123952),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR02L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[12, 9, 2, 10, 1, 11, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := by decide +kernel

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit

def boxR02R : Box := [(9432317002704587,14148475504056880),(141484755040568805,155633230544625685),(3537118876014220,7074237752028440),(-10878787173485114,-5439393586742557),(0,8094090467123952),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR02RL : Box := [(9432317002704587,11790396253380733),(141484755040568805,155633230544625685),(3537118876014220,7074237752028440),(-10878787173485114,-5439393586742557),(0,8094090467123952),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR02RLL : Box := [(9432317002704587,11790396253380733),(141484755040568805,155633230544625685),(3537118876014220,5305678314021330),(-10878787173485114,-5439393586742557),(0,8094090467123952),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR02RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[12, 9, 2, 10, 1, 11, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR02RLL : EfficientHigh.check ruleR02RLL boxR02RLL = true := by decide +kernel

theorem areaR02RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RLL boxR02RLL).symm.trans geometryR02RLL) hit

def boxR02RLR : Box := [(9432317002704587,11790396253380733),(141484755040568805,155633230544625685),(5305678314021330,7074237752028440),(-10878787173485114,-5439393586742557),(0,8094090467123952),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR02RLRL : Box := [(9432317002704587,11790396253380733),(141484755040568805,155633230544625685),(5305678314021330,7074237752028440),(-10878787173485114,-5439393586742557),(0,8094090467123952),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR02RLRLL : Box := [(9432317002704587,10611356628042660),(141484755040568805,155633230544625685),(5305678314021330,7074237752028440),(-10878787173485114,-5439393586742557),(0,8094090467123952),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR02RLRLLL : Box := [(9432317002704587,10611356628042660),(141484755040568805,155633230544625685),(5305678314021330,7074237752028440),(-10878787173485114,-5439393586742557),(0,8094090467123952),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-8159090380113836,-6799241983428197),(0,4305441243766194)]

def ruleR02RLRLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[12, 9, 2, 10, 1, 11, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR02RLRLLL : EfficientHigh.check ruleR02RLRLLL boxR02RLRLLL = true := by decide +kernel

theorem areaR02RLRLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLRLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RLRLLL boxR02RLRLLL).symm.trans geometryR02RLRLLL) hit

def boxR02RLRLLR : Box := [(9432317002704587,10611356628042660),(141484755040568805,155633230544625685),(5305678314021330,7074237752028440),(-10878787173485114,-5439393586742557),(0,8094090467123952),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-6799241983428197,-5439393586742557),(0,4305441243766194)]

def boxR02RLRLLRL : Box := [(9432317002704587,10611356628042660),(141484755040568805,155633230544625685),(5305678314021330,7074237752028440),(-10878787173485114,-5439393586742557),(0,8094090467123952),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def boxR02RLRLLRLL : Box := [(9432317002704587,10611356628042660),(141484755040568805,155633230544625685),(5305678314021330,7074237752028440),(-10878787173485114,-5439393586742557),(0,4047045233561976),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def ruleR02RLRLLRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 3, 1, 4, 7]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR02RLRLLRLL : EfficientHigh.check ruleR02RLRLLRLL boxR02RLRLLRLL = true := by decide +kernel

theorem areaR02RLRLLRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLRLLRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RLRLLRLL boxR02RLRLLRLL).symm.trans geometryR02RLRLLRLL) hit

def boxR02RLRLLRLR : Box := [(9432317002704587,10611356628042660),(141484755040568805,155633230544625685),(5305678314021330,7074237752028440),(-10878787173485114,-5439393586742557),(4047045233561976,8094090467123952),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def ruleR02RLRLLRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 10, 1, 4, 7]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR02RLRLLRLR : EfficientHigh.check ruleR02RLRLLRLR boxR02RLRLLRLR = true := by decide +kernel

theorem areaR02RLRLLRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLRLLRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RLRLLRLR boxR02RLRLLRLR).symm.trans geometryR02RLRLLRLR) hit

theorem areaR02RLRLLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLRLLRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02RLRLLRL 4 hit with left | right
  · exact areaR02RLRLLRLL p w left
  · exact areaR02RLRLLRLR p w right

def boxR02RLRLLRR : Box := [(9432317002704587,10611356628042660),(141484755040568805,155633230544625685),(5305678314021330,7074237752028440),(-10878787173485114,-5439393586742557),(0,8094090467123952),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]

def ruleR02RLRLLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[12, 9, 2, 10, 1, 11, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR02RLRLLRR : EfficientHigh.check ruleR02RLRLLRR boxR02RLRLLRR = true := by decide +kernel

theorem areaR02RLRLLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLRLLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RLRLLRR boxR02RLRLLRR).symm.trans geometryR02RLRLLRR) hit

theorem areaR02RLRLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLRLLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02RLRLLR 8 hit with left | right
  · exact areaR02RLRLLRL p w left
  · exact areaR02RLRLLRR p w right

theorem areaR02RLRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLRLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02RLRLL 7 hit with left | right
  · exact areaR02RLRLLL p w left
  · exact areaR02RLRLLR p w right

def boxR02RLRLR : Box := [(10611356628042660,11790396253380733),(141484755040568805,155633230544625685),(5305678314021330,7074237752028440),(-10878787173485114,-5439393586742557),(0,8094090467123952),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR02RLRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[12, 9, 2, 10, 1, 11, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR02RLRLR : EfficientHigh.check ruleR02RLRLR boxR02RLRLR = true := by decide +kernel

theorem areaR02RLRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RLRLR boxR02RLRLR).symm.trans geometryR02RLRLR) hit

theorem areaR02RLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02RLRL 0 hit with left | right
  · exact areaR02RLRLL p w left
  · exact areaR02RLRLR p w right

def boxR02RLRR : Box := [(9432317002704587,11790396253380733),(141484755040568805,155633230544625685),(5305678314021330,7074237752028440),(-10878787173485114,-5439393586742557),(0,8094090467123952),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR02RLRRL : Box := [(9432317002704587,10611356628042660),(141484755040568805,155633230544625685),(5305678314021330,7074237752028440),(-10878787173485114,-5439393586742557),(0,8094090467123952),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR02RLRRLL : Box := [(9432317002704587,10611356628042660),(141484755040568805,155633230544625685),(5305678314021330,7074237752028440),(-10878787173485114,-5439393586742557),(0,8094090467123952),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-8159090380113836,-6799241983428197),(0,4305441243766194)]

def ruleR02RLRRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[12, 9, 2, 10, 1, 11, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR02RLRRLL : EfficientHigh.check ruleR02RLRRLL boxR02RLRRLL = true := by decide +kernel

theorem areaR02RLRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLRRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RLRRLL boxR02RLRRLL).symm.trans geometryR02RLRRLL) hit

def boxR02RLRRLR : Box := [(9432317002704587,10611356628042660),(141484755040568805,155633230544625685),(5305678314021330,7074237752028440),(-10878787173485114,-5439393586742557),(0,8094090467123952),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-6799241983428197,-5439393586742557),(0,4305441243766194)]

def boxR02RLRRLRL : Box := [(9432317002704587,10611356628042660),(141484755040568805,155633230544625685),(5305678314021330,7074237752028440),(-10878787173485114,-5439393586742557),(0,8094090467123952),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def boxR02RLRRLRLL : Box := [(9432317002704587,10611356628042660),(141484755040568805,155633230544625685),(5305678314021330,7074237752028440),(-10878787173485114,-5439393586742557),(0,4047045233561976),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def ruleR02RLRRLRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 2, 3, 1, 4, 7]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR02RLRRLRLL : EfficientHigh.check ruleR02RLRRLRLL boxR02RLRRLRLL = true := by decide +kernel

theorem areaR02RLRRLRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLRRLRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RLRRLRLL boxR02RLRRLRLL).symm.trans geometryR02RLRRLRLL) hit

def boxR02RLRRLRLR : Box := [(9432317002704587,10611356628042660),(141484755040568805,155633230544625685),(5305678314021330,7074237752028440),(-10878787173485114,-5439393586742557),(4047045233561976,8094090467123952),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def ruleR02RLRRLRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 10, 1, 4, 7]⟩,.terminal⟩] .done

theorem geometryR02RLRRLRLR : EfficientHigh.check ruleR02RLRRLRLR boxR02RLRRLRLR = true := by decide +kernel

theorem areaR02RLRRLRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLRRLRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RLRRLRLR boxR02RLRRLRLR).symm.trans geometryR02RLRRLRLR) hit

theorem areaR02RLRRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLRRLRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02RLRRLRL 4 hit with left | right
  · exact areaR02RLRRLRLL p w left
  · exact areaR02RLRRLRLR p w right

def boxR02RLRRLRR : Box := [(9432317002704587,10611356628042660),(141484755040568805,155633230544625685),(5305678314021330,7074237752028440),(-10878787173485114,-5439393586742557),(0,8094090467123952),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]

def ruleR02RLRRLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[12, 9, 2, 10, 1, 11, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR02RLRRLRR : EfficientHigh.check ruleR02RLRRLRR boxR02RLRRLRR = true := by decide +kernel

theorem areaR02RLRRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLRRLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RLRRLRR boxR02RLRRLRR).symm.trans geometryR02RLRRLRR) hit

theorem areaR02RLRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLRRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02RLRRLR 8 hit with left | right
  · exact areaR02RLRRLRL p w left
  · exact areaR02RLRRLRR p w right

theorem areaR02RLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02RLRRL 7 hit with left | right
  · exact areaR02RLRRLL p w left
  · exact areaR02RLRRLR p w right

def boxR02RLRRR : Box := [(10611356628042660,11790396253380733),(141484755040568805,155633230544625685),(5305678314021330,7074237752028440),(-10878787173485114,-5439393586742557),(0,8094090467123952),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR02RLRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[12, 9, 2, 10, 1, 11, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR02RLRRR : EfficientHigh.check ruleR02RLRRR boxR02RLRRR = true := by decide +kernel

theorem areaR02RLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RLRRR boxR02RLRRR).symm.trans geometryR02RLRRR) hit

theorem areaR02RLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02RLRR 0 hit with left | right
  · exact areaR02RLRRL p w left
  · exact areaR02RLRRR p w right

theorem areaR02RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02RLR 6 hit with left | right
  · exact areaR02RLRL p w left
  · exact areaR02RLRR p w right

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02RL 2 hit with left | right
  · exact areaR02RLL p w left
  · exact areaR02RLR p w right

def boxR02RR : Box := [(11790396253380733,14148475504056880),(141484755040568805,155633230544625685),(3537118876014220,7074237752028440),(-10878787173485114,-5439393586742557),(0,8094090467123952),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR02RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[12, 9, 2, 10, 1, 11, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR02RR : EfficientHigh.check ruleR02RR boxR02RR = true := by decide +kernel

theorem areaR02RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RR boxR02RR).symm.trans geometryR02RR) hit

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02R 0 hit with left | right
  · exact areaR02RL p w left
  · exact areaR02RR p w right

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02 2 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : stationaryView.lookup (270,17854,15,0) = some boxR02 := by native_decide

def boxR03 : Box := [(9432317002704587,14148475504056880),(141484755040568805,155633230544625685),(0,7074237752028440),(-5439393586742557,0),(0,7791256178388574),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR03L : Box := [(9432317002704587,14148475504056880),(141484755040568805,155633230544625685),(0,3537118876014220),(-5439393586742557,0),(0,7791256178388574),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR03L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[12, 9, 2, 10, 1, 11, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR03L : EfficientHigh.check ruleR03L boxR03L = true := by decide +kernel

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03L boxR03L).symm.trans geometryR03L) hit

def boxR03R : Box := [(9432317002704587,14148475504056880),(141484755040568805,155633230544625685),(3537118876014220,7074237752028440),(-5439393586742557,0),(0,7791256178388574),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR03RL : Box := [(9432317002704587,11790396253380733),(141484755040568805,155633230544625685),(3537118876014220,7074237752028440),(-5439393586742557,0),(0,7791256178388574),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR03RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 3, 1, 4, 7]⟩,(.cut 1 4 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR03RL : EfficientHigh.check ruleR03RL boxR03RL = true := by decide +kernel

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RL boxR03RL).symm.trans geometryR03RL) hit

def boxR03RR : Box := [(11790396253380733,14148475504056880),(141484755040568805,155633230544625685),(3537118876014220,7074237752028440),(-5439393586742557,0),(0,7791256178388574),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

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

theorem source_R03 : stationaryView.lookup (270,17854,17,0) = some boxR03 := by native_decide

def boxR04 : Box := [(9432317002704587,14148475504056880),(141484755040568805,155633230544625685),(0,7074237752028440),(-5439393586742557,0),(0,7791256178388574),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR04L : Box := [(9432317002704587,14148475504056880),(141484755040568805,155633230544625685),(0,3537118876014220),(-5439393586742557,0),(0,7791256178388574),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR04L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[12, 9, 2, 10, 1, 11, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR04L : EfficientHigh.check ruleR04L boxR04L = true := by decide +kernel

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04L boxR04L).symm.trans geometryR04L) hit

def boxR04R : Box := [(9432317002704587,14148475504056880),(141484755040568805,155633230544625685),(3537118876014220,7074237752028440),(-5439393586742557,0),(0,7791256178388574),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR04RL : Box := [(9432317002704587,11790396253380733),(141484755040568805,155633230544625685),(3537118876014220,7074237752028440),(-5439393586742557,0),(0,7791256178388574),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR04RLL : Box := [(9432317002704587,11790396253380733),(141484755040568805,155633230544625685),(3537118876014220,5305678314021330),(-5439393586742557,0),(0,7791256178388574),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR04RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[12, 9, 2, 10, 1, 11, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR04RLL : EfficientHigh.check ruleR04RLL boxR04RLL = true := by decide +kernel

theorem areaR04RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RLL boxR04RLL).symm.trans geometryR04RLL) hit

def boxR04RLR : Box := [(9432317002704587,11790396253380733),(141484755040568805,155633230544625685),(5305678314021330,7074237752028440),(-5439393586742557,0),(0,7791256178388574),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR04RLRL : Box := [(9432317002704587,11790396253380733),(141484755040568805,155633230544625685),(5305678314021330,7074237752028440),(-5439393586742557,0),(0,7791256178388574),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR04RLRLL : Box := [(9432317002704587,10611356628042660),(141484755040568805,155633230544625685),(5305678314021330,7074237752028440),(-5439393586742557,0),(0,7791256178388574),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR04RLRLLL : Box := [(9432317002704587,10611356628042660),(141484755040568805,155633230544625685),(5305678314021330,7074237752028440),(-5439393586742557,0),(0,7791256178388574),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-8159090380113836,-6799241983428197),(0,4305441243766194)]

def ruleR04RLRLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[12, 9, 2, 10, 1, 11, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR04RLRLLL : EfficientHigh.check ruleR04RLRLLL boxR04RLRLLL = true := by decide +kernel

theorem areaR04RLRLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLRLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RLRLLL boxR04RLRLLL).symm.trans geometryR04RLRLLL) hit

def boxR04RLRLLR : Box := [(9432317002704587,10611356628042660),(141484755040568805,155633230544625685),(5305678314021330,7074237752028440),(-5439393586742557,0),(0,7791256178388574),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-6799241983428197,-5439393586742557),(0,4305441243766194)]

def boxR04RLRLLRL : Box := [(9432317002704587,10611356628042660),(141484755040568805,155633230544625685),(5305678314021330,7074237752028440),(-5439393586742557,0),(0,7791256178388574),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def boxR04RLRLLRLL : Box := [(9432317002704587,10611356628042660),(141484755040568805,155633230544625685),(5305678314021330,7074237752028440),(-5439393586742557,0),(0,3895628089194287),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def ruleR04RLRLLRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 3, 1, 4, 7, 12]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR04RLRLLRLL : EfficientHigh.check ruleR04RLRLLRLL boxR04RLRLLRLL = true := by decide +kernel

theorem areaR04RLRLLRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLRLLRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RLRLLRLL boxR04RLRLLRLL).symm.trans geometryR04RLRLLRLL) hit

def boxR04RLRLLRLR : Box := [(9432317002704587,10611356628042660),(141484755040568805,155633230544625685),(5305678314021330,7074237752028440),(-5439393586742557,0),(3895628089194287,7791256178388574),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def ruleR04RLRLLRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 1, 4, 12]⟩,.terminal⟩] .done

theorem geometryR04RLRLLRLR : EfficientHigh.check ruleR04RLRLLRLR boxR04RLRLLRLR = true := by decide +kernel

theorem areaR04RLRLLRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLRLLRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RLRLLRLR boxR04RLRLLRLR).symm.trans geometryR04RLRLLRLR) hit

theorem areaR04RLRLLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLRLLRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04RLRLLRL 4 hit with left | right
  · exact areaR04RLRLLRLL p w left
  · exact areaR04RLRLLRLR p w right

def boxR04RLRLLRR : Box := [(9432317002704587,10611356628042660),(141484755040568805,155633230544625685),(5305678314021330,7074237752028440),(-5439393586742557,0),(0,7791256178388574),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]

def ruleR04RLRLLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[12, 9, 2, 10, 1, 11, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR04RLRLLRR : EfficientHigh.check ruleR04RLRLLRR boxR04RLRLLRR = true := by decide +kernel

theorem areaR04RLRLLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLRLLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RLRLLRR boxR04RLRLLRR).symm.trans geometryR04RLRLLRR) hit

theorem areaR04RLRLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLRLLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04RLRLLR 8 hit with left | right
  · exact areaR04RLRLLRL p w left
  · exact areaR04RLRLLRR p w right

theorem areaR04RLRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLRLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04RLRLL 7 hit with left | right
  · exact areaR04RLRLLL p w left
  · exact areaR04RLRLLR p w right

def boxR04RLRLR : Box := [(10611356628042660,11790396253380733),(141484755040568805,155633230544625685),(5305678314021330,7074237752028440),(-5439393586742557,0),(0,7791256178388574),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR04RLRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[12, 9, 2, 10, 1, 11, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR04RLRLR : EfficientHigh.check ruleR04RLRLR boxR04RLRLR = true := by decide +kernel

theorem areaR04RLRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RLRLR boxR04RLRLR).symm.trans geometryR04RLRLR) hit

theorem areaR04RLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04RLRL 0 hit with left | right
  · exact areaR04RLRLL p w left
  · exact areaR04RLRLR p w right

def boxR04RLRR : Box := [(9432317002704587,11790396253380733),(141484755040568805,155633230544625685),(5305678314021330,7074237752028440),(-5439393586742557,0),(0,7791256178388574),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR04RLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 3, 1, 4, 7, 12]⟩,(.cut 1 4 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR04RLRR : EfficientHigh.check ruleR04RLRR boxR04RLRR = true := by decide +kernel

theorem areaR04RLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RLRR boxR04RLRR).symm.trans geometryR04RLRR) hit

theorem areaR04RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04RLR 6 hit with left | right
  · exact areaR04RLRL p w left
  · exact areaR04RLRR p w right

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04RL 2 hit with left | right
  · exact areaR04RLL p w left
  · exact areaR04RLR p w right

def boxR04RR : Box := [(11790396253380733,14148475504056880),(141484755040568805,155633230544625685),(3537118876014220,7074237752028440),(-5439393586742557,0),(0,7791256178388574),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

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

theorem source_R04 : stationaryView.lookup (270,17854,18,0) = some boxR04 := by native_decide

def boxR05 : Box := [(9432317002704587,14148475504056880),(155633230544625685,169781706048682566),(0,7074237752028440),(-10878787173485114,-5439393586742557),(0,6303395124022749),(-21757574346970227,-16318180760227671),(651470545969085,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR05L : Box := [(9432317002704587,14148475504056880),(155633230544625685,169781706048682566),(0,3537118876014220),(-10878787173485114,-5439393586742557),(0,6303395124022749),(-21757574346970227,-16318180760227671),(651470545969085,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR05L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[12, 9, 2, 10, 1, 11, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR05L : EfficientHigh.check ruleR05L boxR05L = true := by decide +kernel

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05L boxR05L).symm.trans geometryR05L) hit

def boxR05R : Box := [(9432317002704587,14148475504056880),(155633230544625685,169781706048682566),(3537118876014220,7074237752028440),(-10878787173485114,-5439393586742557),(0,6303395124022749),(-21757574346970227,-16318180760227671),(651470545969085,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR05RL : Box := [(9432317002704587,11790396253380733),(155633230544625685,169781706048682566),(3537118876014220,7074237752028440),(-10878787173485114,-5439393586742557),(0,6303395124022749),(-21757574346970227,-16318180760227671),(651470545969085,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR05RLL : Box := [(9432317002704587,11790396253380733),(155633230544625685,169781706048682566),(3537118876014220,5305678314021330),(-10878787173485114,-5439393586742557),(0,6303395124022749),(-21757574346970227,-16318180760227671),(651470545969085,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR05RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[12, 9, 2, 10, 1, 11, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR05RLL : EfficientHigh.check ruleR05RLL boxR05RLL = true := by decide +kernel

theorem areaR05RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RLL boxR05RLL).symm.trans geometryR05RLL) hit

def boxR05RLR : Box := [(9432317002704587,11790396253380733),(155633230544625685,169781706048682566),(5305678314021330,7074237752028440),(-10878787173485114,-5439393586742557),(0,6303395124022749),(-21757574346970227,-16318180760227671),(651470545969085,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR05RLRL : Box := [(9432317002704587,11790396253380733),(155633230544625685,169781706048682566),(5305678314021330,7074237752028440),(-10878787173485114,-5439393586742557),(0,6303395124022749),(-21757574346970227,-16318180760227671),(651470545969085,4631176516750736),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR05RLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 1, 4, 7]⟩,.terminal⟩] .done

theorem geometryR05RLRL : EfficientHigh.check ruleR05RLRL boxR05RLRL = true := by decide +kernel

theorem areaR05RLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RLRL boxR05RLRL).symm.trans geometryR05RLRL) hit

def boxR05RLRR : Box := [(9432317002704587,11790396253380733),(155633230544625685,169781706048682566),(5305678314021330,7074237752028440),(-10878787173485114,-5439393586742557),(0,6303395124022749),(-21757574346970227,-16318180760227671),(4631176516750736,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR05RLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 1, 6, 7]⟩,.terminal⟩] .done

theorem geometryR05RLRR : EfficientHigh.check ruleR05RLRR boxR05RLRR = true := by decide +kernel

theorem areaR05RLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RLRR boxR05RLRR).symm.trans geometryR05RLRR) hit

theorem areaR05RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05RLR 6 hit with left | right
  · exact areaR05RLRL p w left
  · exact areaR05RLRR p w right

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05RL 2 hit with left | right
  · exact areaR05RLL p w left
  · exact areaR05RLR p w right

def boxR05RR : Box := [(11790396253380733,14148475504056880),(155633230544625685,169781706048682566),(3537118876014220,7074237752028440),(-10878787173485114,-5439393586742557),(0,6303395124022749),(-21757574346970227,-16318180760227671),(651470545969085,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR05RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[12, 9, 2, 10, 1, 11, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR05RR : EfficientHigh.check ruleR05RR boxR05RR = true := by decide +kernel

theorem areaR05RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RR boxR05RR).symm.trans geometryR05RR) hit

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05R 0 hit with left | right
  · exact areaR05RL p w left
  · exact areaR05RR p w right

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05 2 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : stationaryView.lookup (270,17854,19,0) = some boxR05 := by native_decide

def boxR06 : Box := [(9432317002704587,14148475504056880),(155633230544625685,169781706048682566),(0,7074237752028440),(-5439393586742557,0),(0,6000562276439252),(-21757574346970227,-16318180760227671),(1635515711460823,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR06 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 3, 1, 4, 7]⟩,(.cut 1 4 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR06 : EfficientHigh.check ruleR06 boxR06 = true := by decide +kernel

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06 boxR06).symm.trans geometryR06) hit

theorem source_R06 : stationaryView.lookup (270,17854,21,0) = some boxR06 := by native_decide

def boxR07 : Box := [(9432317002704587,14148475504056880),(155633230544625685,169781706048682566),(0,7074237752028440),(-5439393586742557,0),(0,6000561555863311),(-16318180760227671,-10878787173485114),(648982397246955,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR07L : Box := [(9432317002704587,14148475504056880),(155633230544625685,169781706048682566),(0,3537118876014220),(-5439393586742557,0),(0,6000561555863311),(-16318180760227671,-10878787173485114),(648982397246955,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR07L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[12, 9, 2, 10, 1, 11, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR07L : EfficientHigh.check ruleR07L boxR07L = true := by decide +kernel

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07L boxR07L).symm.trans geometryR07L) hit

def boxR07R : Box := [(9432317002704587,14148475504056880),(155633230544625685,169781706048682566),(3537118876014220,7074237752028440),(-5439393586742557,0),(0,6000561555863311),(-16318180760227671,-10878787173485114),(648982397246955,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR07RL : Box := [(9432317002704587,11790396253380733),(155633230544625685,169781706048682566),(3537118876014220,7074237752028440),(-5439393586742557,0),(0,6000561555863311),(-16318180760227671,-10878787173485114),(648982397246955,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR07RLL : Box := [(9432317002704587,11790396253380733),(155633230544625685,169781706048682566),(3537118876014220,5305678314021330),(-5439393586742557,0),(0,6000561555863311),(-16318180760227671,-10878787173485114),(648982397246955,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR07RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[12, 9, 2, 10, 1, 11, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR07RLL : EfficientHigh.check ruleR07RLL boxR07RLL = true := by decide +kernel

theorem areaR07RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RLL boxR07RLL).symm.trans geometryR07RLL) hit

def boxR07RLR : Box := [(9432317002704587,11790396253380733),(155633230544625685,169781706048682566),(5305678314021330,7074237752028440),(-5439393586742557,0),(0,6000561555863311),(-16318180760227671,-10878787173485114),(648982397246955,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR07RLRL : Box := [(9432317002704587,11790396253380733),(155633230544625685,169781706048682566),(5305678314021330,7074237752028440),(-5439393586742557,0),(0,6000561555863311),(-16318180760227671,-10878787173485114),(648982397246955,4629932442389671),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR07RLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 1, 4, 12]⟩,.terminal⟩] (.branch (0,1) (.branch (1,1) .done (.branch (2,0) .done (.branch (2,1) .done .done))) .done)

theorem geometryR07RLRL : EfficientHigh.check ruleR07RLRL boxR07RLRL = true := by decide +kernel

theorem areaR07RLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RLRL boxR07RLRL).symm.trans geometryR07RLRL) hit

def boxR07RLRR : Box := [(9432317002704587,11790396253380733),(155633230544625685,169781706048682566),(5305678314021330,7074237752028440),(-5439393586742557,0),(0,6000561555863311),(-16318180760227671,-10878787173485114),(4629932442389671,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR07RLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 1, 6, 7]⟩,.terminal⟩] .done

theorem geometryR07RLRR : EfficientHigh.check ruleR07RLRR boxR07RLRR = true := by decide +kernel

theorem areaR07RLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RLRR boxR07RLRR).symm.trans geometryR07RLRR) hit

theorem areaR07RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR07RLR 6 hit with left | right
  · exact areaR07RLRL p w left
  · exact areaR07RLRR p w right

theorem areaR07RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR07RL 2 hit with left | right
  · exact areaR07RLL p w left
  · exact areaR07RLR p w right

def boxR07RR : Box := [(11790396253380733,14148475504056880),(155633230544625685,169781706048682566),(3537118876014220,7074237752028440),(-5439393586742557,0),(0,6000561555863311),(-16318180760227671,-10878787173485114),(648982397246955,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR07RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[12, 9, 2, 10, 1, 11, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR07RR : EfficientHigh.check ruleR07RR boxR07RR = true := by decide +kernel

theorem areaR07RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RR boxR07RR).symm.trans geometryR07RR) hit

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR07R 0 hit with left | right
  · exact areaR07RL p w left
  · exact areaR07RR p w right

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR07 2 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : stationaryView.lookup (270,17854,22,0) = some boxR07 := by native_decide

def boxR08 : Box := [(9432317002704587,14148475504056880),(141484755040568805,155633230544625685),(0,7074237752028440),(-10878787173485114,-5439393586742557),(70413239741982,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,15682273933994837),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR08L : Box := [(9432317002704587,14148475504056880),(141484755040568805,155633230544625685),(0,3537118876014220),(-10878787173485114,-5439393586742557),(70413239741982,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,15682273933994837),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR08L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[12, 9, 2, 10, 1, 11, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR08L : EfficientHigh.check ruleR08L boxR08L = true := by decide +kernel

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08L boxR08L).symm.trans geometryR08L) hit

def boxR08R : Box := [(9432317002704587,14148475504056880),(141484755040568805,155633230544625685),(3537118876014220,7074237752028440),(-10878787173485114,-5439393586742557),(70413239741982,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,15682273933994837),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR08RL : Box := [(9432317002704587,11790396253380733),(141484755040568805,155633230544625685),(3537118876014220,7074237752028440),(-10878787173485114,-5439393586742557),(70413239741982,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,15682273933994837),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR08RLL : Box := [(9432317002704587,11790396253380733),(141484755040568805,155633230544625685),(3537118876014220,5305678314021330),(-10878787173485114,-5439393586742557),(70413239741982,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,15682273933994837),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR08RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[12, 9, 2, 10, 1, 11, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR08RLL : EfficientHigh.check ruleR08RLL boxR08RLL = true := by decide +kernel

theorem areaR08RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RLL boxR08RLL).symm.trans geometryR08RLL) hit

def boxR08RLR : Box := [(9432317002704587,11790396253380733),(141484755040568805,155633230544625685),(5305678314021330,7074237752028440),(-10878787173485114,-5439393586742557),(70413239741982,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,15682273933994837),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR08RLRL : Box := [(9432317002704587,11790396253380733),(141484755040568805,155633230544625685),(5305678314021330,7074237752028440),(-10878787173485114,-5439393586742557),(70413239741982,4340647863637185),(-16318180760227671,-10878787173485114),(8610882487532388,15682273933994837),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR08RLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 3, 1, 6, 7]⟩,.terminal⟩] .done

theorem geometryR08RLRL : EfficientHigh.check ruleR08RLRL boxR08RLRL = true := by decide +kernel

theorem areaR08RLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RLRL boxR08RLRL).symm.trans geometryR08RLRL) hit

def boxR08RLRR : Box := [(9432317002704587,11790396253380733),(141484755040568805,155633230544625685),(5305678314021330,7074237752028440),(-10878787173485114,-5439393586742557),(4340647863637185,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,15682273933994837),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR08RLRRL : Box := [(9432317002704587,10611356628042660),(141484755040568805,155633230544625685),(5305678314021330,7074237752028440),(-10878787173485114,-5439393586742557),(4340647863637185,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,15682273933994837),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR08RLRRLL : Box := [(9432317002704587,10611356628042660),(141484755040568805,155633230544625685),(5305678314021330,7074237752028440),(-10878787173485114,-5439393586742557),(4340647863637185,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,15682273933994837),(-8159090380113836,-6799241983428197),(0,4305441243766194)]

def ruleR08RLRRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[12, 9, 2, 10, 1, 11, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR08RLRRLL : EfficientHigh.check ruleR08RLRRLL boxR08RLRRLL = true := by decide +kernel

theorem areaR08RLRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLRRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RLRRLL boxR08RLRRLL).symm.trans geometryR08RLRRLL) hit

def boxR08RLRRLR : Box := [(9432317002704587,10611356628042660),(141484755040568805,155633230544625685),(5305678314021330,7074237752028440),(-10878787173485114,-5439393586742557),(4340647863637185,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,15682273933994837),(-6799241983428197,-5439393586742557),(0,4305441243766194)]

def boxR08RLRRLRL : Box := [(9432317002704587,10611356628042660),(141484755040568805,155633230544625685),(5305678314021330,7074237752028440),(-10878787173485114,-5439393586742557),(4340647863637185,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,15682273933994837),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def ruleR08RLRRLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 10, 1, 4, 7]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (1,0) .done (.branch (2,1) .done (.branch (0,0) .done .done))) .done)

theorem geometryR08RLRRLRL : EfficientHigh.check ruleR08RLRRLRL boxR08RLRRLRL = true := by decide +kernel

theorem areaR08RLRRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLRRLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RLRRLRL boxR08RLRRLRL).symm.trans geometryR08RLRRLRL) hit

def boxR08RLRRLRR : Box := [(9432317002704587,10611356628042660),(141484755040568805,155633230544625685),(5305678314021330,7074237752028440),(-10878787173485114,-5439393586742557),(4340647863637185,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,15682273933994837),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]

def ruleR08RLRRLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[12, 9, 2, 10, 1, 11, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR08RLRRLRR : EfficientHigh.check ruleR08RLRRLRR boxR08RLRRLRR = true := by decide +kernel

theorem areaR08RLRRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLRRLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RLRRLRR boxR08RLRRLRR).symm.trans geometryR08RLRRLRR) hit

theorem areaR08RLRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLRRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08RLRRLR 8 hit with left | right
  · exact areaR08RLRRLRL p w left
  · exact areaR08RLRRLRR p w right

theorem areaR08RLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08RLRRL 7 hit with left | right
  · exact areaR08RLRRLL p w left
  · exact areaR08RLRRLR p w right

def boxR08RLRRR : Box := [(10611356628042660,11790396253380733),(141484755040568805,155633230544625685),(5305678314021330,7074237752028440),(-10878787173485114,-5439393586742557),(4340647863637185,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,15682273933994837),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR08RLRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[12, 9, 2, 10, 1, 11, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR08RLRRR : EfficientHigh.check ruleR08RLRRR boxR08RLRRR = true := by decide +kernel

theorem areaR08RLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RLRRR boxR08RLRRR).symm.trans geometryR08RLRRR) hit

theorem areaR08RLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08RLRR 0 hit with left | right
  · exact areaR08RLRRL p w left
  · exact areaR08RLRRR p w right

theorem areaR08RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08RLR 4 hit with left | right
  · exact areaR08RLRL p w left
  · exact areaR08RLRR p w right

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08RL 2 hit with left | right
  · exact areaR08RLL p w left
  · exact areaR08RLR p w right

def boxR08RR : Box := [(11790396253380733,14148475504056880),(141484755040568805,155633230544625685),(3537118876014220,7074237752028440),(-10878787173485114,-5439393586742557),(70413239741982,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,15682273933994837),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR08RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[12, 9, 2, 10, 1, 11, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR08RR : EfficientHigh.check ruleR08RR boxR08RR = true := by decide +kernel

theorem areaR08RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RR boxR08RR).symm.trans geometryR08RR) hit

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08R 0 hit with left | right
  · exact areaR08RL p w left
  · exact areaR08RR p w right

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08 2 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : stationaryView.lookup (270,17854,24,0) = some boxR08 := by native_decide

def boxR09 : Box := [(9432317002704587,14148475504056880),(141484755040568805,155633230544625685),(0,7074237752028440),(-5439393586742557,0),(0,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,15682273933994837),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR09L : Box := [(9432317002704587,14148475504056880),(141484755040568805,155633230544625685),(0,3537118876014220),(-5439393586742557,0),(0,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,15682273933994837),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR09L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[12, 9, 2, 10, 1, 11, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR09L : EfficientHigh.check ruleR09L boxR09L = true := by decide +kernel

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09L boxR09L).symm.trans geometryR09L) hit

def boxR09R : Box := [(9432317002704587,14148475504056880),(141484755040568805,155633230544625685),(3537118876014220,7074237752028440),(-5439393586742557,0),(0,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,15682273933994837),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR09RL : Box := [(9432317002704587,11790396253380733),(141484755040568805,155633230544625685),(3537118876014220,7074237752028440),(-5439393586742557,0),(0,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,15682273933994837),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR09RLL : Box := [(9432317002704587,11790396253380733),(141484755040568805,155633230544625685),(3537118876014220,5305678314021330),(-5439393586742557,0),(0,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,15682273933994837),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR09RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[12, 9, 2, 10, 1, 11, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR09RLL : EfficientHigh.check ruleR09RLL boxR09RLL = true := by decide +kernel

theorem areaR09RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RLL boxR09RLL).symm.trans geometryR09RLL) hit

def boxR09RLR : Box := [(9432317002704587,11790396253380733),(141484755040568805,155633230544625685),(5305678314021330,7074237752028440),(-5439393586742557,0),(0,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,15682273933994837),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR09RLRL : Box := [(9432317002704587,11790396253380733),(141484755040568805,155633230544625685),(5305678314021330,7074237752028440),(-5439393586742557,0),(0,4305441243766194),(-16318180760227671,-10878787173485114),(8610882487532388,15682273933994837),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR09RLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 3, 1, 6, 7]⟩,.terminal⟩] .done

theorem geometryR09RLRL : EfficientHigh.check ruleR09RLRL boxR09RLRL = true := by decide +kernel

theorem areaR09RLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RLRL boxR09RLRL).symm.trans geometryR09RLRL) hit

def boxR09RLRR : Box := [(9432317002704587,11790396253380733),(141484755040568805,155633230544625685),(5305678314021330,7074237752028440),(-5439393586742557,0),(4305441243766194,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,15682273933994837),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR09RLRRL : Box := [(9432317002704587,10611356628042660),(141484755040568805,155633230544625685),(5305678314021330,7074237752028440),(-5439393586742557,0),(4305441243766194,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,15682273933994837),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR09RLRRLL : Box := [(9432317002704587,10611356628042660),(141484755040568805,155633230544625685),(5305678314021330,7074237752028440),(-5439393586742557,0),(4305441243766194,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,15682273933994837),(-8159090380113836,-6799241983428197),(0,4305441243766194)]

def ruleR09RLRRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[12, 9, 2, 10, 1, 11, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR09RLRRLL : EfficientHigh.check ruleR09RLRRLL boxR09RLRRLL = true := by decide +kernel

theorem areaR09RLRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLRRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RLRRLL boxR09RLRRLL).symm.trans geometryR09RLRRLL) hit

def boxR09RLRRLR : Box := [(9432317002704587,10611356628042660),(141484755040568805,155633230544625685),(5305678314021330,7074237752028440),(-5439393586742557,0),(4305441243766194,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,15682273933994837),(-6799241983428197,-5439393586742557),(0,4305441243766194)]

def boxR09RLRRLRL : Box := [(9432317002704587,10611356628042660),(141484755040568805,155633230544625685),(5305678314021330,7074237752028440),(-5439393586742557,0),(4305441243766194,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,15682273933994837),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def ruleR09RLRRLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 10, 1, 4, 7]⟩,.terminal⟩] .done

theorem geometryR09RLRRLRL : EfficientHigh.check ruleR09RLRRLRL boxR09RLRRLRL = true := by decide +kernel

theorem areaR09RLRRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLRRLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RLRRLRL boxR09RLRRLRL).symm.trans geometryR09RLRRLRL) hit

def boxR09RLRRLRR : Box := [(9432317002704587,10611356628042660),(141484755040568805,155633230544625685),(5305678314021330,7074237752028440),(-5439393586742557,0),(4305441243766194,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,15682273933994837),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]

def ruleR09RLRRLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[12, 9, 2, 10, 1, 11, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR09RLRRLRR : EfficientHigh.check ruleR09RLRRLRR boxR09RLRRLRR = true := by decide +kernel

theorem areaR09RLRRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLRRLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RLRRLRR boxR09RLRRLRR).symm.trans geometryR09RLRRLRR) hit

theorem areaR09RLRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLRRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09RLRRLR 8 hit with left | right
  · exact areaR09RLRRLRL p w left
  · exact areaR09RLRRLRR p w right

theorem areaR09RLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09RLRRL 7 hit with left | right
  · exact areaR09RLRRLL p w left
  · exact areaR09RLRRLR p w right

def boxR09RLRRR : Box := [(10611356628042660,11790396253380733),(141484755040568805,155633230544625685),(5305678314021330,7074237752028440),(-5439393586742557,0),(4305441243766194,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,15682273933994837),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR09RLRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[12, 9, 2, 10, 1, 11, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR09RLRRR : EfficientHigh.check ruleR09RLRRR boxR09RLRRR = true := by decide +kernel

theorem areaR09RLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RLRRR boxR09RLRRR).symm.trans geometryR09RLRRR) hit

theorem areaR09RLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09RLRR 0 hit with left | right
  · exact areaR09RLRRL p w left
  · exact areaR09RLRRR p w right

theorem areaR09RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09RLR 4 hit with left | right
  · exact areaR09RLRL p w left
  · exact areaR09RLRR p w right

theorem areaR09RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09RL 2 hit with left | right
  · exact areaR09RLL p w left
  · exact areaR09RLR p w right

def boxR09RR : Box := [(11790396253380733,14148475504056880),(141484755040568805,155633230544625685),(3537118876014220,7074237752028440),(-5439393586742557,0),(0,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,15682273933994837),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR09RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[12, 9, 2, 10, 1, 11, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR09RR : EfficientHigh.check ruleR09RR boxR09RR = true := by decide +kernel

theorem areaR09RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RR boxR09RR).symm.trans geometryR09RR) hit

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09R 0 hit with left | right
  · exact areaR09RL p w left
  · exact areaR09RR p w right

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09 2 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : stationaryView.lookup (270,17854,25,0) = some boxR09 := by native_decide

def boxR10 : Box := [(9432317002704587,14148475504056880),(155633230544625685,169781706048682566),(0,7074237752028440),(-10878787173485114,-5439393586742557),(270152566959476,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,14906400995950852),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR10L : Box := [(9432317002704587,14148475504056880),(155633230544625685,169781706048682566),(0,3537118876014220),(-10878787173485114,-5439393586742557),(270152566959476,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,14906400995950852),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR10L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[12, 9, 2, 10, 1, 11, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR10L : EfficientHigh.check ruleR10L boxR10L = true := by decide +kernel

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10L boxR10L).symm.trans geometryR10L) hit

def boxR10R : Box := [(9432317002704587,14148475504056880),(155633230544625685,169781706048682566),(3537118876014220,7074237752028440),(-10878787173485114,-5439393586742557),(270152566959476,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,14906400995950852),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR10RL : Box := [(9432317002704587,11790396253380733),(155633230544625685,169781706048682566),(3537118876014220,7074237752028440),(-10878787173485114,-5439393586742557),(270152566959476,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,14906400995950852),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR10RLL : Box := [(9432317002704587,11790396253380733),(155633230544625685,169781706048682566),(3537118876014220,5305678314021330),(-10878787173485114,-5439393586742557),(270152566959476,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,14906400995950852),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR10RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[12, 9, 2, 10, 1, 11, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR10RLL : EfficientHigh.check ruleR10RLL boxR10RLL = true := by decide +kernel

theorem areaR10RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RLL boxR10RLL).symm.trans geometryR10RLL) hit

def boxR10RLR : Box := [(9432317002704587,11790396253380733),(155633230544625685,169781706048682566),(5305678314021330,7074237752028440),(-10878787173485114,-5439393586742557),(270152566959476,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,14906400995950852),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR10RLRL : Box := [(9432317002704587,11790396253380733),(155633230544625685,169781706048682566),(5305678314021330,7074237752028440),(-10878787173485114,-5439393586742557),(270152566959476,4440517527245932),(-16318180760227671,-10878787173485114),(8610882487532388,14906400995950852),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR10RLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 3, 1, 6, 7, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] (.branch (1,1) .done .done)

theorem geometryR10RLRL : EfficientHigh.check ruleR10RLRL boxR10RLRL = true := by decide +kernel

theorem areaR10RLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RLRL boxR10RLRL).symm.trans geometryR10RLRL) hit

def boxR10RLRR : Box := [(9432317002704587,11790396253380733),(155633230544625685,169781706048682566),(5305678314021330,7074237752028440),(-10878787173485114,-5439393586742557),(4440517527245932,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,14906400995950852),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR10RLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 1, 6, 7]⟩,.terminal⟩] .done

theorem geometryR10RLRR : EfficientHigh.check ruleR10RLRR boxR10RLRR = true := by decide +kernel

theorem areaR10RLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RLRR boxR10RLRR).symm.trans geometryR10RLRR) hit

theorem areaR10RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10RLR 4 hit with left | right
  · exact areaR10RLRL p w left
  · exact areaR10RLRR p w right

theorem areaR10RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10RL 2 hit with left | right
  · exact areaR10RLL p w left
  · exact areaR10RLR p w right

def boxR10RR : Box := [(11790396253380733,14148475504056880),(155633230544625685,169781706048682566),(3537118876014220,7074237752028440),(-10878787173485114,-5439393586742557),(270152566959476,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,14906400995950852),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR10RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[12, 9, 2, 10, 1, 11, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR10RR : EfficientHigh.check ruleR10RR boxR10RR = true := by decide +kernel

theorem areaR10RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RR boxR10RR).symm.trans geometryR10RR) hit

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10R 0 hit with left | right
  · exact areaR10RL p w left
  · exact areaR10RR p w right

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10 2 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : stationaryView.lookup (270,17854,27,0) = some boxR10 := by native_decide

def boxR11 : Box := [(9432317002704587,14148475504056880),(155633230544625685,169781706048682566),(0,7074237752028440),(-5439393586742557,0),(0,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,14906400995950852),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR11L : Box := [(9432317002704587,14148475504056880),(155633230544625685,169781706048682566),(0,3537118876014220),(-5439393586742557,0),(0,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,14906400995950852),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR11L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[12, 9, 2, 10, 1, 11, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR11L : EfficientHigh.check ruleR11L boxR11L = true := by decide +kernel

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11L boxR11L).symm.trans geometryR11L) hit

def boxR11R : Box := [(9432317002704587,14148475504056880),(155633230544625685,169781706048682566),(3537118876014220,7074237752028440),(-5439393586742557,0),(0,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,14906400995950852),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR11RL : Box := [(9432317002704587,11790396253380733),(155633230544625685,169781706048682566),(3537118876014220,7074237752028440),(-5439393586742557,0),(0,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,14906400995950852),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR11RLL : Box := [(9432317002704587,11790396253380733),(155633230544625685,169781706048682566),(3537118876014220,5305678314021330),(-5439393586742557,0),(0,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,14906400995950852),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR11RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[12, 9, 2, 10, 1, 11, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR11RLL : EfficientHigh.check ruleR11RLL boxR11RLL = true := by decide +kernel

theorem areaR11RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RLL boxR11RLL).symm.trans geometryR11RLL) hit

def boxR11RLR : Box := [(9432317002704587,11790396253380733),(155633230544625685,169781706048682566),(5305678314021330,7074237752028440),(-5439393586742557,0),(0,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,14906400995950852),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR11RLRL : Box := [(9432317002704587,11790396253380733),(155633230544625685,169781706048682566),(5305678314021330,7074237752028440),(-5439393586742557,0),(0,4305441243766194),(-16318180760227671,-10878787173485114),(8610882487532388,14906400995950852),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR11RLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 3, 1, 6, 7, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR11RLRL : EfficientHigh.check ruleR11RLRL boxR11RLRL = true := by decide +kernel

theorem areaR11RLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RLRL boxR11RLRL).symm.trans geometryR11RLRL) hit

def boxR11RLRR : Box := [(9432317002704587,11790396253380733),(155633230544625685,169781706048682566),(5305678314021330,7074237752028440),(-5439393586742557,0),(4305441243766194,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,14906400995950852),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR11RLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 1, 6, 7]⟩,.terminal⟩] .done

theorem geometryR11RLRR : EfficientHigh.check ruleR11RLRR boxR11RLRR = true := by decide +kernel

theorem areaR11RLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RLRR boxR11RLRR).symm.trans geometryR11RLRR) hit

theorem areaR11RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11RLR 4 hit with left | right
  · exact areaR11RLRL p w left
  · exact areaR11RLRR p w right

theorem areaR11RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11RL 2 hit with left | right
  · exact areaR11RLL p w left
  · exact areaR11RLR p w right

def boxR11RR : Box := [(11790396253380733,14148475504056880),(155633230544625685,169781706048682566),(3537118876014220,7074237752028440),(-5439393586742557,0),(0,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,14906400995950852),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR11RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[12, 9, 2, 10, 1, 11, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR11RR : EfficientHigh.check ruleR11RR boxR11RR = true := by decide +kernel

theorem areaR11RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RR boxR11RR).symm.trans geometryR11RR) hit

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11R 0 hit with left | right
  · exact areaR11RL p w left
  · exact areaR11RR p w right

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11 2 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : stationaryView.lookup (270,17854,28,0) = some boxR11 := by native_decide

def boxR12 : Box := [(9432317002704587,14148475504056880),(141484755040568805,155633230544625685),(0,7074237752028440),(-5439393586742557,0),(0,7791256178388574),(-5439393586742557,0),(0,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR12L : Box := [(9432317002704587,14148475504056880),(141484755040568805,155633230544625685),(0,3537118876014220),(-5439393586742557,0),(0,7791256178388574),(-5439393586742557,0),(0,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR12L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[12, 9, 2, 10, 1, 11, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR12L : EfficientHigh.check ruleR12L boxR12L = true := by decide +kernel

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12L boxR12L).symm.trans geometryR12L) hit

def boxR12R : Box := [(9432317002704587,14148475504056880),(141484755040568805,155633230544625685),(3537118876014220,7074237752028440),(-5439393586742557,0),(0,7791256178388574),(-5439393586742557,0),(0,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR12RL : Box := [(9432317002704587,11790396253380733),(141484755040568805,155633230544625685),(3537118876014220,7074237752028440),(-5439393586742557,0),(0,7791256178388574),(-5439393586742557,0),(0,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR12RLL : Box := [(9432317002704587,11790396253380733),(141484755040568805,155633230544625685),(3537118876014220,5305678314021330),(-5439393586742557,0),(0,7791256178388574),(-5439393586742557,0),(0,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR12RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[12, 9, 2, 10, 1, 11, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR12RLL : EfficientHigh.check ruleR12RLL boxR12RLL = true := by decide +kernel

theorem areaR12RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RLL boxR12RLL).symm.trans geometryR12RLL) hit

def boxR12RLR : Box := [(9432317002704587,11790396253380733),(141484755040568805,155633230544625685),(5305678314021330,7074237752028440),(-5439393586742557,0),(0,7791256178388574),(-5439393586742557,0),(0,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR12RLRL : Box := [(9432317002704587,11790396253380733),(141484755040568805,155633230544625685),(5305678314021330,7074237752028440),(-5439393586742557,0),(0,7791256178388574),(-5439393586742557,0),(0,4305441243766194),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR12RLRLL : Box := [(9432317002704587,10611356628042660),(141484755040568805,155633230544625685),(5305678314021330,7074237752028440),(-5439393586742557,0),(0,7791256178388574),(-5439393586742557,0),(0,4305441243766194),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR12RLRLLL : Box := [(9432317002704587,10611356628042660),(141484755040568805,155633230544625685),(5305678314021330,7074237752028440),(-5439393586742557,0),(0,7791256178388574),(-5439393586742557,0),(0,4305441243766194),(-8159090380113836,-6799241983428197),(0,4305441243766194)]

def ruleR12RLRLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[12, 9, 2, 10, 1, 11, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR12RLRLLL : EfficientHigh.check ruleR12RLRLLL boxR12RLRLLL = true := by decide +kernel

theorem areaR12RLRLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLRLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RLRLLL boxR12RLRLLL).symm.trans geometryR12RLRLLL) hit

def boxR12RLRLLR : Box := [(9432317002704587,10611356628042660),(141484755040568805,155633230544625685),(5305678314021330,7074237752028440),(-5439393586742557,0),(0,7791256178388574),(-5439393586742557,0),(0,4305441243766194),(-6799241983428197,-5439393586742557),(0,4305441243766194)]

def boxR12RLRLLRL : Box := [(9432317002704587,10611356628042660),(141484755040568805,155633230544625685),(5305678314021330,7074237752028440),(-5439393586742557,0),(0,7791256178388574),(-5439393586742557,0),(0,4305441243766194),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def boxR12RLRLLRLL : Box := [(9432317002704587,10611356628042660),(141484755040568805,155633230544625685),(5305678314021330,7074237752028440),(-5439393586742557,0),(0,3895628089194287),(-5439393586742557,0),(0,4305441243766194),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def ruleR12RLRLLRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 3, 1, 6, 4, 12]⟩,.terminal⟩] .done

theorem geometryR12RLRLLRLL : EfficientHigh.check ruleR12RLRLLRLL boxR12RLRLLRLL = true := by decide +kernel

theorem areaR12RLRLLRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLRLLRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RLRLLRLL boxR12RLRLLRLL).symm.trans geometryR12RLRLLRLL) hit

def boxR12RLRLLRLR : Box := [(9432317002704587,10611356628042660),(141484755040568805,155633230544625685),(5305678314021330,7074237752028440),(-5439393586742557,0),(3895628089194287,7791256178388574),(-5439393586742557,0),(0,4305441243766194),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def ruleR12RLRLLRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 1, 4, 12]⟩,.terminal⟩] .done

theorem geometryR12RLRLLRLR : EfficientHigh.check ruleR12RLRLLRLR boxR12RLRLLRLR = true := by decide +kernel

theorem areaR12RLRLLRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLRLLRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RLRLLRLR boxR12RLRLLRLR).symm.trans geometryR12RLRLLRLR) hit

theorem areaR12RLRLLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLRLLRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12RLRLLRL 4 hit with left | right
  · exact areaR12RLRLLRLL p w left
  · exact areaR12RLRLLRLR p w right

def boxR12RLRLLRR : Box := [(9432317002704587,10611356628042660),(141484755040568805,155633230544625685),(5305678314021330,7074237752028440),(-5439393586742557,0),(0,7791256178388574),(-5439393586742557,0),(0,4305441243766194),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]

def ruleR12RLRLLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[12, 9, 2, 10, 1, 11, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR12RLRLLRR : EfficientHigh.check ruleR12RLRLLRR boxR12RLRLLRR = true := by decide +kernel

theorem areaR12RLRLLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLRLLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RLRLLRR boxR12RLRLLRR).symm.trans geometryR12RLRLLRR) hit

theorem areaR12RLRLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLRLLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12RLRLLR 8 hit with left | right
  · exact areaR12RLRLLRL p w left
  · exact areaR12RLRLLRR p w right

theorem areaR12RLRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLRLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12RLRLL 7 hit with left | right
  · exact areaR12RLRLLL p w left
  · exact areaR12RLRLLR p w right

def boxR12RLRLR : Box := [(10611356628042660,11790396253380733),(141484755040568805,155633230544625685),(5305678314021330,7074237752028440),(-5439393586742557,0),(0,7791256178388574),(-5439393586742557,0),(0,4305441243766194),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR12RLRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[12, 9, 2, 10, 1, 11, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR12RLRLR : EfficientHigh.check ruleR12RLRLR boxR12RLRLR = true := by decide +kernel

theorem areaR12RLRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RLRLR boxR12RLRLR).symm.trans geometryR12RLRLR) hit

theorem areaR12RLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12RLRL 0 hit with left | right
  · exact areaR12RLRLL p w left
  · exact areaR12RLRLR p w right

def boxR12RLRR : Box := [(9432317002704587,11790396253380733),(141484755040568805,155633230544625685),(5305678314021330,7074237752028440),(-5439393586742557,0),(0,7791256178388574),(-5439393586742557,0),(4305441243766194,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR12RLRRL : Box := [(9432317002704587,10611356628042660),(141484755040568805,155633230544625685),(5305678314021330,7074237752028440),(-5439393586742557,0),(0,7791256178388574),(-5439393586742557,0),(4305441243766194,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR12RLRRLL : Box := [(9432317002704587,10611356628042660),(141484755040568805,155633230544625685),(5305678314021330,7074237752028440),(-5439393586742557,0),(0,7791256178388574),(-5439393586742557,0),(4305441243766194,8610882487532388),(-8159090380113836,-6799241983428197),(0,4305441243766194)]

def ruleR12RLRRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[12, 9, 2, 10, 1, 11, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR12RLRRLL : EfficientHigh.check ruleR12RLRRLL boxR12RLRRLL = true := by decide +kernel

theorem areaR12RLRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLRRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RLRRLL boxR12RLRRLL).symm.trans geometryR12RLRRLL) hit

def boxR12RLRRLR : Box := [(9432317002704587,10611356628042660),(141484755040568805,155633230544625685),(5305678314021330,7074237752028440),(-5439393586742557,0),(0,7791256178388574),(-5439393586742557,0),(4305441243766194,8610882487532388),(-6799241983428197,-5439393586742557),(0,4305441243766194)]

def boxR12RLRRLRL : Box := [(9432317002704587,10611356628042660),(141484755040568805,155633230544625685),(5305678314021330,7074237752028440),(-5439393586742557,0),(0,7791256178388574),(-5439393586742557,0),(4305441243766194,8610882487532388),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def boxR12RLRRLRLL : Box := [(9432317002704587,10611356628042660),(141484755040568805,155633230544625685),(5305678314021330,7074237752028440),(-5439393586742557,0),(0,3895628089194287),(-5439393586742557,0),(4305441243766194,8610882487532388),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def ruleR12RLRRLRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 8, 3, 1, 6, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR12RLRRLRLL : EfficientHigh.check ruleR12RLRRLRLL boxR12RLRRLRLL = true := by decide +kernel

theorem areaR12RLRRLRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLRRLRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RLRRLRLL boxR12RLRRLRLL).symm.trans geometryR12RLRRLRLL) hit

def boxR12RLRRLRLR : Box := [(9432317002704587,10611356628042660),(141484755040568805,155633230544625685),(5305678314021330,7074237752028440),(-5439393586742557,0),(3895628089194287,7791256178388574),(-5439393586742557,0),(4305441243766194,8610882487532388),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def ruleR12RLRRLRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 10, 1, 6, 4, 12]⟩,.terminal⟩] .done

theorem geometryR12RLRRLRLR : EfficientHigh.check ruleR12RLRRLRLR boxR12RLRRLRLR = true := by decide +kernel

theorem areaR12RLRRLRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLRRLRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RLRRLRLR boxR12RLRRLRLR).symm.trans geometryR12RLRRLRLR) hit

theorem areaR12RLRRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLRRLRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12RLRRLRL 4 hit with left | right
  · exact areaR12RLRRLRLL p w left
  · exact areaR12RLRRLRLR p w right

def boxR12RLRRLRR : Box := [(9432317002704587,10611356628042660),(141484755040568805,155633230544625685),(5305678314021330,7074237752028440),(-5439393586742557,0),(0,7791256178388574),(-5439393586742557,0),(4305441243766194,8610882487532388),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]

def ruleR12RLRRLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[12, 9, 2, 10, 1, 11, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR12RLRRLRR : EfficientHigh.check ruleR12RLRRLRR boxR12RLRRLRR = true := by decide +kernel

theorem areaR12RLRRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLRRLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RLRRLRR boxR12RLRRLRR).symm.trans geometryR12RLRRLRR) hit

theorem areaR12RLRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLRRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12RLRRLR 8 hit with left | right
  · exact areaR12RLRRLRL p w left
  · exact areaR12RLRRLRR p w right

theorem areaR12RLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12RLRRL 7 hit with left | right
  · exact areaR12RLRRLL p w left
  · exact areaR12RLRRLR p w right

def boxR12RLRRR : Box := [(10611356628042660,11790396253380733),(141484755040568805,155633230544625685),(5305678314021330,7074237752028440),(-5439393586742557,0),(0,7791256178388574),(-5439393586742557,0),(4305441243766194,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR12RLRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[12, 9, 2, 10, 1, 11, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR12RLRRR : EfficientHigh.check ruleR12RLRRR boxR12RLRRR = true := by decide +kernel

theorem areaR12RLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RLRRR boxR12RLRRR).symm.trans geometryR12RLRRR) hit

theorem areaR12RLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12RLRR 0 hit with left | right
  · exact areaR12RLRRL p w left
  · exact areaR12RLRRR p w right

theorem areaR12RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12RLR 6 hit with left | right
  · exact areaR12RLRL p w left
  · exact areaR12RLRR p w right

theorem areaR12RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12RL 2 hit with left | right
  · exact areaR12RLL p w left
  · exact areaR12RLR p w right

def boxR12RR : Box := [(11790396253380733,14148475504056880),(141484755040568805,155633230544625685),(3537118876014220,7074237752028440),(-5439393586742557,0),(0,7791256178388574),(-5439393586742557,0),(0,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR12RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[12, 9, 2, 10, 1, 11, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR12RR : EfficientHigh.check ruleR12RR boxR12RR = true := by decide +kernel

theorem areaR12RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RR boxR12RR).symm.trans geometryR12RR) hit

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12R 0 hit with left | right
  · exact areaR12RL p w left
  · exact areaR12RR p w right

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12 2 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : stationaryView.lookup (270,17854,31,0) = some boxR12 := by native_decide

def boxR13 : Box := [(9432317002704587,14148475504056880),(155633230544625685,169781706048682566),(0,7074237752028440),(-5439393586742557,0),(0,6000561555863311),(-10878787173485114,-5439393586742557),(346148108511577,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR13L : Box := [(9432317002704587,14148475504056880),(155633230544625685,169781706048682566),(0,3537118876014220),(-5439393586742557,0),(0,6000561555863311),(-10878787173485114,-5439393586742557),(346148108511577,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR13L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[12, 9, 2, 10, 1, 11, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR13L : EfficientHigh.check ruleR13L boxR13L = true := by decide +kernel

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13L boxR13L).symm.trans geometryR13L) hit

def boxR13R : Box := [(9432317002704587,14148475504056880),(155633230544625685,169781706048682566),(3537118876014220,7074237752028440),(-5439393586742557,0),(0,6000561555863311),(-10878787173485114,-5439393586742557),(346148108511577,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR13RL : Box := [(9432317002704587,11790396253380733),(155633230544625685,169781706048682566),(3537118876014220,7074237752028440),(-5439393586742557,0),(0,6000561555863311),(-10878787173485114,-5439393586742557),(346148108511577,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR13RLL : Box := [(9432317002704587,11790396253380733),(155633230544625685,169781706048682566),(3537118876014220,5305678314021330),(-5439393586742557,0),(0,6000561555863311),(-10878787173485114,-5439393586742557),(346148108511577,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR13RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[12, 9, 2, 10, 1, 11, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR13RLL : EfficientHigh.check ruleR13RLL boxR13RLL = true := by decide +kernel

theorem areaR13RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RLL boxR13RLL).symm.trans geometryR13RLL) hit

def boxR13RLR : Box := [(9432317002704587,11790396253380733),(155633230544625685,169781706048682566),(5305678314021330,7074237752028440),(-5439393586742557,0),(0,6000561555863311),(-10878787173485114,-5439393586742557),(346148108511577,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR13RLRL : Box := [(9432317002704587,11790396253380733),(155633230544625685,169781706048682566),(5305678314021330,7074237752028440),(-5439393586742557,0),(0,6000561555863311),(-10878787173485114,-5439393586742557),(346148108511577,4478515298021982),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR13RLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 1, 4, 12]⟩,.terminal⟩] .done

theorem geometryR13RLRL : EfficientHigh.check ruleR13RLRL boxR13RLRL = true := by decide +kernel

theorem areaR13RLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RLRL boxR13RLRL).symm.trans geometryR13RLRL) hit

def boxR13RLRR : Box := [(9432317002704587,11790396253380733),(155633230544625685,169781706048682566),(5305678314021330,7074237752028440),(-5439393586742557,0),(0,6000561555863311),(-10878787173485114,-5439393586742557),(4478515298021982,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR13RLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 1, 6, 12]⟩,.terminal⟩] .done

theorem geometryR13RLRR : EfficientHigh.check ruleR13RLRR boxR13RLRR = true := by decide +kernel

theorem areaR13RLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RLRR boxR13RLRR).symm.trans geometryR13RLRR) hit

theorem areaR13RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13RLR 6 hit with left | right
  · exact areaR13RLRL p w left
  · exact areaR13RLRR p w right

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13RL 2 hit with left | right
  · exact areaR13RLL p w left
  · exact areaR13RLR p w right

def boxR13RR : Box := [(11790396253380733,14148475504056880),(155633230544625685,169781706048682566),(3537118876014220,7074237752028440),(-5439393586742557,0),(0,6000561555863311),(-10878787173485114,-5439393586742557),(346148108511577,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR13RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[12, 9, 2, 10, 1, 11, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR13RR : EfficientHigh.check ruleR13RR boxR13RR = true := by decide +kernel

theorem areaR13RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RR boxR13RR).symm.trans geometryR13RR) hit

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13R 0 hit with left | right
  · exact areaR13RL p w left
  · exact areaR13RR p w right

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13 2 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : stationaryView.lookup (270,17854,32,0) = some boxR13 := by native_decide

def boxR14 : Box := [(9432317002704587,14148475504056880),(141484755040568805,155633230544625685),(0,7074237752028440),(-10878787173485114,-5439393586742557),(1106058127748340,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,15805187616176913),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR14L : Box := [(9432317002704587,14148475504056880),(141484755040568805,155633230544625685),(0,3537118876014220),(-10878787173485114,-5439393586742557),(1106058127748340,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,15805187616176913),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR14L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[12, 9, 2, 10, 1, 11, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR14L : EfficientHigh.check ruleR14L boxR14L = true := by decide +kernel

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14L boxR14L).symm.trans geometryR14L) hit

def boxR14R : Box := [(9432317002704587,14148475504056880),(141484755040568805,155633230544625685),(3537118876014220,7074237752028440),(-10878787173485114,-5439393586742557),(1106058127748340,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,15805187616176913),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR14RL : Box := [(9432317002704587,11790396253380733),(141484755040568805,155633230544625685),(3537118876014220,7074237752028440),(-10878787173485114,-5439393586742557),(1106058127748340,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,15805187616176913),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR14RLL : Box := [(9432317002704587,11790396253380733),(141484755040568805,155633230544625685),(3537118876014220,5305678314021330),(-10878787173485114,-5439393586742557),(1106058127748340,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,15805187616176913),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR14RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[12, 9, 2, 10, 1, 11, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR14RLL : EfficientHigh.check ruleR14RLL boxR14RLL = true := by decide +kernel

theorem areaR14RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RLL boxR14RLL).symm.trans geometryR14RLL) hit

def boxR14RLR : Box := [(9432317002704587,11790396253380733),(141484755040568805,155633230544625685),(5305678314021330,7074237752028440),(-10878787173485114,-5439393586742557),(1106058127748340,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,15805187616176913),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR14RLRL : Box := [(9432317002704587,11790396253380733),(141484755040568805,155633230544625685),(5305678314021330,7074237752028440),(-10878787173485114,-5439393586742557),(1106058127748340,4858470307640364),(-10878787173485114,-5439393586742557),(8610882487532388,15805187616176913),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR14RLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 3, 1, 6, 7, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (0,1) .done .done) .done)

theorem geometryR14RLRL : EfficientHigh.check ruleR14RLRL boxR14RLRL = true := by decide +kernel

theorem areaR14RLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RLRL boxR14RLRL).symm.trans geometryR14RLRL) hit

def boxR14RLRR : Box := [(9432317002704587,11790396253380733),(141484755040568805,155633230544625685),(5305678314021330,7074237752028440),(-10878787173485114,-5439393586742557),(4858470307640364,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,15805187616176913),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR14RLRRL : Box := [(9432317002704587,10611356628042660),(141484755040568805,155633230544625685),(5305678314021330,7074237752028440),(-10878787173485114,-5439393586742557),(4858470307640364,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,15805187616176913),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR14RLRRLL : Box := [(9432317002704587,10611356628042660),(141484755040568805,155633230544625685),(5305678314021330,7074237752028440),(-10878787173485114,-5439393586742557),(4858470307640364,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,15805187616176913),(-8159090380113836,-6799241983428197),(0,4305441243766194)]

def ruleR14RLRRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[12, 9, 2, 10, 1, 11, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR14RLRRLL : EfficientHigh.check ruleR14RLRRLL boxR14RLRRLL = true := by decide +kernel

theorem areaR14RLRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLRRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RLRRLL boxR14RLRRLL).symm.trans geometryR14RLRRLL) hit

def boxR14RLRRLR : Box := [(9432317002704587,10611356628042660),(141484755040568805,155633230544625685),(5305678314021330,7074237752028440),(-10878787173485114,-5439393586742557),(4858470307640364,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,15805187616176913),(-6799241983428197,-5439393586742557),(0,4305441243766194)]

def boxR14RLRRLRL : Box := [(9432317002704587,10611356628042660),(141484755040568805,155633230544625685),(5305678314021330,7074237752028440),(-10878787173485114,-5439393586742557),(4858470307640364,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,15805187616176913),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def boxR14RLRRLRLL : Box := [(9432317002704587,10611356628042660),(141484755040568805,155633230544625685),(5305678314021330,7074237752028440),(-10878787173485114,-5439393586742557),(4858470307640364,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,12208035051854650),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def ruleR14RLRRLRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 8, 10, 1, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR14RLRRLRLL : EfficientHigh.check ruleR14RLRRLRLL boxR14RLRRLRLL = true := by decide +kernel

theorem areaR14RLRRLRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLRRLRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RLRRLRLL boxR14RLRRLRLL).symm.trans geometryR14RLRRLRLL) hit

def boxR14RLRRLRLR : Box := [(9432317002704587,10611356628042660),(141484755040568805,155633230544625685),(5305678314021330,7074237752028440),(-10878787173485114,-5439393586742557),(4858470307640364,8610882487532388),(-10878787173485114,-5439393586742557),(12208035051854650,15805187616176913),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def ruleR14RLRRLRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 10, 1, 6, 4, 7, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR14RLRRLRLR : EfficientHigh.check ruleR14RLRRLRLR boxR14RLRRLRLR = true := by decide +kernel

theorem areaR14RLRRLRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLRRLRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RLRRLRLR boxR14RLRRLRLR).symm.trans geometryR14RLRRLRLR) hit

theorem areaR14RLRRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLRRLRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR14RLRRLRL 6 hit with left | right
  · exact areaR14RLRRLRLL p w left
  · exact areaR14RLRRLRLR p w right

def boxR14RLRRLRR : Box := [(9432317002704587,10611356628042660),(141484755040568805,155633230544625685),(5305678314021330,7074237752028440),(-10878787173485114,-5439393586742557),(4858470307640364,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,15805187616176913),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]

def ruleR14RLRRLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[12, 9, 2, 10, 1, 11, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR14RLRRLRR : EfficientHigh.check ruleR14RLRRLRR boxR14RLRRLRR = true := by decide +kernel

theorem areaR14RLRRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLRRLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RLRRLRR boxR14RLRRLRR).symm.trans geometryR14RLRRLRR) hit

theorem areaR14RLRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLRRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR14RLRRLR 8 hit with left | right
  · exact areaR14RLRRLRL p w left
  · exact areaR14RLRRLRR p w right

theorem areaR14RLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR14RLRRL 7 hit with left | right
  · exact areaR14RLRRLL p w left
  · exact areaR14RLRRLR p w right

def boxR14RLRRR : Box := [(10611356628042660,11790396253380733),(141484755040568805,155633230544625685),(5305678314021330,7074237752028440),(-10878787173485114,-5439393586742557),(4858470307640364,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,15805187616176913),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR14RLRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[12, 9, 2, 10, 1, 11, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR14RLRRR : EfficientHigh.check ruleR14RLRRR boxR14RLRRR = true := by decide +kernel

theorem areaR14RLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RLRRR boxR14RLRRR).symm.trans geometryR14RLRRR) hit

theorem areaR14RLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR14RLRR 0 hit with left | right
  · exact areaR14RLRRL p w left
  · exact areaR14RLRRR p w right

theorem areaR14RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR14RLR 4 hit with left | right
  · exact areaR14RLRL p w left
  · exact areaR14RLRR p w right

theorem areaR14RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR14RL 2 hit with left | right
  · exact areaR14RLL p w left
  · exact areaR14RLR p w right

def boxR14RR : Box := [(11790396253380733,14148475504056880),(141484755040568805,155633230544625685),(3537118876014220,7074237752028440),(-10878787173485114,-5439393586742557),(1106058127748340,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,15805187616176913),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR14RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[12, 9, 2, 10, 1, 11, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR14RR : EfficientHigh.check ruleR14RR boxR14RR = true := by decide +kernel

theorem areaR14RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RR boxR14RR).symm.trans geometryR14RR) hit

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR14R 0 hit with left | right
  · exact areaR14RL p w left
  · exact areaR14RR p w right

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR14 2 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : stationaryView.lookup (270,17854,33,0) = some boxR14 := by native_decide

def boxR15 : Box := [(9432317002704587,14148475504056880),(141484755040568805,155633230544625685),(0,7074237752028440),(-5439393586742557,0),(0,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,15805187616176913),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR15L : Box := [(9432317002704587,14148475504056880),(141484755040568805,155633230544625685),(0,3537118876014220),(-5439393586742557,0),(0,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,15805187616176913),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR15L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[12, 9, 2, 10, 1, 11, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR15L : EfficientHigh.check ruleR15L boxR15L = true := by decide +kernel

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15L boxR15L).symm.trans geometryR15L) hit

def boxR15R : Box := [(9432317002704587,14148475504056880),(141484755040568805,155633230544625685),(3537118876014220,7074237752028440),(-5439393586742557,0),(0,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,15805187616176913),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR15RL : Box := [(9432317002704587,11790396253380733),(141484755040568805,155633230544625685),(3537118876014220,7074237752028440),(-5439393586742557,0),(0,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,15805187616176913),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR15RLL : Box := [(9432317002704587,11790396253380733),(141484755040568805,155633230544625685),(3537118876014220,5305678314021330),(-5439393586742557,0),(0,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,15805187616176913),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR15RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[12, 9, 2, 10, 1, 11, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR15RLL : EfficientHigh.check ruleR15RLL boxR15RLL = true := by decide +kernel

theorem areaR15RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RLL boxR15RLL).symm.trans geometryR15RLL) hit

def boxR15RLR : Box := [(9432317002704587,11790396253380733),(141484755040568805,155633230544625685),(5305678314021330,7074237752028440),(-5439393586742557,0),(0,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,15805187616176913),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR15RLRL : Box := [(9432317002704587,11790396253380733),(141484755040568805,155633230544625685),(5305678314021330,7074237752028440),(-5439393586742557,0),(0,4305441243766194),(-10878787173485114,-5439393586742557),(8610882487532388,15805187616176913),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR15RLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 3, 1, 6, 7, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR15RLRL : EfficientHigh.check ruleR15RLRL boxR15RLRL = true := by decide +kernel

theorem areaR15RLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RLRL boxR15RLRL).symm.trans geometryR15RLRL) hit

def boxR15RLRR : Box := [(9432317002704587,11790396253380733),(141484755040568805,155633230544625685),(5305678314021330,7074237752028440),(-5439393586742557,0),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,15805187616176913),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR15RLRRL : Box := [(9432317002704587,10611356628042660),(141484755040568805,155633230544625685),(5305678314021330,7074237752028440),(-5439393586742557,0),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,15805187616176913),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR15RLRRLL : Box := [(9432317002704587,10611356628042660),(141484755040568805,155633230544625685),(5305678314021330,7074237752028440),(-5439393586742557,0),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,15805187616176913),(-8159090380113836,-6799241983428197),(0,4305441243766194)]

def ruleR15RLRRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[12, 9, 2, 10, 1, 11, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR15RLRRLL : EfficientHigh.check ruleR15RLRRLL boxR15RLRRLL = true := by decide +kernel

theorem areaR15RLRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLRRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RLRRLL boxR15RLRRLL).symm.trans geometryR15RLRRLL) hit

def boxR15RLRRLR : Box := [(9432317002704587,10611356628042660),(141484755040568805,155633230544625685),(5305678314021330,7074237752028440),(-5439393586742557,0),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,15805187616176913),(-6799241983428197,-5439393586742557),(0,4305441243766194)]

def boxR15RLRRLRL : Box := [(9432317002704587,10611356628042660),(141484755040568805,155633230544625685),(5305678314021330,7074237752028440),(-5439393586742557,0),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,15805187616176913),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def boxR15RLRRLRLL : Box := [(9432317002704587,10611356628042660),(141484755040568805,155633230544625685),(5305678314021330,7074237752028440),(-5439393586742557,0),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,12208035051854650),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def boxR15RLRRLRLLL : Box := [(9432317002704587,10611356628042660),(141484755040568805,155633230544625685),(5305678314021330,6189958033024885),(-5439393586742557,0),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,12208035051854650),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def ruleR15RLRRLRLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[12, 9, 2, 10, 1, 11, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR15RLRRLRLLL : EfficientHigh.check ruleR15RLRRLRLLL boxR15RLRRLRLLL = true := by decide +kernel

theorem areaR15RLRRLRLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLRRLRLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RLRRLRLLL boxR15RLRRLRLLL).symm.trans geometryR15RLRRLRLLL) hit

def boxR15RLRRLRLLR : Box := [(9432317002704587,10611356628042660),(141484755040568805,155633230544625685),(6189958033024885,7074237752028440),(-5439393586742557,0),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,12208035051854650),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def boxR15RLRRLRLLRL : Box := [(9432317002704587,10611356628042660),(141484755040568805,155633230544625685),(6189958033024885,7074237752028440),(-5439393586742557,0),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,12208035051854650),(-6799241983428197,-6119317785085377),(0,2152720621883097)]

def ruleR15RLRRLRLLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[12, 9, 2, 10, 1, 11, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR15RLRRLRLLRL : EfficientHigh.check ruleR15RLRRLRLLRL boxR15RLRRLRLLRL = true := by decide +kernel

theorem areaR15RLRRLRLLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLRRLRLLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RLRRLRLLRL boxR15RLRRLRLLRL).symm.trans geometryR15RLRRLRLLRL) hit

def boxR15RLRRLRLLRR : Box := [(9432317002704587,10611356628042660),(141484755040568805,155633230544625685),(6189958033024885,7074237752028440),(-5439393586742557,0),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,12208035051854650),(-6119317785085377,-5439393586742557),(0,2152720621883097)]

def boxR15RLRRLRLLRRL : Box := [(9432317002704587,10611356628042660),(141484755040568805,155633230544625685),(6189958033024885,7074237752028440),(-5439393586742557,0),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,12208035051854650),(-6119317785085377,-5439393586742557),(0,1076360310941548)]

def ruleR15RLRRLRLLRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 10, 1, 4, 7, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR15RLRRLRLLRRL : EfficientHigh.check ruleR15RLRRLRLLRRL boxR15RLRRLRLLRRL = true := by decide +kernel

theorem areaR15RLRRLRLLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLRRLRLLRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RLRRLRLLRRL boxR15RLRRLRLLRRL).symm.trans geometryR15RLRRLRLLRRL) hit

def boxR15RLRRLRLLRRR : Box := [(9432317002704587,10611356628042660),(141484755040568805,155633230544625685),(6189958033024885,7074237752028440),(-5439393586742557,0),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,12208035051854650),(-6119317785085377,-5439393586742557),(1076360310941548,2152720621883097)]

def ruleR15RLRRLRLLRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[12, 9, 2, 10, 1, 11, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR15RLRRLRLLRRR : EfficientHigh.check ruleR15RLRRLRLLRRR boxR15RLRRLRLLRRR = true := by decide +kernel

theorem areaR15RLRRLRLLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLRRLRLLRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RLRRLRLLRRR boxR15RLRRLRLLRRR).symm.trans geometryR15RLRRLRLLRRR) hit

theorem areaR15RLRRLRLLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLRRLRLLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15RLRRLRLLRR 8 hit with left | right
  · exact areaR15RLRRLRLLRRL p w left
  · exact areaR15RLRRLRLLRRR p w right

theorem areaR15RLRRLRLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLRRLRLLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15RLRRLRLLR 7 hit with left | right
  · exact areaR15RLRRLRLLRL p w left
  · exact areaR15RLRRLRLLRR p w right

theorem areaR15RLRRLRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLRRLRLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15RLRRLRLL 2 hit with left | right
  · exact areaR15RLRRLRLLL p w left
  · exact areaR15RLRRLRLLR p w right

def boxR15RLRRLRLR : Box := [(9432317002704587,10611356628042660),(141484755040568805,155633230544625685),(5305678314021330,7074237752028440),(-5439393586742557,0),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(12208035051854650,15805187616176913),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def ruleR15RLRRLRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 10, 1, 6, 7, 12]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR15RLRRLRLR : EfficientHigh.check ruleR15RLRRLRLR boxR15RLRRLRLR = true := by decide +kernel

theorem areaR15RLRRLRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLRRLRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RLRRLRLR boxR15RLRRLRLR).symm.trans geometryR15RLRRLRLR) hit

theorem areaR15RLRRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLRRLRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15RLRRLRL 6 hit with left | right
  · exact areaR15RLRRLRLL p w left
  · exact areaR15RLRRLRLR p w right

def boxR15RLRRLRR : Box := [(9432317002704587,10611356628042660),(141484755040568805,155633230544625685),(5305678314021330,7074237752028440),(-5439393586742557,0),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,15805187616176913),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]

def ruleR15RLRRLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[12, 9, 2, 10, 1, 11, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR15RLRRLRR : EfficientHigh.check ruleR15RLRRLRR boxR15RLRRLRR = true := by decide +kernel

theorem areaR15RLRRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLRRLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RLRRLRR boxR15RLRRLRR).symm.trans geometryR15RLRRLRR) hit

theorem areaR15RLRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLRRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15RLRRLR 8 hit with left | right
  · exact areaR15RLRRLRL p w left
  · exact areaR15RLRRLRR p w right

theorem areaR15RLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15RLRRL 7 hit with left | right
  · exact areaR15RLRRLL p w left
  · exact areaR15RLRRLR p w right

def boxR15RLRRR : Box := [(10611356628042660,11790396253380733),(141484755040568805,155633230544625685),(5305678314021330,7074237752028440),(-5439393586742557,0),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,15805187616176913),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR15RLRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[12, 9, 2, 10, 1, 11, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR15RLRRR : EfficientHigh.check ruleR15RLRRR boxR15RLRRR = true := by decide +kernel

theorem areaR15RLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RLRRR boxR15RLRRR).symm.trans geometryR15RLRRR) hit

theorem areaR15RLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15RLRR 0 hit with left | right
  · exact areaR15RLRRL p w left
  · exact areaR15RLRRR p w right

theorem areaR15RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15RLR 4 hit with left | right
  · exact areaR15RLRL p w left
  · exact areaR15RLRR p w right

theorem areaR15RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15RL 2 hit with left | right
  · exact areaR15RLL p w left
  · exact areaR15RLR p w right

def boxR15RR : Box := [(11790396253380733,14148475504056880),(141484755040568805,155633230544625685),(3537118876014220,7074237752028440),(-5439393586742557,0),(0,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,15805187616176913),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR15RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[12, 9, 2, 10, 1, 11, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR15RR : EfficientHigh.check ruleR15RR boxR15RR = true := by decide +kernel

theorem areaR15RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RR boxR15RR).symm.trans geometryR15RR) hit

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15R 0 hit with left | right
  · exact areaR15RL p w left
  · exact areaR15RR p w right

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15 2 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : stationaryView.lookup (270,17854,34,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.LateFirstP0270B017
