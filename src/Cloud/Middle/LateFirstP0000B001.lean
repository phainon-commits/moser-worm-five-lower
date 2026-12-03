import Dec03.DirectRoute
import Coverage.Historical.Snapshots.stationaryView
import Coverage.Historical.Snapshots.tailAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.LateFirstP0000B001
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(68384298269608258,70742377520284405),(14148475504056880,21222713256085320),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(-8610882487532389,-5883870767502349),(-13598483966856393,-10878787173485114),(-12208581968993399,-8610882487532389),(-6119317785085377,-5439393586742557),(-5381801554707744,-4305441243766195)]

def ruleR00 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 9, 2, 6, 1, 7]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR00 : EfficientHigh.check ruleR00 boxR00 = true := by decide +kernel

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00 boxR00).symm.trans geometryR00) hit

theorem source_R00 : stationaryView.lookup (0,2737,0,0) = some boxR00 := by native_decide

def boxR01 : Box := [(68384298269608258,70742377520284405),(14148475504056880,21222713256085320),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(-8610882487532389,-4843034129845559),(-16318180760227671,-13598483966856393),(-12916323731298583,-8610882487532389),(-6119317785085377,-5439393586742557),(-5381801554707744,-4305441243766195)]

def boxR01L : Box := [(68384298269608258,69563337894946331),(14148475504056880,21222713256085320),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(-8610882487532389,-4843034129845559),(-16318180760227671,-13598483966856393),(-12916323731298583,-8610882487532389),(-6119317785085377,-5439393586742557),(-5381801554707744,-4305441243766195)]

def ruleR01L : FullHigh.Rule := .corner [⟨⟨57881442901520128,[9, 2, 1, 4]⟩,.terminal⟩,⟨⟨14176151136407808,[9, 2, 10, 1, 4]⟩,.terminal⟩] .done

theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := by decide +kernel

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit

def boxR01R : Box := [(69563337894946331,70742377520284405),(14148475504056880,21222713256085320),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(-8610882487532389,-4843034129845559),(-16318180760227671,-13598483966856393),(-12916323731298583,-8610882487532389),(-6119317785085377,-5439393586742557),(-5381801554707744,-4305441243766195)]

def boxR01RL : Box := [(69563337894946331,70742377520284405),(14148475504056880,21222713256085320),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(-8610882487532389,-4843034129845559),(-16318180760227671,-13598483966856393),(-12916323731298583,-8610882487532389),(-6119317785085377,-5439393586742557),(-5381801554707744,-4843621399236970)]

def ruleR01RL : FullHigh.Rule := .corner [⟨⟨57881442901520128,[9, 2, 1, 4]⟩,.terminal⟩,⟨⟨14176151136407808,[9, 2, 10, 1, 4]⟩,.terminal⟩] .done

theorem geometryR01RL : EfficientHigh.check ruleR01RL boxR01RL = true := by decide +kernel

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RL boxR01RL).symm.trans geometryR01RL) hit

def boxR01RR : Box := [(69563337894946331,70742377520284405),(14148475504056880,21222713256085320),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(-8610882487532389,-4843034129845559),(-16318180760227671,-13598483966856393),(-12916323731298583,-8610882487532389),(-6119317785085377,-5439393586742557),(-4843621399236970,-4305441243766195)]

def boxR01RRL : Box := [(69563337894946331,70742377520284405),(14148475504056880,21222713256085320),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(-8610882487532389,-4843034129845559),(-16318180760227671,-13598483966856393),(-12916323731298583,-8610882487532389),(-6119317785085377,-5779355685913967),(-4843621399236970,-4305441243766195)]

def ruleR01RRL : FullHigh.Rule := .corner [⟨⟨57881442901520128,[9, 2, 1, 4]⟩,.terminal⟩,⟨⟨14176151136407808,[9, 2, 10, 1, 4]⟩,.terminal⟩] .done

theorem geometryR01RRL : EfficientHigh.check ruleR01RRL boxR01RRL = true := by decide +kernel

theorem areaR01RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRL boxR01RRL).symm.trans geometryR01RRL) hit

def boxR01RRR : Box := [(69563337894946331,70742377520284405),(14148475504056880,21222713256085320),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(-8610882487532389,-4843034129845559),(-16318180760227671,-13598483966856393),(-12916323731298583,-8610882487532389),(-5779355685913967,-5439393586742557),(-4843621399236970,-4305441243766195)]

def boxR01RRRL : Box := [(69563337894946331,70742377520284405),(14148475504056880,21222713256085320),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(-8610882487532389,-4843034129845559),(-16318180760227671,-13598483966856393),(-12916323731298583,-10763603109415486),(-5779355685913967,-5439393586742557),(-4843621399236970,-4305441243766195)]

def ruleR01RRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 9, 5, 2, 6, 1]⟩,(.cut 1 4 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR01RRRL : EfficientHigh.check ruleR01RRRL boxR01RRRL = true := by decide +kernel

theorem areaR01RRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRRL boxR01RRRL).symm.trans geometryR01RRRL) hit

def boxR01RRRR : Box := [(69563337894946331,70742377520284405),(14148475504056880,21222713256085320),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(-8610882487532389,-4843034129845559),(-16318180760227671,-13598483966856393),(-10763603109415486,-8610882487532389),(-5779355685913967,-5439393586742557),(-4843621399236970,-4305441243766195)]

def ruleR01RRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 9, 5, 2, 6, 1, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR01RRRR : EfficientHigh.check ruleR01RRRR boxR01RRRR = true := by decide +kernel

theorem areaR01RRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRRR boxR01RRRR).symm.trans geometryR01RRRR) hit

theorem areaR01RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01RRR 6 hit with left | right
  · exact areaR01RRRL p w left
  · exact areaR01RRRR p w right

theorem areaR01RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01RR 7 hit with left | right
  · exact areaR01RRL p w left
  · exact areaR01RRR p w right

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01R 8 hit with left | right
  · exact areaR01RL p w left
  · exact areaR01RR p w right

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01 0 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : stationaryView.lookup (0,2737,1,0) = some boxR01 := by native_decide

def boxR02 : Box := [(66026219018932111,70742377520284405),(14148475504056880,21222713256085320),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(-6416519061478833,-4305441243766195),(-16318180760227671,-10878787173485114),(-8610882487532389,-5558981090383842),(-6799241983428197,-5439393586742557),(-6458161865649292,-4305441243766195)]

def ruleR02 : FullHigh.Rule := .corner [⟨⟨57881442901520128,[9, 2, 1, 4]⟩,.terminal⟩,⟨⟨14176151136407808,[9, 2, 10, 1, 4]⟩,.terminal⟩] .done

theorem geometryR02 : EfficientHigh.check ruleR02 boxR02 = true := by decide +kernel

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02 boxR02).symm.trans geometryR02) hit

theorem source_R02 : stationaryView.lookup (0,2737,2,0) = some boxR02 := by native_decide

def boxR03 : Box := [(68384298269608258,70742377520284405),(14148475504056880,21222713256085320),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-8610882487532389,-5252680831375239),(-13598483966856393,-10878787173485114),(-12916323731298583,-8610882487532389),(-6799241983428197,-5439393586742557),(-6458161865649292,-4305441243766195)]

def boxR03L : Box := [(68384298269608258,70742377520284405),(14148475504056880,21222713256085320),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-8610882487532389,-5252680831375239),(-13598483966856393,-10878787173485114),(-12916323731298583,-8610882487532389),(-6799241983428197,-5439393586742557),(-6458161865649292,-5381801554707744)]

def ruleR03L : FullHigh.Rule := .corner [⟨⟨44104910265315072,[9, 2, 1, 4]⟩,.terminal⟩,⟨⟨12465039935129600,[9, 2, 1, 4, 0]⟩,.terminal⟩,⟨⟨15487643837483264,[9, 2, 10, 1, 4]⟩,.terminal⟩] .done

theorem geometryR03L : EfficientHigh.check ruleR03L boxR03L = true := by decide +kernel

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03L boxR03L).symm.trans geometryR03L) hit

def boxR03R : Box := [(68384298269608258,70742377520284405),(14148475504056880,21222713256085320),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-8610882487532389,-5252680831375239),(-13598483966856393,-10878787173485114),(-12916323731298583,-8610882487532389),(-6799241983428197,-5439393586742557),(-5381801554707744,-4305441243766195)]

def boxR03RL : Box := [(68384298269608258,70742377520284405),(14148475504056880,21222713256085320),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-8610882487532389,-5252680831375239),(-13598483966856393,-10878787173485114),(-12916323731298583,-8610882487532389),(-6799241983428197,-6119317785085377),(-5381801554707744,-4305441243766195)]

def ruleR03RL : FullHigh.Rule := .corner [⟨⟨44104910265315072,[9, 2, 1, 4]⟩,.terminal⟩,⟨⟨12465039935129600,[9, 2, 1, 4, 0]⟩,.terminal⟩,⟨⟨15487643837483264,[9, 2, 10, 1, 4]⟩,.terminal⟩] .done

theorem geometryR03RL : EfficientHigh.check ruleR03RL boxR03RL = true := by decide +kernel

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RL boxR03RL).symm.trans geometryR03RL) hit

def boxR03RR : Box := [(68384298269608258,70742377520284405),(14148475504056880,21222713256085320),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-8610882487532389,-5252680831375239),(-13598483966856393,-10878787173485114),(-12916323731298583,-8610882487532389),(-6119317785085377,-5439393586742557),(-5381801554707744,-4305441243766195)]

def boxR03RRL : Box := [(68384298269608258,69563337894946331),(14148475504056880,21222713256085320),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-8610882487532389,-5252680831375239),(-13598483966856393,-10878787173485114),(-12916323731298583,-8610882487532389),(-6119317785085377,-5439393586742557),(-5381801554707744,-4305441243766195)]

def ruleR03RRL : FullHigh.Rule := .corner [⟨⟨44104910265315072,[9, 2, 1, 4]⟩,.terminal⟩,⟨⟨12465039935129600,[9, 2, 1, 4, 0]⟩,.terminal⟩,⟨⟨15487643837483264,[9, 2, 10, 1, 4]⟩,.terminal⟩] .done

theorem geometryR03RRL : EfficientHigh.check ruleR03RRL boxR03RRL = true := by decide +kernel

theorem areaR03RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RRL boxR03RRL).symm.trans geometryR03RRL) hit

def boxR03RRR : Box := [(69563337894946331,70742377520284405),(14148475504056880,21222713256085320),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-8610882487532389,-5252680831375239),(-13598483966856393,-10878787173485114),(-12916323731298583,-8610882487532389),(-6119317785085377,-5439393586742557),(-5381801554707744,-4305441243766195)]

def boxR03RRRL : Box := [(69563337894946331,70742377520284405),(14148475504056880,21222713256085320),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-8610882487532389,-5252680831375239),(-13598483966856393,-10878787173485114),(-12916323731298583,-10763603109415486),(-6119317785085377,-5439393586742557),(-5381801554707744,-4305441243766195)]

def ruleR03RRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 5, 2, 6, 1, 4, 0]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR03RRRL : EfficientHigh.check ruleR03RRRL boxR03RRRL = true := by decide +kernel

theorem areaR03RRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RRRL boxR03RRRL).symm.trans geometryR03RRRL) hit

def boxR03RRRR : Box := [(69563337894946331,70742377520284405),(14148475504056880,21222713256085320),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-8610882487532389,-5252680831375239),(-13598483966856393,-10878787173485114),(-10763603109415486,-8610882487532389),(-6119317785085377,-5439393586742557),(-5381801554707744,-4305441243766195)]

def ruleR03RRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 5, 2, 6, 1, 7, 4, 0]⟩,(.cut 0 4 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR03RRRR : EfficientHigh.check ruleR03RRRR boxR03RRRR = true := by decide +kernel

theorem areaR03RRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RRRR boxR03RRRR).symm.trans geometryR03RRRR) hit

theorem areaR03RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03RRR 6 hit with left | right
  · exact areaR03RRRL p w left
  · exact areaR03RRRR p w right

theorem areaR03RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03RR 0 hit with left | right
  · exact areaR03RRL p w left
  · exact areaR03RRR p w right

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03R 7 hit with left | right
  · exact areaR03RL p w left
  · exact areaR03RR p w right

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03 8 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : stationaryView.lookup (0,2770,0,0) = some boxR03 := by native_decide

def boxR04 : Box := [(66026219018932111,70742377520284405),(7074237752028440,14148475504056880),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-6404249814941995,-4305441243766195),(-16318180760227671,-10878787173485114),(-8610882487532389,-5486797395556347),(-8159090380113836,-5439393586742557),(-8610882487532389,-4305441243766195)]

def ruleR04 : FullHigh.Rule := .corner [⟨⟨44104910265315072,[9, 2, 1, 4]⟩,.terminal⟩,⟨⟨12465039935129600,[9, 2, 1, 4, 0]⟩,.terminal⟩,⟨⟨15487643837483264,[9, 2, 10, 1, 4]⟩,.terminal⟩] .done

theorem geometryR04 : EfficientHigh.check ruleR04 boxR04 = true := by decide +kernel

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04 boxR04).symm.trans geometryR04) hit

theorem source_R04 : stationaryView.lookup (0,2770,2,0) = some boxR04 := by native_decide

def boxR05 : Box := [(69563337894946331,70742377520284405),(28296951008113761,35371188760142201),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-8610882487532389,-6458161865649292),(-19037877553598949,-16318180760227671),(-12887351534463753,-10399395926686122),(-6119317785085377,-5439393586742557),(-5381801554707744,-4305441243766195)]

def ruleR05 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 5, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR05 : EfficientHigh.check ruleR05 boxR05 = true := by decide +kernel

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05 boxR05).symm.trans geometryR05) hit

theorem source_R05 : stationaryView.lookup (0,2773,0,0) = some boxR05 := by native_decide

def boxR06 : Box := [(61310060517579817,66026219018932111),(28296951008113761,31834069884127981),(0,7074237752028440),(-23117422743655867,-22437498545313047),(-12916323731298583,-11839963420357035),(-19037877553598949,-16318180760227671),(-15069044353181680,-12916323731298583),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR06L : Box := [(61310060517579817,63668139768255964),(28296951008113761,31834069884127981),(0,7074237752028440),(-23117422743655867,-22437498545313047),(-12916323731298583,-11839963420357035),(-19037877553598949,-16318180760227671),(-15069044353181680,-12916323731298583),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR06L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 2, 1]⟩,.terminal⟩] .done

theorem geometryR06L : EfficientHigh.check ruleR06L boxR06L = true := by decide +kernel

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06L boxR06L).symm.trans geometryR06L) hit

def boxR06R : Box := [(63668139768255964,66026219018932111),(28296951008113761,31834069884127981),(0,7074237752028440),(-23117422743655867,-22437498545313047),(-12916323731298583,-11839963420357035),(-19037877553598949,-16318180760227671),(-15069044353181680,-12916323731298583),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR06RL : Box := [(63668139768255964,66026219018932111),(28296951008113761,31834069884127981),(0,7074237752028440),(-23117422743655867,-22777460644484457),(-12916323731298583,-11839963420357035),(-19037877553598949,-16318180760227671),(-15069044353181680,-12916323731298583),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR06RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 2, 1]⟩,.terminal⟩] .done

theorem geometryR06RL : EfficientHigh.check ruleR06RL boxR06RL = true := by decide +kernel

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RL boxR06RL).symm.trans geometryR06RL) hit

def boxR06RR : Box := [(63668139768255964,66026219018932111),(28296951008113761,31834069884127981),(0,7074237752028440),(-22777460644484457,-22437498545313047),(-12916323731298583,-11839963420357035),(-19037877553598949,-16318180760227671),(-15069044353181680,-12916323731298583),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR06RRL : Box := [(63668139768255964,66026219018932111),(28296951008113761,31834069884127981),(0,7074237752028440),(-22777460644484457,-22437498545313047),(-12916323731298583,-12378143575827809),(-19037877553598949,-16318180760227671),(-15069044353181680,-12916323731298583),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR06RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 2, 1]⟩,.terminal⟩] .done

theorem geometryR06RRL : EfficientHigh.check ruleR06RRL boxR06RRL = true := by decide +kernel

theorem areaR06RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRL boxR06RRL).symm.trans geometryR06RRL) hit

def boxR06RRR : Box := [(63668139768255964,66026219018932111),(28296951008113761,31834069884127981),(0,7074237752028440),(-22777460644484457,-22437498545313047),(-12378143575827809,-11839963420357035),(-19037877553598949,-16318180760227671),(-15069044353181680,-12916323731298583),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR06RRRL : Box := [(63668139768255964,66026219018932111),(28296951008113761,31834069884127981),(0,3537118876014220),(-22777460644484457,-22437498545313047),(-12378143575827809,-11839963420357035),(-19037877553598949,-16318180760227671),(-15069044353181680,-12916323731298583),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR06RRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 2, 6, 10, 1, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR06RRRL : EfficientHigh.check ruleR06RRRL boxR06RRRL = true := by decide +kernel

theorem areaR06RRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRRL boxR06RRRL).symm.trans geometryR06RRRL) hit

def boxR06RRRR : Box := [(63668139768255964,66026219018932111),(28296951008113761,31834069884127981),(3537118876014220,7074237752028440),(-22777460644484457,-22437498545313047),(-12378143575827809,-11839963420357035),(-19037877553598949,-16318180760227671),(-15069044353181680,-12916323731298583),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR06RRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 2, 6, 10, 1, 7, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR06RRRR : EfficientHigh.check ruleR06RRRR boxR06RRRR = true := by decide +kernel

theorem areaR06RRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRRR boxR06RRRR).symm.trans geometryR06RRRR) hit

theorem areaR06RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06RRR 2 hit with left | right
  · exact areaR06RRRL p w left
  · exact areaR06RRRR p w right

theorem areaR06RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06RR 4 hit with left | right
  · exact areaR06RRL p w left
  · exact areaR06RRR p w right

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06R 3 hit with left | right
  · exact areaR06RL p w left
  · exact areaR06RR p w right

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06 0 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : stationaryView.lookup (0,4555,2,0) = some boxR06 := by native_decide

def boxR07 : Box := [(61310060517579817,66026219018932111),(31834069884127981,35371188760142201),(0,7074237752028440),(-23117422743655867,-22437498545313047),(-12916323731298583,-11839963420357035),(-19037877553598949,-16318180760227671),(-15069044353181680,-12916323731298583),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR07L : Box := [(61310060517579817,63668139768255964),(31834069884127981,35371188760142201),(0,7074237752028440),(-23117422743655867,-22437498545313047),(-12916323731298583,-11839963420357035),(-19037877553598949,-16318180760227671),(-15069044353181680,-12916323731298583),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR07L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 2, 1]⟩,.terminal⟩] .done

theorem geometryR07L : EfficientHigh.check ruleR07L boxR07L = true := by decide +kernel

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07L boxR07L).symm.trans geometryR07L) hit

def boxR07R : Box := [(63668139768255964,66026219018932111),(31834069884127981,35371188760142201),(0,7074237752028440),(-23117422743655867,-22437498545313047),(-12916323731298583,-11839963420357035),(-19037877553598949,-16318180760227671),(-15069044353181680,-12916323731298583),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR07RL : Box := [(63668139768255964,66026219018932111),(31834069884127981,35371188760142201),(0,7074237752028440),(-23117422743655867,-22777460644484457),(-12916323731298583,-11839963420357035),(-19037877553598949,-16318180760227671),(-15069044353181680,-12916323731298583),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR07RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 2, 1]⟩,.terminal⟩] .done

theorem geometryR07RL : EfficientHigh.check ruleR07RL boxR07RL = true := by decide +kernel

theorem areaR07RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RL boxR07RL).symm.trans geometryR07RL) hit

def boxR07RR : Box := [(63668139768255964,66026219018932111),(31834069884127981,35371188760142201),(0,7074237752028440),(-22777460644484457,-22437498545313047),(-12916323731298583,-11839963420357035),(-19037877553598949,-16318180760227671),(-15069044353181680,-12916323731298583),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR07RRL : Box := [(63668139768255964,66026219018932111),(31834069884127981,35371188760142201),(0,7074237752028440),(-22777460644484457,-22437498545313047),(-12916323731298583,-12378143575827809),(-19037877553598949,-16318180760227671),(-15069044353181680,-12916323731298583),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR07RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 2, 1]⟩,.terminal⟩] .done

theorem geometryR07RRL : EfficientHigh.check ruleR07RRL boxR07RRL = true := by decide +kernel

theorem areaR07RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RRL boxR07RRL).symm.trans geometryR07RRL) hit

def boxR07RRR : Box := [(63668139768255964,66026219018932111),(31834069884127981,35371188760142201),(0,7074237752028440),(-22777460644484457,-22437498545313047),(-12378143575827809,-11839963420357035),(-19037877553598949,-16318180760227671),(-15069044353181680,-12916323731298583),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR07RRRL : Box := [(63668139768255964,66026219018932111),(31834069884127981,35371188760142201),(0,3537118876014220),(-22777460644484457,-22437498545313047),(-12378143575827809,-11839963420357035),(-19037877553598949,-16318180760227671),(-15069044353181680,-12916323731298583),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR07RRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 2, 5, 10, 1, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR07RRRL : EfficientHigh.check ruleR07RRRL boxR07RRRL = true := by decide +kernel

theorem areaR07RRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RRRL boxR07RRRL).symm.trans geometryR07RRRL) hit

def boxR07RRRR : Box := [(63668139768255964,66026219018932111),(31834069884127981,35371188760142201),(3537118876014220,7074237752028440),(-22777460644484457,-22437498545313047),(-12378143575827809,-11839963420357035),(-19037877553598949,-16318180760227671),(-15069044353181680,-12916323731298583),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR07RRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 2, 5, 6, 10, 1, 7, 12]⟩,(.cut 3 7 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR07RRRR : EfficientHigh.check ruleR07RRRR boxR07RRRR = true := by decide +kernel

theorem areaR07RRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RRRR boxR07RRRR).symm.trans geometryR07RRRR) hit

theorem areaR07RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR07RRR 2 hit with left | right
  · exact areaR07RRRL p w left
  · exact areaR07RRRR p w right

theorem areaR07RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR07RR 4 hit with left | right
  · exact areaR07RRL p w left
  · exact areaR07RRR p w right

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR07R 3 hit with left | right
  · exact areaR07RL p w left
  · exact areaR07RR p w right

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR07 0 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : stationaryView.lookup (0,4555,3,0) = some boxR07 := by native_decide

def boxR08 : Box := [(56593902016227524,58951981266903670),(28296951008113761,35371188760142201),(0,7074237752028440),(-24477271140341506,-21757574346970227),(-9377759755536679,-8610882487532389),(-19037877553598949,-16318180760227671),(-10763603109415486,-9186153568958245),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR08L : Box := [(56593902016227524,57772941641565597),(28296951008113761,35371188760142201),(0,7074237752028440),(-24477271140341506,-21757574346970227),(-9377759755536679,-8610882487532389),(-19037877553598949,-16318180760227671),(-10763603109415486,-9186153568958245),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR08L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR08L : EfficientHigh.check ruleR08L boxR08L = true := by decide +kernel

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08L boxR08L).symm.trans geometryR08L) hit

def boxR08R : Box := [(57772941641565597,58951981266903670),(28296951008113761,35371188760142201),(0,7074237752028440),(-24477271140341506,-21757574346970227),(-9377759755536679,-8610882487532389),(-19037877553598949,-16318180760227671),(-10763603109415486,-9186153568958245),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR08RL : Box := [(57772941641565597,58362461454234633),(28296951008113761,35371188760142201),(0,7074237752028440),(-24477271140341506,-21757574346970227),(-9377759755536679,-8610882487532389),(-19037877553598949,-16318180760227671),(-10763603109415486,-9186153568958245),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR08RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR08RL : EfficientHigh.check ruleR08RL boxR08RL = true := by decide +kernel

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RL boxR08RL).symm.trans geometryR08RL) hit

def boxR08RR : Box := [(58362461454234633,58951981266903670),(28296951008113761,35371188760142201),(0,7074237752028440),(-24477271140341506,-21757574346970227),(-9377759755536679,-8610882487532389),(-19037877553598949,-16318180760227671),(-10763603109415486,-9186153568958245),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR08RRL : Box := [(58362461454234633,58951981266903670),(28296951008113761,35371188760142201),(0,7074237752028440),(-24477271140341506,-21757574346970227),(-9377759755536679,-8994321121534534),(-19037877553598949,-16318180760227671),(-10763603109415486,-9186153568958245),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR08RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 2, 1, 7]⟩,.terminal⟩] .done

theorem geometryR08RRL : EfficientHigh.check ruleR08RRL boxR08RRL = true := by decide +kernel

theorem areaR08RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RRL boxR08RRL).symm.trans geometryR08RRL) hit

def boxR08RRR : Box := [(58362461454234633,58951981266903670),(28296951008113761,35371188760142201),(0,7074237752028440),(-24477271140341506,-21757574346970227),(-8994321121534534,-8610882487532389),(-19037877553598949,-16318180760227671),(-10763603109415486,-9186153568958245),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR08RRRL : Box := [(58362461454234633,58951981266903670),(28296951008113761,31834069884127981),(0,7074237752028440),(-24477271140341506,-21757574346970227),(-8994321121534534,-8610882487532389),(-19037877553598949,-16318180760227671),(-10763603109415486,-9186153568958245),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR08RRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 2, 6, 1, 7]⟩,.terminal⟩] .done

theorem geometryR08RRRL : EfficientHigh.check ruleR08RRRL boxR08RRRL = true := by decide +kernel

theorem areaR08RRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RRRL boxR08RRRL).symm.trans geometryR08RRRL) hit

def boxR08RRRR : Box := [(58362461454234633,58951981266903670),(31834069884127981,35371188760142201),(0,7074237752028440),(-24477271140341506,-21757574346970227),(-8994321121534534,-8610882487532389),(-19037877553598949,-16318180760227671),(-10763603109415486,-9186153568958245),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR08RRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 2, 5, 1, 7]⟩,.terminal⟩] .done

theorem geometryR08RRRR : EfficientHigh.check ruleR08RRRR boxR08RRRR = true := by decide +kernel

theorem areaR08RRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RRRR boxR08RRRR).symm.trans geometryR08RRRR) hit

theorem areaR08RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08RRR 1 hit with left | right
  · exact areaR08RRRL p w left
  · exact areaR08RRRR p w right

theorem areaR08RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08RR 4 hit with left | right
  · exact areaR08RRL p w left
  · exact areaR08RRR p w right

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08R 0 hit with left | right
  · exact areaR08RL p w left
  · exact areaR08RR p w right

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08 0 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : stationaryView.lookup (0,4635,4,0) = some boxR08 := by native_decide

def boxR09 : Box := [(56593902016227524,58951981266903670),(21222713256085320,28296951008113761),(3537118876014220,7074237752028440),(-24477271140341506,-21757574346970227),(-7589185788003953,-6458161865649292),(-19037877553598949,-16318180760227671),(-8610882487532389,-6952105143564241),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR09 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 2, 6, 1, 7]⟩,.terminal⟩] .done

theorem geometryR09 : EfficientHigh.check ruleR09 boxR09 = true := by decide +kernel

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09 boxR09).symm.trans geometryR09) hit

theorem source_R09 : stationaryView.lookup (0,4700,1,0) = some boxR09 := by native_decide

def boxR10 : Box := [(58362461454234633,58951981266903670),(24759832132099540,28296951008113761),(3537118876014220,7074237752028440),(-24477271140341506,-21757574346970227),(-6458161865649292,-5381801554707744),(-21757574346970227,-19037877553598949),(-8610882487532389,-6793925033708122),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR10 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 9, 5, 2, 10, 1, 11, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR10 : EfficientHigh.check ruleR10 boxR10 = true := by decide +kernel

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10 boxR10).symm.trans geometryR10) hit

theorem source_R10 : stationaryView.lookup (0,4704,1,0) = some boxR10 := by native_decide

def boxR11 : Box := [(56593902016227524,58951981266903670),(21222713256085320,28296951008113761),(3537118876014220,7074237752028440),(-24477271140341506,-21757574346970227),(-6458161865649292,-4305441243766195),(-19037877553598949,-16318180760227671),(-8610882487532389,-6458161865649292),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR11L : Box := [(56593902016227524,57772941641565597),(21222713256085320,28296951008113761),(3537118876014220,7074237752028440),(-24477271140341506,-21757574346970227),(-6458161865649292,-4305441243766195),(-19037877553598949,-16318180760227671),(-8610882487532389,-6458161865649292),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR11L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR11L : EfficientHigh.check ruleR11L boxR11L = true := by decide +kernel

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11L boxR11L).symm.trans geometryR11L) hit

def boxR11R : Box := [(57772941641565597,58951981266903670),(21222713256085320,28296951008113761),(3537118876014220,7074237752028440),(-24477271140341506,-21757574346970227),(-6458161865649292,-4305441243766195),(-19037877553598949,-16318180760227671),(-8610882487532389,-6458161865649292),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR11R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 9, 2, 6, 1, 7]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR11R : EfficientHigh.check ruleR11R boxR11R = true := by decide +kernel

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11R boxR11R).symm.trans geometryR11R) hit

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11 0 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : stationaryView.lookup (0,4704,2,0) = some boxR11 := by native_decide

def boxR12 : Box := [(56593902016227524,61310060517579817),(0,7074237752028440),(3537118876014220,7074237752028440),(-24477271140341506,-21757574346970227),(-3571286770366408,0),(-19037877553598949,-16318180760227671),(-4305441243766195,-889856522596941),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR12 : FullHigh.Rule := .corner [⟨⟨36028797018964480,[4, 0, 2, 10, 1]⟩,.terminal⟩,⟨⟨36028797018963456,[4, 9, 2, 1, 11]⟩,.terminal⟩] .done

theorem geometryR12 : EfficientHigh.check ruleR12 boxR12 = true := by decide +kernel

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12 boxR12).symm.trans geometryR12) hit

theorem source_R12 : stationaryView.lookup (0,4707,2,0) = some boxR12 := by native_decide

def boxR13 : Box := [(56593902016227524,61310060517579817),(7074237752028440,14148475504056880),(3537118876014220,7074237752028440),(-24477271140341506,-21757574346970227),(-4305441243766195,-890289588737109),(-16318180760227671,-13598483966856393),(-8275896100337287,-4305441243766195),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR13L : Box := [(56593902016227524,58951981266903670),(7074237752028440,14148475504056880),(3537118876014220,7074237752028440),(-24477271140341506,-21757574346970227),(-4305441243766195,-890289588737109),(-16318180760227671,-13598483966856393),(-8275896100337287,-4305441243766195),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR13L : FullHigh.Rule := .corner [⟨⟨36028797018964480,[4, 0, 2, 10, 1]⟩,.terminal⟩,⟨⟨36028797018963456,[4, 9, 2, 1, 11]⟩,.terminal⟩] .done

theorem geometryR13L : EfficientHigh.check ruleR13L boxR13L = true := by decide +kernel

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13L boxR13L).symm.trans geometryR13L) hit

def boxR13R : Box := [(58951981266903670,61310060517579817),(7074237752028440,14148475504056880),(3537118876014220,7074237752028440),(-24477271140341506,-21757574346970227),(-4305441243766195,-890289588737109),(-16318180760227671,-13598483966856393),(-8275896100337287,-4305441243766195),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR13RL : Box := [(58951981266903670,60131020892241743),(7074237752028440,14148475504056880),(3537118876014220,7074237752028440),(-24477271140341506,-21757574346970227),(-4305441243766195,-890289588737109),(-16318180760227671,-13598483966856393),(-8275896100337287,-4305441243766195),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR13RL : FullHigh.Rule := .corner [⟨⟨36028797018964480,[4, 0, 2, 10, 1]⟩,.terminal⟩,⟨⟨36028797018963456,[4, 9, 2, 1, 11]⟩,.terminal⟩] .done

theorem geometryR13RL : EfficientHigh.check ruleR13RL boxR13RL = true := by decide +kernel

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RL boxR13RL).symm.trans geometryR13RL) hit

def boxR13RR : Box := [(60131020892241743,61310060517579817),(7074237752028440,14148475504056880),(3537118876014220,7074237752028440),(-24477271140341506,-21757574346970227),(-4305441243766195,-890289588737109),(-16318180760227671,-13598483966856393),(-8275896100337287,-4305441243766195),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR13RRL : Box := [(60131020892241743,61310060517579817),(7074237752028440,14148475504056880),(3537118876014220,5305678314021330),(-24477271140341506,-21757574346970227),(-4305441243766195,-890289588737109),(-16318180760227671,-13598483966856393),(-8275896100337287,-4305441243766195),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR13RRLL : Box := [(60131020892241743,61310060517579817),(7074237752028440,14148475504056880),(3537118876014220,5305678314021330),(-24477271140341506,-21757574346970227),(-4305441243766195,-890289588737109),(-16318180760227671,-13598483966856393),(-8275896100337287,-6290668672051741),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR13RRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 9, 2, 6, 1]⟩,.terminal⟩] .done

theorem geometryR13RRLL : EfficientHigh.check ruleR13RRLL boxR13RRLL = true := by decide +kernel

theorem areaR13RRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RRLL boxR13RRLL).symm.trans geometryR13RRLL) hit

def boxR13RRLR : Box := [(60131020892241743,61310060517579817),(7074237752028440,14148475504056880),(3537118876014220,5305678314021330),(-24477271140341506,-21757574346970227),(-4305441243766195,-890289588737109),(-16318180760227671,-13598483966856393),(-6290668672051741,-4305441243766195),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR13RRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 9, 2, 6, 10, 1, 7]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR13RRLR : EfficientHigh.check ruleR13RRLR boxR13RRLR = true := by decide +kernel

theorem areaR13RRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RRLR boxR13RRLR).symm.trans geometryR13RRLR) hit

theorem areaR13RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13RRL 6 hit with left | right
  · exact areaR13RRLL p w left
  · exact areaR13RRLR p w right

def boxR13RRR : Box := [(60131020892241743,61310060517579817),(7074237752028440,14148475504056880),(5305678314021330,7074237752028440),(-24477271140341506,-21757574346970227),(-4305441243766195,-890289588737109),(-16318180760227671,-13598483966856393),(-8275896100337287,-4305441243766195),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR13RRR : FullHigh.Rule := .corner [⟨⟨36028797018964480,[4, 0, 2, 10, 1]⟩,.terminal⟩,⟨⟨36028797018963456,[4, 9, 2, 1, 11]⟩,.terminal⟩] .done

theorem geometryR13RRR : EfficientHigh.check ruleR13RRR boxR13RRR = true := by decide +kernel

theorem areaR13RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RRR boxR13RRR).symm.trans geometryR13RRR) hit

theorem areaR13RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13RR 2 hit with left | right
  · exact areaR13RRL p w left
  · exact areaR13RRR p w right

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13R 0 hit with left | right
  · exact areaR13RL p w left
  · exact areaR13RR p w right

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13 0 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : stationaryView.lookup (0,4707,6,0) = some boxR13 := by native_decide

def boxR14 : Box := [(56593902016227524,66026219018932111),(42445426512170641,56593902016227522),(7074237752028440,14148475504056880),(-21757574346970227,-19279900637285868),(-13179269097702386,-12916323731298583),(-21757574346970227,-16318180760227671),(-14273799451556538,-10985213357575371),(-5439393586742557,-2719696793371279),(-8610882487532389,-4305441243766195)]

def ruleR14 : FullHigh.Rule := .corner [⟨⟨40849954643906560,[9, 2, 10, 1, 0]⟩,.terminal⟩,⟨⟨4301773617693952,[4, 9, 2, 10, 1]⟩,.terminal⟩,⟨⟨2310673877955840,[4, 2, 10, 1, 11]⟩,.terminal⟩,⟨⟨24595191898371584,[4, 9, 2, 1, 11]⟩,.terminal⟩] (.branch (2,1) .done (.branch (2,0) .done (.branch (2,3) .done .done)))

theorem geometryR14 : EfficientHigh.check ruleR14 boxR14 = true := by decide +kernel

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14 boxR14).symm.trans geometryR14) hit

theorem source_R14 : stationaryView.lookup (0,5779,5,0) = some boxR14 := by native_decide

def boxR15 : Box := [(56593902016227524,66026219018932111),(14148475504056880,28296951008113761),(7074237752028440,14148475504056880),(-21757574346970227,-10878787173485114),(-12916323731298583,-8610882487532389),(-10878787173485114,-5439393586742557),(-17221764975064777,-8610882487532389),(-5439393586742557,-2719696793371279),(-8610882487532389,-4305441243766195)]

def boxR15L : Box := [(56593902016227524,66026219018932111),(14148475504056880,28296951008113761),(7074237752028440,14148475504056880),(-21757574346970227,-10878787173485114),(-12916323731298583,-8610882487532389),(-10878787173485114,-5439393586742557),(-17221764975064777,-8610882487532389),(-5439393586742557,-2719696793371279),(-8610882487532389,-6458161865649292)]

def ruleR15L : FullHigh.Rule := .corner [⟨⟨22849907156803584,[2, 10, 1, 4, 0, 9]⟩,(.cut 2 5 true (.side 4 true) .terminal .terminal)⟩,⟨⟨1719377947451648,[0, 9, 2, 1, 4]⟩,.terminal⟩,⟨⟨7124076590508032,[0, 9, 2, 10, 1]⟩,.terminal⟩,⟨⟨22131838384674048,[9, 2, 10, 1, 11, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨18232393958490624,[9, 2, 10, 1, 11, 4, 0]⟩,(.cut 0 2 true (.side 2 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR15L : EfficientHigh.check ruleR15L boxR15L = true := by decide +kernel

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15L boxR15L).symm.trans geometryR15L) hit

def boxR15R : Box := [(56593902016227524,66026219018932111),(14148475504056880,28296951008113761),(7074237752028440,14148475504056880),(-21757574346970227,-10878787173485114),(-12916323731298583,-8610882487532389),(-10878787173485114,-5439393586742557),(-17221764975064777,-8610882487532389),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195)]

def boxR15RL : Box := [(56593902016227524,61310060517579817),(14148475504056880,28296951008113761),(7074237752028440,14148475504056880),(-21757574346970227,-10878787173485114),(-12916323731298583,-8610882487532389),(-10878787173485114,-5439393586742557),(-17221764975064777,-8610882487532389),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195)]

def ruleR15RL : FullHigh.Rule := .corner [⟨⟨22849907156803584,[2, 10, 1, 4, 0, 9]⟩,(.cut 2 5 true (.side 4 true) .terminal .terminal)⟩,⟨⟨1719377947451648,[0, 9, 2, 1, 4]⟩,.terminal⟩,⟨⟨7124076590508032,[0, 9, 2, 10, 1]⟩,.terminal⟩,⟨⟨22131838384674048,[9, 2, 10, 1, 11, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨18232393958490624,[9, 2, 10, 1, 11, 4, 0]⟩,(.cut 0 2 true (.side 2 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR15RL : EfficientHigh.check ruleR15RL boxR15RL = true := by decide +kernel

theorem areaR15RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RL boxR15RL).symm.trans geometryR15RL) hit

def boxR15RR : Box := [(61310060517579817,66026219018932111),(14148475504056880,28296951008113761),(7074237752028440,14148475504056880),(-21757574346970227,-10878787173485114),(-12916323731298583,-8610882487532389),(-10878787173485114,-5439393586742557),(-17221764975064777,-8610882487532389),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195)]

def boxR15RRL : Box := [(61310060517579817,66026219018932111),(14148475504056880,28296951008113761),(7074237752028440,14148475504056880),(-21757574346970227,-10878787173485114),(-12916323731298583,-8610882487532389),(-10878787173485114,-5439393586742557),(-17221764975064777,-8610882487532389),(-5439393586742557,-2719696793371279),(-6458161865649292,-5381801554707744)]

def ruleR15RRL : FullHigh.Rule := .corner [⟨⟨22849907156803584,[2, 10, 1, 4, 0, 9]⟩,(.cut 2 5 true (.side 4 true) .terminal .terminal)⟩,⟨⟨1719377947451648,[0, 9, 2, 1, 4]⟩,.terminal⟩,⟨⟨7124076590508032,[0, 9, 2, 10, 1]⟩,.terminal⟩,⟨⟨22131838384674048,[9, 2, 10, 1, 11, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨18232393958490624,[9, 2, 10, 1, 11, 4, 0]⟩,(.cut 0 2 true (.side 2 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR15RRL : EfficientHigh.check ruleR15RRL boxR15RRL = true := by decide +kernel

theorem areaR15RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RRL boxR15RRL).symm.trans geometryR15RRL) hit

def boxR15RRR : Box := [(61310060517579817,66026219018932111),(14148475504056880,28296951008113761),(7074237752028440,14148475504056880),(-21757574346970227,-10878787173485114),(-12916323731298583,-8610882487532389),(-10878787173485114,-5439393586742557),(-17221764975064777,-8610882487532389),(-5439393586742557,-2719696793371279),(-5381801554707744,-4305441243766195)]

def boxR15RRRL : Box := [(61310060517579817,66026219018932111),(14148475504056880,28296951008113761),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(-12916323731298583,-8610882487532389),(-10878787173485114,-5439393586742557),(-17221764975064777,-8610882487532389),(-5439393586742557,-2719696793371279),(-5381801554707744,-4305441243766195)]

def ruleR15RRRL : FullHigh.Rule := .corner [⟨⟨22849907156803584,[2, 10, 1, 4, 0, 9]⟩,(.cut 2 5 true (.side 4 true) .terminal .terminal)⟩,⟨⟨1719377947451648,[0, 9, 2, 1, 4]⟩,.terminal⟩,⟨⟨7124076590508032,[0, 9, 2, 10, 1]⟩,.terminal⟩,⟨⟨22131838384674048,[9, 2, 10, 1, 11, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨18232393958490624,[9, 2, 10, 1, 11, 4, 0]⟩,(.cut 0 2 true (.side 2 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR15RRRL : EfficientHigh.check ruleR15RRRL boxR15RRRL = true := by decide +kernel

theorem areaR15RRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RRRL boxR15RRRL).symm.trans geometryR15RRRL) hit

def boxR15RRRR : Box := [(61310060517579817,66026219018932111),(14148475504056880,28296951008113761),(7074237752028440,14148475504056880),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-10878787173485114,-5439393586742557),(-17221764975064777,-8610882487532389),(-5439393586742557,-2719696793371279),(-5381801554707744,-4305441243766195)]

def boxR15RRRRL : Box := [(61310060517579817,63668139768255964),(14148475504056880,28296951008113761),(7074237752028440,14148475504056880),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-10878787173485114,-5439393586742557),(-17221764975064777,-8610882487532389),(-5439393586742557,-2719696793371279),(-5381801554707744,-4305441243766195)]

def ruleR15RRRRL : FullHigh.Rule := .corner [⟨⟨22849907156803584,[2, 10, 1, 4, 0, 9]⟩,(.cut 2 5 true (.side 4 true) .terminal .terminal)⟩,⟨⟨1719377947451648,[0, 9, 2, 1, 4]⟩,.terminal⟩,⟨⟨7124076590508032,[0, 9, 2, 10, 1]⟩,.terminal⟩,⟨⟨22131838384674048,[9, 2, 10, 1, 11, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨18232393958490624,[9, 2, 10, 1, 11, 4, 0]⟩,(.cut 0 2 true (.side 2 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR15RRRRL : EfficientHigh.check ruleR15RRRRL boxR15RRRRL = true := by decide +kernel

theorem areaR15RRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RRRRL boxR15RRRRL).symm.trans geometryR15RRRRL) hit

def boxR15RRRRR : Box := [(63668139768255964,66026219018932111),(14148475504056880,28296951008113761),(7074237752028440,14148475504056880),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-10878787173485114,-5439393586742557),(-17221764975064777,-8610882487532389),(-5439393586742557,-2719696793371279),(-5381801554707744,-4305441243766195)]

def boxR15RRRRRL : Box := [(63668139768255964,66026219018932111),(14148475504056880,28296951008113761),(7074237752028440,14148475504056880),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-10878787173485114,-5439393586742557),(-17221764975064777,-8610882487532389),(-5439393586742557,-2719696793371279),(-5381801554707744,-4843621399236970)]

def ruleR15RRRRRL : FullHigh.Rule := .corner [⟨⟨22849907156803584,[2, 10, 1, 4, 0, 9]⟩,(.cut 2 5 true (.side 4 true) .terminal .terminal)⟩,⟨⟨1719377947451648,[0, 9, 2, 1, 4]⟩,.terminal⟩,⟨⟨7124076590508032,[0, 9, 2, 10, 1]⟩,.terminal⟩,⟨⟨22131838384674048,[9, 2, 10, 1, 11, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨18232393958490624,[9, 2, 10, 1, 11, 4, 0]⟩,(.cut 0 2 true (.side 2 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR15RRRRRL : EfficientHigh.check ruleR15RRRRRL boxR15RRRRRL = true := by decide +kernel

theorem areaR15RRRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRRRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RRRRRL boxR15RRRRRL).symm.trans geometryR15RRRRRL) hit

def boxR15RRRRRR : Box := [(63668139768255964,66026219018932111),(14148475504056880,28296951008113761),(7074237752028440,14148475504056880),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-10878787173485114,-5439393586742557),(-17221764975064777,-8610882487532389),(-5439393586742557,-2719696793371279),(-4843621399236970,-4305441243766195)]

def boxR15RRRRRRL : Box := [(63668139768255964,66026219018932111),(14148475504056880,28296951008113761),(7074237752028440,10611356628042660),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-10878787173485114,-5439393586742557),(-17221764975064777,-8610882487532389),(-5439393586742557,-2719696793371279),(-4843621399236970,-4305441243766195)]

def ruleR15RRRRRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 10, 1, 4, 0]⟩,.terminal⟩] .done

theorem geometryR15RRRRRRL : EfficientHigh.check ruleR15RRRRRRL boxR15RRRRRRL = true := by decide +kernel

theorem areaR15RRRRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRRRRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RRRRRRL boxR15RRRRRRL).symm.trans geometryR15RRRRRRL) hit

def boxR15RRRRRRR : Box := [(63668139768255964,66026219018932111),(14148475504056880,28296951008113761),(10611356628042660,14148475504056880),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-10878787173485114,-5439393586742557),(-17221764975064777,-8610882487532389),(-5439393586742557,-2719696793371279),(-4843621399236970,-4305441243766195)]

def ruleR15RRRRRRR : FullHigh.Rule := .corner [⟨⟨22849907156803584,[2, 10, 1, 4, 0, 9]⟩,(.cut 2 5 true (.side 4 true) .terminal .terminal)⟩,⟨⟨1719377947451648,[0, 9, 2, 1, 4]⟩,.terminal⟩,⟨⟨7124076590508032,[0, 9, 2, 10, 1]⟩,.terminal⟩,⟨⟨22131838384674048,[9, 2, 10, 1, 11, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨18232393958490624,[9, 2, 10, 1, 11, 4, 0]⟩,(.cut 0 2 true (.side 2 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR15RRRRRRR : EfficientHigh.check ruleR15RRRRRRR boxR15RRRRRRR = true := by decide +kernel

theorem areaR15RRRRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRRRRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RRRRRRR boxR15RRRRRRR).symm.trans geometryR15RRRRRRR) hit

theorem areaR15RRRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRRRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15RRRRRR 2 hit with left | right
  · exact areaR15RRRRRRL p w left
  · exact areaR15RRRRRRR p w right

theorem areaR15RRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15RRRRR 8 hit with left | right
  · exact areaR15RRRRRL p w left
  · exact areaR15RRRRRR p w right

theorem areaR15RRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15RRRR 0 hit with left | right
  · exact areaR15RRRRL p w left
  · exact areaR15RRRRR p w right

theorem areaR15RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15RRR 3 hit with left | right
  · exact areaR15RRRL p w left
  · exact areaR15RRRR p w right

theorem areaR15RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15RR 8 hit with left | right
  · exact areaR15RRL p w left
  · exact areaR15RRR p w right

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15R 0 hit with left | right
  · exact areaR15RL p w left
  · exact areaR15RR p w right

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15 8 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : stationaryView.lookup (0,5782,2,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.LateFirstP0000B001
