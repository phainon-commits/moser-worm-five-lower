import Dec03.DirectRoute
import Coverage.Historical.Snapshots.stationaryView
import Coverage.Historical.Snapshots.tailAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.LateFirstP0783B001
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(0,9432317002704587),(436834181187756186,438602740625763297),(7074237752028440,8842797190035550),(-16318180760227671,-13598483966856393),(10763603109415485,12386550535324214),(-17678029156913310,-16318180760227671),(13609444287197530,15069044353181679),(-6799241983428197,-5439393586742557),(3229080932824645,4305441243766194)]

def boxR00L : Box := [(0,9432317002704587),(436834181187756186,438602740625763297),(7074237752028440,7958517471031995),(-16318180760227671,-13598483966856393),(10763603109415485,12386550535324214),(-17678029156913310,-16318180760227671),(13609444287197530,15069044353181679),(-6799241983428197,-5439393586742557),(3229080932824645,4305441243766194)]

def boxR00LL : Box := [(0,9432317002704587),(436834181187756186,438602740625763297),(7074237752028440,7958517471031995),(-16318180760227671,-13598483966856393),(10763603109415485,12386550535324214),(-17678029156913310,-16318180760227671),(13609444287197530,15069044353181679),(-6799241983428197,-5439393586742557),(3229080932824645,3767261088295419)]

def boxR00LLL : Box := [(0,9432317002704587),(436834181187756186,437718460906759741),(7074237752028440,7958517471031995),(-16318180760227671,-13598483966856393),(10763603109415485,12386550535324214),(-17678029156913310,-16318180760227671),(13609444287197530,15069044353181679),(-6799241983428197,-5439393586742557),(3229080932824645,3767261088295419)]

def ruleR00LLL : FullHigh.Rule := .corner [⟨⟨18271876029923328,[8, 9, 0, 6, 1, 11]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨53785718008004608,[8, 9, 6, 10, 1, 11]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR00LLL : EfficientHigh.check ruleR00LLL boxR00LLL = true := by decide +kernel

theorem areaR00LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LLL boxR00LLL).symm.trans geometryR00LLL) hit

def boxR00LLR : Box := [(0,9432317002704587),(437718460906759741,438602740625763297),(7074237752028440,7958517471031995),(-16318180760227671,-13598483966856393),(10763603109415485,12386550535324214),(-17678029156913310,-16318180760227671),(13609444287197530,15069044353181679),(-6799241983428197,-5439393586742557),(3229080932824645,3767261088295419)]

def boxR00LLRL : Box := [(0,4716158501352293),(437718460906759741,438602740625763297),(7074237752028440,7958517471031995),(-16318180760227671,-13598483966856393),(10763603109415485,12386550535324214),(-17678029156913310,-16318180760227671),(13609444287197530,15069044353181679),(-6799241983428197,-5439393586742557),(3229080932824645,3767261088295419)]

def ruleR00LLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 0, 6, 1, 11, 4, 8]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR00LLRL : EfficientHigh.check ruleR00LLRL boxR00LLRL = true := by decide +kernel

theorem areaR00LLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LLRL boxR00LLRL).symm.trans geometryR00LLRL) hit

def boxR00LLRR : Box := [(4716158501352293,9432317002704587),(437718460906759741,438602740625763297),(7074237752028440,7958517471031995),(-16318180760227671,-13598483966856393),(10763603109415485,12386550535324214),(-17678029156913310,-16318180760227671),(13609444287197530,15069044353181679),(-6799241983428197,-5439393586742557),(3229080932824645,3767261088295419)]

def ruleR00LLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 0, 2, 6, 1, 11, 4, 8]⟩,(.cut 2 6 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR00LLRR : EfficientHigh.check ruleR00LLRR boxR00LLRR = true := by decide +kernel

theorem areaR00LLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LLRR boxR00LLRR).symm.trans geometryR00LLRR) hit

theorem areaR00LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00LLR 0 hit with left | right
  · exact areaR00LLRL p w left
  · exact areaR00LLRR p w right

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00LL 1 hit with left | right
  · exact areaR00LLL p w left
  · exact areaR00LLR p w right

def boxR00LR : Box := [(0,9432317002704587),(436834181187756186,438602740625763297),(7074237752028440,7958517471031995),(-16318180760227671,-13598483966856393),(10763603109415485,12386550535324214),(-17678029156913310,-16318180760227671),(13609444287197530,15069044353181679),(-6799241983428197,-5439393586742557),(3767261088295419,4305441243766194)]

def ruleR00LR : FullHigh.Rule := .corner [⟨⟨18271876029923328,[8, 9, 0, 6, 1, 11]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨53785718008004608,[8, 9, 6, 10, 1, 11]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR00LR : EfficientHigh.check ruleR00LR boxR00LR = true := by decide +kernel

theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LR boxR00LR).symm.trans geometryR00LR) hit

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 8 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right

def boxR00R : Box := [(0,9432317002704587),(436834181187756186,438602740625763297),(7958517471031995,8842797190035550),(-16318180760227671,-13598483966856393),(10763603109415485,12386550535324214),(-17678029156913310,-16318180760227671),(13609444287197530,15069044353181679),(-6799241983428197,-5439393586742557),(3229080932824645,4305441243766194)]

def ruleR00R : FullHigh.Rule := .corner [⟨⟨18271876029923328,[8, 9, 0, 6, 1, 11]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨53785718008004608,[8, 9, 6, 10, 1, 11]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR00R : EfficientHigh.check ruleR00R boxR00R = true := by decide +kernel

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00R boxR00R).symm.trans geometryR00R) hit

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00 2 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : stationaryView.lookup (783,689,11,0) = some boxR00 := by native_decide

def boxR01 : Box := [(0,9432317002704587),(436834181187756186,438602740625763297),(7074237752028440,8842797190035550),(-16318180760227671,-13598483966856393),(9241433272800382,10763603109415485),(-17678029156913310,-16318180760227671),(15069044353181679,16150236125803472),(-6799241983428197,-5439393586742557),(3229080932824645,4305441243766194)]

def ruleR01 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 1, 11, 7, 4, 8]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR01 : EfficientHigh.check ruleR01 boxR01 = true := by decide +kernel

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01 boxR01).symm.trans geometryR01) hit

theorem source_R01 : stationaryView.lookup (783,689,12,0) = some boxR01 := by native_decide

def boxR02 : Box := [(0,2358079250676146),(436834181187756186,438602740625763297),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(7534522176590839,8610882487532388),(-21757574346970227,-19037877553598949),(12916323731298582,14454004685606290),(-2719696793371279,0),(0,2897899186594747)]

def ruleR02 : FullHigh.Rule := .corner [⟨⟨53835683377840128,[6, 1, 7, 4, 8, 0, 2]⟩,(.cut 2 5 true (.side 4 true) .terminal .terminal)⟩,⟨⟨1510419297622272,[2, 6, 1, 4, 8]⟩,.terminal⟩,⟨⟨13616130720663296,[2, 6, 1, 8]⟩,.terminal⟩,⟨⟨3095360641802240,[2, 3, 1, 4, 8]⟩,.terminal⟩] .done

theorem geometryR02 : EfficientHigh.check ruleR02 boxR02 = true := by decide +kernel

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02 boxR02).symm.trans geometryR02) hit

theorem source_R02 : stationaryView.lookup (783,1529,3,0) = some boxR02 := by native_decide

def boxR03 : Box := [(0,2358079250676146),(436834181187756186,438602740625763297),(0,7074237752028440),(-19037877553598949,-16318180760227671),(7534522176590839,8610882487532388),(-21696025632446790,-19037877553598949),(12916323731298582,13978317919716790),(-2719696793371279,0),(4305441243766194,5755904406826334)]

def ruleR03 : FullHigh.Rule := .corner [⟨⟨53835683377840128,[6, 1, 7, 4, 8, 0, 2]⟩,(.cut 2 5 true (.side 4 true) .terminal .terminal)⟩,⟨⟨1510419297622272,[2, 6, 1, 4, 8]⟩,.terminal⟩,⟨⟨13616130720663296,[2, 6, 1, 8]⟩,.terminal⟩,⟨⟨3095360641802240,[2, 3, 1, 4, 8]⟩,.terminal⟩] .done

theorem geometryR03 : EfficientHigh.check ruleR03 boxR03 = true := by decide +kernel

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03 boxR03).symm.trans geometryR03) hit

theorem source_R03 : stationaryView.lookup (783,1529,7,0) = some boxR03 := by native_decide

def boxR04 : Box := [(0,2358079250676146),(436834181187756186,438602740625763297),(0,7074237752028440),(-19717801751941769,-19037877553598949),(7534522176590839,8610882487532388),(-13598483966856393,-10878787173485114),(9263127652637381,10763603109415485),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR04L : Box := [(0,2358079250676146),(436834181187756186,438602740625763297),(0,7074237752028440),(-19717801751941769,-19377839652770359),(7534522176590839,8610882487532388),(-13598483966856393,-10878787173485114),(9263127652637381,10763603109415485),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR04L : FullHigh.Rule := .corner [⟨⟨9384126489216256,[2, 6, 1, 8]⟩,.terminal⟩,⟨⟨45359097311523072,[2, 6, 1, 7, 8]⟩,.terminal⟩,⟨⟨17314370237188608,[2, 6, 1, 4, 8]⟩,.terminal⟩] .done

theorem geometryR04L : EfficientHigh.check ruleR04L boxR04L = true := by decide +kernel

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04L boxR04L).symm.trans geometryR04L) hit

def boxR04R : Box := [(0,2358079250676146),(436834181187756186,438602740625763297),(0,7074237752028440),(-19377839652770359,-19037877553598949),(7534522176590839,8610882487532388),(-13598483966856393,-10878787173485114),(9263127652637381,10763603109415485),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR04R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 6, 10, 1, 11, 7, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR04R : EfficientHigh.check ruleR04R boxR04R = true := by decide +kernel

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04R boxR04R).symm.trans geometryR04R) hit

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04 3 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : stationaryView.lookup (783,1533,3,0) = some boxR04 := by native_decide

def boxR05 : Box := [(4716158501352293,9432317002704587),(436834181187756186,438602740625763297),(5305678314021330,7074237752028440),(-21757574346970227,-20397725950284588),(10763603109415485,12156941894226118),(-16318180760227671,-13598483966856393),(12916323731298582,14611828830947862),(-5439393586742557,-2719696793371279),(1614540466412322,2152720621883097)]

def ruleR05 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 6, 10, 1, 7, 8, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR05 : EfficientHigh.check ruleR05 boxR05 = true := by decide +kernel

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05 boxR05).symm.trans geometryR05) hit

theorem source_R05 : stationaryView.lookup (783,1601,3,0) = some boxR05 := by native_decide

def boxR06 : Box := [(0,4716158501352293),(436834181187756186,438602740625763297),(7074237752028440,8842797190035550),(-20397725950284588,-19037877553598949),(10763603109415485,12916323731298582),(-19037877553598949,-16318180760227671),(15069044353181679,16063156685136457),(-5439393586742557,-4079545190056918),(3229080932824645,3767261088295419)]

def ruleR06 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[8, 9, 6, 10, 1, 11]⟩,.terminal⟩] .done

theorem geometryR06 : EfficientHigh.check ruleR06 boxR06 = true := by decide +kernel

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06 boxR06).symm.trans geometryR06) hit

theorem source_R06 : stationaryView.lookup (783,1626,7,0) = some boxR06 := by native_decide

def boxR07 : Box := [(4716158501352293,9432317002704587),(433297062311741966,435065621749749076),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(8610882487532388,10763603109415485),(-13598483966856393,-10878787173485114),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR07L : Box := [(4716158501352293,9432317002704587),(433297062311741966,435065621749749076),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(8610882487532388,10763603109415485),(-13598483966856393,-10878787173485114),(10763603109415485,11839963420357033),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR07L : FullHigh.Rule := .corner [⟨⟨17548616795704320,[0, 2, 6, 1, 4, 8]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨8926832625506048,[0, 2, 6, 1, 8]⟩,.terminal⟩,⟨⟨15526648609084416,[0, 2, 6, 1, 4]⟩,.terminal⟩,⟨⟨30055496007633152,[0, 2, 6, 1, 7, 8]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR07L : EfficientHigh.check ruleR07L boxR07L = true := by decide +kernel

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07L boxR07L).symm.trans geometryR07L) hit

def boxR07R : Box := [(4716158501352293,9432317002704587),(433297062311741966,435065621749749076),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(8610882487532388,10763603109415485),(-13598483966856393,-10878787173485114),(11839963420357033,12916323731298582),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR07RL : Box := [(4716158501352293,7074237752028440),(433297062311741966,435065621749749076),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(8610882487532388,10763603109415485),(-13598483966856393,-10878787173485114),(11839963420357033,12916323731298582),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR07RLL : Box := [(4716158501352293,7074237752028440),(433297062311741966,435065621749749076),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(8610882487532388,10763603109415485),(-13598483966856393,-10878787173485114),(11839963420357033,12378143575827807),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR07RLL : FullHigh.Rule := .corner [⟨⟨17548616795704320,[0, 2, 6, 1, 4, 8]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨8926832625506048,[0, 2, 6, 1, 8]⟩,.terminal⟩,⟨⟨15526648609084416,[0, 2, 6, 1, 4]⟩,.terminal⟩,⟨⟨30055496007633152,[0, 2, 6, 1, 7, 8]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR07RLL : EfficientHigh.check ruleR07RLL boxR07RLL = true := by decide +kernel

theorem areaR07RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RLL boxR07RLL).symm.trans geometryR07RLL) hit

def boxR07RLR : Box := [(4716158501352293,7074237752028440),(433297062311741966,435065621749749076),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(8610882487532388,10763603109415485),(-13598483966856393,-10878787173485114),(12378143575827807,12916323731298582),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR07RLRL : Box := [(4716158501352293,7074237752028440),(433297062311741966,435065621749749076),(7074237752028440,10611356628042660),(-16318180760227671,-13598483966856393),(8610882487532388,10763603109415485),(-13598483966856393,-10878787173485114),(12378143575827807,12916323731298582),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR07RLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 10, 1, 7, 8]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR07RLRL : EfficientHigh.check ruleR07RLRL boxR07RLRL = true := by decide +kernel

theorem areaR07RLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RLRL boxR07RLRL).symm.trans geometryR07RLRL) hit

def boxR07RLRR : Box := [(4716158501352293,7074237752028440),(433297062311741966,435065621749749076),(10611356628042660,14148475504056880),(-16318180760227671,-13598483966856393),(8610882487532388,10763603109415485),(-13598483966856393,-10878787173485114),(12378143575827807,12916323731298582),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR07RLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 1, 11, 8]⟩,.terminal⟩] .done

theorem geometryR07RLRR : EfficientHigh.check ruleR07RLRR boxR07RLRR = true := by decide +kernel

theorem areaR07RLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RLRR boxR07RLRR).symm.trans geometryR07RLRR) hit

theorem areaR07RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR07RLR 2 hit with left | right
  · exact areaR07RLRL p w left
  · exact areaR07RLRR p w right

theorem areaR07RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR07RL 6 hit with left | right
  · exact areaR07RLL p w left
  · exact areaR07RLR p w right

def boxR07RR : Box := [(7074237752028440,9432317002704587),(433297062311741966,435065621749749076),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(8610882487532388,10763603109415485),(-13598483966856393,-10878787173485114),(11839963420357033,12916323731298582),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR07RR : FullHigh.Rule := .corner [⟨⟨17548616795704320,[0, 2, 6, 1, 4, 8]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨8926832625506048,[0, 2, 6, 1, 8]⟩,.terminal⟩,⟨⟨15526648609084416,[0, 2, 6, 1, 4]⟩,.terminal⟩,⟨⟨30055496007633152,[0, 2, 6, 1, 7, 8]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR07 6 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : stationaryView.lookup (783,1672,4,0) = some boxR07 := by native_decide

def boxR08 : Box := [(0,1179039625338073),(432412782592738411,433297062311741966),(3537118876014220,7074237752028440),(-16318180760227671,-14958332363542032),(9149062643003162,9687242798473936),(-14958332363542032,-13598483966856393),(12916323731298582,14924408188700930),(-5439393586742557,-2719696793371279),(859778241693629,2152720621883097)]

def boxR08L : Box := [(0,1179039625338073),(432412782592738411,433297062311741966),(3537118876014220,7074237752028440),(-16318180760227671,-14958332363542032),(9149062643003162,9418152720738549),(-14958332363542032,-13598483966856393),(12916323731298582,14924408188700930),(-5439393586742557,-2719696793371279),(859778241693629,2152720621883097)]

def ruleR08L : FullHigh.Rule := .corner [⟨⟨67565710623839744,[0, 2, 6, 1, 8]⟩,.terminal⟩,⟨⟨3943403068254976,[0, 2, 6, 1, 4, 8]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨548480345833216,[0, 2, 6, 1, 7, 8]⟩,.terminal⟩] .done

theorem geometryR08L : EfficientHigh.check ruleR08L boxR08L = true := by decide +kernel

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08L boxR08L).symm.trans geometryR08L) hit

def boxR08R : Box := [(0,1179039625338073),(432412782592738411,433297062311741966),(3537118876014220,7074237752028440),(-16318180760227671,-14958332363542032),(9418152720738549,9687242798473936),(-14958332363542032,-13598483966856393),(12916323731298582,14924408188700930),(-5439393586742557,-2719696793371279),(859778241693629,2152720621883097)]

def boxR08RL : Box := [(0,1179039625338073),(432412782592738411,432854922452240188),(3537118876014220,7074237752028440),(-16318180760227671,-14958332363542032),(9418152720738549,9687242798473936),(-14958332363542032,-13598483966856393),(12916323731298582,14924408188700930),(-5439393586742557,-2719696793371279),(859778241693629,2152720621883097)]

def ruleR08RL : FullHigh.Rule := .corner [⟨⟨67565710623839744,[0, 2, 6, 1, 8]⟩,.terminal⟩,⟨⟨3943403068254976,[0, 2, 6, 1, 4, 8]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨548480345833216,[0, 2, 6, 1, 7, 8]⟩,.terminal⟩] .done

theorem geometryR08RL : EfficientHigh.check ruleR08RL boxR08RL = true := by decide +kernel

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RL boxR08RL).symm.trans geometryR08RL) hit

def boxR08RR : Box := [(0,1179039625338073),(432854922452240188,433297062311741966),(3537118876014220,7074237752028440),(-16318180760227671,-14958332363542032),(9418152720738549,9687242798473936),(-14958332363542032,-13598483966856393),(12916323731298582,14924408188700930),(-5439393586742557,-2719696793371279),(859778241693629,2152720621883097)]

def boxR08RRL : Box := [(0,589519812669036),(432854922452240188,433297062311741966),(3537118876014220,7074237752028440),(-16318180760227671,-14958332363542032),(9418152720738549,9687242798473936),(-14958332363542032,-13598483966856393),(12916323731298582,14924408188700930),(-5439393586742557,-2719696793371279),(859778241693629,2152720621883097)]

def boxR08RRLL : Box := [(0,589519812669036),(432854922452240188,433297062311741966),(3537118876014220,7074237752028440),(-16318180760227671,-14958332363542032),(9418152720738549,9687242798473936),(-14958332363542032,-13598483966856393),(12916323731298582,14924408188700930),(-5439393586742557,-4079545190056918),(859778241693629,2152720621883097)]

def boxR08RRLLL : Box := [(0,589519812669036),(432854922452240188,433297062311741966),(3537118876014220,7074237752028440),(-16318180760227671,-14958332363542032),(9418152720738549,9552697759606242),(-14958332363542032,-13598483966856393),(12916323731298582,14924408188700930),(-5439393586742557,-4079545190056918),(859778241693629,2152720621883097)]

def ruleR08RRLLL : FullHigh.Rule := .corner [⟨⟨67565710623839744,[0, 2, 6, 1, 8]⟩,.terminal⟩,⟨⟨3943403068254976,[0, 2, 6, 1, 4, 8]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨548480345833216,[0, 2, 6, 1, 7, 8]⟩,.terminal⟩] .done

theorem geometryR08RRLLL : EfficientHigh.check ruleR08RRLLL boxR08RRLLL = true := by decide +kernel

theorem areaR08RRLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RRLLL boxR08RRLLL).symm.trans geometryR08RRLLL) hit

def boxR08RRLLR : Box := [(0,589519812669036),(432854922452240188,433297062311741966),(3537118876014220,7074237752028440),(-16318180760227671,-14958332363542032),(9552697759606242,9687242798473936),(-14958332363542032,-13598483966856393),(12916323731298582,14924408188700930),(-5439393586742557,-4079545190056918),(859778241693629,2152720621883097)]

def boxR08RRLLRL : Box := [(0,294759906334518),(432854922452240188,433297062311741966),(3537118876014220,7074237752028440),(-16318180760227671,-14958332363542032),(9552697759606242,9687242798473936),(-14958332363542032,-13598483966856393),(12916323731298582,14924408188700930),(-5439393586742557,-4079545190056918),(859778241693629,2152720621883097)]

def boxR08RRLLRLL : Box := [(0,294759906334518),(432854922452240188,433297062311741966),(3537118876014220,7074237752028440),(-16318180760227671,-14958332363542032),(9552697759606242,9687242798473936),(-14958332363542032,-13598483966856393),(12916323731298582,13920365959999756),(-5439393586742557,-4079545190056918),(859778241693629,2152720621883097)]

def ruleR08RRLLRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 10, 1, 4, 8, 0]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR08RRLLRLL : EfficientHigh.check ruleR08RRLLRLL boxR08RRLLRLL = true := by decide +kernel

theorem areaR08RRLLRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRLLRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RRLLRLL boxR08RRLLRLL).symm.trans geometryR08RRLLRLL) hit

def boxR08RRLLRLR : Box := [(0,294759906334518),(432854922452240188,433297062311741966),(3537118876014220,7074237752028440),(-16318180760227671,-14958332363542032),(9552697759606242,9687242798473936),(-14958332363542032,-13598483966856393),(13920365959999756,14924408188700930),(-5439393586742557,-4079545190056918),(859778241693629,2152720621883097)]

def ruleR08RRLLRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 10, 1, 7, 8, 0]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR08RRLLRLR : EfficientHigh.check ruleR08RRLLRLR boxR08RRLLRLR = true := by decide +kernel

theorem areaR08RRLLRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRLLRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RRLLRLR boxR08RRLLRLR).symm.trans geometryR08RRLLRLR) hit

theorem areaR08RRLLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRLLRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08RRLLRL 6 hit with left | right
  · exact areaR08RRLLRLL p w left
  · exact areaR08RRLLRLR p w right

def boxR08RRLLRR : Box := [(294759906334518,589519812669036),(432854922452240188,433297062311741966),(3537118876014220,7074237752028440),(-16318180760227671,-14958332363542032),(9552697759606242,9687242798473936),(-14958332363542032,-13598483966856393),(12916323731298582,14924408188700930),(-5439393586742557,-4079545190056918),(859778241693629,2152720621883097)]

def ruleR08RRLLRR : FullHigh.Rule := .corner [⟨⟨67565710623839744,[0, 2, 6, 1, 8]⟩,.terminal⟩,⟨⟨3943403068254976,[0, 2, 6, 1, 4, 8]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨548480345833216,[0, 2, 6, 1, 7, 8]⟩,.terminal⟩] .done

theorem geometryR08RRLLRR : EfficientHigh.check ruleR08RRLLRR boxR08RRLLRR = true := by decide +kernel

theorem areaR08RRLLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRLLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RRLLRR boxR08RRLLRR).symm.trans geometryR08RRLLRR) hit

theorem areaR08RRLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRLLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08RRLLR 0 hit with left | right
  · exact areaR08RRLLRL p w left
  · exact areaR08RRLLRR p w right

theorem areaR08RRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08RRLL 4 hit with left | right
  · exact areaR08RRLLL p w left
  · exact areaR08RRLLR p w right

def boxR08RRLR : Box := [(0,589519812669036),(432854922452240188,433297062311741966),(3537118876014220,7074237752028440),(-16318180760227671,-14958332363542032),(9418152720738549,9687242798473936),(-14958332363542032,-13598483966856393),(12916323731298582,14924408188700930),(-4079545190056918,-2719696793371279),(859778241693629,2152720621883097)]

def boxR08RRLRL : Box := [(0,589519812669036),(432854922452240188,433297062311741966),(3537118876014220,7074237752028440),(-16318180760227671,-14958332363542032),(9418152720738549,9552697759606242),(-14958332363542032,-13598483966856393),(12916323731298582,14924408188700930),(-4079545190056918,-2719696793371279),(859778241693629,2152720621883097)]

def ruleR08RRLRL : FullHigh.Rule := .corner [⟨⟨67565710623839744,[0, 2, 6, 1, 8]⟩,.terminal⟩,⟨⟨3943403068254976,[0, 2, 6, 1, 4, 8]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨548480345833216,[0, 2, 6, 1, 7, 8]⟩,.terminal⟩] .done

theorem geometryR08RRLRL : EfficientHigh.check ruleR08RRLRL boxR08RRLRL = true := by decide +kernel

theorem areaR08RRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RRLRL boxR08RRLRL).symm.trans geometryR08RRLRL) hit

def boxR08RRLRR : Box := [(0,589519812669036),(432854922452240188,433297062311741966),(3537118876014220,7074237752028440),(-16318180760227671,-14958332363542032),(9552697759606242,9687242798473936),(-14958332363542032,-13598483966856393),(12916323731298582,14924408188700930),(-4079545190056918,-2719696793371279),(859778241693629,2152720621883097)]

def boxR08RRLRRL : Box := [(0,294759906334518),(432854922452240188,433297062311741966),(3537118876014220,7074237752028440),(-16318180760227671,-14958332363542032),(9552697759606242,9687242798473936),(-14958332363542032,-13598483966856393),(12916323731298582,14924408188700930),(-4079545190056918,-2719696793371279),(859778241693629,2152720621883097)]

def boxR08RRLRRLL : Box := [(0,294759906334518),(432854922452240188,433297062311741966),(3537118876014220,7074237752028440),(-16318180760227671,-14958332363542032),(9552697759606242,9687242798473936),(-14958332363542032,-13598483966856393),(12916323731298582,13920365959999756),(-4079545190056918,-2719696793371279),(859778241693629,2152720621883097)]

def ruleR08RRLRRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 10, 1, 4, 8]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR08RRLRRLL : EfficientHigh.check ruleR08RRLRRLL boxR08RRLRRLL = true := by decide +kernel

theorem areaR08RRLRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRLRRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RRLRRLL boxR08RRLRRLL).symm.trans geometryR08RRLRRLL) hit

def boxR08RRLRRLR : Box := [(0,294759906334518),(432854922452240188,433297062311741966),(3537118876014220,7074237752028440),(-16318180760227671,-14958332363542032),(9552697759606242,9687242798473936),(-14958332363542032,-13598483966856393),(13920365959999756,14924408188700930),(-4079545190056918,-2719696793371279),(859778241693629,2152720621883097)]

def ruleR08RRLRRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 10, 1, 7, 8]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR08RRLRRLR : EfficientHigh.check ruleR08RRLRRLR boxR08RRLRRLR = true := by decide +kernel

theorem areaR08RRLRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRLRRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RRLRRLR boxR08RRLRRLR).symm.trans geometryR08RRLRRLR) hit

theorem areaR08RRLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRLRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08RRLRRL 6 hit with left | right
  · exact areaR08RRLRRLL p w left
  · exact areaR08RRLRRLR p w right

def boxR08RRLRRR : Box := [(294759906334518,589519812669036),(432854922452240188,433297062311741966),(3537118876014220,7074237752028440),(-16318180760227671,-14958332363542032),(9552697759606242,9687242798473936),(-14958332363542032,-13598483966856393),(12916323731298582,14924408188700930),(-4079545190056918,-2719696793371279),(859778241693629,2152720621883097)]

def ruleR08RRLRRR : FullHigh.Rule := .corner [⟨⟨67565710623839744,[0, 2, 6, 1, 8]⟩,.terminal⟩,⟨⟨3943403068254976,[0, 2, 6, 1, 4, 8]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨548480345833216,[0, 2, 6, 1, 7, 8]⟩,.terminal⟩] .done

theorem geometryR08RRLRRR : EfficientHigh.check ruleR08RRLRRR boxR08RRLRRR = true := by decide +kernel

theorem areaR08RRLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRLRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RRLRRR boxR08RRLRRR).symm.trans geometryR08RRLRRR) hit

theorem areaR08RRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08RRLRR 0 hit with left | right
  · exact areaR08RRLRRL p w left
  · exact areaR08RRLRRR p w right

theorem areaR08RRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08RRLR 4 hit with left | right
  · exact areaR08RRLRL p w left
  · exact areaR08RRLRR p w right

theorem areaR08RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08RRL 7 hit with left | right
  · exact areaR08RRLL p w left
  · exact areaR08RRLR p w right

def boxR08RRR : Box := [(589519812669036,1179039625338073),(432854922452240188,433297062311741966),(3537118876014220,7074237752028440),(-16318180760227671,-14958332363542032),(9418152720738549,9687242798473936),(-14958332363542032,-13598483966856393),(12916323731298582,14924408188700930),(-5439393586742557,-2719696793371279),(859778241693629,2152720621883097)]

def ruleR08RRR : FullHigh.Rule := .corner [⟨⟨67565710623839744,[0, 2, 6, 1, 8]⟩,.terminal⟩,⟨⟨3943403068254976,[0, 2, 6, 1, 4, 8]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨548480345833216,[0, 2, 6, 1, 7, 8]⟩,.terminal⟩] .done

theorem geometryR08RRR : EfficientHigh.check ruleR08RRR boxR08RRR = true := by decide +kernel

theorem areaR08RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RRR boxR08RRR).symm.trans geometryR08RRR) hit

theorem areaR08RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08RR 0 hit with left | right
  · exact areaR08RRL p w left
  · exact areaR08RRR p w right

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08R 1 hit with left | right
  · exact areaR08RL p w left
  · exact areaR08RR p w right

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08 4 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : stationaryView.lookup (783,1695,0,0) = some boxR08 := by native_decide

def boxR09 : Box := [(0,2358079250676146),(431528502873734856,433297062311741966),(3537118876014220,7074237752028440),(-14958332363542032,-13598483966856393),(8610882487532388,9687242798473936),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(697152898861310,2152720621883097)]

def ruleR09 : FullHigh.Rule := .corner [⟨⟨21933177391887360,[0, 2, 6, 1, 8]⟩,.terminal⟩,⟨⟨17005983084307712,[0, 2, 6, 1, 4, 8]⟩,.terminal⟩,⟨⟨33118433561732864,[0, 2, 10, 1, 4, 8]⟩,.terminal⟩] .done

theorem geometryR09 : EfficientHigh.check ruleR09 boxR09 = true := by decide +kernel

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09 boxR09).symm.trans geometryR09) hit

theorem source_R09 : stationaryView.lookup (783,1695,1,0) = some boxR09 := by native_decide

def boxR10 : Box := [(0,2358079250676146),(431528502873734856,433297062311741966),(3537118876014220,7074237752028440),(-16318180760227671,-13598483966856393),(8610882487532388,9687242798473936),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-2719696793371279,-1359848396685640),(100420183627196,2152720621883097)]

def boxR10L : Box := [(0,2358079250676146),(431528502873734856,433297062311741966),(3537118876014220,7074237752028440),(-16318180760227671,-13598483966856393),(8610882487532388,9149062643003162),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-2719696793371279,-1359848396685640),(100420183627196,2152720621883097)]

def ruleR10L : FullHigh.Rule := .corner [⟨⟨67565710623839744,[0, 2, 6, 1, 8]⟩,.terminal⟩,⟨⟨3943403068254976,[0, 2, 6, 1, 4, 8]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨548480345833216,[0, 2, 6, 1, 7, 8]⟩,.terminal⟩] .done

theorem geometryR10L : EfficientHigh.check ruleR10L boxR10L = true := by decide +kernel

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10L boxR10L).symm.trans geometryR10L) hit

def boxR10R : Box := [(0,2358079250676146),(431528502873734856,433297062311741966),(3537118876014220,7074237752028440),(-16318180760227671,-13598483966856393),(9149062643003162,9687242798473936),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-2719696793371279,-1359848396685640),(100420183627196,2152720621883097)]

def boxR10RL : Box := [(0,2358079250676146),(431528502873734856,432412782592738411),(3537118876014220,7074237752028440),(-16318180760227671,-13598483966856393),(9149062643003162,9687242798473936),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-2719696793371279,-1359848396685640),(100420183627196,2152720621883097)]

def ruleR10RL : FullHigh.Rule := .corner [⟨⟨67565710623839744,[0, 2, 6, 1, 8]⟩,.terminal⟩,⟨⟨3943403068254976,[0, 2, 6, 1, 4, 8]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨548480345833216,[0, 2, 6, 1, 7, 8]⟩,.terminal⟩] .done

theorem geometryR10RL : EfficientHigh.check ruleR10RL boxR10RL = true := by decide +kernel

theorem areaR10RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RL boxR10RL).symm.trans geometryR10RL) hit

def boxR10RR : Box := [(0,2358079250676146),(432412782592738411,433297062311741966),(3537118876014220,7074237752028440),(-16318180760227671,-13598483966856393),(9149062643003162,9687242798473936),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-2719696793371279,-1359848396685640),(100420183627196,2152720621883097)]

def boxR10RRL : Box := [(0,1179039625338073),(432412782592738411,433297062311741966),(3537118876014220,7074237752028440),(-16318180760227671,-13598483966856393),(9149062643003162,9687242798473936),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-2719696793371279,-1359848396685640),(100420183627196,2152720621883097)]

def boxR10RRLL : Box := [(0,1179039625338073),(432412782592738411,433297062311741966),(3537118876014220,7074237752028440),(-16318180760227671,-14958332363542032),(9149062643003162,9687242798473936),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-2719696793371279,-1359848396685640),(100420183627196,2152720621883097)]

def boxR10RRLLL : Box := [(0,1179039625338073),(432412782592738411,433297062311741966),(3537118876014220,7074237752028440),(-16318180760227671,-14958332363542032),(9149062643003162,9418152720738549),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-2719696793371279,-1359848396685640),(100420183627196,2152720621883097)]

def ruleR10RRLLL : FullHigh.Rule := .corner [⟨⟨67565710623839744,[0, 2, 6, 1, 8]⟩,.terminal⟩,⟨⟨3943403068254976,[0, 2, 6, 1, 4, 8]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨548480345833216,[0, 2, 6, 1, 7, 8]⟩,.terminal⟩] .done

theorem geometryR10RRLLL : EfficientHigh.check ruleR10RRLLL boxR10RRLLL = true := by decide +kernel

theorem areaR10RRLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RRLLL boxR10RRLLL).symm.trans geometryR10RRLLL) hit

def boxR10RRLLR : Box := [(0,1179039625338073),(432412782592738411,433297062311741966),(3537118876014220,7074237752028440),(-16318180760227671,-14958332363542032),(9418152720738549,9687242798473936),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-2719696793371279,-1359848396685640),(100420183627196,2152720621883097)]

def boxR10RRLLRL : Box := [(0,1179039625338073),(432412782592738411,432854922452240188),(3537118876014220,7074237752028440),(-16318180760227671,-14958332363542032),(9418152720738549,9687242798473936),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-2719696793371279,-1359848396685640),(100420183627196,2152720621883097)]

def ruleR10RRLLRL : FullHigh.Rule := .corner [⟨⟨67565710623839744,[0, 2, 6, 1, 8]⟩,.terminal⟩,⟨⟨3943403068254976,[0, 2, 6, 1, 4, 8]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨548480345833216,[0, 2, 6, 1, 7, 8]⟩,.terminal⟩] .done

theorem geometryR10RRLLRL : EfficientHigh.check ruleR10RRLLRL boxR10RRLLRL = true := by decide +kernel

theorem areaR10RRLLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRLLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RRLLRL boxR10RRLLRL).symm.trans geometryR10RRLLRL) hit

def boxR10RRLLRR : Box := [(0,1179039625338073),(432854922452240188,433297062311741966),(3537118876014220,7074237752028440),(-16318180760227671,-14958332363542032),(9418152720738549,9687242798473936),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-2719696793371279,-1359848396685640),(100420183627196,2152720621883097)]

def boxR10RRLLRRL : Box := [(0,589519812669036),(432854922452240188,433297062311741966),(3537118876014220,7074237752028440),(-16318180760227671,-14958332363542032),(9418152720738549,9687242798473936),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-2719696793371279,-1359848396685640),(100420183627196,2152720621883097)]

def boxR10RRLLRRLL : Box := [(0,589519812669036),(432854922452240188,433297062311741966),(3537118876014220,7074237752028440),(-16318180760227671,-14958332363542032),(9418152720738549,9687242798473936),(-16318180760227671,-14958332363542032),(12916323731298582,15069044353181679),(-2719696793371279,-1359848396685640),(100420183627196,2152720621883097)]

def ruleR10RRLLRRLL : FullHigh.Rule := .corner [⟨⟨67565710623839744,[0, 2, 6, 1, 8]⟩,.terminal⟩,⟨⟨3943403068254976,[0, 2, 6, 1, 4, 8]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨548480345833216,[0, 2, 6, 1, 7, 8]⟩,.terminal⟩] .done

theorem geometryR10RRLLRRLL : EfficientHigh.check ruleR10RRLLRRLL boxR10RRLLRRLL = true := by decide +kernel

theorem areaR10RRLLRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRLLRRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RRLLRRLL boxR10RRLLRRLL).symm.trans geometryR10RRLLRRLL) hit

def boxR10RRLLRRLR : Box := [(0,589519812669036),(432854922452240188,433297062311741966),(3537118876014220,7074237752028440),(-16318180760227671,-14958332363542032),(9418152720738549,9687242798473936),(-14958332363542032,-13598483966856393),(12916323731298582,15069044353181679),(-2719696793371279,-1359848396685640),(100420183627196,2152720621883097)]

def boxR10RRLLRRLRL : Box := [(0,589519812669036),(432854922452240188,433297062311741966),(3537118876014220,7074237752028440),(-16318180760227671,-14958332363542032),(9418152720738549,9687242798473936),(-14958332363542032,-13598483966856393),(12916323731298582,13992684042240130),(-2719696793371279,-1359848396685640),(100420183627196,2152720621883097)]

def ruleR10RRLLRRLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 10, 1, 4, 8]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR10RRLLRRLRL : EfficientHigh.check ruleR10RRLLRRLRL boxR10RRLLRRLRL = true := by decide +kernel

theorem areaR10RRLLRRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRLLRRLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RRLLRRLRL boxR10RRLLRRLRL).symm.trans geometryR10RRLLRRLRL) hit

def boxR10RRLLRRLRR : Box := [(0,589519812669036),(432854922452240188,433297062311741966),(3537118876014220,7074237752028440),(-16318180760227671,-14958332363542032),(9418152720738549,9687242798473936),(-14958332363542032,-13598483966856393),(13992684042240130,15069044353181679),(-2719696793371279,-1359848396685640),(100420183627196,2152720621883097)]

def ruleR10RRLLRRLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 10, 1, 7, 8]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR10RRLLRRLRR : EfficientHigh.check ruleR10RRLLRRLRR boxR10RRLLRRLRR = true := by decide +kernel

theorem areaR10RRLLRRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRLLRRLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RRLLRRLRR boxR10RRLLRRLRR).symm.trans geometryR10RRLLRRLRR) hit

theorem areaR10RRLLRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRLLRRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10RRLLRRLR 6 hit with left | right
  · exact areaR10RRLLRRLRL p w left
  · exact areaR10RRLLRRLRR p w right

theorem areaR10RRLLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRLLRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10RRLLRRL 5 hit with left | right
  · exact areaR10RRLLRRLL p w left
  · exact areaR10RRLLRRLR p w right

def boxR10RRLLRRR : Box := [(589519812669036,1179039625338073),(432854922452240188,433297062311741966),(3537118876014220,7074237752028440),(-16318180760227671,-14958332363542032),(9418152720738549,9687242798473936),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-2719696793371279,-1359848396685640),(100420183627196,2152720621883097)]

def ruleR10RRLLRRR : FullHigh.Rule := .corner [⟨⟨67565710623839744,[0, 2, 6, 1, 8]⟩,.terminal⟩,⟨⟨3943403068254976,[0, 2, 6, 1, 4, 8]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨548480345833216,[0, 2, 6, 1, 7, 8]⟩,.terminal⟩] .done

theorem geometryR10RRLLRRR : EfficientHigh.check ruleR10RRLLRRR boxR10RRLLRRR = true := by decide +kernel

theorem areaR10RRLLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRLLRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RRLLRRR boxR10RRLLRRR).symm.trans geometryR10RRLLRRR) hit

theorem areaR10RRLLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRLLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10RRLLRR 0 hit with left | right
  · exact areaR10RRLLRRL p w left
  · exact areaR10RRLLRRR p w right

theorem areaR10RRLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRLLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10RRLLR 1 hit with left | right
  · exact areaR10RRLLRL p w left
  · exact areaR10RRLLRR p w right

theorem areaR10RRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10RRLL 4 hit with left | right
  · exact areaR10RRLLL p w left
  · exact areaR10RRLLR p w right

def boxR10RRLR : Box := [(0,1179039625338073),(432412782592738411,433297062311741966),(3537118876014220,7074237752028440),(-14958332363542032,-13598483966856393),(9149062643003162,9687242798473936),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-2719696793371279,-1359848396685640),(100420183627196,2152720621883097)]

def ruleR10RRLR : FullHigh.Rule := .corner [⟨⟨34193569778114048,[0, 2, 6, 1, 4, 8]⟩,.terminal⟩,⟨⟨24706682480317184,[0, 2, 6, 1, 7, 8]⟩,.terminal⟩,⟨⟨13157341779496704,[0, 9, 10, 1, 8]⟩,.terminal⟩] .done

theorem geometryR10RRLR : EfficientHigh.check ruleR10RRLR boxR10RRLR = true := by decide +kernel

theorem areaR10RRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RRLR boxR10RRLR).symm.trans geometryR10RRLR) hit

theorem areaR10RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10RRL 3 hit with left | right
  · exact areaR10RRLL p w left
  · exact areaR10RRLR p w right

def boxR10RRR : Box := [(1179039625338073,2358079250676146),(432412782592738411,433297062311741966),(3537118876014220,7074237752028440),(-16318180760227671,-13598483966856393),(9149062643003162,9687242798473936),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-2719696793371279,-1359848396685640),(100420183627196,2152720621883097)]

def ruleR10RRR : FullHigh.Rule := .corner [⟨⟨67565710623839744,[0, 2, 6, 1, 8]⟩,.terminal⟩,⟨⟨3943403068254976,[0, 2, 6, 1, 4, 8]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨548480345833216,[0, 2, 6, 1, 7, 8]⟩,.terminal⟩] .done

theorem geometryR10RRR : EfficientHigh.check ruleR10RRR boxR10RRR = true := by decide +kernel

theorem areaR10RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RRR boxR10RRR).symm.trans geometryR10RRR) hit

theorem areaR10RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10RR 0 hit with left | right
  · exact areaR10RRL p w left
  · exact areaR10RRR p w right

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10R 1 hit with left | right
  · exact areaR10RL p w left
  · exact areaR10RR p w right

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10 4 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : stationaryView.lookup (783,1695,6,0) = some boxR10 := by native_decide

def boxR11 : Box := [(0,2358079250676146),(431528502873734856,433297062311741966),(3537118876014220,7074237752028440),(-16318180760227671,-13598483966856393),(8610882487532388,9687242798473936),(-13598483966856393,-12238635570170754),(12916323731298582,15069044353181679),(-2719696793371279,0),(450179098176014,2152720621883097)]

def boxR11L : Box := [(0,2358079250676146),(431528502873734856,433297062311741966),(3537118876014220,7074237752028440),(-16318180760227671,-13598483966856393),(8610882487532388,9149062643003162),(-13598483966856393,-12238635570170754),(12916323731298582,15069044353181679),(-2719696793371279,0),(450179098176014,2152720621883097)]

def ruleR11L : FullHigh.Rule := .corner [⟨⟨67565710623839744,[0, 2, 6, 1, 8]⟩,.terminal⟩,⟨⟨3943403068254976,[0, 2, 6, 1, 4, 8]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨548480345833216,[0, 2, 6, 1, 7, 8]⟩,.terminal⟩] .done

theorem geometryR11L : EfficientHigh.check ruleR11L boxR11L = true := by decide +kernel

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11L boxR11L).symm.trans geometryR11L) hit

def boxR11R : Box := [(0,2358079250676146),(431528502873734856,433297062311741966),(3537118876014220,7074237752028440),(-16318180760227671,-13598483966856393),(9149062643003162,9687242798473936),(-13598483966856393,-12238635570170754),(12916323731298582,15069044353181679),(-2719696793371279,0),(450179098176014,2152720621883097)]

def boxR11RL : Box := [(0,2358079250676146),(431528502873734856,432412782592738411),(3537118876014220,7074237752028440),(-16318180760227671,-13598483966856393),(9149062643003162,9687242798473936),(-13598483966856393,-12238635570170754),(12916323731298582,15069044353181679),(-2719696793371279,0),(450179098176014,2152720621883097)]

def ruleR11RL : FullHigh.Rule := .corner [⟨⟨67565710623839744,[0, 2, 6, 1, 8]⟩,.terminal⟩,⟨⟨3943403068254976,[0, 2, 6, 1, 4, 8]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨548480345833216,[0, 2, 6, 1, 7, 8]⟩,.terminal⟩] .done

theorem geometryR11RL : EfficientHigh.check ruleR11RL boxR11RL = true := by decide +kernel

theorem areaR11RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RL boxR11RL).symm.trans geometryR11RL) hit

def boxR11RR : Box := [(0,2358079250676146),(432412782592738411,433297062311741966),(3537118876014220,7074237752028440),(-16318180760227671,-13598483966856393),(9149062643003162,9687242798473936),(-13598483966856393,-12238635570170754),(12916323731298582,15069044353181679),(-2719696793371279,0),(450179098176014,2152720621883097)]

def boxR11RRL : Box := [(0,1179039625338073),(432412782592738411,433297062311741966),(3537118876014220,7074237752028440),(-16318180760227671,-13598483966856393),(9149062643003162,9687242798473936),(-13598483966856393,-12238635570170754),(12916323731298582,15069044353181679),(-2719696793371279,0),(450179098176014,2152720621883097)]

def boxR11RRLL : Box := [(0,1179039625338073),(432412782592738411,433297062311741966),(3537118876014220,7074237752028440),(-16318180760227671,-13598483966856393),(9149062643003162,9687242798473936),(-13598483966856393,-12238635570170754),(12916323731298582,15069044353181679),(-2719696793371279,-1359848396685640),(450179098176014,2152720621883097)]

def boxR11RRLLL : Box := [(0,1179039625338073),(432412782592738411,433297062311741966),(3537118876014220,7074237752028440),(-16318180760227671,-13598483966856393),(9149062643003162,9418152720738549),(-13598483966856393,-12238635570170754),(12916323731298582,15069044353181679),(-2719696793371279,-1359848396685640),(450179098176014,2152720621883097)]

def ruleR11RRLLL : FullHigh.Rule := .corner [⟨⟨67565710623839744,[0, 2, 6, 1, 8]⟩,.terminal⟩,⟨⟨3943403068254976,[0, 2, 6, 1, 4, 8]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨548480345833216,[0, 2, 6, 1, 7, 8]⟩,.terminal⟩] .done

theorem geometryR11RRLLL : EfficientHigh.check ruleR11RRLLL boxR11RRLLL = true := by decide +kernel

theorem areaR11RRLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RRLLL boxR11RRLLL).symm.trans geometryR11RRLLL) hit

def boxR11RRLLR : Box := [(0,1179039625338073),(432412782592738411,433297062311741966),(3537118876014220,7074237752028440),(-16318180760227671,-13598483966856393),(9418152720738549,9687242798473936),(-13598483966856393,-12238635570170754),(12916323731298582,15069044353181679),(-2719696793371279,-1359848396685640),(450179098176014,2152720621883097)]

def boxR11RRLLRL : Box := [(0,1179039625338073),(432412782592738411,432854922452240188),(3537118876014220,7074237752028440),(-16318180760227671,-13598483966856393),(9418152720738549,9687242798473936),(-13598483966856393,-12238635570170754),(12916323731298582,15069044353181679),(-2719696793371279,-1359848396685640),(450179098176014,2152720621883097)]

def ruleR11RRLLRL : FullHigh.Rule := .corner [⟨⟨67565710623839744,[0, 2, 6, 1, 8]⟩,.terminal⟩,⟨⟨3943403068254976,[0, 2, 6, 1, 4, 8]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨548480345833216,[0, 2, 6, 1, 7, 8]⟩,.terminal⟩] .done

theorem geometryR11RRLLRL : EfficientHigh.check ruleR11RRLLRL boxR11RRLLRL = true := by decide +kernel

theorem areaR11RRLLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRLLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RRLLRL boxR11RRLLRL).symm.trans geometryR11RRLLRL) hit

def boxR11RRLLRR : Box := [(0,1179039625338073),(432854922452240188,433297062311741966),(3537118876014220,7074237752028440),(-16318180760227671,-13598483966856393),(9418152720738549,9687242798473936),(-13598483966856393,-12238635570170754),(12916323731298582,15069044353181679),(-2719696793371279,-1359848396685640),(450179098176014,2152720621883097)]

def boxR11RRLLRRL : Box := [(0,589519812669036),(432854922452240188,433297062311741966),(3537118876014220,7074237752028440),(-16318180760227671,-13598483966856393),(9418152720738549,9687242798473936),(-13598483966856393,-12238635570170754),(12916323731298582,15069044353181679),(-2719696793371279,-1359848396685640),(450179098176014,2152720621883097)]

def boxR11RRLLRRLL : Box := [(0,589519812669036),(432854922452240188,433297062311741966),(3537118876014220,7074237752028440),(-16318180760227671,-14958332363542032),(9418152720738549,9687242798473936),(-13598483966856393,-12238635570170754),(12916323731298582,15069044353181679),(-2719696793371279,-1359848396685640),(450179098176014,2152720621883097)]

def boxR11RRLLRRLLL : Box := [(0,589519812669036),(432854922452240188,433297062311741966),(3537118876014220,7074237752028440),(-16318180760227671,-14958332363542032),(9418152720738549,9687242798473936),(-13598483966856393,-12238635570170754),(12916323731298582,13992684042240130),(-2719696793371279,-1359848396685640),(450179098176014,2152720621883097)]

def ruleR11RRLLRRLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 10, 1, 7, 8]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR11RRLLRRLLL : EfficientHigh.check ruleR11RRLLRRLLL boxR11RRLLRRLLL = true := by decide +kernel

theorem areaR11RRLLRRLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRLLRRLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RRLLRRLLL boxR11RRLLRRLLL).symm.trans geometryR11RRLLRRLLL) hit

def boxR11RRLLRRLLR : Box := [(0,589519812669036),(432854922452240188,433297062311741966),(3537118876014220,7074237752028440),(-16318180760227671,-14958332363542032),(9418152720738549,9687242798473936),(-13598483966856393,-12238635570170754),(13992684042240130,15069044353181679),(-2719696793371279,-1359848396685640),(450179098176014,2152720621883097)]

def ruleR11RRLLRRLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 10, 1, 7, 8]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR11RRLLRRLLR : EfficientHigh.check ruleR11RRLLRRLLR boxR11RRLLRRLLR = true := by decide +kernel

theorem areaR11RRLLRRLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRLLRRLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RRLLRRLLR boxR11RRLLRRLLR).symm.trans geometryR11RRLLRRLLR) hit

theorem areaR11RRLLRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRLLRRLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11RRLLRRLL 6 hit with left | right
  · exact areaR11RRLLRRLLL p w left
  · exact areaR11RRLLRRLLR p w right

def boxR11RRLLRRLR : Box := [(0,589519812669036),(432854922452240188,433297062311741966),(3537118876014220,7074237752028440),(-14958332363542032,-13598483966856393),(9418152720738549,9687242798473936),(-13598483966856393,-12238635570170754),(12916323731298582,15069044353181679),(-2719696793371279,-1359848396685640),(450179098176014,2152720621883097)]

def ruleR11RRLLRRLR : FullHigh.Rule := .corner [⟨⟨24787715471698176,[0, 2, 6, 1, 4, 8]⟩,.terminal⟩,⟨⟨47269878566229760,[0, 2, 6, 1, 7, 8]⟩,.terminal⟩] .done

theorem geometryR11RRLLRRLR : EfficientHigh.check ruleR11RRLLRRLR boxR11RRLLRRLR = true := by decide +kernel

theorem areaR11RRLLRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRLLRRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RRLLRRLR boxR11RRLLRRLR).symm.trans geometryR11RRLLRRLR) hit

theorem areaR11RRLLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRLLRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11RRLLRRL 3 hit with left | right
  · exact areaR11RRLLRRLL p w left
  · exact areaR11RRLLRRLR p w right

def boxR11RRLLRRR : Box := [(589519812669036,1179039625338073),(432854922452240188,433297062311741966),(3537118876014220,7074237752028440),(-16318180760227671,-13598483966856393),(9418152720738549,9687242798473936),(-13598483966856393,-12238635570170754),(12916323731298582,15069044353181679),(-2719696793371279,-1359848396685640),(450179098176014,2152720621883097)]

def ruleR11RRLLRRR : FullHigh.Rule := .corner [⟨⟨67565710623839744,[0, 2, 6, 1, 8]⟩,.terminal⟩,⟨⟨3943403068254976,[0, 2, 6, 1, 4, 8]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨548480345833216,[0, 2, 6, 1, 7, 8]⟩,.terminal⟩] .done

theorem geometryR11RRLLRRR : EfficientHigh.check ruleR11RRLLRRR boxR11RRLLRRR = true := by decide +kernel

theorem areaR11RRLLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRLLRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RRLLRRR boxR11RRLLRRR).symm.trans geometryR11RRLLRRR) hit

theorem areaR11RRLLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRLLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11RRLLRR 0 hit with left | right
  · exact areaR11RRLLRRL p w left
  · exact areaR11RRLLRRR p w right

theorem areaR11RRLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRLLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11RRLLR 1 hit with left | right
  · exact areaR11RRLLRL p w left
  · exact areaR11RRLLRR p w right

theorem areaR11RRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11RRLL 4 hit with left | right
  · exact areaR11RRLLL p w left
  · exact areaR11RRLLR p w right

def boxR11RRLR : Box := [(0,1179039625338073),(432412782592738411,433297062311741966),(3537118876014220,7074237752028440),(-16318180760227671,-13598483966856393),(9149062643003162,9687242798473936),(-13598483966856393,-12238635570170754),(12916323731298582,15069044353181679),(-1359848396685640,0),(450179098176014,2152720621883097)]

def ruleR11RRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 8]⟩,.terminal⟩] .done

theorem geometryR11RRLR : EfficientHigh.check ruleR11RRLR boxR11RRLR = true := by decide +kernel

theorem areaR11RRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RRLR boxR11RRLR).symm.trans geometryR11RRLR) hit

theorem areaR11RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11RRL 7 hit with left | right
  · exact areaR11RRLL p w left
  · exact areaR11RRLR p w right

def boxR11RRR : Box := [(1179039625338073,2358079250676146),(432412782592738411,433297062311741966),(3537118876014220,7074237752028440),(-16318180760227671,-13598483966856393),(9149062643003162,9687242798473936),(-13598483966856393,-12238635570170754),(12916323731298582,15069044353181679),(-2719696793371279,0),(450179098176014,2152720621883097)]

def ruleR11RRR : FullHigh.Rule := .corner [⟨⟨67565710623839744,[0, 2, 6, 1, 8]⟩,.terminal⟩,⟨⟨3943403068254976,[0, 2, 6, 1, 4, 8]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨548480345833216,[0, 2, 6, 1, 7, 8]⟩,.terminal⟩] .done

theorem geometryR11RRR : EfficientHigh.check ruleR11RRR boxR11RRR = true := by decide +kernel

theorem areaR11RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RRR boxR11RRR).symm.trans geometryR11RRR) hit

theorem areaR11RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11RR 0 hit with left | right
  · exact areaR11RRL p w left
  · exact areaR11RRR p w right

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11R 1 hit with left | right
  · exact areaR11RL p w left
  · exact areaR11RR p w right

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11 4 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : stationaryView.lookup (783,1695,11,0) = some boxR11 := by native_decide

def boxR12 : Box := [(0,2358079250676146),(431528502873734856,433297062311741966),(3537118876014220,7074237752028440),(-16318180760227671,-13598483966856393),(8610882487532388,9687242798473936),(-12238635570170754,-10878787173485114),(12916323731298582,15069044353181679),(-2719696793371279,0),(450180539327895,2152720621883097)]

def boxR12L : Box := [(0,2358079250676146),(431528502873734856,433297062311741966),(3537118876014220,7074237752028440),(-16318180760227671,-13598483966856393),(8610882487532388,9149062643003162),(-12238635570170754,-10878787173485114),(12916323731298582,15069044353181679),(-2719696793371279,0),(450180539327895,2152720621883097)]

def ruleR12L : FullHigh.Rule := .corner [⟨⟨67565710623839744,[0, 2, 6, 1, 8]⟩,.terminal⟩,⟨⟨3943403068254976,[0, 2, 6, 1, 4, 8]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨548480345833216,[0, 2, 6, 1, 7, 8]⟩,.terminal⟩] .done

theorem geometryR12L : EfficientHigh.check ruleR12L boxR12L = true := by decide +kernel

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12L boxR12L).symm.trans geometryR12L) hit

def boxR12R : Box := [(0,2358079250676146),(431528502873734856,433297062311741966),(3537118876014220,7074237752028440),(-16318180760227671,-13598483966856393),(9149062643003162,9687242798473936),(-12238635570170754,-10878787173485114),(12916323731298582,15069044353181679),(-2719696793371279,0),(450180539327895,2152720621883097)]

def boxR12RL : Box := [(0,2358079250676146),(431528502873734856,432412782592738411),(3537118876014220,7074237752028440),(-16318180760227671,-13598483966856393),(9149062643003162,9687242798473936),(-12238635570170754,-10878787173485114),(12916323731298582,15069044353181679),(-2719696793371279,0),(450180539327895,2152720621883097)]

def ruleR12RL : FullHigh.Rule := .corner [⟨⟨67565710623839744,[0, 2, 6, 1, 8]⟩,.terminal⟩,⟨⟨3943403068254976,[0, 2, 6, 1, 4, 8]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨548480345833216,[0, 2, 6, 1, 7, 8]⟩,.terminal⟩] .done

theorem geometryR12RL : EfficientHigh.check ruleR12RL boxR12RL = true := by decide +kernel

theorem areaR12RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RL boxR12RL).symm.trans geometryR12RL) hit

def boxR12RR : Box := [(0,2358079250676146),(432412782592738411,433297062311741966),(3537118876014220,7074237752028440),(-16318180760227671,-13598483966856393),(9149062643003162,9687242798473936),(-12238635570170754,-10878787173485114),(12916323731298582,15069044353181679),(-2719696793371279,0),(450180539327895,2152720621883097)]

def boxR12RRL : Box := [(0,1179039625338073),(432412782592738411,433297062311741966),(3537118876014220,7074237752028440),(-16318180760227671,-13598483966856393),(9149062643003162,9687242798473936),(-12238635570170754,-10878787173485114),(12916323731298582,15069044353181679),(-2719696793371279,0),(450180539327895,2152720621883097)]

def boxR12RRLL : Box := [(0,1179039625338073),(432412782592738411,433297062311741966),(3537118876014220,7074237752028440),(-16318180760227671,-13598483966856393),(9149062643003162,9687242798473936),(-12238635570170754,-10878787173485114),(12916323731298582,15069044353181679),(-2719696793371279,-1359848396685640),(450180539327895,2152720621883097)]

def boxR12RRLLL : Box := [(0,1179039625338073),(432412782592738411,433297062311741966),(3537118876014220,7074237752028440),(-16318180760227671,-13598483966856393),(9149062643003162,9418152720738549),(-12238635570170754,-10878787173485114),(12916323731298582,15069044353181679),(-2719696793371279,-1359848396685640),(450180539327895,2152720621883097)]

def ruleR12RRLLL : FullHigh.Rule := .corner [⟨⟨67565710623839744,[0, 2, 6, 1, 8]⟩,.terminal⟩,⟨⟨3943403068254976,[0, 2, 6, 1, 4, 8]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨548480345833216,[0, 2, 6, 1, 7, 8]⟩,.terminal⟩] .done

theorem geometryR12RRLLL : EfficientHigh.check ruleR12RRLLL boxR12RRLLL = true := by decide +kernel

theorem areaR12RRLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RRLLL boxR12RRLLL).symm.trans geometryR12RRLLL) hit

def boxR12RRLLR : Box := [(0,1179039625338073),(432412782592738411,433297062311741966),(3537118876014220,7074237752028440),(-16318180760227671,-13598483966856393),(9418152720738549,9687242798473936),(-12238635570170754,-10878787173485114),(12916323731298582,15069044353181679),(-2719696793371279,-1359848396685640),(450180539327895,2152720621883097)]

def boxR12RRLLRL : Box := [(0,1179039625338073),(432412782592738411,432854922452240188),(3537118876014220,7074237752028440),(-16318180760227671,-13598483966856393),(9418152720738549,9687242798473936),(-12238635570170754,-10878787173485114),(12916323731298582,15069044353181679),(-2719696793371279,-1359848396685640),(450180539327895,2152720621883097)]

def ruleR12RRLLRL : FullHigh.Rule := .corner [⟨⟨67565710623839744,[0, 2, 6, 1, 8]⟩,.terminal⟩,⟨⟨3943403068254976,[0, 2, 6, 1, 4, 8]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨548480345833216,[0, 2, 6, 1, 7, 8]⟩,.terminal⟩] .done

theorem geometryR12RRLLRL : EfficientHigh.check ruleR12RRLLRL boxR12RRLLRL = true := by decide +kernel

theorem areaR12RRLLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRLLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RRLLRL boxR12RRLLRL).symm.trans geometryR12RRLLRL) hit

def boxR12RRLLRR : Box := [(0,1179039625338073),(432854922452240188,433297062311741966),(3537118876014220,7074237752028440),(-16318180760227671,-13598483966856393),(9418152720738549,9687242798473936),(-12238635570170754,-10878787173485114),(12916323731298582,15069044353181679),(-2719696793371279,-1359848396685640),(450180539327895,2152720621883097)]

def boxR12RRLLRRL : Box := [(0,589519812669036),(432854922452240188,433297062311741966),(3537118876014220,7074237752028440),(-16318180760227671,-13598483966856393),(9418152720738549,9687242798473936),(-12238635570170754,-10878787173485114),(12916323731298582,15069044353181679),(-2719696793371279,-1359848396685640),(450180539327895,2152720621883097)]

def boxR12RRLLRRLL : Box := [(0,589519812669036),(432854922452240188,433297062311741966),(3537118876014220,7074237752028440),(-16318180760227671,-14958332363542032),(9418152720738549,9687242798473936),(-12238635570170754,-10878787173485114),(12916323731298582,15069044353181679),(-2719696793371279,-1359848396685640),(450180539327895,2152720621883097)]

def boxR12RRLLRRLLL : Box := [(0,589519812669036),(432854922452240188,433297062311741966),(3537118876014220,7074237752028440),(-16318180760227671,-14958332363542032),(9418152720738549,9687242798473936),(-12238635570170754,-10878787173485114),(12916323731298582,13992684042240130),(-2719696793371279,-1359848396685640),(450180539327895,2152720621883097)]

def ruleR12RRLLRRLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 10, 1, 7, 8]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR12RRLLRRLLL : EfficientHigh.check ruleR12RRLLRRLLL boxR12RRLLRRLLL = true := by decide +kernel

theorem areaR12RRLLRRLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRLLRRLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RRLLRRLLL boxR12RRLLRRLLL).symm.trans geometryR12RRLLRRLLL) hit

def boxR12RRLLRRLLR : Box := [(0,589519812669036),(432854922452240188,433297062311741966),(3537118876014220,7074237752028440),(-16318180760227671,-14958332363542032),(9418152720738549,9687242798473936),(-12238635570170754,-10878787173485114),(13992684042240130,15069044353181679),(-2719696793371279,-1359848396685640),(450180539327895,2152720621883097)]

def ruleR12RRLLRRLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 10, 1, 7, 8]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR12RRLLRRLLR : EfficientHigh.check ruleR12RRLLRRLLR boxR12RRLLRRLLR = true := by decide +kernel

theorem areaR12RRLLRRLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRLLRRLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RRLLRRLLR boxR12RRLLRRLLR).symm.trans geometryR12RRLLRRLLR) hit

theorem areaR12RRLLRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRLLRRLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12RRLLRRLL 6 hit with left | right
  · exact areaR12RRLLRRLLL p w left
  · exact areaR12RRLLRRLLR p w right

def boxR12RRLLRRLR : Box := [(0,589519812669036),(432854922452240188,433297062311741966),(3537118876014220,7074237752028440),(-14958332363542032,-13598483966856393),(9418152720738549,9687242798473936),(-12238635570170754,-10878787173485114),(12916323731298582,15069044353181679),(-2719696793371279,-1359848396685640),(450180539327895,2152720621883097)]

def ruleR12RRLLRRLR : FullHigh.Rule := .corner [⟨⟨22269130381925632,[0, 2, 6, 1, 4, 8]⟩,.terminal⟩,⟨⟨49788463656002304,[0, 2, 6, 1, 7, 8]⟩,.terminal⟩] .done

theorem geometryR12RRLLRRLR : EfficientHigh.check ruleR12RRLLRRLR boxR12RRLLRRLR = true := by decide +kernel

theorem areaR12RRLLRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRLLRRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RRLLRRLR boxR12RRLLRRLR).symm.trans geometryR12RRLLRRLR) hit

theorem areaR12RRLLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRLLRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12RRLLRRL 3 hit with left | right
  · exact areaR12RRLLRRLL p w left
  · exact areaR12RRLLRRLR p w right

def boxR12RRLLRRR : Box := [(589519812669036,1179039625338073),(432854922452240188,433297062311741966),(3537118876014220,7074237752028440),(-16318180760227671,-13598483966856393),(9418152720738549,9687242798473936),(-12238635570170754,-10878787173485114),(12916323731298582,15069044353181679),(-2719696793371279,-1359848396685640),(450180539327895,2152720621883097)]

def ruleR12RRLLRRR : FullHigh.Rule := .corner [⟨⟨67565710623839744,[0, 2, 6, 1, 8]⟩,.terminal⟩,⟨⟨3943403068254976,[0, 2, 6, 1, 4, 8]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨548480345833216,[0, 2, 6, 1, 7, 8]⟩,.terminal⟩] (.branch (0,1) .done (.branch (1,3) .done (.branch (1,1) .done .done)))

theorem geometryR12RRLLRRR : EfficientHigh.check ruleR12RRLLRRR boxR12RRLLRRR = true := by decide +kernel

theorem areaR12RRLLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRLLRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RRLLRRR boxR12RRLLRRR).symm.trans geometryR12RRLLRRR) hit

theorem areaR12RRLLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRLLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12RRLLRR 0 hit with left | right
  · exact areaR12RRLLRRL p w left
  · exact areaR12RRLLRRR p w right

theorem areaR12RRLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRLLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12RRLLR 1 hit with left | right
  · exact areaR12RRLLRL p w left
  · exact areaR12RRLLRR p w right

theorem areaR12RRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12RRLL 4 hit with left | right
  · exact areaR12RRLLL p w left
  · exact areaR12RRLLR p w right

def boxR12RRLR : Box := [(0,1179039625338073),(432412782592738411,433297062311741966),(3537118876014220,7074237752028440),(-16318180760227671,-13598483966856393),(9149062643003162,9687242798473936),(-12238635570170754,-10878787173485114),(12916323731298582,15069044353181679),(-1359848396685640,0),(450180539327895,2152720621883097)]

def ruleR12RRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 8]⟩,.terminal⟩] .done

theorem geometryR12RRLR : EfficientHigh.check ruleR12RRLR boxR12RRLR = true := by decide +kernel

theorem areaR12RRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RRLR boxR12RRLR).symm.trans geometryR12RRLR) hit

theorem areaR12RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12RRL 7 hit with left | right
  · exact areaR12RRLL p w left
  · exact areaR12RRLR p w right

def boxR12RRR : Box := [(1179039625338073,2358079250676146),(432412782592738411,433297062311741966),(3537118876014220,7074237752028440),(-16318180760227671,-13598483966856393),(9149062643003162,9687242798473936),(-12238635570170754,-10878787173485114),(12916323731298582,15069044353181679),(-2719696793371279,0),(450180539327895,2152720621883097)]

def ruleR12RRR : FullHigh.Rule := .corner [⟨⟨67565710623839744,[0, 2, 6, 1, 8]⟩,.terminal⟩,⟨⟨3943403068254976,[0, 2, 6, 1, 4, 8]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨548480345833216,[0, 2, 6, 1, 7, 8]⟩,.terminal⟩] .done

theorem geometryR12RRR : EfficientHigh.check ruleR12RRR boxR12RRR = true := by decide +kernel

theorem areaR12RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RRR boxR12RRR).symm.trans geometryR12RRR) hit

theorem areaR12RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12RR 0 hit with left | right
  · exact areaR12RRL p w left
  · exact areaR12RRR p w right

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12R 1 hit with left | right
  · exact areaR12RL p w left
  · exact areaR12RR p w right

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12 4 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : stationaryView.lookup (783,1695,12,0) = some boxR12 := by native_decide

def boxR13 : Box := [(4716158501352293,5895198126690366),(432412782592738411,433297062311741966),(3537118876014220,7074237752028440),(-16318180760227671,-14958332363542032),(10225422953944710,10763603109415485),(-14958332363542032,-13598483966856393),(13275871669997452,14742176695106831),(-5439393586742557,-2719696793371279),(1184575685091768,2152720621883097)]

def ruleR13 : FullHigh.Rule := .corner [⟨⟨68423775603676416,[0, 2, 6, 1, 8]⟩,.terminal⟩,⟨⟨3633818434251520,[0, 6, 1, 4, 8]⟩,.terminal⟩] .done

theorem geometryR13 : EfficientHigh.check ruleR13 boxR13 = true := by decide +kernel

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13 boxR13).symm.trans geometryR13) hit

theorem source_R13 : stationaryView.lookup (783,1720,0,0) = some boxR13 := by native_decide

def boxR14 : Box := [(4716158501352293,7074237752028440),(431528502873734856,433297062311741966),(3537118876014220,7074237752028440),(-16318180760227671,-13598483966856393),(9687242798473936,10763603109415485),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-2719696793371279,-1359848396685640),(327596880926512,2152720621883097)]

def boxR14L : Box := [(4716158501352293,7074237752028440),(431528502873734856,433297062311741966),(3537118876014220,7074237752028440),(-16318180760227671,-13598483966856393),(9687242798473936,10225422953944710),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-2719696793371279,-1359848396685640),(327596880926512,2152720621883097)]

def ruleR14L : FullHigh.Rule := .corner [⟨⟨67389634199405056,[0, 2, 6, 1, 8]⟩,.terminal⟩,⟨⟨999876724397056,[0, 2, 6, 1, 4]⟩,.terminal⟩,⟨⟨3668083114125824,[0, 6, 1, 4, 8]⟩,.terminal⟩] .done

theorem geometryR14L : EfficientHigh.check ruleR14L boxR14L = true := by decide +kernel

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14L boxR14L).symm.trans geometryR14L) hit

def boxR14R : Box := [(4716158501352293,7074237752028440),(431528502873734856,433297062311741966),(3537118876014220,7074237752028440),(-16318180760227671,-13598483966856393),(10225422953944710,10763603109415485),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-2719696793371279,-1359848396685640),(327596880926512,2152720621883097)]

def boxR14RL : Box := [(4716158501352293,7074237752028440),(431528502873734856,432412782592738411),(3537118876014220,7074237752028440),(-16318180760227671,-13598483966856393),(10225422953944710,10763603109415485),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-2719696793371279,-1359848396685640),(327596880926512,2152720621883097)]

def ruleR14RL : FullHigh.Rule := .corner [⟨⟨67389634199405056,[0, 2, 6, 1, 8]⟩,.terminal⟩,⟨⟨999876724397056,[0, 2, 6, 1, 4]⟩,.terminal⟩,⟨⟨3668083114125824,[0, 6, 1, 4, 8]⟩,.terminal⟩] .done

theorem geometryR14RL : EfficientHigh.check ruleR14RL boxR14RL = true := by decide +kernel

theorem areaR14RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RL boxR14RL).symm.trans geometryR14RL) hit

def boxR14RR : Box := [(4716158501352293,7074237752028440),(432412782592738411,433297062311741966),(3537118876014220,7074237752028440),(-16318180760227671,-13598483966856393),(10225422953944710,10763603109415485),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-2719696793371279,-1359848396685640),(327596880926512,2152720621883097)]

def boxR14RRL : Box := [(4716158501352293,5895198126690366),(432412782592738411,433297062311741966),(3537118876014220,7074237752028440),(-16318180760227671,-13598483966856393),(10225422953944710,10763603109415485),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-2719696793371279,-1359848396685640),(327596880926512,2152720621883097)]

def boxR14RRLL : Box := [(4716158501352293,5895198126690366),(432412782592738411,433297062311741966),(3537118876014220,7074237752028440),(-16318180760227671,-14958332363542032),(10225422953944710,10763603109415485),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-2719696793371279,-1359848396685640),(327596880926512,2152720621883097)]

def boxR14RRLLL : Box := [(4716158501352293,5895198126690366),(432412782592738411,433297062311741966),(3537118876014220,7074237752028440),(-16318180760227671,-14958332363542032),(10225422953944710,10494513031680097),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-2719696793371279,-1359848396685640),(327596880926512,2152720621883097)]

def ruleR14RRLLL : FullHigh.Rule := .corner [⟨⟨67389634199405056,[0, 2, 6, 1, 8]⟩,.terminal⟩,⟨⟨999876724397056,[0, 2, 6, 1, 4]⟩,.terminal⟩,⟨⟨3668083114125824,[0, 6, 1, 4, 8]⟩,.terminal⟩] .done

theorem geometryR14RRLLL : EfficientHigh.check ruleR14RRLLL boxR14RRLLL = true := by decide +kernel

theorem areaR14RRLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RRLLL boxR14RRLLL).symm.trans geometryR14RRLLL) hit

def boxR14RRLLR : Box := [(4716158501352293,5895198126690366),(432412782592738411,433297062311741966),(3537118876014220,7074237752028440),(-16318180760227671,-14958332363542032),(10494513031680097,10763603109415485),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-2719696793371279,-1359848396685640),(327596880926512,2152720621883097)]

def boxR14RRLLRL : Box := [(4716158501352293,5895198126690366),(432412782592738411,432854922452240188),(3537118876014220,7074237752028440),(-16318180760227671,-14958332363542032),(10494513031680097,10763603109415485),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-2719696793371279,-1359848396685640),(327596880926512,2152720621883097)]

def ruleR14RRLLRL : FullHigh.Rule := .corner [⟨⟨67389634199405056,[0, 2, 6, 1, 8]⟩,.terminal⟩,⟨⟨999876724397056,[0, 2, 6, 1, 4]⟩,.terminal⟩,⟨⟨3668083114125824,[0, 6, 1, 4, 8]⟩,.terminal⟩] .done

theorem geometryR14RRLLRL : EfficientHigh.check ruleR14RRLLRL boxR14RRLLRL = true := by decide +kernel

theorem areaR14RRLLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRLLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RRLLRL boxR14RRLLRL).symm.trans geometryR14RRLLRL) hit

def boxR14RRLLRR : Box := [(4716158501352293,5895198126690366),(432854922452240188,433297062311741966),(3537118876014220,7074237752028440),(-16318180760227671,-14958332363542032),(10494513031680097,10763603109415485),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-2719696793371279,-1359848396685640),(327596880926512,2152720621883097)]

def boxR14RRLLRRL : Box := [(4716158501352293,5305678314021329),(432854922452240188,433297062311741966),(3537118876014220,7074237752028440),(-16318180760227671,-14958332363542032),(10494513031680097,10763603109415485),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-2719696793371279,-1359848396685640),(327596880926512,2152720621883097)]

def ruleR14RRLLRRL : FullHigh.Rule := .corner [⟨⟨68032406109306624,[0, 2, 6, 1, 8]⟩,.terminal⟩,⟨⟨4025187928621312,[0, 6, 1, 4, 8]⟩,.terminal⟩] .done

theorem geometryR14RRLLRRL : EfficientHigh.check ruleR14RRLLRRL boxR14RRLLRRL = true := by decide +kernel

theorem areaR14RRLLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRLLRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RRLLRRL boxR14RRLLRRL).symm.trans geometryR14RRLLRRL) hit

def boxR14RRLLRRR : Box := [(5305678314021329,5895198126690366),(432854922452240188,433297062311741966),(3537118876014220,7074237752028440),(-16318180760227671,-14958332363542032),(10494513031680097,10763603109415485),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-2719696793371279,-1359848396685640),(327596880926512,2152720621883097)]

def ruleR14RRLLRRR : FullHigh.Rule := .corner [⟨⟨67389634199405056,[0, 2, 6, 1, 8]⟩,.terminal⟩,⟨⟨999876724397056,[0, 2, 6, 1, 4]⟩,.terminal⟩,⟨⟨3668083114125824,[0, 6, 1, 4, 8]⟩,.terminal⟩] .done

theorem geometryR14RRLLRRR : EfficientHigh.check ruleR14RRLLRRR boxR14RRLLRRR = true := by decide +kernel

theorem areaR14RRLLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRLLRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RRLLRRR boxR14RRLLRRR).symm.trans geometryR14RRLLRRR) hit

theorem areaR14RRLLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRLLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR14RRLLRR 0 hit with left | right
  · exact areaR14RRLLRRL p w left
  · exact areaR14RRLLRRR p w right

theorem areaR14RRLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRLLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR14RRLLR 1 hit with left | right
  · exact areaR14RRLLRL p w left
  · exact areaR14RRLLRR p w right

theorem areaR14RRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR14RRLL 4 hit with left | right
  · exact areaR14RRLLL p w left
  · exact areaR14RRLLR p w right

def boxR14RRLR : Box := [(4716158501352293,5895198126690366),(432412782592738411,433297062311741966),(3537118876014220,7074237752028440),(-14958332363542032,-13598483966856393),(10225422953944710,10763603109415485),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-2719696793371279,-1359848396685640),(327596880926512,2152720621883097)]

def ruleR14RRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 4, 8]⟩,(.cut 0 5 true (.side 9 true) (.cut 3 5 true (.side 1 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR14RRLR : EfficientHigh.check ruleR14RRLR boxR14RRLR = true := by decide +kernel

theorem areaR14RRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RRLR boxR14RRLR).symm.trans geometryR14RRLR) hit

theorem areaR14RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR14RRL 3 hit with left | right
  · exact areaR14RRLL p w left
  · exact areaR14RRLR p w right

def boxR14RRR : Box := [(5895198126690366,7074237752028440),(432412782592738411,433297062311741966),(3537118876014220,7074237752028440),(-16318180760227671,-13598483966856393),(10225422953944710,10763603109415485),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-2719696793371279,-1359848396685640),(327596880926512,2152720621883097)]

def ruleR14RRR : FullHigh.Rule := .corner [⟨⟨67389634199405056,[0, 2, 6, 1, 8]⟩,.terminal⟩,⟨⟨999876724397056,[0, 2, 6, 1, 4]⟩,.terminal⟩,⟨⟨3668083114125824,[0, 6, 1, 4, 8]⟩,.terminal⟩] .done

theorem geometryR14RRR : EfficientHigh.check ruleR14RRR boxR14RRR = true := by decide +kernel

theorem areaR14RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RRR boxR14RRR).symm.trans geometryR14RRR) hit

theorem areaR14RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR14RR 0 hit with left | right
  · exact areaR14RRL p w left
  · exact areaR14RRR p w right

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR14R 1 hit with left | right
  · exact areaR14RL p w left
  · exact areaR14RR p w right

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR14 4 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : stationaryView.lookup (783,1720,5,0) = some boxR14 := by native_decide

def boxR15 : Box := [(4716158501352293,7074237752028440),(431528502873734856,433297062311741966),(3537118876014220,7074237752028440),(-16318180760227671,-13598483966856393),(9687242798473936,10763603109415485),(-13598483966856393,-12238635570170754),(12916323731298582,15044788325876633),(-2719696793371279,0),(483729113960073,2152720621883097)]

def boxR15L : Box := [(4716158501352293,7074237752028440),(431528502873734856,433297062311741966),(3537118876014220,7074237752028440),(-16318180760227671,-13598483966856393),(9687242798473936,10225422953944710),(-13598483966856393,-12238635570170754),(12916323731298582,15044788325876633),(-2719696793371279,0),(483729113960073,2152720621883097)]

def ruleR15L : FullHigh.Rule := .corner [⟨⟨67389634199405056,[0, 2, 6, 1, 8]⟩,.terminal⟩,⟨⟨999876724397056,[0, 2, 6, 1, 4]⟩,.terminal⟩,⟨⟨3668083114125824,[0, 6, 1, 4, 8]⟩,.terminal⟩] .done

theorem geometryR15L : EfficientHigh.check ruleR15L boxR15L = true := by decide +kernel

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15L boxR15L).symm.trans geometryR15L) hit

def boxR15R : Box := [(4716158501352293,7074237752028440),(431528502873734856,433297062311741966),(3537118876014220,7074237752028440),(-16318180760227671,-13598483966856393),(10225422953944710,10763603109415485),(-13598483966856393,-12238635570170754),(12916323731298582,15044788325876633),(-2719696793371279,0),(483729113960073,2152720621883097)]

def boxR15RL : Box := [(4716158501352293,7074237752028440),(431528502873734856,432412782592738411),(3537118876014220,7074237752028440),(-16318180760227671,-13598483966856393),(10225422953944710,10763603109415485),(-13598483966856393,-12238635570170754),(12916323731298582,15044788325876633),(-2719696793371279,0),(483729113960073,2152720621883097)]

def ruleR15RL : FullHigh.Rule := .corner [⟨⟨67389634199405056,[0, 2, 6, 1, 8]⟩,.terminal⟩,⟨⟨999876724397056,[0, 2, 6, 1, 4]⟩,.terminal⟩,⟨⟨3668083114125824,[0, 6, 1, 4, 8]⟩,.terminal⟩] .done

theorem geometryR15RL : EfficientHigh.check ruleR15RL boxR15RL = true := by decide +kernel

theorem areaR15RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RL boxR15RL).symm.trans geometryR15RL) hit

def boxR15RR : Box := [(4716158501352293,7074237752028440),(432412782592738411,433297062311741966),(3537118876014220,7074237752028440),(-16318180760227671,-13598483966856393),(10225422953944710,10763603109415485),(-13598483966856393,-12238635570170754),(12916323731298582,15044788325876633),(-2719696793371279,0),(483729113960073,2152720621883097)]

def boxR15RRL : Box := [(4716158501352293,5895198126690366),(432412782592738411,433297062311741966),(3537118876014220,7074237752028440),(-16318180760227671,-13598483966856393),(10225422953944710,10763603109415485),(-13598483966856393,-12238635570170754),(12916323731298582,15044788325876633),(-2719696793371279,0),(483729113960073,2152720621883097)]

def boxR15RRLL : Box := [(4716158501352293,5895198126690366),(432412782592738411,433297062311741966),(3537118876014220,7074237752028440),(-16318180760227671,-13598483966856393),(10225422953944710,10763603109415485),(-13598483966856393,-12238635570170754),(12916323731298582,15044788325876633),(-2719696793371279,-1359848396685640),(483729113960073,2152720621883097)]

def boxR15RRLLL : Box := [(4716158501352293,5895198126690366),(432412782592738411,433297062311741966),(3537118876014220,7074237752028440),(-16318180760227671,-13598483966856393),(10225422953944710,10494513031680097),(-13598483966856393,-12238635570170754),(12916323731298582,15044788325876633),(-2719696793371279,-1359848396685640),(483729113960073,2152720621883097)]

def ruleR15RRLLL : FullHigh.Rule := .corner [⟨⟨67389634199405056,[0, 2, 6, 1, 8]⟩,.terminal⟩,⟨⟨999876724397056,[0, 2, 6, 1, 4]⟩,.terminal⟩,⟨⟨3668083114125824,[0, 6, 1, 4, 8]⟩,.terminal⟩] .done

theorem geometryR15RRLLL : EfficientHigh.check ruleR15RRLLL boxR15RRLLL = true := by decide +kernel

theorem areaR15RRLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RRLLL boxR15RRLLL).symm.trans geometryR15RRLLL) hit

def boxR15RRLLR : Box := [(4716158501352293,5895198126690366),(432412782592738411,433297062311741966),(3537118876014220,7074237752028440),(-16318180760227671,-13598483966856393),(10494513031680097,10763603109415485),(-13598483966856393,-12238635570170754),(12916323731298582,15044788325876633),(-2719696793371279,-1359848396685640),(483729113960073,2152720621883097)]

def boxR15RRLLRL : Box := [(4716158501352293,5895198126690366),(432412782592738411,432854922452240188),(3537118876014220,7074237752028440),(-16318180760227671,-13598483966856393),(10494513031680097,10763603109415485),(-13598483966856393,-12238635570170754),(12916323731298582,15044788325876633),(-2719696793371279,-1359848396685640),(483729113960073,2152720621883097)]

def ruleR15RRLLRL : FullHigh.Rule := .corner [⟨⟨67389634199405056,[0, 2, 6, 1, 8]⟩,.terminal⟩,⟨⟨999876724397056,[0, 2, 6, 1, 4]⟩,.terminal⟩,⟨⟨3668083114125824,[0, 6, 1, 4, 8]⟩,.terminal⟩] .done

theorem geometryR15RRLLRL : EfficientHigh.check ruleR15RRLLRL boxR15RRLLRL = true := by decide +kernel

theorem areaR15RRLLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRLLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RRLLRL boxR15RRLLRL).symm.trans geometryR15RRLLRL) hit

def boxR15RRLLRR : Box := [(4716158501352293,5895198126690366),(432854922452240188,433297062311741966),(3537118876014220,7074237752028440),(-16318180760227671,-13598483966856393),(10494513031680097,10763603109415485),(-13598483966856393,-12238635570170754),(12916323731298582,15044788325876633),(-2719696793371279,-1359848396685640),(483729113960073,2152720621883097)]

def boxR15RRLLRRL : Box := [(4716158501352293,5305678314021329),(432854922452240188,433297062311741966),(3537118876014220,7074237752028440),(-16318180760227671,-13598483966856393),(10494513031680097,10763603109415485),(-13598483966856393,-12238635570170754),(12916323731298582,15044788325876633),(-2719696793371279,-1359848396685640),(483729113960073,2152720621883097)]

def boxR15RRLLRRLL : Box := [(4716158501352293,5305678314021329),(432854922452240188,433297062311741966),(3537118876014220,7074237752028440),(-16318180760227671,-14958332363542032),(10494513031680097,10763603109415485),(-13598483966856393,-12238635570170754),(12916323731298582,15044788325876633),(-2719696793371279,-1359848396685640),(483729113960073,2152720621883097)]

def boxR15RRLLRRLLL : Box := [(4716158501352293,5305678314021329),(432854922452240188,433297062311741966),(3537118876014220,7074237752028440),(-16318180760227671,-14958332363542032),(10494513031680097,10629058070547791),(-13598483966856393,-12238635570170754),(12916323731298582,15044788325876633),(-2719696793371279,-1359848396685640),(483729113960073,2152720621883097)]

def ruleR15RRLLRRLLL : FullHigh.Rule := .corner [⟨⟨67389634199405056,[0, 2, 6, 1, 8]⟩,.terminal⟩,⟨⟨999876724397056,[0, 2, 6, 1, 4]⟩,.terminal⟩,⟨⟨3668083114125824,[0, 6, 1, 4, 8]⟩,.terminal⟩] .done

theorem geometryR15RRLLRRLLL : EfficientHigh.check ruleR15RRLLRRLLL boxR15RRLLRRLLL = true := by decide +kernel

theorem areaR15RRLLRRLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRLLRRLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RRLLRRLLL boxR15RRLLRRLLL).symm.trans geometryR15RRLLRRLLL) hit

def boxR15RRLLRRLLR : Box := [(4716158501352293,5305678314021329),(432854922452240188,433297062311741966),(3537118876014220,7074237752028440),(-16318180760227671,-14958332363542032),(10629058070547791,10763603109415485),(-13598483966856393,-12238635570170754),(12916323731298582,15044788325876633),(-2719696793371279,-1359848396685640),(483729113960073,2152720621883097)]

def boxR15RRLLRRLLRL : Box := [(4716158501352293,5305678314021329),(432854922452240188,433297062311741966),(3537118876014220,7074237752028440),(-16318180760227671,-14958332363542032),(10629058070547791,10763603109415485),(-13598483966856393,-12238635570170754),(12916323731298582,13980556028587607),(-2719696793371279,-1359848396685640),(483729113960073,2152720621883097)]

def ruleR15RRLLRRLLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 10, 1, 7, 8]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR15RRLLRRLLRL : EfficientHigh.check ruleR15RRLLRRLLRL boxR15RRLLRRLLRL = true := by decide +kernel

theorem areaR15RRLLRRLLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRLLRRLLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RRLLRRLLRL boxR15RRLLRRLLRL).symm.trans geometryR15RRLLRRLLRL) hit

def boxR15RRLLRRLLRR : Box := [(4716158501352293,5305678314021329),(432854922452240188,433297062311741966),(3537118876014220,7074237752028440),(-16318180760227671,-14958332363542032),(10629058070547791,10763603109415485),(-13598483966856393,-12238635570170754),(13980556028587607,15044788325876633),(-2719696793371279,-1359848396685640),(483729113960073,2152720621883097)]

def ruleR15RRLLRRLLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 10, 1, 7, 8]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR15RRLLRRLLRR : EfficientHigh.check ruleR15RRLLRRLLRR boxR15RRLLRRLLRR = true := by decide +kernel

theorem areaR15RRLLRRLLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRLLRRLLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RRLLRRLLRR boxR15RRLLRRLLRR).symm.trans geometryR15RRLLRRLLRR) hit

theorem areaR15RRLLRRLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRLLRRLLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15RRLLRRLLR 6 hit with left | right
  · exact areaR15RRLLRRLLRL p w left
  · exact areaR15RRLLRRLLRR p w right

theorem areaR15RRLLRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRLLRRLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15RRLLRRLL 4 hit with left | right
  · exact areaR15RRLLRRLLL p w left
  · exact areaR15RRLLRRLLR p w right

def boxR15RRLLRRLR : Box := [(4716158501352293,5305678314021329),(432854922452240188,433297062311741966),(3537118876014220,7074237752028440),(-14958332363542032,-13598483966856393),(10494513031680097,10763603109415485),(-13598483966856393,-12238635570170754),(12916323731298582,15044788325876633),(-2719696793371279,-1359848396685640),(483729113960073,2152720621883097)]

def boxR15RRLLRRLRL : Box := [(4716158501352293,5305678314021329),(432854922452240188,433297062311741966),(3537118876014220,7074237752028440),(-14958332363542032,-13598483966856393),(10494513031680097,10629058070547791),(-13598483966856393,-12238635570170754),(12916323731298582,15044788325876633),(-2719696793371279,-1359848396685640),(483729113960073,2152720621883097)]

def ruleR15RRLLRRLRL : FullHigh.Rule := .corner [⟨⟨67389634199405056,[0, 2, 6, 1, 8]⟩,.terminal⟩,⟨⟨999876724397056,[0, 2, 6, 1, 4]⟩,.terminal⟩,⟨⟨3668083114125824,[0, 6, 1, 4, 8]⟩,.terminal⟩] .done

theorem geometryR15RRLLRRLRL : EfficientHigh.check ruleR15RRLLRRLRL boxR15RRLLRRLRL = true := by decide +kernel

theorem areaR15RRLLRRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRLLRRLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RRLLRRLRL boxR15RRLLRRLRL).symm.trans geometryR15RRLLRRLRL) hit

def boxR15RRLLRRLRR : Box := [(4716158501352293,5305678314021329),(432854922452240188,433297062311741966),(3537118876014220,7074237752028440),(-14958332363542032,-13598483966856393),(10629058070547791,10763603109415485),(-13598483966856393,-12238635570170754),(12916323731298582,15044788325876633),(-2719696793371279,-1359848396685640),(483729113960073,2152720621883097)]

def boxR15RRLLRRLRRL : Box := [(4716158501352293,5305678314021329),(432854922452240188,433297062311741966),(3537118876014220,7074237752028440),(-14958332363542032,-13598483966856393),(10629058070547791,10763603109415485),(-13598483966856393,-12238635570170754),(12916323731298582,13980556028587607),(-2719696793371279,-1359848396685640),(483729113960073,2152720621883097)]

def ruleR15RRLLRRLRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 10, 1, 4, 8]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR15RRLLRRLRRL : EfficientHigh.check ruleR15RRLLRRLRRL boxR15RRLLRRLRRL = true := by decide +kernel

theorem areaR15RRLLRRLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRLLRRLRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RRLLRRLRRL boxR15RRLLRRLRRL).symm.trans geometryR15RRLLRRLRRL) hit

def boxR15RRLLRRLRRR : Box := [(4716158501352293,5305678314021329),(432854922452240188,433297062311741966),(3537118876014220,7074237752028440),(-14958332363542032,-13598483966856393),(10629058070547791,10763603109415485),(-13598483966856393,-12238635570170754),(13980556028587607,15044788325876633),(-2719696793371279,-1359848396685640),(483729113960073,2152720621883097)]

def ruleR15RRLLRRLRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 10, 1, 7, 8]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR15RRLLRRLRRR : EfficientHigh.check ruleR15RRLLRRLRRR boxR15RRLLRRLRRR = true := by decide +kernel

theorem areaR15RRLLRRLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRLLRRLRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RRLLRRLRRR boxR15RRLLRRLRRR).symm.trans geometryR15RRLLRRLRRR) hit

theorem areaR15RRLLRRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRLLRRLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15RRLLRRLRR 6 hit with left | right
  · exact areaR15RRLLRRLRRL p w left
  · exact areaR15RRLLRRLRRR p w right

theorem areaR15RRLLRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRLLRRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15RRLLRRLR 4 hit with left | right
  · exact areaR15RRLLRRLRL p w left
  · exact areaR15RRLLRRLRR p w right

theorem areaR15RRLLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRLLRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15RRLLRRL 3 hit with left | right
  · exact areaR15RRLLRRLL p w left
  · exact areaR15RRLLRRLR p w right

def boxR15RRLLRRR : Box := [(5305678314021329,5895198126690366),(432854922452240188,433297062311741966),(3537118876014220,7074237752028440),(-16318180760227671,-13598483966856393),(10494513031680097,10763603109415485),(-13598483966856393,-12238635570170754),(12916323731298582,15044788325876633),(-2719696793371279,-1359848396685640),(483729113960073,2152720621883097)]

def ruleR15RRLLRRR : FullHigh.Rule := .corner [⟨⟨67389634199405056,[0, 2, 6, 1, 8]⟩,.terminal⟩,⟨⟨999876724397056,[0, 2, 6, 1, 4]⟩,.terminal⟩,⟨⟨3668083114125824,[0, 6, 1, 4, 8]⟩,.terminal⟩] .done

theorem geometryR15RRLLRRR : EfficientHigh.check ruleR15RRLLRRR boxR15RRLLRRR = true := by decide +kernel

theorem areaR15RRLLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRLLRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RRLLRRR boxR15RRLLRRR).symm.trans geometryR15RRLLRRR) hit

theorem areaR15RRLLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRLLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15RRLLRR 0 hit with left | right
  · exact areaR15RRLLRRL p w left
  · exact areaR15RRLLRRR p w right

theorem areaR15RRLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRLLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15RRLLR 1 hit with left | right
  · exact areaR15RRLLRL p w left
  · exact areaR15RRLLRR p w right

theorem areaR15RRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15RRLL 4 hit with left | right
  · exact areaR15RRLLL p w left
  · exact areaR15RRLLR p w right

def boxR15RRLR : Box := [(4716158501352293,5895198126690366),(432412782592738411,433297062311741966),(3537118876014220,7074237752028440),(-16318180760227671,-13598483966856393),(10225422953944710,10763603109415485),(-13598483966856393,-12238635570170754),(12916323731298582,15044788325876633),(-1359848396685640,0),(483729113960073,2152720621883097)]

def ruleR15RRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 8]⟩,.terminal⟩] .done

theorem geometryR15RRLR : EfficientHigh.check ruleR15RRLR boxR15RRLR = true := by decide +kernel

theorem areaR15RRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RRLR boxR15RRLR).symm.trans geometryR15RRLR) hit

theorem areaR15RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15RRL 7 hit with left | right
  · exact areaR15RRLL p w left
  · exact areaR15RRLR p w right

def boxR15RRR : Box := [(5895198126690366,7074237752028440),(432412782592738411,433297062311741966),(3537118876014220,7074237752028440),(-16318180760227671,-13598483966856393),(10225422953944710,10763603109415485),(-13598483966856393,-12238635570170754),(12916323731298582,15044788325876633),(-2719696793371279,0),(483729113960073,2152720621883097)]

def ruleR15RRR : FullHigh.Rule := .corner [⟨⟨67389634199405056,[0, 2, 6, 1, 8]⟩,.terminal⟩,⟨⟨999876724397056,[0, 2, 6, 1, 4]⟩,.terminal⟩,⟨⟨3668083114125824,[0, 6, 1, 4, 8]⟩,.terminal⟩] .done

theorem geometryR15RRR : EfficientHigh.check ruleR15RRR boxR15RRR = true := by decide +kernel

theorem areaR15RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RRR boxR15RRR).symm.trans geometryR15RRR) hit

theorem areaR15RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15RR 0 hit with left | right
  · exact areaR15RRL p w left
  · exact areaR15RRR p w right

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15R 1 hit with left | right
  · exact areaR15RL p w left
  · exact areaR15RR p w right

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15 4 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : stationaryView.lookup (783,1720,10,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.LateFirstP0783B001
