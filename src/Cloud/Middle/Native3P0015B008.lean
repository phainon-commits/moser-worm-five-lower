import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0015B008
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(0,9432317002704587),(81353734148327062,83122293586334172),(7074237752028440,14148475504056880),(-5439393586742557,0),(0,8610882487532388),(-5439393586742557,0),(12916323731298582,15069044353181679),(-5439393586742557,0),(0,4305441243766194)]

def boxR00L : Box := [(0,9432317002704587),(81353734148327062,83122293586334172),(7074237752028440,14148475504056880),(-5439393586742557,0),(0,4305441243766194),(-5439393586742557,0),(12916323731298582,15069044353181679),(-5439393586742557,0),(0,4305441243766194)]

def ruleR00L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 11, 6, 7]⟩,(.cut 2 6 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR00L : EfficientHigh.check ruleR00L boxR00L = true := by decide +kernel

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00L boxR00L).symm.trans geometryR00L) hit)

def boxR00R : Box := [(0,9432317002704587),(81353734148327062,83122293586334172),(7074237752028440,14148475504056880),(-5439393586742557,0),(4305441243766194,8610882487532388),(-5439393586742557,0),(12916323731298582,15069044353181679),(-5439393586742557,0),(0,4305441243766194)]

def ruleR00R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 1, 6, 7]⟩,.terminal⟩] .done

theorem geometryR00R : EfficientHigh.check ruleR00R boxR00R = true := by decide +kernel

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00R boxR00R).symm.trans geometryR00R) hit)

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 4 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (15,2552,7,0) = some boxR00 := by native_decide

def boxR01 : Box := [(0,9432317002704587),(84890853024341283,91965090776369723),(7074237752028440,10611356628042660),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-13598483966856393,-10878787173485114),(8610882487532388,12916323731298582),(-10878787173485114,-5439393586742557),(1076360310941548,2152720621883097)]

def boxR01L : Box := [(0,9432317002704587),(84890853024341283,91965090776369723),(7074237752028440,10611356628042660),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-13598483966856393,-10878787173485114),(8610882487532388,12916323731298582),(-10878787173485114,-8159090380113836),(1076360310941548,2152720621883097)]

def ruleR01L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 5, 1, 7, 12]⟩,.terminal⟩] .done

theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := by decide +kernel

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit)

def boxR01R : Box := [(0,9432317002704587),(84890853024341283,91965090776369723),(7074237752028440,10611356628042660),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-13598483966856393,-10878787173485114),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(1076360310941548,2152720621883097)]

def ruleR01R : FullHigh.Rule := .corner [⟨⟨27604213819739648,[0, 2, 5, 10, 1, 11, 6, 7]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨18245066294337280,[5, 1, 6, 7, 12, 0, 9]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨16621685294642176,[1, 4, 8, 0, 2, 5]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩,⟨⟨9586628629208832,[5, 1, 4, 7, 0, 2]⟩,(.cut 1 4 true (.side 4 true) .terminal .terminal)⟩] (.branch (1,1) .done .done)

theorem geometryR01R : EfficientHigh.check ruleR01R boxR01R = true := by decide +kernel

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01R boxR01R).symm.trans geometryR01R) hit)

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 7 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (15,2581,0,0) = some boxR01 := by native_decide

def boxR02 : Box := [(0,9432317002704587),(84890853024341283,91965090776369723),(7074237752028440,10611356628042660),(-13598483966856393,-10878787173485114),(4305441243766194,8610882487532388),(-13598483966856393,-10878787173485114),(12916323731298582,13992684042240130),(-5439393586742557,0),(1076360310941548,2152720621883097)]

def boxR02L : Box := [(0,9432317002704587),(84890853024341283,91965090776369723),(7074237752028440,10611356628042660),(-13598483966856393,-10878787173485114),(4305441243766194,8610882487532388),(-13598483966856393,-10878787173485114),(12916323731298582,13992684042240130),(-5439393586742557,-2719696793371279),(1076360310941548,2152720621883097)]

def boxR02LL : Box := [(0,9432317002704587),(84890853024341283,91965090776369723),(7074237752028440,10611356628042660),(-13598483966856393,-10878787173485114),(4305441243766194,6458161865649291),(-13598483966856393,-10878787173485114),(12916323731298582,13992684042240130),(-5439393586742557,-2719696793371279),(1076360310941548,2152720621883097)]

def ruleR02LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 10, 1, 11, 6, 7, 8]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR02LL : EfficientHigh.check ruleR02LL boxR02LL = true := by decide +kernel

theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LL boxR02LL).symm.trans geometryR02LL) hit)

def boxR02LR : Box := [(0,9432317002704587),(84890853024341283,91965090776369723),(7074237752028440,10611356628042660),(-13598483966856393,-10878787173485114),(6458161865649291,8610882487532388),(-13598483966856393,-10878787173485114),(12916323731298582,13992684042240130),(-5439393586742557,-2719696793371279),(1076360310941548,2152720621883097)]

def ruleR02LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 10, 1, 11, 6, 4, 7, 8]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 1 5 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR02LR : EfficientHigh.check ruleR02LR boxR02LR = true := by decide +kernel

theorem areaR02LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LR boxR02LR).symm.trans geometryR02LR) hit)

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02L 4 hit with left | right
  · exact areaR02LL p w left
  · exact areaR02LR p w right

def boxR02R : Box := [(0,9432317002704587),(84890853024341283,91965090776369723),(7074237752028440,10611356628042660),(-13598483966856393,-10878787173485114),(4305441243766194,8610882487532388),(-13598483966856393,-10878787173485114),(12916323731298582,13992684042240130),(-2719696793371279,0),(1076360310941548,2152720621883097)]

def ruleR02R : FullHigh.Rule := .corner [⟨⟨24021619576362752,[5, 1, 11, 6, 7, 8, 0, 9]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨15757764590468864,[5, 1, 6, 7, 8, 9]⟩,.terminal⟩,⟨⟨32278209871096320,[5, 1, 6, 7, 0, 9]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] (.branch (2,3) (.branch (1,1) (.branch (2,1) .done (.branch (1,3) .done .done)) .done) .done)

theorem geometryR02R : EfficientHigh.check ruleR02R boxR02R = true := by decide +kernel

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02R boxR02R).symm.trans geometryR02R) hit)

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 7 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (15,2583,1,0) = some boxR02 := by native_decide

def boxR03 : Box := [(0,9432317002704587),(84890853024341283,91965090776369723),(7074237752028440,10611356628042660),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-13598483966856393,-10878787173485114),(13992684042240130,15069044353181679),(-10878787173485114,-5439393586742557),(1076360310941548,2152720621883097)]

def boxR03L : Box := [(0,9432317002704587),(84890853024341283,91965090776369723),(7074237752028440,10611356628042660),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-13598483966856393,-10878787173485114),(13992684042240130,15069044353181679),(-10878787173485114,-8159090380113836),(1076360310941548,2152720621883097)]

def boxR03LL : Box := [(0,9432317002704587),(84890853024341283,91965090776369723),(7074237752028440,10611356628042660),(-21757574346970227,-19037877553598949),(4305441243766194,8610882487532388),(-13598483966856393,-10878787173485114),(13992684042240130,15069044353181679),(-10878787173485114,-8159090380113836),(1076360310941548,2152720621883097)]

def boxR03LLL : Box := [(0,9432317002704587),(84890853024341283,91965090776369723),(7074237752028440,10611356628042660),(-21757574346970227,-19037877553598949),(4305441243766194,6458161865649291),(-13598483966856393,-10878787173485114),(13992684042240130,15069044353181679),(-10878787173485114,-8159090380113836),(1076360310941548,2152720621883097)]

def ruleR03LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 3, 1, 6, 7, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR03LLL : EfficientHigh.check ruleR03LLL boxR03LLL = true := by decide +kernel

theorem areaR03LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LLL boxR03LLL).symm.trans geometryR03LLL) hit)

def boxR03LLR : Box := [(0,9432317002704587),(84890853024341283,91965090776369723),(7074237752028440,10611356628042660),(-21757574346970227,-19037877553598949),(6458161865649291,8610882487532388),(-13598483966856393,-10878787173485114),(13992684042240130,15069044353181679),(-10878787173485114,-8159090380113836),(1076360310941548,2152720621883097)]

def ruleR03LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 5, 10, 1, 6, 7, 4, 12]⟩,(.cut 3 8 true (.side 1 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR03LLR : EfficientHigh.check ruleR03LLR boxR03LLR = true := by decide +kernel

theorem areaR03LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LLR boxR03LLR).symm.trans geometryR03LLR) hit)

theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03LL 4 hit with left | right
  · exact areaR03LLL p w left
  · exact areaR03LLR p w right

def boxR03LR : Box := [(0,9432317002704587),(84890853024341283,91965090776369723),(7074237752028440,10611356628042660),(-19037877553598949,-16318180760227671),(4305441243766194,8610882487532388),(-13598483966856393,-10878787173485114),(13992684042240130,15069044353181679),(-10878787173485114,-8159090380113836),(1076360310941548,2152720621883097)]

def boxR03LRL : Box := [(0,9432317002704587),(84890853024341283,91965090776369723),(7074237752028440,10611356628042660),(-19037877553598949,-16318180760227671),(4305441243766194,6458161865649291),(-13598483966856393,-10878787173485114),(13992684042240130,15069044353181679),(-10878787173485114,-8159090380113836),(1076360310941548,2152720621883097)]

def ruleR03LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 3, 1, 6, 7, 12]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR03LRL : EfficientHigh.check ruleR03LRL boxR03LRL = true := by decide +kernel

theorem areaR03LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LRL boxR03LRL).symm.trans geometryR03LRL) hit)

def boxR03LRR : Box := [(0,9432317002704587),(84890853024341283,91965090776369723),(7074237752028440,10611356628042660),(-19037877553598949,-16318180760227671),(6458161865649291,8610882487532388),(-13598483966856393,-10878787173485114),(13992684042240130,15069044353181679),(-10878787173485114,-8159090380113836),(1076360310941548,2152720621883097)]

def ruleR03LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 5, 10, 1, 6, 7, 12]⟩,(.rotate 7 .terminal)⟩] .done

theorem geometryR03LRR : EfficientHigh.check ruleR03LRR boxR03LRR = true := by decide +kernel

theorem areaR03LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LRR boxR03LRR).symm.trans geometryR03LRR) hit)

theorem areaR03LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03LR 4 hit with left | right
  · exact areaR03LRL p w left
  · exact areaR03LRR p w right

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03L 3 hit with left | right
  · exact areaR03LL p w left
  · exact areaR03LR p w right

def boxR03R : Box := [(0,9432317002704587),(84890853024341283,91965090776369723),(7074237752028440,10611356628042660),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-13598483966856393,-10878787173485114),(13992684042240130,15069044353181679),(-8159090380113836,-5439393586742557),(1076360310941548,2152720621883097)]

def boxR03RL : Box := [(0,9432317002704587),(84890853024341283,91965090776369723),(7074237752028440,10611356628042660),(-21757574346970227,-19037877553598949),(4305441243766194,8610882487532388),(-13598483966856393,-10878787173485114),(13992684042240130,15069044353181679),(-8159090380113836,-5439393586742557),(1076360310941548,2152720621883097)]

def boxR03RLL : Box := [(0,9432317002704587),(84890853024341283,91965090776369723),(7074237752028440,10611356628042660),(-21757574346970227,-19037877553598949),(4305441243766194,6458161865649291),(-13598483966856393,-10878787173485114),(13992684042240130,15069044353181679),(-8159090380113836,-5439393586742557),(1076360310941548,2152720621883097)]

def ruleR03RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 3, 10, 1, 6, 7, 4, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal (.cut 2 5 true (.side 9 true) .terminal .terminal))⟩] .done

theorem geometryR03RLL : EfficientHigh.check ruleR03RLL boxR03RLL = true := by decide +kernel

theorem areaR03RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RLL boxR03RLL).symm.trans geometryR03RLL) hit)

def boxR03RLR : Box := [(0,9432317002704587),(84890853024341283,91965090776369723),(7074237752028440,10611356628042660),(-21757574346970227,-19037877553598949),(6458161865649291,8610882487532388),(-13598483966856393,-10878787173485114),(13992684042240130,15069044353181679),(-8159090380113836,-5439393586742557),(1076360310941548,2152720621883097)]

def ruleR03RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 5, 10, 1, 6, 7, 4, 12]⟩,(.cut 0 4 true (.side 5 true) .terminal .terminal)⟩] (.branch (0,3) (.branch (1,0) (.branch (0,0) .done (.branch (2,0) .done (.branch (2,3) .done (.branch (0,1) .done .done)))) .done) .done)

theorem geometryR03RLR : EfficientHigh.check ruleR03RLR boxR03RLR = true := by decide +kernel

theorem areaR03RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RLR boxR03RLR).symm.trans geometryR03RLR) hit)

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03RL 4 hit with left | right
  · exact areaR03RLL p w left
  · exact areaR03RLR p w right

def boxR03RR : Box := [(0,9432317002704587),(84890853024341283,91965090776369723),(7074237752028440,10611356628042660),(-19037877553598949,-16318180760227671),(4305441243766194,8610882487532388),(-13598483966856393,-10878787173485114),(13992684042240130,15069044353181679),(-8159090380113836,-5439393586742557),(1076360310941548,2152720621883097)]

def boxR03RRL : Box := [(0,9432317002704587),(84890853024341283,91965090776369723),(7074237752028440,10611356628042660),(-19037877553598949,-16318180760227671),(4305441243766194,6458161865649291),(-13598483966856393,-10878787173485114),(13992684042240130,15069044353181679),(-8159090380113836,-5439393586742557),(1076360310941548,2152720621883097)]

def ruleR03RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 3, 1, 6, 7, 8, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR03RRL : EfficientHigh.check ruleR03RRL boxR03RRL = true := by decide +kernel

theorem areaR03RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RRL boxR03RRL).symm.trans geometryR03RRL) hit)

def boxR03RRR : Box := [(0,9432317002704587),(84890853024341283,91965090776369723),(7074237752028440,10611356628042660),(-19037877553598949,-16318180760227671),(6458161865649291,8610882487532388),(-13598483966856393,-10878787173485114),(13992684042240130,15069044353181679),(-8159090380113836,-5439393586742557),(1076360310941548,2152720621883097)]

def ruleR03RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 5, 10, 1, 6, 7, 8, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal (.cut 2 5 true (.side 9 true) .terminal .terminal))⟩] .done

theorem geometryR03RRR : EfficientHigh.check ruleR03RRR boxR03RRR = true := by decide +kernel

theorem areaR03RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RRR boxR03RRR).symm.trans geometryR03RRR) hit)

theorem areaR03RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03RR 4 hit with left | right
  · exact areaR03RRL p w left
  · exact areaR03RRR p w right

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03R 3 hit with left | right
  · exact areaR03RL p w left
  · exact areaR03RR p w right

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 7 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (15,2584,0,0) = some boxR03 := by native_decide

def boxR04 : Box := [(0,9432317002704587),(84890853024341283,91965090776369723),(7074237752028440,10611356628042660),(-16318180760227671,-13598483966856393),(4305441243766194,8610882487532388),(-16318180760227671,-10878787173485114),(13992684042240130,15069044353181679),(-10878787173485114,-5439393586742557),(1076360310941548,2152720621883097)]

def boxR04L : Box := [(0,9432317002704587),(84890853024341283,91965090776369723),(7074237752028440,10611356628042660),(-16318180760227671,-13598483966856393),(4305441243766194,8610882487532388),(-16318180760227671,-13598483966856393),(13992684042240130,15069044353181679),(-10878787173485114,-5439393586742557),(1076360310941548,2152720621883097)]

def ruleR04L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[5, 1, 6, 7, 8, 0]⟩,.terminal⟩] .done

theorem geometryR04L : EfficientHigh.check ruleR04L boxR04L = true := by decide +kernel

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04L boxR04L).symm.trans geometryR04L) hit)

def boxR04R : Box := [(0,9432317002704587),(84890853024341283,91965090776369723),(7074237752028440,10611356628042660),(-16318180760227671,-13598483966856393),(4305441243766194,8610882487532388),(-13598483966856393,-10878787173485114),(13992684042240130,15069044353181679),(-10878787173485114,-5439393586742557),(1076360310941548,2152720621883097)]

def boxR04RL : Box := [(0,9432317002704587),(84890853024341283,91965090776369723),(7074237752028440,10611356628042660),(-16318180760227671,-13598483966856393),(4305441243766194,8610882487532388),(-13598483966856393,-10878787173485114),(13992684042240130,15069044353181679),(-10878787173485114,-8159090380113836),(1076360310941548,2152720621883097)]

def boxR04RLL : Box := [(0,9432317002704587),(84890853024341283,91965090776369723),(7074237752028440,10611356628042660),(-16318180760227671,-13598483966856393),(4305441243766194,6458161865649291),(-13598483966856393,-10878787173485114),(13992684042240130,15069044353181679),(-10878787173485114,-8159090380113836),(1076360310941548,2152720621883097)]

def ruleR04RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 3, 1, 6, 7, 12]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR04RLL : EfficientHigh.check ruleR04RLL boxR04RLL = true := by decide +kernel

theorem areaR04RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RLL boxR04RLL).symm.trans geometryR04RLL) hit)

def boxR04RLR : Box := [(0,9432317002704587),(84890853024341283,91965090776369723),(7074237752028440,10611356628042660),(-16318180760227671,-13598483966856393),(6458161865649291,8610882487532388),(-13598483966856393,-10878787173485114),(13992684042240130,15069044353181679),(-10878787173485114,-8159090380113836),(1076360310941548,2152720621883097)]

def ruleR04RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 5, 10, 1, 6, 7, 12]⟩,(.rotate 7 .terminal)⟩] .done

theorem geometryR04RLR : EfficientHigh.check ruleR04RLR boxR04RLR = true := by decide +kernel

theorem areaR04RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RLR boxR04RLR).symm.trans geometryR04RLR) hit)

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04RL 4 hit with left | right
  · exact areaR04RLL p w left
  · exact areaR04RLR p w right

def boxR04RR : Box := [(0,9432317002704587),(84890853024341283,91965090776369723),(7074237752028440,10611356628042660),(-16318180760227671,-13598483966856393),(4305441243766194,8610882487532388),(-13598483966856393,-10878787173485114),(13992684042240130,15069044353181679),(-8159090380113836,-5439393586742557),(1076360310941548,2152720621883097)]

def boxR04RRL : Box := [(0,9432317002704587),(84890853024341283,91965090776369723),(7074237752028440,10611356628042660),(-16318180760227671,-13598483966856393),(4305441243766194,6458161865649291),(-13598483966856393,-10878787173485114),(13992684042240130,15069044353181679),(-8159090380113836,-5439393586742557),(1076360310941548,2152720621883097)]

def ruleR04RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 3, 1, 6, 7, 8, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR04RRL : EfficientHigh.check ruleR04RRL boxR04RRL = true := by decide +kernel

theorem areaR04RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRL boxR04RRL).symm.trans geometryR04RRL) hit)

def boxR04RRR : Box := [(0,9432317002704587),(84890853024341283,91965090776369723),(7074237752028440,10611356628042660),(-16318180760227671,-13598483966856393),(6458161865649291,8610882487532388),(-13598483966856393,-10878787173485114),(13992684042240130,15069044353181679),(-8159090380113836,-5439393586742557),(1076360310941548,2152720621883097)]

def ruleR04RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 5, 10, 1, 6, 7, 8, 12]⟩,(.cut 1 6 true (.side 5 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR04RRR : EfficientHigh.check ruleR04RRR boxR04RRR = true := by decide +kernel

theorem areaR04RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRR boxR04RRR).symm.trans geometryR04RRR) hit)

theorem areaR04RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04RR 4 hit with left | right
  · exact areaR04RRL p w left
  · exact areaR04RRR p w right

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04R 7 hit with left | right
  · exact areaR04RL p w left
  · exact areaR04RR p w right

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 5 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (15,2584,1,0) = some boxR04 := by native_decide

def boxR05 : Box := [(0,9432317002704587),(84890853024341283,91965090776369723),(7074237752028440,10611356628042660),(-13598483966856393,-10878787173485114),(4305441243766194,8610882487532388),(-16318180760227671,-10878787173485114),(13992684042240130,15069044353181679),(-10878787173485114,-5439393586742557),(1076360310941548,2152720621883097)]

def boxR05L : Box := [(0,9432317002704587),(84890853024341283,91965090776369723),(7074237752028440,10611356628042660),(-13598483966856393,-10878787173485114),(4305441243766194,8610882487532388),(-16318180760227671,-13598483966856393),(13992684042240130,15069044353181679),(-10878787173485114,-5439393586742557),(1076360310941548,2152720621883097)]

def ruleR05L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[5, 1, 6, 7, 8, 0]⟩,.terminal⟩] .done

theorem geometryR05L : EfficientHigh.check ruleR05L boxR05L = true := by decide +kernel

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05L boxR05L).symm.trans geometryR05L) hit)

def boxR05R : Box := [(0,9432317002704587),(84890853024341283,91965090776369723),(7074237752028440,10611356628042660),(-13598483966856393,-10878787173485114),(4305441243766194,8610882487532388),(-13598483966856393,-10878787173485114),(13992684042240130,15069044353181679),(-10878787173485114,-5439393586742557),(1076360310941548,2152720621883097)]

def boxR05RL : Box := [(0,9432317002704587),(84890853024341283,91965090776369723),(7074237752028440,10611356628042660),(-13598483966856393,-10878787173485114),(4305441243766194,8610882487532388),(-13598483966856393,-10878787173485114),(13992684042240130,15069044353181679),(-10878787173485114,-8159090380113836),(1076360310941548,2152720621883097)]

def boxR05RLL : Box := [(0,9432317002704587),(84890853024341283,91965090776369723),(7074237752028440,10611356628042660),(-13598483966856393,-10878787173485114),(4305441243766194,6458161865649291),(-13598483966856393,-10878787173485114),(13992684042240130,15069044353181679),(-10878787173485114,-8159090380113836),(1076360310941548,2152720621883097)]

def ruleR05RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 3, 1, 6, 7, 12]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR05RLL : EfficientHigh.check ruleR05RLL boxR05RLL = true := by decide +kernel

theorem areaR05RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RLL boxR05RLL).symm.trans geometryR05RLL) hit)

def boxR05RLR : Box := [(0,9432317002704587),(84890853024341283,91965090776369723),(7074237752028440,10611356628042660),(-13598483966856393,-10878787173485114),(6458161865649291,8610882487532388),(-13598483966856393,-10878787173485114),(13992684042240130,15069044353181679),(-10878787173485114,-8159090380113836),(1076360310941548,2152720621883097)]

def ruleR05RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 5, 10, 1, 6, 7, 12]⟩,(.rotate 7 .terminal)⟩] .done

theorem geometryR05RLR : EfficientHigh.check ruleR05RLR boxR05RLR = true := by decide +kernel

theorem areaR05RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RLR boxR05RLR).symm.trans geometryR05RLR) hit)

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05RL 4 hit with left | right
  · exact areaR05RLL p w left
  · exact areaR05RLR p w right

def boxR05RR : Box := [(0,9432317002704587),(84890853024341283,91965090776369723),(7074237752028440,10611356628042660),(-13598483966856393,-10878787173485114),(4305441243766194,8610882487532388),(-13598483966856393,-10878787173485114),(13992684042240130,15069044353181679),(-8159090380113836,-5439393586742557),(1076360310941548,2152720621883097)]

def boxR05RRL : Box := [(0,9432317002704587),(84890853024341283,91965090776369723),(7074237752028440,10611356628042660),(-13598483966856393,-10878787173485114),(4305441243766194,6458161865649291),(-13598483966856393,-10878787173485114),(13992684042240130,15069044353181679),(-8159090380113836,-5439393586742557),(1076360310941548,2152720621883097)]

def ruleR05RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 3, 1, 6, 7, 8, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR05RRL : EfficientHigh.check ruleR05RRL boxR05RRL = true := by decide +kernel

theorem areaR05RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RRL boxR05RRL).symm.trans geometryR05RRL) hit)

def boxR05RRR : Box := [(0,9432317002704587),(84890853024341283,91965090776369723),(7074237752028440,10611356628042660),(-13598483966856393,-10878787173485114),(6458161865649291,8610882487532388),(-13598483966856393,-10878787173485114),(13992684042240130,15069044353181679),(-8159090380113836,-5439393586742557),(1076360310941548,2152720621883097)]

def ruleR05RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 5, 10, 1, 6, 7, 8, 12]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR05RRR : EfficientHigh.check ruleR05RRR boxR05RRR = true := by decide +kernel

theorem areaR05RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RRR boxR05RRR).symm.trans geometryR05RRR) hit)

theorem areaR05RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05RR 4 hit with left | right
  · exact areaR05RRL p w left
  · exact areaR05RRR p w right

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05R 7 hit with left | right
  · exact areaR05RL p w left
  · exact areaR05RR p w right

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 5 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (15,2584,2,0) = some boxR05 := by native_decide

def boxR06 : Box := [(0,9432317002704587),(84890853024341283,91965090776369723),(7074237752028440,10611356628042660),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-13598483966856393,-10878787173485114),(13992684042240130,15069044353181679),(-5439393586742557,0),(1076360310941548,2152720621883097)]

def boxR06L : Box := [(0,9432317002704587),(84890853024341283,91965090776369723),(7074237752028440,10611356628042660),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-13598483966856393,-10878787173485114),(13992684042240130,15069044353181679),(-5439393586742557,-2719696793371279),(1076360310941548,2152720621883097)]

def boxR06LL : Box := [(0,9432317002704587),(84890853024341283,91965090776369723),(7074237752028440,10611356628042660),(-21757574346970227,-19037877553598949),(4305441243766194,8610882487532388),(-13598483966856393,-10878787173485114),(13992684042240130,15069044353181679),(-5439393586742557,-2719696793371279),(1076360310941548,2152720621883097)]

def boxR06LLL : Box := [(0,9432317002704587),(84890853024341283,91965090776369723),(7074237752028440,10611356628042660),(-21757574346970227,-19037877553598949),(4305441243766194,6458161865649291),(-13598483966856393,-10878787173485114),(13992684042240130,15069044353181679),(-5439393586742557,-2719696793371279),(1076360310941548,2152720621883097)]

def ruleR06LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 3, 10, 1, 11, 6, 7, 4, 8, 0]⟩,(.cut 0 5 true (.side 3 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 7 true) .terminal .terminal))⟩] .done

theorem geometryR06LLL : EfficientHigh.check ruleR06LLL boxR06LLL = true := by decide +kernel

theorem areaR06LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LLL boxR06LLL).symm.trans geometryR06LLL) hit)

def boxR06LLR : Box := [(0,9432317002704587),(84890853024341283,91965090776369723),(7074237752028440,10611356628042660),(-21757574346970227,-19037877553598949),(6458161865649291,8610882487532388),(-13598483966856393,-10878787173485114),(13992684042240130,15069044353181679),(-5439393586742557,-2719696793371279),(1076360310941548,2152720621883097)]

def ruleR06LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 5, 10, 1, 11, 6, 7, 4, 8, 0]⟩,(.cut 3 8 true (.side 11 true) (.cut 2 5 true (.side 7 true) .terminal .terminal) (.cut 0 3 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR06LLR : EfficientHigh.check ruleR06LLR boxR06LLR = true := by decide +kernel

theorem areaR06LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LLR boxR06LLR).symm.trans geometryR06LLR) hit)

theorem areaR06LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06LL 4 hit with left | right
  · exact areaR06LLL p w left
  · exact areaR06LLR p w right

def boxR06LR : Box := [(0,9432317002704587),(84890853024341283,91965090776369723),(7074237752028440,10611356628042660),(-19037877553598949,-16318180760227671),(4305441243766194,8610882487532388),(-13598483966856393,-10878787173485114),(13992684042240130,15069044353181679),(-5439393586742557,-2719696793371279),(1076360310941548,2152720621883097)]

def boxR06LRL : Box := [(0,9432317002704587),(84890853024341283,91965090776369723),(7074237752028440,10611356628042660),(-19037877553598949,-16318180760227671),(4305441243766194,6458161865649291),(-13598483966856393,-10878787173485114),(13992684042240130,15069044353181679),(-5439393586742557,-2719696793371279),(1076360310941548,2152720621883097)]

def ruleR06LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 10, 1, 11, 6, 7, 8]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 1 4 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR06LRL : EfficientHigh.check ruleR06LRL boxR06LRL = true := by decide +kernel

theorem areaR06LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LRL boxR06LRL).symm.trans geometryR06LRL) hit)

def boxR06LRR : Box := [(0,9432317002704587),(84890853024341283,91965090776369723),(7074237752028440,10611356628042660),(-19037877553598949,-16318180760227671),(6458161865649291,8610882487532388),(-13598483966856393,-10878787173485114),(13992684042240130,15069044353181679),(-5439393586742557,-2719696793371279),(1076360310941548,2152720621883097)]

def ruleR06LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 10, 1, 11, 6, 7, 8]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 1 4 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR06LRR : EfficientHigh.check ruleR06LRR boxR06LRR = true := by decide +kernel

theorem areaR06LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LRR boxR06LRR).symm.trans geometryR06LRR) hit)

theorem areaR06LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06LR 4 hit with left | right
  · exact areaR06LRL p w left
  · exact areaR06LRR p w right

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06L 3 hit with left | right
  · exact areaR06LL p w left
  · exact areaR06LR p w right

def boxR06R : Box := [(0,9432317002704587),(84890853024341283,91965090776369723),(7074237752028440,10611356628042660),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-13598483966856393,-10878787173485114),(13992684042240130,15069044353181679),(-2719696793371279,0),(1076360310941548,2152720621883097)]

def boxR06RL : Box := [(0,9432317002704587),(84890853024341283,91965090776369723),(7074237752028440,10611356628042660),(-21757574346970227,-19037877553598949),(4305441243766194,8610882487532388),(-13598483966856393,-10878787173485114),(13992684042240130,15069044353181679),(-2719696793371279,0),(1076360310941548,2152720621883097)]

def ruleR06RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 10, 1, 11, 6, 7, 4, 8]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩] (.branch (0,1) .done (.branch (0,3) (.branch (1,1) (.branch (0,0) .done (.branch (2,0) (.branch (2,3) .done (.branch (2,1) .done (.branch (1,3) .done .done))) .done)) .done) .done))

theorem geometryR06RL : EfficientHigh.check ruleR06RL boxR06RL = true := by decide +kernel

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RL boxR06RL).symm.trans geometryR06RL) hit)

def boxR06RR : Box := [(0,9432317002704587),(84890853024341283,91965090776369723),(7074237752028440,10611356628042660),(-19037877553598949,-16318180760227671),(4305441243766194,8610882487532388),(-13598483966856393,-10878787173485114),(13992684042240130,15069044353181679),(-2719696793371279,0),(1076360310941548,2152720621883097)]

def boxR06RRL : Box := [(0,9432317002704587),(84890853024341283,91965090776369723),(7074237752028440,10611356628042660),(-19037877553598949,-16318180760227671),(4305441243766194,6458161865649291),(-13598483966856393,-10878787173485114),(13992684042240130,15069044353181679),(-2719696793371279,0),(1076360310941548,2152720621883097)]

def ruleR06RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 10, 1, 11, 6, 7, 8]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 1 4 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR06RRL : EfficientHigh.check ruleR06RRL boxR06RRL = true := by decide +kernel

theorem areaR06RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRL boxR06RRL).symm.trans geometryR06RRL) hit)

def boxR06RRR : Box := [(0,9432317002704587),(84890853024341283,91965090776369723),(7074237752028440,10611356628042660),(-19037877553598949,-16318180760227671),(6458161865649291,8610882487532388),(-13598483966856393,-10878787173485114),(13992684042240130,15069044353181679),(-2719696793371279,0),(1076360310941548,2152720621883097)]

def ruleR06RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 10, 1, 11, 6, 7, 8]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 1 4 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR06RRR : EfficientHigh.check ruleR06RRR boxR06RRR = true := by decide +kernel

theorem areaR06RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRR boxR06RRR).symm.trans geometryR06RRR) hit)

theorem areaR06RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06RR 4 hit with left | right
  · exact areaR06RRL p w left
  · exact areaR06RRR p w right

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06R 3 hit with left | right
  · exact areaR06RL p w left
  · exact areaR06RR p w right

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 7 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (15,2584,3,0) = some boxR06 := by native_decide

def boxR07 : Box := [(0,9432317002704587),(84890853024341283,91965090776369723),(7074237752028440,10611356628042660),(-16318180760227671,-13598483966856393),(4305441243766194,8610882487532388),(-16318180760227671,-10878787173485114),(13992684042240130,15069044353181679),(-5439393586742557,0),(1076360310941548,2152720621883097)]

def boxR07L : Box := [(0,9432317002704587),(84890853024341283,91965090776369723),(7074237752028440,10611356628042660),(-16318180760227671,-13598483966856393),(4305441243766194,8610882487532388),(-16318180760227671,-13598483966856393),(13992684042240130,15069044353181679),(-5439393586742557,0),(1076360310941548,2152720621883097)]

def ruleR07L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[5, 1, 6, 7, 8, 0]⟩,.terminal⟩] .done

theorem geometryR07L : EfficientHigh.check ruleR07L boxR07L = true := by decide +kernel

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07L boxR07L).symm.trans geometryR07L) hit)

def boxR07R : Box := [(0,9432317002704587),(84890853024341283,91965090776369723),(7074237752028440,10611356628042660),(-16318180760227671,-13598483966856393),(4305441243766194,8610882487532388),(-13598483966856393,-10878787173485114),(13992684042240130,15069044353181679),(-5439393586742557,0),(1076360310941548,2152720621883097)]

def boxR07RL : Box := [(0,9432317002704587),(84890853024341283,91965090776369723),(7074237752028440,10611356628042660),(-16318180760227671,-13598483966856393),(4305441243766194,8610882487532388),(-13598483966856393,-10878787173485114),(13992684042240130,15069044353181679),(-5439393586742557,-2719696793371279),(1076360310941548,2152720621883097)]

def boxR07RLL : Box := [(0,9432317002704587),(84890853024341283,91965090776369723),(7074237752028440,10611356628042660),(-16318180760227671,-13598483966856393),(4305441243766194,6458161865649291),(-13598483966856393,-10878787173485114),(13992684042240130,15069044353181679),(-5439393586742557,-2719696793371279),(1076360310941548,2152720621883097)]

def ruleR07RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 10, 1, 11, 6, 7, 8]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR07RLL : EfficientHigh.check ruleR07RLL boxR07RLL = true := by decide +kernel

theorem areaR07RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RLL boxR07RLL).symm.trans geometryR07RLL) hit)

def boxR07RLR : Box := [(0,9432317002704587),(84890853024341283,91965090776369723),(7074237752028440,10611356628042660),(-16318180760227671,-13598483966856393),(6458161865649291,8610882487532388),(-13598483966856393,-10878787173485114),(13992684042240130,15069044353181679),(-5439393586742557,-2719696793371279),(1076360310941548,2152720621883097)]

def ruleR07RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 10, 1, 11, 6, 7, 8]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 1 4 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR07RLR : EfficientHigh.check ruleR07RLR boxR07RLR = true := by decide +kernel

theorem areaR07RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RLR boxR07RLR).symm.trans geometryR07RLR) hit)

theorem areaR07RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07RL 4 hit with left | right
  · exact areaR07RLL p w left
  · exact areaR07RLR p w right

def boxR07RR : Box := [(0,9432317002704587),(84890853024341283,91965090776369723),(7074237752028440,10611356628042660),(-16318180760227671,-13598483966856393),(4305441243766194,8610882487532388),(-13598483966856393,-10878787173485114),(13992684042240130,15069044353181679),(-2719696793371279,0),(1076360310941548,2152720621883097)]

def boxR07RRL : Box := [(0,9432317002704587),(84890853024341283,91965090776369723),(7074237752028440,10611356628042660),(-16318180760227671,-13598483966856393),(4305441243766194,6458161865649291),(-13598483966856393,-10878787173485114),(13992684042240130,15069044353181679),(-2719696793371279,0),(1076360310941548,2152720621883097)]

def ruleR07RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 10, 1, 11, 6, 7, 8]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 1 4 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR07RRL : EfficientHigh.check ruleR07RRL boxR07RRL = true := by decide +kernel

theorem areaR07RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RRL boxR07RRL).symm.trans geometryR07RRL) hit)

def boxR07RRR : Box := [(0,9432317002704587),(84890853024341283,91965090776369723),(7074237752028440,10611356628042660),(-16318180760227671,-13598483966856393),(6458161865649291,8610882487532388),(-13598483966856393,-10878787173485114),(13992684042240130,15069044353181679),(-2719696793371279,0),(1076360310941548,2152720621883097)]

def ruleR07RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 10, 1, 11, 6, 7, 8]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 1 4 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR07RRR : EfficientHigh.check ruleR07RRR boxR07RRR = true := by decide +kernel

theorem areaR07RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RRR boxR07RRR).symm.trans geometryR07RRR) hit)

theorem areaR07RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07RR 4 hit with left | right
  · exact areaR07RRL p w left
  · exact areaR07RRR p w right

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07R 7 hit with left | right
  · exact areaR07RL p w left
  · exact areaR07RR p w right

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 5 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (15,2584,4,0) = some boxR07 := by native_decide

def boxR08 : Box := [(0,9432317002704587),(84890853024341283,91965090776369723),(7074237752028440,10611356628042660),(-13598483966856393,-10878787173485114),(4305441243766194,8610882487532388),(-16318180760227671,-10878787173485114),(13992684042240130,15069044353181679),(-5439393586742557,0),(1076360310941548,2152720621883097)]

def boxR08L : Box := [(0,9432317002704587),(84890853024341283,91965090776369723),(7074237752028440,10611356628042660),(-13598483966856393,-10878787173485114),(4305441243766194,8610882487532388),(-16318180760227671,-13598483966856393),(13992684042240130,15069044353181679),(-5439393586742557,0),(1076360310941548,2152720621883097)]

def ruleR08L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[5, 1, 6, 7, 8, 0]⟩,.terminal⟩] .done

theorem geometryR08L : EfficientHigh.check ruleR08L boxR08L = true := by decide +kernel

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08L boxR08L).symm.trans geometryR08L) hit)

def boxR08R : Box := [(0,9432317002704587),(84890853024341283,91965090776369723),(7074237752028440,10611356628042660),(-13598483966856393,-10878787173485114),(4305441243766194,8610882487532388),(-13598483966856393,-10878787173485114),(13992684042240130,15069044353181679),(-5439393586742557,0),(1076360310941548,2152720621883097)]

def boxR08RL : Box := [(0,9432317002704587),(84890853024341283,91965090776369723),(7074237752028440,10611356628042660),(-13598483966856393,-10878787173485114),(4305441243766194,8610882487532388),(-13598483966856393,-10878787173485114),(13992684042240130,15069044353181679),(-5439393586742557,-2719696793371279),(1076360310941548,2152720621883097)]

def boxR08RLL : Box := [(0,9432317002704587),(84890853024341283,91965090776369723),(7074237752028440,10611356628042660),(-13598483966856393,-10878787173485114),(4305441243766194,6458161865649291),(-13598483966856393,-10878787173485114),(13992684042240130,15069044353181679),(-5439393586742557,-2719696793371279),(1076360310941548,2152720621883097)]

def ruleR08RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 10, 1, 11, 6, 7, 8]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR08RLL : EfficientHigh.check ruleR08RLL boxR08RLL = true := by decide +kernel

theorem areaR08RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RLL boxR08RLL).symm.trans geometryR08RLL) hit)

def boxR08RLR : Box := [(0,9432317002704587),(84890853024341283,91965090776369723),(7074237752028440,10611356628042660),(-13598483966856393,-10878787173485114),(6458161865649291,8610882487532388),(-13598483966856393,-10878787173485114),(13992684042240130,15069044353181679),(-5439393586742557,-2719696793371279),(1076360310941548,2152720621883097)]

def ruleR08RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 10, 1, 11, 6, 7, 8]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 1 4 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR08RLR : EfficientHigh.check ruleR08RLR boxR08RLR = true := by decide +kernel

theorem areaR08RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RLR boxR08RLR).symm.trans geometryR08RLR) hit)

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08RL 4 hit with left | right
  · exact areaR08RLL p w left
  · exact areaR08RLR p w right

def boxR08RR : Box := [(0,9432317002704587),(84890853024341283,91965090776369723),(7074237752028440,10611356628042660),(-13598483966856393,-10878787173485114),(4305441243766194,8610882487532388),(-13598483966856393,-10878787173485114),(13992684042240130,15069044353181679),(-2719696793371279,0),(1076360310941548,2152720621883097)]

def boxR08RRL : Box := [(0,9432317002704587),(84890853024341283,91965090776369723),(7074237752028440,10611356628042660),(-13598483966856393,-10878787173485114),(4305441243766194,6458161865649291),(-13598483966856393,-10878787173485114),(13992684042240130,15069044353181679),(-2719696793371279,0),(1076360310941548,2152720621883097)]

def ruleR08RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 10, 1, 11, 6, 7, 8]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 1 4 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR08RRL : EfficientHigh.check ruleR08RRL boxR08RRL = true := by decide +kernel

theorem areaR08RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RRL boxR08RRL).symm.trans geometryR08RRL) hit)

def boxR08RRR : Box := [(0,9432317002704587),(84890853024341283,91965090776369723),(7074237752028440,10611356628042660),(-13598483966856393,-10878787173485114),(6458161865649291,8610882487532388),(-13598483966856393,-10878787173485114),(13992684042240130,15069044353181679),(-2719696793371279,0),(1076360310941548,2152720621883097)]

def ruleR08RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 10, 1, 11, 6, 7, 8]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 1 4 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR08RRR : EfficientHigh.check ruleR08RRR boxR08RRR = true := by decide +kernel

theorem areaR08RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RRR boxR08RRR).symm.trans geometryR08RRR) hit)

theorem areaR08RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08RR 4 hit with left | right
  · exact areaR08RRL p w left
  · exact areaR08RRR p w right

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08R 7 hit with left | right
  · exact areaR08RL p w left
  · exact areaR08RR p w right

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 5 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (15,2584,5,0) = some boxR08 := by native_decide

def boxR09 : Box := [(0,4716158501352293),(84890853024341283,91965090776369723),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(7534522176590839,8610882487532388),(-10878787173485114,-9518938776799475),(12916323731298582,13992684042240130),(-5439393586742557,-2719696793371279),(1076360310941548,2152720621883097)]

def boxR09L : Box := [(0,4716158501352293),(84890853024341283,88427971900355503),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(7534522176590839,8610882487532388),(-10878787173485114,-9518938776799475),(12916323731298582,13992684042240130),(-5439393586742557,-2719696793371279),(1076360310941548,2152720621883097)]

def boxR09LL : Box := [(0,4716158501352293),(84890853024341283,88427971900355503),(7074237752028440,10611356628042660),(-13598483966856393,-10878787173485114),(7534522176590839,8610882487532388),(-10878787173485114,-9518938776799475),(12916323731298582,13992684042240130),(-5439393586742557,-2719696793371279),(1076360310941548,2152720621883097)]

def ruleR09LL : FullHigh.Rule := .corner [⟨⟨25706279372134912,[0, 2, 5, 10, 1, 6, 7]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨22373133805011456,[5, 1, 6, 7, 0, 9]⟩,.terminal⟩,⟨⟨20115403192633600,[0, 2, 5, 1, 4]⟩,.terminal⟩,⟨⟨3862777668147968,[0, 9, 5, 1, 7]⟩,.terminal⟩] (.branch (2,1) .done (.branch (0,3) .done .done))

theorem geometryR09LL : EfficientHigh.check ruleR09LL boxR09LL = true := by decide +kernel

theorem areaR09LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LL boxR09LL).symm.trans geometryR09LL) hit)

def boxR09LR : Box := [(0,4716158501352293),(84890853024341283,88427971900355503),(10611356628042660,14148475504056880),(-13598483966856393,-10878787173485114),(7534522176590839,8610882487532388),(-10878787173485114,-9518938776799475),(12916323731298582,13992684042240130),(-5439393586742557,-2719696793371279),(1076360310941548,2152720621883097)]

def ruleR09LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 1, 7]⟩,.terminal⟩] .done

theorem geometryR09LR : EfficientHigh.check ruleR09LR boxR09LR = true := by decide +kernel

theorem areaR09LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LR boxR09LR).symm.trans geometryR09LR) hit)

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09L 2 hit with left | right
  · exact areaR09LL p w left
  · exact areaR09LR p w right

def boxR09R : Box := [(0,4716158501352293),(88427971900355503,91965090776369723),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(7534522176590839,8610882487532388),(-10878787173485114,-9518938776799475),(12916323731298582,13992684042240130),(-5439393586742557,-2719696793371279),(1076360310941548,2152720621883097)]

def ruleR09R : FullHigh.Rule := .corner [⟨⟨25706279372134912,[0, 2, 5, 10, 1, 6, 7]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨22373133805011456,[5, 1, 6, 7, 0, 9]⟩,.terminal⟩,⟨⟨20115403192633600,[0, 2, 5, 1, 4]⟩,.terminal⟩,⟨⟨3862777668147968,[0, 9, 5, 1, 7]⟩,.terminal⟩] (.branch (2,1) .done (.branch (0,3) (.branch (1,0) .done .done) .done))

theorem geometryR09R : EfficientHigh.check ruleR09R boxR09R = true := by decide +kernel

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09R boxR09R).symm.trans geometryR09R) hit)

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 1 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (15,2604,0,0) = some boxR09 := by native_decide

def boxR10 : Box := [(0,9432317002704587),(88427971900355503,91965090776369723),(7074237752028440,10611356628042660),(-21757574346970227,-19037877553598949),(4305441243766194,8610882487532388),(-10878787173485114,-8159090380113836),(12916323731298582,17221764975064777),(-2719696793371279,-1359848396685640),(3229080932824645,4305441243766194)]

def boxR10L : Box := [(0,9432317002704587),(88427971900355503,91965090776369723),(7074237752028440,10611356628042660),(-21757574346970227,-19037877553598949),(4305441243766194,8610882487532388),(-10878787173485114,-8159090380113836),(12916323731298582,15069044353181679),(-2719696793371279,-1359848396685640),(3229080932824645,4305441243766194)]

def ruleR10L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 5, 1, 11, 6, 7, 4, 0]⟩,(.cut 1 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR10L : EfficientHigh.check ruleR10L boxR10L = true := by decide +kernel

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10L boxR10L).symm.trans geometryR10L) hit)

def boxR10R : Box := [(0,9432317002704587),(88427971900355503,91965090776369723),(7074237752028440,10611356628042660),(-21757574346970227,-19037877553598949),(4305441243766194,8610882487532388),(-10878787173485114,-8159090380113836),(15069044353181679,17221764975064777),(-2719696793371279,-1359848396685640),(3229080932824645,4305441243766194)]

def ruleR10R : FullHigh.Rule := .corner [⟨⟨30407343151084288,[0, 5, 1, 6, 7]⟩,.terminal⟩,⟨⟨41650250886843648,[0, 5, 1, 11, 7]⟩,.terminal⟩] .done

theorem geometryR10R : EfficientHigh.check ruleR10R boxR10R = true := by decide +kernel

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10R boxR10R).symm.trans geometryR10R) hit)

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 6 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (15,2679,0,0) = some boxR10 := by native_decide

def boxR11 : Box := [(0,9432317002704587),(88427971900355503,91965090776369723),(7074237752028440,10611356628042660),(-19037877553598949,-16318180760227671),(4305441243766194,8610882487532388),(-10878787173485114,-8159090380113836),(12916323731298582,17221764975064777),(-2719696793371279,-1359848396685640),(3229080932824645,4305441243766194)]

def boxR11L : Box := [(0,9432317002704587),(88427971900355503,91965090776369723),(7074237752028440,10611356628042660),(-19037877553598949,-16318180760227671),(4305441243766194,8610882487532388),(-10878787173485114,-8159090380113836),(12916323731298582,15069044353181679),(-2719696793371279,-1359848396685640),(3229080932824645,4305441243766194)]

def ruleR11L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 1, 11, 6, 7, 4]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR11L : EfficientHigh.check ruleR11L boxR11L = true := by decide +kernel

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11L boxR11L).symm.trans geometryR11L) hit)

def boxR11R : Box := [(0,9432317002704587),(88427971900355503,91965090776369723),(7074237752028440,10611356628042660),(-19037877553598949,-16318180760227671),(4305441243766194,8610882487532388),(-10878787173485114,-8159090380113836),(15069044353181679,17221764975064777),(-2719696793371279,-1359848396685640),(3229080932824645,4305441243766194)]

def ruleR11R : FullHigh.Rule := .corner [⟨⟨30407343151084288,[0, 5, 1, 6, 7]⟩,.terminal⟩,⟨⟨41650250886843648,[0, 5, 1, 11, 7]⟩,.terminal⟩] .done

theorem geometryR11R : EfficientHigh.check ruleR11R boxR11R = true := by decide +kernel

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11R boxR11R).symm.trans geometryR11R) hit)

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 6 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (15,2679,1,0) = some boxR11 := by native_decide

def boxR12 : Box := [(0,9432317002704587),(88427971900355503,91965090776369723),(7074237752028440,10611356628042660),(-16318180760227671,-13598483966856393),(4305441243766194,8610882487532388),(-10878787173485114,-8159090380113836),(12916323731298582,17221764975064777),(-2719696793371279,-1359848396685640),(3229080932824645,4305441243766194)]

def boxR12L : Box := [(0,9432317002704587),(88427971900355503,91965090776369723),(7074237752028440,10611356628042660),(-16318180760227671,-13598483966856393),(4305441243766194,8610882487532388),(-10878787173485114,-8159090380113836),(12916323731298582,15069044353181679),(-2719696793371279,-1359848396685640),(3229080932824645,4305441243766194)]

def ruleR12L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 1, 11, 6, 7]⟩,.terminal⟩] .done

theorem geometryR12L : EfficientHigh.check ruleR12L boxR12L = true := by decide +kernel

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12L boxR12L).symm.trans geometryR12L) hit)

def boxR12R : Box := [(0,9432317002704587),(88427971900355503,91965090776369723),(7074237752028440,10611356628042660),(-16318180760227671,-13598483966856393),(4305441243766194,8610882487532388),(-10878787173485114,-8159090380113836),(15069044353181679,17221764975064777),(-2719696793371279,-1359848396685640),(3229080932824645,4305441243766194)]

def ruleR12R : FullHigh.Rule := .corner [⟨⟨30407343151084288,[0, 5, 1, 6, 7]⟩,.terminal⟩,⟨⟨41650250886843648,[0, 5, 1, 11, 7]⟩,.terminal⟩] .done

theorem geometryR12R : EfficientHigh.check ruleR12R boxR12R = true := by decide +kernel

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12R boxR12R).symm.trans geometryR12R) hit)

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 6 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (15,2679,2,0) = some boxR12 := by native_decide

def boxR13 : Box := [(0,9432317002704587),(88427971900355503,91965090776369723),(7074237752028440,10611356628042660),(-13598483966856393,-10878787173485114),(4305441243766194,8610882487532388),(-10878787173485114,-8159090380113836),(12916323731298582,17221764975064777),(-2719696793371279,-1359848396685640),(3229080932824645,4305441243766194)]

def boxR13L : Box := [(0,9432317002704587),(88427971900355503,91965090776369723),(7074237752028440,10611356628042660),(-13598483966856393,-10878787173485114),(4305441243766194,8610882487532388),(-10878787173485114,-8159090380113836),(12916323731298582,15069044353181679),(-2719696793371279,-1359848396685640),(3229080932824645,4305441243766194)]

def ruleR13L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 1, 11, 6, 7]⟩,.terminal⟩] .done

theorem geometryR13L : EfficientHigh.check ruleR13L boxR13L = true := by decide +kernel

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13L boxR13L).symm.trans geometryR13L) hit)

def boxR13R : Box := [(0,9432317002704587),(88427971900355503,91965090776369723),(7074237752028440,10611356628042660),(-13598483966856393,-10878787173485114),(4305441243766194,8610882487532388),(-10878787173485114,-8159090380113836),(15069044353181679,17221764975064777),(-2719696793371279,-1359848396685640),(3229080932824645,4305441243766194)]

def ruleR13R : FullHigh.Rule := .corner [⟨⟨30407343151084288,[0, 5, 1, 6, 7]⟩,.terminal⟩,⟨⟨41650250886843648,[0, 5, 1, 11, 7]⟩,.terminal⟩] .done

theorem geometryR13R : EfficientHigh.check ruleR13R boxR13R = true := by decide +kernel

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13R boxR13R).symm.trans geometryR13R) hit)

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 6 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (15,2679,3,0) = some boxR13 := by native_decide

def boxR14 : Box := [(0,4716158501352293),(99039328528398163,113187804032455044),(7074237752028440,14148475504056880),(-10878787173485114,-5439393586742557),(6458161865649291,8610882487532388),(-21757574346970227,-10878787173485114),(12916323731298582,15069044353181679),(-10878787173485114,-5439393586742557),(0,4305441243766194)]

def boxR14L : Box := [(0,4716158501352293),(99039328528398163,113187804032455044),(7074237752028440,14148475504056880),(-10878787173485114,-5439393586742557),(6458161865649291,8610882487532388),(-21757574346970227,-16318180760227671),(12916323731298582,15069044353181679),(-10878787173485114,-5439393586742557),(0,4305441243766194)]

def ruleR14L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 3, 1, 4, 7, 8]⟩,(.cut 1 4 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR14L : EfficientHigh.check ruleR14L boxR14L = true := by decide +kernel

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14L boxR14L).symm.trans geometryR14L) hit)

def boxR14R : Box := [(0,4716158501352293),(99039328528398163,113187804032455044),(7074237752028440,14148475504056880),(-10878787173485114,-5439393586742557),(6458161865649291,8610882487532388),(-16318180760227671,-10878787173485114),(12916323731298582,15069044353181679),(-10878787173485114,-5439393586742557),(0,4305441243766194)]

def boxR14RL : Box := [(0,4716158501352293),(99039328528398163,106113566280426603),(7074237752028440,14148475504056880),(-10878787173485114,-5439393586742557),(6458161865649291,8610882487532388),(-16318180760227671,-10878787173485114),(12916323731298582,15069044353181679),(-10878787173485114,-5439393586742557),(0,4305441243766194)]

def boxR14RLL : Box := [(0,4716158501352293),(99039328528398163,106113566280426603),(7074237752028440,14148475504056880),(-10878787173485114,-8159090380113836),(6458161865649291,8610882487532388),(-16318180760227671,-10878787173485114),(12916323731298582,15069044353181679),(-10878787173485114,-5439393586742557),(0,4305441243766194)]

theorem exactR14RLL : native3View.lookup (15,2726,0,0) = some boxR14RLL := by native_decide

theorem areaR14RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(15,2726,0,0),boxR14RLL,exactR14RLL,hit⟩

def boxR14RLR : Box := [(0,4716158501352293),(99039328528398163,106113566280426603),(7074237752028440,14148475504056880),(-8159090380113836,-5439393586742557),(6458161865649291,8610882487532388),(-16318180760227671,-10878787173485114),(12916323731298582,15069044353181679),(-10878787173485114,-5439393586742557),(0,4305441243766194)]

def ruleR14RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 6, 4, 7]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR14RLR : EfficientHigh.check ruleR14RLR boxR14RLR = true := by decide +kernel

theorem areaR14RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RLR boxR14RLR).symm.trans geometryR14RLR) hit)

theorem areaR14RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14RL 3 hit with left | right
  · exact areaR14RLL p w left
  · exact areaR14RLR p w right

def boxR14RR : Box := [(0,4716158501352293),(106113566280426603,113187804032455044),(7074237752028440,14148475504056880),(-10878787173485114,-5439393586742557),(6458161865649291,8610882487532388),(-16318180760227671,-10878787173485114),(12916323731298582,15069044353181679),(-10878787173485114,-5439393586742557),(0,4305441243766194)]

def ruleR14RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 6, 4, 7]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR14RR : EfficientHigh.check ruleR14RR boxR14RR = true := by decide +kernel

theorem areaR14RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RR boxR14RR).symm.trans geometryR14RR) hit)

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14R 1 hit with left | right
  · exact areaR14RL p w left
  · exact areaR14RR p w right

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 5 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (15,2726,0,0) = some boxR14 := by native_decide

def boxR15 : Box := [(0,4716158501352293),(99039328528398163,113187804032455044),(7074237752028440,14148475504056880),(-10878787173485114,-5439393586742557),(6458161865649291,8610882487532388),(-21757574346970227,-10878787173485114),(12916323731298582,15069044353181679),(-5439393586742557,0),(0,4305441243766194)]

def boxR15L : Box := [(0,4716158501352293),(99039328528398163,113187804032455044),(7074237752028440,14148475504056880),(-10878787173485114,-5439393586742557),(6458161865649291,8610882487532388),(-21757574346970227,-16318180760227671),(12916323731298582,15069044353181679),(-5439393586742557,0),(0,4305441243766194)]

def ruleR15L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[8, 2, 1, 4, 7]⟩,.terminal⟩] .done

theorem geometryR15L : EfficientHigh.check ruleR15L boxR15L = true := by decide +kernel

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15L boxR15L).symm.trans geometryR15L) hit)

def boxR15R : Box := [(0,4716158501352293),(99039328528398163,113187804032455044),(7074237752028440,14148475504056880),(-10878787173485114,-5439393586742557),(6458161865649291,8610882487532388),(-16318180760227671,-10878787173485114),(12916323731298582,15069044353181679),(-5439393586742557,0),(0,4305441243766194)]

def boxR15RL : Box := [(0,4716158501352293),(99039328528398163,106113566280426603),(7074237752028440,14148475504056880),(-10878787173485114,-5439393586742557),(6458161865649291,8610882487532388),(-16318180760227671,-10878787173485114),(12916323731298582,15069044353181679),(-5439393586742557,0),(0,4305441243766194)]

def boxR15RLL : Box := [(0,4716158501352293),(99039328528398163,106113566280426603),(7074237752028440,14148475504056880),(-10878787173485114,-8159090380113836),(6458161865649291,8610882487532388),(-16318180760227671,-10878787173485114),(12916323731298582,15069044353181679),(-5439393586742557,0),(0,4305441243766194)]

theorem exactR15RLL : native3View.lookup (15,2726,1,0) = some boxR15RLL := by native_decide

theorem areaR15RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(15,2726,1,0),boxR15RLL,exactR15RLL,hit⟩

def boxR15RLR : Box := [(0,4716158501352293),(99039328528398163,106113566280426603),(7074237752028440,14148475504056880),(-8159090380113836,-5439393586742557),(6458161865649291,8610882487532388),(-16318180760227671,-10878787173485114),(12916323731298582,15069044353181679),(-5439393586742557,0),(0,4305441243766194)]

def ruleR15RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 6, 4, 7]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR15RLR : EfficientHigh.check ruleR15RLR boxR15RLR = true := by decide +kernel

theorem areaR15RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RLR boxR15RLR).symm.trans geometryR15RLR) hit)

theorem areaR15RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15RL 3 hit with left | right
  · exact areaR15RLL p w left
  · exact areaR15RLR p w right

def boxR15RR : Box := [(0,4716158501352293),(106113566280426603,113187804032455044),(7074237752028440,14148475504056880),(-10878787173485114,-5439393586742557),(6458161865649291,8610882487532388),(-16318180760227671,-10878787173485114),(12916323731298582,15069044353181679),(-5439393586742557,0),(0,4305441243766194)]

def ruleR15RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 6, 4, 7]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR15RR : EfficientHigh.check ruleR15RR boxR15RR = true := by decide +kernel

theorem areaR15RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RR boxR15RR).symm.trans geometryR15RR) hit)

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15R 1 hit with left | right
  · exact areaR15RL p w left
  · exact areaR15RR p w right

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 5 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (15,2726,1,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0015B008
