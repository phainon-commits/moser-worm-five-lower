import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0270B013
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(7074237752028440,9432317002704587),(120262041784483484,127336279536511924),(10611356628042660,14148475504056880),(-23117422743655867,-21757574346970227),(8610882487532388,9687242798473936),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-8159090380113836,-6799241983428197),(2152720621883097,3229080932824645)]

def boxR00L : Box := [(7074237752028440,9432317002704587),(120262041784483484,127336279536511924),(10611356628042660,14148475504056880),(-23117422743655867,-21757574346970227),(8610882487532388,9687242798473936),(-21757574346970227,-19037877553598949),(8610882487532388,12916323731298582),(-8159090380113836,-6799241983428197),(2152720621883097,3229080932824645)]

def ruleR00L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 1, 11, 4, 7]⟩,.terminal⟩] .done

theorem geometryR00L : EfficientHigh.check ruleR00L boxR00L = true := by decide +kernel

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00L boxR00L).symm.trans geometryR00L) hit)

def boxR00R : Box := [(7074237752028440,9432317002704587),(120262041784483484,127336279536511924),(10611356628042660,14148475504056880),(-23117422743655867,-21757574346970227),(8610882487532388,9687242798473936),(-19037877553598949,-16318180760227671),(8610882487532388,12916323731298582),(-8159090380113836,-6799241983428197),(2152720621883097,3229080932824645)]

def boxR00RL : Box := [(7074237752028440,9432317002704587),(120262041784483484,127336279536511924),(10611356628042660,14148475504056880),(-23117422743655867,-21757574346970227),(8610882487532388,9687242798473936),(-19037877553598949,-16318180760227671),(8610882487532388,10763603109415485),(-8159090380113836,-6799241983428197),(2152720621883097,3229080932824645)]

def ruleR00RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 5, 1, 11, 6, 4, 7]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR00RL : EfficientHigh.check ruleR00RL boxR00RL = true := by decide +kernel

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RL boxR00RL).symm.trans geometryR00RL) hit)

def boxR00RR : Box := [(7074237752028440,9432317002704587),(120262041784483484,127336279536511924),(10611356628042660,14148475504056880),(-23117422743655867,-21757574346970227),(8610882487532388,9687242798473936),(-19037877553598949,-16318180760227671),(10763603109415485,12916323731298582),(-8159090380113836,-6799241983428197),(2152720621883097,3229080932824645)]

def ruleR00RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 1, 11, 6, 4, 7]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR00RR : EfficientHigh.check ruleR00RR boxR00RR = true := by decide +kernel

theorem areaR00RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RR boxR00RR).symm.trans geometryR00RR) hit)

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00R 6 hit with left | right
  · exact areaR00RL p w left
  · exact areaR00RR p w right

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 5 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (270,4079,0,0) = some boxR00 := by native_decide

def boxR01 : Box := [(4716158501352293,7074237752028440),(113187804032455044,127336279536511924),(10611356628042660,14148475504056880),(-23117422743655867,-21757574346970227),(9687242798473936,10763603109415485),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-8159090380113836,-6799241983428197),(3229080932824645,4305441243766194)]

def boxR01L : Box := [(4716158501352293,7074237752028440),(113187804032455044,120262041784483484),(10611356628042660,14148475504056880),(-23117422743655867,-21757574346970227),(9687242798473936,10763603109415485),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-8159090380113836,-6799241983428197),(3229080932824645,4305441243766194)]

def boxR01LL : Box := [(4716158501352293,7074237752028440),(113187804032455044,120262041784483484),(10611356628042660,14148475504056880),(-23117422743655867,-21757574346970227),(9687242798473936,10763603109415485),(-21757574346970227,-19037877553598949),(8610882487532388,12916323731298582),(-8159090380113836,-6799241983428197),(3229080932824645,4305441243766194)]

def ruleR01LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 5, 1, 11, 4, 7]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR01LL : EfficientHigh.check ruleR01LL boxR01LL = true := by decide +kernel

theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LL boxR01LL).symm.trans geometryR01LL) hit)

def boxR01LR : Box := [(4716158501352293,7074237752028440),(113187804032455044,120262041784483484),(10611356628042660,14148475504056880),(-23117422743655867,-21757574346970227),(9687242798473936,10763603109415485),(-19037877553598949,-16318180760227671),(8610882487532388,12916323731298582),(-8159090380113836,-6799241983428197),(3229080932824645,4305441243766194)]

def boxR01LRL : Box := [(4716158501352293,7074237752028440),(113187804032455044,120262041784483484),(10611356628042660,14148475504056880),(-23117422743655867,-21757574346970227),(9687242798473936,10763603109415485),(-19037877553598949,-16318180760227671),(8610882487532388,10763603109415485),(-8159090380113836,-6799241983428197),(3229080932824645,4305441243766194)]

def ruleR01LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 5, 1, 11, 4, 7]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR01LRL : EfficientHigh.check ruleR01LRL boxR01LRL = true := by decide +kernel

theorem areaR01LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LRL boxR01LRL).symm.trans geometryR01LRL) hit)

def boxR01LRR : Box := [(4716158501352293,7074237752028440),(113187804032455044,120262041784483484),(10611356628042660,14148475504056880),(-23117422743655867,-21757574346970227),(9687242798473936,10763603109415485),(-19037877553598949,-16318180760227671),(10763603109415485,12916323731298582),(-8159090380113836,-6799241983428197),(3229080932824645,4305441243766194)]

def ruleR01LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 9, 5, 1, 11, 6, 4, 7]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR01LRR : EfficientHigh.check ruleR01LRR boxR01LRR = true := by decide +kernel

theorem areaR01LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LRR boxR01LRR).symm.trans geometryR01LRR) hit)

theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01LR 6 hit with left | right
  · exact areaR01LRL p w left
  · exact areaR01LRR p w right

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 5 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right

def boxR01R : Box := [(4716158501352293,7074237752028440),(120262041784483484,127336279536511924),(10611356628042660,14148475504056880),(-23117422743655867,-21757574346970227),(9687242798473936,10763603109415485),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-8159090380113836,-6799241983428197),(3229080932824645,4305441243766194)]

def boxR01RL : Box := [(4716158501352293,7074237752028440),(120262041784483484,127336279536511924),(10611356628042660,14148475504056880),(-23117422743655867,-21757574346970227),(9687242798473936,10763603109415485),(-21757574346970227,-19037877553598949),(8610882487532388,12916323731298582),(-8159090380113836,-6799241983428197),(3229080932824645,4305441243766194)]

def ruleR01RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 1, 11, 4, 7]⟩,.terminal⟩] .done

theorem geometryR01RL : EfficientHigh.check ruleR01RL boxR01RL = true := by decide +kernel

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RL boxR01RL).symm.trans geometryR01RL) hit)

def boxR01RR : Box := [(4716158501352293,7074237752028440),(120262041784483484,127336279536511924),(10611356628042660,14148475504056880),(-23117422743655867,-21757574346970227),(9687242798473936,10763603109415485),(-19037877553598949,-16318180760227671),(8610882487532388,12916323731298582),(-8159090380113836,-6799241983428197),(3229080932824645,4305441243766194)]

def ruleR01RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 5, 1, 11, 6, 4, 7]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR01RR : EfficientHigh.check ruleR01RR boxR01RR = true := by decide +kernel

theorem areaR01RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RR boxR01RR).symm.trans geometryR01RR) hit)

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01R 5 hit with left | right
  · exact areaR01RL p w left
  · exact areaR01RR p w right

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 1 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (270,4084,0,0) = some boxR01 := by native_decide

def boxR02 : Box := [(4716158501352293,7074237752028440),(113187804032455044,127336279536511924),(10611356628042660,14148475504056880),(-23117422743655867,-21757574346970227),(9687242798473936,10763603109415485),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-8159090380113836,-6799241983428197),(3229080932824645,4305441243766194)]

def boxR02L : Box := [(4716158501352293,7074237752028440),(113187804032455044,120262041784483484),(10611356628042660,14148475504056880),(-23117422743655867,-21757574346970227),(9687242798473936,10763603109415485),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-8159090380113836,-6799241983428197),(3229080932824645,4305441243766194)]

def ruleR02L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 5, 1, 11, 6, 4]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := by decide +kernel

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit)

def boxR02R : Box := [(4716158501352293,7074237752028440),(120262041784483484,127336279536511924),(10611356628042660,14148475504056880),(-23117422743655867,-21757574346970227),(9687242798473936,10763603109415485),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-8159090380113836,-6799241983428197),(3229080932824645,4305441243766194)]

def boxR02RL : Box := [(4716158501352293,7074237752028440),(120262041784483484,127336279536511924),(10611356628042660,14148475504056880),(-23117422743655867,-21757574346970227),(9687242798473936,10763603109415485),(-16318180760227671,-13598483966856393),(8610882487532388,12916323731298582),(-8159090380113836,-6799241983428197),(3229080932824645,4305441243766194)]

def boxR02RLL : Box := [(4716158501352293,7074237752028440),(120262041784483484,127336279536511924),(10611356628042660,14148475504056880),(-23117422743655867,-21757574346970227),(9687242798473936,10763603109415485),(-16318180760227671,-13598483966856393),(8610882487532388,10763603109415485),(-8159090380113836,-6799241983428197),(3229080932824645,4305441243766194)]

def ruleR02RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 8, 5, 1, 11, 6, 4]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR02RLL : EfficientHigh.check ruleR02RLL boxR02RLL = true := by decide +kernel

theorem areaR02RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RLL boxR02RLL).symm.trans geometryR02RLL) hit)

def boxR02RLR : Box := [(4716158501352293,7074237752028440),(120262041784483484,127336279536511924),(10611356628042660,14148475504056880),(-23117422743655867,-21757574346970227),(9687242798473936,10763603109415485),(-16318180760227671,-13598483966856393),(10763603109415485,12916323731298582),(-8159090380113836,-6799241983428197),(3229080932824645,4305441243766194)]

def ruleR02RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 1, 11, 6, 4]⟩,.terminal⟩] .done

theorem geometryR02RLR : EfficientHigh.check ruleR02RLR boxR02RLR = true := by decide +kernel

theorem areaR02RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RLR boxR02RLR).symm.trans geometryR02RLR) hit)

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02RL 6 hit with left | right
  · exact areaR02RLL p w left
  · exact areaR02RLR p w right

def boxR02RR : Box := [(4716158501352293,7074237752028440),(120262041784483484,127336279536511924),(10611356628042660,14148475504056880),(-23117422743655867,-21757574346970227),(9687242798473936,10763603109415485),(-13598483966856393,-10878787173485114),(8610882487532388,12916323731298582),(-8159090380113836,-6799241983428197),(3229080932824645,4305441243766194)]

def ruleR02RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 5, 1, 6, 4]⟩,.terminal⟩] .done

theorem geometryR02RR : EfficientHigh.check ruleR02RR boxR02RR = true := by decide +kernel

theorem areaR02RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RR boxR02RR).symm.trans geometryR02RR) hit)

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02R 5 hit with left | right
  · exact areaR02RL p w left
  · exact areaR02RR p w right

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 1 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (270,4084,1,0) = some boxR02 := by native_decide

def boxR03 : Box := [(4716158501352293,7074237752028440),(127336279536511924,134410517288540364),(10611356628042660,14148475504056880),(-23117422743655867,-21757574346970227),(8610882487532388,9687242798473936),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(1076360310941548,2152720621883097)]

def boxR03L : Box := [(4716158501352293,7074237752028440),(127336279536511924,134410517288540364),(10611356628042660,14148475504056880),(-23117422743655867,-21757574346970227),(8610882487532388,9687242798473936),(-21757574346970227,-19037877553598949),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(1076360310941548,2152720621883097)]

def ruleR03L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 1, 4, 7]⟩,.terminal⟩] .done

theorem geometryR03L : EfficientHigh.check ruleR03L boxR03L = true := by decide +kernel

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03L boxR03L).symm.trans geometryR03L) hit)

def boxR03R : Box := [(4716158501352293,7074237752028440),(127336279536511924,134410517288540364),(10611356628042660,14148475504056880),(-23117422743655867,-21757574346970227),(8610882487532388,9687242798473936),(-19037877553598949,-16318180760227671),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(1076360310941548,2152720621883097)]

def boxR03RL : Box := [(4716158501352293,7074237752028440),(127336279536511924,134410517288540364),(10611356628042660,14148475504056880),(-23117422743655867,-21757574346970227),(8610882487532388,9687242798473936),(-19037877553598949,-16318180760227671),(8610882487532388,10763603109415485),(-6799241983428197,-5439393586742557),(1076360310941548,2152720621883097)]

def ruleR03RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 9, 8, 1, 11, 6, 4, 7]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR03RL : EfficientHigh.check ruleR03RL boxR03RL = true := by decide +kernel

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RL boxR03RL).symm.trans geometryR03RL) hit)

def boxR03RR : Box := [(4716158501352293,7074237752028440),(127336279536511924,134410517288540364),(10611356628042660,14148475504056880),(-23117422743655867,-21757574346970227),(8610882487532388,9687242798473936),(-19037877553598949,-16318180760227671),(10763603109415485,12916323731298582),(-6799241983428197,-5439393586742557),(1076360310941548,2152720621883097)]

def ruleR03RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 9, 1, 11, 6, 4, 7]⟩,(.cut 1 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR03RR : EfficientHigh.check ruleR03RR boxR03RR = true := by decide +kernel

theorem areaR03RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RR boxR03RR).symm.trans geometryR03RR) hit)

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03R 6 hit with left | right
  · exact areaR03RL p w left
  · exact areaR03RR p w right

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 5 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (270,4101,0,0) = some boxR03 := by native_decide

def boxR04 : Box := [(2358079250676146,4716158501352293),(113187804032455044,127336279536511924),(10611356628042660,14148475504056880),(-23117422743655867,-21757574346970227),(9687242798473936,10763603109415485),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(3229080932824645,4305441243766194)]

def boxR04L : Box := [(2358079250676146,4716158501352293),(113187804032455044,120262041784483484),(10611356628042660,14148475504056880),(-23117422743655867,-21757574346970227),(9687242798473936,10763603109415485),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(3229080932824645,4305441243766194)]

def boxR04LL : Box := [(2358079250676146,4716158501352293),(113187804032455044,120262041784483484),(10611356628042660,14148475504056880),(-23117422743655867,-21757574346970227),(9687242798473936,10763603109415485),(-21757574346970227,-19037877553598949),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(3229080932824645,4305441243766194)]

def ruleR04LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 9, 5, 1, 11, 4, 7]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR04LL : EfficientHigh.check ruleR04LL boxR04LL = true := by decide +kernel

theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LL boxR04LL).symm.trans geometryR04LL) hit)

def boxR04LR : Box := [(2358079250676146,4716158501352293),(113187804032455044,120262041784483484),(10611356628042660,14148475504056880),(-23117422743655867,-21757574346970227),(9687242798473936,10763603109415485),(-19037877553598949,-16318180760227671),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(3229080932824645,4305441243766194)]

def boxR04LRL : Box := [(2358079250676146,4716158501352293),(113187804032455044,120262041784483484),(10611356628042660,14148475504056880),(-23117422743655867,-21757574346970227),(9687242798473936,10763603109415485),(-19037877553598949,-16318180760227671),(8610882487532388,10763603109415485),(-6799241983428197,-5439393586742557),(3229080932824645,4305441243766194)]

def ruleR04LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 9, 5, 1, 11, 4, 7]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR04LRL : EfficientHigh.check ruleR04LRL boxR04LRL = true := by decide +kernel

theorem areaR04LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LRL boxR04LRL).symm.trans geometryR04LRL) hit)

def boxR04LRR : Box := [(2358079250676146,4716158501352293),(113187804032455044,120262041784483484),(10611356628042660,14148475504056880),(-23117422743655867,-21757574346970227),(9687242798473936,10763603109415485),(-19037877553598949,-16318180760227671),(10763603109415485,12916323731298582),(-6799241983428197,-5439393586742557),(3229080932824645,4305441243766194)]

def ruleR04LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 9, 5, 1, 11, 6, 4, 7]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR04LRR : EfficientHigh.check ruleR04LRR boxR04LRR = true := by decide +kernel

theorem areaR04LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LRR boxR04LRR).symm.trans geometryR04LRR) hit)

theorem areaR04LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04LR 6 hit with left | right
  · exact areaR04LRL p w left
  · exact areaR04LRR p w right

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04L 5 hit with left | right
  · exact areaR04LL p w left
  · exact areaR04LR p w right

def boxR04R : Box := [(2358079250676146,4716158501352293),(120262041784483484,127336279536511924),(10611356628042660,14148475504056880),(-23117422743655867,-21757574346970227),(9687242798473936,10763603109415485),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(3229080932824645,4305441243766194)]

def boxR04RL : Box := [(2358079250676146,4716158501352293),(120262041784483484,127336279536511924),(10611356628042660,14148475504056880),(-23117422743655867,-21757574346970227),(9687242798473936,10763603109415485),(-21757574346970227,-19037877553598949),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(3229080932824645,4305441243766194)]

def ruleR04RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 9, 1, 11, 4, 7]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR04RL : EfficientHigh.check ruleR04RL boxR04RL = true := by decide +kernel

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RL boxR04RL).symm.trans geometryR04RL) hit)

def boxR04RR : Box := [(2358079250676146,4716158501352293),(120262041784483484,127336279536511924),(10611356628042660,14148475504056880),(-23117422743655867,-21757574346970227),(9687242798473936,10763603109415485),(-19037877553598949,-16318180760227671),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(3229080932824645,4305441243766194)]

def boxR04RRL : Box := [(2358079250676146,4716158501352293),(120262041784483484,127336279536511924),(10611356628042660,14148475504056880),(-23117422743655867,-21757574346970227),(9687242798473936,10763603109415485),(-19037877553598949,-16318180760227671),(8610882487532388,10763603109415485),(-6799241983428197,-5439393586742557),(3229080932824645,4305441243766194)]

def ruleR04RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 9, 8, 5, 1, 11, 4, 7]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR04RRL : EfficientHigh.check ruleR04RRL boxR04RRL = true := by decide +kernel

theorem areaR04RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRL boxR04RRL).symm.trans geometryR04RRL) hit)

def boxR04RRR : Box := [(2358079250676146,4716158501352293),(120262041784483484,127336279536511924),(10611356628042660,14148475504056880),(-23117422743655867,-21757574346970227),(9687242798473936,10763603109415485),(-19037877553598949,-16318180760227671),(10763603109415485,12916323731298582),(-6799241983428197,-5439393586742557),(3229080932824645,4305441243766194)]

def ruleR04RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 9, 1, 11, 6, 4, 7]⟩,(.cut 2 6 true (.side 11 true) .terminal .terminal)⟩] .done

theorem geometryR04RRR : EfficientHigh.check ruleR04RRR boxR04RRR = true := by decide +kernel

theorem areaR04RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRR boxR04RRR).symm.trans geometryR04RRR) hit)

theorem areaR04RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04RR 6 hit with left | right
  · exact areaR04RRL p w left
  · exact areaR04RRR p w right

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04R 5 hit with left | right
  · exact areaR04RL p w left
  · exact areaR04RR p w right

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 1 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (270,4118,0,0) = some boxR04 := by native_decide

def boxR05 : Box := [(2358079250676146,4716158501352293),(113187804032455044,127336279536511924),(10611356628042660,14148475504056880),(-23117422743655867,-21757574346970227),(9687242798473936,10763603109415485),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(3229080932824645,4305441243766194)]

def boxR05L : Box := [(2358079250676146,4716158501352293),(113187804032455044,120262041784483484),(10611356628042660,14148475504056880),(-23117422743655867,-21757574346970227),(9687242798473936,10763603109415485),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(3229080932824645,4305441243766194)]

def ruleR05L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 9, 5, 1, 11, 6, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR05L : EfficientHigh.check ruleR05L boxR05L = true := by decide +kernel

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05L boxR05L).symm.trans geometryR05L) hit)

def boxR05R : Box := [(2358079250676146,4716158501352293),(120262041784483484,127336279536511924),(10611356628042660,14148475504056880),(-23117422743655867,-21757574346970227),(9687242798473936,10763603109415485),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(3229080932824645,4305441243766194)]

def boxR05RL : Box := [(2358079250676146,4716158501352293),(120262041784483484,127336279536511924),(10611356628042660,14148475504056880),(-23117422743655867,-21757574346970227),(9687242798473936,10763603109415485),(-16318180760227671,-13598483966856393),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(3229080932824645,4305441243766194)]

def boxR05RLL : Box := [(2358079250676146,4716158501352293),(120262041784483484,127336279536511924),(10611356628042660,14148475504056880),(-23117422743655867,-21757574346970227),(9687242798473936,10763603109415485),(-16318180760227671,-13598483966856393),(8610882487532388,10763603109415485),(-6799241983428197,-5439393586742557),(3229080932824645,4305441243766194)]

theorem exactR05RLL : native3View.lookup (270,4118,0,0) = some boxR05RLL := by native_decide

theorem areaR05RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,4118,0,0),boxR05RLL,exactR05RLL,hit⟩

def boxR05RLR : Box := [(2358079250676146,4716158501352293),(120262041784483484,127336279536511924),(10611356628042660,14148475504056880),(-23117422743655867,-21757574346970227),(9687242798473936,10763603109415485),(-16318180760227671,-13598483966856393),(10763603109415485,12916323731298582),(-6799241983428197,-5439393586742557),(3229080932824645,4305441243766194)]

def ruleR05RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 1, 11, 6, 4]⟩,.terminal⟩] (.branch (1,1) (.branch (0,0) .done (.branch (1,0) (.branch (2,3) .done .done) .done)) .done)

theorem geometryR05RLR : EfficientHigh.check ruleR05RLR boxR05RLR = true := by decide +kernel

theorem areaR05RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RLR boxR05RLR).symm.trans geometryR05RLR) hit)

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05RL 6 hit with left | right
  · exact areaR05RLL p w left
  · exact areaR05RLR p w right

def boxR05RR : Box := [(2358079250676146,4716158501352293),(120262041784483484,127336279536511924),(10611356628042660,14148475504056880),(-23117422743655867,-21757574346970227),(9687242798473936,10763603109415485),(-13598483966856393,-10878787173485114),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(3229080932824645,4305441243766194)]

def ruleR05RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 9, 5, 1, 11, 6, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR05RR : EfficientHigh.check ruleR05RR boxR05RR = true := by decide +kernel

theorem areaR05RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RR boxR05RR).symm.trans geometryR05RR) hit)

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05R 5 hit with left | right
  · exact areaR05RL p w left
  · exact areaR05RR p w right

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 1 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (270,4118,1,0) = some boxR05 := by native_decide

def boxR06 : Box := [(4716158501352293,7074237752028440),(120262041784483484,127336279536511924),(10611356628042660,14148475504056880),(-23117422743655867,-21757574346970227),(8610882487532388,9687242798473936),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-5439393586742557,-4079545190056918),(1076360310941548,2152720621883097)]

def boxR06L : Box := [(4716158501352293,7074237752028440),(120262041784483484,127336279536511924),(10611356628042660,14148475504056880),(-23117422743655867,-21757574346970227),(8610882487532388,9687242798473936),(-21757574346970227,-19037877553598949),(8610882487532388,12916323731298582),(-5439393586742557,-4079545190056918),(1076360310941548,2152720621883097)]

def ruleR06L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 1, 11, 4, 7]⟩,.terminal⟩] .done

theorem geometryR06L : EfficientHigh.check ruleR06L boxR06L = true := by decide +kernel

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06L boxR06L).symm.trans geometryR06L) hit)

def boxR06R : Box := [(4716158501352293,7074237752028440),(120262041784483484,127336279536511924),(10611356628042660,14148475504056880),(-23117422743655867,-21757574346970227),(8610882487532388,9687242798473936),(-19037877553598949,-16318180760227671),(8610882487532388,12916323731298582),(-5439393586742557,-4079545190056918),(1076360310941548,2152720621883097)]

def boxR06RL : Box := [(4716158501352293,7074237752028440),(120262041784483484,127336279536511924),(10611356628042660,14148475504056880),(-23117422743655867,-21757574346970227),(8610882487532388,9687242798473936),(-19037877553598949,-16318180760227671),(8610882487532388,10763603109415485),(-5439393586742557,-4079545190056918),(1076360310941548,2152720621883097)]

def boxR06RLL : Box := [(4716158501352293,7074237752028440),(120262041784483484,123799160660497704),(10611356628042660,14148475504056880),(-23117422743655867,-21757574346970227),(8610882487532388,9687242798473936),(-19037877553598949,-16318180760227671),(8610882487532388,10763603109415485),(-5439393586742557,-4079545190056918),(1076360310941548,2152720621883097)]

def ruleR06RLL : FullHigh.Rule := .corner [⟨⟨25737104386829568,[2, 5, 1, 6, 4]⟩,.terminal⟩,⟨⟨25737104386829056,[2, 1, 11, 4, 7]⟩,.terminal⟩,⟨⟨20583385264269312,[4, 2, 9, 10, 1, 11]⟩,.terminal⟩] .done

theorem geometryR06RLL : EfficientHigh.check ruleR06RLL boxR06RLL = true := by decide +kernel

theorem areaR06RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RLL boxR06RLL).symm.trans geometryR06RLL) hit)

def boxR06RLR : Box := [(4716158501352293,7074237752028440),(123799160660497704,127336279536511924),(10611356628042660,14148475504056880),(-23117422743655867,-21757574346970227),(8610882487532388,9687242798473936),(-19037877553598949,-16318180760227671),(8610882487532388,10763603109415485),(-5439393586742557,-4079545190056918),(1076360310941548,2152720621883097)]

theorem exactR06RLR : native3View.lookup (270,4169,0,0) = some boxR06RLR := by native_decide

theorem areaR06RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,4169,0,0),boxR06RLR,exactR06RLR,hit⟩

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06RL 1 hit with left | right
  · exact areaR06RLL p w left
  · exact areaR06RLR p w right

def boxR06RR : Box := [(4716158501352293,7074237752028440),(120262041784483484,127336279536511924),(10611356628042660,14148475504056880),(-23117422743655867,-21757574346970227),(8610882487532388,9687242798473936),(-19037877553598949,-16318180760227671),(10763603109415485,12916323731298582),(-5439393586742557,-4079545190056918),(1076360310941548,2152720621883097)]

def ruleR06RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 9, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR06RR : EfficientHigh.check ruleR06RR boxR06RR = true := by decide +kernel

theorem areaR06RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RR boxR06RR).symm.trans geometryR06RR) hit)

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06R 6 hit with left | right
  · exact areaR06RL p w left
  · exact areaR06RR p w right

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 5 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (270,4169,0,0) = some boxR06 := by native_decide

def boxR07 : Box := [(4716158501352293,7074237752028440),(120262041784483484,127336279536511924),(10611356628042660,14148475504056880),(-23117422743655867,-21757574346970227),(8610882487532388,9687242798473936),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-5439393586742557,-4079545190056918),(1076360310941548,2152720621883097)]

def boxR07L : Box := [(4716158501352293,7074237752028440),(120262041784483484,127336279536511924),(10611356628042660,14148475504056880),(-23117422743655867,-21757574346970227),(8610882487532388,9687242798473936),(-16318180760227671,-13598483966856393),(8610882487532388,12916323731298582),(-5439393586742557,-4079545190056918),(1076360310941548,2152720621883097)]

def boxR07LL : Box := [(4716158501352293,7074237752028440),(120262041784483484,127336279536511924),(10611356628042660,14148475504056880),(-23117422743655867,-21757574346970227),(8610882487532388,9687242798473936),(-16318180760227671,-13598483966856393),(8610882487532388,10763603109415485),(-5439393586742557,-4079545190056918),(1076360310941548,2152720621883097)]

def boxR07LLL : Box := [(4716158501352293,7074237752028440),(120262041784483484,123799160660497704),(10611356628042660,14148475504056880),(-23117422743655867,-21757574346970227),(8610882487532388,9687242798473936),(-16318180760227671,-13598483966856393),(8610882487532388,10763603109415485),(-5439393586742557,-4079545190056918),(1076360310941548,2152720621883097)]

def ruleR07LLL : FullHigh.Rule := .corner [⟨⟨25737104386829568,[2, 5, 1, 6, 4]⟩,.terminal⟩,⟨⟨25737104386829056,[2, 1, 11, 4, 7]⟩,.terminal⟩,⟨⟨20583385264269312,[4, 2, 9, 10, 1, 11]⟩,.terminal⟩] .done

theorem geometryR07LLL : EfficientHigh.check ruleR07LLL boxR07LLL = true := by decide +kernel

theorem areaR07LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LLL boxR07LLL).symm.trans geometryR07LLL) hit)

def boxR07LLR : Box := [(4716158501352293,7074237752028440),(123799160660497704,127336279536511924),(10611356628042660,14148475504056880),(-23117422743655867,-21757574346970227),(8610882487532388,9687242798473936),(-16318180760227671,-13598483966856393),(8610882487532388,10763603109415485),(-5439393586742557,-4079545190056918),(1076360310941548,2152720621883097)]

theorem exactR07LLR : native3View.lookup (270,4169,1,0) = some boxR07LLR := by native_decide

theorem areaR07LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,4169,1,0),boxR07LLR,exactR07LLR,hit⟩

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07LL 1 hit with left | right
  · exact areaR07LLL p w left
  · exact areaR07LLR p w right

def boxR07LR : Box := [(4716158501352293,7074237752028440),(120262041784483484,127336279536511924),(10611356628042660,14148475504056880),(-23117422743655867,-21757574346970227),(8610882487532388,9687242798473936),(-16318180760227671,-13598483966856393),(10763603109415485,12916323731298582),(-5439393586742557,-4079545190056918),(1076360310941548,2152720621883097)]

def ruleR07LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 9, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR07LR : EfficientHigh.check ruleR07LR boxR07LR = true := by decide +kernel

theorem areaR07LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LR boxR07LR).symm.trans geometryR07LR) hit)

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07L 6 hit with left | right
  · exact areaR07LL p w left
  · exact areaR07LR p w right

def boxR07R : Box := [(4716158501352293,7074237752028440),(120262041784483484,127336279536511924),(10611356628042660,14148475504056880),(-23117422743655867,-21757574346970227),(8610882487532388,9687242798473936),(-13598483966856393,-10878787173485114),(8610882487532388,12916323731298582),(-5439393586742557,-4079545190056918),(1076360310941548,2152720621883097)]

def ruleR07R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 9, 1, 11, 6, 4]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (2,3) (.branch (0,0) .done (.branch (1,0) (.branch (0,1) (.branch (2,1) .done (.branch (2,0) .done .done)) .done) .done)) .done) .done)

theorem geometryR07R : EfficientHigh.check ruleR07R boxR07R = true := by decide +kernel

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07R boxR07R).symm.trans geometryR07R) hit)

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 5 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (270,4169,1,0) = some boxR07 := by native_decide

def boxR08 : Box := [(0,2358079250676146),(113187804032455044,127336279536511924),(3537118876014220,7074237752028440),(-23117422743655867,-21757574346970227),(8610882487532388,10763603109415485),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-10878787173485114,-9518938776799475),(5381801554707742,6458161865649291)]

def boxR08L : Box := [(0,2358079250676146),(113187804032455044,120262041784483484),(3537118876014220,7074237752028440),(-23117422743655867,-21757574346970227),(8610882487532388,10763603109415485),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-10878787173485114,-9518938776799475),(5381801554707742,6458161865649291)]

def boxR08LL : Box := [(0,2358079250676146),(113187804032455044,120262041784483484),(3537118876014220,7074237752028440),(-23117422743655867,-21757574346970227),(8610882487532388,10763603109415485),(-21757574346970227,-19037877553598949),(8610882487532388,12916323731298582),(-10878787173485114,-9518938776799475),(5381801554707742,6458161865649291)]

def boxR08LLL : Box := [(0,2358079250676146),(113187804032455044,120262041784483484),(3537118876014220,7074237752028440),(-23117422743655867,-21757574346970227),(8610882487532388,10763603109415485),(-21757574346970227,-19037877553598949),(8610882487532388,10763603109415485),(-10878787173485114,-9518938776799475),(5381801554707742,6458161865649291)]

def ruleR08LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 5, 1, 11, 4, 7, 12]⟩,(.rotate 2 .terminal)⟩] .done

theorem geometryR08LLL : EfficientHigh.check ruleR08LLL boxR08LLL = true := by decide +kernel

theorem areaR08LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LLL boxR08LLL).symm.trans geometryR08LLL) hit)

def boxR08LLR : Box := [(0,2358079250676146),(113187804032455044,120262041784483484),(3537118876014220,7074237752028440),(-23117422743655867,-21757574346970227),(8610882487532388,10763603109415485),(-21757574346970227,-19037877553598949),(10763603109415485,12916323731298582),(-10878787173485114,-9518938776799475),(5381801554707742,6458161865649291)]

def ruleR08LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 1, 4, 7]⟩,.terminal⟩] .done

theorem geometryR08LLR : EfficientHigh.check ruleR08LLR boxR08LLR = true := by decide +kernel

theorem areaR08LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LLR boxR08LLR).symm.trans geometryR08LLR) hit)

theorem areaR08LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08LL 6 hit with left | right
  · exact areaR08LLL p w left
  · exact areaR08LLR p w right

def boxR08LR : Box := [(0,2358079250676146),(113187804032455044,120262041784483484),(3537118876014220,7074237752028440),(-23117422743655867,-21757574346970227),(8610882487532388,10763603109415485),(-19037877553598949,-16318180760227671),(8610882487532388,12916323731298582),(-10878787173485114,-9518938776799475),(5381801554707742,6458161865649291)]

def ruleR08LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 5, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR08LR : EfficientHigh.check ruleR08LR boxR08LR = true := by decide +kernel

theorem areaR08LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LR boxR08LR).symm.trans geometryR08LR) hit)

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08L 5 hit with left | right
  · exact areaR08LL p w left
  · exact areaR08LR p w right

def boxR08R : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(3537118876014220,7074237752028440),(-23117422743655867,-21757574346970227),(8610882487532388,10763603109415485),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-10878787173485114,-9518938776799475),(5381801554707742,6458161865649291)]

def ruleR08R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 8, 5, 1, 6, 4, 7, 12]⟩,(.cut 0 5 true (.side 2 true) (.cut 3 5 true (.side 1 true) .terminal .terminal) .terminal)⟩] (.branch (1,1) .done (.branch (1,0) (.branch (2,0) .done (.branch (0,1) (.branch (1,3) .done .done) .done)) .done))

theorem geometryR08R : EfficientHigh.check ruleR08R boxR08R = true := by decide +kernel

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08R boxR08R).symm.trans geometryR08R) hit)

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 1 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (270,4209,0,0) = some boxR08 := by native_decide

def boxR09 : Box := [(2358079250676146,4716158501352293),(113187804032455044,127336279536511924),(3537118876014220,7074237752028440),(-23117422743655867,-21757574346970227),(10763603109415485,11839963420357033),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-10878787173485114,-9518938776799475),(4305441243766194,5381801554707742)]

def boxR09L : Box := [(2358079250676146,4716158501352293),(113187804032455044,120262041784483484),(3537118876014220,7074237752028440),(-23117422743655867,-21757574346970227),(10763603109415485,11839963420357033),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-10878787173485114,-9518938776799475),(4305441243766194,5381801554707742)]

def boxR09LL : Box := [(2358079250676146,4716158501352293),(113187804032455044,120262041784483484),(3537118876014220,7074237752028440),(-23117422743655867,-21757574346970227),(10763603109415485,11839963420357033),(-21757574346970227,-19037877553598949),(8610882487532388,12916323731298582),(-10878787173485114,-9518938776799475),(4305441243766194,5381801554707742)]

def ruleR09LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 5, 1, 4, 7]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR09LL : EfficientHigh.check ruleR09LL boxR09LL = true := by decide +kernel

theorem areaR09LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LL boxR09LL).symm.trans geometryR09LL) hit)

def boxR09LR : Box := [(2358079250676146,4716158501352293),(113187804032455044,120262041784483484),(3537118876014220,7074237752028440),(-23117422743655867,-21757574346970227),(10763603109415485,11839963420357033),(-19037877553598949,-16318180760227671),(8610882487532388,12916323731298582),(-10878787173485114,-9518938776799475),(4305441243766194,5381801554707742)]

def boxR09LRL : Box := [(2358079250676146,4716158501352293),(113187804032455044,120262041784483484),(3537118876014220,7074237752028440),(-23117422743655867,-21757574346970227),(10763603109415485,11839963420357033),(-19037877553598949,-16318180760227671),(8610882487532388,10763603109415485),(-10878787173485114,-9518938776799475),(4305441243766194,5381801554707742)]

def ruleR09LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 8, 5, 1, 4, 12]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR09LRL : EfficientHigh.check ruleR09LRL boxR09LRL = true := by decide +kernel

theorem areaR09LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LRL boxR09LRL).symm.trans geometryR09LRL) hit)

def boxR09LRR : Box := [(2358079250676146,4716158501352293),(113187804032455044,120262041784483484),(3537118876014220,7074237752028440),(-23117422743655867,-21757574346970227),(10763603109415485,11839963420357033),(-19037877553598949,-16318180760227671),(10763603109415485,12916323731298582),(-10878787173485114,-9518938776799475),(4305441243766194,5381801554707742)]

def ruleR09LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 5, 1, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR09LRR : EfficientHigh.check ruleR09LRR boxR09LRR = true := by decide +kernel

theorem areaR09LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LRR boxR09LRR).symm.trans geometryR09LRR) hit)

theorem areaR09LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09LR 6 hit with left | right
  · exact areaR09LRL p w left
  · exact areaR09LRR p w right

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09L 5 hit with left | right
  · exact areaR09LL p w left
  · exact areaR09LR p w right

def boxR09R : Box := [(2358079250676146,4716158501352293),(120262041784483484,127336279536511924),(3537118876014220,7074237752028440),(-23117422743655867,-21757574346970227),(10763603109415485,11839963420357033),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-10878787173485114,-9518938776799475),(4305441243766194,5381801554707742)]

def boxR09RL : Box := [(2358079250676146,4716158501352293),(120262041784483484,127336279536511924),(3537118876014220,7074237752028440),(-23117422743655867,-21757574346970227),(10763603109415485,11839963420357033),(-21757574346970227,-19037877553598949),(8610882487532388,12916323731298582),(-10878787173485114,-9518938776799475),(4305441243766194,5381801554707742)]

def boxR09RLL : Box := [(2358079250676146,4716158501352293),(120262041784483484,127336279536511924),(3537118876014220,7074237752028440),(-23117422743655867,-21757574346970227),(10763603109415485,11839963420357033),(-21757574346970227,-19037877553598949),(8610882487532388,10763603109415485),(-10878787173485114,-9518938776799475),(4305441243766194,5381801554707742)]

def ruleR09RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 8, 5, 1, 4, 7]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR09RLL : EfficientHigh.check ruleR09RLL boxR09RLL = true := by decide +kernel

theorem areaR09RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RLL boxR09RLL).symm.trans geometryR09RLL) hit)

def boxR09RLR : Box := [(2358079250676146,4716158501352293),(120262041784483484,127336279536511924),(3537118876014220,7074237752028440),(-23117422743655867,-21757574346970227),(10763603109415485,11839963420357033),(-21757574346970227,-19037877553598949),(10763603109415485,12916323731298582),(-10878787173485114,-9518938776799475),(4305441243766194,5381801554707742)]

def ruleR09RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 1, 4, 7]⟩,.terminal⟩] .done

theorem geometryR09RLR : EfficientHigh.check ruleR09RLR boxR09RLR = true := by decide +kernel

theorem areaR09RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RLR boxR09RLR).symm.trans geometryR09RLR) hit)

theorem areaR09RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09RL 6 hit with left | right
  · exact areaR09RLL p w left
  · exact areaR09RLR p w right

def boxR09RR : Box := [(2358079250676146,4716158501352293),(120262041784483484,127336279536511924),(3537118876014220,7074237752028440),(-23117422743655867,-21757574346970227),(10763603109415485,11839963420357033),(-19037877553598949,-16318180760227671),(8610882487532388,12916323731298582),(-10878787173485114,-9518938776799475),(4305441243766194,5381801554707742)]

def ruleR09RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 8, 5, 1, 6, 4, 7, 12]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 5 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR09RR : EfficientHigh.check ruleR09RR boxR09RR = true := by decide +kernel

theorem areaR09RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RR boxR09RR).symm.trans geometryR09RR) hit)

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09R 5 hit with left | right
  · exact areaR09RL p w left
  · exact areaR09RR p w right

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 1 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (270,4224,0,0) = some boxR09 := by native_decide

def boxR10 : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(3537118876014220,7074237752028440),(-23117422743655867,-21757574346970227),(10763603109415485,11839963420357033),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-10878787173485114,-9518938776799475),(5381801554707742,6458161865649291)]

def boxR10L : Box := [(0,4716158501352293),(113187804032455044,120262041784483484),(3537118876014220,7074237752028440),(-23117422743655867,-21757574346970227),(10763603109415485,11839963420357033),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-10878787173485114,-9518938776799475),(5381801554707742,6458161865649291)]

def boxR10LL : Box := [(0,4716158501352293),(113187804032455044,120262041784483484),(3537118876014220,7074237752028440),(-23117422743655867,-21757574346970227),(10763603109415485,11839963420357033),(-21757574346970227,-19037877553598949),(8610882487532388,12916323731298582),(-10878787173485114,-9518938776799475),(5381801554707742,6458161865649291)]

def ruleR10LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 5, 1, 11, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR10LL : EfficientHigh.check ruleR10LL boxR10LL = true := by decide +kernel

theorem areaR10LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LL boxR10LL).symm.trans geometryR10LL) hit)

def boxR10LR : Box := [(0,4716158501352293),(113187804032455044,120262041784483484),(3537118876014220,7074237752028440),(-23117422743655867,-21757574346970227),(10763603109415485,11839963420357033),(-19037877553598949,-16318180760227671),(8610882487532388,12916323731298582),(-10878787173485114,-9518938776799475),(5381801554707742,6458161865649291)]

def boxR10LRL : Box := [(0,4716158501352293),(113187804032455044,120262041784483484),(3537118876014220,7074237752028440),(-23117422743655867,-21757574346970227),(10763603109415485,11839963420357033),(-19037877553598949,-16318180760227671),(8610882487532388,10763603109415485),(-10878787173485114,-9518938776799475),(5381801554707742,6458161865649291)]

def ruleR10LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 8, 5, 1, 11, 4, 12]⟩,(.rotate 7 .terminal)⟩] .done

theorem geometryR10LRL : EfficientHigh.check ruleR10LRL boxR10LRL = true := by decide +kernel

theorem areaR10LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LRL boxR10LRL).symm.trans geometryR10LRL) hit)

def boxR10LRR : Box := [(0,4716158501352293),(113187804032455044,120262041784483484),(3537118876014220,7074237752028440),(-23117422743655867,-21757574346970227),(10763603109415485,11839963420357033),(-19037877553598949,-16318180760227671),(10763603109415485,12916323731298582),(-10878787173485114,-9518938776799475),(5381801554707742,6458161865649291)]

def ruleR10LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 0, 5, 1, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR10LRR : EfficientHigh.check ruleR10LRR boxR10LRR = true := by decide +kernel

theorem areaR10LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LRR boxR10LRR).symm.trans geometryR10LRR) hit)

theorem areaR10LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10LR 6 hit with left | right
  · exact areaR10LRL p w left
  · exact areaR10LRR p w right

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10L 5 hit with left | right
  · exact areaR10LL p w left
  · exact areaR10LR p w right

def boxR10R : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(3537118876014220,7074237752028440),(-23117422743655867,-21757574346970227),(10763603109415485,11839963420357033),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-10878787173485114,-9518938776799475),(5381801554707742,6458161865649291)]

def boxR10RL : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(3537118876014220,7074237752028440),(-23117422743655867,-21757574346970227),(10763603109415485,11839963420357033),(-21757574346970227,-19037877553598949),(8610882487532388,12916323731298582),(-10878787173485114,-9518938776799475),(5381801554707742,6458161865649291)]

def boxR10RLL : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(3537118876014220,7074237752028440),(-23117422743655867,-21757574346970227),(10763603109415485,11839963420357033),(-21757574346970227,-19037877553598949),(8610882487532388,10763603109415485),(-10878787173485114,-9518938776799475),(5381801554707742,6458161865649291)]

def ruleR10RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 8, 5, 1, 11, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 11 true) .terminal .terminal))⟩] .done

theorem geometryR10RLL : EfficientHigh.check ruleR10RLL boxR10RLL = true := by decide +kernel

theorem areaR10RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RLL boxR10RLL).symm.trans geometryR10RLL) hit)

def boxR10RLR : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(3537118876014220,7074237752028440),(-23117422743655867,-21757574346970227),(10763603109415485,11839963420357033),(-21757574346970227,-19037877553598949),(10763603109415485,12916323731298582),(-10878787173485114,-9518938776799475),(5381801554707742,6458161865649291)]

def ruleR10RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 1, 4, 7]⟩,.terminal⟩] .done

theorem geometryR10RLR : EfficientHigh.check ruleR10RLR boxR10RLR = true := by decide +kernel

theorem areaR10RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RLR boxR10RLR).symm.trans geometryR10RLR) hit)

theorem areaR10RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10RL 6 hit with left | right
  · exact areaR10RLL p w left
  · exact areaR10RLR p w right

def boxR10RR : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(3537118876014220,7074237752028440),(-23117422743655867,-21757574346970227),(10763603109415485,11839963420357033),(-19037877553598949,-16318180760227671),(8610882487532388,12916323731298582),(-10878787173485114,-9518938776799475),(5381801554707742,6458161865649291)]

def ruleR10RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 8, 5, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 5 true (.side 2 true) (.cut 3 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR10RR : EfficientHigh.check ruleR10RR boxR10RR = true := by decide +kernel

theorem areaR10RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RR boxR10RR).symm.trans geometryR10RR) hit)

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10R 5 hit with left | right
  · exact areaR10RL p w left
  · exact areaR10RR p w right

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 1 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (270,4225,0,0) = some boxR10 := by native_decide

def boxR11 : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(3537118876014220,7074237752028440),(-23117422743655867,-21757574346970227),(11839963420357033,12916323731298582),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-9518938776799475,-8159090380113836),(4305441243766194,6458161865649291)]

def boxR11L : Box := [(0,4716158501352293),(113187804032455044,120262041784483484),(3537118876014220,7074237752028440),(-23117422743655867,-21757574346970227),(11839963420357033,12916323731298582),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-9518938776799475,-8159090380113836),(4305441243766194,6458161865649291)]

def boxR11LL : Box := [(0,4716158501352293),(113187804032455044,120262041784483484),(3537118876014220,7074237752028440),(-23117422743655867,-21757574346970227),(11839963420357033,12916323731298582),(-21757574346970227,-19037877553598949),(8610882487532388,12916323731298582),(-9518938776799475,-8159090380113836),(4305441243766194,6458161865649291)]

def ruleR11LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 5, 1, 4, 7]⟩,.terminal⟩] .done

theorem geometryR11LL : EfficientHigh.check ruleR11LL boxR11LL = true := by decide +kernel

theorem areaR11LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LL boxR11LL).symm.trans geometryR11LL) hit)

def boxR11LR : Box := [(0,4716158501352293),(113187804032455044,120262041784483484),(3537118876014220,7074237752028440),(-23117422743655867,-21757574346970227),(11839963420357033,12916323731298582),(-19037877553598949,-16318180760227671),(8610882487532388,12916323731298582),(-9518938776799475,-8159090380113836),(4305441243766194,6458161865649291)]

def boxR11LRL : Box := [(0,4716158501352293),(113187804032455044,120262041784483484),(3537118876014220,7074237752028440),(-23117422743655867,-21757574346970227),(11839963420357033,12916323731298582),(-19037877553598949,-16318180760227671),(8610882487532388,10763603109415485),(-9518938776799475,-8159090380113836),(4305441243766194,6458161865649291)]

def ruleR11LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 8, 5, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR11LRL : EfficientHigh.check ruleR11LRL boxR11LRL = true := by decide +kernel

theorem areaR11LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LRL boxR11LRL).symm.trans geometryR11LRL) hit)

def boxR11LRR : Box := [(0,4716158501352293),(113187804032455044,120262041784483484),(3537118876014220,7074237752028440),(-23117422743655867,-21757574346970227),(11839963420357033,12916323731298582),(-19037877553598949,-16318180760227671),(10763603109415485,12916323731298582),(-9518938776799475,-8159090380113836),(4305441243766194,6458161865649291)]

theorem exactR11LRR : native3View.lookup (270,4233,0,0) = some boxR11LRR := by native_decide

theorem areaR11LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,4233,0,0),boxR11LRR,exactR11LRR,hit⟩

theorem areaR11LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11LR 6 hit with left | right
  · exact areaR11LRL p w left
  · exact areaR11LRR p w right

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11L 5 hit with left | right
  · exact areaR11LL p w left
  · exact areaR11LR p w right

def boxR11R : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(3537118876014220,7074237752028440),(-23117422743655867,-21757574346970227),(11839963420357033,12916323731298582),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-9518938776799475,-8159090380113836),(4305441243766194,6458161865649291)]

def boxR11RL : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(3537118876014220,7074237752028440),(-23117422743655867,-21757574346970227),(11839963420357033,12916323731298582),(-21757574346970227,-19037877553598949),(8610882487532388,12916323731298582),(-9518938776799475,-8159090380113836),(4305441243766194,6458161865649291)]

def boxR11RLL : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(3537118876014220,7074237752028440),(-23117422743655867,-21757574346970227),(11839963420357033,12916323731298582),(-21757574346970227,-19037877553598949),(8610882487532388,10763603109415485),(-9518938776799475,-8159090380113836),(4305441243766194,6458161865649291)]

def ruleR11RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 8, 5, 1, 11, 4, 7]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR11RLL : EfficientHigh.check ruleR11RLL boxR11RLL = true := by decide +kernel

theorem areaR11RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RLL boxR11RLL).symm.trans geometryR11RLL) hit)

def boxR11RLR : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(3537118876014220,7074237752028440),(-23117422743655867,-21757574346970227),(11839963420357033,12916323731298582),(-21757574346970227,-19037877553598949),(10763603109415485,12916323731298582),(-9518938776799475,-8159090380113836),(4305441243766194,6458161865649291)]

def ruleR11RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 1, 4, 7]⟩,.terminal⟩] .done

theorem geometryR11RLR : EfficientHigh.check ruleR11RLR boxR11RLR = true := by decide +kernel

theorem areaR11RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RLR boxR11RLR).symm.trans geometryR11RLR) hit)

theorem areaR11RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11RL 6 hit with left | right
  · exact areaR11RLL p w left
  · exact areaR11RLR p w right

def boxR11RR : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(3537118876014220,7074237752028440),(-23117422743655867,-21757574346970227),(11839963420357033,12916323731298582),(-19037877553598949,-16318180760227671),(8610882487532388,12916323731298582),(-9518938776799475,-8159090380113836),(4305441243766194,6458161865649291)]

def boxR11RRL : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(3537118876014220,7074237752028440),(-23117422743655867,-21757574346970227),(11839963420357033,12916323731298582),(-19037877553598949,-16318180760227671),(8610882487532388,10763603109415485),(-9518938776799475,-8159090380113836),(4305441243766194,6458161865649291)]

def ruleR11RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 8, 5, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR11RRL : EfficientHigh.check ruleR11RRL boxR11RRL = true := by decide +kernel

theorem areaR11RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RRL boxR11RRL).symm.trans geometryR11RRL) hit)

def boxR11RRR : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(3537118876014220,7074237752028440),(-23117422743655867,-21757574346970227),(11839963420357033,12916323731298582),(-19037877553598949,-16318180760227671),(10763603109415485,12916323731298582),(-9518938776799475,-8159090380113836),(4305441243766194,6458161865649291)]

def ruleR11RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 0, 8, 1, 6, 4, 7, 12]⟩,(.cut 3 7 true (.side 1 true) .terminal (.cut 1 4 true (.side 9 true) .terminal .terminal))⟩] .done

theorem geometryR11RRR : EfficientHigh.check ruleR11RRR boxR11RRR = true := by decide +kernel

theorem areaR11RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RRR boxR11RRR).symm.trans geometryR11RRR) hit)

theorem areaR11RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11RR 6 hit with left | right
  · exact areaR11RRL p w left
  · exact areaR11RRR p w right

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11R 5 hit with left | right
  · exact areaR11RL p w left
  · exact areaR11RR p w right

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 1 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (270,4233,0,0) = some boxR11 := by native_decide

def boxR12 : Box := [(2358079250676146,4716158501352293),(120262041784483484,127336279536511924),(3537118876014220,5305678314021330),(-22437498545313047,-21757574346970227),(8610882487532388,9687242798473936),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-6799241983428197,-6119317785085377),(5381801554707742,6458161865649291)]

def boxR12L : Box := [(2358079250676146,4716158501352293),(120262041784483484,127336279536511924),(3537118876014220,5305678314021330),(-22437498545313047,-21757574346970227),(8610882487532388,9687242798473936),(-21757574346970227,-19037877553598949),(8610882487532388,12916323731298582),(-6799241983428197,-6119317785085377),(5381801554707742,6458161865649291)]

def ruleR12L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 1, 11, 4, 7, 9]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR12L : EfficientHigh.check ruleR12L boxR12L = true := by decide +kernel

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12L boxR12L).symm.trans geometryR12L) hit)

def boxR12R : Box := [(2358079250676146,4716158501352293),(120262041784483484,127336279536511924),(3537118876014220,5305678314021330),(-22437498545313047,-21757574346970227),(8610882487532388,9687242798473936),(-19037877553598949,-16318180760227671),(8610882487532388,12916323731298582),(-6799241983428197,-6119317785085377),(5381801554707742,6458161865649291)]

def boxR12RL : Box := [(2358079250676146,4716158501352293),(120262041784483484,127336279536511924),(3537118876014220,5305678314021330),(-22437498545313047,-21757574346970227),(8610882487532388,9687242798473936),(-19037877553598949,-16318180760227671),(8610882487532388,10763603109415485),(-6799241983428197,-6119317785085377),(5381801554707742,6458161865649291)]

def boxR12RLL : Box := [(2358079250676146,4716158501352293),(120262041784483484,123799160660497704),(3537118876014220,5305678314021330),(-22437498545313047,-21757574346970227),(8610882487532388,9687242798473936),(-19037877553598949,-16318180760227671),(8610882487532388,10763603109415485),(-6799241983428197,-6119317785085377),(5381801554707742,6458161865649291)]

def ruleR12RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 5, 1, 11, 4, 7, 9]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR12RLL : EfficientHigh.check ruleR12RLL boxR12RLL = true := by decide +kernel

theorem areaR12RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RLL boxR12RLL).symm.trans geometryR12RLL) hit)

def boxR12RLR : Box := [(2358079250676146,4716158501352293),(123799160660497704,127336279536511924),(3537118876014220,5305678314021330),(-22437498545313047,-21757574346970227),(8610882487532388,9687242798473936),(-19037877553598949,-16318180760227671),(8610882487532388,10763603109415485),(-6799241983428197,-6119317785085377),(5381801554707742,6458161865649291)]

theorem exactR12RLR : native3View.lookup (270,4341,0,0) = some boxR12RLR := by native_decide

theorem areaR12RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,4341,0,0),boxR12RLR,exactR12RLR,hit⟩

theorem areaR12RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12RL 1 hit with left | right
  · exact areaR12RLL p w left
  · exact areaR12RLR p w right

def boxR12RR : Box := [(2358079250676146,4716158501352293),(120262041784483484,127336279536511924),(3537118876014220,5305678314021330),(-22437498545313047,-21757574346970227),(8610882487532388,9687242798473936),(-19037877553598949,-16318180760227671),(10763603109415485,12916323731298582),(-6799241983428197,-6119317785085377),(5381801554707742,6458161865649291)]

def ruleR12RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 1, 11, 6, 4, 7, 9]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR12RR : EfficientHigh.check ruleR12RR boxR12RR = true := by decide +kernel

theorem areaR12RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RR boxR12RR).symm.trans geometryR12RR) hit)

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12R 6 hit with left | right
  · exact areaR12RL p w left
  · exact areaR12RR p w right

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 5 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (270,4341,1,0) = some boxR12 := by native_decide

def boxR13 : Box := [(2358079250676146,4716158501352293),(120262041784483484,127336279536511924),(3537118876014220,5305678314021330),(-22437498545313047,-21757574346970227),(8610882487532388,9687242798473936),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-6119317785085377,-5439393586742557),(5381801554707742,6458161865649291)]

def boxR13L : Box := [(2358079250676146,4716158501352293),(120262041784483484,127336279536511924),(3537118876014220,5305678314021330),(-22437498545313047,-21757574346970227),(8610882487532388,9687242798473936),(-21757574346970227,-19037877553598949),(8610882487532388,12916323731298582),(-6119317785085377,-5439393586742557),(5381801554707742,6458161865649291)]

def ruleR13L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 1, 11, 4, 7]⟩,.terminal⟩] .done

theorem geometryR13L : EfficientHigh.check ruleR13L boxR13L = true := by decide +kernel

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13L boxR13L).symm.trans geometryR13L) hit)

def boxR13R : Box := [(2358079250676146,4716158501352293),(120262041784483484,127336279536511924),(3537118876014220,5305678314021330),(-22437498545313047,-21757574346970227),(8610882487532388,9687242798473936),(-19037877553598949,-16318180760227671),(8610882487532388,12916323731298582),(-6119317785085377,-5439393586742557),(5381801554707742,6458161865649291)]

def boxR13RL : Box := [(2358079250676146,4716158501352293),(120262041784483484,127336279536511924),(3537118876014220,5305678314021330),(-22437498545313047,-21757574346970227),(8610882487532388,9687242798473936),(-19037877553598949,-16318180760227671),(8610882487532388,10763603109415485),(-6119317785085377,-5439393586742557),(5381801554707742,6458161865649291)]

def boxR13RLL : Box := [(2358079250676146,4716158501352293),(120262041784483484,123799160660497704),(3537118876014220,5305678314021330),(-22437498545313047,-21757574346970227),(8610882487532388,9687242798473936),(-19037877553598949,-16318180760227671),(8610882487532388,10763603109415485),(-6119317785085377,-5439393586742557),(5381801554707742,6458161865649291)]

def ruleR13RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 5, 1, 11, 4, 7, 9]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR13RLL : EfficientHigh.check ruleR13RLL boxR13RLL = true := by decide +kernel

theorem areaR13RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RLL boxR13RLL).symm.trans geometryR13RLL) hit)

def boxR13RLR : Box := [(2358079250676146,4716158501352293),(123799160660497704,127336279536511924),(3537118876014220,5305678314021330),(-22437498545313047,-21757574346970227),(8610882487532388,9687242798473936),(-19037877553598949,-16318180760227671),(8610882487532388,10763603109415485),(-6119317785085377,-5439393586742557),(5381801554707742,6458161865649291)]

theorem exactR13RLR : native3View.lookup (270,4342,0,0) = some boxR13RLR := by native_decide

theorem areaR13RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,4342,0,0),boxR13RLR,exactR13RLR,hit⟩

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13RL 1 hit with left | right
  · exact areaR13RLL p w left
  · exact areaR13RLR p w right

def boxR13RR : Box := [(2358079250676146,4716158501352293),(120262041784483484,127336279536511924),(3537118876014220,5305678314021330),(-22437498545313047,-21757574346970227),(8610882487532388,9687242798473936),(-19037877553598949,-16318180760227671),(10763603109415485,12916323731298582),(-6119317785085377,-5439393586742557),(5381801554707742,6458161865649291)]

def ruleR13RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 1, 11, 6, 4, 7]⟩,.terminal⟩] .done

theorem geometryR13RR : EfficientHigh.check ruleR13RR boxR13RR = true := by decide +kernel

theorem areaR13RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RR boxR13RR).symm.trans geometryR13RR) hit)

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13R 6 hit with left | right
  · exact areaR13RL p w left
  · exact areaR13RR p w right

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 5 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (270,4342,1,0) = some boxR13 := by native_decide

def boxR14 : Box := [(2358079250676146,4716158501352293),(120262041784483484,127336279536511924),(3537118876014220,5305678314021330),(-22437498545313047,-21757574346970227),(8610882487532388,9687242798473936),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-6119317785085377,-5439393586742557),(5381801554707742,6458161865649291)]

def boxR14L : Box := [(2358079250676146,4716158501352293),(120262041784483484,127336279536511924),(3537118876014220,5305678314021330),(-22437498545313047,-21757574346970227),(8610882487532388,9687242798473936),(-16318180760227671,-13598483966856393),(8610882487532388,12916323731298582),(-6119317785085377,-5439393586742557),(5381801554707742,6458161865649291)]

def boxR14LL : Box := [(2358079250676146,4716158501352293),(120262041784483484,127336279536511924),(3537118876014220,5305678314021330),(-22437498545313047,-21757574346970227),(8610882487532388,9687242798473936),(-16318180760227671,-13598483966856393),(8610882487532388,10763603109415485),(-6119317785085377,-5439393586742557),(5381801554707742,6458161865649291)]

def ruleR14LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 8, 5, 1, 11, 6, 4, 12, 9]⟩,(.cut 0 5 true (.side 8 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR14LL : EfficientHigh.check ruleR14LL boxR14LL = true := by decide +kernel

theorem areaR14LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LL boxR14LL).symm.trans geometryR14LL) hit)

def boxR14LR : Box := [(2358079250676146,4716158501352293),(120262041784483484,127336279536511924),(3537118876014220,5305678314021330),(-22437498545313047,-21757574346970227),(8610882487532388,9687242798473936),(-16318180760227671,-13598483966856393),(10763603109415485,12916323731298582),(-6119317785085377,-5439393586742557),(5381801554707742,6458161865649291)]

def ruleR14LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 1, 11, 6, 4, 7, 9]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR14LR : EfficientHigh.check ruleR14LR boxR14LR = true := by decide +kernel

theorem areaR14LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LR boxR14LR).symm.trans geometryR14LR) hit)

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14L 6 hit with left | right
  · exact areaR14LL p w left
  · exact areaR14LR p w right

def boxR14R : Box := [(2358079250676146,4716158501352293),(120262041784483484,127336279536511924),(3537118876014220,5305678314021330),(-22437498545313047,-21757574346970227),(8610882487532388,9687242798473936),(-13598483966856393,-10878787173485114),(8610882487532388,12916323731298582),(-6119317785085377,-5439393586742557),(5381801554707742,6458161865649291)]

def boxR14RL : Box := [(2358079250676146,4716158501352293),(120262041784483484,127336279536511924),(3537118876014220,5305678314021330),(-22437498545313047,-21757574346970227),(8610882487532388,9687242798473936),(-13598483966856393,-10878787173485114),(8610882487532388,10763603109415485),(-6119317785085377,-5439393586742557),(5381801554707742,6458161865649291)]

def ruleR14RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 8, 5, 1, 11, 6, 4, 12, 9]⟩,(.cut 0 5 true (.side 8 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR14RL : EfficientHigh.check ruleR14RL boxR14RL = true := by decide +kernel

theorem areaR14RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RL boxR14RL).symm.trans geometryR14RL) hit)

def boxR14RR : Box := [(2358079250676146,4716158501352293),(120262041784483484,127336279536511924),(3537118876014220,5305678314021330),(-22437498545313047,-21757574346970227),(8610882487532388,9687242798473936),(-13598483966856393,-10878787173485114),(10763603109415485,12916323731298582),(-6119317785085377,-5439393586742557),(5381801554707742,6458161865649291)]

def ruleR14RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 1, 11, 6, 4, 12, 9]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR14RR : EfficientHigh.check ruleR14RR boxR14RR = true := by decide +kernel

theorem areaR14RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RR boxR14RR).symm.trans geometryR14RR) hit)

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14R 6 hit with left | right
  · exact areaR14RL p w left
  · exact areaR14RR p w right

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 5 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (270,4342,2,0) = some boxR14 := by native_decide

def boxR15 : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(0,3537118876014220),(-24477271140341506,-23117422743655867),(9687242798473936,10763603109415485),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(6458161865649291,7534522176590839)]

def boxR15L : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(0,3537118876014220),(-24477271140341506,-23117422743655867),(9687242798473936,10763603109415485),(-21757574346970227,-19037877553598949),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(6458161865649291,7534522176590839)]

def boxR15LL : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(0,3537118876014220),(-24477271140341506,-23117422743655867),(9687242798473936,10763603109415485),(-21757574346970227,-19037877553598949),(8610882487532388,10763603109415485),(-6799241983428197,-5439393586742557),(6458161865649291,7534522176590839)]

def ruleR15LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 8, 5, 1, 11, 4, 7]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR15LL : EfficientHigh.check ruleR15LL boxR15LL = true := by decide +kernel

theorem areaR15LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LL boxR15LL).symm.trans geometryR15LL) hit)

def boxR15LR : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(0,3537118876014220),(-24477271140341506,-23117422743655867),(9687242798473936,10763603109415485),(-21757574346970227,-19037877553598949),(10763603109415485,12916323731298582),(-6799241983428197,-5439393586742557),(6458161865649291,7534522176590839)]

def ruleR15LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 1, 11, 4, 7]⟩,.terminal⟩] .done

theorem geometryR15LR : EfficientHigh.check ruleR15LR boxR15LR = true := by decide +kernel

theorem areaR15LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LR boxR15LR).symm.trans geometryR15LR) hit)

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15L 6 hit with left | right
  · exact areaR15LL p w left
  · exact areaR15LR p w right

def boxR15R : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(0,3537118876014220),(-24477271140341506,-23117422743655867),(9687242798473936,10763603109415485),(-19037877553598949,-16318180760227671),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(6458161865649291,7534522176590839)]

def ruleR15R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 8, 5, 1, 11, 6, 4, 7]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR15R : EfficientHigh.check ruleR15R boxR15R = true := by decide +kernel

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15R boxR15R).symm.trans geometryR15R) hit)

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 5 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (270,4379,0,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0270B013
