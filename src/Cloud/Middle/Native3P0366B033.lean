import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0366B033
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(0,2358079250676146),(127336279536511924,141484755040568805),(14148475504056880,17685594380071100),(13598483966856391,16318180760227669),(0,8610882487532388),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(1076360310941548,2152720621883097)]

def boxR00L : Box := [(0,2358079250676146),(127336279536511924,141484755040568805),(14148475504056880,17685594380071100),(13598483966856391,16318180760227669),(0,4305441243766194),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(1076360310941548,2152720621883097)]

def ruleR00L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[1, 4, 12, 0, 9, 3]⟩,.terminal⟩] .done

theorem geometryR00L : EfficientHigh.check ruleR00L boxR00L = true := by decide +kernel

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00L boxR00L).symm.trans geometryR00L) hit)

def boxR00R : Box := [(0,2358079250676146),(127336279536511924,141484755040568805),(14148475504056880,17685594380071100),(13598483966856391,16318180760227669),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(1076360310941548,2152720621883097)]

def boxR00RL : Box := [(0,2358079250676146),(127336279536511924,134410517288540364),(14148475504056880,17685594380071100),(13598483966856391,16318180760227669),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(1076360310941548,2152720621883097)]

def boxR00RLL : Box := [(0,2358079250676146),(127336279536511924,134410517288540364),(14148475504056880,17685594380071100),(13598483966856391,16318180760227669),(4305441243766194,8610882487532388),(5439393586742556,8159090380113834),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(1076360310941548,2152720621883097)]

theorem exactR00RLL : native3View.lookup (366,6215,0,0) = some boxR00RLL := by native_decide

theorem areaR00RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,6215,0,0),boxR00RLL,exactR00RLL,hit⟩

def boxR00RLR : Box := [(0,2358079250676146),(127336279536511924,134410517288540364),(14148475504056880,17685594380071100),(13598483966856391,16318180760227669),(4305441243766194,8610882487532388),(8159090380113834,10878787173485113),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(1076360310941548,2152720621883097)]

theorem exactR00RLR : native3View.lookup (366,6215,1,0) = some boxR00RLR := by native_decide

theorem areaR00RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,6215,1,0),boxR00RLR,exactR00RLR,hit⟩

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00RL 5 hit with left | right
  · exact areaR00RLL p w left
  · exact areaR00RLR p w right

def boxR00RR : Box := [(0,2358079250676146),(134410517288540364,141484755040568805),(14148475504056880,17685594380071100),(13598483966856391,16318180760227669),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(1076360310941548,2152720621883097)]

def boxR00RRL : Box := [(0,2358079250676146),(134410517288540364,141484755040568805),(14148475504056880,17685594380071100),(13598483966856391,16318180760227669),(4305441243766194,8610882487532388),(5439393586742556,8159090380113834),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(1076360310941548,2152720621883097)]

theorem exactR00RRL : native3View.lookup (366,6215,2,0) = some boxR00RRL := by native_decide

theorem areaR00RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,6215,2,0),boxR00RRL,exactR00RRL,hit⟩

def boxR00RRR : Box := [(0,2358079250676146),(134410517288540364,141484755040568805),(14148475504056880,17685594380071100),(13598483966856391,16318180760227669),(4305441243766194,8610882487532388),(8159090380113834,10878787173485113),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(1076360310941548,2152720621883097)]

theorem exactR00RRR : native3View.lookup (366,6215,3,0) = some boxR00RRR := by native_decide

theorem areaR00RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,6215,3,0),boxR00RRR,exactR00RRR,hit⟩

theorem areaR00RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00RR 5 hit with left | right
  · exact areaR00RRL p w left
  · exact areaR00RRR p w right

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00R 1 hit with left | right
  · exact areaR00RL p w left
  · exact areaR00RR p w right

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 4 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (366,6215,0,0) = some boxR00 := by native_decide

def boxR01 : Box := [(7074237752028440,9432317002704587),(127336279536511924,141484755040568805),(14148475504056880,17685594380071100),(10878787173485113,13598483966856391),(0,8610882487532388),(0,5439393586742556),(8610882487532388,12916323731298582),(-5439393586742557,-4079545190056918),(1076360310941548,2152720621883097)]

def boxR01L : Box := [(7074237752028440,9432317002704587),(127336279536511924,141484755040568805),(14148475504056880,17685594380071100),(10878787173485113,13598483966856391),(0,4305441243766194),(0,5439393586742556),(8610882487532388,12916323731298582),(-5439393586742557,-4079545190056918),(1076360310941548,2152720621883097)]

def ruleR01L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[1, 4, 12, 0, 9, 2]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := by decide +kernel

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit)

def boxR01R : Box := [(7074237752028440,9432317002704587),(127336279536511924,141484755040568805),(14148475504056880,17685594380071100),(10878787173485113,13598483966856391),(4305441243766194,8610882487532388),(0,5439393586742556),(8610882487532388,12916323731298582),(-5439393586742557,-4079545190056918),(1076360310941548,2152720621883097)]

def boxR01RL : Box := [(7074237752028440,9432317002704587),(127336279536511924,134410517288540364),(14148475504056880,17685594380071100),(10878787173485113,13598483966856391),(4305441243766194,8610882487532388),(0,5439393586742556),(8610882487532388,12916323731298582),(-5439393586742557,-4079545190056918),(1076360310941548,2152720621883097)]

def ruleR01RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 6, 4, 7]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (0,1) .done .done) .done)

theorem geometryR01RL : EfficientHigh.check ruleR01RL boxR01RL = true := by decide +kernel

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RL boxR01RL).symm.trans geometryR01RL) hit)

def boxR01RR : Box := [(7074237752028440,9432317002704587),(134410517288540364,141484755040568805),(14148475504056880,17685594380071100),(10878787173485113,13598483966856391),(4305441243766194,8610882487532388),(0,5439393586742556),(8610882487532388,12916323731298582),(-5439393586742557,-4079545190056918),(1076360310941548,2152720621883097)]

def boxR01RRL : Box := [(7074237752028440,9432317002704587),(134410517288540364,141484755040568805),(14148475504056880,17685594380071100),(10878787173485113,13598483966856391),(4305441243766194,8610882487532388),(0,2719696793371278),(8610882487532388,12916323731298582),(-5439393586742557,-4079545190056918),(1076360310941548,2152720621883097)]

def ruleR01RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 4, 7]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR01RRL : EfficientHigh.check ruleR01RRL boxR01RRL = true := by decide +kernel

theorem areaR01RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRL boxR01RRL).symm.trans geometryR01RRL) hit)

def boxR01RRR : Box := [(7074237752028440,9432317002704587),(134410517288540364,141484755040568805),(14148475504056880,17685594380071100),(10878787173485113,13598483966856391),(4305441243766194,8610882487532388),(2719696793371278,5439393586742556),(8610882487532388,12916323731298582),(-5439393586742557,-4079545190056918),(1076360310941548,2152720621883097)]

theorem exactR01RRR : native3View.lookup (366,6362,0,0) = some boxR01RRR := by native_decide

theorem areaR01RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,6362,0,0),boxR01RRR,exactR01RRR,hit⟩

theorem areaR01RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RR 5 hit with left | right
  · exact areaR01RRL p w left
  · exact areaR01RRR p w right

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01R 1 hit with left | right
  · exact areaR01RL p w left
  · exact areaR01RR p w right

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 4 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (366,6362,0,0) = some boxR01 := by native_decide

def boxR02 : Box := [(7074237752028440,9432317002704587),(127336279536511924,141484755040568805),(14148475504056880,17685594380071100),(10878787173485113,13598483966856391),(0,8610882487532388),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(-5439393586742557,-4079545190056918),(1076360310941548,2152720621883097)]

def boxR02L : Box := [(7074237752028440,9432317002704587),(127336279536511924,141484755040568805),(14148475504056880,17685594380071100),(10878787173485113,13598483966856391),(0,4305441243766194),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(-5439393586742557,-4079545190056918),(1076360310941548,2152720621883097)]

def ruleR02L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[1, 4, 12, 0, 9, 2]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := by decide +kernel

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit)

def boxR02R : Box := [(7074237752028440,9432317002704587),(127336279536511924,141484755040568805),(14148475504056880,17685594380071100),(10878787173485113,13598483966856391),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(-5439393586742557,-4079545190056918),(1076360310941548,2152720621883097)]

def boxR02RL : Box := [(7074237752028440,9432317002704587),(127336279536511924,134410517288540364),(14148475504056880,17685594380071100),(10878787173485113,13598483966856391),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(-5439393586742557,-4079545190056918),(1076360310941548,2152720621883097)]

def ruleR02RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 6, 4, 7]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (0,1) .done .done) .done)

theorem geometryR02RL : EfficientHigh.check ruleR02RL boxR02RL = true := by decide +kernel

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RL boxR02RL).symm.trans geometryR02RL) hit)

def boxR02RR : Box := [(7074237752028440,9432317002704587),(134410517288540364,141484755040568805),(14148475504056880,17685594380071100),(10878787173485113,13598483966856391),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(-5439393586742557,-4079545190056918),(1076360310941548,2152720621883097)]

def boxR02RRL : Box := [(7074237752028440,9432317002704587),(134410517288540364,141484755040568805),(14148475504056880,17685594380071100),(10878787173485113,13598483966856391),(4305441243766194,8610882487532388),(5439393586742556,8159090380113834),(8610882487532388,12916323731298582),(-5439393586742557,-4079545190056918),(1076360310941548,2152720621883097)]

theorem exactR02RRL : native3View.lookup (366,6362,1,0) = some boxR02RRL := by native_decide

theorem areaR02RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,6362,1,0),boxR02RRL,exactR02RRL,hit⟩

def boxR02RRR : Box := [(7074237752028440,9432317002704587),(134410517288540364,141484755040568805),(14148475504056880,17685594380071100),(10878787173485113,13598483966856391),(4305441243766194,8610882487532388),(8159090380113834,10878787173485113),(8610882487532388,12916323731298582),(-5439393586742557,-4079545190056918),(1076360310941548,2152720621883097)]

def ruleR02RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 6, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] (.branch (0,1) .done (.branch (1,1) .done .done))

theorem geometryR02RRR : EfficientHigh.check ruleR02RRR boxR02RRR = true := by decide +kernel

theorem areaR02RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RRR boxR02RRR).symm.trans geometryR02RRR) hit)

theorem areaR02RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02RR 5 hit with left | right
  · exact areaR02RRL p w left
  · exact areaR02RRR p w right

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02R 1 hit with left | right
  · exact areaR02RL p w left
  · exact areaR02RR p w right

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 4 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (366,6362,1,0) = some boxR02 := by native_decide

def boxR03 : Box := [(7074237752028440,9432317002704587),(134410517288540364,141484755040568805),(14148475504056880,17685594380071100),(13598483966856391,16318180760227669),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(-2719696793371279,0),(1076360310941548,2152720621883097)]

def boxR03L : Box := [(7074237752028440,9432317002704587),(134410517288540364,141484755040568805),(14148475504056880,17685594380071100),(13598483966856391,16318180760227669),(4305441243766194,8610882487532388),(5439393586742556,8159090380113834),(8610882487532388,12916323731298582),(-2719696793371279,0),(1076360310941548,2152720621883097)]

def boxR03LL : Box := [(7074237752028440,9432317002704587),(134410517288540364,141484755040568805),(14148475504056880,17685594380071100),(13598483966856391,16318180760227669),(4305441243766194,6458161865649291),(5439393586742556,8159090380113834),(8610882487532388,12916323731298582),(-2719696793371279,0),(1076360310941548,2152720621883097)]

def ruleR03LL : FullHigh.Rule := .corner [⟨⟨17621203980333824,[2, 1, 6, 4, 7, 0, 9]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨21454362761741824,[0, 9, 2, 1, 4]⟩,.terminal⟩,⟨⟨8128994844464128,[0, 9, 2, 1, 11, 4]⟩,.terminal⟩,⟨⟨24853032451388160,[8, 1, 6, 4, 7, 0]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR03LL : EfficientHigh.check ruleR03LL boxR03LL = true := by decide +kernel

theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LL boxR03LL).symm.trans geometryR03LL) hit)

def boxR03LR : Box := [(7074237752028440,9432317002704587),(134410517288540364,141484755040568805),(14148475504056880,17685594380071100),(13598483966856391,16318180760227669),(6458161865649291,8610882487532388),(5439393586742556,8159090380113834),(8610882487532388,12916323731298582),(-2719696793371279,0),(1076360310941548,2152720621883097)]

def boxR03LRL : Box := [(7074237752028440,9432317002704587),(134410517288540364,141484755040568805),(14148475504056880,17685594380071100),(13598483966856391,16318180760227669),(6458161865649291,8610882487532388),(5439393586742556,8159090380113834),(8610882487532388,10763603109415485),(-2719696793371279,0),(1076360310941548,2152720621883097)]

def ruleR03LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 3, 1, 11, 4, 7]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩] (.branch (2,3) (.branch (2,0) (.branch (1,0) .done .done) .done) .done)

theorem geometryR03LRL : EfficientHigh.check ruleR03LRL boxR03LRL = true := by decide +kernel

theorem areaR03LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LRL boxR03LRL).symm.trans geometryR03LRL) hit)

def boxR03LRR : Box := [(7074237752028440,9432317002704587),(134410517288540364,141484755040568805),(14148475504056880,17685594380071100),(13598483966856391,16318180760227669),(6458161865649291,8610882487532388),(5439393586742556,8159090380113834),(10763603109415485,12916323731298582),(-2719696793371279,0),(1076360310941548,2152720621883097)]

def ruleR03LRR : FullHigh.Rule := .corner [⟨⟨17621203980333824,[2, 1, 6, 4, 7, 0, 9]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨21454362761741824,[0, 9, 2, 1, 4]⟩,.terminal⟩,⟨⟨8128994844464128,[0, 9, 2, 1, 11, 4]⟩,.terminal⟩,⟨⟨24853032451388160,[8, 1, 6, 4, 7, 0]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR03LRR : EfficientHigh.check ruleR03LRR boxR03LRR = true := by decide +kernel

theorem areaR03LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LRR boxR03LRR).symm.trans geometryR03LRR) hit)

theorem areaR03LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03LR 6 hit with left | right
  · exact areaR03LRL p w left
  · exact areaR03LRR p w right

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03L 4 hit with left | right
  · exact areaR03LL p w left
  · exact areaR03LR p w right

def boxR03R : Box := [(7074237752028440,9432317002704587),(134410517288540364,141484755040568805),(14148475504056880,17685594380071100),(13598483966856391,16318180760227669),(4305441243766194,8610882487532388),(8159090380113834,10878787173485113),(8610882487532388,12916323731298582),(-2719696793371279,0),(1076360310941548,2152720621883097)]

def boxR03RL : Box := [(7074237752028440,9432317002704587),(134410517288540364,141484755040568805),(14148475504056880,17685594380071100),(13598483966856391,16318180760227669),(4305441243766194,6458161865649291),(8159090380113834,10878787173485113),(8610882487532388,12916323731298582),(-2719696793371279,0),(1076360310941548,2152720621883097)]

def ruleR03RL : FullHigh.Rule := .corner [⟨⟨17621203980333824,[2, 1, 6, 4, 7, 0, 9]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨21454362761741824,[0, 9, 2, 1, 4]⟩,.terminal⟩,⟨⟨8128994844464128,[0, 9, 2, 1, 11, 4]⟩,.terminal⟩,⟨⟨24853032451388160,[8, 1, 6, 4, 7, 0]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR03RL : EfficientHigh.check ruleR03RL boxR03RL = true := by decide +kernel

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RL boxR03RL).symm.trans geometryR03RL) hit)

def boxR03RR : Box := [(7074237752028440,9432317002704587),(134410517288540364,141484755040568805),(14148475504056880,17685594380071100),(13598483966856391,16318180760227669),(6458161865649291,8610882487532388),(8159090380113834,10878787173485113),(8610882487532388,12916323731298582),(-2719696793371279,0),(1076360310941548,2152720621883097)]

def boxR03RRL : Box := [(7074237752028440,9432317002704587),(134410517288540364,141484755040568805),(14148475504056880,17685594380071100),(13598483966856391,16318180760227669),(6458161865649291,8610882487532388),(8159090380113834,10878787173485113),(8610882487532388,10763603109415485),(-2719696793371279,0),(1076360310941548,2152720621883097)]

def ruleR03RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 3, 1, 6, 4, 7]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR03RRL : EfficientHigh.check ruleR03RRL boxR03RRL = true := by decide +kernel

theorem areaR03RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RRL boxR03RRL).symm.trans geometryR03RRL) hit)

def boxR03RRR : Box := [(7074237752028440,9432317002704587),(134410517288540364,141484755040568805),(14148475504056880,17685594380071100),(13598483966856391,16318180760227669),(6458161865649291,8610882487532388),(8159090380113834,10878787173485113),(10763603109415485,12916323731298582),(-2719696793371279,0),(1076360310941548,2152720621883097)]

def ruleR03RRR : FullHigh.Rule := .corner [⟨⟨17621203980333824,[2, 1, 6, 4, 7, 0, 9]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨21454362761741824,[0, 9, 2, 1, 4]⟩,.terminal⟩,⟨⟨8128994844464128,[0, 9, 2, 1, 11, 4]⟩,.terminal⟩,⟨⟨24853032451388160,[8, 1, 6, 4, 7, 0]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR03RRR : EfficientHigh.check ruleR03RRR boxR03RRR = true := by decide +kernel

theorem areaR03RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RRR boxR03RRR).symm.trans geometryR03RRR) hit)

theorem areaR03RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03RR 6 hit with left | right
  · exact areaR03RRL p w left
  · exact areaR03RRR p w right

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03R 4 hit with left | right
  · exact areaR03RL p w left
  · exact areaR03RR p w right

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 5 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (366,6376,0,0) = some boxR03 := by native_decide

def boxR04 : Box := [(0,4716158501352293),(127336279536511924,141484755040568805),(14148475504056880,21222713256085320),(16318180760227669,21757574346970226),(5381801554707742,6458161865649291),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(-5439393586742557,0),(2152720621883097,4305441243766194)]

def boxR04L : Box := [(0,4716158501352293),(127336279536511924,134410517288540364),(14148475504056880,21222713256085320),(16318180760227669,21757574346970226),(5381801554707742,6458161865649291),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(-5439393586742557,0),(2152720621883097,4305441243766194)]

def ruleR04L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 4, 7]⟩,.terminal⟩] (.branch (1,1) (.branch (0,0) (.branch (1,0) .done (.branch (2,3) .done .done)) .done) .done)

theorem geometryR04L : EfficientHigh.check ruleR04L boxR04L = true := by decide +kernel

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04L boxR04L).symm.trans geometryR04L) hit)

def boxR04R : Box := [(0,4716158501352293),(134410517288540364,141484755040568805),(14148475504056880,21222713256085320),(16318180760227669,21757574346970226),(5381801554707742,6458161865649291),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(-5439393586742557,0),(2152720621883097,4305441243766194)]

def boxR04RL : Box := [(0,4716158501352293),(134410517288540364,141484755040568805),(14148475504056880,21222713256085320),(16318180760227669,19037877553598947),(5381801554707742,6458161865649291),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(-5439393586742557,0),(2152720621883097,4305441243766194)]

def ruleR04RL : FullHigh.Rule := .corner [⟨⟨26655330857414912,[1, 4, 12, 0, 9, 2, 3]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩,⟨⟨5176192399497728,[2, 3, 1, 11, 4, 12, 0, 9]⟩,(.cut 0 4 true (.side 3 true) .terminal .terminal)⟩,⟨⟨38255384486094336,[0, 9, 2, 3, 1, 11, 4]⟩,.terminal⟩,⟨⟨1970686294920960,[0, 9, 3, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR04RL : EfficientHigh.check ruleR04RL boxR04RL = true := by decide +kernel

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RL boxR04RL).symm.trans geometryR04RL) hit)

def boxR04RR : Box := [(0,4716158501352293),(134410517288540364,141484755040568805),(14148475504056880,21222713256085320),(19037877553598947,21757574346970226),(5381801554707742,6458161865649291),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(-5439393586742557,0),(2152720621883097,4305441243766194)]

def boxR04RRL : Box := [(0,4716158501352293),(134410517288540364,141484755040568805),(14148475504056880,21222713256085320),(19037877553598947,21757574346970226),(5381801554707742,6458161865649291),(5439393586742556,8159090380113834),(8610882487532388,12916323731298582),(-5439393586742557,0),(2152720621883097,4305441243766194)]

def ruleR04RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 4, 7]⟩,.terminal⟩] .done

theorem geometryR04RRL : EfficientHigh.check ruleR04RRL boxR04RRL = true := by decide +kernel

theorem areaR04RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRL boxR04RRL).symm.trans geometryR04RRL) hit)

def boxR04RRR : Box := [(0,4716158501352293),(134410517288540364,141484755040568805),(14148475504056880,21222713256085320),(19037877553598947,21757574346970226),(5381801554707742,6458161865649291),(8159090380113834,10878787173485113),(8610882487532388,12916323731298582),(-5439393586742557,0),(2152720621883097,4305441243766194)]

theorem exactR04RRR : native3View.lookup (366,6492,0,0) = some boxR04RRR := by native_decide

theorem areaR04RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,6492,0,0),boxR04RRR,exactR04RRR,hit⟩

theorem areaR04RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04RR 5 hit with left | right
  · exact areaR04RRL p w left
  · exact areaR04RRR p w right

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04R 3 hit with left | right
  · exact areaR04RL p w left
  · exact areaR04RR p w right

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 1 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (366,6492,0,0) = some boxR04 := by native_decide

def boxR05 : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(14148475504056880,17685594380071100),(10878787173485113,13598483966856391),(7534522176590839,8610882487532388),(8159090380113834,10878787173485113),(8610882487532388,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR05L : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(14148475504056880,17685594380071100),(10878787173485113,13598483966856391),(7534522176590839,8610882487532388),(8159090380113834,10878787173485113),(8610882487532388,10763603109415485),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR05L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[7, 0, 9, 8, 2, 5, 1, 11, 6, 4]⟩,(.cut 0 5 true (.side 0 true) (.cut 0 2 true (.side 0 true) .terminal .terminal) (.cut 2 5 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR05L : EfficientHigh.check ruleR05L boxR05L = true := by decide +kernel

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05L boxR05L).symm.trans geometryR05L) hit)

def boxR05R : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(14148475504056880,17685594380071100),(10878787173485113,13598483966856391),(7534522176590839,8610882487532388),(8159090380113834,10878787173485113),(10763603109415485,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR05R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 6, 4, 7]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR05R : EfficientHigh.check ruleR05R boxR05R = true := by decide +kernel

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05R boxR05R).symm.trans geometryR05R) hit)

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 6 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (366,6511,0,0) = some boxR05 := by native_decide

def boxR06 : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(14148475504056880,17685594380071100),(13598483966856391,16318180760227669),(7534522176590839,8610882487532388),(8159090380113834,10878787173485113),(8610882487532388,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR06L : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(14148475504056880,17685594380071100),(13598483966856391,16318180760227669),(7534522176590839,8610882487532388),(8159090380113834,10878787173485113),(8610882487532388,10763603109415485),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR06L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[7, 0, 9, 8, 2, 5, 1, 11, 6, 4]⟩,(.cut 0 5 true (.side 0 true) (.cut 0 2 true (.side 0 true) .terminal .terminal) (.cut 2 5 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR06L : EfficientHigh.check ruleR06L boxR06L = true := by decide +kernel

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06L boxR06L).symm.trans geometryR06L) hit)

def boxR06R : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(14148475504056880,17685594380071100),(13598483966856391,16318180760227669),(7534522176590839,8610882487532388),(8159090380113834,10878787173485113),(10763603109415485,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR06R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 6, 4, 7]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR06R : EfficientHigh.check ruleR06R boxR06R = true := by decide +kernel

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06R boxR06R).symm.trans geometryR06R) hit)

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 6 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (366,6511,1,0) = some boxR06 := by native_decide

def boxR07 : Box := [(4716158501352293,7074237752028440),(134410517288540364,141484755040568805),(19454153818078210,21222713256085320),(10878787173485113,16318180760227669),(7534522176590839,8610882487532388),(0,5439393586742556),(8610882487532388,12916323731298582),(-5439393586742557,0),(2152720621883097,3229080932824645)]

def boxR07L : Box := [(4716158501352293,7074237752028440),(134410517288540364,141484755040568805),(19454153818078210,21222713256085320),(10878787173485113,16318180760227669),(7534522176590839,8610882487532388),(0,5439393586742556),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,3229080932824645)]

def ruleR07L : FullHigh.Rule := .corner [⟨⟨36127421269551872,[4, 0, 9, 2, 3, 1]⟩,.terminal⟩,⟨⟨13700557357185792,[0, 9, 3, 1, 4]⟩,.terminal⟩,⟨⟨5880587375415808,[0, 9, 2, 1, 11, 4]⟩,.terminal⟩,⟨⟨16349028035774464,[0, 9, 1, 4]⟩,.terminal⟩] (.branch (2,1) .done (.branch (2,3) (.branch (0,0) (.branch (0,1) .done (.branch (0,3) .done .done)) .done) .done))

theorem geometryR07L : EfficientHigh.check ruleR07L boxR07L = true := by decide +kernel

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07L boxR07L).symm.trans geometryR07L) hit)

def boxR07R : Box := [(4716158501352293,7074237752028440),(134410517288540364,141484755040568805),(19454153818078210,21222713256085320),(10878787173485113,16318180760227669),(7534522176590839,8610882487532388),(0,5439393586742556),(8610882487532388,12916323731298582),(-2719696793371279,0),(2152720621883097,3229080932824645)]

def ruleR07R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 3, 1, 11, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] (.branch (1,1) .done .done)

theorem geometryR07R : EfficientHigh.check ruleR07R boxR07R = true := by decide +kernel

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07R boxR07R).symm.trans geometryR07R) hit)

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 7 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (366,6532,0,0) = some boxR07 := by native_decide

def boxR08 : Box := [(4716158501352293,7074237752028440),(127336279536511924,134410517288540364),(19454153818078210,21222713256085320),(10878787173485113,16318180760227669),(7534522176590839,8610882487532388),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(-5439393586742557,0),(2152720621883097,3229080932824645)]

def boxR08L : Box := [(4716158501352293,7074237752028440),(127336279536511924,134410517288540364),(19454153818078210,21222713256085320),(10878787173485113,16318180760227669),(7534522176590839,8610882487532388),(5439393586742556,8159090380113834),(8610882487532388,12916323731298582),(-5439393586742557,0),(2152720621883097,3229080932824645)]

def boxR08LL : Box := [(4716158501352293,7074237752028440),(127336279536511924,134410517288540364),(19454153818078210,21222713256085320),(10878787173485113,16318180760227669),(7534522176590839,8610882487532388),(5439393586742556,8159090380113834),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,3229080932824645)]

def ruleR08LL : FullHigh.Rule := .corner [⟨⟨36127421269551872,[4, 0, 9, 2, 3, 1]⟩,.terminal⟩,⟨⟨13700557357185792,[0, 9, 3, 1, 4]⟩,.terminal⟩,⟨⟨5880587375415808,[0, 9, 2, 1, 11, 4]⟩,.terminal⟩,⟨⟨16349028035774464,[0, 9, 1, 4]⟩,.terminal⟩] (.branch (2,1) .done (.branch (2,3) (.branch (0,0) (.branch (0,1) .done (.branch (0,3) .done .done)) .done) .done))

theorem geometryR08LL : EfficientHigh.check ruleR08LL boxR08LL = true := by decide +kernel

theorem areaR08LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LL boxR08LL).symm.trans geometryR08LL) hit)

def boxR08LR : Box := [(4716158501352293,7074237752028440),(127336279536511924,134410517288540364),(19454153818078210,21222713256085320),(10878787173485113,16318180760227669),(7534522176590839,8610882487532388),(5439393586742556,8159090380113834),(8610882487532388,12916323731298582),(-2719696793371279,0),(2152720621883097,3229080932824645)]

def ruleR08LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 3, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (2,3) (.branch (2,0) (.branch (2,1) .done (.branch (0,1) .done (.branch (1,3) .done .done))) .done) .done) .done)

theorem geometryR08LR : EfficientHigh.check ruleR08LR boxR08LR = true := by decide +kernel

theorem areaR08LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LR boxR08LR).symm.trans geometryR08LR) hit)

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08L 7 hit with left | right
  · exact areaR08LL p w left
  · exact areaR08LR p w right

def boxR08R : Box := [(4716158501352293,7074237752028440),(127336279536511924,134410517288540364),(19454153818078210,21222713256085320),(10878787173485113,16318180760227669),(7534522176590839,8610882487532388),(8159090380113834,10878787173485113),(8610882487532388,12916323731298582),(-5439393586742557,0),(2152720621883097,3229080932824645)]

def boxR08RL : Box := [(4716158501352293,7074237752028440),(127336279536511924,134410517288540364),(19454153818078210,21222713256085320),(10878787173485113,16318180760227669),(7534522176590839,8610882487532388),(8159090380113834,10878787173485113),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,3229080932824645)]

def ruleR08RL : FullHigh.Rule := .corner [⟨⟨36127421269551872,[4, 0, 9, 2, 3, 1]⟩,.terminal⟩,⟨⟨13700557357185792,[0, 9, 3, 1, 4]⟩,.terminal⟩,⟨⟨5880587375415808,[0, 9, 2, 1, 11, 4]⟩,.terminal⟩,⟨⟨16349028035774464,[0, 9, 1, 4]⟩,.terminal⟩] (.branch (2,1) .done (.branch (2,3) (.branch (0,0) (.branch (0,1) .done (.branch (0,3) .done .done)) .done) .done))

theorem geometryR08RL : EfficientHigh.check ruleR08RL boxR08RL = true := by decide +kernel

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RL boxR08RL).symm.trans geometryR08RL) hit)

def boxR08RR : Box := [(4716158501352293,7074237752028440),(127336279536511924,134410517288540364),(19454153818078210,21222713256085320),(10878787173485113,16318180760227669),(7534522176590839,8610882487532388),(8159090380113834,10878787173485113),(8610882487532388,12916323731298582),(-2719696793371279,0),(2152720621883097,3229080932824645)]

def boxR08RRL : Box := [(4716158501352293,7074237752028440),(127336279536511924,134410517288540364),(19454153818078210,21222713256085320),(10878787173485113,13598483966856391),(7534522176590839,8610882487532388),(8159090380113834,10878787173485113),(8610882487532388,12916323731298582),(-2719696793371279,0),(2152720621883097,3229080932824645)]

def ruleR08RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 3, 1, 11, 6, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR08RRL : EfficientHigh.check ruleR08RRL boxR08RRL = true := by decide +kernel

theorem areaR08RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RRL boxR08RRL).symm.trans geometryR08RRL) hit)

def boxR08RRR : Box := [(4716158501352293,7074237752028440),(127336279536511924,134410517288540364),(19454153818078210,21222713256085320),(13598483966856391,16318180760227669),(7534522176590839,8610882487532388),(8159090380113834,10878787173485113),(8610882487532388,12916323731298582),(-2719696793371279,0),(2152720621883097,3229080932824645)]

def ruleR08RRR : FullHigh.Rule := .corner [⟨⟨36127421269551872,[4, 0, 9, 2, 3, 1]⟩,.terminal⟩,⟨⟨13700557357185792,[0, 9, 3, 1, 4]⟩,.terminal⟩,⟨⟨5880587375415808,[0, 9, 2, 1, 11, 4]⟩,.terminal⟩,⟨⟨16349028035774464,[0, 9, 1, 4]⟩,.terminal⟩] .done

theorem geometryR08RRR : EfficientHigh.check ruleR08RRR boxR08RRR = true := by decide +kernel

theorem areaR08RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RRR boxR08RRR).symm.trans geometryR08RRR) hit)

theorem areaR08RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08RR 3 hit with left | right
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

theorem source_R08 : hybridView.lookup (366,6532,1,0) = some boxR08 := by native_decide

def boxR09 : Box := [(4716158501352293,9432317002704587),(127336279536511924,134410517288540364),(17685594380071100,21222713256085320),(10878787173485113,16318180760227669),(7534522176590839,8610882487532388),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(-1359848396685640,0),(3229080932824645,4305441243766194)]

def boxR09L : Box := [(4716158501352293,9432317002704587),(127336279536511924,134410517288540364),(17685594380071100,21222713256085320),(10878787173485113,16318180760227669),(7534522176590839,8610882487532388),(5439393586742556,8159090380113834),(8610882487532388,12916323731298582),(-1359848396685640,0),(3229080932824645,4305441243766194)]

def ruleR09L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 11, 6, 4, 7]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 3 true) .terminal .terminal) .terminal)⟩] (.branch (1,1) (.branch (0,1) .done (.branch (2,3) (.branch (1,3) .done (.branch (0,3) .done .done)) .done)) .done)

theorem geometryR09L : EfficientHigh.check ruleR09L boxR09L = true := by decide +kernel

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09L boxR09L).symm.trans geometryR09L) hit)

def boxR09R : Box := [(4716158501352293,9432317002704587),(127336279536511924,134410517288540364),(17685594380071100,21222713256085320),(10878787173485113,16318180760227669),(7534522176590839,8610882487532388),(8159090380113834,10878787173485113),(8610882487532388,12916323731298582),(-1359848396685640,0),(3229080932824645,4305441243766194)]

def boxR09RL : Box := [(4716158501352293,9432317002704587),(127336279536511924,134410517288540364),(17685594380071100,21222713256085320),(10878787173485113,13598483966856391),(7534522176590839,8610882487532388),(8159090380113834,10878787173485113),(8610882487532388,12916323731298582),(-1359848396685640,0),(3229080932824645,4305441243766194)]

def ruleR09RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR09RL : EfficientHigh.check ruleR09RL boxR09RL = true := by decide +kernel

theorem areaR09RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RL boxR09RL).symm.trans geometryR09RL) hit)

def boxR09RR : Box := [(4716158501352293,9432317002704587),(127336279536511924,134410517288540364),(17685594380071100,21222713256085320),(13598483966856391,16318180760227669),(7534522176590839,8610882487532388),(8159090380113834,10878787173485113),(8610882487532388,12916323731298582),(-1359848396685640,0),(3229080932824645,4305441243766194)]

def boxR09RRL : Box := [(4716158501352293,9432317002704587),(127336279536511924,134410517288540364),(17685594380071100,21222713256085320),(13598483966856391,16318180760227669),(7534522176590839,8610882487532388),(8159090380113834,10878787173485113),(8610882487532388,10763603109415485),(-1359848396685640,0),(3229080932824645,4305441243766194)]

theorem exactR09RRL : native3View.lookup (366,6541,0,0) = some boxR09RRL := by native_decide

theorem areaR09RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,6541,0,0),boxR09RRL,exactR09RRL,hit⟩

def boxR09RRR : Box := [(4716158501352293,9432317002704587),(127336279536511924,134410517288540364),(17685594380071100,21222713256085320),(13598483966856391,16318180760227669),(7534522176590839,8610882487532388),(8159090380113834,10878787173485113),(10763603109415485,12916323731298582),(-1359848396685640,0),(3229080932824645,4305441243766194)]

def ruleR09RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 11, 6, 4, 7]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 3 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR09RRR : EfficientHigh.check ruleR09RRR boxR09RRR = true := by decide +kernel

theorem areaR09RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RRR boxR09RRR).symm.trans geometryR09RRR) hit)

theorem areaR09RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09RR 6 hit with left | right
  · exact areaR09RRL p w left
  · exact areaR09RRR p w right

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09R 3 hit with left | right
  · exact areaR09RL p w left
  · exact areaR09RR p w right

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 5 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (366,6541,0,0) = some boxR09 := by native_decide

def boxR10 : Box := [(4716158501352293,9432317002704587),(127336279536511924,134410517288540364),(15917034942063990,17685594380071100),(16318180760227669,21757574346970226),(9687242798473936,10763603109415485),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(-4079545190056918,-2719696793371279),(2152720621883097,3229080932824645)]

def boxR10L : Box := [(4716158501352293,9432317002704587),(127336279536511924,134410517288540364),(15917034942063990,17685594380071100),(16318180760227669,19037877553598947),(9687242798473936,10763603109415485),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(-4079545190056918,-2719696793371279),(2152720621883097,3229080932824645)]

def boxR10LL : Box := [(4716158501352293,9432317002704587),(127336279536511924,134410517288540364),(15917034942063990,17685594380071100),(16318180760227669,19037877553598947),(9687242798473936,10763603109415485),(5439393586742556,8159090380113834),(8610882487532388,12916323731298582),(-4079545190056918,-2719696793371279),(2152720621883097,3229080932824645)]

def boxR10LLL : Box := [(4716158501352293,9432317002704587),(127336279536511924,134410517288540364),(15917034942063990,17685594380071100),(16318180760227669,19037877553598947),(9687242798473936,10763603109415485),(5439393586742556,8159090380113834),(8610882487532388,10763603109415485),(-4079545190056918,-2719696793371279),(2152720621883097,3229080932824645)]

def ruleR10LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 1, 3, 4, 7]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR10LLL : EfficientHigh.check ruleR10LLL boxR10LLL = true := by decide +kernel

theorem areaR10LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LLL boxR10LLL).symm.trans geometryR10LLL) hit)

def boxR10LLR : Box := [(4716158501352293,9432317002704587),(127336279536511924,134410517288540364),(15917034942063990,17685594380071100),(16318180760227669,19037877553598947),(9687242798473936,10763603109415485),(5439393586742556,8159090380113834),(10763603109415485,12916323731298582),(-4079545190056918,-2719696793371279),(2152720621883097,3229080932824645)]

def ruleR10LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 1, 3, 4, 7]⟩,.terminal⟩] .done

theorem geometryR10LLR : EfficientHigh.check ruleR10LLR boxR10LLR = true := by decide +kernel

theorem areaR10LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LLR boxR10LLR).symm.trans geometryR10LLR) hit)

theorem areaR10LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10LL 6 hit with left | right
  · exact areaR10LLL p w left
  · exact areaR10LLR p w right

def boxR10LR : Box := [(4716158501352293,9432317002704587),(127336279536511924,134410517288540364),(15917034942063990,17685594380071100),(16318180760227669,19037877553598947),(9687242798473936,10763603109415485),(8159090380113834,10878787173485113),(8610882487532388,12916323731298582),(-4079545190056918,-2719696793371279),(2152720621883097,3229080932824645)]

def boxR10LRL : Box := [(4716158501352293,9432317002704587),(127336279536511924,134410517288540364),(15917034942063990,17685594380071100),(16318180760227669,19037877553598947),(9687242798473936,10763603109415485),(8159090380113834,10878787173485113),(8610882487532388,10763603109415485),(-4079545190056918,-2719696793371279),(2152720621883097,3229080932824645)]

def ruleR10LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 1, 3, 4, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR10LRL : EfficientHigh.check ruleR10LRL boxR10LRL = true := by decide +kernel

theorem areaR10LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LRL boxR10LRL).symm.trans geometryR10LRL) hit)

def boxR10LRR : Box := [(4716158501352293,9432317002704587),(127336279536511924,134410517288540364),(15917034942063990,17685594380071100),(16318180760227669,19037877553598947),(9687242798473936,10763603109415485),(8159090380113834,10878787173485113),(10763603109415485,12916323731298582),(-4079545190056918,-2719696793371279),(2152720621883097,3229080932824645)]

def ruleR10LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 1, 3, 6, 4, 7]⟩,(.rotate 1 .terminal)⟩] .done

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

def boxR10R : Box := [(4716158501352293,9432317002704587),(127336279536511924,134410517288540364),(15917034942063990,17685594380071100),(19037877553598947,21757574346970226),(9687242798473936,10763603109415485),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(-4079545190056918,-2719696793371279),(2152720621883097,3229080932824645)]

def ruleR10R : FullHigh.Rule := .corner [⟨⟨50693089437550592,[0, 9, 1, 4, 12]⟩,.terminal⟩,⟨⟨21364504600377344,[9, 1, 3, 4, 12, 0]⟩,.terminal⟩] .done

theorem geometryR10R : EfficientHigh.check ruleR10R boxR10R = true := by decide +kernel

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10R boxR10R).symm.trans geometryR10R) hit)

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 3 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (366,6689,0,0) = some boxR10 := by native_decide

def boxR11 : Box := [(0,9432317002704587),(127336279536511924,134410517288540364),(17685594380071100,19454153818078210),(14958332363542030,16318180760227669),(9687242798473936,10763603109415485),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(-2719696793371279,0),(3229080932824645,4305441243766194)]

def boxR11L : Box := [(0,9432317002704587),(127336279536511924,134410517288540364),(17685594380071100,19454153818078210),(14958332363542030,16318180760227669),(9687242798473936,10763603109415485),(5439393586742556,8159090380113834),(8610882487532388,12916323731298582),(-2719696793371279,0),(3229080932824645,4305441243766194)]

def ruleR11L : FullHigh.Rule := .corner [⟨⟨6911007359261696,[0, 9, 8, 1, 4]⟩,.terminal⟩,⟨⟨55540585623305216,[9, 1, 11, 4, 12, 0]⟩,.terminal⟩,⟨⟨9323782832992000,[0, 9, 1, 4, 7]⟩,.terminal⟩,⟨⟨282218222369024,[0, 9, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR11L : EfficientHigh.check ruleR11L boxR11L = true := by decide +kernel

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11L boxR11L).symm.trans geometryR11L) hit)

def boxR11R : Box := [(0,9432317002704587),(127336279536511924,134410517288540364),(17685594380071100,19454153818078210),(14958332363542030,16318180760227669),(9687242798473936,10763603109415485),(8159090380113834,10878787173485113),(8610882487532388,12916323731298582),(-2719696793371279,0),(3229080932824645,4305441243766194)]

def ruleR11R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR11R : EfficientHigh.check ruleR11R boxR11R = true := by decide +kernel

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11R boxR11R).symm.trans geometryR11R) hit)

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 5 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (366,6730,0,0) = some boxR11 := by native_decide

def boxR12 : Box := [(0,2358079250676146),(113187804032455044,127336279536511924),(14148475504056880,17685594380071100),(10878787173485113,16318180760227669),(10763603109415485,11839963420357033),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777),(-5439393586742557,0),(2152720621883097,3229080932824645)]

def boxR12L : Box := [(0,2358079250676146),(113187804032455044,127336279536511924),(14148475504056880,17685594380071100),(10878787173485113,16318180760227669),(10763603109415485,11839963420357033),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(-5439393586742557,0),(2152720621883097,3229080932824645)]

def ruleR12L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 1, 6, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR12L : EfficientHigh.check ruleR12L boxR12L = true := by decide +kernel

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12L boxR12L).symm.trans geometryR12L) hit)

def boxR12R : Box := [(0,2358079250676146),(113187804032455044,127336279536511924),(14148475504056880,17685594380071100),(10878787173485113,16318180760227669),(10763603109415485,11839963420357033),(5439393586742556,10878787173485113),(12916323731298582,17221764975064777),(-5439393586742557,0),(2152720621883097,3229080932824645)]

def ruleR12R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 1, 6, 4, 7]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR12R : EfficientHigh.check ruleR12R boxR12R = true := by decide +kernel

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12R boxR12R).symm.trans geometryR12R) hit)

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 6 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (366,6735,0,0) = some boxR12 := by native_decide

def boxR13 : Box := [(0,2358079250676146),(113187804032455044,127336279536511924),(14148475504056880,17685594380071100),(16318180760227669,21757574346970226),(10763603109415485,11839963420357033),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777),(-5439393586742557,0),(2152720621883097,3229080932824645)]

def boxR13L : Box := [(0,2358079250676146),(113187804032455044,127336279536511924),(14148475504056880,17685594380071100),(16318180760227669,21757574346970226),(10763603109415485,11839963420357033),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(-5439393586742557,0),(2152720621883097,3229080932824645)]

def boxR13LL : Box := [(0,2358079250676146),(113187804032455044,120262041784483484),(14148475504056880,17685594380071100),(16318180760227669,21757574346970226),(10763603109415485,11839963420357033),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(-5439393586742557,0),(2152720621883097,3229080932824645)]

def ruleR13LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 1, 3, 4, 7]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR13LL : EfficientHigh.check ruleR13LL boxR13LL = true := by decide +kernel

theorem areaR13LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LL boxR13LL).symm.trans geometryR13LL) hit)

def boxR13LR : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(14148475504056880,17685594380071100),(16318180760227669,21757574346970226),(10763603109415485,11839963420357033),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(-5439393586742557,0),(2152720621883097,3229080932824645)]

def boxR13LRL : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(14148475504056880,17685594380071100),(16318180760227669,19037877553598947),(10763603109415485,11839963420357033),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(-5439393586742557,0),(2152720621883097,3229080932824645)]

theorem exactR13LRL : native3View.lookup (366,6735,0,0) = some boxR13LRL := by native_decide

theorem areaR13LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,6735,0,0),boxR13LRL,exactR13LRL,hit⟩

def boxR13LRR : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(14148475504056880,17685594380071100),(19037877553598947,21757574346970226),(10763603109415485,11839963420357033),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(-5439393586742557,0),(2152720621883097,3229080932824645)]

def ruleR13LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 1, 3, 4, 7]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR13LRR : EfficientHigh.check ruleR13LRR boxR13LRR = true := by decide +kernel

theorem areaR13LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LRR boxR13LRR).symm.trans geometryR13LRR) hit)

theorem areaR13LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13LR 3 hit with left | right
  · exact areaR13LRL p w left
  · exact areaR13LRR p w right

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13L 1 hit with left | right
  · exact areaR13LL p w left
  · exact areaR13LR p w right

def boxR13R : Box := [(0,2358079250676146),(113187804032455044,127336279536511924),(14148475504056880,17685594380071100),(16318180760227669,21757574346970226),(10763603109415485,11839963420357033),(5439393586742556,10878787173485113),(12916323731298582,17221764975064777),(-5439393586742557,0),(2152720621883097,3229080932824645)]

def ruleR13R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 1, 3, 4, 7]⟩,.terminal⟩] .done

theorem geometryR13R : EfficientHigh.check ruleR13R boxR13R = true := by decide +kernel

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13R boxR13R).symm.trans geometryR13R) hit)

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 6 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (366,6735,1,0) = some boxR13 := by native_decide

def boxR14 : Box := [(0,2358079250676146),(127336279536511924,141484755040568805),(14148475504056880,17685594380071100),(10878787173485113,16318180760227669),(10763603109415485,11839963420357033),(0,5439393586742556),(8610882487532388,17221764975064777),(-5439393586742557,0),(2152720621883097,3229080932824645)]

def boxR14L : Box := [(0,2358079250676146),(127336279536511924,141484755040568805),(14148475504056880,17685594380071100),(10878787173485113,16318180760227669),(10763603109415485,11839963420357033),(0,5439393586742556),(8610882487532388,12916323731298582),(-5439393586742557,0),(2152720621883097,3229080932824645)]

def ruleR14L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 1, 4, 7]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR14L : EfficientHigh.check ruleR14L boxR14L = true := by decide +kernel

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14L boxR14L).symm.trans geometryR14L) hit)

def boxR14R : Box := [(0,2358079250676146),(127336279536511924,141484755040568805),(14148475504056880,17685594380071100),(10878787173485113,16318180760227669),(10763603109415485,11839963420357033),(0,5439393586742556),(12916323731298582,17221764975064777),(-5439393586742557,0),(2152720621883097,3229080932824645)]

def ruleR14R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 1, 4, 7]⟩,.terminal⟩] .done

theorem geometryR14R : EfficientHigh.check ruleR14R boxR14R = true := by decide +kernel

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14R boxR14R).symm.trans geometryR14R) hit)

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 6 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (366,6735,2,0) = some boxR14 := by native_decide

def boxR15 : Box := [(0,2358079250676146),(127336279536511924,141484755040568805),(14148475504056880,17685594380071100),(10878787173485113,16318180760227669),(10763603109415485,11839963420357033),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777),(-5439393586742557,0),(2152720621883097,3229080932824645)]

def boxR15L : Box := [(0,2358079250676146),(127336279536511924,141484755040568805),(14148475504056880,17685594380071100),(10878787173485113,16318180760227669),(10763603109415485,11839963420357033),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(-5439393586742557,0),(2152720621883097,3229080932824645)]

def boxR15LL : Box := [(0,2358079250676146),(127336279536511924,134410517288540364),(14148475504056880,17685594380071100),(10878787173485113,16318180760227669),(10763603109415485,11839963420357033),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(-5439393586742557,0),(2152720621883097,3229080932824645)]

def boxR15LLL : Box := [(0,2358079250676146),(127336279536511924,134410517288540364),(14148475504056880,17685594380071100),(10878787173485113,16318180760227669),(10763603109415485,11839963420357033),(5439393586742556,8159090380113834),(8610882487532388,12916323731298582),(-5439393586742557,0),(2152720621883097,3229080932824645)]

theorem exactR15LLL : native3View.lookup (366,6735,1,0) = some boxR15LLL := by native_decide

theorem areaR15LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,6735,1,0),boxR15LLL,exactR15LLL,hit⟩

def boxR15LLR : Box := [(0,2358079250676146),(127336279536511924,134410517288540364),(14148475504056880,17685594380071100),(10878787173485113,16318180760227669),(10763603109415485,11839963420357033),(8159090380113834,10878787173485113),(8610882487532388,12916323731298582),(-5439393586742557,0),(2152720621883097,3229080932824645)]

def ruleR15LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 1, 6, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR15LLR : EfficientHigh.check ruleR15LLR boxR15LLR = true := by decide +kernel

theorem areaR15LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LLR boxR15LLR).symm.trans geometryR15LLR) hit)

theorem areaR15LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15LL 5 hit with left | right
  · exact areaR15LLL p w left
  · exact areaR15LLR p w right

def boxR15LR : Box := [(0,2358079250676146),(134410517288540364,141484755040568805),(14148475504056880,17685594380071100),(10878787173485113,16318180760227669),(10763603109415485,11839963420357033),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(-5439393586742557,0),(2152720621883097,3229080932824645)]

def boxR15LRL : Box := [(0,2358079250676146),(134410517288540364,141484755040568805),(14148475504056880,17685594380071100),(10878787173485113,16318180760227669),(10763603109415485,11839963420357033),(5439393586742556,8159090380113834),(8610882487532388,12916323731298582),(-5439393586742557,0),(2152720621883097,3229080932824645)]

def ruleR15LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 1, 4, 7]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR15LRL : EfficientHigh.check ruleR15LRL boxR15LRL = true := by decide +kernel

theorem areaR15LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LRL boxR15LRL).symm.trans geometryR15LRL) hit)

def boxR15LRR : Box := [(0,2358079250676146),(134410517288540364,141484755040568805),(14148475504056880,17685594380071100),(10878787173485113,16318180760227669),(10763603109415485,11839963420357033),(8159090380113834,10878787173485113),(8610882487532388,12916323731298582),(-5439393586742557,0),(2152720621883097,3229080932824645)]

theorem exactR15LRR : native3View.lookup (366,6735,2,0) = some boxR15LRR := by native_decide

theorem areaR15LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,6735,2,0),boxR15LRR,exactR15LRR,hit⟩

theorem areaR15LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15LR 5 hit with left | right
  · exact areaR15LRL p w left
  · exact areaR15LRR p w right

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15L 1 hit with left | right
  · exact areaR15LL p w left
  · exact areaR15LR p w right

def boxR15R : Box := [(0,2358079250676146),(127336279536511924,141484755040568805),(14148475504056880,17685594380071100),(10878787173485113,16318180760227669),(10763603109415485,11839963420357033),(5439393586742556,10878787173485113),(12916323731298582,17221764975064777),(-5439393586742557,0),(2152720621883097,3229080932824645)]

def ruleR15R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 1, 6, 4, 7]⟩,(.cut 2 5 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR15R : EfficientHigh.check ruleR15R boxR15R = true := by decide +kernel

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15R boxR15R).symm.trans geometryR15R) hit)

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 6 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (366,6735,3,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0366B033
