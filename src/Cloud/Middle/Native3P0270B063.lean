import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0270B063
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-20397725950284588,-19037877553598949),(9687242798473936,10763603109415485),(-21757574346970227,-16318180760227671),(9687242798473936,10763603109415485),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR00L : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-20397725950284588,-19037877553598949),(9687242798473936,10763603109415485),(-21757574346970227,-19037877553598949),(9687242798473936,10763603109415485),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR00LL : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-20397725950284588,-19037877553598949),(9687242798473936,10763603109415485),(-21757574346970227,-19037877553598949),(9687242798473936,10763603109415485),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR00LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 9, 10, 1, 11, 4, 7]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR00LL : EfficientHigh.check ruleR00LL boxR00LL = true := by decide +kernel

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LL boxR00LL).symm.trans geometryR00LL) hit)

def boxR00LR : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-20397725950284588,-19037877553598949),(9687242798473936,10763603109415485),(-21757574346970227,-19037877553598949),(9687242798473936,10763603109415485),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR00LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 8, 5, 1, 4, 7]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] (.branch (1,1) .done (.branch (1,0) .done (.branch (0,1) .done .done)))

theorem geometryR00LR : EfficientHigh.check ruleR00LR boxR00LR = true := by decide +kernel

theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LR boxR00LR).symm.trans geometryR00LR) hit)

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 8 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right

def boxR00R : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-20397725950284588,-19037877553598949),(9687242798473936,10763603109415485),(-19037877553598949,-16318180760227671),(9687242798473936,10763603109415485),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR00RL : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-20397725950284588,-19037877553598949),(9687242798473936,10763603109415485),(-19037877553598949,-16318180760227671),(9687242798473936,10763603109415485),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR00RLL : Box := [(0,4716158501352293),(120262041784483484,123799160660497704),(7074237752028440,14148475504056880),(-20397725950284588,-19037877553598949),(9687242798473936,10763603109415485),(-19037877553598949,-16318180760227671),(9687242798473936,10763603109415485),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

theorem exactR00RLL : native3View.lookup (270,8135,2,0) = some boxR00RLL := by native_decide

theorem areaR00RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,8135,2,0),boxR00RLL,exactR00RLL,hit⟩

def boxR00RLR : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,14148475504056880),(-20397725950284588,-19037877553598949),(9687242798473936,10763603109415485),(-19037877553598949,-16318180760227671),(9687242798473936,10763603109415485),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

theorem exactR00RLR : native3View.lookup (270,8135,3,0) = some boxR00RLR := by native_decide

theorem areaR00RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,8135,3,0),boxR00RLR,exactR00RLR,hit⟩

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00RL 1 hit with left | right
  · exact areaR00RLL p w left
  · exact areaR00RLR p w right

def boxR00RR : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-20397725950284588,-19037877553598949),(9687242798473936,10763603109415485),(-19037877553598949,-16318180760227671),(9687242798473936,10763603109415485),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR00RRL : Box := [(0,4716158501352293),(120262041784483484,123799160660497704),(7074237752028440,14148475504056880),(-20397725950284588,-19037877553598949),(9687242798473936,10763603109415485),(-19037877553598949,-16318180760227671),(9687242798473936,10763603109415485),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR00RRL : native3View.lookup (270,8135,4,0) = some boxR00RRL := by native_decide

theorem areaR00RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,8135,4,0),boxR00RRL,exactR00RRL,hit⟩

def boxR00RRR : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,14148475504056880),(-20397725950284588,-19037877553598949),(9687242798473936,10763603109415485),(-19037877553598949,-16318180760227671),(9687242798473936,10763603109415485),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR00RRR : native3View.lookup (270,8135,5,0) = some boxR00RRR := by native_decide

theorem areaR00RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,8135,5,0),boxR00RRR,exactR00RRR,hit⟩

theorem areaR00RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00RR 1 hit with left | right
  · exact areaR00RRL p w left
  · exact areaR00RRR p w right

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00R 8 hit with left | right
  · exact areaR00RL p w left
  · exact areaR00RR p w right

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 5 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (270,8135,1,0) = some boxR00 := by native_decide

def boxR01 : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-20397725950284588,-19037877553598949),(9687242798473936,10763603109415485),(-21757574346970227,-16318180760227671),(9687242798473936,10763603109415485),(-2719696793371279,0),(0,4305441243766194)]

def boxR01L : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-20397725950284588,-19037877553598949),(9687242798473936,10763603109415485),(-21757574346970227,-19037877553598949),(9687242798473936,10763603109415485),(-2719696793371279,0),(0,4305441243766194)]

def boxR01LL : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-20397725950284588,-19037877553598949),(9687242798473936,10763603109415485),(-21757574346970227,-19037877553598949),(9687242798473936,10763603109415485),(-2719696793371279,0),(0,2152720621883097)]

def ruleR01LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 9, 10, 1, 11, 4, 7]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR01LL : EfficientHigh.check ruleR01LL boxR01LL = true := by decide +kernel

theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LL boxR01LL).symm.trans geometryR01LL) hit)

def boxR01LR : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-20397725950284588,-19037877553598949),(9687242798473936,10763603109415485),(-21757574346970227,-19037877553598949),(9687242798473936,10763603109415485),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR01LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 8, 5, 1, 11, 4, 7]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR01LR : EfficientHigh.check ruleR01LR boxR01LR = true := by decide +kernel

theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LR boxR01LR).symm.trans geometryR01LR) hit)

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 8 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right

def boxR01R : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-20397725950284588,-19037877553598949),(9687242798473936,10763603109415485),(-19037877553598949,-16318180760227671),(9687242798473936,10763603109415485),(-2719696793371279,0),(0,4305441243766194)]

def boxR01RL : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-20397725950284588,-19037877553598949),(9687242798473936,10763603109415485),(-19037877553598949,-16318180760227671),(9687242798473936,10763603109415485),(-2719696793371279,0),(0,2152720621883097)]

def ruleR01RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 9, 10, 1, 11, 4, 7]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR01RL : EfficientHigh.check ruleR01RL boxR01RL = true := by decide +kernel

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RL boxR01RL).symm.trans geometryR01RL) hit)

def boxR01RR : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-20397725950284588,-19037877553598949),(9687242798473936,10763603109415485),(-19037877553598949,-16318180760227671),(9687242798473936,10763603109415485),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR01RRL : Box := [(0,4716158501352293),(120262041784483484,123799160660497704),(7074237752028440,14148475504056880),(-20397725950284588,-19037877553598949),(9687242798473936,10763603109415485),(-19037877553598949,-16318180760227671),(9687242798473936,10763603109415485),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR01RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 8, 5, 1, 11, 4, 7]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR01RRL : EfficientHigh.check ruleR01RRL boxR01RRL = true := by decide +kernel

theorem areaR01RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRL boxR01RRL).symm.trans geometryR01RRL) hit)

def boxR01RRR : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,14148475504056880),(-20397725950284588,-19037877553598949),(9687242798473936,10763603109415485),(-19037877553598949,-16318180760227671),(9687242798473936,10763603109415485),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR01RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 8, 1, 11, 4, 7]⟩,(.rotate 4 .terminal)⟩] (.branch (2,3) (.branch (2,1) (.branch (1,0) .done .done) .done) .done)

theorem geometryR01RRR : EfficientHigh.check ruleR01RRR boxR01RRR = true := by decide +kernel

theorem areaR01RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRR boxR01RRR).symm.trans geometryR01RRR) hit)

theorem areaR01RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RR 1 hit with left | right
  · exact areaR01RRL p w left
  · exact areaR01RRR p w right

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01R 8 hit with left | right
  · exact areaR01RL p w left
  · exact areaR01RR p w right

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 5 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (270,8135,2,0) = some boxR01 := by native_decide

def boxR02 : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(0,7074237752028440),(-20397725950284588,-19037877553598949),(9687242798473936,10763603109415485),(-21757574346970227,-16318180760227671),(9687242798473936,10763603109415485),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]

def boxR02L : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(0,7074237752028440),(-20397725950284588,-19037877553598949),(9687242798473936,10763603109415485),(-21757574346970227,-19037877553598949),(9687242798473936,10763603109415485),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]

def ruleR02L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 8, 5, 1, 4, 7]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] (.branch (1,1) .done (.branch (1,0) .done (.branch (0,1) .done .done)))

theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := by decide +kernel

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit)

def boxR02R : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(0,7074237752028440),(-20397725950284588,-19037877553598949),(9687242798473936,10763603109415485),(-19037877553598949,-16318180760227671),(9687242798473936,10763603109415485),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]

def boxR02RL : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(0,7074237752028440),(-20397725950284588,-19037877553598949),(9687242798473936,10763603109415485),(-19037877553598949,-16318180760227671),(9687242798473936,10763603109415485),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]

def boxR02RLL : Box := [(0,4716158501352293),(120262041784483484,123799160660497704),(0,7074237752028440),(-20397725950284588,-19037877553598949),(9687242798473936,10763603109415485),(-19037877553598949,-16318180760227671),(9687242798473936,10763603109415485),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]

theorem exactR02RLL : native3View.lookup (270,8135,6,0) = some boxR02RLL := by native_decide

theorem areaR02RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,8135,6,0),boxR02RLL,exactR02RLL,hit⟩

def boxR02RLR : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(0,7074237752028440),(-20397725950284588,-19037877553598949),(9687242798473936,10763603109415485),(-19037877553598949,-16318180760227671),(9687242798473936,10763603109415485),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]

theorem exactR02RLR : native3View.lookup (270,8135,7,0) = some boxR02RLR := by native_decide

theorem areaR02RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,8135,7,0),boxR02RLR,exactR02RLR,hit⟩

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02RL 1 hit with left | right
  · exact areaR02RLL p w left
  · exact areaR02RLR p w right

def boxR02RR : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(0,7074237752028440),(-20397725950284588,-19037877553598949),(9687242798473936,10763603109415485),(-19037877553598949,-16318180760227671),(9687242798473936,10763603109415485),(-5439393586742557,-2719696793371279),(6458161865649291,8610882487532388)]

def ruleR02RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 8, 5, 1, 11, 4, 7, 9]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR02RR : EfficientHigh.check ruleR02RR boxR02RR = true := by decide +kernel

theorem areaR02RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RR boxR02RR).symm.trans geometryR02RR) hit)

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02R 8 hit with left | right
  · exact areaR02RL p w left
  · exact areaR02RR p w right

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 5 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (270,8135,3,0) = some boxR02 := by native_decide

def boxR03 : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(0,7074237752028440),(-20397725950284588,-19037877553598949),(9687242798473936,10763603109415485),(-21757574346970227,-16318180760227671),(9687242798473936,10763603109415485),(-2719696793371279,0),(4305441243766194,8610882487532388)]

def boxR03L : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(0,7074237752028440),(-20397725950284588,-19037877553598949),(9687242798473936,10763603109415485),(-21757574346970227,-19037877553598949),(9687242798473936,10763603109415485),(-2719696793371279,0),(4305441243766194,8610882487532388)]

def ruleR03L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 8, 5, 1, 11, 4, 7]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR03L : EfficientHigh.check ruleR03L boxR03L = true := by decide +kernel

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03L boxR03L).symm.trans geometryR03L) hit)

def boxR03R : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(0,7074237752028440),(-20397725950284588,-19037877553598949),(9687242798473936,10763603109415485),(-19037877553598949,-16318180760227671),(9687242798473936,10763603109415485),(-2719696793371279,0),(4305441243766194,8610882487532388)]

def boxR03RL : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(0,7074237752028440),(-20397725950284588,-19037877553598949),(9687242798473936,10763603109415485),(-19037877553598949,-16318180760227671),(9687242798473936,10763603109415485),(-2719696793371279,0),(4305441243766194,6458161865649291)]

def boxR03RLL : Box := [(0,4716158501352293),(120262041784483484,123799160660497704),(0,7074237752028440),(-20397725950284588,-19037877553598949),(9687242798473936,10763603109415485),(-19037877553598949,-16318180760227671),(9687242798473936,10763603109415485),(-2719696793371279,0),(4305441243766194,6458161865649291)]

theorem exactR03RLL : native3View.lookup (270,8135,8,0) = some boxR03RLL := by native_decide

theorem areaR03RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,8135,8,0),boxR03RLL,exactR03RLL,hit⟩

def boxR03RLR : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(0,7074237752028440),(-20397725950284588,-19037877553598949),(9687242798473936,10763603109415485),(-19037877553598949,-16318180760227671),(9687242798473936,10763603109415485),(-2719696793371279,0),(4305441243766194,6458161865649291)]

theorem exactR03RLR : native3View.lookup (270,8135,9,0) = some boxR03RLR := by native_decide

theorem areaR03RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,8135,9,0),boxR03RLR,exactR03RLR,hit⟩

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03RL 1 hit with left | right
  · exact areaR03RLL p w left
  · exact areaR03RLR p w right

def boxR03RR : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(0,7074237752028440),(-20397725950284588,-19037877553598949),(9687242798473936,10763603109415485),(-19037877553598949,-16318180760227671),(9687242798473936,10763603109415485),(-2719696793371279,0),(6458161865649291,8610882487532388)]

def ruleR03RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 8, 5, 1, 11, 4, 7]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR03RR : EfficientHigh.check ruleR03RR boxR03RR = true := by decide +kernel

theorem areaR03RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RR boxR03RR).symm.trans geometryR03RR) hit)

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03R 8 hit with left | right
  · exact areaR03RL p w left
  · exact areaR03RR p w right

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 5 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (270,8135,4,0) = some boxR03 := by native_decide

def boxR04 : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(0,7074237752028440),(-20397725950284588,-19037877553598949),(9687242798473936,10763603109415485),(-21757574346970227,-16318180760227671),(9687242798473936,10763603109415485),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR04L : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(0,7074237752028440),(-20397725950284588,-19037877553598949),(9687242798473936,10763603109415485),(-21757574346970227,-19037877553598949),(9687242798473936,10763603109415485),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR04L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 1, 4, 7]⟩,.terminal⟩] .done

theorem geometryR04L : EfficientHigh.check ruleR04L boxR04L = true := by decide +kernel

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04L boxR04L).symm.trans geometryR04L) hit)

def boxR04R : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(0,7074237752028440),(-20397725950284588,-19037877553598949),(9687242798473936,10763603109415485),(-19037877553598949,-16318180760227671),(9687242798473936,10763603109415485),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR04RL : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(0,7074237752028440),(-20397725950284588,-19037877553598949),(9687242798473936,10763603109415485),(-19037877553598949,-16318180760227671),(9687242798473936,10763603109415485),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR04RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 10, 1, 4, 7]⟩,.terminal⟩] .done

theorem geometryR04RL : EfficientHigh.check ruleR04RL boxR04RL = true := by decide +kernel

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RL boxR04RL).symm.trans geometryR04RL) hit)

def boxR04RR : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(0,7074237752028440),(-20397725950284588,-19037877553598949),(9687242798473936,10763603109415485),(-19037877553598949,-16318180760227671),(9687242798473936,10763603109415485),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR04RRL : Box := [(4716158501352293,9432317002704587),(120262041784483484,123799160660497704),(0,7074237752028440),(-20397725950284588,-19037877553598949),(9687242798473936,10763603109415485),(-19037877553598949,-16318180760227671),(9687242798473936,10763603109415485),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR04RRL : native3View.lookup (270,8136,0,0) = some boxR04RRL := by native_decide

theorem areaR04RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,8136,0,0),boxR04RRL,exactR04RRL,hit⟩

def boxR04RRR : Box := [(4716158501352293,9432317002704587),(123799160660497704,127336279536511924),(0,7074237752028440),(-20397725950284588,-19037877553598949),(9687242798473936,10763603109415485),(-19037877553598949,-16318180760227671),(9687242798473936,10763603109415485),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR04RRR : native3View.lookup (270,8136,1,0) = some boxR04RRR := by native_decide

theorem areaR04RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,8136,1,0),boxR04RRR,exactR04RRR,hit⟩

theorem areaR04RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04RR 1 hit with left | right
  · exact areaR04RRL p w left
  · exact areaR04RRR p w right

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04R 8 hit with left | right
  · exact areaR04RL p w left
  · exact areaR04RR p w right

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 5 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (270,8136,0,0) = some boxR04 := by native_decide

def boxR05 : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-20397725950284588,-19037877553598949),(9687242798473936,10763603109415485),(-21757574346970227,-16318180760227671),(9687242798473936,10763603109415485),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR05L : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-20397725950284588,-19037877553598949),(9687242798473936,10763603109415485),(-21757574346970227,-19037877553598949),(9687242798473936,10763603109415485),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR05L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 1, 4, 7]⟩,.terminal⟩] .done

theorem geometryR05L : EfficientHigh.check ruleR05L boxR05L = true := by decide +kernel

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05L boxR05L).symm.trans geometryR05L) hit)

def boxR05R : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-20397725950284588,-19037877553598949),(9687242798473936,10763603109415485),(-19037877553598949,-16318180760227671),(9687242798473936,10763603109415485),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR05RL : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-20397725950284588,-19037877553598949),(9687242798473936,10763603109415485),(-19037877553598949,-16318180760227671),(9687242798473936,10763603109415485),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR05RLL : Box := [(4716158501352293,9432317002704587),(120262041784483484,123799160660497704),(7074237752028440,14148475504056880),(-20397725950284588,-19037877553598949),(9687242798473936,10763603109415485),(-19037877553598949,-16318180760227671),(9687242798473936,10763603109415485),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

theorem exactR05RLL : native3View.lookup (270,8136,2,0) = some boxR05RLL := by native_decide

theorem areaR05RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,8136,2,0),boxR05RLL,exactR05RLL,hit⟩

def boxR05RLR : Box := [(4716158501352293,9432317002704587),(123799160660497704,127336279536511924),(7074237752028440,14148475504056880),(-20397725950284588,-19037877553598949),(9687242798473936,10763603109415485),(-19037877553598949,-16318180760227671),(9687242798473936,10763603109415485),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

theorem exactR05RLR : native3View.lookup (270,8136,3,0) = some boxR05RLR := by native_decide

theorem areaR05RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,8136,3,0),boxR05RLR,exactR05RLR,hit⟩

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05RL 1 hit with left | right
  · exact areaR05RLL p w left
  · exact areaR05RLR p w right

def boxR05RR : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-20397725950284588,-19037877553598949),(9687242798473936,10763603109415485),(-19037877553598949,-16318180760227671),(9687242798473936,10763603109415485),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR05RRL : Box := [(4716158501352293,9432317002704587),(120262041784483484,123799160660497704),(7074237752028440,14148475504056880),(-20397725950284588,-19037877553598949),(9687242798473936,10763603109415485),(-19037877553598949,-16318180760227671),(9687242798473936,10763603109415485),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR05RRL : native3View.lookup (270,8136,4,0) = some boxR05RRL := by native_decide

theorem areaR05RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,8136,4,0),boxR05RRL,exactR05RRL,hit⟩

def boxR05RRR : Box := [(4716158501352293,9432317002704587),(123799160660497704,127336279536511924),(7074237752028440,14148475504056880),(-20397725950284588,-19037877553598949),(9687242798473936,10763603109415485),(-19037877553598949,-16318180760227671),(9687242798473936,10763603109415485),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR05RRR : native3View.lookup (270,8136,5,0) = some boxR05RRR := by native_decide

theorem areaR05RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,8136,5,0),boxR05RRR,exactR05RRR,hit⟩

theorem areaR05RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05RR 1 hit with left | right
  · exact areaR05RRL p w left
  · exact areaR05RRR p w right

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05R 8 hit with left | right
  · exact areaR05RL p w left
  · exact areaR05RR p w right

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 5 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (270,8136,1,0) = some boxR05 := by native_decide

def boxR06 : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-20397725950284588,-19037877553598949),(9687242798473936,10763603109415485),(-21757574346970227,-16318180760227671),(9687242798473936,10763603109415485),(-2719696793371279,0),(0,4305441243766194)]

def boxR06L : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-20397725950284588,-19037877553598949),(9687242798473936,10763603109415485),(-21757574346970227,-19037877553598949),(9687242798473936,10763603109415485),(-2719696793371279,0),(0,4305441243766194)]

def ruleR06L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 1, 4, 7]⟩,.terminal⟩] .done

theorem geometryR06L : EfficientHigh.check ruleR06L boxR06L = true := by decide +kernel

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06L boxR06L).symm.trans geometryR06L) hit)

def boxR06R : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-20397725950284588,-19037877553598949),(9687242798473936,10763603109415485),(-19037877553598949,-16318180760227671),(9687242798473936,10763603109415485),(-2719696793371279,0),(0,4305441243766194)]

def boxR06RL : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-20397725950284588,-19037877553598949),(9687242798473936,10763603109415485),(-19037877553598949,-16318180760227671),(9687242798473936,10763603109415485),(-2719696793371279,0),(0,2152720621883097)]

def ruleR06RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 10, 1, 11, 4, 7]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR06RL : EfficientHigh.check ruleR06RL boxR06RL = true := by decide +kernel

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RL boxR06RL).symm.trans geometryR06RL) hit)

def boxR06RR : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-20397725950284588,-19037877553598949),(9687242798473936,10763603109415485),(-19037877553598949,-16318180760227671),(9687242798473936,10763603109415485),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR06RRL : Box := [(4716158501352293,9432317002704587),(120262041784483484,123799160660497704),(7074237752028440,14148475504056880),(-20397725950284588,-19037877553598949),(9687242798473936,10763603109415485),(-19037877553598949,-16318180760227671),(9687242798473936,10763603109415485),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR06RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 5, 1, 11, 4, 7]⟩,(.rotate 3 .terminal)⟩] (.branch (2,3) (.branch (2,1) (.branch (1,0) .done .done) .done) .done)

theorem geometryR06RRL : EfficientHigh.check ruleR06RRL boxR06RRL = true := by decide +kernel

theorem areaR06RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRL boxR06RRL).symm.trans geometryR06RRL) hit)

def boxR06RRR : Box := [(4716158501352293,9432317002704587),(123799160660497704,127336279536511924),(7074237752028440,14148475504056880),(-20397725950284588,-19037877553598949),(9687242798473936,10763603109415485),(-19037877553598949,-16318180760227671),(9687242798473936,10763603109415485),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR06RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 1, 11, 4, 7]⟩,.terminal⟩] (.branch (2,3) (.branch (2,1) .done .done) .done)

theorem geometryR06RRR : EfficientHigh.check ruleR06RRR boxR06RRR = true := by decide +kernel

theorem areaR06RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRR boxR06RRR).symm.trans geometryR06RRR) hit)

theorem areaR06RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06RR 1 hit with left | right
  · exact areaR06RRL p w left
  · exact areaR06RRR p w right

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06R 8 hit with left | right
  · exact areaR06RL p w left
  · exact areaR06RR p w right

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 5 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (270,8136,2,0) = some boxR06 := by native_decide

def boxR07 : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(0,7074237752028440),(-20397725950284588,-19037877553598949),(9687242798473936,10763603109415485),(-21757574346970227,-16318180760227671),(9687242798473936,10763603109415485),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]

def boxR07L : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(0,7074237752028440),(-20397725950284588,-19037877553598949),(9687242798473936,10763603109415485),(-21757574346970227,-19037877553598949),(9687242798473936,10763603109415485),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]

def ruleR07L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 1, 4, 7]⟩,.terminal⟩] .done

theorem geometryR07L : EfficientHigh.check ruleR07L boxR07L = true := by decide +kernel

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07L boxR07L).symm.trans geometryR07L) hit)

def boxR07R : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(0,7074237752028440),(-20397725950284588,-19037877553598949),(9687242798473936,10763603109415485),(-19037877553598949,-16318180760227671),(9687242798473936,10763603109415485),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]

def boxR07RL : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(0,7074237752028440),(-20397725950284588,-19037877553598949),(9687242798473936,10763603109415485),(-19037877553598949,-16318180760227671),(9687242798473936,10763603109415485),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]

def boxR07RLL : Box := [(4716158501352293,9432317002704587),(120262041784483484,123799160660497704),(0,7074237752028440),(-20397725950284588,-19037877553598949),(9687242798473936,10763603109415485),(-19037877553598949,-16318180760227671),(9687242798473936,10763603109415485),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]

theorem exactR07RLL : native3View.lookup (270,8136,6,0) = some boxR07RLL := by native_decide

theorem areaR07RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,8136,6,0),boxR07RLL,exactR07RLL,hit⟩

def boxR07RLR : Box := [(4716158501352293,9432317002704587),(123799160660497704,127336279536511924),(0,7074237752028440),(-20397725950284588,-19037877553598949),(9687242798473936,10763603109415485),(-19037877553598949,-16318180760227671),(9687242798473936,10763603109415485),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]

theorem exactR07RLR : native3View.lookup (270,8136,7,0) = some boxR07RLR := by native_decide

theorem areaR07RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,8136,7,0),boxR07RLR,exactR07RLR,hit⟩

theorem areaR07RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07RL 1 hit with left | right
  · exact areaR07RLL p w left
  · exact areaR07RLR p w right

def boxR07RR : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(0,7074237752028440),(-20397725950284588,-19037877553598949),(9687242798473936,10763603109415485),(-19037877553598949,-16318180760227671),(9687242798473936,10763603109415485),(-5439393586742557,-2719696793371279),(6458161865649291,8610882487532388)]

def ruleR07RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 8, 5, 1, 11, 4, 7, 9]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR07RR : EfficientHigh.check ruleR07RR boxR07RR = true := by decide +kernel

theorem areaR07RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RR boxR07RR).symm.trans geometryR07RR) hit)

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07R 8 hit with left | right
  · exact areaR07RL p w left
  · exact areaR07RR p w right

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 5 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (270,8136,3,0) = some boxR07 := by native_decide

def boxR08 : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(0,7074237752028440),(-20397725950284588,-19037877553598949),(9687242798473936,10763603109415485),(-21757574346970227,-16318180760227671),(9687242798473936,10763603109415485),(-2719696793371279,0),(4305441243766194,8610882487532388)]

def boxR08L : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(0,7074237752028440),(-20397725950284588,-19037877553598949),(9687242798473936,10763603109415485),(-21757574346970227,-19037877553598949),(9687242798473936,10763603109415485),(-2719696793371279,0),(4305441243766194,8610882487532388)]

def ruleR08L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 1, 11, 4, 7]⟩,.terminal⟩] .done

theorem geometryR08L : EfficientHigh.check ruleR08L boxR08L = true := by decide +kernel

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08L boxR08L).symm.trans geometryR08L) hit)

def boxR08R : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(0,7074237752028440),(-20397725950284588,-19037877553598949),(9687242798473936,10763603109415485),(-19037877553598949,-16318180760227671),(9687242798473936,10763603109415485),(-2719696793371279,0),(4305441243766194,8610882487532388)]

def boxR08RL : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(0,7074237752028440),(-20397725950284588,-19037877553598949),(9687242798473936,10763603109415485),(-19037877553598949,-16318180760227671),(9687242798473936,10763603109415485),(-2719696793371279,0),(4305441243766194,6458161865649291)]

def boxR08RLL : Box := [(4716158501352293,9432317002704587),(120262041784483484,123799160660497704),(0,7074237752028440),(-20397725950284588,-19037877553598949),(9687242798473936,10763603109415485),(-19037877553598949,-16318180760227671),(9687242798473936,10763603109415485),(-2719696793371279,0),(4305441243766194,6458161865649291)]

theorem exactR08RLL : native3View.lookup (270,8136,8,0) = some boxR08RLL := by native_decide

theorem areaR08RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,8136,8,0),boxR08RLL,exactR08RLL,hit⟩

def boxR08RLR : Box := [(4716158501352293,9432317002704587),(123799160660497704,127336279536511924),(0,7074237752028440),(-20397725950284588,-19037877553598949),(9687242798473936,10763603109415485),(-19037877553598949,-16318180760227671),(9687242798473936,10763603109415485),(-2719696793371279,0),(4305441243766194,6458161865649291)]

theorem exactR08RLR : native3View.lookup (270,8136,9,0) = some boxR08RLR := by native_decide

theorem areaR08RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,8136,9,0),boxR08RLR,exactR08RLR,hit⟩

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08RL 1 hit with left | right
  · exact areaR08RLL p w left
  · exact areaR08RLR p w right

def boxR08RR : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(0,7074237752028440),(-20397725950284588,-19037877553598949),(9687242798473936,10763603109415485),(-19037877553598949,-16318180760227671),(9687242798473936,10763603109415485),(-2719696793371279,0),(6458161865649291,8610882487532388)]

def ruleR08RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 8, 5, 1, 11, 4, 7]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR08RR : EfficientHigh.check ruleR08RR boxR08RR = true := by decide +kernel

theorem areaR08RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RR boxR08RR).symm.trans geometryR08RR) hit)

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08R 8 hit with left | right
  · exact areaR08RL p w left
  · exact areaR08RR p w right

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 5 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (270,8136,4,0) = some boxR08 := by native_decide

def boxR09 : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(0,7074237752028440),(-20397725950284588,-19037877553598949),(9687242798473936,10763603109415485),(-16318180760227671,-13598483966856393),(9687242798473936,10763603109415485),(-5439393586742557,0),(0,4305441243766194)]

def boxR09L : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(0,7074237752028440),(-20397725950284588,-19037877553598949),(9687242798473936,10763603109415485),(-16318180760227671,-13598483966856393),(9687242798473936,10763603109415485),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR09LL : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(0,7074237752028440),(-20397725950284588,-19037877553598949),(9687242798473936,10763603109415485),(-16318180760227671,-13598483966856393),(9687242798473936,10763603109415485),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR09LLL : Box := [(0,4716158501352293),(120262041784483484,123799160660497704),(0,7074237752028440),(-20397725950284588,-19037877553598949),(9687242798473936,10763603109415485),(-16318180760227671,-13598483966856393),(9687242798473936,10763603109415485),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

theorem exactR09LLL : native3View.lookup (270,8137,0,0) = some boxR09LLL := by native_decide

theorem areaR09LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,8137,0,0),boxR09LLL,exactR09LLL,hit⟩

def boxR09LLR : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(0,7074237752028440),(-20397725950284588,-19037877553598949),(9687242798473936,10763603109415485),(-16318180760227671,-13598483966856393),(9687242798473936,10763603109415485),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR09LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 8, 10, 1, 6, 4, 7]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR09LLR : EfficientHigh.check ruleR09LLR boxR09LLR = true := by decide +kernel

theorem areaR09LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LLR boxR09LLR).symm.trans geometryR09LLR) hit)

theorem areaR09LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09LL 1 hit with left | right
  · exact areaR09LLL p w left
  · exact areaR09LLR p w right

def boxR09LR : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(0,7074237752028440),(-20397725950284588,-19037877553598949),(9687242798473936,10763603109415485),(-16318180760227671,-13598483966856393),(9687242798473936,10763603109415485),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR09LRL : Box := [(0,4716158501352293),(120262041784483484,123799160660497704),(0,7074237752028440),(-20397725950284588,-19037877553598949),(9687242798473936,10763603109415485),(-16318180760227671,-13598483966856393),(9687242798473936,10763603109415485),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR09LRL : native3View.lookup (270,8137,1,0) = some boxR09LRL := by native_decide

theorem areaR09LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,8137,1,0),boxR09LRL,exactR09LRL,hit⟩

def boxR09LRR : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(0,7074237752028440),(-20397725950284588,-19037877553598949),(9687242798473936,10763603109415485),(-16318180760227671,-13598483966856393),(9687242798473936,10763603109415485),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR09LRR : native3View.lookup (270,8137,2,0) = some boxR09LRR := by native_decide

theorem areaR09LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,8137,2,0),boxR09LRR,exactR09LRR,hit⟩

theorem areaR09LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09LR 1 hit with left | right
  · exact areaR09LRL p w left
  · exact areaR09LRR p w right

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09L 8 hit with left | right
  · exact areaR09LL p w left
  · exact areaR09LR p w right

def boxR09R : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(0,7074237752028440),(-20397725950284588,-19037877553598949),(9687242798473936,10763603109415485),(-16318180760227671,-13598483966856393),(9687242798473936,10763603109415485),(-2719696793371279,0),(0,4305441243766194)]

def boxR09RL : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(0,7074237752028440),(-20397725950284588,-19037877553598949),(9687242798473936,10763603109415485),(-16318180760227671,-13598483966856393),(9687242798473936,10763603109415485),(-2719696793371279,0),(0,2152720621883097)]

def boxR09RLL : Box := [(0,4716158501352293),(120262041784483484,123799160660497704),(0,7074237752028440),(-20397725950284588,-19037877553598949),(9687242798473936,10763603109415485),(-16318180760227671,-13598483966856393),(9687242798473936,10763603109415485),(-2719696793371279,0),(0,2152720621883097)]

theorem exactR09RLL : native3View.lookup (270,8137,3,0) = some boxR09RLL := by native_decide

theorem areaR09RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,8137,3,0),boxR09RLL,exactR09RLL,hit⟩

def boxR09RLR : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(0,7074237752028440),(-20397725950284588,-19037877553598949),(9687242798473936,10763603109415485),(-16318180760227671,-13598483966856393),(9687242798473936,10763603109415485),(-2719696793371279,0),(0,2152720621883097)]

def ruleR09RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 8, 10, 1, 6, 4, 7]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR09RLR : EfficientHigh.check ruleR09RLR boxR09RLR = true := by decide +kernel

theorem areaR09RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RLR boxR09RLR).symm.trans geometryR09RLR) hit)

theorem areaR09RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09RL 1 hit with left | right
  · exact areaR09RLL p w left
  · exact areaR09RLR p w right

def boxR09RR : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(0,7074237752028440),(-20397725950284588,-19037877553598949),(9687242798473936,10763603109415485),(-16318180760227671,-13598483966856393),(9687242798473936,10763603109415485),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR09RRL : Box := [(0,4716158501352293),(120262041784483484,123799160660497704),(0,7074237752028440),(-20397725950284588,-19037877553598949),(9687242798473936,10763603109415485),(-16318180760227671,-13598483966856393),(9687242798473936,10763603109415485),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR09RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 8, 5, 10, 1, 11, 6, 4, 7]⟩,(.cut 1 6 true (.side 5 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR09RRL : EfficientHigh.check ruleR09RRL boxR09RRL = true := by decide +kernel

theorem areaR09RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RRL boxR09RRL).symm.trans geometryR09RRL) hit)

def boxR09RRR : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(0,7074237752028440),(-20397725950284588,-19037877553598949),(9687242798473936,10763603109415485),(-16318180760227671,-13598483966856393),(9687242798473936,10763603109415485),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR09RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 8, 10, 1, 11, 6, 4, 7]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR09RRR : EfficientHigh.check ruleR09RRR boxR09RRR = true := by decide +kernel

theorem areaR09RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RRR boxR09RRR).symm.trans geometryR09RRR) hit)

theorem areaR09RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09RR 1 hit with left | right
  · exact areaR09RRL p w left
  · exact areaR09RRR p w right

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09R 8 hit with left | right
  · exact areaR09RL p w left
  · exact areaR09RR p w right

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 7 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (270,8137,0,0) = some boxR09 := by native_decide

def boxR10 : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(0,7074237752028440),(-20397725950284588,-19037877553598949),(9687242798473936,10763603109415485),(-13598483966856393,-10878787173485114),(9687242798473936,10763603109415485),(-5439393586742557,0),(0,4305441243766194)]

def boxR10L : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(0,7074237752028440),(-20397725950284588,-19037877553598949),(9687242798473936,10763603109415485),(-13598483966856393,-10878787173485114),(9687242798473936,10763603109415485),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR10LL : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(0,7074237752028440),(-20397725950284588,-19037877553598949),(9687242798473936,10763603109415485),(-13598483966856393,-10878787173485114),(9687242798473936,10763603109415485),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR10LLL : Box := [(0,4716158501352293),(120262041784483484,123799160660497704),(0,7074237752028440),(-20397725950284588,-19037877553598949),(9687242798473936,10763603109415485),(-13598483966856393,-10878787173485114),(9687242798473936,10763603109415485),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

theorem exactR10LLL : native3View.lookup (270,8137,4,0) = some boxR10LLL := by native_decide

theorem areaR10LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,8137,4,0),boxR10LLL,exactR10LLL,hit⟩

def boxR10LLR : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(0,7074237752028440),(-20397725950284588,-19037877553598949),(9687242798473936,10763603109415485),(-13598483966856393,-10878787173485114),(9687242798473936,10763603109415485),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR10LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 8, 10, 1, 6, 4]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR10LLR : EfficientHigh.check ruleR10LLR boxR10LLR = true := by decide +kernel

theorem areaR10LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LLR boxR10LLR).symm.trans geometryR10LLR) hit)

theorem areaR10LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10LL 1 hit with left | right
  · exact areaR10LLL p w left
  · exact areaR10LLR p w right

def boxR10LR : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(0,7074237752028440),(-20397725950284588,-19037877553598949),(9687242798473936,10763603109415485),(-13598483966856393,-10878787173485114),(9687242798473936,10763603109415485),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR10LRL : Box := [(0,4716158501352293),(120262041784483484,123799160660497704),(0,7074237752028440),(-20397725950284588,-19037877553598949),(9687242798473936,10763603109415485),(-13598483966856393,-10878787173485114),(9687242798473936,10763603109415485),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR10LRL : native3View.lookup (270,8137,5,0) = some boxR10LRL := by native_decide

theorem areaR10LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,8137,5,0),boxR10LRL,exactR10LRL,hit⟩

def boxR10LRR : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(0,7074237752028440),(-20397725950284588,-19037877553598949),(9687242798473936,10763603109415485),(-13598483966856393,-10878787173485114),(9687242798473936,10763603109415485),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR10LRR : native3View.lookup (270,8137,6,0) = some boxR10LRR := by native_decide

theorem areaR10LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,8137,6,0),boxR10LRR,exactR10LRR,hit⟩

theorem areaR10LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10LR 1 hit with left | right
  · exact areaR10LRL p w left
  · exact areaR10LRR p w right

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10L 8 hit with left | right
  · exact areaR10LL p w left
  · exact areaR10LR p w right

def boxR10R : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(0,7074237752028440),(-20397725950284588,-19037877553598949),(9687242798473936,10763603109415485),(-13598483966856393,-10878787173485114),(9687242798473936,10763603109415485),(-2719696793371279,0),(0,4305441243766194)]

def boxR10RL : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(0,7074237752028440),(-20397725950284588,-19037877553598949),(9687242798473936,10763603109415485),(-13598483966856393,-10878787173485114),(9687242798473936,10763603109415485),(-2719696793371279,0),(0,2152720621883097)]

def boxR10RLL : Box := [(0,4716158501352293),(120262041784483484,123799160660497704),(0,7074237752028440),(-20397725950284588,-19037877553598949),(9687242798473936,10763603109415485),(-13598483966856393,-10878787173485114),(9687242798473936,10763603109415485),(-2719696793371279,0),(0,2152720621883097)]

theorem exactR10RLL : native3View.lookup (270,8137,7,0) = some boxR10RLL := by native_decide

theorem areaR10RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,8137,7,0),boxR10RLL,exactR10RLL,hit⟩

def boxR10RLR : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(0,7074237752028440),(-20397725950284588,-19037877553598949),(9687242798473936,10763603109415485),(-13598483966856393,-10878787173485114),(9687242798473936,10763603109415485),(-2719696793371279,0),(0,2152720621883097)]

def ruleR10RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 8, 10, 1, 6, 4]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR10RLR : EfficientHigh.check ruleR10RLR boxR10RLR = true := by decide +kernel

theorem areaR10RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RLR boxR10RLR).symm.trans geometryR10RLR) hit)

theorem areaR10RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10RL 1 hit with left | right
  · exact areaR10RLL p w left
  · exact areaR10RLR p w right

def boxR10RR : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(0,7074237752028440),(-20397725950284588,-19037877553598949),(9687242798473936,10763603109415485),(-13598483966856393,-10878787173485114),(9687242798473936,10763603109415485),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR10RRL : Box := [(0,4716158501352293),(120262041784483484,123799160660497704),(0,7074237752028440),(-20397725950284588,-19037877553598949),(9687242798473936,10763603109415485),(-13598483966856393,-10878787173485114),(9687242798473936,10763603109415485),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR10RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 8, 5, 10, 1, 11, 6, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR10RRL : EfficientHigh.check ruleR10RRL boxR10RRL = true := by decide +kernel

theorem areaR10RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RRL boxR10RRL).symm.trans geometryR10RRL) hit)

def boxR10RRR : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(0,7074237752028440),(-20397725950284588,-19037877553598949),(9687242798473936,10763603109415485),(-13598483966856393,-10878787173485114),(9687242798473936,10763603109415485),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR10RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 8, 10, 1, 11, 6, 4]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR10RRR : EfficientHigh.check ruleR10RRR boxR10RRR = true := by decide +kernel

theorem areaR10RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RRR boxR10RRR).symm.trans geometryR10RRR) hit)

theorem areaR10RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10RR 1 hit with left | right
  · exact areaR10RRL p w left
  · exact areaR10RRR p w right

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10R 8 hit with left | right
  · exact areaR10RL p w left
  · exact areaR10RR p w right

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 7 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (270,8137,1,0) = some boxR10 := by native_decide

def boxR11 : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-20397725950284588,-19037877553598949),(9687242798473936,10763603109415485),(-16318180760227671,-13598483966856393),(9687242798473936,10763603109415485),(-5439393586742557,0),(0,4305441243766194)]

def boxR11L : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-20397725950284588,-19037877553598949),(9687242798473936,10763603109415485),(-16318180760227671,-13598483966856393),(9687242798473936,10763603109415485),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR11LL : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-20397725950284588,-19037877553598949),(9687242798473936,10763603109415485),(-16318180760227671,-13598483966856393),(9687242798473936,10763603109415485),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR11LLL : Box := [(0,4716158501352293),(120262041784483484,123799160660497704),(7074237752028440,14148475504056880),(-20397725950284588,-19037877553598949),(9687242798473936,10763603109415485),(-16318180760227671,-13598483966856393),(9687242798473936,10763603109415485),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

theorem exactR11LLL : native3View.lookup (270,8137,8,0) = some boxR11LLL := by native_decide

theorem areaR11LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,8137,8,0),boxR11LLL,exactR11LLL,hit⟩

def boxR11LLR : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,14148475504056880),(-20397725950284588,-19037877553598949),(9687242798473936,10763603109415485),(-16318180760227671,-13598483966856393),(9687242798473936,10763603109415485),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

theorem exactR11LLR : native3View.lookup (270,8137,9,0) = some boxR11LLR := by native_decide

theorem areaR11LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,8137,9,0),boxR11LLR,exactR11LLR,hit⟩

theorem areaR11LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11LL 1 hit with left | right
  · exact areaR11LLL p w left
  · exact areaR11LLR p w right

def boxR11LR : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-20397725950284588,-19037877553598949),(9687242798473936,10763603109415485),(-16318180760227671,-13598483966856393),(9687242798473936,10763603109415485),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR11LRL : Box := [(0,4716158501352293),(120262041784483484,123799160660497704),(7074237752028440,14148475504056880),(-20397725950284588,-19037877553598949),(9687242798473936,10763603109415485),(-16318180760227671,-13598483966856393),(9687242798473936,10763603109415485),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR11LRL : native3View.lookup (270,8137,10,0) = some boxR11LRL := by native_decide

theorem areaR11LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,8137,10,0),boxR11LRL,exactR11LRL,hit⟩

def boxR11LRR : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,14148475504056880),(-20397725950284588,-19037877553598949),(9687242798473936,10763603109415485),(-16318180760227671,-13598483966856393),(9687242798473936,10763603109415485),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR11LRR : native3View.lookup (270,8137,11,0) = some boxR11LRR := by native_decide

theorem areaR11LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,8137,11,0),boxR11LRR,exactR11LRR,hit⟩

theorem areaR11LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11LR 1 hit with left | right
  · exact areaR11LRL p w left
  · exact areaR11LRR p w right

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11L 8 hit with left | right
  · exact areaR11LL p w left
  · exact areaR11LR p w right

def boxR11R : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-20397725950284588,-19037877553598949),(9687242798473936,10763603109415485),(-16318180760227671,-13598483966856393),(9687242798473936,10763603109415485),(-2719696793371279,0),(0,4305441243766194)]

def boxR11RL : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-20397725950284588,-19037877553598949),(9687242798473936,10763603109415485),(-16318180760227671,-13598483966856393),(9687242798473936,10763603109415485),(-2719696793371279,0),(0,2152720621883097)]

def boxR11RLL : Box := [(0,4716158501352293),(120262041784483484,123799160660497704),(7074237752028440,14148475504056880),(-20397725950284588,-19037877553598949),(9687242798473936,10763603109415485),(-16318180760227671,-13598483966856393),(9687242798473936,10763603109415485),(-2719696793371279,0),(0,2152720621883097)]

theorem exactR11RLL : native3View.lookup (270,8137,12,0) = some boxR11RLL := by native_decide

theorem areaR11RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,8137,12,0),boxR11RLL,exactR11RLL,hit⟩

def boxR11RLR : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,14148475504056880),(-20397725950284588,-19037877553598949),(9687242798473936,10763603109415485),(-16318180760227671,-13598483966856393),(9687242798473936,10763603109415485),(-2719696793371279,0),(0,2152720621883097)]

def ruleR11RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 9, 10, 1, 11, 6, 4, 7]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩] (.branch (2,1) .done (.branch (2,3) .done .done))

theorem geometryR11RLR : EfficientHigh.check ruleR11RLR boxR11RLR = true := by decide +kernel

theorem areaR11RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RLR boxR11RLR).symm.trans geometryR11RLR) hit)

theorem areaR11RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11RL 1 hit with left | right
  · exact areaR11RLL p w left
  · exact areaR11RLR p w right

def boxR11RR : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-20397725950284588,-19037877553598949),(9687242798473936,10763603109415485),(-16318180760227671,-13598483966856393),(9687242798473936,10763603109415485),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR11RRL : Box := [(0,4716158501352293),(120262041784483484,123799160660497704),(7074237752028440,14148475504056880),(-20397725950284588,-19037877553598949),(9687242798473936,10763603109415485),(-16318180760227671,-13598483966856393),(9687242798473936,10763603109415485),(-2719696793371279,0),(2152720621883097,4305441243766194)]

theorem exactR11RRL : native3View.lookup (270,8137,13,0) = some boxR11RRL := by native_decide

theorem areaR11RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,8137,13,0),boxR11RRL,exactR11RRL,hit⟩

def boxR11RRR : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,14148475504056880),(-20397725950284588,-19037877553598949),(9687242798473936,10763603109415485),(-16318180760227671,-13598483966856393),(9687242798473936,10763603109415485),(-2719696793371279,0),(2152720621883097,4305441243766194)]

theorem exactR11RRR : native3View.lookup (270,8137,14,0) = some boxR11RRR := by native_decide

theorem areaR11RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,8137,14,0),boxR11RRR,exactR11RRR,hit⟩

theorem areaR11RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11RR 1 hit with left | right
  · exact areaR11RRL p w left
  · exact areaR11RRR p w right

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11R 8 hit with left | right
  · exact areaR11RL p w left
  · exact areaR11RR p w right

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 7 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (270,8137,2,0) = some boxR11 := by native_decide

def boxR12 : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-20397725950284588,-19037877553598949),(9687242798473936,10763603109415485),(-13598483966856393,-10878787173485114),(9687242798473936,10763603109415485),(-5439393586742557,0),(0,4305441243766194)]

def boxR12L : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-20397725950284588,-19037877553598949),(9687242798473936,10763603109415485),(-13598483966856393,-10878787173485114),(9687242798473936,10763603109415485),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR12LL : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-20397725950284588,-19037877553598949),(9687242798473936,10763603109415485),(-13598483966856393,-10878787173485114),(9687242798473936,10763603109415485),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR12LLL : Box := [(0,4716158501352293),(120262041784483484,123799160660497704),(7074237752028440,14148475504056880),(-20397725950284588,-19037877553598949),(9687242798473936,10763603109415485),(-13598483966856393,-10878787173485114),(9687242798473936,10763603109415485),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

theorem exactR12LLL : native3View.lookup (270,8137,15,0) = some boxR12LLL := by native_decide

theorem areaR12LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,8137,15,0),boxR12LLL,exactR12LLL,hit⟩

def boxR12LLR : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,14148475504056880),(-20397725950284588,-19037877553598949),(9687242798473936,10763603109415485),(-13598483966856393,-10878787173485114),(9687242798473936,10763603109415485),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

theorem exactR12LLR : native3View.lookup (270,8137,16,0) = some boxR12LLR := by native_decide

theorem areaR12LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,8137,16,0),boxR12LLR,exactR12LLR,hit⟩

theorem areaR12LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12LL 1 hit with left | right
  · exact areaR12LLL p w left
  · exact areaR12LLR p w right

def boxR12LR : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-20397725950284588,-19037877553598949),(9687242798473936,10763603109415485),(-13598483966856393,-10878787173485114),(9687242798473936,10763603109415485),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR12LRL : Box := [(0,4716158501352293),(120262041784483484,123799160660497704),(7074237752028440,14148475504056880),(-20397725950284588,-19037877553598949),(9687242798473936,10763603109415485),(-13598483966856393,-10878787173485114),(9687242798473936,10763603109415485),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR12LRL : native3View.lookup (270,8137,17,0) = some boxR12LRL := by native_decide

theorem areaR12LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,8137,17,0),boxR12LRL,exactR12LRL,hit⟩

def boxR12LRR : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,14148475504056880),(-20397725950284588,-19037877553598949),(9687242798473936,10763603109415485),(-13598483966856393,-10878787173485114),(9687242798473936,10763603109415485),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR12LRR : native3View.lookup (270,8137,18,0) = some boxR12LRR := by native_decide

theorem areaR12LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,8137,18,0),boxR12LRR,exactR12LRR,hit⟩

theorem areaR12LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12LR 1 hit with left | right
  · exact areaR12LRL p w left
  · exact areaR12LRR p w right

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12L 8 hit with left | right
  · exact areaR12LL p w left
  · exact areaR12LR p w right

def boxR12R : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-20397725950284588,-19037877553598949),(9687242798473936,10763603109415485),(-13598483966856393,-10878787173485114),(9687242798473936,10763603109415485),(-2719696793371279,0),(0,4305441243766194)]

def boxR12RL : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-20397725950284588,-19037877553598949),(9687242798473936,10763603109415485),(-13598483966856393,-10878787173485114),(9687242798473936,10763603109415485),(-2719696793371279,0),(0,2152720621883097)]

def boxR12RLL : Box := [(0,4716158501352293),(120262041784483484,123799160660497704),(7074237752028440,14148475504056880),(-20397725950284588,-19037877553598949),(9687242798473936,10763603109415485),(-13598483966856393,-10878787173485114),(9687242798473936,10763603109415485),(-2719696793371279,0),(0,2152720621883097)]

theorem exactR12RLL : native3View.lookup (270,8137,19,0) = some boxR12RLL := by native_decide

theorem areaR12RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,8137,19,0),boxR12RLL,exactR12RLL,hit⟩

def boxR12RLR : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,14148475504056880),(-20397725950284588,-19037877553598949),(9687242798473936,10763603109415485),(-13598483966856393,-10878787173485114),(9687242798473936,10763603109415485),(-2719696793371279,0),(0,2152720621883097)]

theorem exactR12RLR : native3View.lookup (270,8137,20,0) = some boxR12RLR := by native_decide

theorem areaR12RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,8137,20,0),boxR12RLR,exactR12RLR,hit⟩

theorem areaR12RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12RL 1 hit with left | right
  · exact areaR12RLL p w left
  · exact areaR12RLR p w right

def boxR12RR : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-20397725950284588,-19037877553598949),(9687242798473936,10763603109415485),(-13598483966856393,-10878787173485114),(9687242798473936,10763603109415485),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR12RRL : Box := [(0,4716158501352293),(120262041784483484,123799160660497704),(7074237752028440,14148475504056880),(-20397725950284588,-19037877553598949),(9687242798473936,10763603109415485),(-13598483966856393,-10878787173485114),(9687242798473936,10763603109415485),(-2719696793371279,0),(2152720621883097,4305441243766194)]

theorem exactR12RRL : native3View.lookup (270,8137,21,0) = some boxR12RRL := by native_decide

theorem areaR12RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,8137,21,0),boxR12RRL,exactR12RRL,hit⟩

def boxR12RRR : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,14148475504056880),(-20397725950284588,-19037877553598949),(9687242798473936,10763603109415485),(-13598483966856393,-10878787173485114),(9687242798473936,10763603109415485),(-2719696793371279,0),(2152720621883097,4305441243766194)]

theorem exactR12RRR : native3View.lookup (270,8137,22,0) = some boxR12RRR := by native_decide

theorem areaR12RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,8137,22,0),boxR12RRR,exactR12RRR,hit⟩

theorem areaR12RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12RR 1 hit with left | right
  · exact areaR12RRL p w left
  · exact areaR12RRR p w right

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12R 8 hit with left | right
  · exact areaR12RL p w left
  · exact areaR12RR p w right

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 7 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (270,8137,3,0) = some boxR12 := by native_decide

def boxR13 : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(0,7074237752028440),(-20397725950284588,-19037877553598949),(9687242798473936,10763603109415485),(-16318180760227671,-13598483966856393),(9687242798473936,10763603109415485),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def boxR13L : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(0,7074237752028440),(-20397725950284588,-19037877553598949),(9687242798473936,10763603109415485),(-16318180760227671,-13598483966856393),(9687242798473936,10763603109415485),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]

def boxR13LL : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(0,7074237752028440),(-20397725950284588,-19037877553598949),(9687242798473936,10763603109415485),(-16318180760227671,-13598483966856393),(9687242798473936,10763603109415485),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]

def boxR13LLL : Box := [(0,4716158501352293),(120262041784483484,123799160660497704),(0,7074237752028440),(-20397725950284588,-19037877553598949),(9687242798473936,10763603109415485),(-16318180760227671,-13598483966856393),(9687242798473936,10763603109415485),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]

theorem exactR13LLL : native3View.lookup (270,8137,23,0) = some boxR13LLL := by native_decide

theorem areaR13LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,8137,23,0),boxR13LLL,exactR13LLL,hit⟩

def boxR13LLR : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(0,7074237752028440),(-20397725950284588,-19037877553598949),(9687242798473936,10763603109415485),(-16318180760227671,-13598483966856393),(9687242798473936,10763603109415485),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]

theorem exactR13LLR : native3View.lookup (270,8137,24,0) = some boxR13LLR := by native_decide

theorem areaR13LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,8137,24,0),boxR13LLR,exactR13LLR,hit⟩

theorem areaR13LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13LL 1 hit with left | right
  · exact areaR13LLL p w left
  · exact areaR13LLR p w right

def boxR13LR : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(0,7074237752028440),(-20397725950284588,-19037877553598949),(9687242798473936,10763603109415485),(-16318180760227671,-13598483966856393),(9687242798473936,10763603109415485),(-5439393586742557,-2719696793371279),(6458161865649291,8610882487532388)]

def boxR13LRL : Box := [(0,4716158501352293),(120262041784483484,123799160660497704),(0,7074237752028440),(-20397725950284588,-19037877553598949),(9687242798473936,10763603109415485),(-16318180760227671,-13598483966856393),(9687242798473936,10763603109415485),(-5439393586742557,-2719696793371279),(6458161865649291,8610882487532388)]

def ruleR13LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 8, 5, 1, 11, 4, 7, 12, 9]⟩,(.cut 1 5 true (.side 5 true) .terminal (.cut 2 5 true (.side 9 true) .terminal .terminal))⟩] .done

theorem geometryR13LRL : EfficientHigh.check ruleR13LRL boxR13LRL = true := by decide +kernel

theorem areaR13LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LRL boxR13LRL).symm.trans geometryR13LRL) hit)

def boxR13LRR : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(0,7074237752028440),(-20397725950284588,-19037877553598949),(9687242798473936,10763603109415485),(-16318180760227671,-13598483966856393),(9687242798473936,10763603109415485),(-5439393586742557,-2719696793371279),(6458161865649291,8610882487532388)]

def ruleR13LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 8, 1, 11, 4, 7, 9]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩] (.branch (2,1) (.branch (2,3) (.branch (1,0) .done (.branch (1,1) .done (.branch (1,3) (.branch (0,1) .done .done) .done))) .done) .done)

theorem geometryR13LRR : EfficientHigh.check ruleR13LRR boxR13LRR = true := by decide +kernel

theorem areaR13LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LRR boxR13LRR).symm.trans geometryR13LRR) hit)

theorem areaR13LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13LR 1 hit with left | right
  · exact areaR13LRL p w left
  · exact areaR13LRR p w right

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13L 8 hit with left | right
  · exact areaR13LL p w left
  · exact areaR13LR p w right

def boxR13R : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(0,7074237752028440),(-20397725950284588,-19037877553598949),(9687242798473936,10763603109415485),(-16318180760227671,-13598483966856393),(9687242798473936,10763603109415485),(-2719696793371279,0),(4305441243766194,8610882487532388)]

def boxR13RL : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(0,7074237752028440),(-20397725950284588,-19037877553598949),(9687242798473936,10763603109415485),(-16318180760227671,-13598483966856393),(9687242798473936,10763603109415485),(-2719696793371279,0),(4305441243766194,6458161865649291)]

def boxR13RLL : Box := [(0,4716158501352293),(120262041784483484,123799160660497704),(0,7074237752028440),(-20397725950284588,-19037877553598949),(9687242798473936,10763603109415485),(-16318180760227671,-13598483966856393),(9687242798473936,10763603109415485),(-2719696793371279,0),(4305441243766194,6458161865649291)]

theorem exactR13RLL : native3View.lookup (270,8137,25,0) = some boxR13RLL := by native_decide

theorem areaR13RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,8137,25,0),boxR13RLL,exactR13RLL,hit⟩

def boxR13RLR : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(0,7074237752028440),(-20397725950284588,-19037877553598949),(9687242798473936,10763603109415485),(-16318180760227671,-13598483966856393),(9687242798473936,10763603109415485),(-2719696793371279,0),(4305441243766194,6458161865649291)]

theorem exactR13RLR : native3View.lookup (270,8137,26,0) = some boxR13RLR := by native_decide

theorem areaR13RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,8137,26,0),boxR13RLR,exactR13RLR,hit⟩

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13RL 1 hit with left | right
  · exact areaR13RLL p w left
  · exact areaR13RLR p w right

def boxR13RR : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(0,7074237752028440),(-20397725950284588,-19037877553598949),(9687242798473936,10763603109415485),(-16318180760227671,-13598483966856393),(9687242798473936,10763603109415485),(-2719696793371279,0),(6458161865649291,8610882487532388)]

def boxR13RRL : Box := [(0,4716158501352293),(120262041784483484,123799160660497704),(0,7074237752028440),(-20397725950284588,-19037877553598949),(9687242798473936,10763603109415485),(-16318180760227671,-13598483966856393),(9687242798473936,10763603109415485),(-2719696793371279,0),(6458161865649291,8610882487532388)]

def ruleR13RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 8, 5, 1, 11, 4, 7]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩] (.branch (2,3) (.branch (2,1) (.branch (1,1) .done (.branch (1,0) .done .done)) .done) .done)

theorem geometryR13RRL : EfficientHigh.check ruleR13RRL boxR13RRL = true := by decide +kernel

theorem areaR13RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RRL boxR13RRL).symm.trans geometryR13RRL) hit)

def boxR13RRR : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(0,7074237752028440),(-20397725950284588,-19037877553598949),(9687242798473936,10763603109415485),(-16318180760227671,-13598483966856393),(9687242798473936,10763603109415485),(-2719696793371279,0),(6458161865649291,8610882487532388)]

theorem exactR13RRR : native3View.lookup (270,8137,27,0) = some boxR13RRR := by native_decide

theorem areaR13RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,8137,27,0),boxR13RRR,exactR13RRR,hit⟩

theorem areaR13RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13RR 1 hit with left | right
  · exact areaR13RRL p w left
  · exact areaR13RRR p w right

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13R 8 hit with left | right
  · exact areaR13RL p w left
  · exact areaR13RR p w right

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 7 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (270,8137,4,0) = some boxR13 := by native_decide

def boxR14 : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(0,7074237752028440),(-20397725950284588,-19037877553598949),(9687242798473936,10763603109415485),(-13598483966856393,-10878787173485114),(9687242798473936,10763603109415485),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def boxR14L : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(0,7074237752028440),(-20397725950284588,-19037877553598949),(9687242798473936,10763603109415485),(-13598483966856393,-10878787173485114),(9687242798473936,10763603109415485),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]

def boxR14LL : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(0,7074237752028440),(-20397725950284588,-19037877553598949),(9687242798473936,10763603109415485),(-13598483966856393,-10878787173485114),(9687242798473936,10763603109415485),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]

def boxR14LLL : Box := [(0,4716158501352293),(120262041784483484,123799160660497704),(0,7074237752028440),(-20397725950284588,-19037877553598949),(9687242798473936,10763603109415485),(-13598483966856393,-10878787173485114),(9687242798473936,10763603109415485),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]

theorem exactR14LLL : native3View.lookup (270,8137,28,0) = some boxR14LLL := by native_decide

theorem areaR14LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,8137,28,0),boxR14LLL,exactR14LLL,hit⟩

def boxR14LLR : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(0,7074237752028440),(-20397725950284588,-19037877553598949),(9687242798473936,10763603109415485),(-13598483966856393,-10878787173485114),(9687242798473936,10763603109415485),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]

theorem exactR14LLR : native3View.lookup (270,8137,29,0) = some boxR14LLR := by native_decide

theorem areaR14LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,8137,29,0),boxR14LLR,exactR14LLR,hit⟩

theorem areaR14LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14LL 1 hit with left | right
  · exact areaR14LLL p w left
  · exact areaR14LLR p w right

def boxR14LR : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(0,7074237752028440),(-20397725950284588,-19037877553598949),(9687242798473936,10763603109415485),(-13598483966856393,-10878787173485114),(9687242798473936,10763603109415485),(-5439393586742557,-2719696793371279),(6458161865649291,8610882487532388)]

def ruleR14LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 8, 5, 1, 11, 6, 4, 12, 9]⟩,(.cut 1 5 true (.side 5 true) .terminal (.cut 2 5 true (.side 9 true) .terminal .terminal))⟩] .done

theorem geometryR14LR : EfficientHigh.check ruleR14LR boxR14LR = true := by decide +kernel

theorem areaR14LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LR boxR14LR).symm.trans geometryR14LR) hit)

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14L 8 hit with left | right
  · exact areaR14LL p w left
  · exact areaR14LR p w right

def boxR14R : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(0,7074237752028440),(-20397725950284588,-19037877553598949),(9687242798473936,10763603109415485),(-13598483966856393,-10878787173485114),(9687242798473936,10763603109415485),(-2719696793371279,0),(4305441243766194,8610882487532388)]

def boxR14RL : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(0,7074237752028440),(-20397725950284588,-19037877553598949),(9687242798473936,10763603109415485),(-13598483966856393,-10878787173485114),(9687242798473936,10763603109415485),(-2719696793371279,0),(4305441243766194,6458161865649291)]

def boxR14RLL : Box := [(0,4716158501352293),(120262041784483484,123799160660497704),(0,7074237752028440),(-20397725950284588,-19037877553598949),(9687242798473936,10763603109415485),(-13598483966856393,-10878787173485114),(9687242798473936,10763603109415485),(-2719696793371279,0),(4305441243766194,6458161865649291)]

theorem exactR14RLL : native3View.lookup (270,8137,30,0) = some boxR14RLL := by native_decide

theorem areaR14RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,8137,30,0),boxR14RLL,exactR14RLL,hit⟩

def boxR14RLR : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(0,7074237752028440),(-20397725950284588,-19037877553598949),(9687242798473936,10763603109415485),(-13598483966856393,-10878787173485114),(9687242798473936,10763603109415485),(-2719696793371279,0),(4305441243766194,6458161865649291)]

theorem exactR14RLR : native3View.lookup (270,8137,31,0) = some boxR14RLR := by native_decide

theorem areaR14RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,8137,31,0),boxR14RLR,exactR14RLR,hit⟩

theorem areaR14RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14RL 1 hit with left | right
  · exact areaR14RLL p w left
  · exact areaR14RLR p w right

def boxR14RR : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(0,7074237752028440),(-20397725950284588,-19037877553598949),(9687242798473936,10763603109415485),(-13598483966856393,-10878787173485114),(9687242798473936,10763603109415485),(-2719696793371279,0),(6458161865649291,8610882487532388)]

def boxR14RRL : Box := [(0,4716158501352293),(120262041784483484,123799160660497704),(0,7074237752028440),(-20397725950284588,-19037877553598949),(9687242798473936,10763603109415485),(-13598483966856393,-10878787173485114),(9687242798473936,10763603109415485),(-2719696793371279,0),(6458161865649291,8610882487532388)]

theorem exactR14RRL : native3View.lookup (270,8137,32,0) = some boxR14RRL := by native_decide

theorem areaR14RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,8137,32,0),boxR14RRL,exactR14RRL,hit⟩

def boxR14RRR : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(0,7074237752028440),(-20397725950284588,-19037877553598949),(9687242798473936,10763603109415485),(-13598483966856393,-10878787173485114),(9687242798473936,10763603109415485),(-2719696793371279,0),(6458161865649291,8610882487532388)]

def ruleR14RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 8, 1, 11, 6, 4]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR14RRR : EfficientHigh.check ruleR14RRR boxR14RRR = true := by decide +kernel

theorem areaR14RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RRR boxR14RRR).symm.trans geometryR14RRR) hit)

theorem areaR14RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14RR 1 hit with left | right
  · exact areaR14RRL p w left
  · exact areaR14RRR p w right

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14R 8 hit with left | right
  · exact areaR14RL p w left
  · exact areaR14RR p w right

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 7 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (270,8137,5,0) = some boxR14 := by native_decide

def boxR15 : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-20397725950284588,-19037877553598949),(9687242798473936,10763603109415485),(-16318180760227671,-13598483966856393),(9687242798473936,10763603109415485),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def boxR15L : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-20397725950284588,-19037877553598949),(9687242798473936,10763603109415485),(-16318180760227671,-13598483966856393),(9687242798473936,10763603109415485),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]

def boxR15LL : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-20397725950284588,-19037877553598949),(9687242798473936,10763603109415485),(-16318180760227671,-13598483966856393),(9687242798473936,10763603109415485),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]

def boxR15LLL : Box := [(0,4716158501352293),(120262041784483484,123799160660497704),(7074237752028440,14148475504056880),(-20397725950284588,-19037877553598949),(9687242798473936,10763603109415485),(-16318180760227671,-13598483966856393),(9687242798473936,10763603109415485),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]

theorem exactR15LLL : native3View.lookup (270,8137,33,0) = some boxR15LLL := by native_decide

theorem areaR15LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,8137,33,0),boxR15LLL,exactR15LLL,hit⟩

def boxR15LLR : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,14148475504056880),(-20397725950284588,-19037877553598949),(9687242798473936,10763603109415485),(-16318180760227671,-13598483966856393),(9687242798473936,10763603109415485),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]

theorem exactR15LLR : native3View.lookup (270,8137,34,0) = some boxR15LLR := by native_decide

theorem areaR15LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,8137,34,0),boxR15LLR,exactR15LLR,hit⟩

theorem areaR15LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15LL 1 hit with left | right
  · exact areaR15LLL p w left
  · exact areaR15LLR p w right

def boxR15LR : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-20397725950284588,-19037877553598949),(9687242798473936,10763603109415485),(-16318180760227671,-13598483966856393),(9687242798473936,10763603109415485),(-5439393586742557,-2719696793371279),(6458161865649291,8610882487532388)]

def ruleR15LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 8, 5, 1, 11, 4, 7]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR15LR : EfficientHigh.check ruleR15LR boxR15LR = true := by decide +kernel

theorem areaR15LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LR boxR15LR).symm.trans geometryR15LR) hit)

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15L 8 hit with left | right
  · exact areaR15LL p w left
  · exact areaR15LR p w right

def boxR15R : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-20397725950284588,-19037877553598949),(9687242798473936,10763603109415485),(-16318180760227671,-13598483966856393),(9687242798473936,10763603109415485),(-2719696793371279,0),(4305441243766194,8610882487532388)]

def ruleR15R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 8, 5, 1, 11, 4, 7]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR15R : EfficientHigh.check ruleR15R boxR15R = true := by decide +kernel

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15R boxR15R).symm.trans geometryR15R) hit)

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 7 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (270,8137,6,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0270B063
