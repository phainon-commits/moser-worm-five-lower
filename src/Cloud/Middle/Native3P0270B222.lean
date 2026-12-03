import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0270B222
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(11790396253380733,14148475504056880),(113187804032455044,127336279536511924),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(6458161865649291,8610882487532388),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)]

def boxR00L : Box := [(11790396253380733,14148475504056880),(113187804032455044,120262041784483484),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(6458161865649291,8610882487532388),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)]

def boxR00LL : Box := [(11790396253380733,14148475504056880),(113187804032455044,120262041784483484),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(6458161865649291,8610882487532388),(-21757574346970227,-19037877553598949),(8610882487532388,12916323731298582),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)]

def ruleR00LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[8, 2, 1, 4, 7]⟩,.terminal⟩] .done

theorem geometryR00LL : EfficientHigh.check ruleR00LL boxR00LL = true := by decide +kernel

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LL boxR00LL).symm.trans geometryR00LL) hit)

def boxR00LR : Box := [(11790396253380733,14148475504056880),(113187804032455044,120262041784483484),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(6458161865649291,8610882487532388),(-19037877553598949,-16318180760227671),(8610882487532388,12916323731298582),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)]

def boxR00LRL : Box := [(11790396253380733,14148475504056880),(113187804032455044,120262041784483484),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(6458161865649291,8610882487532388),(-19037877553598949,-16318180760227671),(8610882487532388,10763603109415485),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)]

def ruleR00LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 5, 1, 11, 6, 4, 7, 0]⟩,(.cut 1 5 true (.side 5 true) .terminal (.cut 0 2 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR00LRL : EfficientHigh.check ruleR00LRL boxR00LRL = true := by decide +kernel

theorem areaR00LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LRL boxR00LRL).symm.trans geometryR00LRL) hit)

def boxR00LRR : Box := [(11790396253380733,14148475504056880),(113187804032455044,120262041784483484),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(6458161865649291,8610882487532388),(-19037877553598949,-16318180760227671),(10763603109415485,12916323731298582),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)]

def ruleR00LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 1, 11, 6, 4, 7, 0]⟩,(.cut 1 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR00LRR : EfficientHigh.check ruleR00LRR boxR00LRR = true := by decide +kernel

theorem areaR00LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LRR boxR00LRR).symm.trans geometryR00LRR) hit)

theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LR 6 hit with left | right
  · exact areaR00LRL p w left
  · exact areaR00LRR p w right

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 5 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right

def boxR00R : Box := [(11790396253380733,14148475504056880),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(6458161865649291,8610882487532388),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)]

def ruleR00R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 1, 11, 6, 4, 7, 0]⟩,(.cut 1 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR00R : EfficientHigh.check ruleR00R boxR00R = true := by decide +kernel

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00R boxR00R).symm.trans geometryR00R) hit)

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 1 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (270,21560,0,0) = some boxR00 := by native_decide

def boxR01 : Box := [(11790396253380733,14148475504056880),(113187804032455044,127336279536511924),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(6458161865649291,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)]

def boxR01L : Box := [(11790396253380733,14148475504056880),(113187804032455044,120262041784483484),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(6458161865649291,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)]

def boxR01LL : Box := [(11790396253380733,14148475504056880),(113187804032455044,120262041784483484),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(6458161865649291,8610882487532388),(-16318180760227671,-13598483966856393),(8610882487532388,12916323731298582),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)]

def boxR01LLL : Box := [(11790396253380733,14148475504056880),(113187804032455044,120262041784483484),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(6458161865649291,8610882487532388),(-16318180760227671,-13598483966856393),(8610882487532388,10763603109415485),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)]

def ruleR01LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 5, 1, 11, 6, 4, 7, 0]⟩,(.cut 1 5 true (.side 5 true) .terminal (.cut 0 2 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR01LLL : EfficientHigh.check ruleR01LLL boxR01LLL = true := by decide +kernel

theorem areaR01LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LLL boxR01LLL).symm.trans geometryR01LLL) hit)

def boxR01LLR : Box := [(11790396253380733,14148475504056880),(113187804032455044,120262041784483484),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(6458161865649291,8610882487532388),(-16318180760227671,-13598483966856393),(10763603109415485,12916323731298582),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)]

def ruleR01LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 1, 11, 6, 4, 7, 0]⟩,(.cut 2 6 true (.side 11 true) .terminal .terminal)⟩] .done

theorem geometryR01LLR : EfficientHigh.check ruleR01LLR boxR01LLR = true := by decide +kernel

theorem areaR01LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LLR boxR01LLR).symm.trans geometryR01LLR) hit)

theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01LL 6 hit with left | right
  · exact areaR01LLL p w left
  · exact areaR01LLR p w right

def boxR01LR : Box := [(11790396253380733,14148475504056880),(113187804032455044,120262041784483484),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(6458161865649291,8610882487532388),(-13598483966856393,-10878787173485114),(8610882487532388,12916323731298582),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)]

def boxR01LRL : Box := [(11790396253380733,14148475504056880),(113187804032455044,120262041784483484),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(6458161865649291,8610882487532388),(-13598483966856393,-10878787173485114),(8610882487532388,10763603109415485),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)]

def ruleR01LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 5, 1, 11, 6, 4, 0]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR01LRL : EfficientHigh.check ruleR01LRL boxR01LRL = true := by decide +kernel

theorem areaR01LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LRL boxR01LRL).symm.trans geometryR01LRL) hit)

def boxR01LRR : Box := [(11790396253380733,14148475504056880),(113187804032455044,120262041784483484),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(6458161865649291,8610882487532388),(-13598483966856393,-10878787173485114),(10763603109415485,12916323731298582),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)]

def ruleR01LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 1, 11, 6, 4, 0]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩] .done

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

def boxR01R : Box := [(11790396253380733,14148475504056880),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(6458161865649291,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)]

def ruleR01R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 1, 6, 4, 7, 0]⟩,(.cut 2 5 true (.side 6 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (0,1) .done (.branch (1,3) (.branch (0,3) (.branch (2,0) .done (.branch (0,0) .done .done)) .done) .done)) .done)

theorem geometryR01R : EfficientHigh.check ruleR01R boxR01R = true := by decide +kernel

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01R boxR01R).symm.trans geometryR01R) hit)

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 1 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (270,21560,1,0) = some boxR01 := by native_decide

def boxR02 : Box := [(9432317002704587,11790396253380733),(113187804032455044,120262041784483484),(7074237752028440,8842797190035550),(-19037877553598949,-17678029156913310),(7534522176590839,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-5439393586742557,-4079545190056918),(3229080932824645,4305441243766194)]

def boxR02L : Box := [(9432317002704587,11790396253380733),(113187804032455044,120262041784483484),(7074237752028440,8842797190035550),(-19037877553598949,-17678029156913310),(7534522176590839,8610882487532388),(-16318180760227671,-13598483966856393),(8610882487532388,12916323731298582),(-5439393586742557,-4079545190056918),(3229080932824645,4305441243766194)]

def boxR02LL : Box := [(9432317002704587,11790396253380733),(113187804032455044,120262041784483484),(7074237752028440,8842797190035550),(-19037877553598949,-17678029156913310),(7534522176590839,8610882487532388),(-16318180760227671,-13598483966856393),(8610882487532388,10763603109415485),(-5439393586742557,-4079545190056918),(3229080932824645,4305441243766194)]

def ruleR02LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 0, 2, 5, 1, 11, 6, 4, 7]⟩,(.cut 2 6 true (.side 5 true) .terminal (.cut 0 2 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR02LL : EfficientHigh.check ruleR02LL boxR02LL = true := by decide +kernel

theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LL boxR02LL).symm.trans geometryR02LL) hit)

def boxR02LR : Box := [(9432317002704587,11790396253380733),(113187804032455044,120262041784483484),(7074237752028440,8842797190035550),(-19037877553598949,-17678029156913310),(7534522176590839,8610882487532388),(-16318180760227671,-13598483966856393),(10763603109415485,12916323731298582),(-5439393586742557,-4079545190056918),(3229080932824645,4305441243766194)]

def ruleR02LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 0, 2, 1, 11, 6, 4, 7]⟩,(.cut 3 7 true (.side 11 true) .terminal .terminal)⟩] .done

theorem geometryR02LR : EfficientHigh.check ruleR02LR boxR02LR = true := by decide +kernel

theorem areaR02LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LR boxR02LR).symm.trans geometryR02LR) hit)

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02L 6 hit with left | right
  · exact areaR02LL p w left
  · exact areaR02LR p w right

def boxR02R : Box := [(9432317002704587,11790396253380733),(113187804032455044,120262041784483484),(7074237752028440,8842797190035550),(-19037877553598949,-17678029156913310),(7534522176590839,8610882487532388),(-13598483966856393,-10878787173485114),(8610882487532388,12916323731298582),(-5439393586742557,-4079545190056918),(3229080932824645,4305441243766194)]

def ruleR02R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 0, 2, 1, 11, 4, 12]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR02R : EfficientHigh.check ruleR02R boxR02R = true := by decide +kernel

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02R boxR02R).symm.trans geometryR02R) hit)

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 5 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (270,21562,0,0) = some boxR02 := by native_decide

def boxR03 : Box := [(11790396253380733,14148475504056880),(113187804032455044,127336279536511924),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(4305441243766194,6458161865649291),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-4079545190056918,-2719696793371279),(2152720621883097,3229080932824645)]

def boxR03L : Box := [(11790396253380733,14148475504056880),(113187804032455044,120262041784483484),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(4305441243766194,6458161865649291),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-4079545190056918,-2719696793371279),(2152720621883097,3229080932824645)]

def boxR03LL : Box := [(11790396253380733,14148475504056880),(113187804032455044,120262041784483484),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(4305441243766194,6458161865649291),(-16318180760227671,-13598483966856393),(4305441243766194,8610882487532388),(-4079545190056918,-2719696793371279),(2152720621883097,3229080932824645)]

def ruleR03LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 1, 11, 4, 7]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR03LL : EfficientHigh.check ruleR03LL boxR03LL = true := by decide +kernel

theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LL boxR03LL).symm.trans geometryR03LL) hit)

def boxR03LR : Box := [(11790396253380733,14148475504056880),(113187804032455044,120262041784483484),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(4305441243766194,6458161865649291),(-13598483966856393,-10878787173485114),(4305441243766194,8610882487532388),(-4079545190056918,-2719696793371279),(2152720621883097,3229080932824645)]

def ruleR03LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 1, 11, 6, 4]⟩,.terminal⟩] .done

theorem geometryR03LR : EfficientHigh.check ruleR03LR boxR03LR = true := by decide +kernel

theorem areaR03LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LR boxR03LR).symm.trans geometryR03LR) hit)

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03L 5 hit with left | right
  · exact areaR03LL p w left
  · exact areaR03LR p w right

def boxR03R : Box := [(11790396253380733,14148475504056880),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(4305441243766194,6458161865649291),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-4079545190056918,-2719696793371279),(2152720621883097,3229080932824645)]

def ruleR03R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR03R : EfficientHigh.check ruleR03R boxR03R = true := by decide +kernel

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03R boxR03R).symm.trans geometryR03R) hit)

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 1 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (270,21584,0,0) = some boxR03 := by native_decide

def boxR04 : Box := [(11790396253380733,14148475504056880),(127336279536511924,141484755040568805),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(4305441243766194,6458161865649291),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-4079545190056918,-2719696793371279),(2152720621883097,3229080932824645)]

def boxR04L : Box := [(11790396253380733,14148475504056880),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(4305441243766194,6458161865649291),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-4079545190056918,-2719696793371279),(2152720621883097,3229080932824645)]

def boxR04LL : Box := [(11790396253380733,14148475504056880),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(4305441243766194,6458161865649291),(-16318180760227671,-13598483966856393),(4305441243766194,8610882487532388),(-4079545190056918,-2719696793371279),(2152720621883097,3229080932824645)]

def boxR04LLL : Box := [(11790396253380733,14148475504056880),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(4305441243766194,6458161865649291),(-16318180760227671,-13598483966856393),(4305441243766194,6458161865649291),(-4079545190056918,-2719696793371279),(2152720621883097,3229080932824645)]

theorem exactR04LLL : native3View.lookup (270,21584,0,0) = some boxR04LLL := by native_decide

theorem areaR04LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,21584,0,0),boxR04LLL,exactR04LLL,hit⟩

def boxR04LLR : Box := [(11790396253380733,14148475504056880),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(4305441243766194,6458161865649291),(-16318180760227671,-13598483966856393),(6458161865649291,8610882487532388),(-4079545190056918,-2719696793371279),(2152720621883097,3229080932824645)]

def ruleR04LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 11, 6, 4, 7]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR04LLR : EfficientHigh.check ruleR04LLR boxR04LLR = true := by decide +kernel

theorem areaR04LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LLR boxR04LLR).symm.trans geometryR04LLR) hit)

theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04LL 6 hit with left | right
  · exact areaR04LLL p w left
  · exact areaR04LLR p w right

def boxR04LR : Box := [(11790396253380733,14148475504056880),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(4305441243766194,6458161865649291),(-13598483966856393,-10878787173485114),(4305441243766194,8610882487532388),(-4079545190056918,-2719696793371279),(2152720621883097,3229080932824645)]

def boxR04LRL : Box := [(11790396253380733,14148475504056880),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(4305441243766194,6458161865649291),(-13598483966856393,-10878787173485114),(4305441243766194,6458161865649291),(-4079545190056918,-2719696793371279),(2152720621883097,3229080932824645)]

def ruleR04LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 5, 1, 11, 6, 4]⟩,.terminal⟩] .done

theorem geometryR04LRL : EfficientHigh.check ruleR04LRL boxR04LRL = true := by decide +kernel

theorem areaR04LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LRL boxR04LRL).symm.trans geometryR04LRL) hit)

def boxR04LRR : Box := [(11790396253380733,14148475504056880),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(4305441243766194,6458161865649291),(-13598483966856393,-10878787173485114),(6458161865649291,8610882487532388),(-4079545190056918,-2719696793371279),(2152720621883097,3229080932824645)]

def ruleR04LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 11, 6, 4, 7]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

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

def boxR04R : Box := [(11790396253380733,14148475504056880),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(4305441243766194,6458161865649291),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-4079545190056918,-2719696793371279),(2152720621883097,3229080932824645)]

def ruleR04R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR04R : EfficientHigh.check ruleR04R boxR04R = true := by decide +kernel

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04R boxR04R).symm.trans geometryR04R) hit)

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 1 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (270,21584,1,0) = some boxR04 := by native_decide

def boxR05 : Box := [(9432317002704587,11790396253380733),(113187804032455044,127336279536511924),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(6458161865649291,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-4079545190056918,-2719696793371279),(2152720621883097,3229080932824645)]

def boxR05L : Box := [(9432317002704587,11790396253380733),(113187804032455044,120262041784483484),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(6458161865649291,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-4079545190056918,-2719696793371279),(2152720621883097,3229080932824645)]

def boxR05LL : Box := [(9432317002704587,11790396253380733),(113187804032455044,120262041784483484),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(6458161865649291,8610882487532388),(-16318180760227671,-13598483966856393),(8610882487532388,12916323731298582),(-4079545190056918,-2719696793371279),(2152720621883097,3229080932824645)]

def boxR05LLL : Box := [(9432317002704587,11790396253380733),(113187804032455044,120262041784483484),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(6458161865649291,8610882487532388),(-16318180760227671,-13598483966856393),(8610882487532388,10763603109415485),(-4079545190056918,-2719696793371279),(2152720621883097,3229080932824645)]

def ruleR05LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR05LLL : EfficientHigh.check ruleR05LLL boxR05LLL = true := by decide +kernel

theorem areaR05LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LLL boxR05LLL).symm.trans geometryR05LLL) hit)

def boxR05LLR : Box := [(9432317002704587,11790396253380733),(113187804032455044,120262041784483484),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(6458161865649291,8610882487532388),(-16318180760227671,-13598483966856393),(10763603109415485,12916323731298582),(-4079545190056918,-2719696793371279),(2152720621883097,3229080932824645)]

def ruleR05LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 11, 6, 4, 7]⟩,.terminal⟩] .done

theorem geometryR05LLR : EfficientHigh.check ruleR05LLR boxR05LLR = true := by decide +kernel

theorem areaR05LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LLR boxR05LLR).symm.trans geometryR05LLR) hit)

theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05LL 6 hit with left | right
  · exact areaR05LLL p w left
  · exact areaR05LLR p w right

def boxR05LR : Box := [(9432317002704587,11790396253380733),(113187804032455044,120262041784483484),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(6458161865649291,8610882487532388),(-13598483966856393,-10878787173485114),(8610882487532388,12916323731298582),(-4079545190056918,-2719696793371279),(2152720621883097,3229080932824645)]

def boxR05LRL : Box := [(9432317002704587,11790396253380733),(113187804032455044,120262041784483484),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(6458161865649291,8610882487532388),(-13598483966856393,-10878787173485114),(8610882487532388,10763603109415485),(-4079545190056918,-2719696793371279),(2152720621883097,3229080932824645)]

def ruleR05LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR05LRL : EfficientHigh.check ruleR05LRL boxR05LRL = true := by decide +kernel

theorem areaR05LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LRL boxR05LRL).symm.trans geometryR05LRL) hit)

def boxR05LRR : Box := [(9432317002704587,11790396253380733),(113187804032455044,120262041784483484),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(6458161865649291,8610882487532388),(-13598483966856393,-10878787173485114),(10763603109415485,12916323731298582),(-4079545190056918,-2719696793371279),(2152720621883097,3229080932824645)]

def ruleR05LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 11, 6, 4, 7]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR05LRR : EfficientHigh.check ruleR05LRR boxR05LRR = true := by decide +kernel

theorem areaR05LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LRR boxR05LRR).symm.trans geometryR05LRR) hit)

theorem areaR05LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05LR 6 hit with left | right
  · exact areaR05LRL p w left
  · exact areaR05LRR p w right

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05L 5 hit with left | right
  · exact areaR05LL p w left
  · exact areaR05LR p w right

def boxR05R : Box := [(9432317002704587,11790396253380733),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(6458161865649291,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-4079545190056918,-2719696793371279),(2152720621883097,3229080932824645)]

def boxR05RL : Box := [(9432317002704587,11790396253380733),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(6458161865649291,8610882487532388),(-16318180760227671,-13598483966856393),(8610882487532388,12916323731298582),(-4079545190056918,-2719696793371279),(2152720621883097,3229080932824645)]

def boxR05RLL : Box := [(9432317002704587,11790396253380733),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(6458161865649291,8610882487532388),(-16318180760227671,-13598483966856393),(8610882487532388,10763603109415485),(-4079545190056918,-2719696793371279),(2152720621883097,3229080932824645)]

theorem exactR05RLL : native3View.lookup (270,21594,0,0) = some boxR05RLL := by native_decide

theorem areaR05RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,21594,0,0),boxR05RLL,exactR05RLL,hit⟩

def boxR05RLR : Box := [(9432317002704587,11790396253380733),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(6458161865649291,8610882487532388),(-16318180760227671,-13598483966856393),(10763603109415485,12916323731298582),(-4079545190056918,-2719696793371279),(2152720621883097,3229080932824645)]

def ruleR05RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 11, 6, 4, 7]⟩,.terminal⟩] .done

theorem geometryR05RLR : EfficientHigh.check ruleR05RLR boxR05RLR = true := by decide +kernel

theorem areaR05RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RLR boxR05RLR).symm.trans geometryR05RLR) hit)

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05RL 6 hit with left | right
  · exact areaR05RLL p w left
  · exact areaR05RLR p w right

def boxR05RR : Box := [(9432317002704587,11790396253380733),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(6458161865649291,8610882487532388),(-13598483966856393,-10878787173485114),(8610882487532388,12916323731298582),(-4079545190056918,-2719696793371279),(2152720621883097,3229080932824645)]

def boxR05RRL : Box := [(9432317002704587,11790396253380733),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(6458161865649291,8610882487532388),(-13598483966856393,-10878787173485114),(8610882487532388,10763603109415485),(-4079545190056918,-2719696793371279),(2152720621883097,3229080932824645)]

theorem exactR05RRL : native3View.lookup (270,21594,1,0) = some boxR05RRL := by native_decide

theorem areaR05RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,21594,1,0),boxR05RRL,exactR05RRL,hit⟩

def boxR05RRR : Box := [(9432317002704587,11790396253380733),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(6458161865649291,8610882487532388),(-13598483966856393,-10878787173485114),(10763603109415485,12916323731298582),(-4079545190056918,-2719696793371279),(2152720621883097,3229080932824645)]

def ruleR05RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 11, 6, 4, 7]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR05RRR : EfficientHigh.check ruleR05RRR boxR05RRR = true := by decide +kernel

theorem areaR05RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RRR boxR05RRR).symm.trans geometryR05RRR) hit)

theorem areaR05RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05RR 6 hit with left | right
  · exact areaR05RRL p w left
  · exact areaR05RRR p w right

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

theorem source_R05 : hybridView.lookup (270,21594,0,0) = some boxR05 := by native_decide

def boxR06 : Box := [(11790396253380733,14148475504056880),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(-21757574346970227,-20397725950284588),(8610882487532388,10763603109415485),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)]

def boxR06L : Box := [(11790396253380733,14148475504056880),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(-21757574346970227,-20397725950284588),(8610882487532388,10763603109415485),(-21757574346970227,-19037877553598949),(4305441243766194,8610882487532388),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)]

def ruleR06L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 8, 5, 1, 11, 4, 7]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR06L : EfficientHigh.check ruleR06L boxR06L = true := by decide +kernel

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06L boxR06L).symm.trans geometryR06L) hit)

def boxR06R : Box := [(11790396253380733,14148475504056880),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(-21757574346970227,-20397725950284588),(8610882487532388,10763603109415485),(-19037877553598949,-16318180760227671),(4305441243766194,8610882487532388),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)]

def boxR06RL : Box := [(11790396253380733,14148475504056880),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(-21757574346970227,-20397725950284588),(8610882487532388,10763603109415485),(-19037877553598949,-16318180760227671),(4305441243766194,6458161865649291),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)]

def ruleR06RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 8, 5, 1, 11, 4, 7, 0]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR06RL : EfficientHigh.check ruleR06RL boxR06RL = true := by decide +kernel

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RL boxR06RL).symm.trans geometryR06RL) hit)

def boxR06RR : Box := [(11790396253380733,14148475504056880),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(-21757574346970227,-20397725950284588),(8610882487532388,10763603109415485),(-19037877553598949,-16318180760227671),(6458161865649291,8610882487532388),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)]

def boxR06RRL : Box := [(11790396253380733,14148475504056880),(120262041784483484,123799160660497704),(7074237752028440,10611356628042660),(-21757574346970227,-20397725950284588),(8610882487532388,10763603109415485),(-19037877553598949,-16318180760227671),(6458161865649291,8610882487532388),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)]

def ruleR06RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 5, 1, 11, 4, 7, 0]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR06RRL : EfficientHigh.check ruleR06RRL boxR06RRL = true := by decide +kernel

theorem areaR06RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRL boxR06RRL).symm.trans geometryR06RRL) hit)

def boxR06RRR : Box := [(11790396253380733,14148475504056880),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(-21757574346970227,-20397725950284588),(8610882487532388,10763603109415485),(-19037877553598949,-16318180760227671),(6458161865649291,8610882487532388),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)]

theorem exactR06RRR : native3View.lookup (270,21607,0,0) = some boxR06RRR := by native_decide

theorem areaR06RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,21607,0,0),boxR06RRR,exactR06RRR,hit⟩

theorem areaR06RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06RR 1 hit with left | right
  · exact areaR06RRL p w left
  · exact areaR06RRR p w right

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

theorem source_R06 : hybridView.lookup (270,21607,0,0) = some boxR06 := by native_decide

def boxR07 : Box := [(11790396253380733,14148475504056880),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(-21757574346970227,-20397725950284588),(8610882487532388,10763603109415485),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)]

def boxR07L : Box := [(11790396253380733,14148475504056880),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(-21757574346970227,-20397725950284588),(8610882487532388,10763603109415485),(-16318180760227671,-13598483966856393),(4305441243766194,8610882487532388),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)]

def boxR07LL : Box := [(11790396253380733,14148475504056880),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(-21757574346970227,-20397725950284588),(8610882487532388,10763603109415485),(-16318180760227671,-13598483966856393),(4305441243766194,6458161865649291),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)]

def ruleR07LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 8, 5, 1, 11, 4, 0]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR07LL : EfficientHigh.check ruleR07LL boxR07LL = true := by decide +kernel

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LL boxR07LL).symm.trans geometryR07LL) hit)

def boxR07LR : Box := [(11790396253380733,14148475504056880),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(-21757574346970227,-20397725950284588),(8610882487532388,10763603109415485),(-16318180760227671,-13598483966856393),(6458161865649291,8610882487532388),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)]

def boxR07LRL : Box := [(11790396253380733,14148475504056880),(120262041784483484,123799160660497704),(7074237752028440,10611356628042660),(-21757574346970227,-20397725950284588),(8610882487532388,10763603109415485),(-16318180760227671,-13598483966856393),(6458161865649291,8610882487532388),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)]

def ruleR07LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 5, 1, 11, 4, 0]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR07LRL : EfficientHigh.check ruleR07LRL boxR07LRL = true := by decide +kernel

theorem areaR07LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LRL boxR07LRL).symm.trans geometryR07LRL) hit)

def boxR07LRR : Box := [(11790396253380733,14148475504056880),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(-21757574346970227,-20397725950284588),(8610882487532388,10763603109415485),(-16318180760227671,-13598483966856393),(6458161865649291,8610882487532388),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)]

theorem exactR07LRR : native3View.lookup (270,21607,1,0) = some boxR07LRR := by native_decide

theorem areaR07LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,21607,1,0),boxR07LRR,exactR07LRR,hit⟩

theorem areaR07LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07LR 1 hit with left | right
  · exact areaR07LRL p w left
  · exact areaR07LRR p w right

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07L 6 hit with left | right
  · exact areaR07LL p w left
  · exact areaR07LR p w right

def boxR07R : Box := [(11790396253380733,14148475504056880),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(-21757574346970227,-20397725950284588),(8610882487532388,10763603109415485),(-13598483966856393,-10878787173485114),(4305441243766194,8610882487532388),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)]

def boxR07RL : Box := [(11790396253380733,14148475504056880),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(-21757574346970227,-20397725950284588),(8610882487532388,10763603109415485),(-13598483966856393,-10878787173485114),(4305441243766194,6458161865649291),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)]

def ruleR07RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 8, 5, 1, 11, 4, 0]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR07RL : EfficientHigh.check ruleR07RL boxR07RL = true := by decide +kernel

theorem areaR07RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RL boxR07RL).symm.trans geometryR07RL) hit)

def boxR07RR : Box := [(11790396253380733,14148475504056880),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(-21757574346970227,-20397725950284588),(8610882487532388,10763603109415485),(-13598483966856393,-10878787173485114),(6458161865649291,8610882487532388),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)]

def ruleR07RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 8, 5, 1, 11, 6, 4, 0]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR07RR : EfficientHigh.check ruleR07RR boxR07RR = true := by decide +kernel

theorem areaR07RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RR boxR07RR).symm.trans geometryR07RR) hit)

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07R 6 hit with left | right
  · exact areaR07RL p w left
  · exact areaR07RR p w right

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 5 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (270,21607,1,0) = some boxR07 := by native_decide

def boxR08 : Box := [(11790396253380733,14148475504056880),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(-21757574346970227,-20397725950284588),(8610882487532388,10763603109415485),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)]

def boxR08L : Box := [(11790396253380733,14148475504056880),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(-21757574346970227,-20397725950284588),(8610882487532388,10763603109415485),(-21757574346970227,-19037877553598949),(4305441243766194,8610882487532388),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)]

def ruleR08L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 8, 1, 11, 4, 7]⟩,(.cut 2 5 true (.side 11 true) .terminal .terminal)⟩] .done

theorem geometryR08L : EfficientHigh.check ruleR08L boxR08L = true := by decide +kernel

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08L boxR08L).symm.trans geometryR08L) hit)

def boxR08R : Box := [(11790396253380733,14148475504056880),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(-21757574346970227,-20397725950284588),(8610882487532388,10763603109415485),(-19037877553598949,-16318180760227671),(4305441243766194,8610882487532388),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)]

def boxR08RL : Box := [(11790396253380733,14148475504056880),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(-21757574346970227,-20397725950284588),(8610882487532388,10763603109415485),(-19037877553598949,-16318180760227671),(4305441243766194,6458161865649291),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)]

def ruleR08RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 8, 5, 1, 11, 4, 7, 0]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR08RL : EfficientHigh.check ruleR08RL boxR08RL = true := by decide +kernel

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RL boxR08RL).symm.trans geometryR08RL) hit)

def boxR08RR : Box := [(11790396253380733,14148475504056880),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(-21757574346970227,-20397725950284588),(8610882487532388,10763603109415485),(-19037877553598949,-16318180760227671),(6458161865649291,8610882487532388),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)]

def boxR08RRL : Box := [(11790396253380733,14148475504056880),(127336279536511924,130873398412526144),(7074237752028440,10611356628042660),(-21757574346970227,-20397725950284588),(8610882487532388,10763603109415485),(-19037877553598949,-16318180760227671),(6458161865649291,8610882487532388),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)]

theorem exactR08RRL : native3View.lookup (270,21607,2,0) = some boxR08RRL := by native_decide

theorem areaR08RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,21607,2,0),boxR08RRL,exactR08RRL,hit⟩

def boxR08RRR : Box := [(11790396253380733,14148475504056880),(130873398412526144,134410517288540364),(7074237752028440,10611356628042660),(-21757574346970227,-20397725950284588),(8610882487532388,10763603109415485),(-19037877553598949,-16318180760227671),(6458161865649291,8610882487532388),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)]

def ruleR08RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 8, 1, 11, 4, 7, 0]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR08RRR : EfficientHigh.check ruleR08RRR boxR08RRR = true := by decide +kernel

theorem areaR08RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RRR boxR08RRR).symm.trans geometryR08RRR) hit)

theorem areaR08RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08RR 1 hit with left | right
  · exact areaR08RRL p w left
  · exact areaR08RRR p w right

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08R 6 hit with left | right
  · exact areaR08RL p w left
  · exact areaR08RR p w right

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 5 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (270,21607,2,0) = some boxR08 := by native_decide

def boxR09 : Box := [(11790396253380733,14148475504056880),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(-21757574346970227,-20397725950284588),(8610882487532388,10763603109415485),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)]

def boxR09L : Box := [(11790396253380733,14148475504056880),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(-21757574346970227,-20397725950284588),(8610882487532388,10763603109415485),(-16318180760227671,-13598483966856393),(4305441243766194,8610882487532388),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)]

def boxR09LL : Box := [(11790396253380733,14148475504056880),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(-21757574346970227,-20397725950284588),(8610882487532388,10763603109415485),(-16318180760227671,-13598483966856393),(4305441243766194,6458161865649291),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)]

def ruleR09LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 8, 5, 1, 11, 4, 0]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR09LL : EfficientHigh.check ruleR09LL boxR09LL = true := by decide +kernel

theorem areaR09LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LL boxR09LL).symm.trans geometryR09LL) hit)

def boxR09LR : Box := [(11790396253380733,14148475504056880),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(-21757574346970227,-20397725950284588),(8610882487532388,10763603109415485),(-16318180760227671,-13598483966856393),(6458161865649291,8610882487532388),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)]

def boxR09LRL : Box := [(11790396253380733,14148475504056880),(127336279536511924,130873398412526144),(7074237752028440,10611356628042660),(-21757574346970227,-20397725950284588),(8610882487532388,10763603109415485),(-16318180760227671,-13598483966856393),(6458161865649291,8610882487532388),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)]

theorem exactR09LRL : native3View.lookup (270,21607,3,0) = some boxR09LRL := by native_decide

theorem areaR09LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,21607,3,0),boxR09LRL,exactR09LRL,hit⟩

def boxR09LRR : Box := [(11790396253380733,14148475504056880),(130873398412526144,134410517288540364),(7074237752028440,10611356628042660),(-21757574346970227,-20397725950284588),(8610882487532388,10763603109415485),(-16318180760227671,-13598483966856393),(6458161865649291,8610882487532388),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)]

def ruleR09LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 8, 1, 11, 6, 4, 0]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR09LRR : EfficientHigh.check ruleR09LRR boxR09LRR = true := by decide +kernel

theorem areaR09LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LRR boxR09LRR).symm.trans geometryR09LRR) hit)

theorem areaR09LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09LR 1 hit with left | right
  · exact areaR09LRL p w left
  · exact areaR09LRR p w right

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09L 6 hit with left | right
  · exact areaR09LL p w left
  · exact areaR09LR p w right

def boxR09R : Box := [(11790396253380733,14148475504056880),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(-21757574346970227,-20397725950284588),(8610882487532388,10763603109415485),(-13598483966856393,-10878787173485114),(4305441243766194,8610882487532388),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)]

def ruleR09R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 8, 1, 11, 6, 4, 0]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR09R : EfficientHigh.check ruleR09R boxR09R = true := by decide +kernel

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09R boxR09R).symm.trans geometryR09R) hit)

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 5 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (270,21607,3,0) = some boxR09 := by native_decide

def boxR10 : Box := [(11790396253380733,14148475504056880),(113187804032455044,127336279536511924),(7074237752028440,10611356628042660),(-21757574346970227,-20397725950284588),(8610882487532388,10763603109415485),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)]

def boxR10L : Box := [(11790396253380733,14148475504056880),(113187804032455044,120262041784483484),(7074237752028440,10611356628042660),(-21757574346970227,-20397725950284588),(8610882487532388,10763603109415485),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)]

def ruleR10L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 5, 1, 11, 6, 4, 7, 0]⟩,(.cut 0 4 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR10L : EfficientHigh.check ruleR10L boxR10L = true := by decide +kernel

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10L boxR10L).symm.trans geometryR10L) hit)

def boxR10R : Box := [(11790396253380733,14148475504056880),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(-21757574346970227,-20397725950284588),(8610882487532388,10763603109415485),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)]

def boxR10RL : Box := [(11790396253380733,14148475504056880),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(-21757574346970227,-20397725950284588),(8610882487532388,10763603109415485),(-21757574346970227,-19037877553598949),(8610882487532388,12916323731298582),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)]

def ruleR10RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 1, 11, 4, 7]⟩,.terminal⟩] .done

theorem geometryR10RL : EfficientHigh.check ruleR10RL boxR10RL = true := by decide +kernel

theorem areaR10RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RL boxR10RL).symm.trans geometryR10RL) hit)

def boxR10RR : Box := [(11790396253380733,14148475504056880),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(-21757574346970227,-20397725950284588),(8610882487532388,10763603109415485),(-19037877553598949,-16318180760227671),(8610882487532388,12916323731298582),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)]

def boxR10RRL : Box := [(11790396253380733,14148475504056880),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(-21757574346970227,-20397725950284588),(8610882487532388,10763603109415485),(-19037877553598949,-16318180760227671),(8610882487532388,10763603109415485),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)]

theorem exactR10RRL : native3View.lookup (270,21618,0,0) = some boxR10RRL := by native_decide

theorem areaR10RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,21618,0,0),boxR10RRL,exactR10RRL,hit⟩

def boxR10RRR : Box := [(11790396253380733,14148475504056880),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(-21757574346970227,-20397725950284588),(8610882487532388,10763603109415485),(-19037877553598949,-16318180760227671),(10763603109415485,12916323731298582),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)]

def ruleR10RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 1, 11, 6, 4, 7, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR10RRR : EfficientHigh.check ruleR10RRR boxR10RRR = true := by decide +kernel

theorem areaR10RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RRR boxR10RRR).symm.trans geometryR10RRR) hit)

theorem areaR10RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10RR 6 hit with left | right
  · exact areaR10RRL p w left
  · exact areaR10RRR p w right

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

theorem source_R10 : hybridView.lookup (270,21618,0,0) = some boxR10 := by native_decide

def boxR11 : Box := [(11790396253380733,14148475504056880),(113187804032455044,127336279536511924),(7074237752028440,10611356628042660),(-21757574346970227,-20397725950284588),(8610882487532388,10763603109415485),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)]

def boxR11L : Box := [(11790396253380733,14148475504056880),(113187804032455044,120262041784483484),(7074237752028440,10611356628042660),(-21757574346970227,-20397725950284588),(8610882487532388,10763603109415485),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)]

def ruleR11L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 5, 1, 6, 4, 0]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR11L : EfficientHigh.check ruleR11L boxR11L = true := by decide +kernel

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11L boxR11L).symm.trans geometryR11L) hit)

def boxR11R : Box := [(11790396253380733,14148475504056880),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(-21757574346970227,-20397725950284588),(8610882487532388,10763603109415485),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)]

def boxR11RL : Box := [(11790396253380733,14148475504056880),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(-21757574346970227,-20397725950284588),(8610882487532388,10763603109415485),(-16318180760227671,-13598483966856393),(8610882487532388,12916323731298582),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)]

def boxR11RLL : Box := [(11790396253380733,14148475504056880),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(-21757574346970227,-20397725950284588),(8610882487532388,10763603109415485),(-16318180760227671,-13598483966856393),(8610882487532388,10763603109415485),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)]

theorem exactR11RLL : native3View.lookup (270,21618,1,0) = some boxR11RLL := by native_decide

theorem areaR11RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,21618,1,0),boxR11RLL,exactR11RLL,hit⟩

def boxR11RLR : Box := [(11790396253380733,14148475504056880),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(-21757574346970227,-20397725950284588),(8610882487532388,10763603109415485),(-16318180760227671,-13598483966856393),(10763603109415485,12916323731298582),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)]

def ruleR11RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 1, 11, 6, 4, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR11RLR : EfficientHigh.check ruleR11RLR boxR11RLR = true := by decide +kernel

theorem areaR11RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RLR boxR11RLR).symm.trans geometryR11RLR) hit)

theorem areaR11RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11RL 6 hit with left | right
  · exact areaR11RLL p w left
  · exact areaR11RLR p w right

def boxR11RR : Box := [(11790396253380733,14148475504056880),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(-21757574346970227,-20397725950284588),(8610882487532388,10763603109415485),(-13598483966856393,-10878787173485114),(8610882487532388,12916323731298582),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)]

def boxR11RRL : Box := [(11790396253380733,14148475504056880),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(-21757574346970227,-20397725950284588),(8610882487532388,10763603109415485),(-13598483966856393,-10878787173485114),(8610882487532388,10763603109415485),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)]

def ruleR11RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 5, 1, 11, 6, 4, 0]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR11RRL : EfficientHigh.check ruleR11RRL boxR11RRL = true := by decide +kernel

theorem areaR11RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RRL boxR11RRL).symm.trans geometryR11RRL) hit)

def boxR11RRR : Box := [(11790396253380733,14148475504056880),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(-21757574346970227,-20397725950284588),(8610882487532388,10763603109415485),(-13598483966856393,-10878787173485114),(10763603109415485,12916323731298582),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)]

def ruleR11RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 1, 11, 6, 4, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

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

theorem source_R11 : hybridView.lookup (270,21618,1,0) = some boxR11 := by native_decide

def boxR12 : Box := [(11790396253380733,14148475504056880),(127336279536511924,141484755040568805),(7074237752028440,10611356628042660),(-21757574346970227,-20397725950284588),(8610882487532388,10763603109415485),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)]

def boxR12L : Box := [(11790396253380733,14148475504056880),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(-21757574346970227,-20397725950284588),(8610882487532388,10763603109415485),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)]

def boxR12LL : Box := [(11790396253380733,14148475504056880),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(-21757574346970227,-20397725950284588),(8610882487532388,10763603109415485),(-21757574346970227,-19037877553598949),(8610882487532388,12916323731298582),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)]

def ruleR12LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 1, 11, 4, 7]⟩,.terminal⟩] .done

theorem geometryR12LL : EfficientHigh.check ruleR12LL boxR12LL = true := by decide +kernel

theorem areaR12LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LL boxR12LL).symm.trans geometryR12LL) hit)

def boxR12LR : Box := [(11790396253380733,14148475504056880),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(-21757574346970227,-20397725950284588),(8610882487532388,10763603109415485),(-19037877553598949,-16318180760227671),(8610882487532388,12916323731298582),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)]

def boxR12LRL : Box := [(11790396253380733,14148475504056880),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(-21757574346970227,-20397725950284588),(8610882487532388,10763603109415485),(-19037877553598949,-16318180760227671),(8610882487532388,10763603109415485),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)]

def ruleR12LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 8, 1, 11, 6, 4, 7, 0]⟩,(.cut 1 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR12LRL : EfficientHigh.check ruleR12LRL boxR12LRL = true := by decide +kernel

theorem areaR12LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LRL boxR12LRL).symm.trans geometryR12LRL) hit)

def boxR12LRR : Box := [(11790396253380733,14148475504056880),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(-21757574346970227,-20397725950284588),(8610882487532388,10763603109415485),(-19037877553598949,-16318180760227671),(10763603109415485,12916323731298582),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)]

def ruleR12LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 1, 11, 6, 4, 7]⟩,.terminal⟩] .done

theorem geometryR12LRR : EfficientHigh.check ruleR12LRR boxR12LRR = true := by decide +kernel

theorem areaR12LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LRR boxR12LRR).symm.trans geometryR12LRR) hit)

theorem areaR12LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12LR 6 hit with left | right
  · exact areaR12LRL p w left
  · exact areaR12LRR p w right

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12L 5 hit with left | right
  · exact areaR12LL p w left
  · exact areaR12LR p w right

def boxR12R : Box := [(11790396253380733,14148475504056880),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(-21757574346970227,-20397725950284588),(8610882487532388,10763603109415485),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)]

def ruleR12R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 8, 1, 11, 6, 4, 7]⟩,(.cut 2 6 true (.side 11 true) .terminal .terminal)⟩] .done

theorem geometryR12R : EfficientHigh.check ruleR12R boxR12R = true := by decide +kernel

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12R boxR12R).symm.trans geometryR12R) hit)

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 1 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (270,21618,2,0) = some boxR12 := by native_decide

def boxR13 : Box := [(11790396253380733,14148475504056880),(127336279536511924,141484755040568805),(7074237752028440,10611356628042660),(-21757574346970227,-20397725950284588),(8610882487532388,10763603109415485),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)]

def boxR13L : Box := [(11790396253380733,14148475504056880),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(-21757574346970227,-20397725950284588),(8610882487532388,10763603109415485),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)]

def boxR13LL : Box := [(11790396253380733,14148475504056880),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(-21757574346970227,-20397725950284588),(8610882487532388,10763603109415485),(-16318180760227671,-13598483966856393),(8610882487532388,12916323731298582),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)]

def boxR13LLL : Box := [(11790396253380733,14148475504056880),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(-21757574346970227,-20397725950284588),(8610882487532388,10763603109415485),(-16318180760227671,-13598483966856393),(8610882487532388,10763603109415485),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)]

theorem exactR13LLL : native3View.lookup (270,21618,2,0) = some boxR13LLL := by native_decide

theorem areaR13LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,21618,2,0),boxR13LLL,exactR13LLL,hit⟩

def boxR13LLR : Box := [(11790396253380733,14148475504056880),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(-21757574346970227,-20397725950284588),(8610882487532388,10763603109415485),(-16318180760227671,-13598483966856393),(10763603109415485,12916323731298582),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)]

def ruleR13LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 1, 11, 6, 4, 7, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR13LLR : EfficientHigh.check ruleR13LLR boxR13LLR = true := by decide +kernel

theorem areaR13LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LLR boxR13LLR).symm.trans geometryR13LLR) hit)

theorem areaR13LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13LL 6 hit with left | right
  · exact areaR13LLL p w left
  · exact areaR13LLR p w right

def boxR13LR : Box := [(11790396253380733,14148475504056880),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(-21757574346970227,-20397725950284588),(8610882487532388,10763603109415485),(-13598483966856393,-10878787173485114),(8610882487532388,12916323731298582),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)]

def ruleR13LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 1, 6, 4, 0]⟩,.terminal⟩] .done

theorem geometryR13LR : EfficientHigh.check ruleR13LR boxR13LR = true := by decide +kernel

theorem areaR13LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LR boxR13LR).symm.trans geometryR13LR) hit)

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13L 5 hit with left | right
  · exact areaR13LL p w left
  · exact areaR13LR p w right

def boxR13R : Box := [(11790396253380733,14148475504056880),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(-21757574346970227,-20397725950284588),(8610882487532388,10763603109415485),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)]

def ruleR13R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 8, 1, 11, 6, 4, 0]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR13R : EfficientHigh.check ruleR13R boxR13R = true := by decide +kernel

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13R boxR13R).symm.trans geometryR13R) hit)

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 1 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (270,21618,3,0) = some boxR13 := by native_decide

def boxR14 : Box := [(11790396253380733,14148475504056880),(113187804032455044,127336279536511924),(7074237752028440,10611356628042660),(-20397725950284588,-19037877553598949),(10763603109415485,12916323731298582),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)]

def boxR14L : Box := [(11790396253380733,14148475504056880),(113187804032455044,120262041784483484),(7074237752028440,10611356628042660),(-20397725950284588,-19037877553598949),(10763603109415485,12916323731298582),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)]

def boxR14LL : Box := [(11790396253380733,14148475504056880),(113187804032455044,120262041784483484),(7074237752028440,10611356628042660),(-20397725950284588,-19037877553598949),(10763603109415485,12916323731298582),(-21757574346970227,-19037877553598949),(8610882487532388,12916323731298582),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)]

def boxR14LLL : Box := [(11790396253380733,14148475504056880),(113187804032455044,120262041784483484),(7074237752028440,10611356628042660),(-20397725950284588,-19037877553598949),(10763603109415485,12916323731298582),(-21757574346970227,-19037877553598949),(8610882487532388,10763603109415485),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)]

def ruleR14LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[8, 2, 5, 1, 11, 4, 7]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR14LLL : EfficientHigh.check ruleR14LLL boxR14LLL = true := by decide +kernel

theorem areaR14LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LLL boxR14LLL).symm.trans geometryR14LLL) hit)

def boxR14LLR : Box := [(11790396253380733,14148475504056880),(113187804032455044,120262041784483484),(7074237752028440,10611356628042660),(-20397725950284588,-19037877553598949),(10763603109415485,12916323731298582),(-21757574346970227,-19037877553598949),(10763603109415485,12916323731298582),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)]

def ruleR14LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[8, 2, 1, 4, 7]⟩,.terminal⟩] .done

theorem geometryR14LLR : EfficientHigh.check ruleR14LLR boxR14LLR = true := by decide +kernel

theorem areaR14LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LLR boxR14LLR).symm.trans geometryR14LLR) hit)

theorem areaR14LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14LL 6 hit with left | right
  · exact areaR14LLL p w left
  · exact areaR14LLR p w right

def boxR14LR : Box := [(11790396253380733,14148475504056880),(113187804032455044,120262041784483484),(7074237752028440,10611356628042660),(-20397725950284588,-19037877553598949),(10763603109415485,12916323731298582),(-19037877553598949,-16318180760227671),(8610882487532388,12916323731298582),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)]

def boxR14LRL : Box := [(11790396253380733,14148475504056880),(113187804032455044,120262041784483484),(7074237752028440,10611356628042660),(-20397725950284588,-19037877553598949),(10763603109415485,12916323731298582),(-19037877553598949,-16318180760227671),(8610882487532388,10763603109415485),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)]

def ruleR14LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 5, 1, 11, 4, 7]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] (.branch (1,1) .done (.branch (1,0) .done .done))

theorem geometryR14LRL : EfficientHigh.check ruleR14LRL boxR14LRL = true := by decide +kernel

theorem areaR14LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LRL boxR14LRL).symm.trans geometryR14LRL) hit)

def boxR14LRR : Box := [(11790396253380733,14148475504056880),(113187804032455044,120262041784483484),(7074237752028440,10611356628042660),(-20397725950284588,-19037877553598949),(10763603109415485,12916323731298582),(-19037877553598949,-16318180760227671),(10763603109415485,12916323731298582),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)]

def ruleR14LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 5, 10, 1, 11, 6, 4, 7, 0]⟩,(.cut 2 7 true (.side 10 true) (.cut 0 3 true (.side 10 true) .terminal .terminal) (.cut 1 5 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR14LRR : EfficientHigh.check ruleR14LRR boxR14LRR = true := by decide +kernel

theorem areaR14LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LRR boxR14LRR).symm.trans geometryR14LRR) hit)

theorem areaR14LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14LR 6 hit with left | right
  · exact areaR14LRL p w left
  · exact areaR14LRR p w right

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14L 5 hit with left | right
  · exact areaR14LL p w left
  · exact areaR14LR p w right

def boxR14R : Box := [(11790396253380733,14148475504056880),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(-20397725950284588,-19037877553598949),(10763603109415485,12916323731298582),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)]

def boxR14RL : Box := [(11790396253380733,14148475504056880),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(-20397725950284588,-19037877553598949),(10763603109415485,12916323731298582),(-21757574346970227,-19037877553598949),(8610882487532388,12916323731298582),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)]

def ruleR14RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 10, 1, 11, 4, 7, 0]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR14RL : EfficientHigh.check ruleR14RL boxR14RL = true := by decide +kernel

theorem areaR14RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RL boxR14RL).symm.trans geometryR14RL) hit)

def boxR14RR : Box := [(11790396253380733,14148475504056880),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(-20397725950284588,-19037877553598949),(10763603109415485,12916323731298582),(-19037877553598949,-16318180760227671),(8610882487532388,12916323731298582),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)]

def boxR14RRL : Box := [(11790396253380733,14148475504056880),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(-20397725950284588,-19037877553598949),(10763603109415485,12916323731298582),(-19037877553598949,-16318180760227671),(8610882487532388,10763603109415485),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)]

theorem exactR14RRL : native3View.lookup (270,21664,0,0) = some boxR14RRL := by native_decide

theorem areaR14RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,21664,0,0),boxR14RRL,exactR14RRL,hit⟩

def boxR14RRR : Box := [(11790396253380733,14148475504056880),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(-20397725950284588,-19037877553598949),(10763603109415485,12916323731298582),(-19037877553598949,-16318180760227671),(10763603109415485,12916323731298582),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)]

def ruleR14RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 10, 1, 11, 4, 7, 0]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR14RRR : EfficientHigh.check ruleR14RRR boxR14RRR = true := by decide +kernel

theorem areaR14RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RRR boxR14RRR).symm.trans geometryR14RRR) hit)

theorem areaR14RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14RR 6 hit with left | right
  · exact areaR14RRL p w left
  · exact areaR14RRR p w right

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14R 5 hit with left | right
  · exact areaR14RL p w left
  · exact areaR14RR p w right

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 1 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (270,21664,0,0) = some boxR14 := by native_decide

def boxR15 : Box := [(11790396253380733,14148475504056880),(113187804032455044,127336279536511924),(7074237752028440,10611356628042660),(-20397725950284588,-19037877553598949),(10763603109415485,12916323731298582),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)]

def boxR15L : Box := [(11790396253380733,14148475504056880),(113187804032455044,120262041784483484),(7074237752028440,10611356628042660),(-20397725950284588,-19037877553598949),(10763603109415485,12916323731298582),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)]

def boxR15LL : Box := [(11790396253380733,14148475504056880),(113187804032455044,120262041784483484),(7074237752028440,10611356628042660),(-20397725950284588,-19037877553598949),(10763603109415485,12916323731298582),(-16318180760227671,-13598483966856393),(8610882487532388,12916323731298582),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)]

def boxR15LLL : Box := [(11790396253380733,14148475504056880),(113187804032455044,120262041784483484),(7074237752028440,10611356628042660),(-20397725950284588,-19037877553598949),(10763603109415485,12916323731298582),(-16318180760227671,-13598483966856393),(8610882487532388,10763603109415485),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)]

theorem exactR15LLL : native3View.lookup (270,21664,1,0) = some boxR15LLL := by native_decide

theorem areaR15LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,21664,1,0),boxR15LLL,exactR15LLL,hit⟩

def boxR15LLR : Box := [(11790396253380733,14148475504056880),(113187804032455044,120262041784483484),(7074237752028440,10611356628042660),(-20397725950284588,-19037877553598949),(10763603109415485,12916323731298582),(-16318180760227671,-13598483966856393),(10763603109415485,12916323731298582),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)]

def ruleR15LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 5, 10, 1, 11, 6, 4, 0]⟩,(.cut 2 6 true (.side 10 true) .terminal (.cut 1 5 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR15LLR : EfficientHigh.check ruleR15LLR boxR15LLR = true := by decide +kernel

theorem areaR15LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LLR boxR15LLR).symm.trans geometryR15LLR) hit)

theorem areaR15LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15LL 6 hit with left | right
  · exact areaR15LLL p w left
  · exact areaR15LLR p w right

def boxR15LR : Box := [(11790396253380733,14148475504056880),(113187804032455044,120262041784483484),(7074237752028440,10611356628042660),(-20397725950284588,-19037877553598949),(10763603109415485,12916323731298582),(-13598483966856393,-10878787173485114),(8610882487532388,12916323731298582),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)]

def ruleR15LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 5, 1, 11, 6, 4, 0]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR15LR : EfficientHigh.check ruleR15LR boxR15LR = true := by decide +kernel

theorem areaR15LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LR boxR15LR).symm.trans geometryR15LR) hit)

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15L 5 hit with left | right
  · exact areaR15LL p w left
  · exact areaR15LR p w right

def boxR15R : Box := [(11790396253380733,14148475504056880),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(-20397725950284588,-19037877553598949),(10763603109415485,12916323731298582),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)]

def boxR15RL : Box := [(11790396253380733,14148475504056880),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(-20397725950284588,-19037877553598949),(10763603109415485,12916323731298582),(-16318180760227671,-13598483966856393),(8610882487532388,12916323731298582),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)]

def boxR15RLL : Box := [(11790396253380733,14148475504056880),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(-20397725950284588,-19037877553598949),(10763603109415485,12916323731298582),(-16318180760227671,-13598483966856393),(8610882487532388,10763603109415485),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)]

theorem exactR15RLL : native3View.lookup (270,21664,2,0) = some boxR15RLL := by native_decide

theorem areaR15RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,21664,2,0),boxR15RLL,exactR15RLL,hit⟩

def boxR15RLR : Box := [(11790396253380733,14148475504056880),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(-20397725950284588,-19037877553598949),(10763603109415485,12916323731298582),(-16318180760227671,-13598483966856393),(10763603109415485,12916323731298582),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)]

theorem exactR15RLR : native3View.lookup (270,21664,3,0) = some boxR15RLR := by native_decide

theorem areaR15RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,21664,3,0),boxR15RLR,exactR15RLR,hit⟩

theorem areaR15RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15RL 6 hit with left | right
  · exact areaR15RLL p w left
  · exact areaR15RLR p w right

def boxR15RR : Box := [(11790396253380733,14148475504056880),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(-20397725950284588,-19037877553598949),(10763603109415485,12916323731298582),(-13598483966856393,-10878787173485114),(8610882487532388,12916323731298582),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)]

def ruleR15RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 5, 10, 1, 11, 6, 4, 0]⟩,(.cut 2 6 true (.side 10 true) .terminal (.cut 1 5 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR15RR : EfficientHigh.check ruleR15RR boxR15RR = true := by decide +kernel

theorem areaR15RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RR boxR15RR).symm.trans geometryR15RR) hit)

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15R 5 hit with left | right
  · exact areaR15RL p w left
  · exact areaR15RR p w right

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 1 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (270,21664,1,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0270B222
