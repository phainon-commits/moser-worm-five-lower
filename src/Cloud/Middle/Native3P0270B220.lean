import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0270B220
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(9432317002704587,14148475504056880),(127336279536511924,141484755040568805),(10611356628042660,14148475504056880),(-17678029156913310,-16318180760227671),(10763603109415485,11839963420357033),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-5439393586742557,-4079545190056918),(0,2152720621883097)]

def boxR00L : Box := [(9432317002704587,14148475504056880),(127336279536511924,134410517288540364),(10611356628042660,14148475504056880),(-17678029156913310,-16318180760227671),(10763603109415485,11839963420357033),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-5439393586742557,-4079545190056918),(0,2152720621883097)]

def boxR00LL : Box := [(9432317002704587,14148475504056880),(127336279536511924,134410517288540364),(10611356628042660,14148475504056880),(-17678029156913310,-16318180760227671),(10763603109415485,11839963420357033),(-16318180760227671,-13598483966856393),(8610882487532388,12916323731298582),(-5439393586742557,-4079545190056918),(0,2152720621883097)]

def boxR00LLL : Box := [(9432317002704587,14148475504056880),(127336279536511924,134410517288540364),(10611356628042660,14148475504056880),(-17678029156913310,-16318180760227671),(10763603109415485,11839963420357033),(-16318180760227671,-13598483966856393),(8610882487532388,10763603109415485),(-5439393586742557,-4079545190056918),(0,2152720621883097)]

theorem exactR00LLL : native3View.lookup (270,21414,2,0) = some boxR00LLL := by native_decide

theorem areaR00LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,21414,2,0),boxR00LLL,exactR00LLL,hit⟩

def boxR00LLR : Box := [(9432317002704587,14148475504056880),(127336279536511924,134410517288540364),(10611356628042660,14148475504056880),(-17678029156913310,-16318180760227671),(10763603109415485,11839963420357033),(-16318180760227671,-13598483966856393),(10763603109415485,12916323731298582),(-5439393586742557,-4079545190056918),(0,2152720621883097)]

def ruleR00LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 1, 11, 6, 4, 7]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR00LLR : EfficientHigh.check ruleR00LLR boxR00LLR = true := by decide +kernel

theorem areaR00LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LLR boxR00LLR).symm.trans geometryR00LLR) hit)

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LL 6 hit with left | right
  · exact areaR00LLL p w left
  · exact areaR00LLR p w right

def boxR00LR : Box := [(9432317002704587,14148475504056880),(127336279536511924,134410517288540364),(10611356628042660,14148475504056880),(-17678029156913310,-16318180760227671),(10763603109415485,11839963420357033),(-13598483966856393,-10878787173485114),(8610882487532388,12916323731298582),(-5439393586742557,-4079545190056918),(0,2152720621883097)]

def boxR00LRL : Box := [(9432317002704587,14148475504056880),(127336279536511924,134410517288540364),(10611356628042660,14148475504056880),(-17678029156913310,-16318180760227671),(10763603109415485,11839963420357033),(-13598483966856393,-10878787173485114),(8610882487532388,10763603109415485),(-5439393586742557,-4079545190056918),(0,2152720621883097)]

def ruleR00LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 1, 6, 4]⟩,.terminal⟩] .done

theorem geometryR00LRL : EfficientHigh.check ruleR00LRL boxR00LRL = true := by decide +kernel

theorem areaR00LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LRL boxR00LRL).symm.trans geometryR00LRL) hit)

def boxR00LRR : Box := [(9432317002704587,14148475504056880),(127336279536511924,134410517288540364),(10611356628042660,14148475504056880),(-17678029156913310,-16318180760227671),(10763603109415485,11839963420357033),(-13598483966856393,-10878787173485114),(10763603109415485,12916323731298582),(-5439393586742557,-4079545190056918),(0,2152720621883097)]

def ruleR00LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 1, 11, 6, 4, 7]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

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

def boxR00R : Box := [(9432317002704587,14148475504056880),(134410517288540364,141484755040568805),(10611356628042660,14148475504056880),(-17678029156913310,-16318180760227671),(10763603109415485,11839963420357033),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-5439393586742557,-4079545190056918),(0,2152720621883097)]

def ruleR00R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR00R : EfficientHigh.check ruleR00R boxR00R = true := by decide +kernel

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00R boxR00R).symm.trans geometryR00R) hit)

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 1 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (270,21414,1,0) = some boxR00 := by native_decide

def boxR01 : Box := [(9432317002704587,14148475504056880),(113187804032455044,127336279536511924),(7074237752028440,14148475504056880),(-19037877553598949,-17678029156913310),(0,8610882487532388),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-4079545190056918,-2719696793371279),(0,2152720621883097)]

def boxR01L : Box := [(9432317002704587,14148475504056880),(113187804032455044,127336279536511924),(7074237752028440,14148475504056880),(-19037877553598949,-17678029156913310),(0,4305441243766194),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-4079545190056918,-2719696793371279),(0,2152720621883097)]

def ruleR01L : FullHigh.Rule := .corner [⟨⟨61737242009847040,[0, 2, 10, 1, 11, 4]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨7628808715807744,[0, 2, 1, 11, 4]⟩,.terminal⟩,⟨⟨2691543312273152,[0, 2, 3, 1, 11, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] (.branch (0,3) .done .done)

theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := by decide +kernel

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit)

def boxR01R : Box := [(9432317002704587,14148475504056880),(113187804032455044,127336279536511924),(7074237752028440,14148475504056880),(-19037877553598949,-17678029156913310),(4305441243766194,8610882487532388),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-4079545190056918,-2719696793371279),(0,2152720621883097)]

def boxR01RL : Box := [(9432317002704587,14148475504056880),(113187804032455044,127336279536511924),(7074237752028440,14148475504056880),(-19037877553598949,-17678029156913310),(4305441243766194,8610882487532388),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-4079545190056918,-2719696793371279),(0,2152720621883097)]

def ruleR01RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 1, 4]⟩,.terminal⟩] .done

theorem geometryR01RL : EfficientHigh.check ruleR01RL boxR01RL = true := by decide +kernel

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RL boxR01RL).symm.trans geometryR01RL) hit)

def boxR01RR : Box := [(9432317002704587,14148475504056880),(113187804032455044,127336279536511924),(7074237752028440,14148475504056880),(-19037877553598949,-17678029156913310),(4305441243766194,8610882487532388),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-4079545190056918,-2719696793371279),(0,2152720621883097)]

def boxR01RRL : Box := [(9432317002704587,14148475504056880),(113187804032455044,120262041784483484),(7074237752028440,14148475504056880),(-19037877553598949,-17678029156913310),(4305441243766194,8610882487532388),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-4079545190056918,-2719696793371279),(0,2152720621883097)]

theorem exactR01RRL : native3View.lookup (270,21418,0,0) = some boxR01RRL := by native_decide

theorem areaR01RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,21418,0,0),boxR01RRL,exactR01RRL,hit⟩

def boxR01RRR : Box := [(9432317002704587,14148475504056880),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-19037877553598949,-17678029156913310),(4305441243766194,8610882487532388),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-4079545190056918,-2719696793371279),(0,2152720621883097)]

theorem exactR01RRR : native3View.lookup (270,21418,1,0) = some boxR01RRR := by native_decide

theorem areaR01RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,21418,1,0),boxR01RRR,exactR01RRR,hit⟩

theorem areaR01RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RR 1 hit with left | right
  · exact areaR01RRL p w left
  · exact areaR01RRR p w right

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01R 6 hit with left | right
  · exact areaR01RL p w left
  · exact areaR01RR p w right

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 4 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (270,21418,0,0) = some boxR01 := by native_decide

def boxR02 : Box := [(9432317002704587,14148475504056880),(113187804032455044,127336279536511924),(7074237752028440,14148475504056880),(-19037877553598949,-17678029156913310),(0,8610882487532388),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-4079545190056918,-2719696793371279),(0,2152720621883097)]

def boxR02L : Box := [(9432317002704587,14148475504056880),(113187804032455044,127336279536511924),(7074237752028440,14148475504056880),(-19037877553598949,-17678029156913310),(0,4305441243766194),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-4079545190056918,-2719696793371279),(0,2152720621883097)]

def ruleR02L : FullHigh.Rule := .corner [⟨⟨61737242009847040,[0, 2, 10, 1, 11, 4]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨7628808715807744,[0, 2, 1, 11, 4]⟩,.terminal⟩,⟨⟨2691543312273152,[0, 2, 3, 1, 11, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] (.branch (0,3) .done .done)

theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := by decide +kernel

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit)

def boxR02R : Box := [(9432317002704587,14148475504056880),(113187804032455044,127336279536511924),(7074237752028440,14148475504056880),(-19037877553598949,-17678029156913310),(4305441243766194,8610882487532388),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-4079545190056918,-2719696793371279),(0,2152720621883097)]

def boxR02RL : Box := [(9432317002704587,14148475504056880),(113187804032455044,127336279536511924),(7074237752028440,14148475504056880),(-19037877553598949,-17678029156913310),(4305441243766194,8610882487532388),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-4079545190056918,-2719696793371279),(0,2152720621883097)]

def ruleR02RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 5, 1, 11, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR02RL : EfficientHigh.check ruleR02RL boxR02RL = true := by decide +kernel

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RL boxR02RL).symm.trans geometryR02RL) hit)

def boxR02RR : Box := [(9432317002704587,14148475504056880),(113187804032455044,127336279536511924),(7074237752028440,14148475504056880),(-19037877553598949,-17678029156913310),(4305441243766194,8610882487532388),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-4079545190056918,-2719696793371279),(0,2152720621883097)]

def boxR02RRL : Box := [(9432317002704587,14148475504056880),(113187804032455044,120262041784483484),(7074237752028440,14148475504056880),(-19037877553598949,-17678029156913310),(4305441243766194,8610882487532388),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-4079545190056918,-2719696793371279),(0,2152720621883097)]

theorem exactR02RRL : native3View.lookup (270,21418,2,0) = some boxR02RRL := by native_decide

theorem areaR02RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,21418,2,0),boxR02RRL,exactR02RRL,hit⟩

def boxR02RRR : Box := [(9432317002704587,14148475504056880),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-19037877553598949,-17678029156913310),(4305441243766194,8610882487532388),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-4079545190056918,-2719696793371279),(0,2152720621883097)]

theorem exactR02RRR : native3View.lookup (270,21418,3,0) = some boxR02RRR := by native_decide

theorem areaR02RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,21418,3,0),boxR02RRR,exactR02RRR,hit⟩

theorem areaR02RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02RR 1 hit with left | right
  · exact areaR02RRL p w left
  · exact areaR02RRR p w right

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02R 6 hit with left | right
  · exact areaR02RL p w left
  · exact areaR02RR p w right

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 4 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (270,21418,1,0) = some boxR02 := by native_decide

def boxR03 : Box := [(9432317002704587,14148475504056880),(127336279536511924,141484755040568805),(7074237752028440,14148475504056880),(-19037877553598949,-17678029156913310),(0,8610882487532388),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-4079545190056918,-2719696793371279),(0,2152720621883097)]

def boxR03L : Box := [(9432317002704587,14148475504056880),(127336279536511924,141484755040568805),(7074237752028440,14148475504056880),(-19037877553598949,-17678029156913310),(0,4305441243766194),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-4079545190056918,-2719696793371279),(0,2152720621883097)]

def ruleR03L : FullHigh.Rule := .corner [⟨⟨61737242009847040,[0, 2, 10, 1, 11, 4]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨7628808715807744,[0, 2, 1, 11, 4]⟩,.terminal⟩,⟨⟨2691543312273152,[0, 2, 3, 1, 11, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] (.branch (0,3) .done .done)

theorem geometryR03L : EfficientHigh.check ruleR03L boxR03L = true := by decide +kernel

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03L boxR03L).symm.trans geometryR03L) hit)

def boxR03R : Box := [(9432317002704587,14148475504056880),(127336279536511924,141484755040568805),(7074237752028440,14148475504056880),(-19037877553598949,-17678029156913310),(4305441243766194,8610882487532388),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-4079545190056918,-2719696793371279),(0,2152720621883097)]

def boxR03RL : Box := [(9432317002704587,14148475504056880),(127336279536511924,141484755040568805),(7074237752028440,14148475504056880),(-19037877553598949,-17678029156913310),(4305441243766194,8610882487532388),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-4079545190056918,-2719696793371279),(0,2152720621883097)]

def ruleR03RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 5, 1, 4, 7]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] (.branch (1,1) .done (.branch (0,1) (.branch (1,3) .done .done) .done))

theorem geometryR03RL : EfficientHigh.check ruleR03RL boxR03RL = true := by decide +kernel

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RL boxR03RL).symm.trans geometryR03RL) hit)

def boxR03RR : Box := [(9432317002704587,14148475504056880),(127336279536511924,141484755040568805),(7074237752028440,14148475504056880),(-19037877553598949,-17678029156913310),(4305441243766194,8610882487532388),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-4079545190056918,-2719696793371279),(0,2152720621883097)]

def ruleR03RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 4, 7]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR03 4 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (270,21418,2,0) = some boxR03 := by native_decide

def boxR04 : Box := [(9432317002704587,14148475504056880),(127336279536511924,141484755040568805),(7074237752028440,14148475504056880),(-19037877553598949,-17678029156913310),(0,8610882487532388),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-4079545190056918,-2719696793371279),(0,2152720621883097)]

def boxR04L : Box := [(9432317002704587,14148475504056880),(127336279536511924,141484755040568805),(7074237752028440,14148475504056880),(-19037877553598949,-17678029156913310),(0,4305441243766194),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-4079545190056918,-2719696793371279),(0,2152720621883097)]

def ruleR04L : FullHigh.Rule := .corner [⟨⟨61737242009847040,[0, 2, 10, 1, 11, 4]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨7628808715807744,[0, 2, 1, 11, 4]⟩,.terminal⟩,⟨⟨2691543312273152,[0, 2, 3, 1, 11, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] (.branch (0,3) .done .done)

theorem geometryR04L : EfficientHigh.check ruleR04L boxR04L = true := by decide +kernel

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04L boxR04L).symm.trans geometryR04L) hit)

def boxR04R : Box := [(9432317002704587,14148475504056880),(127336279536511924,141484755040568805),(7074237752028440,14148475504056880),(-19037877553598949,-17678029156913310),(4305441243766194,8610882487532388),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-4079545190056918,-2719696793371279),(0,2152720621883097)]

def boxR04RL : Box := [(9432317002704587,14148475504056880),(127336279536511924,141484755040568805),(7074237752028440,14148475504056880),(-19037877553598949,-17678029156913310),(4305441243766194,8610882487532388),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-4079545190056918,-2719696793371279),(0,2152720621883097)]

def boxR04RLL : Box := [(9432317002704587,14148475504056880),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(-19037877553598949,-17678029156913310),(4305441243766194,8610882487532388),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-4079545190056918,-2719696793371279),(0,2152720621883097)]

def ruleR04RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 5, 1, 4]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR04RLL : EfficientHigh.check ruleR04RLL boxR04RLL = true := by decide +kernel

theorem areaR04RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RLL boxR04RLL).symm.trans geometryR04RLL) hit)

def boxR04RLR : Box := [(9432317002704587,14148475504056880),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(-19037877553598949,-17678029156913310),(4305441243766194,8610882487532388),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-4079545190056918,-2719696793371279),(0,2152720621883097)]

def ruleR04RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 1, 4]⟩,.terminal⟩] .done

theorem geometryR04RLR : EfficientHigh.check ruleR04RLR boxR04RLR = true := by decide +kernel

theorem areaR04RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RLR boxR04RLR).symm.trans geometryR04RLR) hit)

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04RL 1 hit with left | right
  · exact areaR04RLL p w left
  · exact areaR04RLR p w right

def boxR04RR : Box := [(9432317002704587,14148475504056880),(127336279536511924,141484755040568805),(7074237752028440,14148475504056880),(-19037877553598949,-17678029156913310),(4305441243766194,8610882487532388),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-4079545190056918,-2719696793371279),(0,2152720621883097)]

def boxR04RRL : Box := [(9432317002704587,14148475504056880),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(-19037877553598949,-17678029156913310),(4305441243766194,8610882487532388),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-4079545190056918,-2719696793371279),(0,2152720621883097)]

theorem exactR04RRL : native3View.lookup (270,21418,4,0) = some boxR04RRL := by native_decide

theorem areaR04RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,21418,4,0),boxR04RRL,exactR04RRL,hit⟩

def boxR04RRR : Box := [(9432317002704587,14148475504056880),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(-19037877553598949,-17678029156913310),(4305441243766194,8610882487532388),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-4079545190056918,-2719696793371279),(0,2152720621883097)]

def ruleR04RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR04RRR : EfficientHigh.check ruleR04RRR boxR04RRR = true := by decide +kernel

theorem areaR04RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRR boxR04RRR).symm.trans geometryR04RRR) hit)

theorem areaR04RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04RR 1 hit with left | right
  · exact areaR04RRL p w left
  · exact areaR04RRR p w right

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04R 6 hit with left | right
  · exact areaR04RL p w left
  · exact areaR04RR p w right

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 4 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (270,21418,3,0) = some boxR04 := by native_decide

def boxR05 : Box := [(9432317002704587,14148475504056880),(113187804032455044,127336279536511924),(7074237752028440,14148475504056880),(-19037877553598949,-17678029156913310),(0,8610882487532388),(-21757574346970227,-16318180760227671),(8610882487532388,17221764975064777),(-4079545190056918,-2719696793371279),(0,2152720621883097)]

def boxR05L : Box := [(9432317002704587,14148475504056880),(113187804032455044,127336279536511924),(7074237752028440,14148475504056880),(-19037877553598949,-17678029156913310),(0,8610882487532388),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-4079545190056918,-2719696793371279),(0,2152720621883097)]

def boxR05LL : Box := [(9432317002704587,14148475504056880),(113187804032455044,127336279536511924),(7074237752028440,14148475504056880),(-19037877553598949,-17678029156913310),(0,4305441243766194),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-4079545190056918,-2719696793371279),(0,2152720621883097)]

def ruleR05LL : FullHigh.Rule := .corner [⟨⟨61737242009847040,[0, 2, 10, 1, 11, 4]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨7628808715807744,[0, 2, 1, 11, 4]⟩,.terminal⟩,⟨⟨2691543312273152,[0, 2, 3, 1, 11, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] (.branch (0,3) .done .done)

theorem geometryR05LL : EfficientHigh.check ruleR05LL boxR05LL = true := by decide +kernel

theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LL boxR05LL).symm.trans geometryR05LL) hit)

def boxR05LR : Box := [(9432317002704587,14148475504056880),(113187804032455044,127336279536511924),(7074237752028440,14148475504056880),(-19037877553598949,-17678029156913310),(4305441243766194,8610882487532388),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-4079545190056918,-2719696793371279),(0,2152720621883097)]

def ruleR05LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 4, 7]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR05LR : EfficientHigh.check ruleR05LR boxR05LR = true := by decide +kernel

theorem areaR05LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LR boxR05LR).symm.trans geometryR05LR) hit)

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05L 4 hit with left | right
  · exact areaR05LL p w left
  · exact areaR05LR p w right

def boxR05R : Box := [(9432317002704587,14148475504056880),(113187804032455044,127336279536511924),(7074237752028440,14148475504056880),(-19037877553598949,-17678029156913310),(0,8610882487532388),(-21757574346970227,-16318180760227671),(12916323731298582,17221764975064777),(-4079545190056918,-2719696793371279),(0,2152720621883097)]

def ruleR05R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 11, 6, 7]⟩,.terminal⟩] .done

theorem geometryR05R : EfficientHigh.check ruleR05R boxR05R = true := by decide +kernel

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05R boxR05R).symm.trans geometryR05R) hit)

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 6 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (270,21418,4,0) = some boxR05 := by native_decide

def boxR06 : Box := [(9432317002704587,14148475504056880),(113187804032455044,127336279536511924),(7074237752028440,14148475504056880),(-19037877553598949,-17678029156913310),(0,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,17221764975064777),(-4079545190056918,-2719696793371279),(0,2152720621883097)]

def boxR06L : Box := [(9432317002704587,14148475504056880),(113187804032455044,127336279536511924),(7074237752028440,14148475504056880),(-19037877553598949,-17678029156913310),(0,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-4079545190056918,-2719696793371279),(0,2152720621883097)]

def boxR06LL : Box := [(9432317002704587,14148475504056880),(113187804032455044,127336279536511924),(7074237752028440,14148475504056880),(-19037877553598949,-17678029156913310),(0,4305441243766194),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-4079545190056918,-2719696793371279),(0,2152720621883097)]

def ruleR06LL : FullHigh.Rule := .corner [⟨⟨61737242009847040,[0, 2, 10, 1, 11, 4]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨7628808715807744,[0, 2, 1, 11, 4]⟩,.terminal⟩,⟨⟨2691543312273152,[0, 2, 3, 1, 11, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] (.branch (0,3) .done .done)

theorem geometryR06LL : EfficientHigh.check ruleR06LL boxR06LL = true := by decide +kernel

theorem areaR06LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LL boxR06LL).symm.trans geometryR06LL) hit)

def boxR06LR : Box := [(9432317002704587,14148475504056880),(113187804032455044,127336279536511924),(7074237752028440,14148475504056880),(-19037877553598949,-17678029156913310),(4305441243766194,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-4079545190056918,-2719696793371279),(0,2152720621883097)]

def boxR06LRL : Box := [(9432317002704587,14148475504056880),(113187804032455044,120262041784483484),(7074237752028440,14148475504056880),(-19037877553598949,-17678029156913310),(4305441243766194,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-4079545190056918,-2719696793371279),(0,2152720621883097)]

theorem exactR06LRL : native3View.lookup (270,21418,5,0) = some boxR06LRL := by native_decide

theorem areaR06LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,21418,5,0),boxR06LRL,exactR06LRL,hit⟩

def boxR06LRR : Box := [(9432317002704587,14148475504056880),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-19037877553598949,-17678029156913310),(4305441243766194,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-4079545190056918,-2719696793371279),(0,2152720621883097)]

theorem exactR06LRR : native3View.lookup (270,21418,6,0) = some boxR06LRR := by native_decide

theorem areaR06LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,21418,6,0),boxR06LRR,exactR06LRR,hit⟩

theorem areaR06LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06LR 1 hit with left | right
  · exact areaR06LRL p w left
  · exact areaR06LRR p w right

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06L 4 hit with left | right
  · exact areaR06LL p w left
  · exact areaR06LR p w right

def boxR06R : Box := [(9432317002704587,14148475504056880),(113187804032455044,127336279536511924),(7074237752028440,14148475504056880),(-19037877553598949,-17678029156913310),(0,8610882487532388),(-16318180760227671,-10878787173485114),(12916323731298582,17221764975064777),(-4079545190056918,-2719696793371279),(0,2152720621883097)]

def ruleR06R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 6, 7]⟩,.terminal⟩] .done

theorem geometryR06R : EfficientHigh.check ruleR06R boxR06R = true := by decide +kernel

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06R boxR06R).symm.trans geometryR06R) hit)

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 6 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (270,21418,5,0) = some boxR06 := by native_decide

def boxR07 : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(8842797190035550,10611356628042660),(-17678029156913310,-16318180760227671),(4305441243766194,5381801554707742),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-4079545190056918,-2719696793371279),(1076360310941548,2152720621883097)]

def boxR07L : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(8842797190035550,10611356628042660),(-17678029156913310,-16318180760227671),(4305441243766194,5381801554707742),(-16318180760227671,-13598483966856393),(4305441243766194,8610882487532388),(-4079545190056918,-2719696793371279),(1076360310941548,2152720621883097)]

def boxR07LL : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(8842797190035550,10611356628042660),(-17678029156913310,-16318180760227671),(4305441243766194,5381801554707742),(-16318180760227671,-13598483966856393),(4305441243766194,6458161865649291),(-4079545190056918,-2719696793371279),(1076360310941548,2152720621883097)]

def boxR07LLL : Box := [(9432317002704587,11790396253380733),(127336279536511924,130873398412526144),(8842797190035550,10611356628042660),(-17678029156913310,-16318180760227671),(4305441243766194,5381801554707742),(-16318180760227671,-13598483966856393),(4305441243766194,6458161865649291),(-4079545190056918,-2719696793371279),(1076360310941548,2152720621883097)]

theorem exactR07LLL : native3View.lookup (270,21427,0,0) = some boxR07LLL := by native_decide

theorem areaR07LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,21427,0,0),boxR07LLL,exactR07LLL,hit⟩

def boxR07LLR : Box := [(9432317002704587,11790396253380733),(130873398412526144,134410517288540364),(8842797190035550,10611356628042660),(-17678029156913310,-16318180760227671),(4305441243766194,5381801554707742),(-16318180760227671,-13598483966856393),(4305441243766194,6458161865649291),(-4079545190056918,-2719696793371279),(1076360310941548,2152720621883097)]

theorem exactR07LLR : native3View.lookup (270,21427,1,0) = some boxR07LLR := by native_decide

theorem areaR07LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,21427,1,0),boxR07LLR,exactR07LLR,hit⟩

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07LL 1 hit with left | right
  · exact areaR07LLL p w left
  · exact areaR07LLR p w right

def boxR07LR : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(8842797190035550,10611356628042660),(-17678029156913310,-16318180760227671),(4305441243766194,5381801554707742),(-16318180760227671,-13598483966856393),(6458161865649291,8610882487532388),(-4079545190056918,-2719696793371279),(1076360310941548,2152720621883097)]

def ruleR07LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 11, 6, 4, 7]⟩,.terminal⟩] .done

theorem geometryR07LR : EfficientHigh.check ruleR07LR boxR07LR = true := by decide +kernel

theorem areaR07LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LR boxR07LR).symm.trans geometryR07LR) hit)

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07L 6 hit with left | right
  · exact areaR07LL p w left
  · exact areaR07LR p w right

def boxR07R : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(8842797190035550,10611356628042660),(-17678029156913310,-16318180760227671),(4305441243766194,5381801554707742),(-13598483966856393,-10878787173485114),(4305441243766194,8610882487532388),(-4079545190056918,-2719696793371279),(1076360310941548,2152720621883097)]

def boxR07RL : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(8842797190035550,10611356628042660),(-17678029156913310,-16318180760227671),(4305441243766194,5381801554707742),(-13598483966856393,-10878787173485114),(4305441243766194,6458161865649291),(-4079545190056918,-2719696793371279),(1076360310941548,2152720621883097)]

def boxR07RLL : Box := [(9432317002704587,11790396253380733),(127336279536511924,130873398412526144),(8842797190035550,10611356628042660),(-17678029156913310,-16318180760227671),(4305441243766194,5381801554707742),(-13598483966856393,-10878787173485114),(4305441243766194,6458161865649291),(-4079545190056918,-2719696793371279),(1076360310941548,2152720621883097)]

def ruleR07RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 1, 11, 6, 4]⟩,.terminal⟩] .done

theorem geometryR07RLL : EfficientHigh.check ruleR07RLL boxR07RLL = true := by decide +kernel

theorem areaR07RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RLL boxR07RLL).symm.trans geometryR07RLL) hit)

def boxR07RLR : Box := [(9432317002704587,11790396253380733),(130873398412526144,134410517288540364),(8842797190035550,10611356628042660),(-17678029156913310,-16318180760227671),(4305441243766194,5381801554707742),(-13598483966856393,-10878787173485114),(4305441243766194,6458161865649291),(-4079545190056918,-2719696793371279),(1076360310941548,2152720621883097)]

def ruleR07RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 1, 11, 6, 4]⟩,.terminal⟩] (.branch (1,0) (.branch (1,3) (.branch (1,1) .done .done) .done) .done)

theorem geometryR07RLR : EfficientHigh.check ruleR07RLR boxR07RLR = true := by decide +kernel

theorem areaR07RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RLR boxR07RLR).symm.trans geometryR07RLR) hit)

theorem areaR07RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07RL 1 hit with left | right
  · exact areaR07RLL p w left
  · exact areaR07RLR p w right

def boxR07RR : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(8842797190035550,10611356628042660),(-17678029156913310,-16318180760227671),(4305441243766194,5381801554707742),(-13598483966856393,-10878787173485114),(6458161865649291,8610882487532388),(-4079545190056918,-2719696793371279),(1076360310941548,2152720621883097)]

def ruleR07RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 11, 6, 4, 7]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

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

theorem source_R07 : hybridView.lookup (270,21427,0,0) = some boxR07 := by native_decide

def boxR08 : Box := [(9432317002704587,11790396253380733),(113187804032455044,127336279536511924),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(5381801554707742,6458161865649291),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-4079545190056918,-2719696793371279),(1076360310941548,2152720621883097)]

def boxR08L : Box := [(9432317002704587,11790396253380733),(113187804032455044,120262041784483484),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(5381801554707742,6458161865649291),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-4079545190056918,-2719696793371279),(1076360310941548,2152720621883097)]

def boxR08LL : Box := [(9432317002704587,11790396253380733),(113187804032455044,120262041784483484),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(5381801554707742,6458161865649291),(-16318180760227671,-13598483966856393),(4305441243766194,8610882487532388),(-4079545190056918,-2719696793371279),(1076360310941548,2152720621883097)]

def boxR08LLL : Box := [(9432317002704587,11790396253380733),(113187804032455044,120262041784483484),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(5381801554707742,6458161865649291),(-16318180760227671,-13598483966856393),(4305441243766194,6458161865649291),(-4079545190056918,-2719696793371279),(1076360310941548,2152720621883097)]

def ruleR08LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 1, 11, 4, 7]⟩,(.rotate 2 .terminal)⟩] .done

theorem geometryR08LLL : EfficientHigh.check ruleR08LLL boxR08LLL = true := by decide +kernel

theorem areaR08LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LLL boxR08LLL).symm.trans geometryR08LLL) hit)

def boxR08LLR : Box := [(9432317002704587,11790396253380733),(113187804032455044,120262041784483484),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(5381801554707742,6458161865649291),(-16318180760227671,-13598483966856393),(6458161865649291,8610882487532388),(-4079545190056918,-2719696793371279),(1076360310941548,2152720621883097)]

theorem exactR08LLR : native3View.lookup (270,21428,0,0) = some boxR08LLR := by native_decide

theorem areaR08LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,21428,0,0),boxR08LLR,exactR08LLR,hit⟩

theorem areaR08LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08LL 6 hit with left | right
  · exact areaR08LLL p w left
  · exact areaR08LLR p w right

def boxR08LR : Box := [(9432317002704587,11790396253380733),(113187804032455044,120262041784483484),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(5381801554707742,6458161865649291),(-13598483966856393,-10878787173485114),(4305441243766194,8610882487532388),(-4079545190056918,-2719696793371279),(1076360310941548,2152720621883097)]

def boxR08LRL : Box := [(9432317002704587,11790396253380733),(113187804032455044,120262041784483484),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(5381801554707742,6458161865649291),(-13598483966856393,-10878787173485114),(4305441243766194,6458161865649291),(-4079545190056918,-2719696793371279),(1076360310941548,2152720621883097)]

def ruleR08LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR08LRL : EfficientHigh.check ruleR08LRL boxR08LRL = true := by decide +kernel

theorem areaR08LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LRL boxR08LRL).symm.trans geometryR08LRL) hit)

def boxR08LRR : Box := [(9432317002704587,11790396253380733),(113187804032455044,120262041784483484),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(5381801554707742,6458161865649291),(-13598483966856393,-10878787173485114),(6458161865649291,8610882487532388),(-4079545190056918,-2719696793371279),(1076360310941548,2152720621883097)]

def ruleR08LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 1, 11, 6, 4]⟩,.terminal⟩] .done

theorem geometryR08LRR : EfficientHigh.check ruleR08LRR boxR08LRR = true := by decide +kernel

theorem areaR08LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LRR boxR08LRR).symm.trans geometryR08LRR) hit)

theorem areaR08LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08LR 6 hit with left | right
  · exact areaR08LRL p w left
  · exact areaR08LRR p w right

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08L 5 hit with left | right
  · exact areaR08LL p w left
  · exact areaR08LR p w right

def boxR08R : Box := [(9432317002704587,11790396253380733),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(5381801554707742,6458161865649291),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-4079545190056918,-2719696793371279),(1076360310941548,2152720621883097)]

def ruleR08R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR08R : EfficientHigh.check ruleR08R boxR08R = true := by decide +kernel

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08R boxR08R).symm.trans geometryR08R) hit)

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 1 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (270,21428,1,0) = some boxR08 := by native_decide

def boxR09 : Box := [(9432317002704587,14148475504056880),(113187804032455044,127336279536511924),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(6458161865649291,8610882487532388),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-4079545190056918,-2719696793371279),(0,2152720621883097)]

def boxR09L : Box := [(9432317002704587,14148475504056880),(113187804032455044,127336279536511924),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(6458161865649291,8610882487532388),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-4079545190056918,-2719696793371279),(0,2152720621883097)]

def ruleR09L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 1, 11, 4, 7]⟩,(.rotate 2 .terminal)⟩] .done

theorem geometryR09L : EfficientHigh.check ruleR09L boxR09L = true := by decide +kernel

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09L boxR09L).symm.trans geometryR09L) hit)

def boxR09R : Box := [(9432317002704587,14148475504056880),(113187804032455044,127336279536511924),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(6458161865649291,8610882487532388),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-4079545190056918,-2719696793371279),(0,2152720621883097)]

def ruleR09R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 10, 1, 11, 4, 7]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] (.branch (1,1) .done (.branch (1,0) .done .done))

theorem geometryR09R : EfficientHigh.check ruleR09R boxR09R = true := by decide +kernel

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09R boxR09R).symm.trans geometryR09R) hit)

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 6 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (270,21431,0,0) = some boxR09 := by native_decide

def boxR10 : Box := [(9432317002704587,14148475504056880),(113187804032455044,127336279536511924),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(6458161865649291,8610882487532388),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-4079545190056918,-2719696793371279),(0,2152720621883097)]

def boxR10L : Box := [(9432317002704587,14148475504056880),(113187804032455044,127336279536511924),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(6458161865649291,8610882487532388),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-4079545190056918,-2719696793371279),(0,2152720621883097)]

def ruleR10L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 8, 5, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR10L : EfficientHigh.check ruleR10L boxR10L = true := by decide +kernel

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10L boxR10L).symm.trans geometryR10L) hit)

def boxR10R : Box := [(9432317002704587,14148475504056880),(113187804032455044,127336279536511924),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(6458161865649291,8610882487532388),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-4079545190056918,-2719696793371279),(0,2152720621883097)]

def boxR10RL : Box := [(9432317002704587,14148475504056880),(113187804032455044,120262041784483484),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(6458161865649291,8610882487532388),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-4079545190056918,-2719696793371279),(0,2152720621883097)]

def boxR10RLL : Box := [(9432317002704587,14148475504056880),(113187804032455044,120262041784483484),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(6458161865649291,8610882487532388),(-16318180760227671,-13598483966856393),(4305441243766194,8610882487532388),(-4079545190056918,-2719696793371279),(0,2152720621883097)]

def ruleR10RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 10, 1, 11, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR10RLL : EfficientHigh.check ruleR10RLL boxR10RLL = true := by decide +kernel

theorem areaR10RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RLL boxR10RLL).symm.trans geometryR10RLL) hit)

def boxR10RLR : Box := [(9432317002704587,14148475504056880),(113187804032455044,120262041784483484),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(6458161865649291,8610882487532388),(-13598483966856393,-10878787173485114),(4305441243766194,8610882487532388),(-4079545190056918,-2719696793371279),(0,2152720621883097)]

theorem exactR10RLR : native3View.lookup (270,21431,0,0) = some boxR10RLR := by native_decide

theorem areaR10RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,21431,0,0),boxR10RLR,exactR10RLR,hit⟩

theorem areaR10RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10RL 5 hit with left | right
  · exact areaR10RLL p w left
  · exact areaR10RLR p w right

def boxR10RR : Box := [(9432317002704587,14148475504056880),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(6458161865649291,8610882487532388),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-4079545190056918,-2719696793371279),(0,2152720621883097)]

def boxR10RRL : Box := [(9432317002704587,14148475504056880),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(6458161865649291,8610882487532388),(-16318180760227671,-13598483966856393),(4305441243766194,8610882487532388),(-4079545190056918,-2719696793371279),(0,2152720621883097)]

theorem exactR10RRL : native3View.lookup (270,21431,1,0) = some boxR10RRL := by native_decide

theorem areaR10RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,21431,1,0),boxR10RRL,exactR10RRL,hit⟩

def boxR10RRR : Box := [(9432317002704587,14148475504056880),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(6458161865649291,8610882487532388),(-13598483966856393,-10878787173485114),(4305441243766194,8610882487532388),(-4079545190056918,-2719696793371279),(0,2152720621883097)]

def ruleR10RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 10, 1, 11, 6, 4]⟩,(.cut 3 7 true (.side 10 true) .terminal (.cut 2 5 true (.side 9 true) .terminal .terminal))⟩] .done

theorem geometryR10RRR : EfficientHigh.check ruleR10RRR boxR10RRR = true := by decide +kernel

theorem areaR10RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RRR boxR10RRR).symm.trans geometryR10RRR) hit)

theorem areaR10RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10RR 5 hit with left | right
  · exact areaR10RRL p w left
  · exact areaR10RRR p w right

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10R 1 hit with left | right
  · exact areaR10RL p w left
  · exact areaR10RR p w right

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 6 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (270,21431,1,0) = some boxR10 := by native_decide

def boxR11 : Box := [(9432317002704587,14148475504056880),(127336279536511924,141484755040568805),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(6458161865649291,8610882487532388),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-4079545190056918,-2719696793371279),(0,2152720621883097)]

def boxR11L : Box := [(9432317002704587,14148475504056880),(127336279536511924,141484755040568805),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(6458161865649291,8610882487532388),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-4079545190056918,-2719696793371279),(0,2152720621883097)]

def ruleR11L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 1, 11, 4, 7]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR11L : EfficientHigh.check ruleR11L boxR11L = true := by decide +kernel

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11L boxR11L).symm.trans geometryR11L) hit)

def boxR11R : Box := [(9432317002704587,14148475504056880),(127336279536511924,141484755040568805),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(6458161865649291,8610882487532388),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-4079545190056918,-2719696793371279),(0,2152720621883097)]

def boxR11RL : Box := [(9432317002704587,14148475504056880),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(6458161865649291,8610882487532388),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-4079545190056918,-2719696793371279),(0,2152720621883097)]

def boxR11RLL : Box := [(9432317002704587,14148475504056880),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(6458161865649291,8610882487532388),(-21757574346970227,-19037877553598949),(4305441243766194,8610882487532388),(-4079545190056918,-2719696793371279),(0,2152720621883097)]

def ruleR11RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 10, 1, 11, 4, 7]⟩,.terminal⟩] .done

theorem geometryR11RLL : EfficientHigh.check ruleR11RLL boxR11RLL = true := by decide +kernel

theorem areaR11RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RLL boxR11RLL).symm.trans geometryR11RLL) hit)

def boxR11RLR : Box := [(9432317002704587,14148475504056880),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(6458161865649291,8610882487532388),(-19037877553598949,-16318180760227671),(4305441243766194,8610882487532388),(-4079545190056918,-2719696793371279),(0,2152720621883097)]

def ruleR11RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 8, 10, 1, 11, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] (.branch (1,1) .done (.branch (0,1) (.branch (1,3) (.branch (1,0) .done (.branch (2,0) (.branch (2,1) .done (.branch (0,3) .done .done)) .done)) .done) .done))

theorem geometryR11RLR : EfficientHigh.check ruleR11RLR boxR11RLR = true := by decide +kernel

theorem areaR11RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RLR boxR11RLR).symm.trans geometryR11RLR) hit)

theorem areaR11RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11RL 5 hit with left | right
  · exact areaR11RLL p w left
  · exact areaR11RLR p w right

def boxR11RR : Box := [(9432317002704587,14148475504056880),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(6458161865649291,8610882487532388),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-4079545190056918,-2719696793371279),(0,2152720621883097)]

def ruleR11RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 8, 10, 1, 11, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR11RR : EfficientHigh.check ruleR11RR boxR11RR = true := by decide +kernel

theorem areaR11RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RR boxR11RR).symm.trans geometryR11RR) hit)

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11R 1 hit with left | right
  · exact areaR11RL p w left
  · exact areaR11RR p w right

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 6 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (270,21431,2,0) = some boxR11 := by native_decide

def boxR12 : Box := [(9432317002704587,14148475504056880),(127336279536511924,141484755040568805),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(6458161865649291,8610882487532388),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-4079545190056918,-2719696793371279),(0,2152720621883097)]

def boxR12L : Box := [(9432317002704587,14148475504056880),(127336279536511924,141484755040568805),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(6458161865649291,8610882487532388),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-4079545190056918,-2719696793371279),(0,2152720621883097)]

def ruleR12L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 8, 5, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR12L : EfficientHigh.check ruleR12L boxR12L = true := by decide +kernel

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12L boxR12L).symm.trans geometryR12L) hit)

def boxR12R : Box := [(9432317002704587,14148475504056880),(127336279536511924,141484755040568805),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(6458161865649291,8610882487532388),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-4079545190056918,-2719696793371279),(0,2152720621883097)]

def ruleR12R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 8, 10, 1, 11, 6, 4, 7]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 4 true (.side 9 true) .terminal .terminal) (.cut 1 4 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR12R : EfficientHigh.check ruleR12R boxR12R = true := by decide +kernel

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12R boxR12R).symm.trans geometryR12R) hit)

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 6 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (270,21431,3,0) = some boxR12 := by native_decide

def boxR13 : Box := [(9432317002704587,14148475504056880),(113187804032455044,127336279536511924),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(6458161865649291,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,17221764975064777),(-4079545190056918,-2719696793371279),(0,2152720621883097)]

def boxR13L : Box := [(9432317002704587,14148475504056880),(113187804032455044,127336279536511924),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(6458161865649291,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-4079545190056918,-2719696793371279),(0,2152720621883097)]

def boxR13LL : Box := [(9432317002704587,14148475504056880),(113187804032455044,120262041784483484),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(6458161865649291,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-4079545190056918,-2719696793371279),(0,2152720621883097)]

def boxR13LLL : Box := [(9432317002704587,14148475504056880),(113187804032455044,120262041784483484),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(6458161865649291,8610882487532388),(-16318180760227671,-13598483966856393),(8610882487532388,12916323731298582),(-4079545190056918,-2719696793371279),(0,2152720621883097)]

theorem exactR13LLL : native3View.lookup (270,21431,2,0) = some boxR13LLL := by native_decide

theorem areaR13LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,21431,2,0),boxR13LLL,exactR13LLL,hit⟩

def boxR13LLR : Box := [(9432317002704587,14148475504056880),(113187804032455044,120262041784483484),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(6458161865649291,8610882487532388),(-13598483966856393,-10878787173485114),(8610882487532388,12916323731298582),(-4079545190056918,-2719696793371279),(0,2152720621883097)]

theorem exactR13LLR : native3View.lookup (270,21431,3,0) = some boxR13LLR := by native_decide

theorem areaR13LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,21431,3,0),boxR13LLR,exactR13LLR,hit⟩

theorem areaR13LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13LL 5 hit with left | right
  · exact areaR13LLL p w left
  · exact areaR13LLR p w right

def boxR13LR : Box := [(9432317002704587,14148475504056880),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(6458161865649291,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-4079545190056918,-2719696793371279),(0,2152720621883097)]

def boxR13LRL : Box := [(9432317002704587,14148475504056880),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(6458161865649291,8610882487532388),(-16318180760227671,-13598483966856393),(8610882487532388,12916323731298582),(-4079545190056918,-2719696793371279),(0,2152720621883097)]

def ruleR13LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR13LRL : EfficientHigh.check ruleR13LRL boxR13LRL = true := by decide +kernel

theorem areaR13LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LRL boxR13LRL).symm.trans geometryR13LRL) hit)

def boxR13LRR : Box := [(9432317002704587,14148475504056880),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(6458161865649291,8610882487532388),(-13598483966856393,-10878787173485114),(8610882487532388,12916323731298582),(-4079545190056918,-2719696793371279),(0,2152720621883097)]

theorem exactR13LRR : native3View.lookup (270,21431,4,0) = some boxR13LRR := by native_decide

theorem areaR13LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,21431,4,0),boxR13LRR,exactR13LRR,hit⟩

theorem areaR13LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13LR 5 hit with left | right
  · exact areaR13LRL p w left
  · exact areaR13LRR p w right

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13L 1 hit with left | right
  · exact areaR13LL p w left
  · exact areaR13LR p w right

def boxR13R : Box := [(9432317002704587,14148475504056880),(113187804032455044,127336279536511924),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(6458161865649291,8610882487532388),(-16318180760227671,-10878787173485114),(12916323731298582,17221764975064777),(-4079545190056918,-2719696793371279),(0,2152720621883097)]

def ruleR13R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 6, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR13R : EfficientHigh.check ruleR13R boxR13R = true := by decide +kernel

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13R boxR13R).symm.trans geometryR13R) hit)

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 6 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (270,21431,4,0) = some boxR13 := by native_decide

def boxR14 : Box := [(9432317002704587,14148475504056880),(113187804032455044,127336279536511924),(10611356628042660,14148475504056880),(-17678029156913310,-16318180760227671),(0,8610882487532388),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-4079545190056918,-2719696793371279),(0,2152720621883097)]

def boxR14L : Box := [(9432317002704587,14148475504056880),(113187804032455044,127336279536511924),(10611356628042660,14148475504056880),(-17678029156913310,-16318180760227671),(0,4305441243766194),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-4079545190056918,-2719696793371279),(0,2152720621883097)]

def ruleR14L : FullHigh.Rule := .corner [⟨⟨55897691458383872,[4, 0, 9, 2, 10, 1, 11]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨3561250349068288,[0, 2, 3, 1, 11, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨12598652230475776,[11, 4, 0, 9, 2, 1]⟩,(.cut 2 5 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR14L : EfficientHigh.check ruleR14L boxR14L = true := by decide +kernel

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14L boxR14L).symm.trans geometryR14L) hit)

def boxR14R : Box := [(9432317002704587,14148475504056880),(113187804032455044,127336279536511924),(10611356628042660,14148475504056880),(-17678029156913310,-16318180760227671),(4305441243766194,8610882487532388),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-4079545190056918,-2719696793371279),(0,2152720621883097)]

def boxR14RL : Box := [(9432317002704587,14148475504056880),(113187804032455044,127336279536511924),(10611356628042660,14148475504056880),(-17678029156913310,-16318180760227671),(4305441243766194,8610882487532388),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-4079545190056918,-2719696793371279),(0,2152720621883097)]

def ruleR14RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 1, 11, 4, 7]⟩,(.rotate 2 .terminal)⟩] .done

theorem geometryR14RL : EfficientHigh.check ruleR14RL boxR14RL = true := by decide +kernel

theorem areaR14RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RL boxR14RL).symm.trans geometryR14RL) hit)

def boxR14RR : Box := [(9432317002704587,14148475504056880),(113187804032455044,127336279536511924),(10611356628042660,14148475504056880),(-17678029156913310,-16318180760227671),(4305441243766194,8610882487532388),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-4079545190056918,-2719696793371279),(0,2152720621883097)]

def boxR14RRL : Box := [(9432317002704587,14148475504056880),(113187804032455044,120262041784483484),(10611356628042660,14148475504056880),(-17678029156913310,-16318180760227671),(4305441243766194,8610882487532388),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-4079545190056918,-2719696793371279),(0,2152720621883097)]

def ruleR14RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 1, 11, 4, 7]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] (.branch (1,1) .done (.branch (0,1) .done .done))

theorem geometryR14RRL : EfficientHigh.check ruleR14RRL boxR14RRL = true := by decide +kernel

theorem areaR14RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RRL boxR14RRL).symm.trans geometryR14RRL) hit)

def boxR14RRR : Box := [(9432317002704587,14148475504056880),(120262041784483484,127336279536511924),(10611356628042660,14148475504056880),(-17678029156913310,-16318180760227671),(4305441243766194,8610882487532388),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-4079545190056918,-2719696793371279),(0,2152720621883097)]

theorem exactR14RRR : native3View.lookup (270,21432,0,0) = some boxR14RRR := by native_decide

theorem areaR14RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,21432,0,0),boxR14RRR,exactR14RRR,hit⟩

theorem areaR14RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14RR 1 hit with left | right
  · exact areaR14RRL p w left
  · exact areaR14RRR p w right

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14R 6 hit with left | right
  · exact areaR14RL p w left
  · exact areaR14RR p w right

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 4 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (270,21432,0,0) = some boxR14 := by native_decide

def boxR15 : Box := [(9432317002704587,14148475504056880),(113187804032455044,127336279536511924),(10611356628042660,14148475504056880),(-17678029156913310,-16318180760227671),(0,8610882487532388),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-4079545190056918,-2719696793371279),(0,2152720621883097)]

def boxR15L : Box := [(9432317002704587,14148475504056880),(113187804032455044,127336279536511924),(10611356628042660,14148475504056880),(-17678029156913310,-16318180760227671),(0,4305441243766194),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-4079545190056918,-2719696793371279),(0,2152720621883097)]

def ruleR15L : FullHigh.Rule := .corner [⟨⟨55897691458383872,[4, 0, 9, 2, 10, 1, 11]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨3561250349068288,[0, 2, 3, 1, 11, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨12598652230475776,[11, 4, 0, 9, 2, 1]⟩,(.cut 2 5 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR15L : EfficientHigh.check ruleR15L boxR15L = true := by decide +kernel

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15L boxR15L).symm.trans geometryR15L) hit)

def boxR15R : Box := [(9432317002704587,14148475504056880),(113187804032455044,127336279536511924),(10611356628042660,14148475504056880),(-17678029156913310,-16318180760227671),(4305441243766194,8610882487532388),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-4079545190056918,-2719696793371279),(0,2152720621883097)]

def boxR15RL : Box := [(9432317002704587,14148475504056880),(113187804032455044,127336279536511924),(10611356628042660,14148475504056880),(-17678029156913310,-16318180760227671),(4305441243766194,8610882487532388),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-4079545190056918,-2719696793371279),(0,2152720621883097)]

def ruleR15RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 8, 5, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR15RL : EfficientHigh.check ruleR15RL boxR15RL = true := by decide +kernel

theorem areaR15RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RL boxR15RL).symm.trans geometryR15RL) hit)

def boxR15RR : Box := [(9432317002704587,14148475504056880),(113187804032455044,127336279536511924),(10611356628042660,14148475504056880),(-17678029156913310,-16318180760227671),(4305441243766194,8610882487532388),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-4079545190056918,-2719696793371279),(0,2152720621883097)]

def boxR15RRL : Box := [(9432317002704587,14148475504056880),(113187804032455044,120262041784483484),(10611356628042660,14148475504056880),(-17678029156913310,-16318180760227671),(4305441243766194,8610882487532388),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-4079545190056918,-2719696793371279),(0,2152720621883097)]

theorem exactR15RRL : native3View.lookup (270,21432,1,0) = some boxR15RRL := by native_decide

theorem areaR15RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,21432,1,0),boxR15RRL,exactR15RRL,hit⟩

def boxR15RRR : Box := [(9432317002704587,14148475504056880),(120262041784483484,127336279536511924),(10611356628042660,14148475504056880),(-17678029156913310,-16318180760227671),(4305441243766194,8610882487532388),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-4079545190056918,-2719696793371279),(0,2152720621883097)]

theorem exactR15RRR : native3View.lookup (270,21432,2,0) = some boxR15RRR := by native_decide

theorem areaR15RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,21432,2,0),boxR15RRR,exactR15RRR,hit⟩

theorem areaR15RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15RR 1 hit with left | right
  · exact areaR15RRL p w left
  · exact areaR15RRR p w right

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15R 6 hit with left | right
  · exact areaR15RL p w left
  · exact areaR15RR p w right

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 4 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (270,21432,1,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0270B220
