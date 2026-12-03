import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0270B205
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(9432317002704587,14148475504056880),(127336279536511924,141484755040568805),(10611356628042660,14148475504056880),(-19037877553598949,-17678029156913310),(10763603109415485,12916323731298582),(-16318180760227671,-10878787173485114),(8610882487532388,17221764975064777),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]

def boxR00L : Box := [(9432317002704587,14148475504056880),(127336279536511924,141484755040568805),(10611356628042660,14148475504056880),(-19037877553598949,-17678029156913310),(10763603109415485,12916323731298582),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]

def ruleR00L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR00L : EfficientHigh.check ruleR00L boxR00L = true := by decide +kernel

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00L boxR00L).symm.trans geometryR00L) hit)

def boxR00R : Box := [(9432317002704587,14148475504056880),(127336279536511924,141484755040568805),(10611356628042660,14148475504056880),(-19037877553598949,-17678029156913310),(10763603109415485,12916323731298582),(-16318180760227671,-10878787173485114),(12916323731298582,17221764975064777),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]

def ruleR00R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 1, 11, 6, 4, 7]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR00R : EfficientHigh.check ruleR00R boxR00R = true := by decide +kernel

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00R boxR00R).symm.trans geometryR00R) hit)

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 6 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (270,18404,2,0) = some boxR00 := by native_decide

def boxR01 : Box := [(9432317002704587,14148475504056880),(113187804032455044,127336279536511924),(10611356628042660,14148475504056880),(-17678029156913310,-16318180760227671),(10763603109415485,12916323731298582),(-21757574346970227,-16318180760227671),(8610882487532388,17221764975064777),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]

def boxR01L : Box := [(9432317002704587,14148475504056880),(113187804032455044,127336279536511924),(10611356628042660,14148475504056880),(-17678029156913310,-16318180760227671),(10763603109415485,12916323731298582),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]

def boxR01LL : Box := [(9432317002704587,14148475504056880),(113187804032455044,120262041784483484),(10611356628042660,14148475504056880),(-17678029156913310,-16318180760227671),(10763603109415485,12916323731298582),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]

def boxR01LLL : Box := [(9432317002704587,14148475504056880),(113187804032455044,120262041784483484),(10611356628042660,14148475504056880),(-17678029156913310,-16318180760227671),(10763603109415485,12916323731298582),(-21757574346970227,-19037877553598949),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]

def ruleR01LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 5, 1, 11, 4, 7]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR01LLL : EfficientHigh.check ruleR01LLL boxR01LLL = true := by decide +kernel

theorem areaR01LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LLL boxR01LLL).symm.trans geometryR01LLL) hit)

def boxR01LLR : Box := [(9432317002704587,14148475504056880),(113187804032455044,120262041784483484),(10611356628042660,14148475504056880),(-17678029156913310,-16318180760227671),(10763603109415485,12916323731298582),(-19037877553598949,-16318180760227671),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]

theorem exactR01LLR : native3View.lookup (270,18405,0,0) = some boxR01LLR := by native_decide

theorem areaR01LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,18405,0,0),boxR01LLR,exactR01LLR,hit⟩

theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01LL 5 hit with left | right
  · exact areaR01LLL p w left
  · exact areaR01LLR p w right

def boxR01LR : Box := [(9432317002704587,14148475504056880),(120262041784483484,127336279536511924),(10611356628042660,14148475504056880),(-17678029156913310,-16318180760227671),(10763603109415485,12916323731298582),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]

def ruleR01LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 1, 11, 4, 7]⟩,.terminal⟩] (.branch (1,0) .done .done)

theorem geometryR01LR : EfficientHigh.check ruleR01LR boxR01LR = true := by decide +kernel

theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LR boxR01LR).symm.trans geometryR01LR) hit)

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 1 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right

def boxR01R : Box := [(9432317002704587,14148475504056880),(113187804032455044,127336279536511924),(10611356628042660,14148475504056880),(-17678029156913310,-16318180760227671),(10763603109415485,12916323731298582),(-21757574346970227,-16318180760227671),(12916323731298582,17221764975064777),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]

def ruleR01R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 1, 11, 6, 4, 7]⟩,.terminal⟩] .done

theorem geometryR01R : EfficientHigh.check ruleR01R boxR01R = true := by decide +kernel

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01R boxR01R).symm.trans geometryR01R) hit)

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 6 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (270,18405,0,0) = some boxR01 := by native_decide

def boxR02 : Box := [(9432317002704587,14148475504056880),(113187804032455044,127336279536511924),(10611356628042660,14148475504056880),(-17678029156913310,-16318180760227671),(10763603109415485,12916323731298582),(-16318180760227671,-10878787173485114),(8610882487532388,17221764975064777),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]

def boxR02L : Box := [(9432317002704587,14148475504056880),(113187804032455044,127336279536511924),(10611356628042660,14148475504056880),(-17678029156913310,-16318180760227671),(10763603109415485,12916323731298582),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]

def boxR02LL : Box := [(9432317002704587,14148475504056880),(113187804032455044,120262041784483484),(10611356628042660,14148475504056880),(-17678029156913310,-16318180760227671),(10763603109415485,12916323731298582),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]

def boxR02LLL : Box := [(9432317002704587,14148475504056880),(113187804032455044,120262041784483484),(10611356628042660,14148475504056880),(-17678029156913310,-16318180760227671),(10763603109415485,12916323731298582),(-16318180760227671,-13598483966856393),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]

theorem exactR02LLL : native3View.lookup (270,18405,1,0) = some boxR02LLL := by native_decide

theorem areaR02LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,18405,1,0),boxR02LLL,exactR02LLL,hit⟩

def boxR02LLR : Box := [(9432317002704587,14148475504056880),(113187804032455044,120262041784483484),(10611356628042660,14148475504056880),(-17678029156913310,-16318180760227671),(10763603109415485,12916323731298582),(-13598483966856393,-10878787173485114),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]

def ruleR02LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 5, 1, 11, 6, 4, 12]⟩,(.rotate 6 .terminal)⟩] (.branch (1,1) .done (.branch (2,3) .done .done))

theorem geometryR02LLR : EfficientHigh.check ruleR02LLR boxR02LLR = true := by decide +kernel

theorem areaR02LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LLR boxR02LLR).symm.trans geometryR02LLR) hit)

theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02LL 5 hit with left | right
  · exact areaR02LLL p w left
  · exact areaR02LLR p w right

def boxR02LR : Box := [(9432317002704587,14148475504056880),(120262041784483484,127336279536511924),(10611356628042660,14148475504056880),(-17678029156913310,-16318180760227671),(10763603109415485,12916323731298582),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]

def boxR02LRL : Box := [(9432317002704587,14148475504056880),(120262041784483484,127336279536511924),(10611356628042660,14148475504056880),(-17678029156913310,-16318180760227671),(10763603109415485,12916323731298582),(-16318180760227671,-13598483966856393),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]

theorem exactR02LRL : native3View.lookup (270,18405,2,0) = some boxR02LRL := by native_decide

theorem areaR02LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,18405,2,0),boxR02LRL,exactR02LRL,hit⟩

def boxR02LRR : Box := [(9432317002704587,14148475504056880),(120262041784483484,127336279536511924),(10611356628042660,14148475504056880),(-17678029156913310,-16318180760227671),(10763603109415485,12916323731298582),(-13598483966856393,-10878787173485114),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]

theorem exactR02LRR : native3View.lookup (270,18405,3,0) = some boxR02LRR := by native_decide

theorem areaR02LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,18405,3,0),boxR02LRR,exactR02LRR,hit⟩

theorem areaR02LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02LR 5 hit with left | right
  · exact areaR02LRL p w left
  · exact areaR02LRR p w right

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02L 1 hit with left | right
  · exact areaR02LL p w left
  · exact areaR02LR p w right

def boxR02R : Box := [(9432317002704587,14148475504056880),(113187804032455044,127336279536511924),(10611356628042660,14148475504056880),(-17678029156913310,-16318180760227671),(10763603109415485,12916323731298582),(-16318180760227671,-10878787173485114),(12916323731298582,17221764975064777),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]

def ruleR02R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR02R : EfficientHigh.check ruleR02R boxR02R = true := by decide +kernel

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02R boxR02R).symm.trans geometryR02R) hit)

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 6 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (270,18405,1,0) = some boxR02 := by native_decide

def boxR03 : Box := [(9432317002704587,14148475504056880),(127336279536511924,141484755040568805),(10611356628042660,14148475504056880),(-17678029156913310,-16318180760227671),(10763603109415485,12916323731298582),(-16318180760227671,-10878787173485114),(8610882487532388,17221764975064777),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]

def boxR03L : Box := [(9432317002704587,14148475504056880),(127336279536511924,141484755040568805),(10611356628042660,14148475504056880),(-17678029156913310,-16318180760227671),(10763603109415485,12916323731298582),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]

def ruleR03L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR03L : EfficientHigh.check ruleR03L boxR03L = true := by decide +kernel

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03L boxR03L).symm.trans geometryR03L) hit)

def boxR03R : Box := [(9432317002704587,14148475504056880),(127336279536511924,141484755040568805),(10611356628042660,14148475504056880),(-17678029156913310,-16318180760227671),(10763603109415485,12916323731298582),(-16318180760227671,-10878787173485114),(12916323731298582,17221764975064777),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]

def ruleR03R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 1, 11, 6, 4, 7]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR03R : EfficientHigh.check ruleR03R boxR03R = true := by decide +kernel

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03R boxR03R).symm.trans geometryR03R) hit)

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 6 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (270,18405,2,0) = some boxR03 := by native_decide

def boxR04 : Box := [(16506554754733027,18864634005409174),(113187804032455044,127336279536511924),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(8610882487532388,10763603109415485),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR04L : Box := [(16506554754733027,18864634005409174),(113187804032455044,120262041784483484),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(8610882487532388,10763603109415485),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR04L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 2, 5, 1, 4, 7]⟩,(.cut 3 6 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR04L : EfficientHigh.check ruleR04L boxR04L = true := by decide +kernel

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04L boxR04L).symm.trans geometryR04L) hit)

def boxR04R : Box := [(16506554754733027,18864634005409174),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(8610882487532388,10763603109415485),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR04RL : Box := [(16506554754733027,18864634005409174),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(8610882487532388,10763603109415485),(-21757574346970227,-19037877553598949),(4305441243766194,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR04RLL : Box := [(16506554754733027,18864634005409174),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(8610882487532388,10763603109415485),(-21757574346970227,-19037877553598949),(4305441243766194,6458161865649291),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR04RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 5, 1, 11, 4, 7]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR04RLL : EfficientHigh.check ruleR04RLL boxR04RLL = true := by decide +kernel

theorem areaR04RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RLL boxR04RLL).symm.trans geometryR04RLL) hit)

def boxR04RLR : Box := [(16506554754733027,18864634005409174),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(8610882487532388,10763603109415485),(-21757574346970227,-19037877553598949),(6458161865649291,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR04RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 1, 4, 7]⟩,.terminal⟩] .done

theorem geometryR04RLR : EfficientHigh.check ruleR04RLR boxR04RLR = true := by decide +kernel

theorem areaR04RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RLR boxR04RLR).symm.trans geometryR04RLR) hit)

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04RL 6 hit with left | right
  · exact areaR04RLL p w left
  · exact areaR04RLR p w right

def boxR04RR : Box := [(16506554754733027,18864634005409174),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(8610882487532388,10763603109415485),(-19037877553598949,-16318180760227671),(4305441243766194,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR04RRL : Box := [(16506554754733027,18864634005409174),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(8610882487532388,10763603109415485),(-19037877553598949,-16318180760227671),(4305441243766194,6458161865649291),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR04RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 5, 1, 4]⟩,.terminal⟩] .done

theorem geometryR04RRL : EfficientHigh.check ruleR04RRL boxR04RRL = true := by decide +kernel

theorem areaR04RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRL boxR04RRL).symm.trans geometryR04RRL) hit)

def boxR04RRR : Box := [(16506554754733027,18864634005409174),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(8610882487532388,10763603109415485),(-19037877553598949,-16318180760227671),(6458161865649291,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

theorem exactR04RRR : native3View.lookup (270,18412,0,0) = some boxR04RRR := by native_decide

theorem areaR04RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,18412,0,0),boxR04RRR,exactR04RRR,hit⟩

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

theorem source_R04 : hybridView.lookup (270,18412,0,0) = some boxR04 := by native_decide

def boxR05 : Box := [(16506554754733027,18864634005409174),(113187804032455044,127336279536511924),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(8610882487532388,10763603109415485),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR05L : Box := [(16506554754733027,18864634005409174),(113187804032455044,120262041784483484),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(8610882487532388,10763603109415485),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR05L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 5, 1, 4, 12]⟩,(.cut 1 4 true (.side 5 true) .terminal .terminal)⟩] (.branch (1,1) .done (.branch (2,0) .done (.branch (1,3) .done (.branch (0,1) (.branch (2,1) (.branch (1,0) .done .done) .done) .done))))

theorem geometryR05L : EfficientHigh.check ruleR05L boxR05L = true := by decide +kernel

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05L boxR05L).symm.trans geometryR05L) hit)

def boxR05R : Box := [(16506554754733027,18864634005409174),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(8610882487532388,10763603109415485),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR05RL : Box := [(16506554754733027,18864634005409174),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(8610882487532388,10763603109415485),(-16318180760227671,-13598483966856393),(4305441243766194,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR05RLL : Box := [(16506554754733027,18864634005409174),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(8610882487532388,10763603109415485),(-16318180760227671,-13598483966856393),(4305441243766194,6458161865649291),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR05RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 5, 1, 4]⟩,.terminal⟩] .done

theorem geometryR05RLL : EfficientHigh.check ruleR05RLL boxR05RLL = true := by decide +kernel

theorem areaR05RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RLL boxR05RLL).symm.trans geometryR05RLL) hit)

def boxR05RLR : Box := [(16506554754733027,18864634005409174),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(8610882487532388,10763603109415485),(-16318180760227671,-13598483966856393),(6458161865649291,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

theorem exactR05RLR : native3View.lookup (270,18412,1,0) = some boxR05RLR := by native_decide

theorem areaR05RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,18412,1,0),boxR05RLR,exactR05RLR,hit⟩

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05RL 6 hit with left | right
  · exact areaR05RLL p w left
  · exact areaR05RLR p w right

def boxR05RR : Box := [(16506554754733027,18864634005409174),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(8610882487532388,10763603109415485),(-13598483966856393,-10878787173485114),(4305441243766194,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR05RRL : Box := [(16506554754733027,18864634005409174),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(8610882487532388,10763603109415485),(-13598483966856393,-10878787173485114),(4305441243766194,6458161865649291),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR05RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 5, 1, 4]⟩,.terminal⟩] .done

theorem geometryR05RRL : EfficientHigh.check ruleR05RRL boxR05RRL = true := by decide +kernel

theorem areaR05RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RRL boxR05RRL).symm.trans geometryR05RRL) hit)

def boxR05RRR : Box := [(16506554754733027,18864634005409174),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(8610882487532388,10763603109415485),(-13598483966856393,-10878787173485114),(6458161865649291,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR05RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 5, 1, 6, 4, 12]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩] .done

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

theorem source_R05 : hybridView.lookup (270,18412,1,0) = some boxR05 := by native_decide

def boxR06 : Box := [(16506554754733027,18864634005409174),(127336279536511924,141484755040568805),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(8610882487532388,10763603109415485),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR06L : Box := [(16506554754733027,18864634005409174),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(8610882487532388,10763603109415485),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR06LL : Box := [(16506554754733027,18864634005409174),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(8610882487532388,10763603109415485),(-21757574346970227,-19037877553598949),(4305441243766194,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR06LLL : Box := [(16506554754733027,18864634005409174),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(8610882487532388,10763603109415485),(-21757574346970227,-19037877553598949),(4305441243766194,6458161865649291),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR06LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 5, 1, 11, 4, 7]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR06LLL : EfficientHigh.check ruleR06LLL boxR06LLL = true := by decide +kernel

theorem areaR06LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LLL boxR06LLL).symm.trans geometryR06LLL) hit)

def boxR06LLR : Box := [(16506554754733027,18864634005409174),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(8610882487532388,10763603109415485),(-21757574346970227,-19037877553598949),(6458161865649291,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

theorem exactR06LLR : native3View.lookup (270,18412,2,0) = some boxR06LLR := by native_decide

theorem areaR06LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,18412,2,0),boxR06LLR,exactR06LLR,hit⟩

theorem areaR06LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06LL 6 hit with left | right
  · exact areaR06LLL p w left
  · exact areaR06LLR p w right

def boxR06LR : Box := [(16506554754733027,18864634005409174),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(8610882487532388,10763603109415485),(-19037877553598949,-16318180760227671),(4305441243766194,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR06LRL : Box := [(16506554754733027,18864634005409174),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(8610882487532388,10763603109415485),(-19037877553598949,-16318180760227671),(4305441243766194,6458161865649291),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR06LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 1, 4, 7]⟩,.terminal⟩] .done

theorem geometryR06LRL : EfficientHigh.check ruleR06LRL boxR06LRL = true := by decide +kernel

theorem areaR06LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LRL boxR06LRL).symm.trans geometryR06LRL) hit)

def boxR06LRR : Box := [(16506554754733027,18864634005409174),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(8610882487532388,10763603109415485),(-19037877553598949,-16318180760227671),(6458161865649291,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

theorem exactR06LRR : native3View.lookup (270,18412,3,0) = some boxR06LRR := by native_decide

theorem areaR06LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,18412,3,0),boxR06LRR,exactR06LRR,hit⟩

theorem areaR06LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06LR 6 hit with left | right
  · exact areaR06LRL p w left
  · exact areaR06LRR p w right

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06L 5 hit with left | right
  · exact areaR06LL p w left
  · exact areaR06LR p w right

def boxR06R : Box := [(16506554754733027,18864634005409174),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(8610882487532388,10763603109415485),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR06R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 1, 4, 7]⟩,.terminal⟩] .done

theorem geometryR06R : EfficientHigh.check ruleR06R boxR06R = true := by decide +kernel

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06R boxR06R).symm.trans geometryR06R) hit)

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 1 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (270,18412,2,0) = some boxR06 := by native_decide

def boxR07 : Box := [(16506554754733027,18864634005409174),(127336279536511924,141484755040568805),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(8610882487532388,10763603109415485),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR07L : Box := [(16506554754733027,18864634005409174),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(8610882487532388,10763603109415485),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR07LL : Box := [(16506554754733027,18864634005409174),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(8610882487532388,10763603109415485),(-16318180760227671,-13598483966856393),(4305441243766194,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR07LLL : Box := [(16506554754733027,18864634005409174),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(8610882487532388,10763603109415485),(-16318180760227671,-13598483966856393),(4305441243766194,6458161865649291),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR07LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 5, 1, 4]⟩,.terminal⟩] .done

theorem geometryR07LLL : EfficientHigh.check ruleR07LLL boxR07LLL = true := by decide +kernel

theorem areaR07LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LLL boxR07LLL).symm.trans geometryR07LLL) hit)

def boxR07LLR : Box := [(16506554754733027,18864634005409174),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(8610882487532388,10763603109415485),(-16318180760227671,-13598483966856393),(6458161865649291,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

theorem exactR07LLR : native3View.lookup (270,18412,4,0) = some boxR07LLR := by native_decide

theorem areaR07LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,18412,4,0),boxR07LLR,exactR07LLR,hit⟩

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07LL 6 hit with left | right
  · exact areaR07LLL p w left
  · exact areaR07LLR p w right

def boxR07LR : Box := [(16506554754733027,18864634005409174),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(8610882487532388,10763603109415485),(-13598483966856393,-10878787173485114),(4305441243766194,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR07LRL : Box := [(16506554754733027,18864634005409174),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(8610882487532388,10763603109415485),(-13598483966856393,-10878787173485114),(4305441243766194,6458161865649291),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR07LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 5, 1, 4]⟩,.terminal⟩] .done

theorem geometryR07LRL : EfficientHigh.check ruleR07LRL boxR07LRL = true := by decide +kernel

theorem areaR07LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LRL boxR07LRL).symm.trans geometryR07LRL) hit)

def boxR07LRR : Box := [(16506554754733027,18864634005409174),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(8610882487532388,10763603109415485),(-13598483966856393,-10878787173485114),(6458161865649291,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

theorem exactR07LRR : native3View.lookup (270,18412,5,0) = some boxR07LRR := by native_decide

theorem areaR07LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,18412,5,0),boxR07LRR,exactR07LRR,hit⟩

theorem areaR07LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07LR 6 hit with left | right
  · exact areaR07LRL p w left
  · exact areaR07LRR p w right

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07L 5 hit with left | right
  · exact areaR07LL p w left
  · exact areaR07LR p w right

def boxR07R : Box := [(16506554754733027,18864634005409174),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(8610882487532388,10763603109415485),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR07RL : Box := [(16506554754733027,18864634005409174),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(8610882487532388,10763603109415485),(-16318180760227671,-13598483966856393),(4305441243766194,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR07RLL : Box := [(16506554754733027,18864634005409174),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(8610882487532388,10763603109415485),(-16318180760227671,-13598483966856393),(4305441243766194,6458161865649291),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR07RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 1, 11, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR07RLL : EfficientHigh.check ruleR07RLL boxR07RLL = true := by decide +kernel

theorem areaR07RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RLL boxR07RLL).symm.trans geometryR07RLL) hit)

def boxR07RLR : Box := [(16506554754733027,18864634005409174),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(8610882487532388,10763603109415485),(-16318180760227671,-13598483966856393),(6458161865649291,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR07RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 1, 11, 6, 4, 7, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR07RLR : EfficientHigh.check ruleR07RLR boxR07RLR = true := by decide +kernel

theorem areaR07RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RLR boxR07RLR).symm.trans geometryR07RLR) hit)

theorem areaR07RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07RL 6 hit with left | right
  · exact areaR07RLL p w left
  · exact areaR07RLR p w right

def boxR07RR : Box := [(16506554754733027,18864634005409174),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(8610882487532388,10763603109415485),(-13598483966856393,-10878787173485114),(4305441243766194,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR07RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 1, 11, 6, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR07RR : EfficientHigh.check ruleR07RR boxR07RR = true := by decide +kernel

theorem areaR07RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RR boxR07RR).symm.trans geometryR07RR) hit)

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07R 5 hit with left | right
  · exact areaR07RL p w left
  · exact areaR07RR p w right

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 1 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (270,18412,3,0) = some boxR07 := by native_decide

def boxR08 : Box := [(14148475504056880,16506554754733027),(113187804032455044,127336279536511924),(7074237752028440,10611356628042660),(-19037877553598949,-16318180760227671),(8610882487532388,10763603109415485),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-8159090380113836,-6799241983428197),(0,4305441243766194)]

def boxR08L : Box := [(14148475504056880,16506554754733027),(113187804032455044,120262041784483484),(7074237752028440,10611356628042660),(-19037877553598949,-16318180760227671),(8610882487532388,10763603109415485),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-8159090380113836,-6799241983428197),(0,4305441243766194)]

def boxR08LL : Box := [(14148475504056880,16506554754733027),(113187804032455044,120262041784483484),(7074237752028440,10611356628042660),(-19037877553598949,-16318180760227671),(8610882487532388,10763603109415485),(-21757574346970227,-19037877553598949),(8610882487532388,12916323731298582),(-8159090380113836,-6799241983428197),(0,4305441243766194)]

def ruleR08LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 1, 4, 7]⟩,.terminal⟩] .done

theorem geometryR08LL : EfficientHigh.check ruleR08LL boxR08LL = true := by decide +kernel

theorem areaR08LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LL boxR08LL).symm.trans geometryR08LL) hit)

def boxR08LR : Box := [(14148475504056880,16506554754733027),(113187804032455044,120262041784483484),(7074237752028440,10611356628042660),(-19037877553598949,-16318180760227671),(8610882487532388,10763603109415485),(-19037877553598949,-16318180760227671),(8610882487532388,12916323731298582),(-8159090380113836,-6799241983428197),(0,4305441243766194)]

def boxR08LRL : Box := [(14148475504056880,16506554754733027),(113187804032455044,120262041784483484),(7074237752028440,10611356628042660),(-19037877553598949,-16318180760227671),(8610882487532388,10763603109415485),(-19037877553598949,-16318180760227671),(8610882487532388,10763603109415485),(-8159090380113836,-6799241983428197),(0,4305441243766194)]

theorem exactR08LRL : native3View.lookup (270,18413,0,0) = some boxR08LRL := by native_decide

theorem areaR08LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,18413,0,0),boxR08LRL,exactR08LRL,hit⟩

def boxR08LRR : Box := [(14148475504056880,16506554754733027),(113187804032455044,120262041784483484),(7074237752028440,10611356628042660),(-19037877553598949,-16318180760227671),(8610882487532388,10763603109415485),(-19037877553598949,-16318180760227671),(10763603109415485,12916323731298582),(-8159090380113836,-6799241983428197),(0,4305441243766194)]

def ruleR08LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 1, 4, 7]⟩,.terminal⟩] .done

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

def boxR08R : Box := [(14148475504056880,16506554754733027),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(-19037877553598949,-16318180760227671),(8610882487532388,10763603109415485),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-8159090380113836,-6799241983428197),(0,4305441243766194)]

def boxR08RL : Box := [(14148475504056880,16506554754733027),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(-19037877553598949,-16318180760227671),(8610882487532388,10763603109415485),(-21757574346970227,-19037877553598949),(8610882487532388,12916323731298582),(-8159090380113836,-6799241983428197),(0,4305441243766194)]

def ruleR08RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 1, 4, 7]⟩,.terminal⟩] .done

theorem geometryR08RL : EfficientHigh.check ruleR08RL boxR08RL = true := by decide +kernel

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RL boxR08RL).symm.trans geometryR08RL) hit)

def boxR08RR : Box := [(14148475504056880,16506554754733027),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(-19037877553598949,-16318180760227671),(8610882487532388,10763603109415485),(-19037877553598949,-16318180760227671),(8610882487532388,12916323731298582),(-8159090380113836,-6799241983428197),(0,4305441243766194)]

def boxR08RRL : Box := [(14148475504056880,16506554754733027),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(-19037877553598949,-16318180760227671),(8610882487532388,10763603109415485),(-19037877553598949,-16318180760227671),(8610882487532388,10763603109415485),(-8159090380113836,-6799241983428197),(0,4305441243766194)]

theorem exactR08RRL : native3View.lookup (270,18413,1,0) = some boxR08RRL := by native_decide

theorem areaR08RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,18413,1,0),boxR08RRL,exactR08RRL,hit⟩

def boxR08RRR : Box := [(14148475504056880,16506554754733027),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(-19037877553598949,-16318180760227671),(8610882487532388,10763603109415485),(-19037877553598949,-16318180760227671),(10763603109415485,12916323731298582),(-8159090380113836,-6799241983428197),(0,4305441243766194)]

def ruleR08RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 1, 4, 7]⟩,.terminal⟩] .done

theorem geometryR08RRR : EfficientHigh.check ruleR08RRR boxR08RRR = true := by decide +kernel

theorem areaR08RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RRR boxR08RRR).symm.trans geometryR08RRR) hit)

theorem areaR08RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08RR 6 hit with left | right
  · exact areaR08RRL p w left
  · exact areaR08RRR p w right

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08R 5 hit with left | right
  · exact areaR08RL p w left
  · exact areaR08RR p w right

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 1 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (270,18413,0,0) = some boxR08 := by native_decide

def boxR09 : Box := [(14148475504056880,16506554754733027),(113187804032455044,127336279536511924),(7074237752028440,10611356628042660),(-19037877553598949,-16318180760227671),(8610882487532388,10763603109415485),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-8159090380113836,-6799241983428197),(0,4305441243766194)]

def boxR09L : Box := [(14148475504056880,16506554754733027),(113187804032455044,120262041784483484),(7074237752028440,10611356628042660),(-19037877553598949,-16318180760227671),(8610882487532388,10763603109415485),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-8159090380113836,-6799241983428197),(0,4305441243766194)]

def boxR09LL : Box := [(14148475504056880,16506554754733027),(113187804032455044,120262041784483484),(7074237752028440,10611356628042660),(-19037877553598949,-16318180760227671),(8610882487532388,10763603109415485),(-16318180760227671,-13598483966856393),(8610882487532388,12916323731298582),(-8159090380113836,-6799241983428197),(0,4305441243766194)]

def ruleR09LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 5, 10, 1, 6, 4, 7, 12]⟩,(.cut 1 5 true (.side 5 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩] (.branch (2,1) .done (.branch (1,1) .done .done))

theorem geometryR09LL : EfficientHigh.check ruleR09LL boxR09LL = true := by decide +kernel

theorem areaR09LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LL boxR09LL).symm.trans geometryR09LL) hit)

def boxR09LR : Box := [(14148475504056880,16506554754733027),(113187804032455044,120262041784483484),(7074237752028440,10611356628042660),(-19037877553598949,-16318180760227671),(8610882487532388,10763603109415485),(-13598483966856393,-10878787173485114),(8610882487532388,12916323731298582),(-8159090380113836,-6799241983428197),(0,4305441243766194)]

def ruleR09LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 5, 1, 6, 4, 12]⟩,(.cut 1 4 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR09LR : EfficientHigh.check ruleR09LR boxR09LR = true := by decide +kernel

theorem areaR09LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LR boxR09LR).symm.trans geometryR09LR) hit)

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09L 5 hit with left | right
  · exact areaR09LL p w left
  · exact areaR09LR p w right

def boxR09R : Box := [(14148475504056880,16506554754733027),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(-19037877553598949,-16318180760227671),(8610882487532388,10763603109415485),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-8159090380113836,-6799241983428197),(0,4305441243766194)]

def boxR09RL : Box := [(14148475504056880,16506554754733027),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(-19037877553598949,-16318180760227671),(8610882487532388,10763603109415485),(-16318180760227671,-13598483966856393),(8610882487532388,12916323731298582),(-8159090380113836,-6799241983428197),(0,4305441243766194)]

def boxR09RLL : Box := [(14148475504056880,16506554754733027),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(-19037877553598949,-16318180760227671),(8610882487532388,10763603109415485),(-16318180760227671,-13598483966856393),(8610882487532388,10763603109415485),(-8159090380113836,-6799241983428197),(0,4305441243766194)]

theorem exactR09RLL : native3View.lookup (270,18413,2,0) = some boxR09RLL := by native_decide

theorem areaR09RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,18413,2,0),boxR09RLL,exactR09RLL,hit⟩

def boxR09RLR : Box := [(14148475504056880,16506554754733027),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(-19037877553598949,-16318180760227671),(8610882487532388,10763603109415485),(-16318180760227671,-13598483966856393),(10763603109415485,12916323731298582),(-8159090380113836,-6799241983428197),(0,4305441243766194)]

def ruleR09RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 1, 6, 4, 7, 12]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR09RLR : EfficientHigh.check ruleR09RLR boxR09RLR = true := by decide +kernel

theorem areaR09RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RLR boxR09RLR).symm.trans geometryR09RLR) hit)

theorem areaR09RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09RL 6 hit with left | right
  · exact areaR09RLL p w left
  · exact areaR09RLR p w right

def boxR09RR : Box := [(14148475504056880,16506554754733027),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(-19037877553598949,-16318180760227671),(8610882487532388,10763603109415485),(-13598483966856393,-10878787173485114),(8610882487532388,12916323731298582),(-8159090380113836,-6799241983428197),(0,4305441243766194)]

def boxR09RRL : Box := [(14148475504056880,16506554754733027),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(-19037877553598949,-16318180760227671),(8610882487532388,10763603109415485),(-13598483966856393,-10878787173485114),(8610882487532388,10763603109415485),(-8159090380113836,-6799241983428197),(0,4305441243766194)]

theorem exactR09RRL : native3View.lookup (270,18413,3,0) = some boxR09RRL := by native_decide

theorem areaR09RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,18413,3,0),boxR09RRL,exactR09RRL,hit⟩

def boxR09RRR : Box := [(14148475504056880,16506554754733027),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(-19037877553598949,-16318180760227671),(8610882487532388,10763603109415485),(-13598483966856393,-10878787173485114),(10763603109415485,12916323731298582),(-8159090380113836,-6799241983428197),(0,4305441243766194)]

def ruleR09RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 1, 6, 4]⟩,.terminal⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR09R 5 hit with left | right
  · exact areaR09RL p w left
  · exact areaR09RR p w right

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 1 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (270,18413,1,0) = some boxR09 := by native_decide

def boxR10 : Box := [(14148475504056880,16506554754733027),(127336279536511924,141484755040568805),(7074237752028440,10611356628042660),(-19037877553598949,-16318180760227671),(8610882487532388,10763603109415485),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-8159090380113836,-6799241983428197),(0,4305441243766194)]

def boxR10L : Box := [(14148475504056880,16506554754733027),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(-19037877553598949,-16318180760227671),(8610882487532388,10763603109415485),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-8159090380113836,-6799241983428197),(0,4305441243766194)]

def boxR10LL : Box := [(14148475504056880,16506554754733027),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(-19037877553598949,-16318180760227671),(8610882487532388,10763603109415485),(-16318180760227671,-13598483966856393),(8610882487532388,12916323731298582),(-8159090380113836,-6799241983428197),(0,4305441243766194)]

def boxR10LLL : Box := [(14148475504056880,16506554754733027),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(-19037877553598949,-16318180760227671),(8610882487532388,10763603109415485),(-16318180760227671,-13598483966856393),(8610882487532388,10763603109415485),(-8159090380113836,-6799241983428197),(0,4305441243766194)]

theorem exactR10LLL : native3View.lookup (270,18413,4,0) = some boxR10LLL := by native_decide

theorem areaR10LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,18413,4,0),boxR10LLL,exactR10LLL,hit⟩

def boxR10LLR : Box := [(14148475504056880,16506554754733027),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(-19037877553598949,-16318180760227671),(8610882487532388,10763603109415485),(-16318180760227671,-13598483966856393),(10763603109415485,12916323731298582),(-8159090380113836,-6799241983428197),(0,4305441243766194)]

def ruleR10LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 1, 6, 4]⟩,.terminal⟩] .done

theorem geometryR10LLR : EfficientHigh.check ruleR10LLR boxR10LLR = true := by decide +kernel

theorem areaR10LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LLR boxR10LLR).symm.trans geometryR10LLR) hit)

theorem areaR10LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10LL 6 hit with left | right
  · exact areaR10LLL p w left
  · exact areaR10LLR p w right

def boxR10LR : Box := [(14148475504056880,16506554754733027),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(-19037877553598949,-16318180760227671),(8610882487532388,10763603109415485),(-13598483966856393,-10878787173485114),(8610882487532388,12916323731298582),(-8159090380113836,-6799241983428197),(0,4305441243766194)]

def ruleR10LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 1, 6, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] (.branch (1,1) .done .done)

theorem geometryR10LR : EfficientHigh.check ruleR10LR boxR10LR = true := by decide +kernel

theorem areaR10LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LR boxR10LR).symm.trans geometryR10LR) hit)

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10L 5 hit with left | right
  · exact areaR10LL p w left
  · exact areaR10LR p w right

def boxR10R : Box := [(14148475504056880,16506554754733027),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(-19037877553598949,-16318180760227671),(8610882487532388,10763603109415485),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-8159090380113836,-6799241983428197),(0,4305441243766194)]

def ruleR10R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 8, 1, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR10R : EfficientHigh.check ruleR10R boxR10R = true := by decide +kernel

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10R boxR10R).symm.trans geometryR10R) hit)

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 1 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (270,18413,2,0) = some boxR10 := by native_decide

def boxR11 : Box := [(14148475504056880,16506554754733027),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(-19037877553598949,-16318180760227671),(8610882487532388,10763603109415485),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(0,4305441243766194)]

def boxR11L : Box := [(14148475504056880,16506554754733027),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(-19037877553598949,-16318180760227671),(8610882487532388,10763603109415485),(-16318180760227671,-13598483966856393),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(0,4305441243766194)]

def boxR11LL : Box := [(14148475504056880,16506554754733027),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(-19037877553598949,-16318180760227671),(8610882487532388,10763603109415485),(-16318180760227671,-13598483966856393),(8610882487532388,10763603109415485),(-6799241983428197,-5439393586742557),(0,4305441243766194)]

def boxR11LLL : Box := [(14148475504056880,16506554754733027),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(-19037877553598949,-16318180760227671),(8610882487532388,10763603109415485),(-16318180760227671,-13598483966856393),(8610882487532388,10763603109415485),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

theorem exactR11LLL : native3View.lookup (270,18416,0,0) = some boxR11LLL := by native_decide

theorem areaR11LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,18416,0,0),boxR11LLL,exactR11LLL,hit⟩

def boxR11LLR : Box := [(14148475504056880,16506554754733027),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(-19037877553598949,-16318180760227671),(8610882487532388,10763603109415485),(-16318180760227671,-13598483966856393),(8610882487532388,10763603109415485),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]

def ruleR11LLR : FullHigh.Rule := .corner [⟨⟨1604481116289024,[9, 2, 1, 4, 7]⟩,.terminal⟩,⟨⟨22690055152235520,[2, 10, 1, 6, 4, 7, 0]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩,⟨⟨1686203773056512,[9, 10, 1, 4, 7]⟩,.terminal⟩,⟨⟨24384918588338688,[9, 2, 5, 1, 4]⟩,.terminal⟩,⟨⟨21691935408008192,[9, 2, 1, 11, 4]⟩,.terminal⟩] (.branch (0,3) (.branch (2,3) .done .done) .done)

theorem geometryR11LLR : EfficientHigh.check ruleR11LLR boxR11LLR = true := by decide +kernel

theorem areaR11LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LLR boxR11LLR).symm.trans geometryR11LLR) hit)

theorem areaR11LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11LL 8 hit with left | right
  · exact areaR11LLL p w left
  · exact areaR11LLR p w right

def boxR11LR : Box := [(14148475504056880,16506554754733027),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(-19037877553598949,-16318180760227671),(8610882487532388,10763603109415485),(-16318180760227671,-13598483966856393),(10763603109415485,12916323731298582),(-6799241983428197,-5439393586742557),(0,4305441243766194)]

def ruleR11LR : FullHigh.Rule := .corner [⟨⟨1604481116289024,[9, 2, 1, 4, 7]⟩,.terminal⟩,⟨⟨22690055152235520,[2, 10, 1, 6, 4, 7, 0]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩,⟨⟨1686203773056512,[9, 10, 1, 4, 7]⟩,.terminal⟩,⟨⟨24384918588338688,[9, 2, 5, 1, 4]⟩,.terminal⟩,⟨⟨21691935408008192,[9, 2, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR11LR : EfficientHigh.check ruleR11LR boxR11LR = true := by decide +kernel

theorem areaR11LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LR boxR11LR).symm.trans geometryR11LR) hit)

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11L 6 hit with left | right
  · exact areaR11LL p w left
  · exact areaR11LR p w right

def boxR11R : Box := [(14148475504056880,16506554754733027),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(-19037877553598949,-16318180760227671),(8610882487532388,10763603109415485),(-13598483966856393,-10878787173485114),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(0,4305441243766194)]

def boxR11RL : Box := [(14148475504056880,16506554754733027),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(-19037877553598949,-16318180760227671),(8610882487532388,10763603109415485),(-13598483966856393,-10878787173485114),(8610882487532388,10763603109415485),(-6799241983428197,-5439393586742557),(0,4305441243766194)]

def boxR11RLL : Box := [(14148475504056880,16506554754733027),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(-19037877553598949,-16318180760227671),(8610882487532388,10763603109415485),(-13598483966856393,-10878787173485114),(8610882487532388,10763603109415485),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

theorem exactR11RLL : native3View.lookup (270,18416,1,0) = some boxR11RLL := by native_decide

theorem areaR11RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,18416,1,0),boxR11RLL,exactR11RLL,hit⟩

def boxR11RLR : Box := [(14148475504056880,16506554754733027),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(-19037877553598949,-16318180760227671),(8610882487532388,10763603109415485),(-13598483966856393,-10878787173485114),(8610882487532388,10763603109415485),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]

theorem exactR11RLR : native3View.lookup (270,18416,2,0) = some boxR11RLR := by native_decide

theorem areaR11RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,18416,2,0),boxR11RLR,exactR11RLR,hit⟩

theorem areaR11RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11RL 8 hit with left | right
  · exact areaR11RLL p w left
  · exact areaR11RLR p w right

def boxR11RR : Box := [(14148475504056880,16506554754733027),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(-19037877553598949,-16318180760227671),(8610882487532388,10763603109415485),(-13598483966856393,-10878787173485114),(10763603109415485,12916323731298582),(-6799241983428197,-5439393586742557),(0,4305441243766194)]

def ruleR11RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 1, 6, 4]⟩,.terminal⟩] .done

theorem geometryR11RR : EfficientHigh.check ruleR11RR boxR11RR = true := by decide +kernel

theorem areaR11RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RR boxR11RR).symm.trans geometryR11RR) hit)

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11R 6 hit with left | right
  · exact areaR11RL p w left
  · exact areaR11RR p w right

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 5 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (270,18416,0,0) = some boxR11 := by native_decide

def boxR12 : Box := [(16506554754733027,18864634005409174),(113187804032455044,127336279536511924),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(8610882487532388,10763603109415485),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR12L : Box := [(16506554754733027,18864634005409174),(113187804032455044,120262041784483484),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(8610882487532388,10763603109415485),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR12LL : Box := [(16506554754733027,18864634005409174),(113187804032455044,120262041784483484),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(8610882487532388,10763603109415485),(-21757574346970227,-19037877553598949),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR12LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 1, 4, 7]⟩,.terminal⟩] .done

theorem geometryR12LL : EfficientHigh.check ruleR12LL boxR12LL = true := by decide +kernel

theorem areaR12LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LL boxR12LL).symm.trans geometryR12LL) hit)

def boxR12LR : Box := [(16506554754733027,18864634005409174),(113187804032455044,120262041784483484),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(8610882487532388,10763603109415485),(-19037877553598949,-16318180760227671),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR12LRL : Box := [(16506554754733027,18864634005409174),(113187804032455044,120262041784483484),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(8610882487532388,10763603109415485),(-19037877553598949,-16318180760227671),(8610882487532388,10763603109415485),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

theorem exactR12LRL : native3View.lookup (270,18420,0,0) = some boxR12LRL := by native_decide

theorem areaR12LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,18420,0,0),boxR12LRL,exactR12LRL,hit⟩

def boxR12LRR : Box := [(16506554754733027,18864634005409174),(113187804032455044,120262041784483484),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(8610882487532388,10763603109415485),(-19037877553598949,-16318180760227671),(10763603109415485,12916323731298582),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR12LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 1, 6, 4, 7]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩] .done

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

def boxR12R : Box := [(16506554754733027,18864634005409174),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(8610882487532388,10763603109415485),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR12RL : Box := [(16506554754733027,18864634005409174),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(8610882487532388,10763603109415485),(-21757574346970227,-19037877553598949),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR12RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 1, 4, 7]⟩,.terminal⟩] .done

theorem geometryR12RL : EfficientHigh.check ruleR12RL boxR12RL = true := by decide +kernel

theorem areaR12RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RL boxR12RL).symm.trans geometryR12RL) hit)

def boxR12RR : Box := [(16506554754733027,18864634005409174),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(8610882487532388,10763603109415485),(-19037877553598949,-16318180760227671),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR12RRL : Box := [(16506554754733027,18864634005409174),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(8610882487532388,10763603109415485),(-19037877553598949,-16318180760227671),(8610882487532388,10763603109415485),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

theorem exactR12RRL : native3View.lookup (270,18420,1,0) = some boxR12RRL := by native_decide

theorem areaR12RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,18420,1,0),boxR12RRL,exactR12RRL,hit⟩

def boxR12RRR : Box := [(16506554754733027,18864634005409174),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(8610882487532388,10763603109415485),(-19037877553598949,-16318180760227671),(10763603109415485,12916323731298582),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR12RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 1, 11, 6, 4, 7]⟩,(.cut 1 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR12RRR : EfficientHigh.check ruleR12RRR boxR12RRR = true := by decide +kernel

theorem areaR12RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RRR boxR12RRR).symm.trans geometryR12RRR) hit)

theorem areaR12RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12RR 6 hit with left | right
  · exact areaR12RRL p w left
  · exact areaR12RRR p w right

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12R 5 hit with left | right
  · exact areaR12RL p w left
  · exact areaR12RR p w right

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 1 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (270,18420,0,0) = some boxR12 := by native_decide

def boxR13 : Box := [(16506554754733027,18864634005409174),(113187804032455044,127336279536511924),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(8610882487532388,10763603109415485),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR13L : Box := [(16506554754733027,18864634005409174),(113187804032455044,120262041784483484),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(8610882487532388,10763603109415485),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR13LL : Box := [(16506554754733027,18864634005409174),(113187804032455044,120262041784483484),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(8610882487532388,10763603109415485),(-16318180760227671,-13598483966856393),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR13LLL : Box := [(16506554754733027,18864634005409174),(113187804032455044,120262041784483484),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(8610882487532388,10763603109415485),(-16318180760227671,-13598483966856393),(8610882487532388,10763603109415485),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

theorem exactR13LLL : native3View.lookup (270,18420,2,0) = some boxR13LLL := by native_decide

theorem areaR13LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,18420,2,0),boxR13LLL,exactR13LLL,hit⟩

def boxR13LLR : Box := [(16506554754733027,18864634005409174),(113187804032455044,120262041784483484),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(8610882487532388,10763603109415485),(-16318180760227671,-13598483966856393),(10763603109415485,12916323731298582),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR13LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 1, 6, 4, 7, 12]⟩,(.cut 2 5 true (.side 6 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (0,1) .done (.branch (2,0) .done (.branch (1,3) (.branch (2,1) .done .done) .done))) .done)

theorem geometryR13LLR : EfficientHigh.check ruleR13LLR boxR13LLR = true := by decide +kernel

theorem areaR13LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LLR boxR13LLR).symm.trans geometryR13LLR) hit)

theorem areaR13LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13LL 6 hit with left | right
  · exact areaR13LLL p w left
  · exact areaR13LLR p w right

def boxR13LR : Box := [(16506554754733027,18864634005409174),(113187804032455044,120262041784483484),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(8610882487532388,10763603109415485),(-13598483966856393,-10878787173485114),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR13LRL : Box := [(16506554754733027,18864634005409174),(113187804032455044,120262041784483484),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(8610882487532388,10763603109415485),(-13598483966856393,-10878787173485114),(8610882487532388,10763603109415485),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR13LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 5, 1, 6, 4, 12]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR13LRL : EfficientHigh.check ruleR13LRL boxR13LRL = true := by decide +kernel

theorem areaR13LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LRL boxR13LRL).symm.trans geometryR13LRL) hit)

def boxR13LRR : Box := [(16506554754733027,18864634005409174),(113187804032455044,120262041784483484),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(8610882487532388,10763603109415485),(-13598483966856393,-10878787173485114),(10763603109415485,12916323731298582),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR13LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 1, 6, 4, 12]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR13LRR : EfficientHigh.check ruleR13LRR boxR13LRR = true := by decide +kernel

theorem areaR13LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LRR boxR13LRR).symm.trans geometryR13LRR) hit)

theorem areaR13LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13LR 6 hit with left | right
  · exact areaR13LRL p w left
  · exact areaR13LRR p w right

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13L 5 hit with left | right
  · exact areaR13LL p w left
  · exact areaR13LR p w right

def boxR13R : Box := [(16506554754733027,18864634005409174),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(8610882487532388,10763603109415485),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR13RL : Box := [(16506554754733027,18864634005409174),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(8610882487532388,10763603109415485),(-16318180760227671,-13598483966856393),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR13RLL : Box := [(16506554754733027,18864634005409174),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(8610882487532388,10763603109415485),(-16318180760227671,-13598483966856393),(8610882487532388,10763603109415485),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

theorem exactR13RLL : native3View.lookup (270,18420,3,0) = some boxR13RLL := by native_decide

theorem areaR13RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,18420,3,0),boxR13RLL,exactR13RLL,hit⟩

def boxR13RLR : Box := [(16506554754733027,18864634005409174),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(8610882487532388,10763603109415485),(-16318180760227671,-13598483966856393),(10763603109415485,12916323731298582),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR13RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 1, 6, 4, 7, 12]⟩,(.cut 2 5 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR13RLR : EfficientHigh.check ruleR13RLR boxR13RLR = true := by decide +kernel

theorem areaR13RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RLR boxR13RLR).symm.trans geometryR13RLR) hit)

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13RL 6 hit with left | right
  · exact areaR13RLL p w left
  · exact areaR13RLR p w right

def boxR13RR : Box := [(16506554754733027,18864634005409174),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(8610882487532388,10763603109415485),(-13598483966856393,-10878787173485114),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR13RRL : Box := [(16506554754733027,18864634005409174),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(8610882487532388,10763603109415485),(-13598483966856393,-10878787173485114),(8610882487532388,10763603109415485),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

theorem exactR13RRL : native3View.lookup (270,18420,4,0) = some boxR13RRL := by native_decide

theorem areaR13RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,18420,4,0),boxR13RRL,exactR13RRL,hit⟩

def boxR13RRR : Box := [(16506554754733027,18864634005409174),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(8610882487532388,10763603109415485),(-13598483966856393,-10878787173485114),(10763603109415485,12916323731298582),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR13RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 1, 6, 4, 12]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR13RRR : EfficientHigh.check ruleR13RRR boxR13RRR = true := by decide +kernel

theorem areaR13RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RRR boxR13RRR).symm.trans geometryR13RRR) hit)

theorem areaR13RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13RR 6 hit with left | right
  · exact areaR13RRL p w left
  · exact areaR13RRR p w right

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13R 5 hit with left | right
  · exact areaR13RL p w left
  · exact areaR13RR p w right

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 1 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (270,18420,1,0) = some boxR13 := by native_decide

def boxR14 : Box := [(16506554754733027,18864634005409174),(127336279536511924,141484755040568805),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(8610882487532388,10763603109415485),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR14L : Box := [(16506554754733027,18864634005409174),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(8610882487532388,10763603109415485),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR14LL : Box := [(16506554754733027,18864634005409174),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(8610882487532388,10763603109415485),(-16318180760227671,-13598483966856393),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR14LLL : Box := [(16506554754733027,18864634005409174),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(8610882487532388,10763603109415485),(-16318180760227671,-13598483966856393),(8610882487532388,10763603109415485),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

theorem exactR14LLL : native3View.lookup (270,18420,5,0) = some boxR14LLL := by native_decide

theorem areaR14LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,18420,5,0),boxR14LLL,exactR14LLL,hit⟩

def boxR14LLR : Box := [(16506554754733027,18864634005409174),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(8610882487532388,10763603109415485),(-16318180760227671,-13598483966856393),(10763603109415485,12916323731298582),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR14LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 1, 6, 4, 7]⟩,(.cut 2 5 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR14LLR : EfficientHigh.check ruleR14LLR boxR14LLR = true := by decide +kernel

theorem areaR14LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LLR boxR14LLR).symm.trans geometryR14LLR) hit)

theorem areaR14LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14LL 6 hit with left | right
  · exact areaR14LLL p w left
  · exact areaR14LLR p w right

def boxR14LR : Box := [(16506554754733027,18864634005409174),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(8610882487532388,10763603109415485),(-13598483966856393,-10878787173485114),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR14LRL : Box := [(16506554754733027,18864634005409174),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(8610882487532388,10763603109415485),(-13598483966856393,-10878787173485114),(8610882487532388,10763603109415485),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

theorem exactR14LRL : native3View.lookup (270,18420,6,0) = some boxR14LRL := by native_decide

theorem areaR14LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,18420,6,0),boxR14LRL,exactR14LRL,hit⟩

def boxR14LRR : Box := [(16506554754733027,18864634005409174),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(8610882487532388,10763603109415485),(-13598483966856393,-10878787173485114),(10763603109415485,12916323731298582),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR14LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 1, 6, 4, 12]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩] .done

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

def boxR14R : Box := [(16506554754733027,18864634005409174),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(8610882487532388,10763603109415485),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR14R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 1, 6, 4, 7, 12]⟩,(.cut 2 5 true (.side 6 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (0,1) .done (.branch (2,0) .done (.branch (2,1) .done .done))) .done)

theorem geometryR14R : EfficientHigh.check ruleR14R boxR14R = true := by decide +kernel

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14R boxR14R).symm.trans geometryR14R) hit)

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 1 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (270,18420,2,0) = some boxR14 := by native_decide

def boxR15 : Box := [(16506554754733027,18864634005409174),(113187804032455044,127336279536511924),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(10763603109415485,12916323731298582),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR15L : Box := [(16506554754733027,18864634005409174),(113187804032455044,120262041784483484),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(10763603109415485,12916323731298582),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR15LL : Box := [(16506554754733027,18864634005409174),(113187804032455044,120262041784483484),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(10763603109415485,12916323731298582),(-21757574346970227,-19037877553598949),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR15LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 1, 4, 7]⟩,.terminal⟩] .done

theorem geometryR15LL : EfficientHigh.check ruleR15LL boxR15LL = true := by decide +kernel

theorem areaR15LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LL boxR15LL).symm.trans geometryR15LL) hit)

def boxR15LR : Box := [(16506554754733027,18864634005409174),(113187804032455044,120262041784483484),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(10763603109415485,12916323731298582),(-19037877553598949,-16318180760227671),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR15LRL : Box := [(16506554754733027,18864634005409174),(113187804032455044,120262041784483484),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(10763603109415485,12916323731298582),(-19037877553598949,-16318180760227671),(8610882487532388,10763603109415485),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

theorem exactR15LRL : native3View.lookup (270,18429,0,0) = some boxR15LRL := by native_decide

theorem areaR15LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,18429,0,0),boxR15LRL,exactR15LRL,hit⟩

def boxR15LRR : Box := [(16506554754733027,18864634005409174),(113187804032455044,120262041784483484),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(10763603109415485,12916323731298582),(-19037877553598949,-16318180760227671),(10763603109415485,12916323731298582),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

theorem exactR15LRR : native3View.lookup (270,18429,1,0) = some boxR15LRR := by native_decide

theorem areaR15LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,18429,1,0),boxR15LRR,exactR15LRR,hit⟩

theorem areaR15LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15LR 6 hit with left | right
  · exact areaR15LRL p w left
  · exact areaR15LRR p w right

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15L 5 hit with left | right
  · exact areaR15LL p w left
  · exact areaR15LR p w right

def boxR15R : Box := [(16506554754733027,18864634005409174),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(10763603109415485,12916323731298582),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR15RL : Box := [(16506554754733027,18864634005409174),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(10763603109415485,12916323731298582),(-21757574346970227,-19037877553598949),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR15RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 1, 4, 7]⟩,.terminal⟩] .done

theorem geometryR15RL : EfficientHigh.check ruleR15RL boxR15RL = true := by decide +kernel

theorem areaR15RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RL boxR15RL).symm.trans geometryR15RL) hit)

def boxR15RR : Box := [(16506554754733027,18864634005409174),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(10763603109415485,12916323731298582),(-19037877553598949,-16318180760227671),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR15RRL : Box := [(16506554754733027,18864634005409174),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(10763603109415485,12916323731298582),(-19037877553598949,-16318180760227671),(8610882487532388,10763603109415485),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

theorem exactR15RRL : native3View.lookup (270,18429,2,0) = some boxR15RRL := by native_decide

theorem areaR15RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,18429,2,0),boxR15RRL,exactR15RRL,hit⟩

def boxR15RRR : Box := [(16506554754733027,18864634005409174),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(10763603109415485,12916323731298582),(-19037877553598949,-16318180760227671),(10763603109415485,12916323731298582),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

theorem exactR15RRR : native3View.lookup (270,18429,3,0) = some boxR15RRR := by native_decide

theorem areaR15RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,18429,3,0),boxR15RRR,exactR15RRR,hit⟩

theorem areaR15RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15RR 6 hit with left | right
  · exact areaR15RRL p w left
  · exact areaR15RRR p w right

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

theorem source_R15 : hybridView.lookup (270,18429,0,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0270B205
