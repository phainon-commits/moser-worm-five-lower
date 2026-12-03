import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0625B211
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(68384298269608258,70742377520284405),(311266461089251372,325414936593308252),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(-6458161865649292,-4305441243766195),(10878787173485113,16318180760227669),(-12916323731298583,-8610882487532389),(6799241983428195,8159090380113834),(-2152720621883098,0)]

def boxR00L : Box := [(68384298269608258,70742377520284405),(311266461089251372,318340698841279812),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(-6458161865649292,-4305441243766195),(10878787173485113,16318180760227669),(-12916323731298583,-8610882487532389),(6799241983428195,8159090380113834),(-2152720621883098,0)]

def boxR00LL : Box := [(68384298269608258,70742377520284405),(311266461089251372,318340698841279812),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(-6458161865649292,-4305441243766195),(10878787173485113,13598483966856391),(-12916323731298583,-8610882487532389),(6799241983428195,8159090380113834),(-2152720621883098,0)]

def boxR00LLL : Box := [(68384298269608258,70742377520284405),(311266461089251372,318340698841279812),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(-6458161865649292,-4305441243766195),(10878787173485113,13598483966856391),(-12916323731298583,-10763603109415486),(6799241983428195,8159090380113834),(-2152720621883098,0)]

theorem exactR00LLL : native3View.lookup (625,10877,0,0) = some boxR00LLL := by native_decide

theorem areaR00LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,10877,0,0),boxR00LLL,exactR00LLL,hit⟩

def boxR00LLR : Box := [(68384298269608258,70742377520284405),(311266461089251372,318340698841279812),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(-6458161865649292,-4305441243766195),(10878787173485113,13598483966856391),(-10763603109415486,-8610882487532389),(6799241983428195,8159090380113834),(-2152720621883098,0)]

def ruleR00LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 10, 11, 5]⟩,.terminal⟩] .done

theorem geometryR00LLR : EfficientHigh.check ruleR00LLR boxR00LLR = true := by decide +kernel

theorem areaR00LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LLR boxR00LLR).symm.trans geometryR00LLR) hit)

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LL 6 hit with left | right
  · exact areaR00LLL p w left
  · exact areaR00LLR p w right

def boxR00LR : Box := [(68384298269608258,70742377520284405),(311266461089251372,318340698841279812),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(-6458161865649292,-4305441243766195),(13598483966856391,16318180760227669),(-12916323731298583,-8610882487532389),(6799241983428195,8159090380113834),(-2152720621883098,0)]

def boxR00LRL : Box := [(68384298269608258,70742377520284405),(311266461089251372,318340698841279812),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(-6458161865649292,-4305441243766195),(13598483966856391,16318180760227669),(-12916323731298583,-10763603109415486),(6799241983428195,8159090380113834),(-2152720621883098,0)]

theorem exactR00LRL : native3View.lookup (625,10877,1,0) = some boxR00LRL := by native_decide

theorem areaR00LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,10877,1,0),boxR00LRL,exactR00LRL,hit⟩

def boxR00LRR : Box := [(68384298269608258,70742377520284405),(311266461089251372,318340698841279812),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(-6458161865649292,-4305441243766195),(13598483966856391,16318180760227669),(-10763603109415486,-8610882487532389),(6799241983428195,8159090380113834),(-2152720621883098,0)]

def ruleR00LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 11, 3, 5]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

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

def boxR00R : Box := [(68384298269608258,70742377520284405),(318340698841279812,325414936593308252),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(-6458161865649292,-4305441243766195),(10878787173485113,16318180760227669),(-12916323731298583,-8610882487532389),(6799241983428195,8159090380113834),(-2152720621883098,0)]

def boxR00RL : Box := [(68384298269608258,70742377520284405),(318340698841279812,325414936593308252),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(-6458161865649292,-4305441243766195),(10878787173485113,13598483966856391),(-12916323731298583,-8610882487532389),(6799241983428195,8159090380113834),(-2152720621883098,0)]

def boxR00RLL : Box := [(68384298269608258,70742377520284405),(318340698841279812,325414936593308252),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(-6458161865649292,-4305441243766195),(10878787173485113,13598483966856391),(-12916323731298583,-10763603109415486),(6799241983428195,8159090380113834),(-2152720621883098,0)]

theorem exactR00RLL : native3View.lookup (625,10877,2,0) = some boxR00RLL := by native_decide

theorem areaR00RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,10877,2,0),boxR00RLL,exactR00RLL,hit⟩

def boxR00RLR : Box := [(68384298269608258,70742377520284405),(318340698841279812,325414936593308252),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(-6458161865649292,-4305441243766195),(10878787173485113,13598483966856391),(-10763603109415486,-8610882487532389),(6799241983428195,8159090380113834),(-2152720621883098,0)]

def ruleR00RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 11, 3, 5]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR00RLR : EfficientHigh.check ruleR00RLR boxR00RLR = true := by decide +kernel

theorem areaR00RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RLR boxR00RLR).symm.trans geometryR00RLR) hit)

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00RL 6 hit with left | right
  · exact areaR00RLL p w left
  · exact areaR00RLR p w right

def boxR00RR : Box := [(68384298269608258,70742377520284405),(318340698841279812,325414936593308252),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(-6458161865649292,-4305441243766195),(13598483966856391,16318180760227669),(-12916323731298583,-8610882487532389),(6799241983428195,8159090380113834),(-2152720621883098,0)]

def boxR00RRL : Box := [(68384298269608258,70742377520284405),(318340698841279812,325414936593308252),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(-6458161865649292,-4305441243766195),(13598483966856391,16318180760227669),(-12916323731298583,-10763603109415486),(6799241983428195,8159090380113834),(-2152720621883098,0)]

theorem exactR00RRL : native3View.lookup (625,10877,3,0) = some boxR00RRL := by native_decide

theorem areaR00RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,10877,3,0),boxR00RRL,exactR00RRL,hit⟩

def boxR00RRR : Box := [(68384298269608258,70742377520284405),(318340698841279812,325414936593308252),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(-6458161865649292,-4305441243766195),(13598483966856391,16318180760227669),(-10763603109415486,-8610882487532389),(6799241983428195,8159090380113834),(-2152720621883098,0)]

def ruleR00RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 3, 5, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR00RRR : EfficientHigh.check ruleR00RRR boxR00RRR = true := by decide +kernel

theorem areaR00RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RRR boxR00RRR).symm.trans geometryR00RRR) hit)

theorem areaR00RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00RR 6 hit with left | right
  · exact areaR00RRL p w left
  · exact areaR00RRR p w right

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00R 5 hit with left | right
  · exact areaR00RL p w left
  · exact areaR00RR p w right

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 1 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (625,10877,0,0) = some boxR00 := by native_decide

def boxR01 : Box := [(68384298269608258,70742377520284405),(325414936593308252,339563412097365133),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(-6458161865649292,-4305441243766195),(10878787173485113,16318180760227669),(-12916323731298583,-8610882487532389),(6799241983428195,8159090380113834),(-2152720621883098,0)]

def boxR01L : Box := [(68384298269608258,70742377520284405),(325414936593308252,332489174345336692),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(-6458161865649292,-4305441243766195),(10878787173485113,16318180760227669),(-12916323731298583,-8610882487532389),(6799241983428195,8159090380113834),(-2152720621883098,0)]

def boxR01LL : Box := [(68384298269608258,70742377520284405),(325414936593308252,332489174345336692),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(-6458161865649292,-4305441243766195),(10878787173485113,13598483966856391),(-12916323731298583,-8610882487532389),(6799241983428195,8159090380113834),(-2152720621883098,0)]

def boxR01LLL : Box := [(68384298269608258,70742377520284405),(325414936593308252,332489174345336692),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(-6458161865649292,-4305441243766195),(10878787173485113,13598483966856391),(-12916323731298583,-10763603109415486),(6799241983428195,8159090380113834),(-2152720621883098,0)]

def ruleR01LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 11, 3, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR01LLL : EfficientHigh.check ruleR01LLL boxR01LLL = true := by decide +kernel

theorem areaR01LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LLL boxR01LLL).symm.trans geometryR01LLL) hit)

def boxR01LLR : Box := [(68384298269608258,70742377520284405),(325414936593308252,332489174345336692),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(-6458161865649292,-4305441243766195),(10878787173485113,13598483966856391),(-10763603109415486,-8610882487532389),(6799241983428195,8159090380113834),(-2152720621883098,0)]

theorem exactR01LLR : native3View.lookup (625,10877,4,0) = some boxR01LLR := by native_decide

theorem areaR01LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,10877,4,0),boxR01LLR,exactR01LLR,hit⟩

theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01LL 6 hit with left | right
  · exact areaR01LLL p w left
  · exact areaR01LLR p w right

def boxR01LR : Box := [(68384298269608258,70742377520284405),(325414936593308252,332489174345336692),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(-6458161865649292,-4305441243766195),(13598483966856391,16318180760227669),(-12916323731298583,-8610882487532389),(6799241983428195,8159090380113834),(-2152720621883098,0)]

def boxR01LRL : Box := [(68384298269608258,70742377520284405),(325414936593308252,332489174345336692),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(-6458161865649292,-4305441243766195),(13598483966856391,16318180760227669),(-12916323731298583,-10763603109415486),(6799241983428195,8159090380113834),(-2152720621883098,0)]

def ruleR01LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 11, 3, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR01LRL : EfficientHigh.check ruleR01LRL boxR01LRL = true := by decide +kernel

theorem areaR01LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LRL boxR01LRL).symm.trans geometryR01LRL) hit)

def boxR01LRR : Box := [(68384298269608258,70742377520284405),(325414936593308252,332489174345336692),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(-6458161865649292,-4305441243766195),(13598483966856391,16318180760227669),(-10763603109415486,-8610882487532389),(6799241983428195,8159090380113834),(-2152720621883098,0)]

theorem exactR01LRR : native3View.lookup (625,10877,5,0) = some boxR01LRR := by native_decide

theorem areaR01LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,10877,5,0),boxR01LRR,exactR01LRR,hit⟩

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

def boxR01R : Box := [(68384298269608258,70742377520284405),(332489174345336692,339563412097365133),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(-6458161865649292,-4305441243766195),(10878787173485113,16318180760227669),(-12916323731298583,-8610882487532389),(6799241983428195,8159090380113834),(-2152720621883098,0)]

def boxR01RL : Box := [(68384298269608258,70742377520284405),(332489174345336692,339563412097365133),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(-6458161865649292,-4305441243766195),(10878787173485113,13598483966856391),(-12916323731298583,-8610882487532389),(6799241983428195,8159090380113834),(-2152720621883098,0)]

def boxR01RLL : Box := [(68384298269608258,70742377520284405),(332489174345336692,339563412097365133),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(-6458161865649292,-4305441243766195),(10878787173485113,13598483966856391),(-12916323731298583,-10763603109415486),(6799241983428195,8159090380113834),(-2152720621883098,0)]

def ruleR01RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 11, 3, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR01RLL : EfficientHigh.check ruleR01RLL boxR01RLL = true := by decide +kernel

theorem areaR01RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RLL boxR01RLL).symm.trans geometryR01RLL) hit)

def boxR01RLR : Box := [(68384298269608258,70742377520284405),(332489174345336692,339563412097365133),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(-6458161865649292,-4305441243766195),(10878787173485113,13598483966856391),(-10763603109415486,-8610882487532389),(6799241983428195,8159090380113834),(-2152720621883098,0)]

theorem exactR01RLR : native3View.lookup (625,10877,6,0) = some boxR01RLR := by native_decide

theorem areaR01RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,10877,6,0),boxR01RLR,exactR01RLR,hit⟩

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RL 6 hit with left | right
  · exact areaR01RLL p w left
  · exact areaR01RLR p w right

def boxR01RR : Box := [(68384298269608258,70742377520284405),(332489174345336692,339563412097365133),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(-6458161865649292,-4305441243766195),(13598483966856391,16318180760227669),(-12916323731298583,-8610882487532389),(6799241983428195,8159090380113834),(-2152720621883098,0)]

def ruleR01RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 11, 3, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] (.branch (0,1) (.branch (1,1) .done .done) .done)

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

theorem source_R01 : hybridView.lookup (625,10877,1,0) = some boxR01 := by native_decide

def boxR02 : Box := [(66026219018932111,70742377520284405),(325414936593308252,339563412097365133),(7074237752028440,10611356628042660),(19037877553598947,20397725950284586),(-6458161865649292,-4305441243766195),(10878787173485113,16318180760227669),(-17221764975064777,-8610882487532389),(5439393586742556,8159090380113834),(-2152720621883098,0)]

def boxR02L : Box := [(66026219018932111,70742377520284405),(325414936593308252,339563412097365133),(7074237752028440,10611356628042660),(19037877553598947,20397725950284586),(-6458161865649292,-4305441243766195),(10878787173485113,16318180760227669),(-17221764975064777,-12916323731298583),(5439393586742556,8159090380113834),(-2152720621883098,0)]

def ruleR02L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 7, 3, 4]⟩,.terminal⟩] .done

theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := by decide +kernel

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit)

def boxR02R : Box := [(66026219018932111,70742377520284405),(325414936593308252,339563412097365133),(7074237752028440,10611356628042660),(19037877553598947,20397725950284586),(-6458161865649292,-4305441243766195),(10878787173485113,16318180760227669),(-12916323731298583,-8610882487532389),(5439393586742556,8159090380113834),(-2152720621883098,0)]

def boxR02RL : Box := [(66026219018932111,70742377520284405),(325414936593308252,332489174345336692),(7074237752028440,10611356628042660),(19037877553598947,20397725950284586),(-6458161865649292,-4305441243766195),(10878787173485113,16318180760227669),(-12916323731298583,-8610882487532389),(5439393586742556,8159090380113834),(-2152720621883098,0)]

def ruleR02RL : FullHigh.Rule := .corner [⟨⟨36028797018963712,[0, 2, 7, 3, 4]⟩,.terminal⟩,⟨⟨36028797018964224,[0, 6, 2, 3, 5]⟩,.terminal⟩] .done

theorem geometryR02RL : EfficientHigh.check ruleR02RL boxR02RL = true := by decide +kernel

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RL boxR02RL).symm.trans geometryR02RL) hit)

def boxR02RR : Box := [(66026219018932111,70742377520284405),(332489174345336692,339563412097365133),(7074237752028440,10611356628042660),(19037877553598947,20397725950284586),(-6458161865649292,-4305441243766195),(10878787173485113,16318180760227669),(-12916323731298583,-8610882487532389),(5439393586742556,8159090380113834),(-2152720621883098,0)]

def boxR02RRL : Box := [(66026219018932111,70742377520284405),(332489174345336692,339563412097365133),(7074237752028440,10611356628042660),(19037877553598947,20397725950284586),(-6458161865649292,-4305441243766195),(10878787173485113,13598483966856391),(-12916323731298583,-8610882487532389),(5439393586742556,8159090380113834),(-2152720621883098,0)]

theorem exactR02RRL : native3View.lookup (625,10880,2,0) = some boxR02RRL := by native_decide

theorem areaR02RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,10880,2,0),boxR02RRL,exactR02RRL,hit⟩

def boxR02RRR : Box := [(66026219018932111,70742377520284405),(332489174345336692,339563412097365133),(7074237752028440,10611356628042660),(19037877553598947,20397725950284586),(-6458161865649292,-4305441243766195),(13598483966856391,16318180760227669),(-12916323731298583,-8610882487532389),(5439393586742556,8159090380113834),(-2152720621883098,0)]

theorem exactR02RRR : native3View.lookup (625,10880,3,0) = some boxR02RRR := by native_decide

theorem areaR02RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,10880,3,0),boxR02RRR,exactR02RRR,hit⟩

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
  rcases closedChildren_cover (nativeCoord p) boxR02 6 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (625,10880,2,0) = some boxR02 := by native_decide

def boxR03 : Box := [(66026219018932111,70742377520284405),(325414936593308252,339563412097365133),(7074237752028440,10611356628042660),(19037877553598947,20397725950284586),(-6458161865649292,-4305441243766195),(10878787173485113,16318180760227669),(-8610882487532389,0),(5439393586742556,8159090380113834),(-2152720621883098,0)]

def boxR03L : Box := [(66026219018932111,70742377520284405),(325414936593308252,339563412097365133),(7074237752028440,10611356628042660),(19037877553598947,20397725950284586),(-6458161865649292,-4305441243766195),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(5439393586742556,8159090380113834),(-2152720621883098,0)]

def boxR03LL : Box := [(66026219018932111,70742377520284405),(325414936593308252,332489174345336692),(7074237752028440,10611356628042660),(19037877553598947,20397725950284586),(-6458161865649292,-4305441243766195),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(5439393586742556,8159090380113834),(-2152720621883098,0)]

def ruleR03LL : FullHigh.Rule := .corner [⟨⟨36028797018963712,[0, 2, 7, 3, 4]⟩,.terminal⟩,⟨⟨36028797018964224,[0, 6, 2, 3, 5]⟩,.terminal⟩] .done

theorem geometryR03LL : EfficientHigh.check ruleR03LL boxR03LL = true := by decide +kernel

theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LL boxR03LL).symm.trans geometryR03LL) hit)

def boxR03LR : Box := [(66026219018932111,70742377520284405),(332489174345336692,339563412097365133),(7074237752028440,10611356628042660),(19037877553598947,20397725950284586),(-6458161865649292,-4305441243766195),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(5439393586742556,8159090380113834),(-2152720621883098,0)]

def boxR03LRL : Box := [(66026219018932111,70742377520284405),(332489174345336692,339563412097365133),(7074237752028440,10611356628042660),(19037877553598947,20397725950284586),(-6458161865649292,-4305441243766195),(10878787173485113,13598483966856391),(-8610882487532389,-4305441243766195),(5439393586742556,8159090380113834),(-2152720621883098,0)]

theorem exactR03LRL : native3View.lookup (625,10880,4,0) = some boxR03LRL := by native_decide

theorem areaR03LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,10880,4,0),boxR03LRL,exactR03LRL,hit⟩

def boxR03LRR : Box := [(66026219018932111,70742377520284405),(332489174345336692,339563412097365133),(7074237752028440,10611356628042660),(19037877553598947,20397725950284586),(-6458161865649292,-4305441243766195),(13598483966856391,16318180760227669),(-8610882487532389,-4305441243766195),(5439393586742556,8159090380113834),(-2152720621883098,0)]

theorem exactR03LRR : native3View.lookup (625,10880,5,0) = some boxR03LRR := by native_decide

theorem areaR03LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,10880,5,0),boxR03LRR,exactR03LRR,hit⟩

theorem areaR03LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03LR 5 hit with left | right
  · exact areaR03LRL p w left
  · exact areaR03LRR p w right

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03L 1 hit with left | right
  · exact areaR03LL p w left
  · exact areaR03LR p w right

def boxR03R : Box := [(66026219018932111,70742377520284405),(325414936593308252,339563412097365133),(7074237752028440,10611356628042660),(19037877553598947,20397725950284586),(-6458161865649292,-4305441243766195),(10878787173485113,16318180760227669),(-4305441243766195,0),(5439393586742556,8159090380113834),(-2152720621883098,0)]

def ruleR03R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 3, 8, 5]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR03R : EfficientHigh.check ruleR03R boxR03R = true := by decide +kernel

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03R boxR03R).symm.trans geometryR03R) hit)

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 6 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (625,10880,3,0) = some boxR03 := by native_decide

def boxR04 : Box := [(68384298269608258,70742377520284405),(311266461089251372,318340698841279812),(12379916066049770,14148475504056880),(16318180760227669,17678029156913308),(-5381801554707744,-4305441243766195),(5439393586742556,10878787173485113),(-12916323731298583,-8610882487532389),(5439393586742556,6799241983428195),(-1076360310941549,0)]

def boxR04L : Box := [(68384298269608258,70742377520284405),(311266461089251372,318340698841279812),(12379916066049770,14148475504056880),(16318180760227669,17678029156913308),(-5381801554707744,-4305441243766195),(5439393586742556,8159090380113834),(-12916323731298583,-8610882487532389),(5439393586742556,6799241983428195),(-1076360310941549,0)]

def boxR04LL : Box := [(68384298269608258,70742377520284405),(311266461089251372,318340698841279812),(12379916066049770,14148475504056880),(16318180760227669,17678029156913308),(-5381801554707744,-4305441243766195),(5439393586742556,8159090380113834),(-12916323731298583,-10763603109415486),(5439393586742556,6799241983428195),(-1076360310941549,0)]

def ruleR04LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 7, 2, 10, 1, 11, 4]⟩,(.rotate 7 .terminal)⟩] .done

theorem geometryR04LL : EfficientHigh.check ruleR04LL boxR04LL = true := by decide +kernel

theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LL boxR04LL).symm.trans geometryR04LL) hit)

def boxR04LR : Box := [(68384298269608258,70742377520284405),(311266461089251372,318340698841279812),(12379916066049770,14148475504056880),(16318180760227669,17678029156913308),(-5381801554707744,-4305441243766195),(5439393586742556,8159090380113834),(-10763603109415486,-8610882487532389),(5439393586742556,6799241983428195),(-1076360310941549,0)]

def ruleR04LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 7, 2, 10, 1, 11, 5]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 7 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR04LR : EfficientHigh.check ruleR04LR boxR04LR = true := by decide +kernel

theorem areaR04LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LR boxR04LR).symm.trans geometryR04LR) hit)

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04L 6 hit with left | right
  · exact areaR04LL p w left
  · exact areaR04LR p w right

def boxR04R : Box := [(68384298269608258,70742377520284405),(311266461089251372,318340698841279812),(12379916066049770,14148475504056880),(16318180760227669,17678029156913308),(-5381801554707744,-4305441243766195),(8159090380113834,10878787173485113),(-12916323731298583,-8610882487532389),(5439393586742556,6799241983428195),(-1076360310941549,0)]

def boxR04RL : Box := [(68384298269608258,70742377520284405),(311266461089251372,318340698841279812),(12379916066049770,14148475504056880),(16318180760227669,17678029156913308),(-5381801554707744,-4305441243766195),(8159090380113834,10878787173485113),(-12916323731298583,-10763603109415486),(5439393586742556,6799241983428195),(-1076360310941549,0)]

def ruleR04RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 7, 1, 11, 4]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR04RL : EfficientHigh.check ruleR04RL boxR04RL = true := by decide +kernel

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RL boxR04RL).symm.trans geometryR04RL) hit)

def boxR04RR : Box := [(68384298269608258,70742377520284405),(311266461089251372,318340698841279812),(12379916066049770,14148475504056880),(16318180760227669,17678029156913308),(-5381801554707744,-4305441243766195),(8159090380113834,10878787173485113),(-10763603109415486,-8610882487532389),(5439393586742556,6799241983428195),(-1076360310941549,0)]

def ruleR04RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 10, 11, 5]⟩,.terminal⟩] .done

theorem geometryR04RR : EfficientHigh.check ruleR04RR boxR04RR = true := by decide +kernel

theorem areaR04RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RR boxR04RR).symm.trans geometryR04RR) hit)

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04R 6 hit with left | right
  · exact areaR04RL p w left
  · exact areaR04RR p w right

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 5 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (625,10897,0,0) = some boxR04 := by native_decide

def boxR05 : Box := [(68384298269608258,70742377520284405),(318340698841279812,325414936593308252),(12379916066049770,14148475504056880),(16318180760227669,17678029156913308),(-5381801554707744,-4305441243766195),(5439393586742556,10878787173485113),(-12916323731298583,-8610882487532389),(5439393586742556,6799241983428195),(-1076360310941549,0)]

def boxR05L : Box := [(68384298269608258,70742377520284405),(318340698841279812,325414936593308252),(12379916066049770,14148475504056880),(16318180760227669,17678029156913308),(-5381801554707744,-4305441243766195),(5439393586742556,8159090380113834),(-12916323731298583,-8610882487532389),(5439393586742556,6799241983428195),(-1076360310941549,0)]

def ruleR05L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 11, 4]⟩,(.rotate 6 .terminal)⟩] (.branch (1,1) .done .done)

theorem geometryR05L : EfficientHigh.check ruleR05L boxR05L = true := by decide +kernel

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05L boxR05L).symm.trans geometryR05L) hit)

def boxR05R : Box := [(68384298269608258,70742377520284405),(318340698841279812,325414936593308252),(12379916066049770,14148475504056880),(16318180760227669,17678029156913308),(-5381801554707744,-4305441243766195),(8159090380113834,10878787173485113),(-12916323731298583,-8610882487532389),(5439393586742556,6799241983428195),(-1076360310941549,0)]

def boxR05RL : Box := [(68384298269608258,70742377520284405),(318340698841279812,325414936593308252),(12379916066049770,14148475504056880),(16318180760227669,17678029156913308),(-5381801554707744,-4305441243766195),(8159090380113834,10878787173485113),(-12916323731298583,-10763603109415486),(5439393586742556,6799241983428195),(-1076360310941549,0)]

def ruleR05RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 7, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR05RL : EfficientHigh.check ruleR05RL boxR05RL = true := by decide +kernel

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RL boxR05RL).symm.trans geometryR05RL) hit)

def boxR05RR : Box := [(68384298269608258,70742377520284405),(318340698841279812,325414936593308252),(12379916066049770,14148475504056880),(16318180760227669,17678029156913308),(-5381801554707744,-4305441243766195),(8159090380113834,10878787173485113),(-10763603109415486,-8610882487532389),(5439393586742556,6799241983428195),(-1076360310941549,0)]

def boxR05RRL : Box := [(68384298269608258,70742377520284405),(318340698841279812,321877817717294032),(12379916066049770,14148475504056880),(16318180760227669,17678029156913308),(-5381801554707744,-4305441243766195),(8159090380113834,10878787173485113),(-10763603109415486,-8610882487532389),(5439393586742556,6799241983428195),(-1076360310941549,0)]

def ruleR05RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 11, 5]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR05RRL : EfficientHigh.check ruleR05RRL boxR05RRL = true := by decide +kernel

theorem areaR05RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RRL boxR05RRL).symm.trans geometryR05RRL) hit)

def boxR05RRR : Box := [(68384298269608258,70742377520284405),(321877817717294032,325414936593308252),(12379916066049770,14148475504056880),(16318180760227669,17678029156913308),(-5381801554707744,-4305441243766195),(8159090380113834,10878787173485113),(-10763603109415486,-8610882487532389),(5439393586742556,6799241983428195),(-1076360310941549,0)]

theorem exactR05RRR : native3View.lookup (625,10897,0,0) = some boxR05RRR := by native_decide

theorem areaR05RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,10897,0,0),boxR05RRR,exactR05RRR,hit⟩

theorem areaR05RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05RR 1 hit with left | right
  · exact areaR05RRL p w left
  · exact areaR05RRR p w right

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05R 6 hit with left | right
  · exact areaR05RL p w left
  · exact areaR05RR p w right

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 5 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (625,10897,1,0) = some boxR05 := by native_decide

def boxR06 : Box := [(66026219018932111,70742377520284405),(311266461089251372,325414936593308252),(10611356628042660,14148475504056880),(19037877553598947,20397725950284586),(-6458161865649292,-4305441243766195),(10878787173485113,16318180760227669),(-17221764975064777,-8610882487532389),(6799241983428195,8159090380113834),(-2152720621883098,0)]

def boxR06L : Box := [(66026219018932111,70742377520284405),(311266461089251372,325414936593308252),(10611356628042660,14148475504056880),(19037877553598947,20397725950284586),(-6458161865649292,-4305441243766195),(10878787173485113,16318180760227669),(-17221764975064777,-12916323731298583),(6799241983428195,8159090380113834),(-2152720621883098,0)]

def ruleR06L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 7, 8, 3, 11, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR06L : EfficientHigh.check ruleR06L boxR06L = true := by decide +kernel

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06L boxR06L).symm.trans geometryR06L) hit)

def boxR06R : Box := [(66026219018932111,70742377520284405),(311266461089251372,325414936593308252),(10611356628042660,14148475504056880),(19037877553598947,20397725950284586),(-6458161865649292,-4305441243766195),(10878787173485113,16318180760227669),(-12916323731298583,-8610882487532389),(6799241983428195,8159090380113834),(-2152720621883098,0)]

def boxR06RL : Box := [(66026219018932111,70742377520284405),(311266461089251372,318340698841279812),(10611356628042660,14148475504056880),(19037877553598947,20397725950284586),(-6458161865649292,-4305441243766195),(10878787173485113,16318180760227669),(-12916323731298583,-8610882487532389),(6799241983428195,8159090380113834),(-2152720621883098,0)]

def ruleR06RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 10, 11, 5]⟩,.terminal⟩] .done

theorem geometryR06RL : EfficientHigh.check ruleR06RL boxR06RL = true := by decide +kernel

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RL boxR06RL).symm.trans geometryR06RL) hit)

def boxR06RR : Box := [(66026219018932111,70742377520284405),(318340698841279812,325414936593308252),(10611356628042660,14148475504056880),(19037877553598947,20397725950284586),(-6458161865649292,-4305441243766195),(10878787173485113,16318180760227669),(-12916323731298583,-8610882487532389),(6799241983428195,8159090380113834),(-2152720621883098,0)]

def boxR06RRL : Box := [(66026219018932111,70742377520284405),(318340698841279812,325414936593308252),(10611356628042660,14148475504056880),(19037877553598947,20397725950284586),(-6458161865649292,-4305441243766195),(10878787173485113,13598483966856391),(-12916323731298583,-8610882487532389),(6799241983428195,8159090380113834),(-2152720621883098,0)]

theorem exactR06RRL : native3View.lookup (625,10933,0,0) = some boxR06RRL := by native_decide

theorem areaR06RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,10933,0,0),boxR06RRL,exactR06RRL,hit⟩

def boxR06RRR : Box := [(66026219018932111,70742377520284405),(318340698841279812,325414936593308252),(10611356628042660,14148475504056880),(19037877553598947,20397725950284586),(-6458161865649292,-4305441243766195),(13598483966856391,16318180760227669),(-12916323731298583,-8610882487532389),(6799241983428195,8159090380113834),(-2152720621883098,0)]

theorem exactR06RRR : native3View.lookup (625,10933,1,0) = some boxR06RRR := by native_decide

theorem areaR06RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,10933,1,0),boxR06RRR,exactR06RRR,hit⟩

theorem areaR06RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06RR 5 hit with left | right
  · exact areaR06RRL p w left
  · exact areaR06RRR p w right

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06R 1 hit with left | right
  · exact areaR06RL p w left
  · exact areaR06RR p w right

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 6 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (625,10933,0,0) = some boxR06 := by native_decide

def boxR07 : Box := [(66026219018932111,70742377520284405),(325414936593308252,339563412097365133),(10611356628042660,14148475504056880),(19037877553598947,20397725950284586),(-6458161865649292,-4305441243766195),(10878787173485113,16318180760227669),(-17221764975064777,-8610882487532389),(6799241983428195,8159090380113834),(-2152720621883098,0)]

def boxR07L : Box := [(66026219018932111,70742377520284405),(325414936593308252,339563412097365133),(10611356628042660,14148475504056880),(19037877553598947,20397725950284586),(-6458161865649292,-4305441243766195),(10878787173485113,16318180760227669),(-17221764975064777,-12916323731298583),(6799241983428195,8159090380113834),(-2152720621883098,0)]

def ruleR07L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 7, 10, 3, 11, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR07L : EfficientHigh.check ruleR07L boxR07L = true := by decide +kernel

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07L boxR07L).symm.trans geometryR07L) hit)

def boxR07R : Box := [(66026219018932111,70742377520284405),(325414936593308252,339563412097365133),(10611356628042660,14148475504056880),(19037877553598947,20397725950284586),(-6458161865649292,-4305441243766195),(10878787173485113,16318180760227669),(-12916323731298583,-8610882487532389),(6799241983428195,8159090380113834),(-2152720621883098,0)]

def boxR07RL : Box := [(66026219018932111,70742377520284405),(325414936593308252,332489174345336692),(10611356628042660,14148475504056880),(19037877553598947,20397725950284586),(-6458161865649292,-4305441243766195),(10878787173485113,16318180760227669),(-12916323731298583,-8610882487532389),(6799241983428195,8159090380113834),(-2152720621883098,0)]

def boxR07RLL : Box := [(66026219018932111,70742377520284405),(325414936593308252,332489174345336692),(10611356628042660,14148475504056880),(19037877553598947,20397725950284586),(-6458161865649292,-4305441243766195),(10878787173485113,13598483966856391),(-12916323731298583,-8610882487532389),(6799241983428195,8159090380113834),(-2152720621883098,0)]

theorem exactR07RLL : native3View.lookup (625,10933,2,0) = some boxR07RLL := by native_decide

theorem areaR07RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,10933,2,0),boxR07RLL,exactR07RLL,hit⟩

def boxR07RLR : Box := [(66026219018932111,70742377520284405),(325414936593308252,332489174345336692),(10611356628042660,14148475504056880),(19037877553598947,20397725950284586),(-6458161865649292,-4305441243766195),(13598483966856391,16318180760227669),(-12916323731298583,-8610882487532389),(6799241983428195,8159090380113834),(-2152720621883098,0)]

theorem exactR07RLR : native3View.lookup (625,10933,3,0) = some boxR07RLR := by native_decide

theorem areaR07RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,10933,3,0),boxR07RLR,exactR07RLR,hit⟩

theorem areaR07RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07RL 5 hit with left | right
  · exact areaR07RLL p w left
  · exact areaR07RLR p w right

def boxR07RR : Box := [(66026219018932111,70742377520284405),(332489174345336692,339563412097365133),(10611356628042660,14148475504056880),(19037877553598947,20397725950284586),(-6458161865649292,-4305441243766195),(10878787173485113,16318180760227669),(-12916323731298583,-8610882487532389),(6799241983428195,8159090380113834),(-2152720621883098,0)]

def ruleR07RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 3, 11, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] (.branch (1,1) .done (.branch (0,1) (.branch (0,3) .done (.branch (1,3) (.branch (2,1) .done .done) .done)) .done))

theorem geometryR07RR : EfficientHigh.check ruleR07RR boxR07RR = true := by decide +kernel

theorem areaR07RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RR boxR07RR).symm.trans geometryR07RR) hit)

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07R 1 hit with left | right
  · exact areaR07RL p w left
  · exact areaR07RR p w right

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 6 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (625,10933,1,0) = some boxR07 := by native_decide

def boxR08 : Box := [(66026219018932111,70742377520284405),(311266461089251372,325414936593308252),(10611356628042660,14148475504056880),(20397725950284586,21757574346970226),(-6458161865649292,-4305441243766195),(0,10878787173485113),(-17221764975064777,-8610882487532389),(5439393586742556,8159090380113834),(-2152720621883098,0)]

def boxR08L : Box := [(66026219018932111,70742377520284405),(311266461089251372,325414936593308252),(10611356628042660,14148475504056880),(20397725950284586,21757574346970226),(-6458161865649292,-4305441243766195),(0,5439393586742556),(-17221764975064777,-8610882487532389),(5439393586742556,8159090380113834),(-2152720621883098,0)]

def ruleR08L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 7, 2, 3, 11, 4]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR08L : EfficientHigh.check ruleR08L boxR08L = true := by decide +kernel

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08L boxR08L).symm.trans geometryR08L) hit)

def boxR08R : Box := [(66026219018932111,70742377520284405),(311266461089251372,325414936593308252),(10611356628042660,14148475504056880),(20397725950284586,21757574346970226),(-6458161865649292,-4305441243766195),(5439393586742556,10878787173485113),(-17221764975064777,-8610882487532389),(5439393586742556,8159090380113834),(-2152720621883098,0)]

def boxR08RL : Box := [(66026219018932111,70742377520284405),(311266461089251372,325414936593308252),(10611356628042660,14148475504056880),(20397725950284586,21757574346970226),(-6458161865649292,-4305441243766195),(5439393586742556,10878787173485113),(-17221764975064777,-12916323731298583),(5439393586742556,8159090380113834),(-2152720621883098,0)]

def ruleR08RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 7, 2, 3, 11, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR08RL : EfficientHigh.check ruleR08RL boxR08RL = true := by decide +kernel

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RL boxR08RL).symm.trans geometryR08RL) hit)

def boxR08RR : Box := [(66026219018932111,70742377520284405),(311266461089251372,325414936593308252),(10611356628042660,14148475504056880),(20397725950284586,21757574346970226),(-6458161865649292,-4305441243766195),(5439393586742556,10878787173485113),(-12916323731298583,-8610882487532389),(5439393586742556,8159090380113834),(-2152720621883098,0)]

def ruleR08RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 7, 3, 5]⟩,.terminal⟩] .done

theorem geometryR08RR : EfficientHigh.check ruleR08RR boxR08RR = true := by decide +kernel

theorem areaR08RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RR boxR08RR).symm.trans geometryR08RR) hit)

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

theorem source_R08 : hybridView.lookup (625,10934,0,0) = some boxR08 := by native_decide

def boxR09 : Box := [(66026219018932111,70742377520284405),(325414936593308252,339563412097365133),(10611356628042660,14148475504056880),(20397725950284586,21757574346970226),(-6458161865649292,-4305441243766195),(0,10878787173485113),(-17221764975064777,-8610882487532389),(5439393586742556,8159090380113834),(-2152720621883098,0)]

def boxR09L : Box := [(66026219018932111,70742377520284405),(325414936593308252,339563412097365133),(10611356628042660,14148475504056880),(20397725950284586,21757574346970226),(-6458161865649292,-4305441243766195),(0,5439393586742556),(-17221764975064777,-8610882487532389),(5439393586742556,8159090380113834),(-2152720621883098,0)]

def ruleR09L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 3, 4]⟩,.terminal⟩] .done

theorem geometryR09L : EfficientHigh.check ruleR09L boxR09L = true := by decide +kernel

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09L boxR09L).symm.trans geometryR09L) hit)

def boxR09R : Box := [(66026219018932111,70742377520284405),(325414936593308252,339563412097365133),(10611356628042660,14148475504056880),(20397725950284586,21757574346970226),(-6458161865649292,-4305441243766195),(5439393586742556,10878787173485113),(-17221764975064777,-8610882487532389),(5439393586742556,8159090380113834),(-2152720621883098,0)]

def boxR09RL : Box := [(66026219018932111,70742377520284405),(325414936593308252,339563412097365133),(10611356628042660,14148475504056880),(20397725950284586,21757574346970226),(-6458161865649292,-4305441243766195),(5439393586742556,10878787173485113),(-17221764975064777,-12916323731298583),(5439393586742556,8159090380113834),(-2152720621883098,0)]

def ruleR09RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 7, 3, 11, 4]⟩,(.cut 2 5 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR09RL : EfficientHigh.check ruleR09RL boxR09RL = true := by decide +kernel

theorem areaR09RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RL boxR09RL).symm.trans geometryR09RL) hit)

def boxR09RR : Box := [(66026219018932111,70742377520284405),(325414936593308252,339563412097365133),(10611356628042660,14148475504056880),(20397725950284586,21757574346970226),(-6458161865649292,-4305441243766195),(5439393586742556,10878787173485113),(-12916323731298583,-8610882487532389),(5439393586742556,8159090380113834),(-2152720621883098,0)]

def ruleR09RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 3, 4]⟩,.terminal⟩] (.branch (1,1) .done (.branch (1,0) .done (.branch (1,3) .done .done)))

theorem geometryR09RR : EfficientHigh.check ruleR09RR boxR09RR = true := by decide +kernel

theorem areaR09RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RR boxR09RR).symm.trans geometryR09RR) hit)

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09R 6 hit with left | right
  · exact areaR09RL p w left
  · exact areaR09RR p w right

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 5 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (625,10934,1,0) = some boxR09 := by native_decide

def boxR10 : Box := [(66026219018932111,70742377520284405),(325414936593308252,339563412097365133),(10611356628042660,14148475504056880),(20397725950284586,21757574346970226),(-6458161865649292,-4305441243766195),(0,10878787173485113),(-8610882487532389,0),(5439393586742556,8159090380113834),(-2152720621883098,0)]

def boxR10L : Box := [(66026219018932111,70742377520284405),(325414936593308252,339563412097365133),(10611356628042660,14148475504056880),(20397725950284586,21757574346970226),(-6458161865649292,-4305441243766195),(0,5439393586742556),(-8610882487532389,0),(5439393586742556,8159090380113834),(-2152720621883098,0)]

def ruleR10L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 3, 11, 5]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR10L : EfficientHigh.check ruleR10L boxR10L = true := by decide +kernel

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10L boxR10L).symm.trans geometryR10L) hit)

def boxR10R : Box := [(66026219018932111,70742377520284405),(325414936593308252,339563412097365133),(10611356628042660,14148475504056880),(20397725950284586,21757574346970226),(-6458161865649292,-4305441243766195),(5439393586742556,10878787173485113),(-8610882487532389,0),(5439393586742556,8159090380113834),(-2152720621883098,0)]

def boxR10RL : Box := [(66026219018932111,70742377520284405),(325414936593308252,339563412097365133),(10611356628042660,14148475504056880),(20397725950284586,21757574346970226),(-6458161865649292,-4305441243766195),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(5439393586742556,8159090380113834),(-2152720621883098,0)]

def ruleR10RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 3, 5]⟩,.terminal⟩] .done

theorem geometryR10RL : EfficientHigh.check ruleR10RL boxR10RL = true := by decide +kernel

theorem areaR10RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RL boxR10RL).symm.trans geometryR10RL) hit)

def boxR10RR : Box := [(66026219018932111,70742377520284405),(325414936593308252,339563412097365133),(10611356628042660,14148475504056880),(20397725950284586,21757574346970226),(-6458161865649292,-4305441243766195),(5439393586742556,10878787173485113),(-4305441243766195,0),(5439393586742556,8159090380113834),(-2152720621883098,0)]

def ruleR10RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 11, 5]⟩,(.cut 2 5 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR10RR : EfficientHigh.check ruleR10RR boxR10RR = true := by decide +kernel

theorem areaR10RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RR boxR10RR).symm.trans geometryR10RR) hit)

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10R 6 hit with left | right
  · exact areaR10RL p w left
  · exact areaR10RR p w right

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 5 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (625,10934,2,0) = some boxR10 := by native_decide

def boxR11 : Box := [(66026219018932111,70742377520284405),(311266461089251372,325414936593308252),(10611356628042660,14148475504056880),(20397725950284586,21757574346970226),(-6458161865649292,-4305441243766195),(10878787173485113,21757574346970226),(-17221764975064777,-8610882487532389),(5439393586742556,8159090380113834),(-2152720621883098,0)]

def boxR11L : Box := [(66026219018932111,70742377520284405),(311266461089251372,325414936593308252),(10611356628042660,14148475504056880),(20397725950284586,21757574346970226),(-6458161865649292,-4305441243766195),(10878787173485113,16318180760227669),(-17221764975064777,-8610882487532389),(5439393586742556,8159090380113834),(-2152720621883098,0)]

def boxR11LL : Box := [(66026219018932111,70742377520284405),(311266461089251372,325414936593308252),(10611356628042660,14148475504056880),(20397725950284586,21757574346970226),(-6458161865649292,-4305441243766195),(10878787173485113,16318180760227669),(-17221764975064777,-12916323731298583),(5439393586742556,8159090380113834),(-2152720621883098,0)]

def ruleR11LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 7, 8, 3, 11, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR11LL : EfficientHigh.check ruleR11LL boxR11LL = true := by decide +kernel

theorem areaR11LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LL boxR11LL).symm.trans geometryR11LL) hit)

def boxR11LR : Box := [(66026219018932111,70742377520284405),(311266461089251372,325414936593308252),(10611356628042660,14148475504056880),(20397725950284586,21757574346970226),(-6458161865649292,-4305441243766195),(10878787173485113,16318180760227669),(-12916323731298583,-8610882487532389),(5439393586742556,8159090380113834),(-2152720621883098,0)]

def boxR11LRL : Box := [(66026219018932111,70742377520284405),(311266461089251372,318340698841279812),(10611356628042660,14148475504056880),(20397725950284586,21757574346970226),(-6458161865649292,-4305441243766195),(10878787173485113,16318180760227669),(-12916323731298583,-8610882487532389),(5439393586742556,8159090380113834),(-2152720621883098,0)]

def ruleR11LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 3, 5]⟩,.terminal⟩] .done

theorem geometryR11LRL : EfficientHigh.check ruleR11LRL boxR11LRL = true := by decide +kernel

theorem areaR11LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LRL boxR11LRL).symm.trans geometryR11LRL) hit)

def boxR11LRR : Box := [(66026219018932111,70742377520284405),(318340698841279812,325414936593308252),(10611356628042660,14148475504056880),(20397725950284586,21757574346970226),(-6458161865649292,-4305441243766195),(10878787173485113,16318180760227669),(-12916323731298583,-8610882487532389),(5439393586742556,8159090380113834),(-2152720621883098,0)]

theorem exactR11LRR : native3View.lookup (625,10934,0,0) = some boxR11LRR := by native_decide

theorem areaR11LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,10934,0,0),boxR11LRR,exactR11LRR,hit⟩

theorem areaR11LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11LR 1 hit with left | right
  · exact areaR11LRL p w left
  · exact areaR11LRR p w right

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11L 6 hit with left | right
  · exact areaR11LL p w left
  · exact areaR11LR p w right

def boxR11R : Box := [(66026219018932111,70742377520284405),(311266461089251372,325414936593308252),(10611356628042660,14148475504056880),(20397725950284586,21757574346970226),(-6458161865649292,-4305441243766195),(16318180760227669,21757574346970226),(-17221764975064777,-8610882487532389),(5439393586742556,8159090380113834),(-2152720621883098,0)]

def boxR11RL : Box := [(66026219018932111,70742377520284405),(311266461089251372,325414936593308252),(10611356628042660,14148475504056880),(20397725950284586,21757574346970226),(-6458161865649292,-4305441243766195),(16318180760227669,21757574346970226),(-17221764975064777,-12916323731298583),(5439393586742556,8159090380113834),(-2152720621883098,0)]

def ruleR11RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 7, 8, 3, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR11RL : EfficientHigh.check ruleR11RL boxR11RL = true := by decide +kernel

theorem areaR11RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RL boxR11RL).symm.trans geometryR11RL) hit)

def boxR11RR : Box := [(66026219018932111,70742377520284405),(311266461089251372,325414936593308252),(10611356628042660,14148475504056880),(20397725950284586,21757574346970226),(-6458161865649292,-4305441243766195),(16318180760227669,21757574346970226),(-12916323731298583,-8610882487532389),(5439393586742556,8159090380113834),(-2152720621883098,0)]

def boxR11RRL : Box := [(66026219018932111,70742377520284405),(311266461089251372,318340698841279812),(10611356628042660,14148475504056880),(20397725950284586,21757574346970226),(-6458161865649292,-4305441243766195),(16318180760227669,21757574346970226),(-12916323731298583,-8610882487532389),(5439393586742556,8159090380113834),(-2152720621883098,0)]

def ruleR11RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 3, 5]⟩,.terminal⟩] .done

theorem geometryR11RRL : EfficientHigh.check ruleR11RRL boxR11RRL = true := by decide +kernel

theorem areaR11RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RRL boxR11RRL).symm.trans geometryR11RRL) hit)

def boxR11RRR : Box := [(66026219018932111,70742377520284405),(318340698841279812,325414936593308252),(10611356628042660,14148475504056880),(20397725950284586,21757574346970226),(-6458161865649292,-4305441243766195),(16318180760227669,21757574346970226),(-12916323731298583,-8610882487532389),(5439393586742556,8159090380113834),(-2152720621883098,0)]

def ruleR11RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 3, 4]⟩,.terminal⟩] .done

theorem geometryR11RRR : EfficientHigh.check ruleR11RRR boxR11RRR = true := by decide +kernel

theorem areaR11RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RRR boxR11RRR).symm.trans geometryR11RRR) hit)

theorem areaR11RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11RR 1 hit with left | right
  · exact areaR11RRL p w left
  · exact areaR11RRR p w right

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

theorem source_R11 : hybridView.lookup (625,10934,3,0) = some boxR11 := by native_decide

def boxR12 : Box := [(66026219018932111,70742377520284405),(325414936593308252,339563412097365133),(10611356628042660,14148475504056880),(20397725950284586,21757574346970226),(-6458161865649292,-4305441243766195),(10878787173485113,21757574346970226),(-17221764975064777,-8610882487532389),(5439393586742556,8159090380113834),(-2152720621883098,0)]

def boxR12L : Box := [(66026219018932111,70742377520284405),(325414936593308252,339563412097365133),(10611356628042660,14148475504056880),(20397725950284586,21757574346970226),(-6458161865649292,-4305441243766195),(10878787173485113,16318180760227669),(-17221764975064777,-8610882487532389),(5439393586742556,8159090380113834),(-2152720621883098,0)]

def boxR12LL : Box := [(66026219018932111,70742377520284405),(325414936593308252,339563412097365133),(10611356628042660,14148475504056880),(20397725950284586,21757574346970226),(-6458161865649292,-4305441243766195),(10878787173485113,16318180760227669),(-17221764975064777,-12916323731298583),(5439393586742556,8159090380113834),(-2152720621883098,0)]

def ruleR12LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 7, 3, 11, 4]⟩,(.cut 2 5 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR12LL : EfficientHigh.check ruleR12LL boxR12LL = true := by decide +kernel

theorem areaR12LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LL boxR12LL).symm.trans geometryR12LL) hit)

def boxR12LR : Box := [(66026219018932111,70742377520284405),(325414936593308252,339563412097365133),(10611356628042660,14148475504056880),(20397725950284586,21757574346970226),(-6458161865649292,-4305441243766195),(10878787173485113,16318180760227669),(-12916323731298583,-8610882487532389),(5439393586742556,8159090380113834),(-2152720621883098,0)]

def boxR12LRL : Box := [(66026219018932111,70742377520284405),(325414936593308252,332489174345336692),(10611356628042660,14148475504056880),(20397725950284586,21757574346970226),(-6458161865649292,-4305441243766195),(10878787173485113,16318180760227669),(-12916323731298583,-8610882487532389),(5439393586742556,8159090380113834),(-2152720621883098,0)]

theorem exactR12LRL : native3View.lookup (625,10934,1,0) = some boxR12LRL := by native_decide

theorem areaR12LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,10934,1,0),boxR12LRL,exactR12LRL,hit⟩

def boxR12LRR : Box := [(66026219018932111,70742377520284405),(332489174345336692,339563412097365133),(10611356628042660,14148475504056880),(20397725950284586,21757574346970226),(-6458161865649292,-4305441243766195),(10878787173485113,16318180760227669),(-12916323731298583,-8610882487532389),(5439393586742556,8159090380113834),(-2152720621883098,0)]

def ruleR12LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 3, 4]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩] (.branch (1,1) .done (.branch (0,1) (.branch (0,3) .done (.branch (1,3) .done .done)) .done))

theorem geometryR12LRR : EfficientHigh.check ruleR12LRR boxR12LRR = true := by decide +kernel

theorem areaR12LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LRR boxR12LRR).symm.trans geometryR12LRR) hit)

theorem areaR12LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12LR 1 hit with left | right
  · exact areaR12LRL p w left
  · exact areaR12LRR p w right

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12L 6 hit with left | right
  · exact areaR12LL p w left
  · exact areaR12LR p w right

def boxR12R : Box := [(66026219018932111,70742377520284405),(325414936593308252,339563412097365133),(10611356628042660,14148475504056880),(20397725950284586,21757574346970226),(-6458161865649292,-4305441243766195),(16318180760227669,21757574346970226),(-17221764975064777,-8610882487532389),(5439393586742556,8159090380113834),(-2152720621883098,0)]

def ruleR12R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 3, 4]⟩,.terminal⟩] .done

theorem geometryR12R : EfficientHigh.check ruleR12R boxR12R = true := by decide +kernel

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12R boxR12R).symm.trans geometryR12R) hit)

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 5 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (625,10934,4,0) = some boxR12 := by native_decide

def boxR13 : Box := [(66026219018932111,70742377520284405),(325414936593308252,339563412097365133),(10611356628042660,14148475504056880),(20397725950284586,21757574346970226),(-6458161865649292,-4305441243766195),(10878787173485113,21757574346970226),(-8610882487532389,0),(5439393586742556,8159090380113834),(-2152720621883098,0)]

def boxR13L : Box := [(66026219018932111,70742377520284405),(325414936593308252,339563412097365133),(10611356628042660,14148475504056880),(20397725950284586,21757574346970226),(-6458161865649292,-4305441243766195),(10878787173485113,16318180760227669),(-8610882487532389,0),(5439393586742556,8159090380113834),(-2152720621883098,0)]

def boxR13LL : Box := [(66026219018932111,70742377520284405),(325414936593308252,339563412097365133),(10611356628042660,14148475504056880),(20397725950284586,21757574346970226),(-6458161865649292,-4305441243766195),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(5439393586742556,8159090380113834),(-2152720621883098,0)]

def boxR13LLL : Box := [(66026219018932111,70742377520284405),(325414936593308252,332489174345336692),(10611356628042660,14148475504056880),(20397725950284586,21757574346970226),(-6458161865649292,-4305441243766195),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(5439393586742556,8159090380113834),(-2152720621883098,0)]

theorem exactR13LLL : native3View.lookup (625,10934,2,0) = some boxR13LLL := by native_decide

theorem areaR13LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,10934,2,0),boxR13LLL,exactR13LLL,hit⟩

def boxR13LLR : Box := [(66026219018932111,70742377520284405),(332489174345336692,339563412097365133),(10611356628042660,14148475504056880),(20397725950284586,21757574346970226),(-6458161865649292,-4305441243766195),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(5439393586742556,8159090380113834),(-2152720621883098,0)]

theorem exactR13LLR : native3View.lookup (625,10934,3,0) = some boxR13LLR := by native_decide

theorem areaR13LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,10934,3,0),boxR13LLR,exactR13LLR,hit⟩

theorem areaR13LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13LL 1 hit with left | right
  · exact areaR13LLL p w left
  · exact areaR13LLR p w right

def boxR13LR : Box := [(66026219018932111,70742377520284405),(325414936593308252,339563412097365133),(10611356628042660,14148475504056880),(20397725950284586,21757574346970226),(-6458161865649292,-4305441243766195),(10878787173485113,16318180760227669),(-4305441243766195,0),(5439393586742556,8159090380113834),(-2152720621883098,0)]

def ruleR13LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 11, 8, 5]⟩,(.cut 2 6 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR13LR : EfficientHigh.check ruleR13LR boxR13LR = true := by decide +kernel

theorem areaR13LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LR boxR13LR).symm.trans geometryR13LR) hit)

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13L 6 hit with left | right
  · exact areaR13LL p w left
  · exact areaR13LR p w right

def boxR13R : Box := [(66026219018932111,70742377520284405),(325414936593308252,339563412097365133),(10611356628042660,14148475504056880),(20397725950284586,21757574346970226),(-6458161865649292,-4305441243766195),(16318180760227669,21757574346970226),(-8610882487532389,0),(5439393586742556,8159090380113834),(-2152720621883098,0)]

def ruleR13R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 3, 5]⟩,.terminal⟩] .done

theorem geometryR13R : EfficientHigh.check ruleR13R boxR13R = true := by decide +kernel

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13R boxR13R).symm.trans geometryR13R) hit)

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 5 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (625,10934,6,0) = some boxR13 := by native_decide

def boxR14 : Box := [(73100456770960552,75458536021636699),(332489174345336692,339563412097365133),(0,7074237752028440),(16318180760227669,19037877553598947),(-8610882487532389,-6458161865649292),(16318180760227669,19037877553598947),(-12916323731298583,-8610882487532389),(5439393586742556,8159090380113834),(-4305441243766195,-2152720621883098)]

def boxR14L : Box := [(73100456770960552,75458536021636699),(332489174345336692,339563412097365133),(0,7074237752028440),(16318180760227669,19037877553598947),(-8610882487532389,-6458161865649292),(16318180760227669,19037877553598947),(-12916323731298583,-10763603109415486),(5439393586742556,8159090380113834),(-4305441243766195,-2152720621883098)]

def boxR14LL : Box := [(73100456770960552,75458536021636699),(332489174345336692,336026293221350912),(0,7074237752028440),(16318180760227669,19037877553598947),(-8610882487532389,-6458161865649292),(16318180760227669,19037877553598947),(-12916323731298583,-10763603109415486),(5439393586742556,8159090380113834),(-4305441243766195,-2152720621883098)]

def ruleR14LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[5, 0, 6, 2, 7, 3]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR14LL : EfficientHigh.check ruleR14LL boxR14LL = true := by decide +kernel

theorem areaR14LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LL boxR14LL).symm.trans geometryR14LL) hit)

def boxR14LR : Box := [(73100456770960552,75458536021636699),(336026293221350912,339563412097365133),(0,7074237752028440),(16318180760227669,19037877553598947),(-8610882487532389,-6458161865649292),(16318180760227669,19037877553598947),(-12916323731298583,-10763603109415486),(5439393586742556,8159090380113834),(-4305441243766195,-2152720621883098)]

def boxR14LRL : Box := [(73100456770960552,75458536021636699),(336026293221350912,339563412097365133),(0,3537118876014220),(16318180760227669,19037877553598947),(-8610882487532389,-6458161865649292),(16318180760227669,19037877553598947),(-12916323731298583,-10763603109415486),(5439393586742556,8159090380113834),(-4305441243766195,-2152720621883098)]

def ruleR14LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 11, 3, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR14LRL : EfficientHigh.check ruleR14LRL boxR14LRL = true := by decide +kernel

theorem areaR14LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LRL boxR14LRL).symm.trans geometryR14LRL) hit)

def boxR14LRR : Box := [(73100456770960552,75458536021636699),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(16318180760227669,19037877553598947),(-8610882487532389,-6458161865649292),(16318180760227669,19037877553598947),(-12916323731298583,-10763603109415486),(5439393586742556,8159090380113834),(-4305441243766195,-2152720621883098)]

theorem exactR14LRR : native3View.lookup (625,11027,0,0) = some boxR14LRR := by native_decide

theorem areaR14LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,11027,0,0),boxR14LRR,exactR14LRR,hit⟩

theorem areaR14LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14LR 2 hit with left | right
  · exact areaR14LRL p w left
  · exact areaR14LRR p w right

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14L 1 hit with left | right
  · exact areaR14LL p w left
  · exact areaR14LR p w right

def boxR14R : Box := [(73100456770960552,75458536021636699),(332489174345336692,339563412097365133),(0,7074237752028440),(16318180760227669,19037877553598947),(-8610882487532389,-6458161865649292),(16318180760227669,19037877553598947),(-10763603109415486,-8610882487532389),(5439393586742556,8159090380113834),(-4305441243766195,-2152720621883098)]

def boxR14RL : Box := [(73100456770960552,75458536021636699),(332489174345336692,336026293221350912),(0,7074237752028440),(16318180760227669,19037877553598947),(-8610882487532389,-6458161865649292),(16318180760227669,19037877553598947),(-10763603109415486,-8610882487532389),(5439393586742556,8159090380113834),(-4305441243766195,-2152720621883098)]

def ruleR14RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[5, 0, 6, 2, 7, 3]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR14RL : EfficientHigh.check ruleR14RL boxR14RL = true := by decide +kernel

theorem areaR14RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RL boxR14RL).symm.trans geometryR14RL) hit)

def boxR14RR : Box := [(73100456770960552,75458536021636699),(336026293221350912,339563412097365133),(0,7074237752028440),(16318180760227669,19037877553598947),(-8610882487532389,-6458161865649292),(16318180760227669,19037877553598947),(-10763603109415486,-8610882487532389),(5439393586742556,8159090380113834),(-4305441243766195,-2152720621883098)]

def boxR14RRL : Box := [(73100456770960552,75458536021636699),(336026293221350912,339563412097365133),(0,3537118876014220),(16318180760227669,19037877553598947),(-8610882487532389,-6458161865649292),(16318180760227669,19037877553598947),(-10763603109415486,-8610882487532389),(5439393586742556,8159090380113834),(-4305441243766195,-2152720621883098)]

def ruleR14RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 11, 3, 5, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR14RRL : EfficientHigh.check ruleR14RRL boxR14RRL = true := by decide +kernel

theorem areaR14RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RRL boxR14RRL).symm.trans geometryR14RRL) hit)

def boxR14RRR : Box := [(73100456770960552,75458536021636699),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(16318180760227669,19037877553598947),(-8610882487532389,-6458161865649292),(16318180760227669,19037877553598947),(-10763603109415486,-8610882487532389),(5439393586742556,8159090380113834),(-4305441243766195,-2152720621883098)]

theorem exactR14RRR : native3View.lookup (625,11027,1,0) = some boxR14RRR := by native_decide

theorem areaR14RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,11027,1,0),boxR14RRR,exactR14RRR,hit⟩

theorem areaR14RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14RR 2 hit with left | right
  · exact areaR14RRL p w left
  · exact areaR14RRR p w right

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14R 1 hit with left | right
  · exact areaR14RL p w left
  · exact areaR14RR p w right

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 6 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (625,11027,0,0) = some boxR14 := by native_decide

def boxR15 : Box := [(73100456770960552,75458536021636699),(332489174345336692,339563412097365133),(0,7074237752028440),(16318180760227669,19037877553598947),(-8610882487532389,-6458161865649292),(16318180760227669,19037877553598947),(-12916323731298583,-8610882487532389),(5439393586742556,8159090380113834),(-2152720621883098,0)]

def boxR15L : Box := [(73100456770960552,75458536021636699),(332489174345336692,339563412097365133),(0,7074237752028440),(16318180760227669,19037877553598947),(-8610882487532389,-6458161865649292),(16318180760227669,19037877553598947),(-12916323731298583,-10763603109415486),(5439393586742556,8159090380113834),(-2152720621883098,0)]

def boxR15LL : Box := [(73100456770960552,75458536021636699),(332489174345336692,336026293221350912),(0,7074237752028440),(16318180760227669,19037877553598947),(-8610882487532389,-6458161865649292),(16318180760227669,19037877553598947),(-12916323731298583,-10763603109415486),(5439393586742556,8159090380113834),(-2152720621883098,0)]

def ruleR15LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[5, 0, 6, 2, 7, 3]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR15LL : EfficientHigh.check ruleR15LL boxR15LL = true := by decide +kernel

theorem areaR15LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LL boxR15LL).symm.trans geometryR15LL) hit)

def boxR15LR : Box := [(73100456770960552,75458536021636699),(336026293221350912,339563412097365133),(0,7074237752028440),(16318180760227669,19037877553598947),(-8610882487532389,-6458161865649292),(16318180760227669,19037877553598947),(-12916323731298583,-10763603109415486),(5439393586742556,8159090380113834),(-2152720621883098,0)]

def boxR15LRL : Box := [(73100456770960552,75458536021636699),(336026293221350912,339563412097365133),(0,3537118876014220),(16318180760227669,19037877553598947),(-8610882487532389,-6458161865649292),(16318180760227669,19037877553598947),(-12916323731298583,-10763603109415486),(5439393586742556,8159090380113834),(-2152720621883098,0)]

def ruleR15LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 11, 3, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR15LRL : EfficientHigh.check ruleR15LRL boxR15LRL = true := by decide +kernel

theorem areaR15LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LRL boxR15LRL).symm.trans geometryR15LRL) hit)

def boxR15LRR : Box := [(73100456770960552,75458536021636699),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(16318180760227669,19037877553598947),(-8610882487532389,-6458161865649292),(16318180760227669,19037877553598947),(-12916323731298583,-10763603109415486),(5439393586742556,8159090380113834),(-2152720621883098,0)]

theorem exactR15LRR : native3View.lookup (625,11027,2,0) = some boxR15LRR := by native_decide

theorem areaR15LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,11027,2,0),boxR15LRR,exactR15LRR,hit⟩

theorem areaR15LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15LR 2 hit with left | right
  · exact areaR15LRL p w left
  · exact areaR15LRR p w right

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15L 1 hit with left | right
  · exact areaR15LL p w left
  · exact areaR15LR p w right

def boxR15R : Box := [(73100456770960552,75458536021636699),(332489174345336692,339563412097365133),(0,7074237752028440),(16318180760227669,19037877553598947),(-8610882487532389,-6458161865649292),(16318180760227669,19037877553598947),(-10763603109415486,-8610882487532389),(5439393586742556,8159090380113834),(-2152720621883098,0)]

def ruleR15R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 11, 3, 5, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩] (.branch (2,3) .done .done)

theorem geometryR15R : EfficientHigh.check ruleR15R boxR15R = true := by decide +kernel

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15R boxR15R).symm.trans geometryR15R) hit)

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 6 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (625,11027,1,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0625B211
