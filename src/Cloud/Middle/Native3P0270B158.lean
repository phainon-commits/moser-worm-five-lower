import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0270B158
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(3537118876014220,7074237752028440),(-6799241983428197,-6119317785085377),(9687242798473936,10763603109415485),(-5439393586742557,-2719696793371279),(10763603109415485,11839963420357033),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR00L : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(3537118876014220,7074237752028440),(-6799241983428197,-6119317785085377),(9687242798473936,10763603109415485),(-5439393586742557,-2719696793371279),(10763603109415485,11839963420357033),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]

def boxR00LL : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(3537118876014220,7074237752028440),(-6799241983428197,-6119317785085377),(9687242798473936,10763603109415485),(-5439393586742557,-4079545190056918),(10763603109415485,11839963420357033),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]

def boxR00LLL : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(3537118876014220,7074237752028440),(-6799241983428197,-6119317785085377),(9687242798473936,10763603109415485),(-5439393586742557,-4079545190056918),(10763603109415485,11839963420357033),(-2719696793371279,-1359848396685640),(2152720621883097,3229080932824645)]

theorem exactR00LLL : native3View.lookup (270,10359,4,0) = some boxR00LLL := by native_decide

theorem areaR00LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,10359,4,0),boxR00LLL,exactR00LLL,hit⟩

def boxR00LLR : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(3537118876014220,7074237752028440),(-6799241983428197,-6119317785085377),(9687242798473936,10763603109415485),(-5439393586742557,-4079545190056918),(10763603109415485,11839963420357033),(-2719696793371279,-1359848396685640),(3229080932824645,4305441243766194)]

def ruleR00LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR00LLR : EfficientHigh.check ruleR00LLR boxR00LLR = true := by decide +kernel

theorem areaR00LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LLR boxR00LLR).symm.trans geometryR00LLR) hit)

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LL 8 hit with left | right
  · exact areaR00LLL p w left
  · exact areaR00LLR p w right

def boxR00LR : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(3537118876014220,7074237752028440),(-6799241983428197,-6119317785085377),(9687242798473936,10763603109415485),(-4079545190056918,-2719696793371279),(10763603109415485,11839963420357033),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]

def boxR00LRL : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(3537118876014220,7074237752028440),(-6799241983428197,-6119317785085377),(9687242798473936,10763603109415485),(-4079545190056918,-2719696793371279),(10763603109415485,11839963420357033),(-2719696793371279,-1359848396685640),(2152720621883097,3229080932824645)]

theorem exactR00LRL : native3View.lookup (270,10359,5,0) = some boxR00LRL := by native_decide

theorem areaR00LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,10359,5,0),boxR00LRL,exactR00LRL,hit⟩

def boxR00LRR : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(3537118876014220,7074237752028440),(-6799241983428197,-6119317785085377),(9687242798473936,10763603109415485),(-4079545190056918,-2719696793371279),(10763603109415485,11839963420357033),(-2719696793371279,-1359848396685640),(3229080932824645,4305441243766194)]

def ruleR00LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR00LRR : EfficientHigh.check ruleR00LRR boxR00LRR = true := by decide +kernel

theorem areaR00LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LRR boxR00LRR).symm.trans geometryR00LRR) hit)

theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LR 8 hit with left | right
  · exact areaR00LRL p w left
  · exact areaR00LRR p w right

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 5 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right

def boxR00R : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(3537118876014220,7074237752028440),(-6799241983428197,-6119317785085377),(9687242798473936,10763603109415485),(-5439393586742557,-2719696793371279),(10763603109415485,11839963420357033),(-1359848396685640,0),(2152720621883097,4305441243766194)]

def ruleR00R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 10, 1, 11, 6, 4, 7]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR00R : EfficientHigh.check ruleR00R boxR00R = true := by decide +kernel

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00R boxR00R).symm.trans geometryR00R) hit)

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 7 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (270,10359,1,0) = some boxR00 := by native_decide

def boxR01 : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,3537118876014220),(-6799241983428197,-6119317785085377),(9687242798473936,10763603109415485),(-2719696793371279,0),(10763603109415485,11839963420357033),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR01L : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,3537118876014220),(-6799241983428197,-6119317785085377),(9687242798473936,10763603109415485),(-2719696793371279,-1359848396685640),(10763603109415485,11839963420357033),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR01LL : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,3537118876014220),(-6799241983428197,-6119317785085377),(9687242798473936,10763603109415485),(-2719696793371279,-1359848396685640),(10763603109415485,11839963420357033),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]

def boxR01LLL : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,3537118876014220),(-6799241983428197,-6119317785085377),(9687242798473936,10763603109415485),(-2719696793371279,-1359848396685640),(10763603109415485,11839963420357033),(-2719696793371279,-1359848396685640),(2152720621883097,3229080932824645)]

def ruleR01LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 10, 1, 6, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR01LLL : EfficientHigh.check ruleR01LLL boxR01LLL = true := by decide +kernel

theorem areaR01LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LLL boxR01LLL).symm.trans geometryR01LLL) hit)

def boxR01LLR : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,3537118876014220),(-6799241983428197,-6119317785085377),(9687242798473936,10763603109415485),(-2719696793371279,-1359848396685640),(10763603109415485,11839963420357033),(-2719696793371279,-1359848396685640),(3229080932824645,4305441243766194)]

theorem exactR01LLR : native3View.lookup (270,10359,6,0) = some boxR01LLR := by native_decide

theorem areaR01LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,10359,6,0),boxR01LLR,exactR01LLR,hit⟩

theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01LL 8 hit with left | right
  · exact areaR01LLL p w left
  · exact areaR01LLR p w right

def boxR01LR : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,3537118876014220),(-6799241983428197,-6119317785085377),(9687242798473936,10763603109415485),(-2719696793371279,-1359848396685640),(10763603109415485,11839963420357033),(-1359848396685640,0),(2152720621883097,4305441243766194)]

def boxR01LRL : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,3537118876014220),(-6799241983428197,-6119317785085377),(9687242798473936,10763603109415485),(-2719696793371279,-1359848396685640),(10763603109415485,11839963420357033),(-1359848396685640,0),(2152720621883097,3229080932824645)]

theorem exactR01LRL : native3View.lookup (270,10359,7,0) = some boxR01LRL := by native_decide

theorem areaR01LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,10359,7,0),boxR01LRL,exactR01LRL,hit⟩

def boxR01LRR : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,3537118876014220),(-6799241983428197,-6119317785085377),(9687242798473936,10763603109415485),(-2719696793371279,-1359848396685640),(10763603109415485,11839963420357033),(-1359848396685640,0),(3229080932824645,4305441243766194)]

theorem exactR01LRR : native3View.lookup (270,10359,8,0) = some boxR01LRR := by native_decide

theorem areaR01LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,10359,8,0),boxR01LRR,exactR01LRR,hit⟩

theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01LR 8 hit with left | right
  · exact areaR01LRL p w left
  · exact areaR01LRR p w right

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 7 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right

def boxR01R : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,3537118876014220),(-6799241983428197,-6119317785085377),(9687242798473936,10763603109415485),(-1359848396685640,0),(10763603109415485,11839963420357033),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR01RL : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,3537118876014220),(-6799241983428197,-6119317785085377),(9687242798473936,10763603109415485),(-1359848396685640,0),(10763603109415485,11839963420357033),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]

def ruleR01RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 10, 1, 6, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR01RL : EfficientHigh.check ruleR01RL boxR01RL = true := by decide +kernel

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RL boxR01RL).symm.trans geometryR01RL) hit)

def boxR01RR : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,3537118876014220),(-6799241983428197,-6119317785085377),(9687242798473936,10763603109415485),(-1359848396685640,0),(10763603109415485,11839963420357033),(-1359848396685640,0),(2152720621883097,4305441243766194)]

def boxR01RRL : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,3537118876014220),(-6799241983428197,-6119317785085377),(9687242798473936,10763603109415485),(-1359848396685640,0),(10763603109415485,11839963420357033),(-1359848396685640,0),(2152720621883097,3229080932824645)]

def ruleR01RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 10, 1, 6, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR01RRL : EfficientHigh.check ruleR01RRL boxR01RRL = true := by decide +kernel

theorem areaR01RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRL boxR01RRL).symm.trans geometryR01RRL) hit)

def boxR01RRR : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,3537118876014220),(-6799241983428197,-6119317785085377),(9687242798473936,10763603109415485),(-1359848396685640,0),(10763603109415485,11839963420357033),(-1359848396685640,0),(3229080932824645,4305441243766194)]

theorem exactR01RRR : native3View.lookup (270,10359,9,0) = some boxR01RRR := by native_decide

theorem areaR01RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,10359,9,0),boxR01RRR,exactR01RRR,hit⟩

theorem areaR01RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RR 8 hit with left | right
  · exact areaR01RRL p w left
  · exact areaR01RRR p w right

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01R 7 hit with left | right
  · exact areaR01RL p w left
  · exact areaR01RR p w right

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 5 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (270,10359,2,0) = some boxR01 := by native_decide

def boxR02 : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(3537118876014220,7074237752028440),(-6799241983428197,-6119317785085377),(9687242798473936,10763603109415485),(-2719696793371279,0),(10763603109415485,11839963420357033),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR02L : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(3537118876014220,7074237752028440),(-6799241983428197,-6119317785085377),(9687242798473936,10763603109415485),(-2719696793371279,-1359848396685640),(10763603109415485,11839963420357033),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR02LL : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(3537118876014220,7074237752028440),(-6799241983428197,-6119317785085377),(9687242798473936,10763603109415485),(-2719696793371279,-1359848396685640),(10763603109415485,11839963420357033),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]

def boxR02LLL : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(3537118876014220,7074237752028440),(-6799241983428197,-6119317785085377),(9687242798473936,10763603109415485),(-2719696793371279,-1359848396685640),(10763603109415485,11839963420357033),(-2719696793371279,-1359848396685640),(2152720621883097,3229080932824645)]

theorem exactR02LLL : native3View.lookup (270,10359,10,0) = some boxR02LLL := by native_decide

theorem areaR02LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,10359,10,0),boxR02LLL,exactR02LLL,hit⟩

def boxR02LLR : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(3537118876014220,7074237752028440),(-6799241983428197,-6119317785085377),(9687242798473936,10763603109415485),(-2719696793371279,-1359848396685640),(10763603109415485,11839963420357033),(-2719696793371279,-1359848396685640),(3229080932824645,4305441243766194)]

theorem exactR02LLR : native3View.lookup (270,10359,11,0) = some boxR02LLR := by native_decide

theorem areaR02LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,10359,11,0),boxR02LLR,exactR02LLR,hit⟩

theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02LL 8 hit with left | right
  · exact areaR02LLL p w left
  · exact areaR02LLR p w right

def boxR02LR : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(3537118876014220,7074237752028440),(-6799241983428197,-6119317785085377),(9687242798473936,10763603109415485),(-2719696793371279,-1359848396685640),(10763603109415485,11839963420357033),(-1359848396685640,0),(2152720621883097,4305441243766194)]

def boxR02LRL : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(3537118876014220,7074237752028440),(-6799241983428197,-6119317785085377),(9687242798473936,10763603109415485),(-2719696793371279,-1359848396685640),(10763603109415485,11839963420357033),(-1359848396685640,0),(2152720621883097,3229080932824645)]

theorem exactR02LRL : native3View.lookup (270,10359,12,0) = some boxR02LRL := by native_decide

theorem areaR02LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,10359,12,0),boxR02LRL,exactR02LRL,hit⟩

def boxR02LRR : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(3537118876014220,7074237752028440),(-6799241983428197,-6119317785085377),(9687242798473936,10763603109415485),(-2719696793371279,-1359848396685640),(10763603109415485,11839963420357033),(-1359848396685640,0),(3229080932824645,4305441243766194)]

theorem exactR02LRR : native3View.lookup (270,10359,13,0) = some boxR02LRR := by native_decide

theorem areaR02LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,10359,13,0),boxR02LRR,exactR02LRR,hit⟩

theorem areaR02LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02LR 8 hit with left | right
  · exact areaR02LRL p w left
  · exact areaR02LRR p w right

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02L 7 hit with left | right
  · exact areaR02LL p w left
  · exact areaR02LR p w right

def boxR02R : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(3537118876014220,7074237752028440),(-6799241983428197,-6119317785085377),(9687242798473936,10763603109415485),(-1359848396685640,0),(10763603109415485,11839963420357033),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR02RL : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(3537118876014220,7074237752028440),(-6799241983428197,-6119317785085377),(9687242798473936,10763603109415485),(-1359848396685640,0),(10763603109415485,11839963420357033),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]

def ruleR02RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 10, 1, 6, 4, 12]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR02RL : EfficientHigh.check ruleR02RL boxR02RL = true := by decide +kernel

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RL boxR02RL).symm.trans geometryR02RL) hit)

def boxR02RR : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(3537118876014220,7074237752028440),(-6799241983428197,-6119317785085377),(9687242798473936,10763603109415485),(-1359848396685640,0),(10763603109415485,11839963420357033),(-1359848396685640,0),(2152720621883097,4305441243766194)]

def ruleR02RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 10, 1, 11, 6, 4]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR02RR : EfficientHigh.check ruleR02RR boxR02RR = true := by decide +kernel

theorem areaR02RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RR boxR02RR).symm.trans geometryR02RR) hit)

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02R 7 hit with left | right
  · exact areaR02RL p w left
  · exact areaR02RR p w right

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 5 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (270,10359,3,0) = some boxR02 := by native_decide

def boxR03 : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,3537118876014220),(-6119317785085377,-5439393586742557),(9687242798473936,10763603109415485),(-8159090380113836,-5439393586742557),(10763603109415485,11839963420357033),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR03L : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,3537118876014220),(-6119317785085377,-5439393586742557),(9687242798473936,10763603109415485),(-8159090380113836,-6799241983428197),(10763603109415485,11839963420357033),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR03LL : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,3537118876014220),(-6119317785085377,-5439393586742557),(9687242798473936,10763603109415485),(-8159090380113836,-6799241983428197),(10763603109415485,11839963420357033),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]

def boxR03LLL : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,3537118876014220),(-6119317785085377,-5439393586742557),(9687242798473936,10763603109415485),(-8159090380113836,-6799241983428197),(10763603109415485,11839963420357033),(-2719696793371279,-1359848396685640),(2152720621883097,3229080932824645)]

theorem exactR03LLL : native3View.lookup (270,10361,1,0) = some boxR03LLL := by native_decide

theorem areaR03LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,10361,1,0),boxR03LLL,exactR03LLL,hit⟩

def boxR03LLR : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,3537118876014220),(-6119317785085377,-5439393586742557),(9687242798473936,10763603109415485),(-8159090380113836,-6799241983428197),(10763603109415485,11839963420357033),(-2719696793371279,-1359848396685640),(3229080932824645,4305441243766194)]

theorem exactR03LLR : native3View.lookup (270,10361,2,0) = some boxR03LLR := by native_decide

theorem areaR03LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,10361,2,0),boxR03LLR,exactR03LLR,hit⟩

theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03LL 8 hit with left | right
  · exact areaR03LLL p w left
  · exact areaR03LLR p w right

def boxR03LR : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,3537118876014220),(-6119317785085377,-5439393586742557),(9687242798473936,10763603109415485),(-8159090380113836,-6799241983428197),(10763603109415485,11839963420357033),(-1359848396685640,0),(2152720621883097,4305441243766194)]

def boxR03LRL : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,3537118876014220),(-6119317785085377,-5439393586742557),(9687242798473936,10763603109415485),(-8159090380113836,-6799241983428197),(10763603109415485,11839963420357033),(-1359848396685640,0),(2152720621883097,3229080932824645)]

theorem exactR03LRL : native3View.lookup (270,10361,3,0) = some boxR03LRL := by native_decide

theorem areaR03LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,10361,3,0),boxR03LRL,exactR03LRL,hit⟩

def boxR03LRR : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,3537118876014220),(-6119317785085377,-5439393586742557),(9687242798473936,10763603109415485),(-8159090380113836,-6799241983428197),(10763603109415485,11839963420357033),(-1359848396685640,0),(3229080932824645,4305441243766194)]

def ruleR03LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 4, 7]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR03LRR : EfficientHigh.check ruleR03LRR boxR03LRR = true := by decide +kernel

theorem areaR03LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LRR boxR03LRR).symm.trans geometryR03LRR) hit)

theorem areaR03LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03LR 8 hit with left | right
  · exact areaR03LRL p w left
  · exact areaR03LRR p w right

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03L 7 hit with left | right
  · exact areaR03LL p w left
  · exact areaR03LR p w right

def boxR03R : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,3537118876014220),(-6119317785085377,-5439393586742557),(9687242798473936,10763603109415485),(-6799241983428197,-5439393586742557),(10763603109415485,11839963420357033),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR03RL : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,3537118876014220),(-6119317785085377,-5439393586742557),(9687242798473936,10763603109415485),(-6799241983428197,-5439393586742557),(10763603109415485,11839963420357033),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]

def boxR03RLL : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,3537118876014220),(-6119317785085377,-5439393586742557),(9687242798473936,10763603109415485),(-6799241983428197,-5439393586742557),(10763603109415485,11839963420357033),(-2719696793371279,-1359848396685640),(2152720621883097,3229080932824645)]

def ruleR03RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 10, 1, 6, 4, 7, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR03RLL : EfficientHigh.check ruleR03RLL boxR03RLL = true := by decide +kernel

theorem areaR03RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RLL boxR03RLL).symm.trans geometryR03RLL) hit)

def boxR03RLR : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,3537118876014220),(-6119317785085377,-5439393586742557),(9687242798473936,10763603109415485),(-6799241983428197,-5439393586742557),(10763603109415485,11839963420357033),(-2719696793371279,-1359848396685640),(3229080932824645,4305441243766194)]

theorem exactR03RLR : native3View.lookup (270,10361,4,0) = some boxR03RLR := by native_decide

theorem areaR03RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,10361,4,0),boxR03RLR,exactR03RLR,hit⟩

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03RL 8 hit with left | right
  · exact areaR03RLL p w left
  · exact areaR03RLR p w right

def boxR03RR : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,3537118876014220),(-6119317785085377,-5439393586742557),(9687242798473936,10763603109415485),(-6799241983428197,-5439393586742557),(10763603109415485,11839963420357033),(-1359848396685640,0),(2152720621883097,4305441243766194)]

def boxR03RRL : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,3537118876014220),(-6119317785085377,-5439393586742557),(9687242798473936,10763603109415485),(-6799241983428197,-5439393586742557),(10763603109415485,11839963420357033),(-1359848396685640,0),(2152720621883097,3229080932824645)]

def ruleR03RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 10, 1, 6, 4, 7]⟩,.terminal⟩] .done

theorem geometryR03RRL : EfficientHigh.check ruleR03RRL boxR03RRL = true := by decide +kernel

theorem areaR03RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RRL boxR03RRL).symm.trans geometryR03RRL) hit)

def boxR03RRR : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,3537118876014220),(-6119317785085377,-5439393586742557),(9687242798473936,10763603109415485),(-6799241983428197,-5439393586742557),(10763603109415485,11839963420357033),(-1359848396685640,0),(3229080932824645,4305441243766194)]

theorem exactR03RRR : native3View.lookup (270,10361,5,0) = some boxR03RRR := by native_decide

theorem areaR03RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,10361,5,0),boxR03RRR,exactR03RRR,hit⟩

theorem areaR03RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03RR 8 hit with left | right
  · exact areaR03RRL p w left
  · exact areaR03RRR p w right

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03R 7 hit with left | right
  · exact areaR03RL p w left
  · exact areaR03RR p w right

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 5 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (270,10361,1,0) = some boxR03 := by native_decide

def boxR04 : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(3537118876014220,7074237752028440),(-6119317785085377,-5439393586742557),(9687242798473936,10763603109415485),(-8159090380113836,-5439393586742557),(10763603109415485,11839963420357033),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR04L : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(3537118876014220,7074237752028440),(-6119317785085377,-5439393586742557),(9687242798473936,10763603109415485),(-8159090380113836,-6799241983428197),(10763603109415485,11839963420357033),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR04LL : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(3537118876014220,7074237752028440),(-6119317785085377,-5439393586742557),(9687242798473936,10763603109415485),(-8159090380113836,-6799241983428197),(10763603109415485,11839963420357033),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]

def boxR04LLL : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(3537118876014220,7074237752028440),(-6119317785085377,-5439393586742557),(9687242798473936,10763603109415485),(-8159090380113836,-6799241983428197),(10763603109415485,11839963420357033),(-2719696793371279,-1359848396685640),(2152720621883097,3229080932824645)]

theorem exactR04LLL : native3View.lookup (270,10361,6,0) = some boxR04LLL := by native_decide

theorem areaR04LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,10361,6,0),boxR04LLL,exactR04LLL,hit⟩

def boxR04LLR : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(3537118876014220,7074237752028440),(-6119317785085377,-5439393586742557),(9687242798473936,10763603109415485),(-8159090380113836,-6799241983428197),(10763603109415485,11839963420357033),(-2719696793371279,-1359848396685640),(3229080932824645,4305441243766194)]

theorem exactR04LLR : native3View.lookup (270,10361,7,0) = some boxR04LLR := by native_decide

theorem areaR04LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,10361,7,0),boxR04LLR,exactR04LLR,hit⟩

theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04LL 8 hit with left | right
  · exact areaR04LLL p w left
  · exact areaR04LLR p w right

def boxR04LR : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(3537118876014220,7074237752028440),(-6119317785085377,-5439393586742557),(9687242798473936,10763603109415485),(-8159090380113836,-6799241983428197),(10763603109415485,11839963420357033),(-1359848396685640,0),(2152720621883097,4305441243766194)]

def ruleR04LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 10, 1, 11, 4, 7]⟩,(.rotate 7 .terminal)⟩] .done

theorem geometryR04LR : EfficientHigh.check ruleR04LR boxR04LR = true := by decide +kernel

theorem areaR04LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LR boxR04LR).symm.trans geometryR04LR) hit)

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04L 7 hit with left | right
  · exact areaR04LL p w left
  · exact areaR04LR p w right

def boxR04R : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(3537118876014220,7074237752028440),(-6119317785085377,-5439393586742557),(9687242798473936,10763603109415485),(-6799241983428197,-5439393586742557),(10763603109415485,11839963420357033),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR04R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 10, 1, 11, 6, 4, 7]⟩,(.rotate 7 .terminal)⟩] .done

theorem geometryR04R : EfficientHigh.check ruleR04R boxR04R = true := by decide +kernel

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04R boxR04R).symm.trans geometryR04R) hit)

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 5 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (270,10361,2,0) = some boxR04 := by native_decide

def boxR05 : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,3537118876014220),(-6119317785085377,-5439393586742557),(9687242798473936,10763603109415485),(-5439393586742557,-2719696793371279),(10763603109415485,11839963420357033),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR05L : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,3537118876014220),(-6119317785085377,-5439393586742557),(9687242798473936,10763603109415485),(-5439393586742557,-2719696793371279),(10763603109415485,11839963420357033),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]

def boxR05LL : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,3537118876014220),(-6119317785085377,-5439393586742557),(9687242798473936,10763603109415485),(-5439393586742557,-4079545190056918),(10763603109415485,11839963420357033),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]

def boxR05LLL : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,3537118876014220),(-6119317785085377,-5439393586742557),(9687242798473936,10763603109415485),(-5439393586742557,-4079545190056918),(10763603109415485,11839963420357033),(-2719696793371279,-1359848396685640),(2152720621883097,3229080932824645)]

def ruleR05LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 10, 1, 6, 4, 7, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR05LLL : EfficientHigh.check ruleR05LLL boxR05LLL = true := by decide +kernel

theorem areaR05LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LLL boxR05LLL).symm.trans geometryR05LLL) hit)

def boxR05LLR : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,3537118876014220),(-6119317785085377,-5439393586742557),(9687242798473936,10763603109415485),(-5439393586742557,-4079545190056918),(10763603109415485,11839963420357033),(-2719696793371279,-1359848396685640),(3229080932824645,4305441243766194)]

theorem exactR05LLR : native3View.lookup (270,10362,0,0) = some boxR05LLR := by native_decide

theorem areaR05LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,10362,0,0),boxR05LLR,exactR05LLR,hit⟩

theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05LL 8 hit with left | right
  · exact areaR05LLL p w left
  · exact areaR05LLR p w right

def boxR05LR : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,3537118876014220),(-6119317785085377,-5439393586742557),(9687242798473936,10763603109415485),(-4079545190056918,-2719696793371279),(10763603109415485,11839963420357033),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]

def boxR05LRL : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,3537118876014220),(-6119317785085377,-5439393586742557),(9687242798473936,10763603109415485),(-4079545190056918,-2719696793371279),(10763603109415485,11839963420357033),(-2719696793371279,-1359848396685640),(2152720621883097,3229080932824645)]

def ruleR05LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 10, 1, 6, 4, 7, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR05LRL : EfficientHigh.check ruleR05LRL boxR05LRL = true := by decide +kernel

theorem areaR05LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LRL boxR05LRL).symm.trans geometryR05LRL) hit)

def boxR05LRR : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,3537118876014220),(-6119317785085377,-5439393586742557),(9687242798473936,10763603109415485),(-4079545190056918,-2719696793371279),(10763603109415485,11839963420357033),(-2719696793371279,-1359848396685640),(3229080932824645,4305441243766194)]

theorem exactR05LRR : native3View.lookup (270,10362,1,0) = some boxR05LRR := by native_decide

theorem areaR05LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,10362,1,0),boxR05LRR,exactR05LRR,hit⟩

theorem areaR05LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05LR 8 hit with left | right
  · exact areaR05LRL p w left
  · exact areaR05LRR p w right

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05L 5 hit with left | right
  · exact areaR05LL p w left
  · exact areaR05LR p w right

def boxR05R : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,3537118876014220),(-6119317785085377,-5439393586742557),(9687242798473936,10763603109415485),(-5439393586742557,-2719696793371279),(10763603109415485,11839963420357033),(-1359848396685640,0),(2152720621883097,4305441243766194)]

def boxR05RL : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,3537118876014220),(-6119317785085377,-5439393586742557),(9687242798473936,10763603109415485),(-5439393586742557,-4079545190056918),(10763603109415485,11839963420357033),(-1359848396685640,0),(2152720621883097,4305441243766194)]

def boxR05RLL : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,3537118876014220),(-6119317785085377,-5439393586742557),(9687242798473936,10763603109415485),(-5439393586742557,-4079545190056918),(10763603109415485,11839963420357033),(-1359848396685640,0),(2152720621883097,3229080932824645)]

def ruleR05RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 10, 1, 6, 4, 7]⟩,.terminal⟩] .done

theorem geometryR05RLL : EfficientHigh.check ruleR05RLL boxR05RLL = true := by decide +kernel

theorem areaR05RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RLL boxR05RLL).symm.trans geometryR05RLL) hit)

def boxR05RLR : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,3537118876014220),(-6119317785085377,-5439393586742557),(9687242798473936,10763603109415485),(-5439393586742557,-4079545190056918),(10763603109415485,11839963420357033),(-1359848396685640,0),(3229080932824645,4305441243766194)]

theorem exactR05RLR : native3View.lookup (270,10362,2,0) = some boxR05RLR := by native_decide

theorem areaR05RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,10362,2,0),boxR05RLR,exactR05RLR,hit⟩

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05RL 8 hit with left | right
  · exact areaR05RLL p w left
  · exact areaR05RLR p w right

def boxR05RR : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,3537118876014220),(-6119317785085377,-5439393586742557),(9687242798473936,10763603109415485),(-4079545190056918,-2719696793371279),(10763603109415485,11839963420357033),(-1359848396685640,0),(2152720621883097,4305441243766194)]

def boxR05RRL : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,3537118876014220),(-6119317785085377,-5439393586742557),(9687242798473936,10763603109415485),(-4079545190056918,-2719696793371279),(10763603109415485,11839963420357033),(-1359848396685640,0),(2152720621883097,3229080932824645)]

def ruleR05RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 10, 1, 6, 4, 7]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR05RRL : EfficientHigh.check ruleR05RRL boxR05RRL = true := by decide +kernel

theorem areaR05RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RRL boxR05RRL).symm.trans geometryR05RRL) hit)

def boxR05RRR : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,3537118876014220),(-6119317785085377,-5439393586742557),(9687242798473936,10763603109415485),(-4079545190056918,-2719696793371279),(10763603109415485,11839963420357033),(-1359848396685640,0),(3229080932824645,4305441243766194)]

def ruleR05RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 10, 1, 11, 6, 4, 7, 12]⟩,(.rotate 1 .terminal)⟩] (.branch (2,3) .done .done)

theorem geometryR05RRR : EfficientHigh.check ruleR05RRR boxR05RRR = true := by decide +kernel

theorem areaR05RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RRR boxR05RRR).symm.trans geometryR05RRR) hit)

theorem areaR05RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05RR 8 hit with left | right
  · exact areaR05RRL p w left
  · exact areaR05RRR p w right

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05R 5 hit with left | right
  · exact areaR05RL p w left
  · exact areaR05RR p w right

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 7 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (270,10362,0,0) = some boxR05 := by native_decide

def boxR06 : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(3537118876014220,7074237752028440),(-6119317785085377,-5439393586742557),(9687242798473936,10763603109415485),(-5439393586742557,-2719696793371279),(10763603109415485,11839963420357033),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR06L : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(3537118876014220,7074237752028440),(-6119317785085377,-5439393586742557),(9687242798473936,10763603109415485),(-5439393586742557,-2719696793371279),(10763603109415485,11839963420357033),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]

def boxR06LL : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(3537118876014220,7074237752028440),(-6119317785085377,-5439393586742557),(9687242798473936,10763603109415485),(-5439393586742557,-4079545190056918),(10763603109415485,11839963420357033),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]

def boxR06LLL : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(3537118876014220,7074237752028440),(-6119317785085377,-5439393586742557),(9687242798473936,10763603109415485),(-5439393586742557,-4079545190056918),(10763603109415485,11839963420357033),(-2719696793371279,-1359848396685640),(2152720621883097,3229080932824645)]

theorem exactR06LLL : native3View.lookup (270,10362,3,0) = some boxR06LLL := by native_decide

theorem areaR06LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,10362,3,0),boxR06LLL,exactR06LLL,hit⟩

def boxR06LLR : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(3537118876014220,7074237752028440),(-6119317785085377,-5439393586742557),(9687242798473936,10763603109415485),(-5439393586742557,-4079545190056918),(10763603109415485,11839963420357033),(-2719696793371279,-1359848396685640),(3229080932824645,4305441243766194)]

def ruleR06LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR06LLR : EfficientHigh.check ruleR06LLR boxR06LLR = true := by decide +kernel

theorem areaR06LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LLR boxR06LLR).symm.trans geometryR06LLR) hit)

theorem areaR06LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06LL 8 hit with left | right
  · exact areaR06LLL p w left
  · exact areaR06LLR p w right

def boxR06LR : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(3537118876014220,7074237752028440),(-6119317785085377,-5439393586742557),(9687242798473936,10763603109415485),(-4079545190056918,-2719696793371279),(10763603109415485,11839963420357033),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]

def boxR06LRL : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(3537118876014220,7074237752028440),(-6119317785085377,-5439393586742557),(9687242798473936,10763603109415485),(-4079545190056918,-2719696793371279),(10763603109415485,11839963420357033),(-2719696793371279,-1359848396685640),(2152720621883097,3229080932824645)]

theorem exactR06LRL : native3View.lookup (270,10362,4,0) = some boxR06LRL := by native_decide

theorem areaR06LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,10362,4,0),boxR06LRL,exactR06LRL,hit⟩

def boxR06LRR : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(3537118876014220,7074237752028440),(-6119317785085377,-5439393586742557),(9687242798473936,10763603109415485),(-4079545190056918,-2719696793371279),(10763603109415485,11839963420357033),(-2719696793371279,-1359848396685640),(3229080932824645,4305441243766194)]

def ruleR06LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR06LRR : EfficientHigh.check ruleR06LRR boxR06LRR = true := by decide +kernel

theorem areaR06LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LRR boxR06LRR).symm.trans geometryR06LRR) hit)

theorem areaR06LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06LR 8 hit with left | right
  · exact areaR06LRL p w left
  · exact areaR06LRR p w right

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06L 5 hit with left | right
  · exact areaR06LL p w left
  · exact areaR06LR p w right

def boxR06R : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(3537118876014220,7074237752028440),(-6119317785085377,-5439393586742557),(9687242798473936,10763603109415485),(-5439393586742557,-2719696793371279),(10763603109415485,11839963420357033),(-1359848396685640,0),(2152720621883097,4305441243766194)]

def ruleR06R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 10, 1, 11, 6, 4, 7]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR06R : EfficientHigh.check ruleR06R boxR06R = true := by decide +kernel

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06R boxR06R).symm.trans geometryR06R) hit)

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 7 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (270,10362,1,0) = some boxR06 := by native_decide

def boxR07 : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,3537118876014220),(-6119317785085377,-5439393586742557),(9687242798473936,10763603109415485),(-2719696793371279,0),(10763603109415485,11839963420357033),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR07L : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,3537118876014220),(-6119317785085377,-5439393586742557),(9687242798473936,10763603109415485),(-2719696793371279,-1359848396685640),(10763603109415485,11839963420357033),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR07LL : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,3537118876014220),(-6119317785085377,-5439393586742557),(9687242798473936,10763603109415485),(-2719696793371279,-1359848396685640),(10763603109415485,11839963420357033),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]

def boxR07LLL : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,3537118876014220),(-6119317785085377,-5439393586742557),(9687242798473936,10763603109415485),(-2719696793371279,-1359848396685640),(10763603109415485,11839963420357033),(-2719696793371279,-1359848396685640),(2152720621883097,3229080932824645)]

def ruleR07LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 10, 1, 6, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR07LLL : EfficientHigh.check ruleR07LLL boxR07LLL = true := by decide +kernel

theorem areaR07LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LLL boxR07LLL).symm.trans geometryR07LLL) hit)

def boxR07LLR : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,3537118876014220),(-6119317785085377,-5439393586742557),(9687242798473936,10763603109415485),(-2719696793371279,-1359848396685640),(10763603109415485,11839963420357033),(-2719696793371279,-1359848396685640),(3229080932824645,4305441243766194)]

theorem exactR07LLR : native3View.lookup (270,10362,5,0) = some boxR07LLR := by native_decide

theorem areaR07LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,10362,5,0),boxR07LLR,exactR07LLR,hit⟩

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07LL 8 hit with left | right
  · exact areaR07LLL p w left
  · exact areaR07LLR p w right

def boxR07LR : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,3537118876014220),(-6119317785085377,-5439393586742557),(9687242798473936,10763603109415485),(-2719696793371279,-1359848396685640),(10763603109415485,11839963420357033),(-1359848396685640,0),(2152720621883097,4305441243766194)]

def boxR07LRL : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,3537118876014220),(-6119317785085377,-5439393586742557),(9687242798473936,10763603109415485),(-2719696793371279,-1359848396685640),(10763603109415485,11839963420357033),(-1359848396685640,0),(2152720621883097,3229080932824645)]

def ruleR07LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 10, 1, 6, 4, 7, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR07LRL : EfficientHigh.check ruleR07LRL boxR07LRL = true := by decide +kernel

theorem areaR07LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LRL boxR07LRL).symm.trans geometryR07LRL) hit)

def boxR07LRR : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,3537118876014220),(-6119317785085377,-5439393586742557),(9687242798473936,10763603109415485),(-2719696793371279,-1359848396685640),(10763603109415485,11839963420357033),(-1359848396685640,0),(3229080932824645,4305441243766194)]

theorem exactR07LRR : native3View.lookup (270,10362,6,0) = some boxR07LRR := by native_decide

theorem areaR07LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,10362,6,0),boxR07LRR,exactR07LRR,hit⟩

theorem areaR07LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07LR 8 hit with left | right
  · exact areaR07LRL p w left
  · exact areaR07LRR p w right

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07L 7 hit with left | right
  · exact areaR07LL p w left
  · exact areaR07LR p w right

def boxR07R : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,3537118876014220),(-6119317785085377,-5439393586742557),(9687242798473936,10763603109415485),(-1359848396685640,0),(10763603109415485,11839963420357033),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR07RL : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,3537118876014220),(-6119317785085377,-5439393586742557),(9687242798473936,10763603109415485),(-1359848396685640,0),(10763603109415485,11839963420357033),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]

def ruleR07RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 10, 1, 6, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR07RL : EfficientHigh.check ruleR07RL boxR07RL = true := by decide +kernel

theorem areaR07RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RL boxR07RL).symm.trans geometryR07RL) hit)

def boxR07RR : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,3537118876014220),(-6119317785085377,-5439393586742557),(9687242798473936,10763603109415485),(-1359848396685640,0),(10763603109415485,11839963420357033),(-1359848396685640,0),(2152720621883097,4305441243766194)]

def boxR07RRL : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,3537118876014220),(-6119317785085377,-5439393586742557),(9687242798473936,10763603109415485),(-1359848396685640,0),(10763603109415485,11839963420357033),(-1359848396685640,0),(2152720621883097,3229080932824645)]

def ruleR07RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 10, 1, 6, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR07RRL : EfficientHigh.check ruleR07RRL boxR07RRL = true := by decide +kernel

theorem areaR07RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RRL boxR07RRL).symm.trans geometryR07RRL) hit)

def boxR07RRR : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,3537118876014220),(-6119317785085377,-5439393586742557),(9687242798473936,10763603109415485),(-1359848396685640,0),(10763603109415485,11839963420357033),(-1359848396685640,0),(3229080932824645,4305441243766194)]

theorem exactR07RRR : native3View.lookup (270,10362,7,0) = some boxR07RRR := by native_decide

theorem areaR07RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,10362,7,0),boxR07RRR,exactR07RRR,hit⟩

theorem areaR07RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07RR 8 hit with left | right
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

theorem source_R07 : hybridView.lookup (270,10362,3,0) = some boxR07 := by native_decide

def boxR08 : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(3537118876014220,7074237752028440),(-6119317785085377,-5439393586742557),(9687242798473936,10763603109415485),(-2719696793371279,0),(10763603109415485,11839963420357033),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR08L : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(3537118876014220,7074237752028440),(-6119317785085377,-5439393586742557),(9687242798473936,10763603109415485),(-2719696793371279,-1359848396685640),(10763603109415485,11839963420357033),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR08LL : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(3537118876014220,7074237752028440),(-6119317785085377,-5439393586742557),(9687242798473936,10763603109415485),(-2719696793371279,-1359848396685640),(10763603109415485,11839963420357033),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]

def boxR08LLL : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(3537118876014220,7074237752028440),(-6119317785085377,-5439393586742557),(9687242798473936,10763603109415485),(-2719696793371279,-1359848396685640),(10763603109415485,11839963420357033),(-2719696793371279,-1359848396685640),(2152720621883097,3229080932824645)]

theorem exactR08LLL : native3View.lookup (270,10362,8,0) = some boxR08LLL := by native_decide

theorem areaR08LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,10362,8,0),boxR08LLL,exactR08LLL,hit⟩

def boxR08LLR : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(3537118876014220,7074237752028440),(-6119317785085377,-5439393586742557),(9687242798473936,10763603109415485),(-2719696793371279,-1359848396685640),(10763603109415485,11839963420357033),(-2719696793371279,-1359848396685640),(3229080932824645,4305441243766194)]

theorem exactR08LLR : native3View.lookup (270,10362,9,0) = some boxR08LLR := by native_decide

theorem areaR08LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,10362,9,0),boxR08LLR,exactR08LLR,hit⟩

theorem areaR08LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08LL 8 hit with left | right
  · exact areaR08LLL p w left
  · exact areaR08LLR p w right

def boxR08LR : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(3537118876014220,7074237752028440),(-6119317785085377,-5439393586742557),(9687242798473936,10763603109415485),(-2719696793371279,-1359848396685640),(10763603109415485,11839963420357033),(-1359848396685640,0),(2152720621883097,4305441243766194)]

def boxR08LRL : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(3537118876014220,7074237752028440),(-6119317785085377,-5439393586742557),(9687242798473936,10763603109415485),(-2719696793371279,-1359848396685640),(10763603109415485,11839963420357033),(-1359848396685640,0),(2152720621883097,3229080932824645)]

theorem exactR08LRL : native3View.lookup (270,10362,10,0) = some boxR08LRL := by native_decide

theorem areaR08LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,10362,10,0),boxR08LRL,exactR08LRL,hit⟩

def boxR08LRR : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(3537118876014220,7074237752028440),(-6119317785085377,-5439393586742557),(9687242798473936,10763603109415485),(-2719696793371279,-1359848396685640),(10763603109415485,11839963420357033),(-1359848396685640,0),(3229080932824645,4305441243766194)]

def ruleR08LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR08LRR : EfficientHigh.check ruleR08LRR boxR08LRR = true := by decide +kernel

theorem areaR08LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LRR boxR08LRR).symm.trans geometryR08LRR) hit)

theorem areaR08LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08LR 8 hit with left | right
  · exact areaR08LRL p w left
  · exact areaR08LRR p w right

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08L 7 hit with left | right
  · exact areaR08LL p w left
  · exact areaR08LR p w right

def boxR08R : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(3537118876014220,7074237752028440),(-6119317785085377,-5439393586742557),(9687242798473936,10763603109415485),(-1359848396685640,0),(10763603109415485,11839963420357033),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR08RL : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(3537118876014220,7074237752028440),(-6119317785085377,-5439393586742557),(9687242798473936,10763603109415485),(-1359848396685640,0),(10763603109415485,11839963420357033),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]

def boxR08RLL : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(3537118876014220,7074237752028440),(-6119317785085377,-5439393586742557),(9687242798473936,10763603109415485),(-1359848396685640,0),(10763603109415485,11839963420357033),(-2719696793371279,-1359848396685640),(2152720621883097,3229080932824645)]

theorem exactR08RLL : native3View.lookup (270,10362,11,0) = some boxR08RLL := by native_decide

theorem areaR08RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,10362,11,0),boxR08RLL,exactR08RLL,hit⟩

def boxR08RLR : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(3537118876014220,7074237752028440),(-6119317785085377,-5439393586742557),(9687242798473936,10763603109415485),(-1359848396685640,0),(10763603109415485,11839963420357033),(-2719696793371279,-1359848396685640),(3229080932824645,4305441243766194)]

def ruleR08RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 10, 1, 6, 4, 12]⟩,(.rotate 5 .terminal)⟩] (.branch (2,3) .done (.branch (1,0) .done .done))

theorem geometryR08RLR : EfficientHigh.check ruleR08RLR boxR08RLR = true := by decide +kernel

theorem areaR08RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RLR boxR08RLR).symm.trans geometryR08RLR) hit)

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08RL 8 hit with left | right
  · exact areaR08RLL p w left
  · exact areaR08RLR p w right

def boxR08RR : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(3537118876014220,7074237752028440),(-6119317785085377,-5439393586742557),(9687242798473936,10763603109415485),(-1359848396685640,0),(10763603109415485,11839963420357033),(-1359848396685640,0),(2152720621883097,4305441243766194)]

def ruleR08RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 10, 1, 11, 6, 4]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR08RR : EfficientHigh.check ruleR08RR boxR08RR = true := by decide +kernel

theorem areaR08RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RR boxR08RR).symm.trans geometryR08RR) hit)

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

theorem source_R08 : hybridView.lookup (270,10362,4,0) = some boxR08 := by native_decide

def boxR09 : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,7074237752028440),(-2719696793371279,0),(9149062643003162,9687242798473936),(-5439393586742557,-2719696793371279),(10763603109415485,11839963420357033),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR09L : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,3537118876014220),(-2719696793371279,0),(9149062643003162,9687242798473936),(-5439393586742557,-2719696793371279),(10763603109415485,11839963420357033),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR09LL : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,3537118876014220),(-2719696793371279,-1359848396685640),(9149062643003162,9687242798473936),(-5439393586742557,-2719696793371279),(10763603109415485,11839963420357033),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR09LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[7, 0, 2, 5, 1, 6, 4]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩] (.branch (0,3) (.branch (1,1) (.branch (1,3) .done (.branch (0,1) .done .done)) .done) .done)

theorem geometryR09LL : EfficientHigh.check ruleR09LL boxR09LL = true := by decide +kernel

theorem areaR09LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LL boxR09LL).symm.trans geometryR09LL) hit)

def boxR09LR : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,3537118876014220),(-1359848396685640,0),(9149062643003162,9687242798473936),(-5439393586742557,-2719696793371279),(10763603109415485,11839963420357033),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR09LRL : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,3537118876014220),(-1359848396685640,0),(9149062643003162,9687242798473936),(-5439393586742557,-2719696793371279),(10763603109415485,11839963420357033),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]

theorem exactR09LRL : native3View.lookup (270,10370,0,0) = some boxR09LRL := by native_decide

theorem areaR09LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,10370,0,0),boxR09LRL,exactR09LRL,hit⟩

def boxR09LRR : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,3537118876014220),(-1359848396685640,0),(9149062643003162,9687242798473936),(-5439393586742557,-2719696793371279),(10763603109415485,11839963420357033),(-1359848396685640,0),(2152720621883097,4305441243766194)]

theorem exactR09LRR : native3View.lookup (270,10370,1,0) = some boxR09LRR := by native_decide

theorem areaR09LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,10370,1,0),boxR09LRR,exactR09LRR,hit⟩

theorem areaR09LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09LR 7 hit with left | right
  · exact areaR09LRL p w left
  · exact areaR09LRR p w right

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09L 3 hit with left | right
  · exact areaR09LL p w left
  · exact areaR09LR p w right

def boxR09R : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(3537118876014220,7074237752028440),(-2719696793371279,0),(9149062643003162,9687242798473936),(-5439393586742557,-2719696793371279),(10763603109415485,11839963420357033),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR09RL : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(3537118876014220,7074237752028440),(-2719696793371279,-1359848396685640),(9149062643003162,9687242798473936),(-5439393586742557,-2719696793371279),(10763603109415485,11839963420357033),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR09RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[7, 0, 2, 5, 1, 6, 4]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩] (.branch (0,3) (.branch (1,1) (.branch (1,3) .done (.branch (0,1) .done .done)) .done) .done)

theorem geometryR09RL : EfficientHigh.check ruleR09RL boxR09RL = true := by decide +kernel

theorem areaR09RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RL boxR09RL).symm.trans geometryR09RL) hit)

def boxR09RR : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(3537118876014220,7074237752028440),(-1359848396685640,0),(9149062643003162,9687242798473936),(-5439393586742557,-2719696793371279),(10763603109415485,11839963420357033),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR09RRL : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(3537118876014220,7074237752028440),(-1359848396685640,0),(9149062643003162,9687242798473936),(-5439393586742557,-2719696793371279),(10763603109415485,11839963420357033),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]

theorem exactR09RRL : native3View.lookup (270,10370,2,0) = some boxR09RRL := by native_decide

theorem areaR09RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,10370,2,0),boxR09RRL,exactR09RRL,hit⟩

def boxR09RRR : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(3537118876014220,7074237752028440),(-1359848396685640,0),(9149062643003162,9687242798473936),(-5439393586742557,-2719696793371279),(10763603109415485,11839963420357033),(-1359848396685640,0),(2152720621883097,4305441243766194)]

theorem exactR09RRR : native3View.lookup (270,10370,3,0) = some boxR09RRR := by native_decide

theorem areaR09RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,10370,3,0),boxR09RRR,exactR09RRR,hit⟩

theorem areaR09RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09RR 7 hit with left | right
  · exact areaR09RRL p w left
  · exact areaR09RRR p w right

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09R 3 hit with left | right
  · exact areaR09RL p w left
  · exact areaR09RR p w right

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 2 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (270,10370,0,0) = some boxR09 := by native_decide

def boxR10 : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,3537118876014220),(-5439393586742557,-4079545190056918),(9687242798473936,10763603109415485),(-8159090380113836,-5439393586742557),(10763603109415485,11839963420357033),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR10L : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,3537118876014220),(-5439393586742557,-4079545190056918),(9687242798473936,10763603109415485),(-8159090380113836,-6799241983428197),(10763603109415485,11839963420357033),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR10LL : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,3537118876014220),(-5439393586742557,-4079545190056918),(9687242798473936,10763603109415485),(-8159090380113836,-6799241983428197),(10763603109415485,11839963420357033),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]

def boxR10LLL : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,3537118876014220),(-5439393586742557,-4079545190056918),(9687242798473936,10763603109415485),(-8159090380113836,-6799241983428197),(10763603109415485,11839963420357033),(-2719696793371279,-1359848396685640),(2152720621883097,3229080932824645)]

def ruleR10LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 10, 1, 4, 7]⟩,.terminal⟩] .done

theorem geometryR10LLL : EfficientHigh.check ruleR10LLL boxR10LLL = true := by decide +kernel

theorem areaR10LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LLL boxR10LLL).symm.trans geometryR10LLL) hit)

def boxR10LLR : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,3537118876014220),(-5439393586742557,-4079545190056918),(9687242798473936,10763603109415485),(-8159090380113836,-6799241983428197),(10763603109415485,11839963420357033),(-2719696793371279,-1359848396685640),(3229080932824645,4305441243766194)]

theorem exactR10LLR : native3View.lookup (270,10374,0,0) = some boxR10LLR := by native_decide

theorem areaR10LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,10374,0,0),boxR10LLR,exactR10LLR,hit⟩

theorem areaR10LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10LL 8 hit with left | right
  · exact areaR10LLL p w left
  · exact areaR10LLR p w right

def boxR10LR : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,3537118876014220),(-5439393586742557,-4079545190056918),(9687242798473936,10763603109415485),(-8159090380113836,-6799241983428197),(10763603109415485,11839963420357033),(-1359848396685640,0),(2152720621883097,4305441243766194)]

def boxR10LRL : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,3537118876014220),(-5439393586742557,-4079545190056918),(9687242798473936,10763603109415485),(-8159090380113836,-6799241983428197),(10763603109415485,11839963420357033),(-1359848396685640,0),(2152720621883097,3229080932824645)]

def ruleR10LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 10, 1, 4, 7]⟩,.terminal⟩] .done

theorem geometryR10LRL : EfficientHigh.check ruleR10LRL boxR10LRL = true := by decide +kernel

theorem areaR10LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LRL boxR10LRL).symm.trans geometryR10LRL) hit)

def boxR10LRR : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,3537118876014220),(-5439393586742557,-4079545190056918),(9687242798473936,10763603109415485),(-8159090380113836,-6799241983428197),(10763603109415485,11839963420357033),(-1359848396685640,0),(3229080932824645,4305441243766194)]

def ruleR10LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 4, 7]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR10LRR : EfficientHigh.check ruleR10LRR boxR10LRR = true := by decide +kernel

theorem areaR10LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LRR boxR10LRR).symm.trans geometryR10LRR) hit)

theorem areaR10LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10LR 8 hit with left | right
  · exact areaR10LRL p w left
  · exact areaR10LRR p w right

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10L 7 hit with left | right
  · exact areaR10LL p w left
  · exact areaR10LR p w right

def boxR10R : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,3537118876014220),(-5439393586742557,-4079545190056918),(9687242798473936,10763603109415485),(-6799241983428197,-5439393586742557),(10763603109415485,11839963420357033),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR10RL : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,3537118876014220),(-5439393586742557,-4079545190056918),(9687242798473936,10763603109415485),(-6799241983428197,-5439393586742557),(10763603109415485,11839963420357033),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]

def boxR10RLL : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,3537118876014220),(-5439393586742557,-4079545190056918),(9687242798473936,10763603109415485),(-6799241983428197,-5439393586742557),(10763603109415485,11839963420357033),(-2719696793371279,-1359848396685640),(2152720621883097,3229080932824645)]

def ruleR10RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 10, 1, 6, 4, 7, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR10RLL : EfficientHigh.check ruleR10RLL boxR10RLL = true := by decide +kernel

theorem areaR10RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RLL boxR10RLL).symm.trans geometryR10RLL) hit)

def boxR10RLR : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,3537118876014220),(-5439393586742557,-4079545190056918),(9687242798473936,10763603109415485),(-6799241983428197,-5439393586742557),(10763603109415485,11839963420357033),(-2719696793371279,-1359848396685640),(3229080932824645,4305441243766194)]

theorem exactR10RLR : native3View.lookup (270,10374,1,0) = some boxR10RLR := by native_decide

theorem areaR10RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,10374,1,0),boxR10RLR,exactR10RLR,hit⟩

theorem areaR10RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10RL 8 hit with left | right
  · exact areaR10RLL p w left
  · exact areaR10RLR p w right

def boxR10RR : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,3537118876014220),(-5439393586742557,-4079545190056918),(9687242798473936,10763603109415485),(-6799241983428197,-5439393586742557),(10763603109415485,11839963420357033),(-1359848396685640,0),(2152720621883097,4305441243766194)]

def boxR10RRL : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,3537118876014220),(-5439393586742557,-4079545190056918),(9687242798473936,10763603109415485),(-6799241983428197,-5439393586742557),(10763603109415485,11839963420357033),(-1359848396685640,0),(2152720621883097,3229080932824645)]

def ruleR10RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 10, 1, 6, 4, 7]⟩,.terminal⟩] .done

theorem geometryR10RRL : EfficientHigh.check ruleR10RRL boxR10RRL = true := by decide +kernel

theorem areaR10RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RRL boxR10RRL).symm.trans geometryR10RRL) hit)

def boxR10RRR : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,3537118876014220),(-5439393586742557,-4079545190056918),(9687242798473936,10763603109415485),(-6799241983428197,-5439393586742557),(10763603109415485,11839963420357033),(-1359848396685640,0),(3229080932824645,4305441243766194)]

theorem exactR10RRR : native3View.lookup (270,10374,2,0) = some boxR10RRR := by native_decide

theorem areaR10RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,10374,2,0),boxR10RRR,exactR10RRR,hit⟩

theorem areaR10RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10RR 8 hit with left | right
  · exact areaR10RRL p w left
  · exact areaR10RRR p w right

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10R 7 hit with left | right
  · exact areaR10RL p w left
  · exact areaR10RR p w right

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 5 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (270,10374,1,0) = some boxR10 := by native_decide

def boxR11 : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(3537118876014220,7074237752028440),(-5439393586742557,-4079545190056918),(9687242798473936,10763603109415485),(-8159090380113836,-5439393586742557),(10763603109415485,11839963420357033),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR11L : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(3537118876014220,7074237752028440),(-5439393586742557,-4079545190056918),(9687242798473936,10763603109415485),(-8159090380113836,-6799241983428197),(10763603109415485,11839963420357033),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR11LL : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(3537118876014220,7074237752028440),(-5439393586742557,-4079545190056918),(9687242798473936,10763603109415485),(-8159090380113836,-6799241983428197),(10763603109415485,11839963420357033),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]

def boxR11LLL : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(3537118876014220,7074237752028440),(-5439393586742557,-4079545190056918),(9687242798473936,10763603109415485),(-8159090380113836,-6799241983428197),(10763603109415485,11839963420357033),(-2719696793371279,-1359848396685640),(2152720621883097,3229080932824645)]

theorem exactR11LLL : native3View.lookup (270,10374,3,0) = some boxR11LLL := by native_decide

theorem areaR11LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,10374,3,0),boxR11LLL,exactR11LLL,hit⟩

def boxR11LLR : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(3537118876014220,7074237752028440),(-5439393586742557,-4079545190056918),(9687242798473936,10763603109415485),(-8159090380113836,-6799241983428197),(10763603109415485,11839963420357033),(-2719696793371279,-1359848396685640),(3229080932824645,4305441243766194)]

def ruleR11LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 10, 1, 11, 4, 7]⟩,(.rotate 7 .terminal)⟩] (.branch (1,0) .done (.branch (2,0) .done .done))

theorem geometryR11LLR : EfficientHigh.check ruleR11LLR boxR11LLR = true := by decide +kernel

theorem areaR11LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LLR boxR11LLR).symm.trans geometryR11LLR) hit)

theorem areaR11LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11LL 8 hit with left | right
  · exact areaR11LLL p w left
  · exact areaR11LLR p w right

def boxR11LR : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(3537118876014220,7074237752028440),(-5439393586742557,-4079545190056918),(9687242798473936,10763603109415485),(-8159090380113836,-6799241983428197),(10763603109415485,11839963420357033),(-1359848396685640,0),(2152720621883097,4305441243766194)]

def ruleR11LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 10, 1, 11, 4, 7]⟩,(.rotate 7 .terminal)⟩] .done

theorem geometryR11LR : EfficientHigh.check ruleR11LR boxR11LR = true := by decide +kernel

theorem areaR11LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LR boxR11LR).symm.trans geometryR11LR) hit)

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11L 7 hit with left | right
  · exact areaR11LL p w left
  · exact areaR11LR p w right

def boxR11R : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(3537118876014220,7074237752028440),(-5439393586742557,-4079545190056918),(9687242798473936,10763603109415485),(-6799241983428197,-5439393586742557),(10763603109415485,11839963420357033),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR11RL : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(3537118876014220,7074237752028440),(-5439393586742557,-4079545190056918),(9687242798473936,10763603109415485),(-6799241983428197,-5439393586742557),(10763603109415485,11839963420357033),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]

def boxR11RLL : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(3537118876014220,7074237752028440),(-5439393586742557,-4079545190056918),(9687242798473936,10763603109415485),(-6799241983428197,-5439393586742557),(10763603109415485,11839963420357033),(-2719696793371279,-1359848396685640),(2152720621883097,3229080932824645)]

theorem exactR11RLL : native3View.lookup (270,10374,4,0) = some boxR11RLL := by native_decide

theorem areaR11RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,10374,4,0),boxR11RLL,exactR11RLL,hit⟩

def boxR11RLR : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(3537118876014220,7074237752028440),(-5439393586742557,-4079545190056918),(9687242798473936,10763603109415485),(-6799241983428197,-5439393586742557),(10763603109415485,11839963420357033),(-2719696793371279,-1359848396685640),(3229080932824645,4305441243766194)]

theorem exactR11RLR : native3View.lookup (270,10374,5,0) = some boxR11RLR := by native_decide

theorem areaR11RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,10374,5,0),boxR11RLR,exactR11RLR,hit⟩

theorem areaR11RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11RL 8 hit with left | right
  · exact areaR11RLL p w left
  · exact areaR11RLR p w right

def boxR11RR : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(3537118876014220,7074237752028440),(-5439393586742557,-4079545190056918),(9687242798473936,10763603109415485),(-6799241983428197,-5439393586742557),(10763603109415485,11839963420357033),(-1359848396685640,0),(2152720621883097,4305441243766194)]

def boxR11RRL : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(3537118876014220,7074237752028440),(-5439393586742557,-4079545190056918),(9687242798473936,10763603109415485),(-6799241983428197,-5439393586742557),(10763603109415485,11839963420357033),(-1359848396685640,0),(2152720621883097,3229080932824645)]

theorem exactR11RRL : native3View.lookup (270,10374,6,0) = some boxR11RRL := by native_decide

theorem areaR11RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,10374,6,0),boxR11RRL,exactR11RRL,hit⟩

def boxR11RRR : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(3537118876014220,7074237752028440),(-5439393586742557,-4079545190056918),(9687242798473936,10763603109415485),(-6799241983428197,-5439393586742557),(10763603109415485,11839963420357033),(-1359848396685640,0),(3229080932824645,4305441243766194)]

def ruleR11RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 10, 1, 11, 4, 7]⟩,(.rotate 5 .terminal)⟩] (.branch (1,0) .done (.branch (2,0) .done .done))

theorem geometryR11RRR : EfficientHigh.check ruleR11RRR boxR11RRR = true := by decide +kernel

theorem areaR11RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RRR boxR11RRR).symm.trans geometryR11RRR) hit)

theorem areaR11RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11RR 8 hit with left | right
  · exact areaR11RRL p w left
  · exact areaR11RRR p w right

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11R 7 hit with left | right
  · exact areaR11RL p w left
  · exact areaR11RR p w right

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 5 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (270,10374,2,0) = some boxR11 := by native_decide

def boxR12 : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,3537118876014220),(-5439393586742557,-4079545190056918),(9687242798473936,10763603109415485),(-5439393586742557,-2719696793371279),(10763603109415485,11839963420357033),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR12L : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,3537118876014220),(-5439393586742557,-4079545190056918),(9687242798473936,10763603109415485),(-5439393586742557,-2719696793371279),(10763603109415485,11839963420357033),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]

def boxR12LL : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,3537118876014220),(-5439393586742557,-4079545190056918),(9687242798473936,10763603109415485),(-5439393586742557,-4079545190056918),(10763603109415485,11839963420357033),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]

def boxR12LLL : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,3537118876014220),(-5439393586742557,-4079545190056918),(9687242798473936,10763603109415485),(-5439393586742557,-4079545190056918),(10763603109415485,11839963420357033),(-2719696793371279,-1359848396685640),(2152720621883097,3229080932824645)]

def ruleR12LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 10, 1, 6, 4, 7, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR12LLL : EfficientHigh.check ruleR12LLL boxR12LLL = true := by decide +kernel

theorem areaR12LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LLL boxR12LLL).symm.trans geometryR12LLL) hit)

def boxR12LLR : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,3537118876014220),(-5439393586742557,-4079545190056918),(9687242798473936,10763603109415485),(-5439393586742557,-4079545190056918),(10763603109415485,11839963420357033),(-2719696793371279,-1359848396685640),(3229080932824645,4305441243766194)]

theorem exactR12LLR : native3View.lookup (270,10375,0,0) = some boxR12LLR := by native_decide

theorem areaR12LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,10375,0,0),boxR12LLR,exactR12LLR,hit⟩

theorem areaR12LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12LL 8 hit with left | right
  · exact areaR12LLL p w left
  · exact areaR12LLR p w right

def boxR12LR : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,3537118876014220),(-5439393586742557,-4079545190056918),(9687242798473936,10763603109415485),(-4079545190056918,-2719696793371279),(10763603109415485,11839963420357033),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]

def boxR12LRL : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,3537118876014220),(-5439393586742557,-4079545190056918),(9687242798473936,10763603109415485),(-4079545190056918,-2719696793371279),(10763603109415485,11839963420357033),(-2719696793371279,-1359848396685640),(2152720621883097,3229080932824645)]

def ruleR12LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 10, 1, 6, 4, 7, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR12LRL : EfficientHigh.check ruleR12LRL boxR12LRL = true := by decide +kernel

theorem areaR12LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LRL boxR12LRL).symm.trans geometryR12LRL) hit)

def boxR12LRR : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,3537118876014220),(-5439393586742557,-4079545190056918),(9687242798473936,10763603109415485),(-4079545190056918,-2719696793371279),(10763603109415485,11839963420357033),(-2719696793371279,-1359848396685640),(3229080932824645,4305441243766194)]

theorem exactR12LRR : native3View.lookup (270,10375,1,0) = some boxR12LRR := by native_decide

theorem areaR12LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,10375,1,0),boxR12LRR,exactR12LRR,hit⟩

theorem areaR12LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12LR 8 hit with left | right
  · exact areaR12LRL p w left
  · exact areaR12LRR p w right

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12L 5 hit with left | right
  · exact areaR12LL p w left
  · exact areaR12LR p w right

def boxR12R : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,3537118876014220),(-5439393586742557,-4079545190056918),(9687242798473936,10763603109415485),(-5439393586742557,-2719696793371279),(10763603109415485,11839963420357033),(-1359848396685640,0),(2152720621883097,4305441243766194)]

def boxR12RL : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,3537118876014220),(-5439393586742557,-4079545190056918),(9687242798473936,10763603109415485),(-5439393586742557,-4079545190056918),(10763603109415485,11839963420357033),(-1359848396685640,0),(2152720621883097,4305441243766194)]

def boxR12RLL : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,3537118876014220),(-5439393586742557,-4079545190056918),(9687242798473936,10763603109415485),(-5439393586742557,-4079545190056918),(10763603109415485,11839963420357033),(-1359848396685640,0),(2152720621883097,3229080932824645)]

def ruleR12RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 10, 1, 6, 4, 7]⟩,.terminal⟩] .done

theorem geometryR12RLL : EfficientHigh.check ruleR12RLL boxR12RLL = true := by decide +kernel

theorem areaR12RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RLL boxR12RLL).symm.trans geometryR12RLL) hit)

def boxR12RLR : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,3537118876014220),(-5439393586742557,-4079545190056918),(9687242798473936,10763603109415485),(-5439393586742557,-4079545190056918),(10763603109415485,11839963420357033),(-1359848396685640,0),(3229080932824645,4305441243766194)]

theorem exactR12RLR : native3View.lookup (270,10375,2,0) = some boxR12RLR := by native_decide

theorem areaR12RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,10375,2,0),boxR12RLR,exactR12RLR,hit⟩

theorem areaR12RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12RL 8 hit with left | right
  · exact areaR12RLL p w left
  · exact areaR12RLR p w right

def boxR12RR : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,3537118876014220),(-5439393586742557,-4079545190056918),(9687242798473936,10763603109415485),(-4079545190056918,-2719696793371279),(10763603109415485,11839963420357033),(-1359848396685640,0),(2152720621883097,4305441243766194)]

def boxR12RRL : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,3537118876014220),(-5439393586742557,-4079545190056918),(9687242798473936,10763603109415485),(-4079545190056918,-2719696793371279),(10763603109415485,11839963420357033),(-1359848396685640,0),(2152720621883097,3229080932824645)]

def ruleR12RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 10, 1, 6, 4, 7]⟩,.terminal⟩] .done

theorem geometryR12RRL : EfficientHigh.check ruleR12RRL boxR12RRL = true := by decide +kernel

theorem areaR12RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RRL boxR12RRL).symm.trans geometryR12RRL) hit)

def boxR12RRR : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,3537118876014220),(-5439393586742557,-4079545190056918),(9687242798473936,10763603109415485),(-4079545190056918,-2719696793371279),(10763603109415485,11839963420357033),(-1359848396685640,0),(3229080932824645,4305441243766194)]

def ruleR12RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 10, 1, 11, 6, 4, 7, 12]⟩,(.rotate 1 .terminal)⟩] (.branch (2,3) .done .done)

theorem geometryR12RRR : EfficientHigh.check ruleR12RRR boxR12RRR = true := by decide +kernel

theorem areaR12RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RRR boxR12RRR).symm.trans geometryR12RRR) hit)

theorem areaR12RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12RR 8 hit with left | right
  · exact areaR12RRL p w left
  · exact areaR12RRR p w right

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12R 5 hit with left | right
  · exact areaR12RL p w left
  · exact areaR12RR p w right

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 7 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (270,10375,0,0) = some boxR12 := by native_decide

def boxR13 : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(3537118876014220,7074237752028440),(-5439393586742557,-4079545190056918),(9687242798473936,10763603109415485),(-5439393586742557,-2719696793371279),(10763603109415485,11839963420357033),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR13L : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(3537118876014220,7074237752028440),(-5439393586742557,-4079545190056918),(9687242798473936,10763603109415485),(-5439393586742557,-2719696793371279),(10763603109415485,11839963420357033),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]

def boxR13LL : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(3537118876014220,7074237752028440),(-5439393586742557,-4079545190056918),(9687242798473936,10763603109415485),(-5439393586742557,-4079545190056918),(10763603109415485,11839963420357033),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]

def boxR13LLL : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(3537118876014220,7074237752028440),(-5439393586742557,-4079545190056918),(9687242798473936,10763603109415485),(-5439393586742557,-4079545190056918),(10763603109415485,11839963420357033),(-2719696793371279,-1359848396685640),(2152720621883097,3229080932824645)]

theorem exactR13LLL : native3View.lookup (270,10375,3,0) = some boxR13LLL := by native_decide

theorem areaR13LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,10375,3,0),boxR13LLL,exactR13LLL,hit⟩

def boxR13LLR : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(3537118876014220,7074237752028440),(-5439393586742557,-4079545190056918),(9687242798473936,10763603109415485),(-5439393586742557,-4079545190056918),(10763603109415485,11839963420357033),(-2719696793371279,-1359848396685640),(3229080932824645,4305441243766194)]

def ruleR13LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR13LLR : EfficientHigh.check ruleR13LLR boxR13LLR = true := by decide +kernel

theorem areaR13LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LLR boxR13LLR).symm.trans geometryR13LLR) hit)

theorem areaR13LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13LL 8 hit with left | right
  · exact areaR13LLL p w left
  · exact areaR13LLR p w right

def boxR13LR : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(3537118876014220,7074237752028440),(-5439393586742557,-4079545190056918),(9687242798473936,10763603109415485),(-4079545190056918,-2719696793371279),(10763603109415485,11839963420357033),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]

def boxR13LRL : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(3537118876014220,7074237752028440),(-5439393586742557,-4079545190056918),(9687242798473936,10763603109415485),(-4079545190056918,-2719696793371279),(10763603109415485,11839963420357033),(-2719696793371279,-1359848396685640),(2152720621883097,3229080932824645)]

theorem exactR13LRL : native3View.lookup (270,10375,4,0) = some boxR13LRL := by native_decide

theorem areaR13LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,10375,4,0),boxR13LRL,exactR13LRL,hit⟩

def boxR13LRR : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(3537118876014220,7074237752028440),(-5439393586742557,-4079545190056918),(9687242798473936,10763603109415485),(-4079545190056918,-2719696793371279),(10763603109415485,11839963420357033),(-2719696793371279,-1359848396685640),(3229080932824645,4305441243766194)]

def ruleR13LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR13LRR : EfficientHigh.check ruleR13LRR boxR13LRR = true := by decide +kernel

theorem areaR13LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LRR boxR13LRR).symm.trans geometryR13LRR) hit)

theorem areaR13LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13LR 8 hit with left | right
  · exact areaR13LRL p w left
  · exact areaR13LRR p w right

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13L 5 hit with left | right
  · exact areaR13LL p w left
  · exact areaR13LR p w right

def boxR13R : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(3537118876014220,7074237752028440),(-5439393586742557,-4079545190056918),(9687242798473936,10763603109415485),(-5439393586742557,-2719696793371279),(10763603109415485,11839963420357033),(-1359848396685640,0),(2152720621883097,4305441243766194)]

def ruleR13R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 10, 1, 11, 6, 4, 7]⟩,(.rotate 8 .terminal)⟩] .done

theorem geometryR13R : EfficientHigh.check ruleR13R boxR13R = true := by decide +kernel

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13R boxR13R).symm.trans geometryR13R) hit)

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 7 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (270,10375,1,0) = some boxR13 := by native_decide

def boxR14 : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,3537118876014220),(-5439393586742557,-4079545190056918),(9687242798473936,10763603109415485),(-2719696793371279,0),(10763603109415485,11839963420357033),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR14L : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,3537118876014220),(-5439393586742557,-4079545190056918),(9687242798473936,10763603109415485),(-2719696793371279,-1359848396685640),(10763603109415485,11839963420357033),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR14LL : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,3537118876014220),(-5439393586742557,-4079545190056918),(9687242798473936,10763603109415485),(-2719696793371279,-1359848396685640),(10763603109415485,11839963420357033),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]

def boxR14LLL : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,3537118876014220),(-5439393586742557,-4079545190056918),(9687242798473936,10763603109415485),(-2719696793371279,-1359848396685640),(10763603109415485,11839963420357033),(-2719696793371279,-1359848396685640),(2152720621883097,3229080932824645)]

def ruleR14LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 10, 1, 6, 4, 7, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR14LLL : EfficientHigh.check ruleR14LLL boxR14LLL = true := by decide +kernel

theorem areaR14LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LLL boxR14LLL).symm.trans geometryR14LLL) hit)

def boxR14LLR : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,3537118876014220),(-5439393586742557,-4079545190056918),(9687242798473936,10763603109415485),(-2719696793371279,-1359848396685640),(10763603109415485,11839963420357033),(-2719696793371279,-1359848396685640),(3229080932824645,4305441243766194)]

theorem exactR14LLR : native3View.lookup (270,10375,5,0) = some boxR14LLR := by native_decide

theorem areaR14LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,10375,5,0),boxR14LLR,exactR14LLR,hit⟩

theorem areaR14LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14LL 8 hit with left | right
  · exact areaR14LLL p w left
  · exact areaR14LLR p w right

def boxR14LR : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,3537118876014220),(-5439393586742557,-4079545190056918),(9687242798473936,10763603109415485),(-2719696793371279,-1359848396685640),(10763603109415485,11839963420357033),(-1359848396685640,0),(2152720621883097,4305441243766194)]

def boxR14LRL : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,3537118876014220),(-5439393586742557,-4079545190056918),(9687242798473936,10763603109415485),(-2719696793371279,-1359848396685640),(10763603109415485,11839963420357033),(-1359848396685640,0),(2152720621883097,3229080932824645)]

def ruleR14LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 10, 1, 6, 4, 7, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR14LRL : EfficientHigh.check ruleR14LRL boxR14LRL = true := by decide +kernel

theorem areaR14LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LRL boxR14LRL).symm.trans geometryR14LRL) hit)

def boxR14LRR : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,3537118876014220),(-5439393586742557,-4079545190056918),(9687242798473936,10763603109415485),(-2719696793371279,-1359848396685640),(10763603109415485,11839963420357033),(-1359848396685640,0),(3229080932824645,4305441243766194)]

theorem exactR14LRR : native3View.lookup (270,10375,6,0) = some boxR14LRR := by native_decide

theorem areaR14LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,10375,6,0),boxR14LRR,exactR14LRR,hit⟩

theorem areaR14LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14LR 8 hit with left | right
  · exact areaR14LRL p w left
  · exact areaR14LRR p w right

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14L 7 hit with left | right
  · exact areaR14LL p w left
  · exact areaR14LR p w right

def boxR14R : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,3537118876014220),(-5439393586742557,-4079545190056918),(9687242798473936,10763603109415485),(-1359848396685640,0),(10763603109415485,11839963420357033),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR14RL : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,3537118876014220),(-5439393586742557,-4079545190056918),(9687242798473936,10763603109415485),(-1359848396685640,0),(10763603109415485,11839963420357033),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]

def ruleR14RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 10, 1, 6, 4, 12]⟩,.terminal⟩] (.branch (2,3) .done (.branch (2,1) .done (.branch (0,1) (.branch (1,1) .done .done) .done)))

theorem geometryR14RL : EfficientHigh.check ruleR14RL boxR14RL = true := by decide +kernel

theorem areaR14RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RL boxR14RL).symm.trans geometryR14RL) hit)

def boxR14RR : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,3537118876014220),(-5439393586742557,-4079545190056918),(9687242798473936,10763603109415485),(-1359848396685640,0),(10763603109415485,11839963420357033),(-1359848396685640,0),(2152720621883097,4305441243766194)]

def boxR14RRL : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,3537118876014220),(-5439393586742557,-4079545190056918),(9687242798473936,10763603109415485),(-1359848396685640,0),(10763603109415485,11839963420357033),(-1359848396685640,0),(2152720621883097,3229080932824645)]

def ruleR14RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 10, 1, 6, 4, 12]⟩,(.rotate 1 .terminal)⟩] (.branch (2,3) .done (.branch (2,1) .done (.branch (1,1) .done .done)))

theorem geometryR14RRL : EfficientHigh.check ruleR14RRL boxR14RRL = true := by decide +kernel

theorem areaR14RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RRL boxR14RRL).symm.trans geometryR14RRL) hit)

def boxR14RRR : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(0,3537118876014220),(-5439393586742557,-4079545190056918),(9687242798473936,10763603109415485),(-1359848396685640,0),(10763603109415485,11839963420357033),(-1359848396685640,0),(3229080932824645,4305441243766194)]

theorem exactR14RRR : native3View.lookup (270,10375,7,0) = some boxR14RRR := by native_decide

theorem areaR14RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,10375,7,0),boxR14RRR,exactR14RRR,hit⟩

theorem areaR14RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14RR 8 hit with left | right
  · exact areaR14RRL p w left
  · exact areaR14RRR p w right

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14R 7 hit with left | right
  · exact areaR14RL p w left
  · exact areaR14RR p w right

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 5 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (270,10375,2,0) = some boxR14 := by native_decide

def boxR15 : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(3537118876014220,7074237752028440),(-5439393586742557,-4079545190056918),(9687242798473936,10763603109415485),(-2719696793371279,0),(10763603109415485,11839963420357033),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR15L : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(3537118876014220,7074237752028440),(-5439393586742557,-4079545190056918),(9687242798473936,10763603109415485),(-2719696793371279,-1359848396685640),(10763603109415485,11839963420357033),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR15LL : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(3537118876014220,7074237752028440),(-5439393586742557,-4079545190056918),(9687242798473936,10763603109415485),(-2719696793371279,-1359848396685640),(10763603109415485,11839963420357033),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]

def boxR15LLL : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(3537118876014220,7074237752028440),(-5439393586742557,-4079545190056918),(9687242798473936,10763603109415485),(-2719696793371279,-1359848396685640),(10763603109415485,11839963420357033),(-2719696793371279,-1359848396685640),(2152720621883097,3229080932824645)]

theorem exactR15LLL : native3View.lookup (270,10375,8,0) = some boxR15LLL := by native_decide

theorem areaR15LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,10375,8,0),boxR15LLL,exactR15LLL,hit⟩

def boxR15LLR : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(3537118876014220,7074237752028440),(-5439393586742557,-4079545190056918),(9687242798473936,10763603109415485),(-2719696793371279,-1359848396685640),(10763603109415485,11839963420357033),(-2719696793371279,-1359848396685640),(3229080932824645,4305441243766194)]

def ruleR15LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR15LLR : EfficientHigh.check ruleR15LLR boxR15LLR = true := by decide +kernel

theorem areaR15LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LLR boxR15LLR).symm.trans geometryR15LLR) hit)

theorem areaR15LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15LL 8 hit with left | right
  · exact areaR15LLL p w left
  · exact areaR15LLR p w right

def boxR15LR : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(3537118876014220,7074237752028440),(-5439393586742557,-4079545190056918),(9687242798473936,10763603109415485),(-2719696793371279,-1359848396685640),(10763603109415485,11839963420357033),(-1359848396685640,0),(2152720621883097,4305441243766194)]

def boxR15LRL : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(3537118876014220,7074237752028440),(-5439393586742557,-4079545190056918),(9687242798473936,10763603109415485),(-2719696793371279,-1359848396685640),(10763603109415485,11839963420357033),(-1359848396685640,0),(2152720621883097,3229080932824645)]

theorem exactR15LRL : native3View.lookup (270,10375,9,0) = some boxR15LRL := by native_decide

theorem areaR15LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,10375,9,0),boxR15LRL,exactR15LRL,hit⟩

def boxR15LRR : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(3537118876014220,7074237752028440),(-5439393586742557,-4079545190056918),(9687242798473936,10763603109415485),(-2719696793371279,-1359848396685640),(10763603109415485,11839963420357033),(-1359848396685640,0),(3229080932824645,4305441243766194)]

def ruleR15LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR15LRR : EfficientHigh.check ruleR15LRR boxR15LRR = true := by decide +kernel

theorem areaR15LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LRR boxR15LRR).symm.trans geometryR15LRR) hit)

theorem areaR15LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15LR 8 hit with left | right
  · exact areaR15LRL p w left
  · exact areaR15LRR p w right

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15L 7 hit with left | right
  · exact areaR15LL p w left
  · exact areaR15LR p w right

def boxR15R : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(3537118876014220,7074237752028440),(-5439393586742557,-4079545190056918),(9687242798473936,10763603109415485),(-1359848396685640,0),(10763603109415485,11839963420357033),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR15RL : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(3537118876014220,7074237752028440),(-5439393586742557,-4079545190056918),(9687242798473936,10763603109415485),(-1359848396685640,0),(10763603109415485,11839963420357033),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]

def boxR15RLL : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(3537118876014220,7074237752028440),(-5439393586742557,-4079545190056918),(9687242798473936,10763603109415485),(-1359848396685640,0),(10763603109415485,11839963420357033),(-2719696793371279,-1359848396685640),(2152720621883097,3229080932824645)]

theorem exactR15RLL : native3View.lookup (270,10375,10,0) = some boxR15RLL := by native_decide

theorem areaR15RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,10375,10,0),boxR15RLL,exactR15RLL,hit⟩

def boxR15RLR : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(3537118876014220,7074237752028440),(-5439393586742557,-4079545190056918),(9687242798473936,10763603109415485),(-1359848396685640,0),(10763603109415485,11839963420357033),(-2719696793371279,-1359848396685640),(3229080932824645,4305441243766194)]

theorem exactR15RLR : native3View.lookup (270,10375,11,0) = some boxR15RLR := by native_decide

theorem areaR15RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,10375,11,0),boxR15RLR,exactR15RLR,hit⟩

theorem areaR15RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15RL 8 hit with left | right
  · exact areaR15RLL p w left
  · exact areaR15RLR p w right

def boxR15RR : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(3537118876014220,7074237752028440),(-5439393586742557,-4079545190056918),(9687242798473936,10763603109415485),(-1359848396685640,0),(10763603109415485,11839963420357033),(-1359848396685640,0),(2152720621883097,4305441243766194)]

def boxR15RRL : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(3537118876014220,7074237752028440),(-5439393586742557,-4079545190056918),(9687242798473936,10763603109415485),(-1359848396685640,0),(10763603109415485,11839963420357033),(-1359848396685640,0),(2152720621883097,3229080932824645)]

theorem exactR15RRL : native3View.lookup (270,10375,12,0) = some boxR15RRL := by native_decide

theorem areaR15RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,10375,12,0),boxR15RRL,exactR15RRL,hit⟩

def boxR15RRR : Box := [(0,2358079250676146),(118493482346476374,120262041784483484),(3537118876014220,7074237752028440),(-5439393586742557,-4079545190056918),(9687242798473936,10763603109415485),(-1359848396685640,0),(10763603109415485,11839963420357033),(-1359848396685640,0),(3229080932824645,4305441243766194)]

theorem exactR15RRR : native3View.lookup (270,10375,13,0) = some boxR15RRR := by native_decide

theorem areaR15RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,10375,13,0),boxR15RRR,exactR15RRR,hit⟩

theorem areaR15RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15RR 8 hit with left | right
  · exact areaR15RRL p w left
  · exact areaR15RRR p w right

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15R 7 hit with left | right
  · exact areaR15RL p w left
  · exact areaR15RR p w right

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 5 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (270,10375,3,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0270B158
