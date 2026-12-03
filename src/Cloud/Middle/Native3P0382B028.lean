import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0382B028
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(0,7074237752028440),(10878787173485113,13598483966856391),(6996342021120065,7534522176590839),(8159090380113834,10878787173485113),(8610882487532388,9149062643003162),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR00L : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(0,3537118876014220),(10878787173485113,13598483966856391),(6996342021120065,7534522176590839),(8159090380113834,10878787173485113),(8610882487532388,9149062643003162),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR00LL : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(0,3537118876014220),(10878787173485113,13598483966856391),(6996342021120065,7534522176590839),(8159090380113834,9518938776799473),(8610882487532388,9149062643003162),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR00LLL : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(0,3537118876014220),(10878787173485113,12238635570170752),(6996342021120065,7534522176590839),(8159090380113834,9518938776799473),(8610882487532388,9149062643003162),(0,2719696793371278),(2152720621883097,4305441243766194)]

theorem exactR00LLL : native3View.lookup (382,3793,5,0) = some boxR00LLL := by native_decide

theorem areaR00LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,3793,5,0),boxR00LLL,exactR00LLL,hit⟩

def boxR00LLR : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(0,3537118876014220),(12238635570170752,13598483966856391),(6996342021120065,7534522176590839),(8159090380113834,9518938776799473),(8610882487532388,9149062643003162),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR00LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 10, 3, 1, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR00LLR : EfficientHigh.check ruleR00LLR boxR00LLR = true := by decide +kernel

theorem areaR00LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LLR boxR00LLR).symm.trans geometryR00LLR) hit)

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LL 3 hit with left | right
  · exact areaR00LLL p w left
  · exact areaR00LLR p w right

def boxR00LR : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(0,3537118876014220),(10878787173485113,13598483966856391),(6996342021120065,7534522176590839),(9518938776799473,10878787173485113),(8610882487532388,9149062643003162),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR00LRL : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(0,3537118876014220),(10878787173485113,12238635570170752),(6996342021120065,7534522176590839),(9518938776799473,10878787173485113),(8610882487532388,9149062643003162),(0,2719696793371278),(2152720621883097,4305441243766194)]

theorem exactR00LRL : native3View.lookup (382,3793,6,0) = some boxR00LRL := by native_decide

theorem areaR00LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,3793,6,0),boxR00LRL,exactR00LRL,hit⟩

def boxR00LRR : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(0,3537118876014220),(12238635570170752,13598483966856391),(6996342021120065,7534522176590839),(9518938776799473,10878787173485113),(8610882487532388,9149062643003162),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR00LRR : FullHigh.Rule := .corner [⟨⟨39843979750617344,[8, 3, 1, 6, 4, 7, 0]⟩,.terminal⟩,⟨⟨29618753994670080,[6, 4, 7, 0, 2, 5, 3, 1]⟩,.terminal⟩,⟨⟨2594860292640512,[0, 8, 3, 1, 6, 4]⟩,.terminal⟩] (.branch (0,1) .done (.branch (1,1) (.branch (0,3) .done .done) .done))

theorem geometryR00LRR : EfficientHigh.check ruleR00LRR boxR00LRR = true := by decide +kernel

theorem areaR00LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LRR boxR00LRR).symm.trans geometryR00LRR) hit)

theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LR 3 hit with left | right
  · exact areaR00LRL p w left
  · exact areaR00LRR p w right

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 5 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right

def boxR00R : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(3537118876014220,7074237752028440),(10878787173485113,13598483966856391),(6996342021120065,7534522176590839),(8159090380113834,10878787173485113),(8610882487532388,9149062643003162),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR00RL : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(3537118876014220,7074237752028440),(10878787173485113,13598483966856391),(6996342021120065,7534522176590839),(8159090380113834,9518938776799473),(8610882487532388,9149062643003162),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR00RLL : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(6996342021120065,7534522176590839),(8159090380113834,9518938776799473),(8610882487532388,9149062643003162),(0,2719696793371278),(2152720621883097,4305441243766194)]

theorem exactR00RLL : native3View.lookup (382,3793,7,0) = some boxR00RLL := by native_decide

theorem areaR00RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,3793,7,0),boxR00RLL,exactR00RLL,hit⟩

def boxR00RLR : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(6996342021120065,7534522176590839),(8159090380113834,9518938776799473),(8610882487532388,9149062643003162),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR00RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 3, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 5 true (.side 8 true) (.cut 0 3 true (.side 8 true) .terminal .terminal) (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR00RLR : EfficientHigh.check ruleR00RLR boxR00RLR = true := by decide +kernel

theorem areaR00RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RLR boxR00RLR).symm.trans geometryR00RLR) hit)

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00RL 3 hit with left | right
  · exact areaR00RLL p w left
  · exact areaR00RLR p w right

def boxR00RR : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(3537118876014220,7074237752028440),(10878787173485113,13598483966856391),(6996342021120065,7534522176590839),(9518938776799473,10878787173485113),(8610882487532388,9149062643003162),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR00RRL : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(6996342021120065,7534522176590839),(9518938776799473,10878787173485113),(8610882487532388,9149062643003162),(0,2719696793371278),(2152720621883097,4305441243766194)]

theorem exactR00RRL : native3View.lookup (382,3793,8,0) = some boxR00RRL := by native_decide

theorem areaR00RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,3793,8,0),boxR00RRL,exactR00RRL,hit⟩

def boxR00RRR : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(6996342021120065,7534522176590839),(9518938776799473,10878787173485113),(8610882487532388,9149062643003162),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR00RRR : FullHigh.Rule := .corner [⟨⟨39843979750617344,[8, 3, 1, 6, 4, 7, 0]⟩,.terminal⟩,⟨⟨29618753994670080,[6, 4, 7, 0, 2, 5, 3, 1]⟩,.terminal⟩,⟨⟨2594860292640512,[0, 8, 3, 1, 6, 4]⟩,.terminal⟩] (.branch (0,1) .done (.branch (1,1) (.branch (0,3) .done .done) .done))

theorem geometryR00RRR : EfficientHigh.check ruleR00RRR boxR00RRR = true := by decide +kernel

theorem areaR00RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RRR boxR00RRR).symm.trans geometryR00RRR) hit)

theorem areaR00RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00RR 3 hit with left | right
  · exact areaR00RRL p w left
  · exact areaR00RRR p w right

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00R 5 hit with left | right
  · exact areaR00RL p w left
  · exact areaR00RR p w right

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 2 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (382,3793,1,0) = some boxR00 := by native_decide

def boxR01 : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(0,7074237752028440),(10878787173485113,13598483966856391),(6996342021120065,7534522176590839),(8159090380113834,10878787173485113),(8610882487532388,9149062643003162),(2719696793371278,5439393586742556),(0,2152720621883097)]

def boxR01L : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(0,3537118876014220),(10878787173485113,13598483966856391),(6996342021120065,7534522176590839),(8159090380113834,10878787173485113),(8610882487532388,9149062643003162),(2719696793371278,5439393586742556),(0,2152720621883097)]

def boxR01LL : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(0,3537118876014220),(10878787173485113,13598483966856391),(6996342021120065,7534522176590839),(8159090380113834,9518938776799473),(8610882487532388,9149062643003162),(2719696793371278,5439393586742556),(0,2152720621883097)]

def boxR01LLL : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(0,3537118876014220),(10878787173485113,12238635570170752),(6996342021120065,7534522176590839),(8159090380113834,9518938776799473),(8610882487532388,9149062643003162),(2719696793371278,5439393586742556),(0,2152720621883097)]

theorem exactR01LLL : native3View.lookup (382,3793,9,0) = some boxR01LLL := by native_decide

theorem areaR01LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,3793,9,0),boxR01LLL,exactR01LLL,hit⟩

def boxR01LLR : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(0,3537118876014220),(12238635570170752,13598483966856391),(6996342021120065,7534522176590839),(8159090380113834,9518938776799473),(8610882487532388,9149062643003162),(2719696793371278,5439393586742556),(0,2152720621883097)]

def ruleR01LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 10, 1, 11, 6, 4, 7]⟩,(.cut 3 7 true (.side 1 true) .terminal (.cut 1 5 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR01LLR : EfficientHigh.check ruleR01LLR boxR01LLR = true := by decide +kernel

theorem areaR01LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LLR boxR01LLR).symm.trans geometryR01LLR) hit)

theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01LL 3 hit with left | right
  · exact areaR01LLL p w left
  · exact areaR01LLR p w right

def boxR01LR : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(0,3537118876014220),(10878787173485113,13598483966856391),(6996342021120065,7534522176590839),(9518938776799473,10878787173485113),(8610882487532388,9149062643003162),(2719696793371278,5439393586742556),(0,2152720621883097)]

def boxR01LRL : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(0,3537118876014220),(10878787173485113,12238635570170752),(6996342021120065,7534522176590839),(9518938776799473,10878787173485113),(8610882487532388,9149062643003162),(2719696793371278,5439393586742556),(0,2152720621883097)]

theorem exactR01LRL : native3View.lookup (382,3793,10,0) = some boxR01LRL := by native_decide

theorem areaR01LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,3793,10,0),boxR01LRL,exactR01LRL,hit⟩

def boxR01LRR : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(0,3537118876014220),(12238635570170752,13598483966856391),(6996342021120065,7534522176590839),(9518938776799473,10878787173485113),(8610882487532388,9149062643003162),(2719696793371278,5439393586742556),(0,2152720621883097)]

def ruleR01LRR : FullHigh.Rule := .corner [⟨⟨39843979750617344,[8, 3, 1, 6, 4, 7, 0]⟩,.terminal⟩,⟨⟨29618753994670080,[6, 4, 7, 0, 2, 5, 3, 1]⟩,.terminal⟩,⟨⟨2594860292640512,[0, 8, 3, 1, 6, 4]⟩,.terminal⟩] (.branch (0,1) .done (.branch (1,1) (.branch (0,3) .done .done) .done))

theorem geometryR01LRR : EfficientHigh.check ruleR01LRR boxR01LRR = true := by decide +kernel

theorem areaR01LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LRR boxR01LRR).symm.trans geometryR01LRR) hit)

theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01LR 3 hit with left | right
  · exact areaR01LRL p w left
  · exact areaR01LRR p w right

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 5 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right

def boxR01R : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(3537118876014220,7074237752028440),(10878787173485113,13598483966856391),(6996342021120065,7534522176590839),(8159090380113834,10878787173485113),(8610882487532388,9149062643003162),(2719696793371278,5439393586742556),(0,2152720621883097)]

def boxR01RL : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(3537118876014220,7074237752028440),(10878787173485113,13598483966856391),(6996342021120065,7534522176590839),(8159090380113834,9518938776799473),(8610882487532388,9149062643003162),(2719696793371278,5439393586742556),(0,2152720621883097)]

def boxR01RLL : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(6996342021120065,7534522176590839),(8159090380113834,9518938776799473),(8610882487532388,9149062643003162),(2719696793371278,5439393586742556),(0,2152720621883097)]

theorem exactR01RLL : native3View.lookup (382,3793,11,0) = some boxR01RLL := by native_decide

theorem areaR01RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,3793,11,0),boxR01RLL,exactR01RLL,hit⟩

def boxR01RLR : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(6996342021120065,7534522176590839),(8159090380113834,9518938776799473),(8610882487532388,9149062643003162),(2719696793371278,5439393586742556),(0,2152720621883097)]

theorem exactR01RLR : native3View.lookup (382,3793,12,0) = some boxR01RLR := by native_decide

theorem areaR01RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,3793,12,0),boxR01RLR,exactR01RLR,hit⟩

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RL 3 hit with left | right
  · exact areaR01RLL p w left
  · exact areaR01RLR p w right

def boxR01RR : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(3537118876014220,7074237752028440),(10878787173485113,13598483966856391),(6996342021120065,7534522176590839),(9518938776799473,10878787173485113),(8610882487532388,9149062643003162),(2719696793371278,5439393586742556),(0,2152720621883097)]

def boxR01RRL : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(6996342021120065,7534522176590839),(9518938776799473,10878787173485113),(8610882487532388,9149062643003162),(2719696793371278,5439393586742556),(0,2152720621883097)]

theorem exactR01RRL : native3View.lookup (382,3793,13,0) = some boxR01RRL := by native_decide

theorem areaR01RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,3793,13,0),boxR01RRL,exactR01RRL,hit⟩

def boxR01RRR : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(6996342021120065,7534522176590839),(9518938776799473,10878787173485113),(8610882487532388,9149062643003162),(2719696793371278,5439393586742556),(0,2152720621883097)]

def ruleR01RRR : FullHigh.Rule := .corner [⟨⟨39843979750617344,[8, 3, 1, 6, 4, 7, 0]⟩,.terminal⟩,⟨⟨29618753994670080,[6, 4, 7, 0, 2, 5, 3, 1]⟩,.terminal⟩,⟨⟨2594860292640512,[0, 8, 3, 1, 6, 4]⟩,.terminal⟩] (.branch (0,1) .done (.branch (1,1) (.branch (0,3) .done .done) .done))

theorem geometryR01RRR : EfficientHigh.check ruleR01RRR boxR01RRR = true := by decide +kernel

theorem areaR01RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRR boxR01RRR).symm.trans geometryR01RRR) hit)

theorem areaR01RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RR 3 hit with left | right
  · exact areaR01RRL p w left
  · exact areaR01RRR p w right

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01R 5 hit with left | right
  · exact areaR01RL p w left
  · exact areaR01RR p w right

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 2 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (382,3793,2,0) = some boxR01 := by native_decide

def boxR02 : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(6996342021120065,7534522176590839),(8159090380113834,10878787173485113),(8610882487532388,9149062643003162),(0,2719696793371278),(0,2152720621883097)]

def boxR02L : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(10878787173485113,13598483966856391),(6996342021120065,7534522176590839),(8159090380113834,10878787173485113),(8610882487532388,9149062643003162),(0,2719696793371278),(0,2152720621883097)]

def boxR02LL : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(10878787173485113,13598483966856391),(6996342021120065,7534522176590839),(8159090380113834,9518938776799473),(8610882487532388,9149062643003162),(0,2719696793371278),(0,2152720621883097)]

def boxR02LLL : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(10878787173485113,12238635570170752),(6996342021120065,7534522176590839),(8159090380113834,9518938776799473),(8610882487532388,9149062643003162),(0,2719696793371278),(0,2152720621883097)]

theorem exactR02LLL : native3View.lookup (382,3793,16,0) = some boxR02LLL := by native_decide

theorem areaR02LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,3793,16,0),boxR02LLL,exactR02LLL,hit⟩

def boxR02LLR : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(12238635570170752,13598483966856391),(6996342021120065,7534522176590839),(8159090380113834,9518938776799473),(8610882487532388,9149062643003162),(0,2719696793371278),(0,2152720621883097)]

theorem exactR02LLR : native3View.lookup (382,3793,17,0) = some boxR02LLR := by native_decide

theorem areaR02LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,3793,17,0),boxR02LLR,exactR02LLR,hit⟩

theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02LL 3 hit with left | right
  · exact areaR02LLL p w left
  · exact areaR02LLR p w right

def boxR02LR : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(10878787173485113,13598483966856391),(6996342021120065,7534522176590839),(9518938776799473,10878787173485113),(8610882487532388,9149062643003162),(0,2719696793371278),(0,2152720621883097)]

def boxR02LRL : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(10878787173485113,12238635570170752),(6996342021120065,7534522176590839),(9518938776799473,10878787173485113),(8610882487532388,9149062643003162),(0,2719696793371278),(0,2152720621883097)]

theorem exactR02LRL : native3View.lookup (382,3793,18,0) = some boxR02LRL := by native_decide

theorem areaR02LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,3793,18,0),boxR02LRL,exactR02LRL,hit⟩

def boxR02LRR : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(12238635570170752,13598483966856391),(6996342021120065,7534522176590839),(9518938776799473,10878787173485113),(8610882487532388,9149062643003162),(0,2719696793371278),(0,2152720621883097)]

def ruleR02LRR : FullHigh.Rule := .corner [⟨⟨39843979750617344,[8, 3, 1, 6, 4, 7, 0]⟩,.terminal⟩,⟨⟨29618753994670080,[6, 4, 7, 0, 2, 5, 3, 1]⟩,.terminal⟩,⟨⟨2594860292640512,[0, 8, 3, 1, 6, 4]⟩,.terminal⟩] (.branch (0,1) .done (.branch (1,1) (.branch (0,3) .done .done) .done))

theorem geometryR02LRR : EfficientHigh.check ruleR02LRR boxR02LRR = true := by decide +kernel

theorem areaR02LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LRR boxR02LRR).symm.trans geometryR02LRR) hit)

theorem areaR02LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02LR 3 hit with left | right
  · exact areaR02LRL p w left
  · exact areaR02LRR p w right

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02L 5 hit with left | right
  · exact areaR02LL p w left
  · exact areaR02LR p w right

def boxR02R : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(10611356628042660,14148475504056880),(10878787173485113,13598483966856391),(6996342021120065,7534522176590839),(8159090380113834,10878787173485113),(8610882487532388,9149062643003162),(0,2719696793371278),(0,2152720621883097)]

def ruleR02R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 6 true) .terminal .terminal))⟩] (.branch (2,3) .done .done)

theorem geometryR02R : EfficientHigh.check ruleR02R boxR02R = true := by decide +kernel

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02R boxR02R).symm.trans geometryR02R) hit)

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 2 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (382,3793,4,0) = some boxR02 := by native_decide

def boxR03 : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(6996342021120065,7534522176590839),(8159090380113834,10878787173485113),(8610882487532388,9149062643003162),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR03L : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(10878787173485113,13598483966856391),(6996342021120065,7534522176590839),(8159090380113834,10878787173485113),(8610882487532388,9149062643003162),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR03LL : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(10878787173485113,13598483966856391),(6996342021120065,7534522176590839),(8159090380113834,9518938776799473),(8610882487532388,9149062643003162),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR03LLL : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(10878787173485113,12238635570170752),(6996342021120065,7534522176590839),(8159090380113834,9518938776799473),(8610882487532388,9149062643003162),(0,2719696793371278),(2152720621883097,4305441243766194)]

theorem exactR03LLL : native3View.lookup (382,3793,19,0) = some boxR03LLL := by native_decide

theorem areaR03LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,3793,19,0),boxR03LLL,exactR03LLL,hit⟩

def boxR03LLR : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(12238635570170752,13598483966856391),(6996342021120065,7534522176590839),(8159090380113834,9518938776799473),(8610882487532388,9149062643003162),(0,2719696793371278),(2152720621883097,4305441243766194)]

theorem exactR03LLR : native3View.lookup (382,3793,20,0) = some boxR03LLR := by native_decide

theorem areaR03LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,3793,20,0),boxR03LLR,exactR03LLR,hit⟩

theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03LL 3 hit with left | right
  · exact areaR03LLL p w left
  · exact areaR03LLR p w right

def boxR03LR : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(10878787173485113,13598483966856391),(6996342021120065,7534522176590839),(9518938776799473,10878787173485113),(8610882487532388,9149062643003162),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR03LRL : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(10878787173485113,12238635570170752),(6996342021120065,7534522176590839),(9518938776799473,10878787173485113),(8610882487532388,9149062643003162),(0,2719696793371278),(2152720621883097,4305441243766194)]

theorem exactR03LRL : native3View.lookup (382,3793,21,0) = some boxR03LRL := by native_decide

theorem areaR03LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,3793,21,0),boxR03LRL,exactR03LRL,hit⟩

def boxR03LRR : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(12238635570170752,13598483966856391),(6996342021120065,7534522176590839),(9518938776799473,10878787173485113),(8610882487532388,9149062643003162),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR03LRR : FullHigh.Rule := .corner [⟨⟨39843979750617344,[8, 3, 1, 6, 4, 7, 0]⟩,.terminal⟩,⟨⟨29618753994670080,[6, 4, 7, 0, 2, 5, 3, 1]⟩,.terminal⟩,⟨⟨2594860292640512,[0, 8, 3, 1, 6, 4]⟩,.terminal⟩] (.branch (0,1) .done (.branch (1,1) (.branch (0,3) .done .done) .done))

theorem geometryR03LRR : EfficientHigh.check ruleR03LRR boxR03LRR = true := by decide +kernel

theorem areaR03LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LRR boxR03LRR).symm.trans geometryR03LRR) hit)

theorem areaR03LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03LR 3 hit with left | right
  · exact areaR03LRL p w left
  · exact areaR03LRR p w right

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03L 5 hit with left | right
  · exact areaR03LL p w left
  · exact areaR03LR p w right

def boxR03R : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(10611356628042660,14148475504056880),(10878787173485113,13598483966856391),(6996342021120065,7534522176590839),(8159090380113834,10878787173485113),(8610882487532388,9149062643003162),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR03RL : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(10611356628042660,14148475504056880),(10878787173485113,13598483966856391),(6996342021120065,7534522176590839),(8159090380113834,9518938776799473),(8610882487532388,9149062643003162),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR03RLL : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(10611356628042660,14148475504056880),(10878787173485113,12238635570170752),(6996342021120065,7534522176590839),(8159090380113834,9518938776799473),(8610882487532388,9149062643003162),(0,2719696793371278),(2152720621883097,4305441243766194)]

theorem exactR03RLL : native3View.lookup (382,3793,22,0) = some boxR03RLL := by native_decide

theorem areaR03RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,3793,22,0),boxR03RLL,exactR03RLL,hit⟩

def boxR03RLR : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(10611356628042660,14148475504056880),(12238635570170752,13598483966856391),(6996342021120065,7534522176590839),(8159090380113834,9518938776799473),(8610882487532388,9149062643003162),(0,2719696793371278),(2152720621883097,4305441243766194)]

theorem exactR03RLR : native3View.lookup (382,3793,23,0) = some boxR03RLR := by native_decide

theorem areaR03RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,3793,23,0),boxR03RLR,exactR03RLR,hit⟩

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03RL 3 hit with left | right
  · exact areaR03RLL p w left
  · exact areaR03RLR p w right

def boxR03RR : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(10611356628042660,14148475504056880),(10878787173485113,13598483966856391),(6996342021120065,7534522176590839),(9518938776799473,10878787173485113),(8610882487532388,9149062643003162),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR03RRL : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(10611356628042660,14148475504056880),(10878787173485113,12238635570170752),(6996342021120065,7534522176590839),(9518938776799473,10878787173485113),(8610882487532388,9149062643003162),(0,2719696793371278),(2152720621883097,4305441243766194)]

theorem exactR03RRL : native3View.lookup (382,3793,24,0) = some boxR03RRL := by native_decide

theorem areaR03RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,3793,24,0),boxR03RRL,exactR03RRL,hit⟩

def boxR03RRR : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(10611356628042660,14148475504056880),(12238635570170752,13598483966856391),(6996342021120065,7534522176590839),(9518938776799473,10878787173485113),(8610882487532388,9149062643003162),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR03RRR : FullHigh.Rule := .corner [⟨⟨39843979750617344,[8, 3, 1, 6, 4, 7, 0]⟩,.terminal⟩,⟨⟨29618753994670080,[6, 4, 7, 0, 2, 5, 3, 1]⟩,.terminal⟩,⟨⟨2594860292640512,[0, 8, 3, 1, 6, 4]⟩,.terminal⟩] (.branch (0,1) .done (.branch (1,1) (.branch (0,3) .done .done) .done))

theorem geometryR03RRR : EfficientHigh.check ruleR03RRR boxR03RRR = true := by decide +kernel

theorem areaR03RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RRR boxR03RRR).symm.trans geometryR03RRR) hit)

theorem areaR03RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03RR 3 hit with left | right
  · exact areaR03RRL p w left
  · exact areaR03RRR p w right

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03R 5 hit with left | right
  · exact areaR03RL p w left
  · exact areaR03RR p w right

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 2 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (382,3793,5,0) = some boxR03 := by native_decide

def boxR04 : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(0,7074237752028440),(10878787173485113,13598483966856391),(6996342021120065,7534522176590839),(5439393586742556,8159090380113834),(9149062643003162,9687242798473936),(0,2719696793371278),(0,4305441243766194)]

def boxR04L : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(0,7074237752028440),(10878787173485113,13598483966856391),(6996342021120065,7534522176590839),(5439393586742556,8159090380113834),(9149062643003162,9687242798473936),(0,2719696793371278),(0,2152720621883097)]

def boxR04LL : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(0,3537118876014220),(10878787173485113,13598483966856391),(6996342021120065,7534522176590839),(5439393586742556,8159090380113834),(9149062643003162,9687242798473936),(0,2719696793371278),(0,2152720621883097)]

def boxR04LLL : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(0,3537118876014220),(10878787173485113,12238635570170752),(6996342021120065,7534522176590839),(5439393586742556,8159090380113834),(9149062643003162,9687242798473936),(0,2719696793371278),(0,2152720621883097)]

def ruleR04LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 6, 4, 7]⟩,(.rotate 6 .terminal)⟩] (.branch (2,1) .done (.branch (0,3) (.branch (2,3) .done (.branch (1,1) (.branch (0,1) .done .done) .done)) .done))

theorem geometryR04LLL : EfficientHigh.check ruleR04LLL boxR04LLL = true := by decide +kernel

theorem areaR04LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LLL boxR04LLL).symm.trans geometryR04LLL) hit)

def boxR04LLR : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(0,3537118876014220),(12238635570170752,13598483966856391),(6996342021120065,7534522176590839),(5439393586742556,8159090380113834),(9149062643003162,9687242798473936),(0,2719696793371278),(0,2152720621883097)]

theorem exactR04LLR : native3View.lookup (382,3794,0,0) = some boxR04LLR := by native_decide

theorem areaR04LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,3794,0,0),boxR04LLR,exactR04LLR,hit⟩

theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04LL 3 hit with left | right
  · exact areaR04LLL p w left
  · exact areaR04LLR p w right

def boxR04LR : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(3537118876014220,7074237752028440),(10878787173485113,13598483966856391),(6996342021120065,7534522176590839),(5439393586742556,8159090380113834),(9149062643003162,9687242798473936),(0,2719696793371278),(0,2152720621883097)]

def boxR04LRL : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(6996342021120065,7534522176590839),(5439393586742556,8159090380113834),(9149062643003162,9687242798473936),(0,2719696793371278),(0,2152720621883097)]

theorem exactR04LRL : native3View.lookup (382,3794,1,0) = some boxR04LRL := by native_decide

theorem areaR04LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,3794,1,0),boxR04LRL,exactR04LRL,hit⟩

def boxR04LRR : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(6996342021120065,7534522176590839),(5439393586742556,8159090380113834),(9149062643003162,9687242798473936),(0,2719696793371278),(0,2152720621883097)]

theorem exactR04LRR : native3View.lookup (382,3794,2,0) = some boxR04LRR := by native_decide

theorem areaR04LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,3794,2,0),boxR04LRR,exactR04LRR,hit⟩

theorem areaR04LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04LR 3 hit with left | right
  · exact areaR04LRL p w left
  · exact areaR04LRR p w right

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04L 2 hit with left | right
  · exact areaR04LL p w left
  · exact areaR04LR p w right

def boxR04R : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(0,7074237752028440),(10878787173485113,13598483966856391),(6996342021120065,7534522176590839),(5439393586742556,8159090380113834),(9149062643003162,9687242798473936),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR04R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 11, 6, 4, 7, 12]⟩,(.rotate 1 .terminal)⟩] (.branch (2,1) (.branch (0,1) .done (.branch (0,3) (.branch (1,1) (.branch (2,3) .done .done) .done) .done)) .done)

theorem geometryR04R : EfficientHigh.check ruleR04R boxR04R = true := by decide +kernel

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04R boxR04R).symm.trans geometryR04R) hit)

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 8 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (382,3794,0,0) = some boxR04 := by native_decide

def boxR05 : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(0,7074237752028440),(10878787173485113,13598483966856391),(6996342021120065,7534522176590839),(5439393586742556,8159090380113834),(9149062643003162,9687242798473936),(2719696793371278,5439393586742556),(0,4305441243766194)]

def boxR05L : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(0,7074237752028440),(10878787173485113,13598483966856391),(6996342021120065,7534522176590839),(5439393586742556,8159090380113834),(9149062643003162,9687242798473936),(2719696793371278,5439393586742556),(0,2152720621883097)]

def boxR05LL : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(0,3537118876014220),(10878787173485113,13598483966856391),(6996342021120065,7534522176590839),(5439393586742556,8159090380113834),(9149062643003162,9687242798473936),(2719696793371278,5439393586742556),(0,2152720621883097)]

def ruleR05LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 6, 4, 7]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR05LL : EfficientHigh.check ruleR05LL boxR05LL = true := by decide +kernel

theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LL boxR05LL).symm.trans geometryR05LL) hit)

def boxR05LR : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(3537118876014220,7074237752028440),(10878787173485113,13598483966856391),(6996342021120065,7534522176590839),(5439393586742556,8159090380113834),(9149062643003162,9687242798473936),(2719696793371278,5439393586742556),(0,2152720621883097)]

def boxR05LRL : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(6996342021120065,7534522176590839),(5439393586742556,8159090380113834),(9149062643003162,9687242798473936),(2719696793371278,5439393586742556),(0,2152720621883097)]

theorem exactR05LRL : native3View.lookup (382,3794,3,0) = some boxR05LRL := by native_decide

theorem areaR05LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,3794,3,0),boxR05LRL,exactR05LRL,hit⟩

def boxR05LRR : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(6996342021120065,7534522176590839),(5439393586742556,8159090380113834),(9149062643003162,9687242798473936),(2719696793371278,5439393586742556),(0,2152720621883097)]

theorem exactR05LRR : native3View.lookup (382,3794,4,0) = some boxR05LRR := by native_decide

theorem areaR05LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,3794,4,0),boxR05LRR,exactR05LRR,hit⟩

theorem areaR05LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05LR 3 hit with left | right
  · exact areaR05LRL p w left
  · exact areaR05LRR p w right

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05L 2 hit with left | right
  · exact areaR05LL p w left
  · exact areaR05LR p w right

def boxR05R : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(0,7074237752028440),(10878787173485113,13598483966856391),(6996342021120065,7534522176590839),(5439393586742556,8159090380113834),(9149062643003162,9687242798473936),(2719696793371278,5439393586742556),(2152720621883097,4305441243766194)]

def ruleR05R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 5 true (.side 2 true) (.cut 1 5 true (.side 3 true) .terminal .terminal) (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩] (.branch (2,1) (.branch (2,3) .done .done) .done)

theorem geometryR05R : EfficientHigh.check ruleR05R boxR05R = true := by decide +kernel

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05R boxR05R).symm.trans geometryR05R) hit)

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 8 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (382,3794,1,0) = some boxR05 := by native_decide

def boxR06 : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(0,7074237752028440),(10878787173485113,13598483966856391),(6996342021120065,7534522176590839),(8159090380113834,10878787173485113),(9149062643003162,9687242798473936),(0,2719696793371278),(0,4305441243766194)]

def boxR06L : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(0,7074237752028440),(10878787173485113,13598483966856391),(6996342021120065,7534522176590839),(8159090380113834,10878787173485113),(9149062643003162,9687242798473936),(0,2719696793371278),(0,2152720621883097)]

def boxR06LL : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(0,3537118876014220),(10878787173485113,13598483966856391),(6996342021120065,7534522176590839),(8159090380113834,10878787173485113),(9149062643003162,9687242798473936),(0,2719696793371278),(0,2152720621883097)]

def ruleR06LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 6, 4, 7, 12]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR06LL : EfficientHigh.check ruleR06LL boxR06LL = true := by decide +kernel

theorem areaR06LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LL boxR06LL).symm.trans geometryR06LL) hit)

def boxR06LR : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(3537118876014220,7074237752028440),(10878787173485113,13598483966856391),(6996342021120065,7534522176590839),(8159090380113834,10878787173485113),(9149062643003162,9687242798473936),(0,2719696793371278),(0,2152720621883097)]

def boxR06LRL : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(3537118876014220,7074237752028440),(10878787173485113,13598483966856391),(6996342021120065,7534522176590839),(8159090380113834,9518938776799473),(9149062643003162,9687242798473936),(0,2719696793371278),(0,2152720621883097)]

theorem exactR06LRL : native3View.lookup (382,3794,5,0) = some boxR06LRL := by native_decide

theorem areaR06LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,3794,5,0),boxR06LRL,exactR06LRL,hit⟩

def boxR06LRR : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(3537118876014220,7074237752028440),(10878787173485113,13598483966856391),(6996342021120065,7534522176590839),(9518938776799473,10878787173485113),(9149062643003162,9687242798473936),(0,2719696793371278),(0,2152720621883097)]

theorem exactR06LRR : native3View.lookup (382,3794,6,0) = some boxR06LRR := by native_decide

theorem areaR06LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,3794,6,0),boxR06LRR,exactR06LRR,hit⟩

theorem areaR06LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06LR 5 hit with left | right
  · exact areaR06LRL p w left
  · exact areaR06LRR p w right

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06L 2 hit with left | right
  · exact areaR06LL p w left
  · exact areaR06LR p w right

def boxR06R : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(0,7074237752028440),(10878787173485113,13598483966856391),(6996342021120065,7534522176590839),(8159090380113834,10878787173485113),(9149062643003162,9687242798473936),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR06R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 11, 6, 4, 7, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR06R : EfficientHigh.check ruleR06R boxR06R = true := by decide +kernel

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06R boxR06R).symm.trans geometryR06R) hit)

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 8 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (382,3794,2,0) = some boxR06 := by native_decide

def boxR07 : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(0,7074237752028440),(10878787173485113,13598483966856391),(6996342021120065,7534522176590839),(8159090380113834,10878787173485113),(9149062643003162,9687242798473936),(2719696793371278,5439393586742556),(0,4305441243766194)]

def boxR07L : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(0,7074237752028440),(10878787173485113,13598483966856391),(6996342021120065,7534522176590839),(8159090380113834,10878787173485113),(9149062643003162,9687242798473936),(2719696793371278,5439393586742556),(0,2152720621883097)]

def boxR07LL : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(0,3537118876014220),(10878787173485113,13598483966856391),(6996342021120065,7534522176590839),(8159090380113834,10878787173485113),(9149062643003162,9687242798473936),(2719696793371278,5439393586742556),(0,2152720621883097)]

def ruleR07LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 6, 4, 7]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR07LL : EfficientHigh.check ruleR07LL boxR07LL = true := by decide +kernel

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LL boxR07LL).symm.trans geometryR07LL) hit)

def boxR07LR : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(3537118876014220,7074237752028440),(10878787173485113,13598483966856391),(6996342021120065,7534522176590839),(8159090380113834,10878787173485113),(9149062643003162,9687242798473936),(2719696793371278,5439393586742556),(0,2152720621883097)]

def boxR07LRL : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(3537118876014220,7074237752028440),(10878787173485113,13598483966856391),(6996342021120065,7534522176590839),(8159090380113834,9518938776799473),(9149062643003162,9687242798473936),(2719696793371278,5439393586742556),(0,2152720621883097)]

theorem exactR07LRL : native3View.lookup (382,3794,7,0) = some boxR07LRL := by native_decide

theorem areaR07LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,3794,7,0),boxR07LRL,exactR07LRL,hit⟩

def boxR07LRR : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(3537118876014220,7074237752028440),(10878787173485113,13598483966856391),(6996342021120065,7534522176590839),(9518938776799473,10878787173485113),(9149062643003162,9687242798473936),(2719696793371278,5439393586742556),(0,2152720621883097)]

theorem exactR07LRR : native3View.lookup (382,3794,8,0) = some boxR07LRR := by native_decide

theorem areaR07LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,3794,8,0),boxR07LRR,exactR07LRR,hit⟩

theorem areaR07LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07LR 5 hit with left | right
  · exact areaR07LRL p w left
  · exact areaR07LRR p w right

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07L 2 hit with left | right
  · exact areaR07LL p w left
  · exact areaR07LR p w right

def boxR07R : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(0,7074237752028440),(10878787173485113,13598483966856391),(6996342021120065,7534522176590839),(8159090380113834,10878787173485113),(9149062643003162,9687242798473936),(2719696793371278,5439393586742556),(2152720621883097,4305441243766194)]

def ruleR07R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 5 true (.side 2 true) (.cut 1 5 true (.side 3 true) .terminal .terminal) (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩] (.branch (2,1) (.branch (2,3) .done .done) .done)

theorem geometryR07R : EfficientHigh.check ruleR07R boxR07R = true := by decide +kernel

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07R boxR07R).symm.trans geometryR07R) hit)

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 8 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (382,3794,3,0) = some boxR07 := by native_decide

def boxR08 : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(6996342021120065,7534522176590839),(5439393586742556,8159090380113834),(9149062643003162,9687242798473936),(0,2719696793371278),(0,4305441243766194)]

def boxR08L : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(6996342021120065,7534522176590839),(5439393586742556,8159090380113834),(9149062643003162,9687242798473936),(0,2719696793371278),(0,2152720621883097)]

def ruleR08L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 6, 4, 7]⟩,(.rotate 7 .terminal)⟩] (.branch (2,3) (.branch (2,1) .done (.branch (0,1) .done .done)) .done)

theorem geometryR08L : EfficientHigh.check ruleR08L boxR08L = true := by decide +kernel

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08L boxR08L).symm.trans geometryR08L) hit)

def boxR08R : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(6996342021120065,7534522176590839),(5439393586742556,8159090380113834),(9149062643003162,9687242798473936),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR08RL : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(10878787173485113,13598483966856391),(6996342021120065,7534522176590839),(5439393586742556,8159090380113834),(9149062643003162,9687242798473936),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR08RLL : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(10878787173485113,12238635570170752),(6996342021120065,7534522176590839),(5439393586742556,8159090380113834),(9149062643003162,9687242798473936),(0,2719696793371278),(2152720621883097,4305441243766194)]

theorem exactR08RLL : native3View.lookup (382,3794,9,0) = some boxR08RLL := by native_decide

theorem areaR08RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,3794,9,0),boxR08RLL,exactR08RLL,hit⟩

def boxR08RLR : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(12238635570170752,13598483966856391),(6996342021120065,7534522176590839),(5439393586742556,8159090380113834),(9149062643003162,9687242798473936),(0,2719696793371278),(2152720621883097,4305441243766194)]

theorem exactR08RLR : native3View.lookup (382,3794,10,0) = some boxR08RLR := by native_decide

theorem areaR08RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,3794,10,0),boxR08RLR,exactR08RLR,hit⟩

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08RL 3 hit with left | right
  · exact areaR08RLL p w left
  · exact areaR08RLR p w right

def boxR08RR : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(10611356628042660,14148475504056880),(10878787173485113,13598483966856391),(6996342021120065,7534522176590839),(5439393586742556,8159090380113834),(9149062643003162,9687242798473936),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR08RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 11, 6, 4, 7]⟩,(.rotate 8 .terminal)⟩] .done

theorem geometryR08RR : EfficientHigh.check ruleR08RR boxR08RR = true := by decide +kernel

theorem areaR08RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RR boxR08RR).symm.trans geometryR08RR) hit)

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08R 2 hit with left | right
  · exact areaR08RL p w left
  · exact areaR08RR p w right

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 8 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (382,3794,4,0) = some boxR08 := by native_decide

def boxR09 : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(6996342021120065,7534522176590839),(5439393586742556,8159090380113834),(9149062643003162,9687242798473936),(2719696793371278,5439393586742556),(0,4305441243766194)]

def boxR09L : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(6996342021120065,7534522176590839),(5439393586742556,8159090380113834),(9149062643003162,9687242798473936),(2719696793371278,5439393586742556),(0,2152720621883097)]

def ruleR09L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 11, 6, 4, 7]⟩,(.rotate 8 .terminal)⟩] .done

theorem geometryR09L : EfficientHigh.check ruleR09L boxR09L = true := by decide +kernel

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09L boxR09L).symm.trans geometryR09L) hit)

def boxR09R : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(6996342021120065,7534522176590839),(5439393586742556,8159090380113834),(9149062643003162,9687242798473936),(2719696793371278,5439393586742556),(2152720621883097,4305441243766194)]

def ruleR09R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 11, 4, 7]⟩,.terminal⟩] (.branch (1,0) .done (.branch (2,0) (.branch (2,3) (.branch (2,1) (.branch (0,0) .done .done) .done) .done) .done))

theorem geometryR09R : EfficientHigh.check ruleR09R boxR09R = true := by decide +kernel

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09R boxR09R).symm.trans geometryR09R) hit)

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 8 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (382,3794,5,0) = some boxR09 := by native_decide

def boxR10 : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(6996342021120065,7534522176590839),(8159090380113834,10878787173485113),(9149062643003162,9687242798473936),(0,2719696793371278),(0,4305441243766194)]

def boxR10L : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(6996342021120065,7534522176590839),(8159090380113834,10878787173485113),(9149062643003162,9687242798473936),(0,2719696793371278),(0,2152720621883097)]

def ruleR10L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 6, 4, 7]⟩,(.rotate 5 .terminal)⟩] (.branch (2,3) (.branch (2,1) .done (.branch (0,1) .done .done)) .done)

theorem geometryR10L : EfficientHigh.check ruleR10L boxR10L = true := by decide +kernel

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10L boxR10L).symm.trans geometryR10L) hit)

def boxR10R : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(6996342021120065,7534522176590839),(8159090380113834,10878787173485113),(9149062643003162,9687242798473936),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR10RL : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(10878787173485113,13598483966856391),(6996342021120065,7534522176590839),(8159090380113834,10878787173485113),(9149062643003162,9687242798473936),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR10RLL : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(10878787173485113,13598483966856391),(6996342021120065,7534522176590839),(8159090380113834,9518938776799473),(9149062643003162,9687242798473936),(0,2719696793371278),(2152720621883097,4305441243766194)]

theorem exactR10RLL : native3View.lookup (382,3794,11,0) = some boxR10RLL := by native_decide

theorem areaR10RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,3794,11,0),boxR10RLL,exactR10RLL,hit⟩

def boxR10RLR : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(10878787173485113,13598483966856391),(6996342021120065,7534522176590839),(9518938776799473,10878787173485113),(9149062643003162,9687242798473936),(0,2719696793371278),(2152720621883097,4305441243766194)]

theorem exactR10RLR : native3View.lookup (382,3794,12,0) = some boxR10RLR := by native_decide

theorem areaR10RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,3794,12,0),boxR10RLR,exactR10RLR,hit⟩

theorem areaR10RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10RL 5 hit with left | right
  · exact areaR10RLL p w left
  · exact areaR10RLR p w right

def boxR10RR : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(10611356628042660,14148475504056880),(10878787173485113,13598483966856391),(6996342021120065,7534522176590839),(8159090380113834,10878787173485113),(9149062643003162,9687242798473936),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR10RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 11 true) .terminal .terminal))⟩] .done

theorem geometryR10RR : EfficientHigh.check ruleR10RR boxR10RR = true := by decide +kernel

theorem areaR10RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RR boxR10RR).symm.trans geometryR10RR) hit)

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10R 2 hit with left | right
  · exact areaR10RL p w left
  · exact areaR10RR p w right

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 8 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (382,3794,6,0) = some boxR10 := by native_decide

def boxR11 : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(0,7074237752028440),(10878787173485113,13598483966856391),(6458161865649291,7534522176590839),(10878787173485113,13598483966856391),(8610882487532388,10763603109415485),(0,2719696793371278),(0,2152720621883097)]

def boxR11L : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(0,3537118876014220),(10878787173485113,13598483966856391),(6458161865649291,7534522176590839),(10878787173485113,13598483966856391),(8610882487532388,10763603109415485),(0,2719696793371278),(0,2152720621883097)]

def boxR11LL : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(0,3537118876014220),(10878787173485113,12238635570170752),(6458161865649291,7534522176590839),(10878787173485113,13598483966856391),(8610882487532388,10763603109415485),(0,2719696793371278),(0,2152720621883097)]

def ruleR11LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 6, 4, 12]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR11LL : EfficientHigh.check ruleR11LL boxR11LL = true := by decide +kernel

theorem areaR11LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LL boxR11LL).symm.trans geometryR11LL) hit)

def boxR11LR : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(0,3537118876014220),(12238635570170752,13598483966856391),(6458161865649291,7534522176590839),(10878787173485113,13598483966856391),(8610882487532388,10763603109415485),(0,2719696793371278),(0,2152720621883097)]

def ruleR11LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 6, 4, 7, 12]⟩,(.rotate 3 .terminal)⟩] (.branch (1,1) (.branch (2,3) .done (.branch (0,3) (.branch (2,0) .done (.branch (0,1) .done (.branch (1,0) (.branch (1,3) .done (.branch (2,1) .done .done)) .done))) .done)) .done)

theorem geometryR11LR : EfficientHigh.check ruleR11LR boxR11LR = true := by decide +kernel

theorem areaR11LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LR boxR11LR).symm.trans geometryR11LR) hit)

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11L 3 hit with left | right
  · exact areaR11LL p w left
  · exact areaR11LR p w right

def boxR11R : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(3537118876014220,7074237752028440),(10878787173485113,13598483966856391),(6458161865649291,7534522176590839),(10878787173485113,13598483966856391),(8610882487532388,10763603109415485),(0,2719696793371278),(0,2152720621883097)]

def boxR11RL : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(6458161865649291,7534522176590839),(10878787173485113,13598483966856391),(8610882487532388,10763603109415485),(0,2719696793371278),(0,2152720621883097)]

def boxR11RLL : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(6458161865649291,7534522176590839),(10878787173485113,12238635570170752),(8610882487532388,10763603109415485),(0,2719696793371278),(0,2152720621883097)]

theorem exactR11RLL : native3View.lookup (382,3802,0,0) = some boxR11RLL := by native_decide

theorem areaR11RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,3802,0,0),boxR11RLL,exactR11RLL,hit⟩

def boxR11RLR : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(6458161865649291,7534522176590839),(12238635570170752,13598483966856391),(8610882487532388,10763603109415485),(0,2719696793371278),(0,2152720621883097)]

theorem exactR11RLR : native3View.lookup (382,3802,1,0) = some boxR11RLR := by native_decide

theorem areaR11RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,3802,1,0),boxR11RLR,exactR11RLR,hit⟩

theorem areaR11RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11RL 5 hit with left | right
  · exact areaR11RLL p w left
  · exact areaR11RLR p w right

def boxR11RR : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(6458161865649291,7534522176590839),(10878787173485113,13598483966856391),(8610882487532388,10763603109415485),(0,2719696793371278),(0,2152720621883097)]

def boxR11RRL : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(6458161865649291,7534522176590839),(10878787173485113,12238635570170752),(8610882487532388,10763603109415485),(0,2719696793371278),(0,2152720621883097)]

def ruleR11RRL : FullHigh.Rule := .corner [⟨⟨41651435845466112,[6, 4, 7, 0, 8, 3, 1]⟩,.terminal⟩,⟨⟨27915614099195392,[6, 4, 7, 0, 2, 5, 3, 1]⟩,(.cut 0 4 true (.side 4 true) .terminal .terminal)⟩,⟨⟨2490544093266432,[6, 4, 0, 2, 5, 3, 1]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (0,1) .done (.branch (0,3) (.branch (1,3) .done .done) .done)) .done)

theorem geometryR11RRL : EfficientHigh.check ruleR11RRL boxR11RRL = true := by decide +kernel

theorem areaR11RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RRL boxR11RRL).symm.trans geometryR11RRL) hit)

def boxR11RRR : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(6458161865649291,7534522176590839),(12238635570170752,13598483966856391),(8610882487532388,10763603109415485),(0,2719696793371278),(0,2152720621883097)]

theorem exactR11RRR : native3View.lookup (382,3802,2,0) = some boxR11RRR := by native_decide

theorem areaR11RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,3802,2,0),boxR11RRR,exactR11RRR,hit⟩

theorem areaR11RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11RR 5 hit with left | right
  · exact areaR11RRL p w left
  · exact areaR11RRR p w right

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11R 3 hit with left | right
  · exact areaR11RL p w left
  · exact areaR11RR p w right

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 2 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (382,3802,0,0) = some boxR11 := by native_decide

def boxR12 : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(0,7074237752028440),(10878787173485113,13598483966856391),(6458161865649291,7534522176590839),(10878787173485113,13598483966856391),(8610882487532388,10763603109415485),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR12L : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(0,3537118876014220),(10878787173485113,13598483966856391),(6458161865649291,7534522176590839),(10878787173485113,13598483966856391),(8610882487532388,10763603109415485),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR12L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 6, 4, 12]⟩,.terminal⟩] .done

theorem geometryR12L : EfficientHigh.check ruleR12L boxR12L = true := by decide +kernel

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12L boxR12L).symm.trans geometryR12L) hit)

def boxR12R : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(3537118876014220,7074237752028440),(10878787173485113,13598483966856391),(6458161865649291,7534522176590839),(10878787173485113,13598483966856391),(8610882487532388,10763603109415485),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR12RL : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(6458161865649291,7534522176590839),(10878787173485113,13598483966856391),(8610882487532388,10763603109415485),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR12RLL : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(6458161865649291,7534522176590839),(10878787173485113,12238635570170752),(8610882487532388,10763603109415485),(0,2719696793371278),(2152720621883097,4305441243766194)]

theorem exactR12RLL : native3View.lookup (382,3802,3,0) = some boxR12RLL := by native_decide

theorem areaR12RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,3802,3,0),boxR12RLL,exactR12RLL,hit⟩

def boxR12RLR : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(6458161865649291,7534522176590839),(12238635570170752,13598483966856391),(8610882487532388,10763603109415485),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR12RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 6, 4, 12]⟩,(.rotate 1 .terminal)⟩] (.branch (2,1) (.branch (2,0) .done (.branch (0,1) .done (.branch (2,3) .done (.branch (1,1) .done .done)))) .done)

theorem geometryR12RLR : EfficientHigh.check ruleR12RLR boxR12RLR = true := by decide +kernel

theorem areaR12RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RLR boxR12RLR).symm.trans geometryR12RLR) hit)

theorem areaR12RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12RL 5 hit with left | right
  · exact areaR12RLL p w left
  · exact areaR12RLR p w right

def boxR12RR : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(6458161865649291,7534522176590839),(10878787173485113,13598483966856391),(8610882487532388,10763603109415485),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR12RRL : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(6458161865649291,7534522176590839),(10878787173485113,12238635570170752),(8610882487532388,10763603109415485),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR12RRL : FullHigh.Rule := .corner [⟨⟨41651435845466112,[6, 4, 7, 0, 8, 3, 1]⟩,.terminal⟩,⟨⟨27915614099195392,[6, 4, 7, 0, 2, 5, 3, 1]⟩,(.cut 0 4 true (.side 4 true) .terminal .terminal)⟩,⟨⟨2490544093266432,[6, 4, 0, 2, 5, 3, 1]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (0,1) .done (.branch (0,3) (.branch (1,3) .done .done) .done)) .done)

theorem geometryR12RRL : EfficientHigh.check ruleR12RRL boxR12RRL = true := by decide +kernel

theorem areaR12RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RRL boxR12RRL).symm.trans geometryR12RRL) hit)

def boxR12RRR : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(6458161865649291,7534522176590839),(12238635570170752,13598483966856391),(8610882487532388,10763603109415485),(0,2719696793371278),(2152720621883097,4305441243766194)]

theorem exactR12RRR : native3View.lookup (382,3802,4,0) = some boxR12RRR := by native_decide

theorem areaR12RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,3802,4,0),boxR12RRR,exactR12RRR,hit⟩

theorem areaR12RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12RR 5 hit with left | right
  · exact areaR12RRL p w left
  · exact areaR12RRR p w right

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12R 3 hit with left | right
  · exact areaR12RL p w left
  · exact areaR12RR p w right

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 2 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (382,3802,1,0) = some boxR12 := by native_decide

def boxR13 : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(0,7074237752028440),(10878787173485113,13598483966856391),(6458161865649291,7534522176590839),(10878787173485113,13598483966856391),(8610882487532388,10763603109415485),(2719696793371278,5439393586742556),(0,2152720621883097)]

def boxR13L : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(0,3537118876014220),(10878787173485113,13598483966856391),(6458161865649291,7534522176590839),(10878787173485113,13598483966856391),(8610882487532388,10763603109415485),(2719696793371278,5439393586742556),(0,2152720621883097)]

def boxR13LL : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(0,3537118876014220),(10878787173485113,12238635570170752),(6458161865649291,7534522176590839),(10878787173485113,13598483966856391),(8610882487532388,10763603109415485),(2719696793371278,5439393586742556),(0,2152720621883097)]

def boxR13LLL : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(0,3537118876014220),(10878787173485113,12238635570170752),(6458161865649291,7534522176590839),(10878787173485113,12238635570170752),(8610882487532388,10763603109415485),(2719696793371278,5439393586742556),(0,2152720621883097)]

theorem exactR13LLL : native3View.lookup (382,3802,5,0) = some boxR13LLL := by native_decide

theorem areaR13LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,3802,5,0),boxR13LLL,exactR13LLL,hit⟩

def boxR13LLR : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(0,3537118876014220),(10878787173485113,12238635570170752),(6458161865649291,7534522176590839),(12238635570170752,13598483966856391),(8610882487532388,10763603109415485),(2719696793371278,5439393586742556),(0,2152720621883097)]

def ruleR13LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 6, 4]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR13LLR : EfficientHigh.check ruleR13LLR boxR13LLR = true := by decide +kernel

theorem areaR13LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LLR boxR13LLR).symm.trans geometryR13LLR) hit)

theorem areaR13LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13LL 5 hit with left | right
  · exact areaR13LLL p w left
  · exact areaR13LLR p w right

def boxR13LR : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(0,3537118876014220),(12238635570170752,13598483966856391),(6458161865649291,7534522176590839),(10878787173485113,13598483966856391),(8610882487532388,10763603109415485),(2719696793371278,5439393586742556),(0,2152720621883097)]

def boxR13LRL : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(0,3537118876014220),(12238635570170752,13598483966856391),(6458161865649291,7534522176590839),(10878787173485113,12238635570170752),(8610882487532388,10763603109415485),(2719696793371278,5439393586742556),(0,2152720621883097)]

def ruleR13LRL : FullHigh.Rule := .corner [⟨⟨41651435845466112,[6, 4, 7, 0, 8, 3, 1]⟩,.terminal⟩,⟨⟨27915614099195392,[6, 4, 7, 0, 2, 5, 3, 1]⟩,(.cut 0 4 true (.side 4 true) .terminal .terminal)⟩,⟨⟨2490544093266432,[6, 4, 0, 2, 5, 3, 1]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (0,1) .done (.branch (0,3) (.branch (1,3) .done .done) .done)) .done)

theorem geometryR13LRL : EfficientHigh.check ruleR13LRL boxR13LRL = true := by decide +kernel

theorem areaR13LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LRL boxR13LRL).symm.trans geometryR13LRL) hit)

def boxR13LRR : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(0,3537118876014220),(12238635570170752,13598483966856391),(6458161865649291,7534522176590839),(12238635570170752,13598483966856391),(8610882487532388,10763603109415485),(2719696793371278,5439393586742556),(0,2152720621883097)]

theorem exactR13LRR : native3View.lookup (382,3802,6,0) = some boxR13LRR := by native_decide

theorem areaR13LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,3802,6,0),boxR13LRR,exactR13LRR,hit⟩

theorem areaR13LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13LR 5 hit with left | right
  · exact areaR13LRL p w left
  · exact areaR13LRR p w right

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13L 3 hit with left | right
  · exact areaR13LL p w left
  · exact areaR13LR p w right

def boxR13R : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(3537118876014220,7074237752028440),(10878787173485113,13598483966856391),(6458161865649291,7534522176590839),(10878787173485113,13598483966856391),(8610882487532388,10763603109415485),(2719696793371278,5439393586742556),(0,2152720621883097)]

def boxR13RL : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(6458161865649291,7534522176590839),(10878787173485113,13598483966856391),(8610882487532388,10763603109415485),(2719696793371278,5439393586742556),(0,2152720621883097)]

def boxR13RLL : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(6458161865649291,7534522176590839),(10878787173485113,12238635570170752),(8610882487532388,10763603109415485),(2719696793371278,5439393586742556),(0,2152720621883097)]

theorem exactR13RLL : native3View.lookup (382,3802,7,0) = some boxR13RLL := by native_decide

theorem areaR13RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,3802,7,0),boxR13RLL,exactR13RLL,hit⟩

def boxR13RLR : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(6458161865649291,7534522176590839),(12238635570170752,13598483966856391),(8610882487532388,10763603109415485),(2719696793371278,5439393586742556),(0,2152720621883097)]

theorem exactR13RLR : native3View.lookup (382,3802,8,0) = some boxR13RLR := by native_decide

theorem areaR13RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,3802,8,0),boxR13RLR,exactR13RLR,hit⟩

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13RL 5 hit with left | right
  · exact areaR13RLL p w left
  · exact areaR13RLR p w right

def boxR13RR : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(6458161865649291,7534522176590839),(10878787173485113,13598483966856391),(8610882487532388,10763603109415485),(2719696793371278,5439393586742556),(0,2152720621883097)]

def boxR13RRL : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(6458161865649291,7534522176590839),(10878787173485113,12238635570170752),(8610882487532388,10763603109415485),(2719696793371278,5439393586742556),(0,2152720621883097)]

def ruleR13RRL : FullHigh.Rule := .corner [⟨⟨41651435845466112,[6, 4, 7, 0, 8, 3, 1]⟩,.terminal⟩,⟨⟨27915614099195392,[6, 4, 7, 0, 2, 5, 3, 1]⟩,(.cut 0 4 true (.side 4 true) .terminal .terminal)⟩,⟨⟨2490544093266432,[6, 4, 0, 2, 5, 3, 1]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (0,1) .done (.branch (0,3) (.branch (1,3) .done .done) .done)) .done)

theorem geometryR13RRL : EfficientHigh.check ruleR13RRL boxR13RRL = true := by decide +kernel

theorem areaR13RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RRL boxR13RRL).symm.trans geometryR13RRL) hit)

def boxR13RRR : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(6458161865649291,7534522176590839),(12238635570170752,13598483966856391),(8610882487532388,10763603109415485),(2719696793371278,5439393586742556),(0,2152720621883097)]

theorem exactR13RRR : native3View.lookup (382,3802,9,0) = some boxR13RRR := by native_decide

theorem areaR13RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,3802,9,0),boxR13RRR,exactR13RRR,hit⟩

theorem areaR13RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13RR 5 hit with left | right
  · exact areaR13RRL p w left
  · exact areaR13RRR p w right

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13R 3 hit with left | right
  · exact areaR13RL p w left
  · exact areaR13RR p w right

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 2 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (382,3802,2,0) = some boxR13 := by native_decide

def boxR14 : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(6458161865649291,7534522176590839),(10878787173485113,13598483966856391),(8610882487532388,10763603109415485),(0,2719696793371278),(0,2152720621883097)]

def boxR14L : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(10878787173485113,13598483966856391),(6458161865649291,7534522176590839),(10878787173485113,13598483966856391),(8610882487532388,10763603109415485),(0,2719696793371278),(0,2152720621883097)]

def boxR14LL : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(10878787173485113,12238635570170752),(6458161865649291,7534522176590839),(10878787173485113,13598483966856391),(8610882487532388,10763603109415485),(0,2719696793371278),(0,2152720621883097)]

def boxR14LLL : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(10878787173485113,12238635570170752),(6458161865649291,7534522176590839),(10878787173485113,12238635570170752),(8610882487532388,10763603109415485),(0,2719696793371278),(0,2152720621883097)]

theorem exactR14LLL : native3View.lookup (382,3802,12,0) = some boxR14LLL := by native_decide

theorem areaR14LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,3802,12,0),boxR14LLL,exactR14LLL,hit⟩

def boxR14LLR : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(10878787173485113,12238635570170752),(6458161865649291,7534522176590839),(12238635570170752,13598483966856391),(8610882487532388,10763603109415485),(0,2719696793371278),(0,2152720621883097)]

def ruleR14LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 6, 4]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR14LLR : EfficientHigh.check ruleR14LLR boxR14LLR = true := by decide +kernel

theorem areaR14LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LLR boxR14LLR).symm.trans geometryR14LLR) hit)

theorem areaR14LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14LL 5 hit with left | right
  · exact areaR14LLL p w left
  · exact areaR14LLR p w right

def boxR14LR : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(12238635570170752,13598483966856391),(6458161865649291,7534522176590839),(10878787173485113,13598483966856391),(8610882487532388,10763603109415485),(0,2719696793371278),(0,2152720621883097)]

def boxR14LRL : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(12238635570170752,13598483966856391),(6458161865649291,7534522176590839),(10878787173485113,12238635570170752),(8610882487532388,10763603109415485),(0,2719696793371278),(0,2152720621883097)]

def ruleR14LRL : FullHigh.Rule := .corner [⟨⟨41651435845466112,[6, 4, 7, 0, 8, 3, 1]⟩,.terminal⟩,⟨⟨27915614099195392,[6, 4, 7, 0, 2, 5, 3, 1]⟩,(.cut 0 4 true (.side 4 true) .terminal .terminal)⟩,⟨⟨2490544093266432,[6, 4, 0, 2, 5, 3, 1]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (0,1) .done (.branch (0,3) (.branch (1,3) .done .done) .done)) .done)

theorem geometryR14LRL : EfficientHigh.check ruleR14LRL boxR14LRL = true := by decide +kernel

theorem areaR14LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LRL boxR14LRL).symm.trans geometryR14LRL) hit)

def boxR14LRR : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(12238635570170752,13598483966856391),(6458161865649291,7534522176590839),(12238635570170752,13598483966856391),(8610882487532388,10763603109415485),(0,2719696793371278),(0,2152720621883097)]

theorem exactR14LRR : native3View.lookup (382,3802,13,0) = some boxR14LRR := by native_decide

theorem areaR14LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,3802,13,0),boxR14LRR,exactR14LRR,hit⟩

theorem areaR14LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14LR 5 hit with left | right
  · exact areaR14LRL p w left
  · exact areaR14LRR p w right

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14L 3 hit with left | right
  · exact areaR14LL p w left
  · exact areaR14LR p w right

def boxR14R : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(10611356628042660,14148475504056880),(10878787173485113,13598483966856391),(6458161865649291,7534522176590839),(10878787173485113,13598483966856391),(8610882487532388,10763603109415485),(0,2719696793371278),(0,2152720621883097)]

def ruleR14R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 6, 4, 7]⟩,(.rotate 5 .terminal)⟩] (.branch (1,1) (.branch (0,1) .done (.branch (2,1) .done .done)) .done)

theorem geometryR14R : EfficientHigh.check ruleR14R boxR14R = true := by decide +kernel

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14R boxR14R).symm.trans geometryR14R) hit)

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 2 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (382,3802,4,0) = some boxR14 := by native_decide

def boxR15 : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(6458161865649291,7534522176590839),(10878787173485113,13598483966856391),(8610882487532388,10763603109415485),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR15L : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(10878787173485113,13598483966856391),(6458161865649291,7534522176590839),(10878787173485113,13598483966856391),(8610882487532388,10763603109415485),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR15LL : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(10878787173485113,12238635570170752),(6458161865649291,7534522176590839),(10878787173485113,13598483966856391),(8610882487532388,10763603109415485),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR15LLL : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(10878787173485113,12238635570170752),(6458161865649291,7534522176590839),(10878787173485113,12238635570170752),(8610882487532388,10763603109415485),(0,2719696793371278),(2152720621883097,4305441243766194)]

theorem exactR15LLL : native3View.lookup (382,3802,14,0) = some boxR15LLL := by native_decide

theorem areaR15LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,3802,14,0),boxR15LLL,exactR15LLL,hit⟩

def boxR15LLR : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(10878787173485113,12238635570170752),(6458161865649291,7534522176590839),(12238635570170752,13598483966856391),(8610882487532388,10763603109415485),(0,2719696793371278),(2152720621883097,4305441243766194)]

theorem exactR15LLR : native3View.lookup (382,3802,15,0) = some boxR15LLR := by native_decide

theorem areaR15LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,3802,15,0),boxR15LLR,exactR15LLR,hit⟩

theorem areaR15LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15LL 5 hit with left | right
  · exact areaR15LLL p w left
  · exact areaR15LLR p w right

def boxR15LR : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(12238635570170752,13598483966856391),(6458161865649291,7534522176590839),(10878787173485113,13598483966856391),(8610882487532388,10763603109415485),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR15LRL : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(12238635570170752,13598483966856391),(6458161865649291,7534522176590839),(10878787173485113,12238635570170752),(8610882487532388,10763603109415485),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR15LRL : FullHigh.Rule := .corner [⟨⟨41651435845466112,[6, 4, 7, 0, 8, 3, 1]⟩,.terminal⟩,⟨⟨27915614099195392,[6, 4, 7, 0, 2, 5, 3, 1]⟩,(.cut 0 4 true (.side 4 true) .terminal .terminal)⟩,⟨⟨2490544093266432,[6, 4, 0, 2, 5, 3, 1]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (0,1) .done (.branch (0,3) (.branch (1,3) .done .done) .done)) .done)

theorem geometryR15LRL : EfficientHigh.check ruleR15LRL boxR15LRL = true := by decide +kernel

theorem areaR15LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LRL boxR15LRL).symm.trans geometryR15LRL) hit)

def boxR15LRR : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(12238635570170752,13598483966856391),(6458161865649291,7534522176590839),(12238635570170752,13598483966856391),(8610882487532388,10763603109415485),(0,2719696793371278),(2152720621883097,4305441243766194)]

theorem exactR15LRR : native3View.lookup (382,3802,16,0) = some boxR15LRR := by native_decide

theorem areaR15LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,3802,16,0),boxR15LRR,exactR15LRR,hit⟩

theorem areaR15LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15LR 5 hit with left | right
  · exact areaR15LRL p w left
  · exact areaR15LRR p w right

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15L 3 hit with left | right
  · exact areaR15LL p w left
  · exact areaR15LR p w right

def boxR15R : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(10611356628042660,14148475504056880),(10878787173485113,13598483966856391),(6458161865649291,7534522176590839),(10878787173485113,13598483966856391),(8610882487532388,10763603109415485),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR15RL : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(10611356628042660,14148475504056880),(10878787173485113,12238635570170752),(6458161865649291,7534522176590839),(10878787173485113,13598483966856391),(8610882487532388,10763603109415485),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR15RLL : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(10611356628042660,14148475504056880),(10878787173485113,12238635570170752),(6458161865649291,7534522176590839),(10878787173485113,12238635570170752),(8610882487532388,10763603109415485),(0,2719696793371278),(2152720621883097,4305441243766194)]

theorem exactR15RLL : native3View.lookup (382,3802,17,0) = some boxR15RLL := by native_decide

theorem areaR15RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,3802,17,0),boxR15RLL,exactR15RLL,hit⟩

def boxR15RLR : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(10611356628042660,14148475504056880),(10878787173485113,12238635570170752),(6458161865649291,7534522176590839),(12238635570170752,13598483966856391),(8610882487532388,10763603109415485),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR15RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 11, 6, 4]⟩,(.rotate 7 .terminal)⟩] .done

theorem geometryR15RLR : EfficientHigh.check ruleR15RLR boxR15RLR = true := by decide +kernel

theorem areaR15RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RLR boxR15RLR).symm.trans geometryR15RLR) hit)

theorem areaR15RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15RL 5 hit with left | right
  · exact areaR15RLL p w left
  · exact areaR15RLR p w right

def boxR15RR : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(10611356628042660,14148475504056880),(12238635570170752,13598483966856391),(6458161865649291,7534522176590839),(10878787173485113,13598483966856391),(8610882487532388,10763603109415485),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR15RRL : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(10611356628042660,14148475504056880),(12238635570170752,13598483966856391),(6458161865649291,7534522176590839),(10878787173485113,12238635570170752),(8610882487532388,10763603109415485),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR15RRL : FullHigh.Rule := .corner [⟨⟨41651435845466112,[6, 4, 7, 0, 8, 3, 1]⟩,.terminal⟩,⟨⟨27915614099195392,[6, 4, 7, 0, 2, 5, 3, 1]⟩,(.cut 0 4 true (.side 4 true) .terminal .terminal)⟩,⟨⟨2490544093266432,[6, 4, 0, 2, 5, 3, 1]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (0,1) .done (.branch (0,3) (.branch (1,3) .done .done) .done)) .done)

theorem geometryR15RRL : EfficientHigh.check ruleR15RRL boxR15RRL = true := by decide +kernel

theorem areaR15RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RRL boxR15RRL).symm.trans geometryR15RRL) hit)

def boxR15RRR : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(10611356628042660,14148475504056880),(12238635570170752,13598483966856391),(6458161865649291,7534522176590839),(12238635570170752,13598483966856391),(8610882487532388,10763603109415485),(0,2719696793371278),(2152720621883097,4305441243766194)]

theorem exactR15RRR : native3View.lookup (382,3802,18,0) = some boxR15RRR := by native_decide

theorem areaR15RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,3802,18,0),boxR15RRR,exactR15RRR,hit⟩

theorem areaR15RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15RR 5 hit with left | right
  · exact areaR15RRL p w left
  · exact areaR15RRR p w right

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15R 3 hit with left | right
  · exact areaR15RL p w left
  · exact areaR15RR p w right

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 2 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (382,3802,5,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0382B028
