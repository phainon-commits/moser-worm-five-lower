import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0638B006
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(14148475504056880,18864634005409174),(254672559073023850,261746796825052290),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(4843621399236968,5381801554707742),(2719696793371278,5439393586742556),(6458161865649291,8610882487532388),(0,2719696793371278),(0,2152720621883097)]

def boxR00L : Box := [(14148475504056880,18864634005409174),(254672559073023850,258209677949038070),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(4843621399236968,5381801554707742),(2719696793371278,5439393586742556),(6458161865649291,8610882487532388),(0,2719696793371278),(0,2152720621883097)]

def boxR00LL : Box := [(14148475504056880,18864634005409174),(254672559073023850,258209677949038070),(7074237752028440,10611356628042660),(13598483966856391,16318180760227669),(4843621399236968,5381801554707742),(2719696793371278,5439393586742556),(6458161865649291,8610882487532388),(0,2719696793371278),(0,2152720621883097)]

def boxR00LLL : Box := [(14148475504056880,18864634005409174),(254672559073023850,258209677949038070),(7074237752028440,10611356628042660),(13598483966856391,14958332363542030),(4843621399236968,5381801554707742),(2719696793371278,5439393586742556),(6458161865649291,8610882487532388),(0,2719696793371278),(0,2152720621883097)]

def ruleR00LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 11, 5, 4, 6]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 5 true) .terminal .terminal))⟩] (.branch (1,1) (.branch (2,3) (.branch (2,0) (.branch (0,1) .done (.branch (1,3) .done (.branch (0,3) .done .done))) .done) .done) .done)

theorem geometryR00LLL : EfficientHigh.check ruleR00LLL boxR00LLL = true := by decide +kernel

theorem areaR00LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LLL boxR00LLL).symm.trans geometryR00LLL) hit)

def boxR00LLR : Box := [(14148475504056880,18864634005409174),(254672559073023850,258209677949038070),(7074237752028440,10611356628042660),(14958332363542030,16318180760227669),(4843621399236968,5381801554707742),(2719696793371278,5439393586742556),(6458161865649291,8610882487532388),(0,2719696793371278),(0,2152720621883097)]

def ruleR00LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 4]⟩,.terminal⟩] .done

theorem geometryR00LLR : EfficientHigh.check ruleR00LLR boxR00LLR = true := by decide +kernel

theorem areaR00LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LLR boxR00LLR).symm.trans geometryR00LLR) hit)

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LL 3 hit with left | right
  · exact areaR00LLL p w left
  · exact areaR00LLR p w right

def boxR00LR : Box := [(14148475504056880,18864634005409174),(254672559073023850,258209677949038070),(10611356628042660,14148475504056880),(13598483966856391,16318180760227669),(4843621399236968,5381801554707742),(2719696793371278,5439393586742556),(6458161865649291,8610882487532388),(0,2719696793371278),(0,2152720621883097)]

def ruleR00LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 11, 5, 4, 6]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 5 true) .terminal .terminal))⟩] .done

theorem geometryR00LR : EfficientHigh.check ruleR00LR boxR00LR = true := by decide +kernel

theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LR boxR00LR).symm.trans geometryR00LR) hit)

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 2 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right

def boxR00R : Box := [(14148475504056880,18864634005409174),(258209677949038070,261746796825052290),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(4843621399236968,5381801554707742),(2719696793371278,5439393586742556),(6458161865649291,8610882487532388),(0,2719696793371278),(0,2152720621883097)]

def boxR00RL : Box := [(14148475504056880,18864634005409174),(258209677949038070,261746796825052290),(7074237752028440,10611356628042660),(13598483966856391,16318180760227669),(4843621399236968,5381801554707742),(2719696793371278,5439393586742556),(6458161865649291,8610882487532388),(0,2719696793371278),(0,2152720621883097)]

def boxR00RLL : Box := [(14148475504056880,18864634005409174),(258209677949038070,261746796825052290),(7074237752028440,10611356628042660),(13598483966856391,14958332363542030),(4843621399236968,5381801554707742),(2719696793371278,5439393586742556),(6458161865649291,8610882487532388),(0,2719696793371278),(0,2152720621883097)]

theorem exactR00RLL : native3View.lookup (638,1900,2,0) = some boxR00RLL := by native_decide

theorem areaR00RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(638,1900,2,0),boxR00RLL,exactR00RLL,hit⟩

def boxR00RLR : Box := [(14148475504056880,18864634005409174),(258209677949038070,261746796825052290),(7074237752028440,10611356628042660),(14958332363542030,16318180760227669),(4843621399236968,5381801554707742),(2719696793371278,5439393586742556),(6458161865649291,8610882487532388),(0,2719696793371278),(0,2152720621883097)]

def ruleR00RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 4]⟩,.terminal⟩] .done

theorem geometryR00RLR : EfficientHigh.check ruleR00RLR boxR00RLR = true := by decide +kernel

theorem areaR00RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RLR boxR00RLR).symm.trans geometryR00RLR) hit)

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00RL 3 hit with left | right
  · exact areaR00RLL p w left
  · exact areaR00RLR p w right

def boxR00RR : Box := [(14148475504056880,18864634005409174),(258209677949038070,261746796825052290),(10611356628042660,14148475504056880),(13598483966856391,16318180760227669),(4843621399236968,5381801554707742),(2719696793371278,5439393586742556),(6458161865649291,8610882487532388),(0,2719696793371278),(0,2152720621883097)]

def ruleR00RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 11, 5, 6]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (2,3) .done .done) .done)

theorem geometryR00RR : EfficientHigh.check ruleR00RR boxR00RR = true := by decide +kernel

theorem areaR00RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RR boxR00RR).symm.trans geometryR00RR) hit)

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00R 2 hit with left | right
  · exact areaR00RL p w left
  · exact areaR00RR p w right

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 1 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (638,1900,1,0) = some boxR00 := by native_decide

def boxR01 : Box := [(9432317002704587,18864634005409174),(254672559073023850,261746796825052290),(0,7074237752028440),(13598483966856391,16318180760227669),(4305441243766194,5381801554707742),(5439393586742556,8159090380113834),(6458161865649291,8610882487532388),(0,2719696793371278),(0,2152720621883097)]

def boxR01L : Box := [(9432317002704587,14148475504056880),(254672559073023850,261746796825052290),(0,7074237752028440),(13598483966856391,16318180760227669),(4305441243766194,5381801554707742),(5439393586742556,8159090380113834),(6458161865649291,8610882487532388),(0,2719696793371278),(0,2152720621883097)]

def boxR01LL : Box := [(9432317002704587,14148475504056880),(254672559073023850,258209677949038070),(0,7074237752028440),(13598483966856391,16318180760227669),(4305441243766194,5381801554707742),(5439393586742556,8159090380113834),(6458161865649291,8610882487532388),(0,2719696793371278),(0,2152720621883097)]

def ruleR01LL : FullHigh.Rule := .corner [⟨⟨13068827802598400,[7, 3, 1, 5, 4, 0]⟩,(.cut 2 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨31346267864832256,[0, 2, 3, 1, 4]⟩,.terminal⟩,⟨⟨9786292639304704,[0, 7, 3, 1, 4]⟩,.terminal⟩,⟨⟨17856205731192576,[3, 1, 5, 4, 6, 0, 2]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR01LL : EfficientHigh.check ruleR01LL boxR01LL = true := by decide +kernel

theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LL boxR01LL).symm.trans geometryR01LL) hit)

def boxR01LR : Box := [(9432317002704587,14148475504056880),(258209677949038070,261746796825052290),(0,7074237752028440),(13598483966856391,16318180760227669),(4305441243766194,5381801554707742),(5439393586742556,8159090380113834),(6458161865649291,8610882487532388),(0,2719696793371278),(0,2152720621883097)]

def boxR01LRL : Box := [(9432317002704587,14148475504056880),(258209677949038070,261746796825052290),(0,3537118876014220),(13598483966856391,16318180760227669),(4305441243766194,5381801554707742),(5439393586742556,8159090380113834),(6458161865649291,8610882487532388),(0,2719696793371278),(0,2152720621883097)]

def ruleR01LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 3, 1, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR01LRL : EfficientHigh.check ruleR01LRL boxR01LRL = true := by decide +kernel

theorem areaR01LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LRL boxR01LRL).symm.trans geometryR01LRL) hit)

def boxR01LRR : Box := [(9432317002704587,14148475504056880),(258209677949038070,261746796825052290),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(4305441243766194,5381801554707742),(5439393586742556,8159090380113834),(6458161865649291,8610882487532388),(0,2719696793371278),(0,2152720621883097)]

theorem exactR01LRR : native3View.lookup (638,1901,0,0) = some boxR01LRR := by native_decide

theorem areaR01LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(638,1901,0,0),boxR01LRR,exactR01LRR,hit⟩

theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01LR 2 hit with left | right
  · exact areaR01LRL p w left
  · exact areaR01LRR p w right

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 1 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right

def boxR01R : Box := [(14148475504056880,18864634005409174),(254672559073023850,261746796825052290),(0,7074237752028440),(13598483966856391,16318180760227669),(4305441243766194,5381801554707742),(5439393586742556,8159090380113834),(6458161865649291,8610882487532388),(0,2719696793371278),(0,2152720621883097)]

def ruleR01R : FullHigh.Rule := .corner [⟨⟨13068827802598400,[7, 3, 1, 5, 4, 0]⟩,(.cut 2 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨31346267864832256,[0, 2, 3, 1, 4]⟩,.terminal⟩,⟨⟨9786292639304704,[0, 7, 3, 1, 4]⟩,.terminal⟩,⟨⟨17856205731192576,[3, 1, 5, 4, 6, 0, 2]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩] (.branch (0,1) .done (.branch (1,0) (.branch (1,3) .done .done) .done))

theorem geometryR01R : EfficientHigh.check ruleR01R boxR01R = true := by decide +kernel

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01R boxR01R).symm.trans geometryR01R) hit)

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 0 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (638,1901,0,0) = some boxR01 := by native_decide

def boxR02 : Box := [(9432317002704587,18864634005409174),(254672559073023850,261746796825052290),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(4305441243766194,5381801554707742),(5439393586742556,8159090380113834),(6458161865649291,8610882487532388),(0,2719696793371278),(0,2152720621883097)]

def boxR02L : Box := [(9432317002704587,14148475504056880),(254672559073023850,261746796825052290),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(4305441243766194,5381801554707742),(5439393586742556,8159090380113834),(6458161865649291,8610882487532388),(0,2719696793371278),(0,2152720621883097)]

def boxR02LL : Box := [(9432317002704587,14148475504056880),(254672559073023850,258209677949038070),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(4305441243766194,5381801554707742),(5439393586742556,8159090380113834),(6458161865649291,8610882487532388),(0,2719696793371278),(0,2152720621883097)]

def ruleR02LL : FullHigh.Rule := .corner [⟨⟨13068827802598400,[7, 3, 1, 5, 4, 0]⟩,(.cut 2 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨31346267864832256,[0, 2, 3, 1, 4]⟩,.terminal⟩,⟨⟨9786292639304704,[0, 7, 3, 1, 4]⟩,.terminal⟩,⟨⟨17856205731192576,[3, 1, 5, 4, 6, 0, 2]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR02LL : EfficientHigh.check ruleR02LL boxR02LL = true := by decide +kernel

theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LL boxR02LL).symm.trans geometryR02LL) hit)

def boxR02LR : Box := [(9432317002704587,14148475504056880),(258209677949038070,261746796825052290),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(4305441243766194,5381801554707742),(5439393586742556,8159090380113834),(6458161865649291,8610882487532388),(0,2719696793371278),(0,2152720621883097)]

def boxR02LRL : Box := [(9432317002704587,14148475504056880),(258209677949038070,261746796825052290),(7074237752028440,10611356628042660),(13598483966856391,16318180760227669),(4305441243766194,5381801554707742),(5439393586742556,8159090380113834),(6458161865649291,8610882487532388),(0,2719696793371278),(0,2152720621883097)]

theorem exactR02LRL : native3View.lookup (638,1901,1,0) = some boxR02LRL := by native_decide

theorem areaR02LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(638,1901,1,0),boxR02LRL,exactR02LRL,hit⟩

def boxR02LRR : Box := [(9432317002704587,14148475504056880),(258209677949038070,261746796825052290),(10611356628042660,14148475504056880),(13598483966856391,16318180760227669),(4305441243766194,5381801554707742),(5439393586742556,8159090380113834),(6458161865649291,8610882487532388),(0,2719696793371278),(0,2152720621883097)]

def ruleR02LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 11, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR02LRR : EfficientHigh.check ruleR02LRR boxR02LRR = true := by decide +kernel

theorem areaR02LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LRR boxR02LRR).symm.trans geometryR02LRR) hit)

theorem areaR02LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02LR 2 hit with left | right
  · exact areaR02LRL p w left
  · exact areaR02LRR p w right

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02L 1 hit with left | right
  · exact areaR02LL p w left
  · exact areaR02LR p w right

def boxR02R : Box := [(14148475504056880,18864634005409174),(254672559073023850,261746796825052290),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(4305441243766194,5381801554707742),(5439393586742556,8159090380113834),(6458161865649291,8610882487532388),(0,2719696793371278),(0,2152720621883097)]

def ruleR02R : FullHigh.Rule := .corner [⟨⟨13068827802598400,[7, 3, 1, 5, 4, 0]⟩,(.cut 2 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨31346267864832256,[0, 2, 3, 1, 4]⟩,.terminal⟩,⟨⟨9786292639304704,[0, 7, 3, 1, 4]⟩,.terminal⟩,⟨⟨17856205731192576,[3, 1, 5, 4, 6, 0, 2]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩] (.branch (0,1) .done (.branch (1,0) (.branch (1,3) .done .done) .done))

theorem geometryR02R : EfficientHigh.check ruleR02R boxR02R = true := by decide +kernel

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02R boxR02R).symm.trans geometryR02R) hit)

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 0 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (638,1901,1,0) = some boxR02 := by native_decide

def boxR03 : Box := [(14148475504056880,18864634005409174),(254672559073023850,261746796825052290),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(5381801554707742,6458161865649291),(0,5439393586742556),(6458161865649291,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

def boxR03L : Box := [(14148475504056880,18864634005409174),(254672559073023850,261746796825052290),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(5381801554707742,6458161865649291),(0,2719696793371278),(6458161865649291,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

def boxR03LL : Box := [(14148475504056880,18864634005409174),(254672559073023850,261746796825052290),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(5381801554707742,6458161865649291),(0,2719696793371278),(6458161865649291,8610882487532388),(0,2719696793371278),(0,2152720621883097)]

def boxR03LLL : Box := [(14148475504056880,18864634005409174),(254672559073023850,258209677949038070),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(5381801554707742,6458161865649291),(0,2719696793371278),(6458161865649291,8610882487532388),(0,2719696793371278),(0,2152720621883097)]

theorem exactR03LLL : native3View.lookup (638,1903,0,0) = some boxR03LLL := by native_decide

theorem areaR03LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(638,1903,0,0),boxR03LLL,exactR03LLL,hit⟩

def boxR03LLR : Box := [(14148475504056880,18864634005409174),(258209677949038070,261746796825052290),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(5381801554707742,6458161865649291),(0,2719696793371278),(6458161865649291,8610882487532388),(0,2719696793371278),(0,2152720621883097)]

theorem exactR03LLR : native3View.lookup (638,1903,1,0) = some boxR03LLR := by native_decide

theorem areaR03LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(638,1903,1,0),boxR03LLR,exactR03LLR,hit⟩

theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03LL 1 hit with left | right
  · exact areaR03LLL p w left
  · exact areaR03LLR p w right

def boxR03LR : Box := [(14148475504056880,18864634005409174),(254672559073023850,261746796825052290),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(5381801554707742,6458161865649291),(0,2719696793371278),(6458161865649291,8610882487532388),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR03LRL : Box := [(14148475504056880,18864634005409174),(254672559073023850,258209677949038070),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(5381801554707742,6458161865649291),(0,2719696793371278),(6458161865649291,8610882487532388),(0,2719696793371278),(2152720621883097,4305441243766194)]

theorem exactR03LRL : native3View.lookup (638,1903,2,0) = some boxR03LRL := by native_decide

theorem areaR03LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(638,1903,2,0),boxR03LRL,exactR03LRL,hit⟩

def boxR03LRR : Box := [(14148475504056880,18864634005409174),(258209677949038070,261746796825052290),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(5381801554707742,6458161865649291),(0,2719696793371278),(6458161865649291,8610882487532388),(0,2719696793371278),(2152720621883097,4305441243766194)]

theorem exactR03LRR : native3View.lookup (638,1903,3,0) = some boxR03LRR := by native_decide

theorem areaR03LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(638,1903,3,0),boxR03LRR,exactR03LRR,hit⟩

theorem areaR03LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03LR 1 hit with left | right
  · exact areaR03LRL p w left
  · exact areaR03LRR p w right

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03L 8 hit with left | right
  · exact areaR03LL p w left
  · exact areaR03LR p w right

def boxR03R : Box := [(14148475504056880,18864634005409174),(254672559073023850,261746796825052290),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(5381801554707742,6458161865649291),(2719696793371278,5439393586742556),(6458161865649291,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

def boxR03RL : Box := [(14148475504056880,18864634005409174),(254672559073023850,261746796825052290),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(5381801554707742,6458161865649291),(2719696793371278,5439393586742556),(6458161865649291,8610882487532388),(0,2719696793371278),(0,2152720621883097)]

def boxR03RLL : Box := [(14148475504056880,18864634005409174),(254672559073023850,258209677949038070),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(5381801554707742,6458161865649291),(2719696793371278,5439393586742556),(6458161865649291,8610882487532388),(0,2719696793371278),(0,2152720621883097)]

theorem exactR03RLL : native3View.lookup (638,1903,4,0) = some boxR03RLL := by native_decide

theorem areaR03RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(638,1903,4,0),boxR03RLL,exactR03RLL,hit⟩

def boxR03RLR : Box := [(14148475504056880,18864634005409174),(258209677949038070,261746796825052290),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(5381801554707742,6458161865649291),(2719696793371278,5439393586742556),(6458161865649291,8610882487532388),(0,2719696793371278),(0,2152720621883097)]

theorem exactR03RLR : native3View.lookup (638,1903,5,0) = some boxR03RLR := by native_decide

theorem areaR03RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(638,1903,5,0),boxR03RLR,exactR03RLR,hit⟩

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03RL 1 hit with left | right
  · exact areaR03RLL p w left
  · exact areaR03RLR p w right

def boxR03RR : Box := [(14148475504056880,18864634005409174),(254672559073023850,261746796825052290),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(5381801554707742,6458161865649291),(2719696793371278,5439393586742556),(6458161865649291,8610882487532388),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR03RRL : Box := [(14148475504056880,18864634005409174),(254672559073023850,258209677949038070),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(5381801554707742,6458161865649291),(2719696793371278,5439393586742556),(6458161865649291,8610882487532388),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR03RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 1, 11, 5, 4, 6, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩] .done

theorem geometryR03RRL : EfficientHigh.check ruleR03RRL boxR03RRL = true := by decide +kernel

theorem areaR03RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RRL boxR03RRL).symm.trans geometryR03RRL) hit)

def boxR03RRR : Box := [(14148475504056880,18864634005409174),(258209677949038070,261746796825052290),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(5381801554707742,6458161865649291),(2719696793371278,5439393586742556),(6458161865649291,8610882487532388),(0,2719696793371278),(2152720621883097,4305441243766194)]

theorem exactR03RRR : native3View.lookup (638,1903,6,0) = some boxR03RRR := by native_decide

theorem areaR03RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(638,1903,6,0),boxR03RRR,exactR03RRR,hit⟩

theorem areaR03RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03RR 1 hit with left | right
  · exact areaR03RRL p w left
  · exact areaR03RRR p w right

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

theorem source_R03 : hybridView.lookup (638,1903,0,0) = some boxR03 := by native_decide

def boxR04 : Box := [(14148475504056880,18864634005409174),(254672559073023850,261746796825052290),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(5381801554707742,6458161865649291),(0,5439393586742556),(6458161865649291,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

def boxR04L : Box := [(14148475504056880,18864634005409174),(254672559073023850,261746796825052290),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(5381801554707742,6458161865649291),(0,2719696793371278),(6458161865649291,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

def ruleR04L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 2, 1, 11, 4, 6]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR04L : EfficientHigh.check ruleR04L boxR04L = true := by decide +kernel

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04L boxR04L).symm.trans geometryR04L) hit)

def boxR04R : Box := [(14148475504056880,18864634005409174),(254672559073023850,261746796825052290),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(5381801554707742,6458161865649291),(2719696793371278,5439393586742556),(6458161865649291,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

def boxR04RL : Box := [(14148475504056880,18864634005409174),(254672559073023850,261746796825052290),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(5381801554707742,6458161865649291),(2719696793371278,5439393586742556),(6458161865649291,8610882487532388),(0,2719696793371278),(0,2152720621883097)]

def boxR04RLL : Box := [(14148475504056880,18864634005409174),(254672559073023850,258209677949038070),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(5381801554707742,6458161865649291),(2719696793371278,5439393586742556),(6458161865649291,8610882487532388),(0,2719696793371278),(0,2152720621883097)]

theorem exactR04RLL : native3View.lookup (638,1903,7,0) = some boxR04RLL := by native_decide

theorem areaR04RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(638,1903,7,0),boxR04RLL,exactR04RLL,hit⟩

def boxR04RLR : Box := [(14148475504056880,18864634005409174),(258209677949038070,261746796825052290),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(5381801554707742,6458161865649291),(2719696793371278,5439393586742556),(6458161865649291,8610882487532388),(0,2719696793371278),(0,2152720621883097)]

theorem exactR04RLR : native3View.lookup (638,1903,8,0) = some boxR04RLR := by native_decide

theorem areaR04RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(638,1903,8,0),boxR04RLR,exactR04RLR,hit⟩

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04RL 1 hit with left | right
  · exact areaR04RLL p w left
  · exact areaR04RLR p w right

def boxR04RR : Box := [(14148475504056880,18864634005409174),(254672559073023850,261746796825052290),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(5381801554707742,6458161865649291),(2719696793371278,5439393586742556),(6458161865649291,8610882487532388),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR04RRL : Box := [(14148475504056880,18864634005409174),(254672559073023850,258209677949038070),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(5381801554707742,6458161865649291),(2719696793371278,5439393586742556),(6458161865649291,8610882487532388),(0,2719696793371278),(2152720621883097,4305441243766194)]

theorem exactR04RRL : native3View.lookup (638,1903,9,0) = some boxR04RRL := by native_decide

theorem areaR04RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(638,1903,9,0),boxR04RRL,exactR04RRL,hit⟩

def boxR04RRR : Box := [(14148475504056880,18864634005409174),(258209677949038070,261746796825052290),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(5381801554707742,6458161865649291),(2719696793371278,5439393586742556),(6458161865649291,8610882487532388),(0,2719696793371278),(2152720621883097,4305441243766194)]

theorem exactR04RRR : native3View.lookup (638,1903,10,0) = some boxR04RRR := by native_decide

theorem areaR04RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(638,1903,10,0),boxR04RRR,exactR04RRR,hit⟩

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

theorem source_R04 : hybridView.lookup (638,1903,1,0) = some boxR04 := by native_decide

def boxR05 : Box := [(14148475504056880,18864634005409174),(254672559073023850,261746796825052290),(7074237752028440,14148475504056880),(10878787173485113,16318180760227669),(5381801554707742,6458161865649291),(5439393586742556,8159090380113834),(6458161865649291,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

def boxR05L : Box := [(14148475504056880,18864634005409174),(254672559073023850,261746796825052290),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(5381801554707742,6458161865649291),(5439393586742556,8159090380113834),(6458161865649291,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

def boxR05LL : Box := [(14148475504056880,18864634005409174),(254672559073023850,261746796825052290),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(5381801554707742,6458161865649291),(5439393586742556,8159090380113834),(6458161865649291,8610882487532388),(0,2719696793371278),(0,2152720621883097)]

def boxR05LLL : Box := [(14148475504056880,18864634005409174),(254672559073023850,258209677949038070),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(5381801554707742,6458161865649291),(5439393586742556,8159090380113834),(6458161865649291,8610882487532388),(0,2719696793371278),(0,2152720621883097)]

def ruleR05LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 8, 1, 11, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR05LLL : EfficientHigh.check ruleR05LLL boxR05LLL = true := by decide +kernel

theorem areaR05LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LLL boxR05LLL).symm.trans geometryR05LLL) hit)

def boxR05LLR : Box := [(14148475504056880,18864634005409174),(258209677949038070,261746796825052290),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(5381801554707742,6458161865649291),(5439393586742556,8159090380113834),(6458161865649291,8610882487532388),(0,2719696793371278),(0,2152720621883097)]

theorem exactR05LLR : native3View.lookup (638,1903,11,0) = some boxR05LLR := by native_decide

theorem areaR05LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(638,1903,11,0),boxR05LLR,exactR05LLR,hit⟩

theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05LL 1 hit with left | right
  · exact areaR05LLL p w left
  · exact areaR05LLR p w right

def boxR05LR : Box := [(14148475504056880,18864634005409174),(254672559073023850,261746796825052290),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(5381801554707742,6458161865649291),(5439393586742556,8159090380113834),(6458161865649291,8610882487532388),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR05LRL : Box := [(14148475504056880,18864634005409174),(254672559073023850,258209677949038070),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(5381801554707742,6458161865649291),(5439393586742556,8159090380113834),(6458161865649291,8610882487532388),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR05LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 1, 11, 5, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR05LRL : EfficientHigh.check ruleR05LRL boxR05LRL = true := by decide +kernel

theorem areaR05LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LRL boxR05LRL).symm.trans geometryR05LRL) hit)

def boxR05LRR : Box := [(14148475504056880,18864634005409174),(258209677949038070,261746796825052290),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(5381801554707742,6458161865649291),(5439393586742556,8159090380113834),(6458161865649291,8610882487532388),(0,2719696793371278),(2152720621883097,4305441243766194)]

theorem exactR05LRR : native3View.lookup (638,1903,12,0) = some boxR05LRR := by native_decide

theorem areaR05LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(638,1903,12,0),boxR05LRR,exactR05LRR,hit⟩

theorem areaR05LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05LR 1 hit with left | right
  · exact areaR05LRL p w left
  · exact areaR05LRR p w right

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05L 8 hit with left | right
  · exact areaR05LL p w left
  · exact areaR05LR p w right

def boxR05R : Box := [(14148475504056880,18864634005409174),(254672559073023850,261746796825052290),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(5381801554707742,6458161865649291),(5439393586742556,8159090380113834),(6458161865649291,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

def boxR05RL : Box := [(14148475504056880,18864634005409174),(254672559073023850,261746796825052290),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(5381801554707742,6458161865649291),(5439393586742556,8159090380113834),(6458161865649291,8610882487532388),(0,2719696793371278),(0,2152720621883097)]

def boxR05RLL : Box := [(14148475504056880,18864634005409174),(254672559073023850,258209677949038070),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(5381801554707742,6458161865649291),(5439393586742556,8159090380113834),(6458161865649291,8610882487532388),(0,2719696793371278),(0,2152720621883097)]

theorem exactR05RLL : native3View.lookup (638,1903,13,0) = some boxR05RLL := by native_decide

theorem areaR05RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(638,1903,13,0),boxR05RLL,exactR05RLL,hit⟩

def boxR05RLR : Box := [(14148475504056880,18864634005409174),(258209677949038070,261746796825052290),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(5381801554707742,6458161865649291),(5439393586742556,8159090380113834),(6458161865649291,8610882487532388),(0,2719696793371278),(0,2152720621883097)]

theorem exactR05RLR : native3View.lookup (638,1903,14,0) = some boxR05RLR := by native_decide

theorem areaR05RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(638,1903,14,0),boxR05RLR,exactR05RLR,hit⟩

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05RL 1 hit with left | right
  · exact areaR05RLL p w left
  · exact areaR05RLR p w right

def boxR05RR : Box := [(14148475504056880,18864634005409174),(254672559073023850,261746796825052290),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(5381801554707742,6458161865649291),(5439393586742556,8159090380113834),(6458161865649291,8610882487532388),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR05RRL : Box := [(14148475504056880,18864634005409174),(254672559073023850,258209677949038070),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(5381801554707742,6458161865649291),(5439393586742556,8159090380113834),(6458161865649291,8610882487532388),(0,2719696793371278),(2152720621883097,4305441243766194)]

theorem exactR05RRL : native3View.lookup (638,1903,15,0) = some boxR05RRL := by native_decide

theorem areaR05RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(638,1903,15,0),boxR05RRL,exactR05RRL,hit⟩

def boxR05RRR : Box := [(14148475504056880,18864634005409174),(258209677949038070,261746796825052290),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(5381801554707742,6458161865649291),(5439393586742556,8159090380113834),(6458161865649291,8610882487532388),(0,2719696793371278),(2152720621883097,4305441243766194)]

theorem exactR05RRR : native3View.lookup (638,1903,16,0) = some boxR05RRR := by native_decide

theorem areaR05RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(638,1903,16,0),boxR05RRR,exactR05RRR,hit⟩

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
  rcases closedChildren_cover (nativeCoord p) boxR05 3 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (638,1903,2,0) = some boxR05 := by native_decide

def boxR06 : Box := [(14148475504056880,18864634005409174),(254672559073023850,261746796825052290),(7074237752028440,14148475504056880),(10878787173485113,16318180760227669),(5381801554707742,6458161865649291),(8159090380113834,10878787173485113),(6458161865649291,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

def boxR06L : Box := [(14148475504056880,18864634005409174),(254672559073023850,261746796825052290),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(5381801554707742,6458161865649291),(8159090380113834,10878787173485113),(6458161865649291,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

def ruleR06L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 5, 4]⟩,.terminal⟩] .done

theorem geometryR06L : EfficientHigh.check ruleR06L boxR06L = true := by decide +kernel

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06L boxR06L).symm.trans geometryR06L) hit)

def boxR06R : Box := [(14148475504056880,18864634005409174),(254672559073023850,261746796825052290),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(5381801554707742,6458161865649291),(8159090380113834,10878787173485113),(6458161865649291,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

def boxR06RL : Box := [(14148475504056880,18864634005409174),(254672559073023850,261746796825052290),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(5381801554707742,6458161865649291),(8159090380113834,10878787173485113),(6458161865649291,8610882487532388),(0,2719696793371278),(0,2152720621883097)]

def boxR06RLL : Box := [(14148475504056880,18864634005409174),(254672559073023850,258209677949038070),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(5381801554707742,6458161865649291),(8159090380113834,10878787173485113),(6458161865649291,8610882487532388),(0,2719696793371278),(0,2152720621883097)]

def ruleR06RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 8, 1, 11, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR06RLL : EfficientHigh.check ruleR06RLL boxR06RLL = true := by decide +kernel

theorem areaR06RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RLL boxR06RLL).symm.trans geometryR06RLL) hit)

def boxR06RLR : Box := [(14148475504056880,18864634005409174),(258209677949038070,261746796825052290),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(5381801554707742,6458161865649291),(8159090380113834,10878787173485113),(6458161865649291,8610882487532388),(0,2719696793371278),(0,2152720621883097)]

theorem exactR06RLR : native3View.lookup (638,1903,17,0) = some boxR06RLR := by native_decide

theorem areaR06RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(638,1903,17,0),boxR06RLR,exactR06RLR,hit⟩

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06RL 1 hit with left | right
  · exact areaR06RLL p w left
  · exact areaR06RLR p w right

def boxR06RR : Box := [(14148475504056880,18864634005409174),(254672559073023850,261746796825052290),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(5381801554707742,6458161865649291),(8159090380113834,10878787173485113),(6458161865649291,8610882487532388),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR06RRL : Box := [(14148475504056880,18864634005409174),(254672559073023850,258209677949038070),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(5381801554707742,6458161865649291),(8159090380113834,10878787173485113),(6458161865649291,8610882487532388),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR06RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 1, 11, 5, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR06RRL : EfficientHigh.check ruleR06RRL boxR06RRL = true := by decide +kernel

theorem areaR06RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRL boxR06RRL).symm.trans geometryR06RRL) hit)

def boxR06RRR : Box := [(14148475504056880,18864634005409174),(258209677949038070,261746796825052290),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(5381801554707742,6458161865649291),(8159090380113834,10878787173485113),(6458161865649291,8610882487532388),(0,2719696793371278),(2152720621883097,4305441243766194)]

theorem exactR06RRR : native3View.lookup (638,1903,18,0) = some boxR06RRR := by native_decide

theorem areaR06RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(638,1903,18,0),boxR06RRR,exactR06RRR,hit⟩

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
  rcases closedChildren_cover (nativeCoord p) boxR06 3 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (638,1903,3,0) = some boxR06 := by native_decide

def boxR07 : Box := [(9432317002704587,14148475504056880),(254672559073023850,261746796825052290),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(6458161865649291,6996342021120065),(5439393586742556,6119317785085375),(6996342021120065,7534522176590839),(0,2719696793371278),(0,2152720621883097)]

def boxR07L : Box := [(9432317002704587,14148475504056880),(254672559073023850,258209677949038070),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(6458161865649291,6996342021120065),(5439393586742556,6119317785085375),(6996342021120065,7534522176590839),(0,2719696793371278),(0,2152720621883097)]

def ruleR07L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 8, 1, 4]⟩,.terminal⟩] .done

theorem geometryR07L : EfficientHigh.check ruleR07L boxR07L = true := by decide +kernel

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07L boxR07L).symm.trans geometryR07L) hit)

def boxR07R : Box := [(9432317002704587,14148475504056880),(258209677949038070,261746796825052290),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(6458161865649291,6996342021120065),(5439393586742556,6119317785085375),(6996342021120065,7534522176590839),(0,2719696793371278),(0,2152720621883097)]

def boxR07RL : Box := [(9432317002704587,14148475504056880),(258209677949038070,261746796825052290),(7074237752028440,10611356628042660),(13598483966856391,16318180760227669),(6458161865649291,6996342021120065),(5439393586742556,6119317785085375),(6996342021120065,7534522176590839),(0,2719696793371278),(0,2152720621883097)]

def boxR07RLL : Box := [(9432317002704587,14148475504056880),(258209677949038070,261746796825052290),(7074237752028440,10611356628042660),(13598483966856391,14958332363542030),(6458161865649291,6996342021120065),(5439393586742556,6119317785085375),(6996342021120065,7534522176590839),(0,2719696793371278),(0,2152720621883097)]

def ruleR07RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 10, 1, 11, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] (.branch (2,1) .done (.branch (2,0) (.branch (2,3) .done .done) .done))

theorem geometryR07RLL : EfficientHigh.check ruleR07RLL boxR07RLL = true := by decide +kernel

theorem areaR07RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RLL boxR07RLL).symm.trans geometryR07RLL) hit)

def boxR07RLR : Box := [(9432317002704587,14148475504056880),(258209677949038070,261746796825052290),(7074237752028440,10611356628042660),(14958332363542030,16318180760227669),(6458161865649291,6996342021120065),(5439393586742556,6119317785085375),(6996342021120065,7534522176590839),(0,2719696793371278),(0,2152720621883097)]

theorem exactR07RLR : native3View.lookup (638,1938,2,0) = some boxR07RLR := by native_decide

theorem areaR07RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(638,1938,2,0),boxR07RLR,exactR07RLR,hit⟩

theorem areaR07RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07RL 3 hit with left | right
  · exact areaR07RLL p w left
  · exact areaR07RLR p w right

def boxR07RR : Box := [(9432317002704587,14148475504056880),(258209677949038070,261746796825052290),(10611356628042660,14148475504056880),(13598483966856391,16318180760227669),(6458161865649291,6996342021120065),(5439393586742556,6119317785085375),(6996342021120065,7534522176590839),(0,2719696793371278),(0,2152720621883097)]

def ruleR07RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 3, 1, 11, 4]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR07RR : EfficientHigh.check ruleR07RR boxR07RR = true := by decide +kernel

theorem areaR07RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RR boxR07RR).symm.trans geometryR07RR) hit)

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07R 2 hit with left | right
  · exact areaR07RL p w left
  · exact areaR07RR p w right

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 1 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (638,1938,1,0) = some boxR07 := by native_decide

def boxR08 : Box := [(14148475504056880,18864634005409174),(254672559073023850,258209677949038070),(0,7074237752028440),(13598483966856391,16318180760227669),(6458161865649291,6996342021120065),(5439393586742556,6119317785085375),(6996342021120065,7534522176590839),(0,2719696793371278),(0,2152720621883097)]

def boxR08L : Box := [(14148475504056880,18864634005409174),(254672559073023850,258209677949038070),(0,3537118876014220),(13598483966856391,16318180760227669),(6458161865649291,6996342021120065),(5439393586742556,6119317785085375),(6996342021120065,7534522176590839),(0,2719696793371278),(0,2152720621883097)]

def ruleR08L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 2, 10, 1, 5, 4, 12]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR08L : EfficientHigh.check ruleR08L boxR08L = true := by decide +kernel

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08L boxR08L).symm.trans geometryR08L) hit)

def boxR08R : Box := [(14148475504056880,18864634005409174),(254672559073023850,258209677949038070),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(6458161865649291,6996342021120065),(5439393586742556,6119317785085375),(6996342021120065,7534522176590839),(0,2719696793371278),(0,2152720621883097)]

def boxR08RL : Box := [(14148475504056880,18864634005409174),(254672559073023850,258209677949038070),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(6458161865649291,6996342021120065),(5439393586742556,6119317785085375),(6996342021120065,7534522176590839),(0,2719696793371278),(0,2152720621883097)]

def boxR08RLL : Box := [(14148475504056880,18864634005409174),(254672559073023850,258209677949038070),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(6458161865649291,6996342021120065),(5439393586742556,6119317785085375),(6996342021120065,7534522176590839),(0,1359848396685639),(0,2152720621883097)]

def ruleR08RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 2, 10, 1, 5, 4, 12]⟩,(.cut 1 6 true (.side 7 true) (.cut 0 3 true (.side 7 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR08RLL : EfficientHigh.check ruleR08RLL boxR08RLL = true := by decide +kernel

theorem areaR08RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RLL boxR08RLL).symm.trans geometryR08RLL) hit)

def boxR08RLR : Box := [(14148475504056880,18864634005409174),(254672559073023850,258209677949038070),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(6458161865649291,6996342021120065),(5439393586742556,6119317785085375),(6996342021120065,7534522176590839),(1359848396685639,2719696793371278),(0,2152720621883097)]

def ruleR08RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 2, 10, 1, 11, 5, 4]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR08RLR : EfficientHigh.check ruleR08RLR boxR08RLR = true := by decide +kernel

theorem areaR08RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RLR boxR08RLR).symm.trans geometryR08RLR) hit)

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08RL 7 hit with left | right
  · exact areaR08RLL p w left
  · exact areaR08RLR p w right

def boxR08RR : Box := [(14148475504056880,18864634005409174),(254672559073023850,258209677949038070),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(6458161865649291,6996342021120065),(5439393586742556,6119317785085375),(6996342021120065,7534522176590839),(0,2719696793371278),(0,2152720621883097)]

def boxR08RRL : Box := [(14148475504056880,18864634005409174),(254672559073023850,258209677949038070),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(6458161865649291,6996342021120065),(5439393586742556,6119317785085375),(6996342021120065,7534522176590839),(0,1359848396685639),(0,2152720621883097)]

def ruleR08RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 2, 10, 1, 5, 4, 12]⟩,(.cut 1 6 true (.side 7 true) (.cut 0 3 true (.side 7 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR08RRL : EfficientHigh.check ruleR08RRL boxR08RRL = true := by decide +kernel

theorem areaR08RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RRL boxR08RRL).symm.trans geometryR08RRL) hit)

def boxR08RRR : Box := [(14148475504056880,18864634005409174),(254672559073023850,258209677949038070),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(6458161865649291,6996342021120065),(5439393586742556,6119317785085375),(6996342021120065,7534522176590839),(1359848396685639,2719696793371278),(0,2152720621883097)]

def ruleR08RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 2, 10, 1, 3, 11, 5, 4]⟩,(.cut 2 7 true (.side 10 true) (.cut 1 4 true (.side 1 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR08RRR : EfficientHigh.check ruleR08RRR boxR08RRR = true := by decide +kernel

theorem areaR08RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RRR boxR08RRR).symm.trans geometryR08RRR) hit)

theorem areaR08RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08RR 7 hit with left | right
  · exact areaR08RRL p w left
  · exact areaR08RRR p w right

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08R 3 hit with left | right
  · exact areaR08RL p w left
  · exact areaR08RR p w right

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 2 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (638,1939,0,0) = some boxR08 := by native_decide

def boxR09 : Box := [(14148475504056880,18864634005409174),(258209677949038070,261746796825052290),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(6458161865649291,6996342021120065),(5439393586742556,6119317785085375),(6996342021120065,7534522176590839),(0,2719696793371278),(0,2152720621883097)]

def boxR09L : Box := [(14148475504056880,18864634005409174),(258209677949038070,261746796825052290),(7074237752028440,10611356628042660),(13598483966856391,16318180760227669),(6458161865649291,6996342021120065),(5439393586742556,6119317785085375),(6996342021120065,7534522176590839),(0,2719696793371278),(0,2152720621883097)]

def ruleR09L : FullHigh.Rule := .corner [⟨⟨21561891615650560,[0, 2, 1, 4]⟩,.terminal⟩,⟨⟨18819308457569024,[4, 0, 9, 7, 8, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨15997041916598272,[7, 1, 11, 4, 12, 0]⟩,.terminal⟩,⟨⟨14357728511750144,[0, 7, 10, 1, 4]⟩,.terminal⟩,⟨⟨1321623536359936,[0, 7, 8, 1, 11, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR09L : EfficientHigh.check ruleR09L boxR09L = true := by decide +kernel

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09L boxR09L).symm.trans geometryR09L) hit)

def boxR09R : Box := [(14148475504056880,18864634005409174),(258209677949038070,261746796825052290),(10611356628042660,14148475504056880),(13598483966856391,16318180760227669),(6458161865649291,6996342021120065),(5439393586742556,6119317785085375),(6996342021120065,7534522176590839),(0,2719696793371278),(0,2152720621883097)]

def ruleR09R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 8, 1, 11, 5, 4]⟩,.terminal⟩] .done

theorem geometryR09R : EfficientHigh.check ruleR09R boxR09R = true := by decide +kernel

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09R boxR09R).symm.trans geometryR09R) hit)

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 2 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (638,1940,0,0) = some boxR09 := by native_decide

def boxR10 : Box := [(14148475504056880,16506554754733027),(258209677949038070,261746796825052290),(7074237752028440,10611356628042660),(13598483966856391,16318180760227669),(6458161865649291,6996342021120065),(6119317785085375,6459279884256785),(6996342021120065,7534522176590839),(0,2719696793371278),(0,2152720621883097)]

def boxR10L : Box := [(14148475504056880,16506554754733027),(258209677949038070,261746796825052290),(7074237752028440,10611356628042660),(13598483966856391,14958332363542030),(6458161865649291,6996342021120065),(6119317785085375,6459279884256785),(6996342021120065,7534522176590839),(0,2719696793371278),(0,2152720621883097)]

def ruleR10L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 10, 1, 11, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR10L : EfficientHigh.check ruleR10L boxR10L = true := by decide +kernel

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10L boxR10L).symm.trans geometryR10L) hit)

def boxR10R : Box := [(14148475504056880,16506554754733027),(258209677949038070,261746796825052290),(7074237752028440,10611356628042660),(14958332363542030,16318180760227669),(6458161865649291,6996342021120065),(6119317785085375,6459279884256785),(6996342021120065,7534522176590839),(0,2719696793371278),(0,2152720621883097)]

def boxR10RL : Box := [(14148475504056880,16506554754733027),(258209677949038070,261746796825052290),(7074237752028440,10611356628042660),(14958332363542030,16318180760227669),(6458161865649291,6996342021120065),(6119317785085375,6459279884256785),(6996342021120065,7534522176590839),(0,1359848396685639),(0,2152720621883097)]

def boxR10RLL : Box := [(14148475504056880,16506554754733027),(258209677949038070,261746796825052290),(7074237752028440,10611356628042660),(14958332363542030,16318180760227669),(6458161865649291,6996342021120065),(6119317785085375,6459279884256785),(6996342021120065,7534522176590839),(0,1359848396685639),(0,1076360310941548)]

def ruleR10RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 10, 1, 4]⟩,.terminal⟩] .done

theorem geometryR10RLL : EfficientHigh.check ruleR10RLL boxR10RLL = true := by decide +kernel

theorem areaR10RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RLL boxR10RLL).symm.trans geometryR10RLL) hit)

def boxR10RLR : Box := [(14148475504056880,16506554754733027),(258209677949038070,261746796825052290),(7074237752028440,10611356628042660),(14958332363542030,16318180760227669),(6458161865649291,6996342021120065),(6119317785085375,6459279884256785),(6996342021120065,7534522176590839),(0,1359848396685639),(1076360310941548,2152720621883097)]

theorem exactR10RLR : native3View.lookup (638,1944,0,0) = some boxR10RLR := by native_decide

theorem areaR10RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(638,1944,0,0),boxR10RLR,exactR10RLR,hit⟩

theorem areaR10RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10RL 8 hit with left | right
  · exact areaR10RLL p w left
  · exact areaR10RLR p w right

def boxR10RR : Box := [(14148475504056880,16506554754733027),(258209677949038070,261746796825052290),(7074237752028440,10611356628042660),(14958332363542030,16318180760227669),(6458161865649291,6996342021120065),(6119317785085375,6459279884256785),(6996342021120065,7534522176590839),(1359848396685639,2719696793371278),(0,2152720621883097)]

def ruleR10RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 10, 1, 11, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR10RR : EfficientHigh.check ruleR10RR boxR10RR = true := by decide +kernel

theorem areaR10RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RR boxR10RR).symm.trans geometryR10RR) hit)

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10R 7 hit with left | right
  · exact areaR10RL p w left
  · exact areaR10RR p w right

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 3 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (638,1944,0,0) = some boxR10 := by native_decide

def boxR11 : Box := [(16506554754733027,18864634005409174),(258209677949038070,261746796825052290),(7074237752028440,10611356628042660),(13598483966856391,16318180760227669),(6458161865649291,6996342021120065),(6119317785085375,6459279884256785),(6996342021120065,7534522176590839),(0,2719696793371278),(0,2152720621883097)]

def boxR11L : Box := [(16506554754733027,18864634005409174),(258209677949038070,261746796825052290),(7074237752028440,10611356628042660),(13598483966856391,14958332363542030),(6458161865649291,6996342021120065),(6119317785085375,6459279884256785),(6996342021120065,7534522176590839),(0,2719696793371278),(0,2152720621883097)]

def ruleR11L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 10, 1, 11, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR11L : EfficientHigh.check ruleR11L boxR11L = true := by decide +kernel

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11L boxR11L).symm.trans geometryR11L) hit)

def boxR11R : Box := [(16506554754733027,18864634005409174),(258209677949038070,261746796825052290),(7074237752028440,10611356628042660),(14958332363542030,16318180760227669),(6458161865649291,6996342021120065),(6119317785085375,6459279884256785),(6996342021120065,7534522176590839),(0,2719696793371278),(0,2152720621883097)]

def ruleR11R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 2, 10, 1, 3, 11, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 7 true) .terminal .terminal) (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩] .done

theorem geometryR11R : EfficientHigh.check ruleR11R boxR11R = true := by decide +kernel

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11R boxR11R).symm.trans geometryR11R) hit)

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 3 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (638,1945,0,0) = some boxR11 := by native_decide

def boxR12 : Box := [(14148475504056880,18864634005409174),(258209677949038070,261746796825052290),(7074237752028440,10611356628042660),(13598483966856391,16318180760227669),(6458161865649291,6996342021120065),(6459279884256785,6799241983428195),(6996342021120065,7534522176590839),(0,2719696793371278),(0,2152720621883097)]

def boxR12L : Box := [(14148475504056880,18864634005409174),(258209677949038070,261746796825052290),(7074237752028440,10611356628042660),(13598483966856391,14958332363542030),(6458161865649291,6996342021120065),(6459279884256785,6799241983428195),(6996342021120065,7534522176590839),(0,2719696793371278),(0,2152720621883097)]

def ruleR12L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 10, 1, 11, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR12L : EfficientHigh.check ruleR12L boxR12L = true := by decide +kernel

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12L boxR12L).symm.trans geometryR12L) hit)

def boxR12R : Box := [(14148475504056880,18864634005409174),(258209677949038070,261746796825052290),(7074237752028440,10611356628042660),(14958332363542030,16318180760227669),(6458161865649291,6996342021120065),(6459279884256785,6799241983428195),(6996342021120065,7534522176590839),(0,2719696793371278),(0,2152720621883097)]

def boxR12RL : Box := [(14148475504056880,18864634005409174),(258209677949038070,261746796825052290),(7074237752028440,10611356628042660),(14958332363542030,16318180760227669),(6458161865649291,6996342021120065),(6459279884256785,6799241983428195),(6996342021120065,7534522176590839),(0,1359848396685639),(0,2152720621883097)]

def boxR12RLL : Box := [(14148475504056880,18864634005409174),(258209677949038070,261746796825052290),(7074237752028440,10611356628042660),(14958332363542030,16318180760227669),(6458161865649291,6996342021120065),(6459279884256785,6799241983428195),(6996342021120065,7534522176590839),(0,1359848396685639),(0,1076360310941548)]

def ruleR12RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 10, 1, 3, 5, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR12RLL : EfficientHigh.check ruleR12RLL boxR12RLL = true := by decide +kernel

theorem areaR12RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RLL boxR12RLL).symm.trans geometryR12RLL) hit)

def boxR12RLR : Box := [(14148475504056880,18864634005409174),(258209677949038070,261746796825052290),(7074237752028440,10611356628042660),(14958332363542030,16318180760227669),(6458161865649291,6996342021120065),(6459279884256785,6799241983428195),(6996342021120065,7534522176590839),(0,1359848396685639),(1076360310941548,2152720621883097)]

theorem exactR12RLR : native3View.lookup (638,1946,0,0) = some boxR12RLR := by native_decide

theorem areaR12RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(638,1946,0,0),boxR12RLR,exactR12RLR,hit⟩

theorem areaR12RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12RL 8 hit with left | right
  · exact areaR12RLL p w left
  · exact areaR12RLR p w right

def boxR12RR : Box := [(14148475504056880,18864634005409174),(258209677949038070,261746796825052290),(7074237752028440,10611356628042660),(14958332363542030,16318180760227669),(6458161865649291,6996342021120065),(6459279884256785,6799241983428195),(6996342021120065,7534522176590839),(1359848396685639,2719696793371278),(0,2152720621883097)]

def ruleR12RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 10, 1, 11, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR12RR : EfficientHigh.check ruleR12RR boxR12RR = true := by decide +kernel

theorem areaR12RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RR boxR12RR).symm.trans geometryR12RR) hit)

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12R 7 hit with left | right
  · exact areaR12RL p w left
  · exact areaR12RR p w right

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 3 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (638,1946,0,0) = some boxR12 := by native_decide

def boxR13 : Box := [(9432317002704587,14148475504056880),(254672559073023850,258209677949038070),(0,7074237752028440),(13598483966856391,16318180760227669),(6458161865649291,7534522176590839),(2719696793371278,5439393586742556),(7534522176590839,8610882487532388),(0,2719696793371278),(0,2152720621883097)]

def boxR13L : Box := [(9432317002704587,14148475504056880),(254672559073023850,258209677949038070),(0,3537118876014220),(13598483966856391,16318180760227669),(6458161865649291,7534522176590839),(2719696793371278,5439393586742556),(7534522176590839,8610882487532388),(0,2719696793371278),(0,2152720621883097)]

def ruleR13L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 10, 1, 4, 6, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR13L : EfficientHigh.check ruleR13L boxR13L = true := by decide +kernel

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13L boxR13L).symm.trans geometryR13L) hit)

def boxR13R : Box := [(9432317002704587,14148475504056880),(254672559073023850,258209677949038070),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(6458161865649291,7534522176590839),(2719696793371278,5439393586742556),(7534522176590839,8610882487532388),(0,2719696793371278),(0,2152720621883097)]

def boxR13RL : Box := [(9432317002704587,14148475504056880),(254672559073023850,258209677949038070),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(6458161865649291,7534522176590839),(2719696793371278,5439393586742556),(7534522176590839,8610882487532388),(0,2719696793371278),(0,2152720621883097)]

def boxR13RLL : Box := [(9432317002704587,14148475504056880),(254672559073023850,258209677949038070),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(6458161865649291,7534522176590839),(2719696793371278,4079545190056917),(7534522176590839,8610882487532388),(0,2719696793371278),(0,2152720621883097)]

def ruleR13RLL : FullHigh.Rule := .corner [⟨⟨2023308430572032,[0, 2, 1, 4, 6]⟩,.terminal⟩,⟨⟨50237284601539072,[7, 1, 5, 4, 6, 0]⟩,(.cut 1 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨19797001005816832,[4, 6, 0, 7, 2, 8, 3, 1]⟩,(.cut 1 5 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR13RLL : EfficientHigh.check ruleR13RLL boxR13RLL = true := by decide +kernel

theorem areaR13RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RLL boxR13RLL).symm.trans geometryR13RLL) hit)

def boxR13RLR : Box := [(9432317002704587,14148475504056880),(254672559073023850,258209677949038070),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(6458161865649291,7534522176590839),(4079545190056917,5439393586742556),(7534522176590839,8610882487532388),(0,2719696793371278),(0,2152720621883097)]

theorem exactR13RLR : native3View.lookup (638,1968,0,0) = some boxR13RLR := by native_decide

theorem areaR13RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(638,1968,0,0),boxR13RLR,exactR13RLR,hit⟩

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13RL 5 hit with left | right
  · exact areaR13RLL p w left
  · exact areaR13RLR p w right

def boxR13RR : Box := [(9432317002704587,14148475504056880),(254672559073023850,258209677949038070),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(6458161865649291,7534522176590839),(2719696793371278,5439393586742556),(7534522176590839,8610882487532388),(0,2719696793371278),(0,2152720621883097)]

def boxR13RRL : Box := [(9432317002704587,14148475504056880),(254672559073023850,258209677949038070),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(6458161865649291,7534522176590839),(2719696793371278,4079545190056917),(7534522176590839,8610882487532388),(0,2719696793371278),(0,2152720621883097)]

def ruleR13RRL : FullHigh.Rule := .corner [⟨⟨2023308430572032,[0, 2, 1, 4, 6]⟩,.terminal⟩,⟨⟨50237284601539072,[7, 1, 5, 4, 6, 0]⟩,(.cut 1 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨19797001005816832,[4, 6, 0, 7, 2, 8, 3, 1]⟩,(.cut 1 5 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR13RRL : EfficientHigh.check ruleR13RRL boxR13RRL = true := by decide +kernel

theorem areaR13RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RRL boxR13RRL).symm.trans geometryR13RRL) hit)

def boxR13RRR : Box := [(9432317002704587,14148475504056880),(254672559073023850,258209677949038070),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(6458161865649291,7534522176590839),(4079545190056917,5439393586742556),(7534522176590839,8610882487532388),(0,2719696793371278),(0,2152720621883097)]

theorem exactR13RRR : native3View.lookup (638,1968,1,0) = some boxR13RRR := by native_decide

theorem areaR13RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(638,1968,1,0),boxR13RRR,exactR13RRR,hit⟩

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

theorem source_R13 : hybridView.lookup (638,1968,0,0) = some boxR13 := by native_decide

def boxR14 : Box := [(9432317002704587,14148475504056880),(254672559073023850,258209677949038070),(0,7074237752028440),(13598483966856391,16318180760227669),(6458161865649291,7534522176590839),(2719696793371278,5439393586742556),(7534522176590839,8610882487532388),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR14L : Box := [(9432317002704587,14148475504056880),(254672559073023850,258209677949038070),(0,3537118876014220),(13598483966856391,16318180760227669),(6458161865649291,7534522176590839),(2719696793371278,5439393586742556),(7534522176590839,8610882487532388),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR14L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 10, 1, 11, 4, 12]⟩,.terminal⟩] .done

theorem geometryR14L : EfficientHigh.check ruleR14L boxR14L = true := by decide +kernel

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14L boxR14L).symm.trans geometryR14L) hit)

def boxR14R : Box := [(9432317002704587,14148475504056880),(254672559073023850,258209677949038070),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(6458161865649291,7534522176590839),(2719696793371278,5439393586742556),(7534522176590839,8610882487532388),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR14RL : Box := [(9432317002704587,14148475504056880),(254672559073023850,258209677949038070),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(6458161865649291,7534522176590839),(2719696793371278,5439393586742556),(7534522176590839,8610882487532388),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR14RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 10, 1, 11, 4, 6, 12]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩] (.branch (1,0) .done (.branch (2,0) (.branch (2,3) .done .done) .done))

theorem geometryR14RL : EfficientHigh.check ruleR14RL boxR14RL = true := by decide +kernel

theorem areaR14RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RL boxR14RL).symm.trans geometryR14RL) hit)

def boxR14RR : Box := [(9432317002704587,14148475504056880),(254672559073023850,258209677949038070),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(6458161865649291,7534522176590839),(2719696793371278,5439393586742556),(7534522176590839,8610882487532388),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR14RRL : Box := [(9432317002704587,14148475504056880),(254672559073023850,258209677949038070),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(6458161865649291,7534522176590839),(2719696793371278,4079545190056917),(7534522176590839,8610882487532388),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR14RRL : FullHigh.Rule := .corner [⟨⟨2023308430572032,[0, 2, 1, 4, 6]⟩,.terminal⟩,⟨⟨50237284601539072,[7, 1, 5, 4, 6, 0]⟩,(.cut 1 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨19797001005816832,[4, 6, 0, 7, 2, 8, 3, 1]⟩,(.cut 1 5 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR14RRL : EfficientHigh.check ruleR14RRL boxR14RRL = true := by decide +kernel

theorem areaR14RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RRL boxR14RRL).symm.trans geometryR14RRL) hit)

def boxR14RRR : Box := [(9432317002704587,14148475504056880),(254672559073023850,258209677949038070),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(6458161865649291,7534522176590839),(4079545190056917,5439393586742556),(7534522176590839,8610882487532388),(0,2719696793371278),(2152720621883097,4305441243766194)]

theorem exactR14RRR : native3View.lookup (638,1968,2,0) = some boxR14RRR := by native_decide

theorem areaR14RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(638,1968,2,0),boxR14RRR,exactR14RRR,hit⟩

theorem areaR14RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14RR 5 hit with left | right
  · exact areaR14RRL p w left
  · exact areaR14RRR p w right

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14R 3 hit with left | right
  · exact areaR14RL p w left
  · exact areaR14RR p w right

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 2 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (638,1968,1,0) = some boxR14 := by native_decide

def boxR15 : Box := [(9432317002704587,14148475504056880),(254672559073023850,258209677949038070),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(6458161865649291,7534522176590839),(2719696793371278,5439393586742556),(7534522176590839,8610882487532388),(0,2719696793371278),(0,2152720621883097)]

def boxR15L : Box := [(9432317002704587,14148475504056880),(254672559073023850,258209677949038070),(7074237752028440,10611356628042660),(13598483966856391,16318180760227669),(6458161865649291,7534522176590839),(2719696793371278,5439393586742556),(7534522176590839,8610882487532388),(0,2719696793371278),(0,2152720621883097)]

def boxR15LL : Box := [(9432317002704587,14148475504056880),(254672559073023850,258209677949038070),(7074237752028440,10611356628042660),(13598483966856391,14958332363542030),(6458161865649291,7534522176590839),(2719696793371278,5439393586742556),(7534522176590839,8610882487532388),(0,2719696793371278),(0,2152720621883097)]

def boxR15LLL : Box := [(9432317002704587,14148475504056880),(254672559073023850,258209677949038070),(7074237752028440,10611356628042660),(13598483966856391,14958332363542030),(6458161865649291,7534522176590839),(2719696793371278,4079545190056917),(7534522176590839,8610882487532388),(0,2719696793371278),(0,2152720621883097)]

def ruleR15LLL : FullHigh.Rule := .corner [⟨⟨2023308430572032,[0, 2, 1, 4, 6]⟩,.terminal⟩,⟨⟨50237284601539072,[7, 1, 5, 4, 6, 0]⟩,(.cut 1 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨19797001005816832,[4, 6, 0, 7, 2, 8, 3, 1]⟩,(.cut 1 5 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR15LLL : EfficientHigh.check ruleR15LLL boxR15LLL = true := by decide +kernel

theorem areaR15LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LLL boxR15LLL).symm.trans geometryR15LLL) hit)

def boxR15LLR : Box := [(9432317002704587,14148475504056880),(254672559073023850,258209677949038070),(7074237752028440,10611356628042660),(13598483966856391,14958332363542030),(6458161865649291,7534522176590839),(4079545190056917,5439393586742556),(7534522176590839,8610882487532388),(0,2719696793371278),(0,2152720621883097)]

theorem exactR15LLR : native3View.lookup (638,1968,3,0) = some boxR15LLR := by native_decide

theorem areaR15LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(638,1968,3,0),boxR15LLR,exactR15LLR,hit⟩

theorem areaR15LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15LL 5 hit with left | right
  · exact areaR15LLL p w left
  · exact areaR15LLR p w right

def boxR15LR : Box := [(9432317002704587,14148475504056880),(254672559073023850,258209677949038070),(7074237752028440,10611356628042660),(14958332363542030,16318180760227669),(6458161865649291,7534522176590839),(2719696793371278,5439393586742556),(7534522176590839,8610882487532388),(0,2719696793371278),(0,2152720621883097)]

def boxR15LRL : Box := [(9432317002704587,14148475504056880),(254672559073023850,258209677949038070),(7074237752028440,10611356628042660),(14958332363542030,16318180760227669),(6458161865649291,7534522176590839),(2719696793371278,4079545190056917),(7534522176590839,8610882487532388),(0,2719696793371278),(0,2152720621883097)]

def ruleR15LRL : FullHigh.Rule := .corner [⟨⟨2023308430572032,[0, 2, 1, 4, 6]⟩,.terminal⟩,⟨⟨50237284601539072,[7, 1, 5, 4, 6, 0]⟩,(.cut 1 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨19797001005816832,[4, 6, 0, 7, 2, 8, 3, 1]⟩,(.cut 1 5 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR15LRL : EfficientHigh.check ruleR15LRL boxR15LRL = true := by decide +kernel

theorem areaR15LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LRL boxR15LRL).symm.trans geometryR15LRL) hit)

def boxR15LRR : Box := [(9432317002704587,14148475504056880),(254672559073023850,258209677949038070),(7074237752028440,10611356628042660),(14958332363542030,16318180760227669),(6458161865649291,7534522176590839),(4079545190056917,5439393586742556),(7534522176590839,8610882487532388),(0,2719696793371278),(0,2152720621883097)]

theorem exactR15LRR : native3View.lookup (638,1968,4,0) = some boxR15LRR := by native_decide

theorem areaR15LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(638,1968,4,0),boxR15LRR,exactR15LRR,hit⟩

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

def boxR15R : Box := [(9432317002704587,14148475504056880),(254672559073023850,258209677949038070),(10611356628042660,14148475504056880),(13598483966856391,16318180760227669),(6458161865649291,7534522176590839),(2719696793371278,5439393586742556),(7534522176590839,8610882487532388),(0,2719696793371278),(0,2152720621883097)]

def ruleR15R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 8, 3, 1, 11, 4, 6]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 3 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR15R : EfficientHigh.check ruleR15R boxR15R = true := by decide +kernel

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15R boxR15R).symm.trans geometryR15R) hit)

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 2 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (638,1968,2,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0638B006
